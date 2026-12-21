"""Mutation testing: breaks the crate on purpose and requires the tests to notice.

Run it with `scripts/verify.py mutants`.

A *mutant* is the crate with one small change:

* `call`    a function aborts the process as soon as it is called. If the tests
            still pass, they never call it.
* `delete`  a statement is left out.
* `negate`  the condition of an `if` is inverted.

All mutants are compiled at once, into a copy of the crate in which each change
is guarded by a number. The environment variable `MUTANT` selects one at run
time, so there are only two builds, one per fanout, and not one per mutant.

A mutant that no test notices is a *survivor*. Every survivor has to be listed in
`mutants-expected.txt` together with the reason why it is harmless. An entry
there that is not a survivor (any more) is an error as well, so the list cannot
go stale.

The generator works line by line and relies on the code being formatted by
rustfmt. If it ever produces a copy that does not compile, the check fails.
"""

import collections
import concurrent.futures
import os
import re
import shutil
import subprocess
import time

Mutant = collections.namedtuple("Mutant", "id file line fn kind text")

EXPECTED = os.path.join(os.path.dirname(os.path.abspath(__file__)), "mutants-expected.txt")

# Appended to the copy of src/lib.rs. A mutant that corrupts memory usually ends
# in a signal; exiting right away avoids a crash report for each of them.
RUNTIME = """
extern crate std;
static MUTANT: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(u32::MAX);
extern "C" {
    fn signal(number: i32, handler: usize) -> usize;
    fn _exit(code: i32) -> !;
}
extern "C" fn on_signal(_: i32) {
    unsafe { _exit(99) }
}
#[cold]
fn select_mutant() -> u32 {
    let id = std::env::var("MUTANT").expect("MUTANT is not set").parse().unwrap();
    MUTANT.store(id, core::sync::atomic::Ordering::Relaxed);
    let sigbus = if cfg!(target_os = "macos") { 10 } else { 7 };
    for number in [4, 5, 6, 11, sigbus] {
        unsafe { signal(number, on_signal as extern "C" fn(i32) as usize) };
    }
    id
}
#[inline(always)]
pub(crate) fn mutant(id: u32) -> bool {
    let selected = MUTANT.load(core::sync::atomic::Ordering::Relaxed);
    id == if selected == u32::MAX { select_mutant() } else { selected }
}
#[inline(always)]
pub(crate) fn called(id: u32) {
    if mutant(id) {
        unsafe { _exit(98) }
    }
}
"""

# A statement whose result is not used otherwise: an assignment or a call.
STATEMENT = re.compile(r"^(\*?[a-z_][\w.]*(\[.+?\])? [-+|]?= |\(\*|\*|self\.|ptr::|mem::|[a-z_]+\()")
NOT_A_STATEMENT = re.compile(r"^(pub|let|return|break|continue|for|while|match|unsafe|debug_assert|assert|drop\(Box)\b")
IF = re.compile(r"^(\} else )?if (?!let )(.+) \{$")
FN = re.compile(r"\bfn (\w+)")


def mutate(source, file, first_id):
    """Returns the source with all mutants of the file in it, and their list."""
    lines = source.split("\n")
    out = list(lines)
    found = []

    def add(line, kind, text):
        found.append(Mutant(first_id + len(found), file, line + 1, fn, kind, text))
        return found[-1].id

    fn = "?"
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        if line == "#[cfg(test)]" and lines[i + 1].startswith("mod "):
            break
        if line.startswith("//"):
            i += 1
            continue
        name = FN.search(line)
        if name:
            fn = name.group(1)
            # A `const fn` cannot look at the selected mutant.
            if "const fn" not in line:
                while not lines[i].rstrip().endswith("{"):
                    i += 1
                id = add(i, "call", fn)
                out[i] += f" crate::called({id});"
            i += 1
            continue
        condition = IF.match(line)
        if condition:
            id = add(i, "negate", line)
            out[i] = f"{condition.group(1) or ''}if ({condition.group(2)}) != crate::mutant({id}) {{"
        elif STATEMENT.match(line) and "=>" not in line and not NOT_A_STATEMENT.match(line):
            end = statement_end(lines, i)
            if end is not None and starts_statement(lines, i):
                text = " ".join(part.strip() for part in lines[i : end + 1])
                id = add(i, "delete", text)
                out[i] = f"if !crate::mutant({id}) {{ {out[i]}"
                out[end] += " }"
                i = end
        i += 1
    return "\n".join(out), found


def starts_statement(lines, i):
    """Whether the previous line of code ends a statement or opens a block."""
    i -= 1
    while not lines[i].strip() or lines[i].strip().startswith("//"):
        i -= 1
    return lines[i].rstrip().endswith((";", "{", "}"))


def statement_end(lines, i):
    """The line on which the statement starting at line `i` ends in `;`."""
    depth = 0
    for end in range(i, len(lines)):
        depth += sum(lines[end].count(c) for c in "([{")
        depth -= sum(lines[end].count(c) for c in ")]}")
        if depth < 0:
            return None
        if depth == 0:
            return end if lines[end].endswith(";") else None
    return None


def write_copy(root, copy):
    """Writes the crate with all mutants in it to `copy`; returns their list."""
    shutil.rmtree(copy, ignore_errors=True)
    os.makedirs(copy)
    for name in ["src", "tests", "benches", "examples"]:
        shutil.copytree(os.path.join(root, name), os.path.join(copy, name))
    shutil.copy(os.path.join(root, "Cargo.toml"), copy)
    mutants = []
    for name in sorted(os.listdir(os.path.join(copy, "src"))):
        # The hooks and checks that only the tests use.
        if name == "debug.rs":
            continue
        path = os.path.join(copy, "src", name)
        with open(path) as f:
            source, found = mutate(f.read(), f"src/{name}", len(mutants) + 1)
        mutants += found
        with open(path, "w") as f:
            f.write(source + (RUNTIME if name == "lib.rs" else ""))
    return mutants


def build(copy, target, flags):
    """Builds the tests; returns (executable, name of the test) for each."""
    # Colours would get in the way of finding the executables in the output.
    env = dict(os.environ, CARGO_TARGET_DIR=target, RUSTFLAGS=flags, CARGO_TERM_COLOR="never")
    # The conformance tests are left out: they need the Lean model.
    command = ["cargo", "test", "--no-run", "--lib", "--test", "cost", "--test", "model"]
    done = subprocess.run(command, cwd=copy, env=env, capture_output=True, text=True)
    paths = re.findall(r"Executable .*\((.+)\)", done.stderr)
    if done.returncode != 0 or len(paths) != 3:
        raise RuntimeError("the mutated copy does not build:\n" + done.stderr[-3000:])
    tests = []
    for path in paths:
        path = os.path.join(copy, path)
        listing = subprocess.run([path, "--list"], capture_output=True, text=True, check=True).stdout
        tests += [(path, name) for name in re.findall(r"^(.+): test$", listing, re.M)]
    return tests


def run(test, mutant, limit):
    """Whether the test passes with this mutant, and how long it took."""
    env = dict(os.environ, MUTANT=str(mutant), RUST_BACKTRACE="0")
    command = [test[0], "--exact", test[1]]
    start = time.monotonic()
    child = subprocess.Popen(command, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        while True:
            try:
                return child.wait(0.2) == 0, time.monotonic() - start
            except subprocess.TimeoutExpired:
                pass
            # A mutant may loop forever, and allocate while it does.
            size = subprocess.run(["ps", "-o", "rss=", "-p", str(child.pid)], capture_output=True, text=True)
            too_big = int(size.stdout.strip() or 0) > 1_500_000
            if too_big or time.monotonic() - start > limit:
                return False, time.monotonic() - start
    finally:
        child.kill()
        child.wait()


def read_expected():
    """The listed survivors, as (file, function, kind, text)."""
    expected = collections.Counter()
    with open(EXPECTED) as f:
        for line in f:
            if line.strip() and not line.startswith("#"):
                file, fn, kind, text, reason = (part.strip() for part in line.split(" | "))
                if not reason:
                    raise RuntimeError(f"no reason given in {EXPECTED}: {line}")
                expected[file, fn, kind, text] += 1
    return expected


def check(root, work, workers):
    """Runs all mutants. Returns how many were noticed and how many are listed
    as harmless; raises RuntimeError if the survivors are not the listed ones."""
    copy = os.path.join(work, "crate")
    mutants = write_copy(root, copy)
    with concurrent.futures.ThreadPoolExecutor(workers) as pool:
        tiny = pool.submit(build, copy, os.path.join(work, "fanout-4"), "--cfg fbtree_tiny_nodes")
        full = pool.submit(build, copy, os.path.join(work, "fanout-60"), "")
        tests = tiny.result() + full.result()
        # Mutant 0 does not exist: the tests have to pass on the copy as it is.
        baseline = list(pool.map(lambda test: run(test, 0, 600), tests))
        for (_, name), (passed, _) in zip(tests, baseline):
            if not passed:
                raise RuntimeError(f"{name} fails without any mutant")
        # The quickest tests first: one that fails saves running the others.
        order = sorted((seconds, test) for test, (_, seconds) in zip(tests, baseline))

        def survives(mutant):
            return all(run(test, mutant.id, max(10, 6 * seconds))[0] for seconds, test in order)

        survivors = [m for m, alive in zip(mutants, pool.map(survives, mutants)) if alive]

    expected = read_expected()
    actual = collections.Counter((m.file, m.fn, m.kind, m.text) for m in survivors)
    problems = []
    for m in survivors:
        if actual[m[1:2] + m[3:]] > expected[m[1:2] + m[3:]]:
            problems.append(f"no test notices this change: {m.file}:{m.line} | {m.fn} | {m.kind} | {m.text}")
    for key in expected - actual:
        problems.append(f"listed in mutants-expected.txt but not a survivor: {' | '.join(key)}")
    if problems:
        raise RuntimeError("\n".join(problems))
    return len(mutants) - len(survivors), len(survivors)
