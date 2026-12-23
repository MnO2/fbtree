#!/usr/bin/env python3
"""The one way to check this crate: CI runs this script and nothing else.

    scripts/verify.py                 run everything
    scripts/verify.py test mutants    run some groups
    scripts/verify.py --list          print the table that the README contains

A check passes only if it did something. Each one reports how many things it
looked at, and fails if

* a tool it needs is missing (nothing is ever skipped),
* it looked at nothing, or at less than it should have, or
* a test was left out that no other check runs.

The README describes the checks with the output of `--list`, and CI has to run
every group. Both are checked as well, so neither can claim more than is done.

Needs Python 3.8 and no packages. Build output goes to target/verify.
"""

import argparse
import concurrent.futures
import glob
import os
import re
import subprocess
import sys
import threading
import time

sys.dont_write_bytecode = True
import mutants  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORK = os.path.join(ROOT, "target", "verify")
TINY = "--cfg fbtree_tiny_nodes"
MSRV = "1.77"


class Failed(Exception):
    pass


def read(*path):
    with open(os.path.join(ROOT, *path)) as f:
        return f.read()


def rust_files(directory):
    return sorted(glob.glob(os.path.join(ROOT, directory, "*.rs")))


def sh(*command, target=None, flags="", cwd=ROOT, **env):
    """Runs a command and returns its output, stderr included."""
    # The checks read the output, so it must not contain colours. And rustup must
    # not download a missing toolchain unasked.
    env = dict(os.environ, RUSTFLAGS=flags, **env, CARGO_TERM_COLOR="never", RUSTUP_AUTO_INSTALL="0")
    if target:
        env["CARGO_TARGET_DIR"] = os.path.join(WORK, target)
    try:
        done = subprocess.run(
            command, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=3600
        )
    except FileNotFoundError:
        raise Failed(f"`{command[0]}` is not installed")
    except subprocess.TimeoutExpired:
        raise Failed(f"`{' '.join(command)}` did not finish within an hour")
    if done.returncode != 0:
        raise Failed(f"`{' '.join(command)}` failed:\n{done.stdout[-6000:]}")
    return done.stdout


def at_least_one(number, what):
    if number < 1:
        raise Failed(f"checked no {what}")
    return f"{number} {what}"


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------


def lean_tests():
    """Number of conformance tests, all of which a plain `cargo test` ignores."""
    source = read("tests", "conformance.rs")
    tests, ignored = (len(re.findall(p, source, re.M)) for p in [r"^#\[test\]$", r"^#\[ignore\b"])
    if tests != ignored:
        raise Failed("every test in tests/conformance.rs has to be marked #[ignore]")
    return tests


def cargo_test(command, binaries, ignored, **options):
    """Runs tests. Requires results from `binaries` test executables, none of them
    empty, and accepts at most `ignored` tests that are left out."""
    output = sh(*command, **options)
    pattern = r"^test result: ok\. (\d+) passed; 0 failed; (\d+) ignored; \d+ measured; (\d+) filtered out"
    results = [tuple(map(int, r)) for r in re.findall(pattern, output, re.M)]
    if len(results) != binaries:
        raise Failed(f"expected results from {binaries} test executables, got {len(results)}:\n{output[-3000:]}")
    if any(passed + left_out == 0 for passed, left_out, _ in results):
        raise Failed(f"a test executable has no tests:\n{output[-3000:]}")
    if sum(r[1] for r in results) > ignored or any(r[2] for r in results):
        raise Failed(f"tests were left out that no other check runs:\n{output[-3000:]}")
    return at_least_one(sum(r[0] for r in results), "tests")


def all_tests(target, *arguments, flags=""):
    # The unit tests, one executable per file in tests/, and the doc tests.
    binaries = 1 + len(rust_files("tests")) + 1
    return cargo_test(["cargo", "test", *arguments], binaries, lean_tests(), target=target, flags=flags)


def conformance(target, flags=""):
    command = ["cargo", "test", "--test", "conformance", "--", "--include-ignored"]
    return cargo_test(command, 1, 0, target=target, flags=flags)


def miri(target, flags="", miri_flags=""):
    sources = "".join(open(path).read() for path in rust_files("src") + rust_files("tests"))
    command = ["cargo", "+nightly", "miri", "test", "--lib", "--test", "model"]
    ignored = len(re.findall(r"^ *#\[cfg_attr\(miri, ignore\b", sources, re.M))
    options = f"-Zmiri-strict-provenance {miri_flags}".strip()
    return cargo_test(command, 2, ignored, target=target, flags=flags, MIRIFLAGS=options)


def run_mutants():
    try:
        workers = max(2, (os.cpu_count() or 2) // 2)
        failed, endless, harmless = mutants.check(ROOT, os.path.join(WORK, "mutants"), workers)
    except RuntimeError as error:
        raise Failed(str(error))
    noticed = at_least_one(failed + endless, "changes")
    return f"{noticed} noticed ({endless} of them made a test run forever), {harmless} harmless"


# ---------------------------------------------------------------------------
# Other checks of the Rust code
# ---------------------------------------------------------------------------


def formatting():
    sh("cargo", "fmt", "--check")
    return "all sources"


def clippy(target, flags=""):
    sh("cargo", "clippy", "--all-targets", "--", "-D", "warnings", target=target, flags=flags)
    return "all targets"


def examples():
    names = [os.path.basename(path)[:-3] for path in rust_files("examples")]
    for name in names:
        sh("cargo", "run", "--release", "--example", name, target="examples")
    return at_least_one(len(names), "examples")


def documentation():
    sh("cargo", "doc", "--no-deps", target="doc", RUSTDOCFLAGS="-D warnings")
    return "no warnings"


def msrv():
    if f'rust-version = "{MSRV}"' not in read("Cargo.toml"):
        raise Failed(f"Cargo.toml does not name Rust {MSRV}, the version checked here")
    sh("cargo", f"+{MSRV}", "check", "--lib", target="msrv")
    return "the library"


def claims():
    """The README and CI against the list of checks in this script."""
    if table() not in read("README.md"):
        raise Failed("the README does not contain the output of `scripts/verify.py --list`")
    in_ci = re.findall(r"scripts/verify\.py ([\w ]+)$", read(".github", "workflows", "ci.yml"), re.M)
    if {group for names in in_ci for group in names.split()} != set(GROUPS):
        raise Failed("ci.yml does not run exactly the groups of scripts/verify.py")
    return at_least_one(sum(len(c) for g in GROUPS.values() for c in g), "checks listed")


# ---------------------------------------------------------------------------
# Lean
# ---------------------------------------------------------------------------


def proofs():
    modules = [os.path.basename(path)[:-5] for path in glob.glob(os.path.join(ROOT, "lean", "FbTree", "*.lean"))]
    imports = re.findall(r"^import FbTree\.(\w+)$", read("lean", "FbTree.lean"), re.M)
    if sorted(modules) != sorted(imports):
        raise Failed("lean/FbTree.lean does not import every file in lean/FbTree, so some are not checked")
    # A `sorry` is only a warning, hence `--wfail`.
    sh("lake", "build", "--wfail", cwd=os.path.join(ROOT, "lean"))
    return at_least_one(len(modules), "files")


def axioms():
    wanted = len(re.findall(r"^#audit ", read("lean", "Audit.lean"), re.M))
    output = sh("lake", "env", "lean", "Audit.lean", cwd=os.path.join(ROOT, "lean"))
    if output.count("depends on axioms") != wanted:
        raise Failed(f"expected {wanted} audited theorems:\n{output[-3000:]}")
    return at_least_one(wanted, "theorems")


# ---------------------------------------------------------------------------
# The checks
# ---------------------------------------------------------------------------

# Group -> chains of checks. A chain runs in order and stops at the first
# failure; different chains run at the same time.
GROUPS = {
    "test": [
        [("rustfmt", formatting)],
        [("Clippy at fanout 60", lambda: clippy("clippy-60"))],
        [("Clippy at fanout 4", lambda: clippy("clippy-4", TINY))],
        [("tests at fanout 60, with debug assertions", lambda: all_tests("test-60"))],
        [("tests at fanout 4, with debug assertions", lambda: all_tests("test-4", flags=TINY))],
        [("tests at fanout 60, release build", lambda: all_tests("test-release", "--release"))],
        [("examples run", examples)],
        [("documentation builds without warnings", documentation)],
        [("the README and CI match this list", claims)],
    ],
    "msrv": [[(f"the library builds with Rust {MSRV}", msrv)]],
    "lean": [
        [
            ("Lean proofs, no `sorry`", proofs),
            ("axioms behind the main theorems", axioms),
            ("Rust against the Lean model, fanout 60", lambda: conformance("lean-60")),
            ("Rust against the Lean model, fanout 4", lambda: conformance("lean-4", TINY)),
        ]
    ],
    "miri": [
        [("Miri, Stacked Borrows, fanout 60", lambda: miri("miri-60"))],
        [("Miri, Stacked Borrows, fanout 4", lambda: miri("miri-4", TINY))],
        [("Miri, Tree Borrows, fanout 60", lambda: miri("miri-tree", miri_flags="-Zmiri-tree-borrows"))],
    ],
    "mutants": [[("tests notice deliberate mistakes in the code", run_mutants)]],
}


def table():
    lines = ["| Group | Check |", "|---|---|"]
    for group, chains in GROUPS.items():
        lines += [f"| `{group}` | {name} |" for chain in chains for name, _ in chain]
    return "\n".join(lines) + "\n"


def run_chain(group, chain, lock):
    """Runs the checks of a chain in order; returns how many did not pass."""
    failed = 0
    for name, check in chain:
        start = time.monotonic()
        if failed:
            result, details = "FAIL", "not run, because the check before it failed"
        else:
            try:
                result, details = "ok", check()
            except Failed as error:
                result, details = "FAIL", str(error)
            except Exception as error:  # a bug in this script must not hide the other results
                result, details = "FAIL", f"{type(error).__name__}: {error}"
        failed += result != "ok"
        with lock:
            print(f"{result:4}  {time.monotonic() - start:5.0f} s  {group}: {name}: {details}", flush=True)
    return failed


def main():
    parser = argparse.ArgumentParser(description="Checks the crate. Without arguments: everything.")
    parser.add_argument("groups", nargs="*", metavar="group", help=", ".join(GROUPS))
    parser.add_argument("--list", action="store_true", help="print the checks as a Markdown table")
    arguments = parser.parse_args()
    if arguments.list:
        print(table(), end="")
        return 0
    unknown = set(arguments.groups) - set(GROUPS)
    if unknown:
        parser.error(f"unknown group: {', '.join(sorted(unknown))}")

    selected = arguments.groups or list(GROUPS)
    chains = [(group, chain) for group in GROUPS if group in selected for chain in GROUPS[group]]
    lock = threading.Lock()
    with concurrent.futures.ThreadPoolExecutor(((os.cpu_count() or 2) + 2) // 2) as pool:
        failed = sum(pool.map(lambda job: run_chain(*job, lock), chains))
    total = sum(len(chain) for _, chain in chains)
    print(f"\n{total - failed} of {total} checks passed.")
    left_out = [group for group in GROUPS if group not in selected]
    if left_out:
        print(f"Not run: {', '.join(left_out)}.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
