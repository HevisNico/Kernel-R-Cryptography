"""Reproduce the finite checks in isolation, without writing into the checkout."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
INCREMENTS = (20, 21, 23, *range(24, 31))
CONTROLS = {
    "check_compressed_oracle_calls.py": [
        "'inputs': 37800", "'accepted': 900", "'inputs': 2624", "'accepted': 644",
        "Paired paths 60 30 2000", "Paired paths 60 60 2000",
        "'phases': 180060", "'phases': 288100",
    ],
    "check_rounded_prefix_observations.py": ["278040 149520", "61600 6160", "16016"],
    "check_swap_price.py": ["30720", "40960", "89376", "0.09013877"],
    "check_one_fixed_bit.py": ["60 18 10 depth 6", "22140", "2336", "[1, 2, 0, 1]"],
    "check_initial_letters.py": [
        "0.2724668", "0.2116443", "0.1852455", "14880", "1500", "600",
        "373 248 125", "2683 1601 1082", "19307 10978 8329",
    ],
    "check_dossier.py": [
        "[178, 178, 178, 178]", "[15, 16, 16, 16]", "1327104", "projections 27",
        "comparisons 216000", "Two-base cases 18, ambiguous 8",
    ],
    "check_local_claims.py": ["2047", "1/3", "length 66", "3360"],
}


def one_file(directory, pattern):
    matches = list(directory.glob(pattern))
    if len(matches) != 1:
        raise RuntimeError(f"Expected one file matching {pattern}, found {matches}")
    return matches[0]


def run(directory, script, markers=()):
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
               PYTHONHASHSEED="0", PYTHONUTF8="1")
    print(f"Running {script}", flush=True)
    job = subprocess.run([sys.executable, "-B", script], cwd=directory, env=env,
                         text=True, encoding="utf-8", stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    if job.returncode or any(marker not in job.stdout for marker in markers):
        print(job.stdout, file=sys.stderr)
        raise RuntimeError(f"Failed check or missing result in {script}")
    if markers:
        print(job.stdout.rstrip())


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run without -O and unset PYTHONOPTIMIZE.")
    import numpy as np
    print(f"Python {sys.version.split()[0]}, NumPy {np.__version__}")
    with tempfile.TemporaryDirectory(prefix="kernel-r-") as directory:
        temp = Path(directory)
        for script in HERE.glob("*.py"):
            if script.name != "run.py":
                shutil.copyfile(script, temp / script.name)
        for number in (21, 22):
            fixture = one_file(HERE, f"Kernel-R-increment-{number}-*-results.json")
            shutil.copyfile(fixture, temp / fixture.name)
        for number in INCREMENTS:
            script = one_file(temp, f"Kernel-R-increment-{number}-*-check.py")
            run(temp, script.name)
            if number >= 24:
                ref = one_file(HERE / "expected", f"Kernel-R-increment-{number}-*-results.json")
                output = temp / ref.name
                if json.loads(output.read_bytes()) != json.loads(ref.read_bytes()):
                    raise RuntimeError(f"Regenerated values differ in {output.name}")
                print(f"Matched {ref.name}")
        for script, markers in CONTROLS.items():
            run(temp, script, markers)
    print(f"Passed {len(INCREMENTS) + len(CONTROLS)} programs and 7 JSON comparisons.")


if __name__ == "__main__":
    main()
