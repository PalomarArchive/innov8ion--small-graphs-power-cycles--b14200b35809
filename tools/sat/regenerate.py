"""Rebuild the proof using only the solver shipped with the pinned Lean."""
from pathlib import Path
import argparse
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
out = here.parents[1] / "SmallGraphsPowerCycles/Lemmas/SatProof.lean"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
with tempfile.TemporaryDirectory() as root:
    for name in ("generate", "study", "pack", "emit"):
        shutil.copy(here / (name + ".py"), root)
    subprocess.run([sys.executable, "-B", str(Path(root) / "generate.py")], check=True)
    data = subprocess.check_output([sys.executable, "-B", str(Path(root) / "emit.py"),
                                    *map(str, range(4, 11))])
    if args.check:
        if out.read_bytes() != data:
            sys.exit("SAT data differs from the committed proof")
        print("SAT proof reproduced")
    else:
        out.write_bytes(data)
