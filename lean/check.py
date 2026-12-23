"""Check one Lean file against previously built Lake dependencies."""
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
packages = Path(os.environ.get("JACKSON_PACKAGES", root / ".lake/packages"))
deps = [p.resolve() / ".lake/build/lib/lean" for p in packages.iterdir() if p.is_dir()]
build = root / ".check"
source = Path(sys.argv[1])
output = (build / source).with_suffix(".olean")
output.parent.mkdir(parents=True, exist_ok=True)
os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [build, *deps]))
sys.exit(subprocess.call(["lean", "-o", output, source], cwd=root))
