import sys, subprocess, tempfile, os
from pathlib import Path
src = Path(__file__).parent / "qgame.cpp"
with tempfile.TemporaryDirectory() as t:
    exe = t + "/qgame"
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O2", str(src), "-o", exe], check=True)
    for n in sys.argv[1:]:
        subprocess.run([exe, n], check=True)
