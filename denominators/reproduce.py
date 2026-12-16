"""Rebuild all arithmetic examples, optionally byte-compare the saved log."""
from pathlib import Path
import subprocess
import tempfile
import sys


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required.")
    root=Path(__file__).resolve().parent
    def check(name,*args):
        return subprocess.run([sys.executable,"-B",str(root/"checks"/name),*args],
                              cwd=root,check=True,stdout=subprocess.PIPE).stdout
    log=b""
    for task in ("grid.py","exercise.py","fast.py"):
        log+=check(task)
    out=check("exercise.py",str(10**60+7))
    assert out==(root/"examples/denominator.json").read_bytes()
    log+=check("verify.py","examples/denominator.json")
    if "--record" in sys.argv:
        (root/"verification.txt").write_bytes(log)
    else:
        assert (root/"verification.txt").read_bytes()==log
    sys.stdout.buffer.write(log)


if __name__=="__main__":
    main()
