"""Exact regression tests with saved outputs. No network or nonstandard packages."""
from pathlib import Path
import subprocess
import tempfile
import sys
import difflib
import os
import argparse

ROOT=Path(__file__).resolve().parent


def run(command):
    result=subprocess.run(command,stdout=subprocess.PIPE,check=True,
                          text=True,cwd=ROOT,encoding="utf8")
    print(result.stdout,end="",flush=True)
    return result.stdout


def main(cpp):
    log=[]
    for base in ('chain','box','packets','prescribe','saturate','export','path'):
        log.append(run([sys.executable,'-E','-B',str(ROOT/'checks'/(base+'.py'))]))
    if cpp:
        with tempfile.TemporaryDirectory() as where:
            exe=str(Path(where)/'verify')
            run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-Wall','-Wextra',
                 '-Werror','checks/verify.cpp','-o',exe])
            log.append(run([exe]))
    recorded=(ROOT/'verification.txt').read_text(encoding='utf8')
    if not cpp:
        recorded=recorded.split('prescribed order 109')[0]
    actual=''.join(log)
    if actual!=recorded:
        sys.stderr.writelines(difflib.unified_diff(recorded.splitlines(keepends=True),
                              actual.splitlines(keepends=True),
                              fromfile='recorded',tofile='actual'))
        raise SystemExit('replay failed')
    print('Exact replay passed.' if cpp else 'Python replay passed. C++ test skipped.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--python-only',action='store_true')
    main(not parser.parse_args().python_only)
