#!/usr/bin/env python3
"""Test the default targets and the independent application files."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
os.chdir(root)
os.environ.setdefault('LEAN_NUM_THREADS', '1')

def run(argv, collect=False):
    print('$', *argv, flush=True)
    if not collect:
        subprocess.run(argv, check=True)
        return
    r = subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(r.stdout, end='')
    r.check_returncode()
    return r.stdout

def require(ok, message):
    if not ok:
        raise SystemExit(message)

run([sys.executable, 'scripts/spec.py'])
config = json.loads(Path('comparator.json').read_text())
whitelist = {'propext','Quot.sound','Classical.choice'}
require(set(config['permitted_axioms']) == whitelist, 'Wrong axiom allowlist')
challenge = Path('Challenge.lean').read_text()
names = re.findall(r'^theorem (\w+) : \w+ := by sorry$',challenge,re.M)
require(['PeriodicSQG.'+n for n in names] == config['theorem_names'], 'Wrong theorem list')
for src in sorted(Path('Sqg').rglob('*.lean')) + [Path(k+'.lean') for k in ('Sqg','Spec','Solution')]:
    code = src.read_text()
    require(re.search(r'(?m)^module$',code), str(src)+' missing module')
    require(not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b|^.*\bimport Challenge\b|^.*\bimport [^\n]*\bChallenge\b',code,re.M), 'Review '+str(src))
run(['lean','--version'])
run(['lake','--version'])
run(['lake','build'])
verified = []
for src in ['validation/Check.lean', 'validation/Extended.lean', 'validation/Sheet.lean', 'validation/Fisher.lean',
            'validation/Anisotropic.lean', 'validation/Odd.lean', 'validation/Directed.lean',
            'validation/Shear.lean']:
    expected = re.findall(r'^#print axioms (\S+)',Path(src).read_text(),re.M)
    output = run(['lake','env','lean',src],collect=True)
    lines = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output)
    require(len(lines)==len(expected),f'Unexpected report length for {src}')
    for (name, values),want in zip(lines,expected):
        require(name==want or name.endswith('.'+want), f'Wrong declaration {name}')
        require({name.strip() for name in values.split(',')} <= whitelist,'Unexpected axioms for '+name)
        verified.append(name)
require(set(config['theorem_names']) <= set(verified),'A challenge theorem was omitted')
print(f'Accepted {len(verified)} axiom reports for {len(set(verified))} distinct declarations.')
