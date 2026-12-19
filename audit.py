"""Enumerate all public theorem statements and check their axiom closures."""
import re
import subprocess
from pathlib import Path

base = Path(__file__).resolve().parent
sources = [base/'Cyclic.lean', *sorted((base/'Cyclic').glob('*.lean'))]
names = []
for path in sources:
    src = path.read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', src):
        raise SystemExit(f"unsupported proof construct in {path.name}")
    ns = []
    for line in src.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line.startswith('end '):
            if ns.pop()!=line.split()[1]:
                raise ValueError(line)
        elif line.startswith('theorem '):
            names.append('.'.join(ns+[line.split()[1]]))
script = 'import Cyclic\n' + ''.join('#print axioms '+n+'\n' for n in names)
(base/'Audit.lean').write_text(script)
raw = subprocess.check_output(['lake','env','lean','Audit.lean'],cwd=base,text=True)
lines = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",raw)
if [name for name,_ in lines] != names or not names:
    raise SystemExit(raw)
allowed = {'propext','Classical.choice','Quot.sound'}
for name,items in lines:
    if items and not set(re.split(r',\s*',items))<=allowed:
        raise SystemExit(f"{name} used unexpected axioms {items}")
(base/'axioms.txt').write_text(raw)
print(f"PASS {len(names)} public theorems, no placeholders or custom axioms")
