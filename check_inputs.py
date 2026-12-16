"""Check published input correspondence without recomputing any chord integrals."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Assertions required")
base = Path(__file__).resolve().parent
num, lean = base/"numerics", base/"lean"
cert = json.loads((num/"certificate_continuous_M96_hw_iv_rigorous.json").read_bytes())
density = (lean/"StaticDensityCertificate.lean").read_text(encoding="utf8")
rows = [json.loads(x) for x in re.findall(r"^  (\[[0-9, ]+\])", density, re.M)]
assert rows == cert["rho_int"] and len(rows) == 96 and all(len(r) == 96 for r in rows)
wave = (lean/"CertificateWavefront.lean").read_text(encoding="utf8")
triples = re.findall(r"\((-?\d+), (\d+), (\d+)\)",wave.split("def coeff")[0])
assert [list(map(int,t)) for t in triples] == [[a,*b] for a,b in zip(cert["W_P_NUM"], cert["MONOMS"],strict=True)]
assert cert["W_P_DEN"] == 10000 and "(terms i).1 / 10000" in wave
assert cert["n_leaves_upper_tri"] == 621753 and cert["failed_leaves"] == 0
archive = num/"certificate_leaves_M96_621753.csv.gz"
assert hashlib.sha256(archive.read_bytes()).hexdigest() == "e79269ce024b4d3e49fdfcd991e4db3b707b2d50ccf43eb66b3b4088e0906c8e"
with tempfile.TemporaryDirectory() as tmp:
    subprocess.run([sys.executable, str(num/"CertificateLeafTreeImport.py"), "--output-dir", tmp],check=True)
    files = list(Path(tmp).glob("*.lean"))
    assert len(files) == 17
    for path in files:
        assert path.read_text(encoding="utf-8-sig") == (lean/path.name).read_text(encoding="utf-8-sig"), path.name
print("PASS: density rows, polynomial terms, archive digest and regenerated Lean tree sources.")
