"""Check archived data, not the underlying wavefront integrals."""
import gzip
import hashlib
import json
import struct
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions required")
root = Path(__file__).resolve().parent / 'numerics'
file = root / 'certificate_leaves_M96_621753.csv.gz'
cert = json.loads((root / 'certificate_continuous_M96_hw_iv_rigorous.json').read_bytes())
assert hashlib.sha256(file.read_bytes()).hexdigest() == 'e79269ce024b4d3e49fdfcd991e4db3b707b2d50ccf43eb66b3b4088e0906c8e'
# Independently tile the reflected square using one bitmap per row.
side = 4096
occupied = [0] * side
count = diag = rounded_down = 0
worst = []
maximum = -1
def cover(x, y, width):
    mask = ((1 << width)-1) << (x*width)
    for row in range(y*width, (y+1)*width):
        assert occupied[row] & mask == 0, (x,y,width)
        occupied[row] |= mask

with gzip.open(file,'rt',encoding='ascii') as src:
    assert next(src).strip() == "depth,ix,iy,Ks,hw_iv_ub"
    for line in src:
        d,x,y,k,t = line.strip().split(',')
        d,x,y,k = map(int,(d,x,y,k))
        assert 0 <= d <= 8 and 0 <= x <= y < 16 << d
        assert k == [128,256,256,512,512,1024,2048,2048,4096][d]
        cover(x,y,256>>d)
        if x != y:
            cover(y,x,256>>d)
        diag += x==y
        count += 1
        bits, = struct.unpack('<I',struct.pack('<f',float(t)))
        value, = struct.unpack('<f',struct.pack('<I',bits))
        assert 0 < value < 1 and format(value,'.12f') == t
        for neighbor in [bits-1,bits+1]:
            assert format(struct.unpack('<f',struct.pack('<I',neighbor))[0],'.12f') != t
        a,b = value.as_integer_ratio()
        assert 250*a <= 249*b
        rounded_down += int(t.replace('.',''))*b < a*10**12
        if value > maximum:
            maximum = value
            worst.clear()
        if value == maximum:
            worst.append((d,x,y,k))
assert all(row == (1<<side)-1 for row in occupied)
assert (count,diag) == (621753,572)
assert maximum == cert['global_sup_alpha_hw_iv']
print('coverage, count, diagonal, decimal rounded down',side**2,count,diag,rounded_down)
print('maximum, margin, ties',F(maximum),F(249,250)-F(maximum),worst)
