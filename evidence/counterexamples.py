"""For each trial, an input on which the faulty version breaks the contract of `ndl`.
A test beside the proof, not a part of it: the faulty versions are transcribed to Python (binary64),
and the contract is judged with 50-digit decimals."""
import re, sys
from decimal import Decimal as D, getcontext
getcontext().prec = 50
src = open(sys.argv[1]).read()
def arr(n): return [float(x) for x in re.search(r"const %s: \[f64; 16\] = \[(.*?)\]" % n, src, re.S)[1].replace("\n", " ").split(",") if x.strip()]
RATE, A, C = arr("RATE"), arr("A"), arr("C")
HT = [300,480,750,1110,1620,2298,3258,4620,6540,8760,11220,14340,18300,23400,29880,38100]
TA = "1.1696 1 0.8618 0.7562 0.62 0.5043 0.441 0.4 0.375 0.35 0.3295 0.3065 0.2835 0.261 0.248 0.2327".split()
TB = "0.5578 0.6514 0.7222 0.7825 0.8126 0.8434 0.8693 0.891 0.9092 0.9222 0.9319 0.9403 0.9477 0.9544 0.9602 0.9653".split()
assert len(RATE) == len(A) == len(C) == 16
for a, c, x, y in zip(A, C, TA, TB): assert abs(a - float(x)) < 1e-15 and abs(c - 1/float(y)) < 1e-15
def count(p, pi, k, lim, mx, early=False):
    n = 0
    while n < mx:
        q = p + k*(pi - p)
        if early:
            p = q; n += 1
            if lim < q: return n
        else:
            if lim < q: return n
            p = q; n += 1
    return n
def ndl(p0, pi, g, ps, mx, fault=None):
    rate = list(RATE); best = mx
    if fault == "m1": rate[13] = 0.00026172876823693514
    if fault == "m2": rate[4] = 0.00469545740634203
    for i in range(15 if fault == "m4" else 16):
        lim = ps*(g*C[i] + 1.0 - g) + A[i]*g - 0.00000095367431640625
        if fault != "m6" and lim < p0[i]: return None
        r = count(p0[i], pi, rate[i], lim, mx if fault == "m7" else best, fault == "m5")
        best = r
    return 0 if fault == "m3" else best
def judge(p0, pi, g, ps, mx, ans):
    g, ps, pi = D(g), D(ps), D(pi)
    lim = [ps*(g/D(b) + 1 - g) + D(a)*g for a, b in zip(TA, TB)]
    load = lambda i, m: pi + (D(p0[i]) - pi) * D(2)**(D(-10*m)/HT[i])
    near = lambda m: any(load(i, m) + D(2)**-18 >= lim[i] for i in range(16))
    if ans is None: return "holds" if near(0) else "BROKEN: None, but the limit is not reached"
    if not 0 <= ans <= mx: return "BROKEN: the answer is over max"
    for i in range(16):  # at constant depth the loading is monotone, so the two ends decide
        for m in (0, ans):
            if load(i, m) > lim[i]:
                return f"BROKEN: compartment {i+1} is {float(load(i,m)-lim[i]):.2g} bar over the limit at step {m}"
    if ans < mx and not near(ans+1): return f"BROKEN: too short, no compartment reaches the limit at step {ans+1}"
    return "holds"
S = 0.7509345; air18 = ([S]*16, 2.1729345, 0.85, 1.01325, 1500)
def one(i, p, pi, mx=100000): q = [S]*16; q[i] = p; return (q, pi, 0.85, 1.01325, mx)
cases = {"m1": one(13, 1.2, 1.35), "m2": one(4, 1.2, 1.8), "m3": air18, "m4": one(15, 1.4, S),
         "m5": air18, "m6": one(15, 1.4, S), "m7": air18}
bad = 0
for f, c in cases.items():
    good, ans = ndl(*c), ndl(*c, fault=f)
    jg, ja = judge(*c, good), judge(*c, ans)
    bad += jg != "holds" or ja == "holds"
    where = [f"compartment {i+1} at {p} bar" for i, p in enumerate(c[0]) if p != S]
    print(f"{f}: tissues {S} bar{(', ' + where[0]) if where else ''}; pi {c[1]}, g {c[2]}, ps {c[3]}, max {c[4]}")
    print(f"    correct code: {good} ({jg});  faulty: {ans} ({ja})")
assert judge([0.0]*16, 0.0, 0.0, 1.0, 0, 1) != "holds"  # an answer over max is refused
a = ndl(*air18); print("dive18:", a, "steps;", "answers allowed by the contract:", [m for m in range(1501) if judge(*air18, m) == "holds"], "None:", judge(*air18, None))
sys.exit(bad)
