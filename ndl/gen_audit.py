# Writes proofs/Ostc4.antt: the 10 s nitrogen table of OSTC4 (mikeller/ostc4 28d8ed2,
# Common/Src/decom.c, float_buehlmann_N2_factor_expositon_10_seconds) against the model.
from fractions import Fraction as F
from decimal import Decimal, getcontext
import struct, math
getcontext().prec=60
T=[300,480,750,1110,1620,2298,3258,4620,6540,8760,11220,14340,18300,23400,29880,38100]
O=[2.28400315657541E-002,1.43368013598124E-002,9.19938673477072E-003,6.22511239287027E-003,4.69545762670800E-003,3.01176178733265E-003,2.12526200031782E-003,1.49919365737827E-003,1.05929662305226E-03,7.909509380171760E-004,6.17587450108648E-004,4.83249432061905E-004,3.78697227222391E-004,2.61728759809380E-004,2.31950063482533E-004,1.81911845881011E-004]
S=2**96
o='''use Prim.Native.Nat as Nat
from Prim.Native.Nat use ℕ
from Rattle.lemmas.specs.Estimate use check, literal
from Rattle.lemmas.specs.Floats use real
from Rattle.lemmas.specs.Near use Near
from Rattle.lemmas.specs.Prelude use
    Float, atom, binary64, follows, linear, rat, refl, whole, ℝ, ℝ_field, 𝟘, 𝟙, ◌&◌, ◌*◌, ◌+◌, ◌-◌, ◌//◌,
    ◌≤±◌, ◌≤◌, ◌≺◌
from Rattle.lemmas.specs.Reals use bit
from Rattle.ndl.crate.proofs.Decay use S
from Rattle.ndl.crate.proofs.Rates use bracket, kept_nonneg, ten_halvings
from Rattle.ndl.specs use kept
from RattleIeee.Bits use of_bits
from RattleIeee.Float use binary32
from reals.Field.FieldLaws use ≤_antisymm

-- The binary32 constant with these bits is within e of 1 - 2 ^ (-10 / n).
abbrev pub Agrees : ℕ → ℕ → ℝ → Type 0
Agrees n bits e = real (of_bits binary32 bits) - (𝟙 - kept n) ≤± e
'''
for i,(n,x) in enumerate(zip(T,O)):
    f=struct.unpack("<f",struct.pack("<f",x))[0]; b=struct.unpack("<I",struct.pack("<f",x))[0]; K=F(f)
    t=1-(Decimal(2).ln()*Decimal(-10)/Decimal(n)).exp(); t=F(t); err=abs(K-t)
    l=math.floor((1-t-F(1,2**51))*S); h=math.ceil((1-t+F(1,2**51))*S)
    good = err < F(1,2**29); e = 29 if good else math.floor(-math.log2(err))+1
    print(i+1,n,b,f, float(err), "ok" if good else f"WRONG by more than 2^-{e}, {float(K/t-1)*100:+.2f}%")
    st = f"Agrees {n} {b} (bit 29)" if good else f"¬ Agrees {n} {b} (bit {e})"
    nm = f"agrees-{i+1}" if good else f"wrong-{i+1}"
    o+=f'''
pub {nm} : {st}
unfolding follows
{nm} {'=' if good else 'claim ='}
    let q = bracket {n} {l} {h} (kept {n}) (whole S) refl (kept_nonneg {n})
      (ten_halvings {n} (≤_antisymm _ _ (linear tt (reify atom)) (linear tt (reify atom)))) omega omega omega in
    let k : Near 𝟙 (bit 52) (of_bits binary32 {b}) (rat ({K.numerator} // {K.denominator})) =
      check (literal binary64 _) (linear tt (reify atom)) in
'''
    if good: o+="    linear (k.1 & q) (reify atom)\n"
    else: o+="    let apart : 𝟘 {R = ℝ} ≺ 𝟙 = linear tt (reify atom) in\n    apart (linear (k.1 & q & claim) (reify atom))\n"
open("proofs/Ostc4.antt","w").write(o)
