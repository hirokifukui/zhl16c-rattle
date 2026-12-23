# Writes proofs/Table.antt: for each compartment, the numerals that bracket its rate.
from fractions import Fraction as F
from decimal import Decimal, getcontext
import struct, math, sys
getcontext().prec = 60
T=[300,480,750,1110,1620,2298,3258,4620,6540,8760,11220,14340,18300,23400,29880,38100]
a=[11696,10000,8618,7562,6200,5043,4410,4000,3750,3500,3295,3065,2835,2610,2480,2327]
b=[5578,6514,7222,7825,8126,8434,8693,8910,9092,9222,9319,9403,9477,9544,9602,9653]
k=[float(1-(Decimal(2).ln()*Decimal(-10)/Decimal(n)).exp()) for n in T]
bits=lambda x: struct.unpack("<Q",struct.pack("<d",x))[0]
N=16
if len(sys.argv)>2: k[int(sys.argv[1])]=float(sys.argv[2])  # a trial with another rate
S=2**96
o='''from RattleGenerated.Prelude use ThisTarget
mod Table ⦃this_target : ThisTarget⦄ where
use Prim.Native.Nat as Nat
from Prim.Native.Nat use suc, zero, ℕ
from Rattle.lemmas.specs.Estimate use check, literal
from Rattle.lemmas.specs.Floats use real
from Rattle.lemmas.specs.Prelude use
    Float, atom, binary64, follows, linear, rat, refl, whole, ℚ, ℝ, ℝ_field, 𝟘, 𝟙, ◌&◌, ◌*◌,
    ◌+◌, ◌-◌, ◌//◌, ◌≡◌, ◌≤±◌, ◌≤◌
from Rattle.lemmas.specs.Near use Near
from Rattle.lemmas.specs.Reals use bit
from Rattle.ndl.crate.proofs.Decay use S, down, up
from Rattle.ndl.crate.proofs.Rates use bracket, ten_halvings, kept_nonneg
from Rattle.ndl.specs use Within, kept
from Rattle.ndl.specs use Row, coeff_a, coeff_c, half_times
from RattleGenerated.Prelude use List, None, Option, Some, [], ◌∷◌
from RattleIeee.Bits use of_bits as float_of_bits
from native.List use get_elem?
from std.Path use ap, sym, ◌∙◌
from reals.Field.FieldLaws use ≤_antisymm

-- What a compartment's constants have to do with its half-time n and its coefficients.
pub record Entry (n : ℕ) (true_a true_c : ℚ) (k a c : Float) : Type 0 where
  pub rate : Within 1 k
  pub share : (𝟘 ≤ kept n) × (kept n ≤ 𝟙)
  pub near-k : real k - (𝟙 - kept n) ≤± bit 50
  pub is-a : Within 2 a
  pub near-a : real a - rat true_a ≤± bit 50
  pub is-c : Within 3 c
  pub near-c : real c - rat true_c ≤± bit 50
'''
for i in range(N):
    K=F(k[i]); l=math.floor((1-K-F(1,2**51))*S); h=math.ceil((1-K+F(1,2**51))*S)
    A=float(F(a[i],10000)); C=float(F(10000,b[i]))
    n=T[i]
    o+=f'''
-- Compartment {i+1}: half-time {n} s
pub entry-{i} : Entry {n} ({a[i]} // 10000) (10000 // {b[i]}) (float_of_bits binary64 {bits(k[i])})
    (float_of_bits binary64 {bits(A)}) (float_of_bits binary64 {bits(C)})
unfolding follows
entry-{i} =
    let halves = ten_halvings {n}
      (≤_antisymm _ _ (linear tt (reify atom)) (linear tt (reify atom))) in
    let q = bracket {n} {l} {h} (kept {n}) (whole S) refl
      (kept_nonneg {n}) halves omega omega omega in
    let k : Near 𝟙 (bit 52) (float_of_bits binary64 {bits(k[i])}) (rat ({K.numerator} // {K.denominator})) =
      check (literal binary64 _) (linear tt (reify atom)) in
    let a : Near (whole 2) (bit 51) (float_of_bits binary64 {bits(A)}) (rat ({a[i]} // 10000)) =
      check (literal binary64 _) (linear tt (reify atom)) in
    let c : Near (whole 3) (bit 51) (float_of_bits binary64 {bits(C)}) (rat (10000 // {b[i]})) =
      check (literal binary64 _) (linear tt (reify atom)) in
    record {{
      rate = ((k.0, (linear k.1 (reify atom), linear tt (reify atom))), linear k.1 (reify atom));
      share = (kept_nonneg {n}, linear q (reify atom));
      near-k = linear (k.1 & q) (reify atom);
      is-a = ((a.0, (linear a.1 (reify atom), linear tt (reify atom))), linear a.1 (reify atom));
      near-a = linear a.1 (reify atom);
      is-c = ((c.0, (linear c.1 (reify atom), linear tt (reify atom))), linear c.1 (reify atom));
      near-c = linear c.1 (reify atom);
    }}
'''
def fl(name,v):
    return f"\n-- The code's constants, by their bits.\nabbrev pub {name} : List Float\n{name} = [ "+",\n    ".join(f"float_of_bits binary64 {bits(x)}" for x in v)+" ]\n"
o+=fl("rates",k)+fl("as_bits_a",[float(F(x,10000)) for x in a])+fl("as_bits_c",[float(F(10000,x)) for x in b])
o+='''
abbrev unwrap : {A : Type 0} → Option A → A → A
unwrap (Some x) _ = x
unwrap None d = d

pub same : {A : Type 0} {x y : A} → Some x ≡ Some y → x ≡ y
same {x} e = ap (λ o. unwrap o x) e

move : {n n' : ℕ} {ta ta' tc tc' : ℚ} {k k' a a' c c' : Float}
    → Entry n ta tc k a c
    → Some k ≡ Some k' → Some a ≡ Some a' → Some c ≡ Some c'
    → Some n ≡ Some n' → Some ta ≡ Some ta' → Some tc ≡ Some tc'
    → Entry n' ta' tc' k' a' c'
move it k a c n ta tc =
    rw (← same k, ← same a, ← same c, ← same n, ← same ta, ← same tc) it

-- The constants in the code are those of the model, compartment by compartment.
pub lookup : (i : ℕ) → i Nat.< 16
    → (k a c : Float) → get_elem? rates i ≡ Some k → get_elem? as_bits_a i ≡ Some a → get_elem? as_bits_c i ≡ Some c
    → (n : ℕ) (ta tc : ℚ)
    → get_elem? half_times i ≡ Some n → get_elem? coeff_a i ≡ Some ta → get_elem? coeff_c i ≡ Some tc
    → Entry n ta tc k a c
'''
def pat(i): return "zero" if i==0 else "suc ("+pat(i-1)+")"
for i in range(N):
    o+=f"lookup ({pat(i)}) _ _ _ _ k a c _ _ _ n ta tc = move entry-{i} k a c n ta tc\n"
o+="lookup ("+"suc ("*N+"i"+")"*N+") small _ _ _ _ _ _ _ _ _ _ _ _ = absurd (omega small)\n"
o+='''
clamp : {n : ℕ} {ta tc : ℚ} {k k' a a' c c' : Float}
    → Entry n ta tc k a c
    → Some k ≡ Some k' → Some a ≡ Some a' → Some c ≡ Some c'
    → Within 1 k' × Within 2 a' × Within 3 c'
clamp it k a c = rw (← same k, ← same a, ← same c) (it.rate, it.is-a, it.is-c)

pub sizes : (i : ℕ) → i Nat.< 16
    → (k a c : Float)
    → get_elem? rates i ≡ Some k → get_elem? as_bits_a i ≡ Some a → get_elem? as_bits_c i ≡ Some c
    → Within 1 k × Within 2 a × Within 3 c
'''
for i in range(N):
    o+=f"sizes ({pat(i)}) _ _ _ _ k a c = clamp entry-{i} k a c\n"
o+="sizes ("+"suc ("*N+"i"+")"*N+") small _ _ _ _ _ _ = absurd (omega small)\n"
open("proofs/Table.antt","w").write(o)
