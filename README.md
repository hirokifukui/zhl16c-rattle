# A verified no-decompression limit for ZHL-16C with a gradient factor

A reference implementation in [Rattle](https://github.com/anthropics/rattle) of the no-decompression limit (NDL) for the
Buhlmann ZHL-16C nitrogen model with one gradient factor, with a machine-checked proof that it computes what the model
says. **It is not for diving.**

## What is proved

`ndl(p0, pi, g, ps, max)` (`ndl/src/lib.rt`) takes 16 tissue loadings, the inspired nitrogen pressure, a gradient factor,
the pressure to surface to, and a cap on the count. Below, the *limit* of a compartment is its M-value at `ps` reduced by
the gradient factor. The contract (`Answer` in `ndl/specs/Lib.antt`) is about real numbers:

The theorem assumes finite binary64 inputs with each tissue loading and `pi` in [0, 7] bar, `g` in [0, 1] and `ps` in
[0, 2] bar, and `max` at most 1,048,576. These are conditions that a caller must prove; the code does not check them when
it runs. Then the answer is one of:

- `Some(m)`: every compartment is within its limit now and after each of the next `m` steps of 10 s. If `m < max`, some
  compartment is over its limit one step later, or within 2^-18 bar (4e-6 bar) of it.
- `None`: some compartment is already over its limit, or within 2^-18 bar of it.

So the answer is never longer than the model allows. Apart from the cut at `max`, it can be shorter only where a
compartment comes within 2^-18 bar of its limit without passing it at the next step. That is a bound in pressure, not in
time: when a loading creeps up to its limit, the answer may be many steps short.

The model is stated by its published numbers: half-times (5 to 635 min) and coefficients a and b. The share of the
pressure gap that a compartment keeps over 10 s is the real number (1/2)^(10 s / half-time). The proof includes that the
code's 16 floating-point rates are within 2^-50 of 1 minus that number.

This is a theorem about a library, at the level of Rattle's intermediate representation (MIR). Rattle carries a contract
down to machine code only for a whole program, so there is one:

`dive18` calls `ndl` for one dive and returns the NDL in minutes, rounded down, as its exit status. The dive is 18 m on
air from surface saturation, with gradient factor 0.85, sea level at 1.01325 bar, 1 bar per 10 m, and water vapour at
0.0627 bar. Its contract, which includes that it ends without a panic (`#[total]`), holds for the x86-64 Linux
executable by Rattle's backend theorem, under the trusted base and the assumptions on machine and system that Rattle
documents in its [threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).
That theorem leaves out running short of stack or memory, so we also ran the executable: the status is 43. The contract
does not name that number; a separate 50-digit calculation finds that it admits only 261 steps (43.5 min) for this dive
(`evidence/counterexamples.txt`, last line).

## The rate table of OSTC4

In the 10 s tables of the OSTC4 firmware (`mikeller/ostc4` 28d8ed2, `Common/Src/decom.c`) four entries are wrong, two for
nitrogen and two for helium. Our earlier audit found them by comparing the tables with their formula
([arXiv:2612.05016](https://arxiv.org/abs/2612.05016)). `ndl/proofs/Ostc4.antt` settles the nitrogen table by proof:

- 14 entries, as binary32 numbers, are within 2^-29 of the model.
- The entry for compartment 5 is not within 2^-12, and that for compartment 14 is not within 2^-15. (Calculated, not
  proved: they are off by +10.0 % and -11.6 %.)

These statements are not in a contract. To rely on them, read `Agrees` and the types of the 16 entries in that file.

## Trials with faults

Seven faults (m1 to m7) were put into the code, one at a time, and the build then failed. A failed build says that the
proof does not go through, not that the code is wrong, so for each fault there is also an input on which the faulty code
breaks the contract. These come from a test in Python beside the proof:
`python3 evidence/counterexamples.py ndl/src/lib.rt`. Trial m8 changes no code. It turns a proved statement about a
constant of OSTC4 into a false one.

| Fault | Where the proof fails | Example: correct and faulty answer in steps |
|---|---|---|
| m1: OSTC4's rate for compartment 14 | the comparison that ties the rate to the half-time | 2396, 2712 (too long) |
| m2: OSTC4's rate for compartment 5 | the same | 533, 485 (too short) |
| m3: returns `Some(0)` at the end in place of the count | the contract of `ndl` | 261, 0 |
| m4: skips compartment 16 | the contract of `ndl` | `None`, 100000 |
| m5: counts a step before testing it | the contract of `count` | 261, 262 |
| m6: ignores the present state | the present loading is not known to be within the limit | `None`, 0 |
| m7: does not keep the least count | the loop invariant | 261, 1500 |
| m8: claims that OSTC4's entry 14 agrees within 2^-15 | that claim | none |

For m1 and m2 the proof's numerals were regenerated for the changed rate, and for m6 the proof was adapted to the changed
code, so these failures are not mere mismatches. The diffs show both.

## What is not covered

- Dive computers. The target is x86-64 Linux, and no firmware or its compiler is involved.
- The ascent, which the model takes as immediate, and every part of a dive that is not at constant depth.
- Separate low and high gradient factors.
- Times between the 10 s steps. At constant depth the loading is monotone, but that argument is not in the proof.
- Inputs: tissue loadings, the inspired pressure and the ambient pressure are taken as given. Helium is left out.
- Whether the model predicts decompression sickness.
- The trusted base: among others Rattle's front end (source to MIR), its models of x86-64 and Linux, its proof checker,
  the build of its compiler, and its build rules. Its threat model has the full list. Rattle is an unmaintained research
  preview.
- The definitions that the contract is written in: `ndl/specs/Lib.antt`, and from Rattle the reals with their power
  function, and `real`, `Near` and `bit` in `examples/ray_tracer/lemmas`.

## Evidence

`evidence/` holds the hashes of the sources (`sources.sha256`), the Rattle commit and compiler hash (`provenance.txt`), the
log of the last build after `bazel clean` (`final_build.log`), the run of `dive18` (`dive18_outputs.txt`), and the diff and
log of each trial. In the logs `RATTLE` and `HOME` stand for local paths.

To check that these sources are the ones built: `shasum -a 256 -c evidence/sources.sha256`.

## Building

Take Rattle at commit `3237c1496bb7566637d2bacf51c67d8c984d4e56`, build its compiler, copy `ndl/` and `dive18/` to
`rattle/deco/`, and in `rattle/` run `bazel build //deco/ndl //deco/dive18` and `bazel-bin/deco/dive18/dive18; echo $?`.
`gen_table.py` and `gen_audit.py` write the numerals in `Table.antt` and `Ostc4.antt`; the checker does not trust them.

## Licence

MIT (`LICENSE`). Rattle is not included and has its own licence (Apache-2.0). The 16 constants quoted from OSTC4, which is
GPL-3.0-or-later, are there to be checked.
