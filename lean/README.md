# Lean proof of the violation in empty AdS4, for the four teeth of Table I

This project proves in Lean 4 that HRT surfaces in empty AdS4 can give Delta < 0 for regions on one spacelike boundary slice. It formalizes Theorems 1 and 2 and the leading terms in Table I of the paper "Holographic Entanglement Distinguishes Spacetime from Space" by Xin-Xiang Ju and Eli Root ([arXiv:2612.46673](https://arxiv.org/abs/2612.46673)). There are no extra hypotheses, and the existence of the surfaces is proved too.

Comments in the code that say "the notes" mean an earlier draft of the paper, where the formula for Delta is eq. (12). `CleanHRT` takes the existence of the surfaces as a hypothesis, and `CleanExist` proves it. `CleanSecond` proves the area estimates behind Theorems 1 and 2 and the step to a small tilt. `Round3` states the theorem for regions of one boundary slice. `TwoTeeth` treats the single teeth of the paper. The code calls the other four folders "the base project".

AI wrote the Lean code under the authors' direction.

## Read these first

1. `CleanHRT/Defs.lean`: surface, area, extremal, homologous, HRT surface, cutoff, the four teeth. Everything else rests on these definitions.
2. `Round3/Defs.lean`: the same, for a region of one fixed boundary slice.
3. `slice` at the top of `Round3/CommonSlice.lean`: the boundary slice t = -(1-tau)/(1+tau) min(|x|, h).
4. `TwoTeeth/Targets.lean`: single tooth, close, the narrow pair of the paper, four named teeth.
5. `TwoTeeth/TableOne.lean`: the teeth of Table I, and what is proved about them.
6. `TwoTeeth/Main.lean` and `TwoTeeth/Scaling.lean`: the theorems for other teeth 3 and 4 that are single and close enough.
7. `crossVal` in `TwoTeeth/Interface.lean` and `crossRatio` in `TwoTeeth/Kernel.lean`: the function f and the cross-ratio X in the formula for Delta.

Lean numbers the teeth 0, 1, 2, 3 for 1, 2, 3, 4.

## What is proved for Table I

For every 0 < d <= 0.05, where d is the full width of teeth 3 and 4, which includes the three rows, with the profiles normalized to integral 1:

| Theorem in `TwoTeeth/TableOne.lean` | What it says |
|---|---|
| `tableI_violation` | Delta < 0 at every small enough height h and, for each such h, at every small enough tilt tau, on the slice t = -(1-tau)/(1+tau) min(\|x\|, N h), where N is any bound on the profiles |
| `tableI_delta` | on the two null planes, Delta/h^4 tends to the number `tableDelta d`, an explicit integral |
| `tableDelta_neg` | that number is negative |
| `tableI_info` | I(1:2\|H3)/h^4, I(1:2\|H4)/h^4 and I(1:2\|H34)/h^4 tend, on the two null planes, to the integrals in Theorem 2 |

The decimals in the table were computed numerically, outside Lean.

## What is proved for other single teeth

Teeth in the order 2, 1, 3, 4 along the edge, with profiles between 0 and 1. `violation_of_close_profiles` in `TwoTeeth/Scaling.lean` allows the order 1, 2, 3, 4 (as in Table I) and profiles of any height. The conclusion each time is Delta < 0 at every small enough height h and, for each such h, at every small enough tilt tau, on the slice above. The step from Delta < 0 to a violation of the five-region inequality i8 >= 0 is subadditivity, I(1:2) >= 0 and I(3:4) >= 0.

| Theorem in `TwoTeeth/Main.lean` | Teeth |
|---|---|
| `violation_of_close_single_teeth` | (t-a)(s-b) <= 1.2378 (t-b)(s-a) for all points b, a, s, t of teeth 2, 1, 3, 4 |
| `violation_of_width` | the pair 3, 4 together at most 0.2378 times as wide as the distance from tooth 1 to tooth 3 |
| `violation_of_narrow_pair` | the choice in the paper: 1 and 2 fixed, 3 and 4 of the same shape, narrow and side by side |
| `violation_fourTeeth` | centres -2, -1, 1, 5/4 and radii 1/4, 1/4, 1/10, 1/10 for teeth 2, 1, 3, 4 |
| `violation_wideTeeth` | \|y\| exp(-1/(1-s^2)) with s = (ln\|y\| ± 0.32)/0.3: the shapes of the computed example in [our first proof](../RT-HRT-4D_Proof_2026-12-29_v10.pdf) |

`TwoTeeth/Converse.lean` shows that some closeness is needed: for teeth 2, 1, 3, 4 at -2, -1, 0, 2 with radius 1/10, Delta > 0 on the null planes at every small enough height.

The other files in `TwoTeeth/` are the proof: `Fubini` (the integral for Delta as an average over one point in each tooth), `Strip`, `Angle`, `Radial` (the kernel in closed form), `Kernel` (its sign), `Overlap`, `Average` and `WideTeeth` (the examples), `Plumbing` (from the integral to the violation), `Scaling` (profiles of any height).

`Round3/Main.lean` has the theorem for comb-shaped teeth, as in our first proof. In `lakefile.toml`, the setting `allowNonModules` keeps Lake from filling the memory with repeated warnings.

## Build

Lean 4.37.1, Mathlib v4.37.1. In this folder, run:

    lake exe cache get
    lake build TwoTeeth

This takes five to ten minutes on four cores. The `#print axioms` lines should list only `propext`, `Classical.choice` and `Quot.sound`, Lean's three standard axioms. `Join.lean`, `CleanExist/Check.lean` and `CleanExist/NonVacuity.lean` are extra checks outside the default build.
