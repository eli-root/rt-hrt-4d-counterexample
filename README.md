# HRT breaks an RT inequality in AdS₄

Eli Root, December 24, 2026\
We prove that in pure AdS₄, for nearly light-like regions, classical HRT entropies can violate a five-region inequality that every static (RT) entropy obeys. So, at any fine enough common cutoff, HRT entropies in 3+1 can lie outside the RT entropy cone.

**Why it matters.** HRT obeys the RT inequalities in 2+1 if the bulk is simply connected (Czech and Dong 2019). Grado-White et al. (2024) thought this “very likely” in all dimensions.

**The inequality.** Cut the boundary into H, 1, 2, 3, 4 and the rest, O. Static areas S obey\
Δ = S(H13)+S(H14)+S(H23)+S(H24)+S(H34) − S(H12)−S(H3)−S(H4)−S(H134)−S(H234) ≥ 0.\
Δ is the third five-region inequality of Bao et al. (2015, Section 4.3) plus I(1:2) + I(3:4). So Δ < 0 breaks that too, assuming ordinary subadditivity for the static areas of 1, 2, 3 and 4. As 1 never touches 2, nor 3 touches 4, the divergences cancel in Δ.

![Two drawings of one folded boundary slice. Panel a shows H on the left and O on the right, with teeth 1 and 2 cut into H and teeth 3 and 4 cut into O, all running back in time close to light rays. Panel b shows the region H13, whose edge goes around 2 and 3.](RT-HRT-4D_One-Pager-Picture_2026-12-24_v1.png)

**The idea.** H12 has a straight edge. Leaving out 1 or 2 pushes it nearly along one light ray, and adding 3 or 4 nearly along the other. An exactly light-like push along one ray costs no area, as the surface stays on a null plane. The signs in Δ leave a four-region term and a tilt cost:\
Δ = −½ h⁴ ∫ z⁻² (∇Φ₁·∇Φ₂)(∇Φ₃·∇Φ₄) dy dz − λh² ∫ z⁻² (∇Φ₁·∇Φ₂ + ∇Φ₃·∇Φ₄) dy dz + …\
Here h scales the tooth depth in t ± x, λ is the tilt off light-like, and Φᵢ solves ∇·(z⁻²∇Φᵢ) = 0 with tooth i’s unit shape at z = 0. If 1 alternates with 2, and 3 with 4, in ever finer teeth, then Φ₁ → Φ₂, Φ₃ → Φ₄, and the first integral has a positive limit. So Δ < 0 at small h if λ = h⁴.

**Why believe it.** The proof covers small h, and its formula bottoms out near −10⁻³⁰. Any violation is enough. Its Section F computes the teeth drawn (h = 0.3, λ = 10⁻⁸). Two kinds of program give −6.06 × 10⁻⁹, within 0.3% of the formula, but no certified error bounds.

**Why HRT.** AdS is static, but RT also needs the regions to be time-symmetric (Grimaldi and Headrick 2026). They find no violation near one light cone. We use two light directions.

**What it rests on.** Our proof rests on uniqueness, by a maximum principle: no other spacelike extremal surface has the same edge, however steep. Section F uses null rays instead.

**Open questions.** (1) Does the violation survive the excised-buffer regulator (Grado-White et al. 2025)? (2) Can regions at one time violate the inequality if the bulk itself changes?

**Files**

- [The proof](RT-HRT-4D_Proof_2026-12-25_v9.pdf) (PDF, with [LaTeX source](RT-HRT-4D_Proof_2026-12-25_v9.tex))
- [The checker](RT-HRT-4D_Checker_2026-12-25_v3.py) for the computed example. It needs Python 3 and numpy, and runs in under a minute: `python RT-HRT-4D_Checker_2026-12-25_v3.py`

**Note added.** After proving this, we learned that Arhan Canli had independently found the same violation and posted it first, on December 23, 2026 ([link](https://github.com/arhancanli/quantavane-hrt-entropy-cone-violation)).

**AI use.** AI systems (Claude and ChatGPT) found, proved and cross-checked this result under the author's direction. Outside expert review has not happened yet.

**Acknowledgments.** We thank Xin-Xiang Ju for pointing us to this question.
