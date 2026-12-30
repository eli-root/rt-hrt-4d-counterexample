# HRT breaks an RT inequality in AdS₄

**Paper:** Xin-Xiang Ju and Eli Root, “Holographic Entanglement Distinguishes Spacetime from Space”, [arXiv:2612.46673](https://arxiv.org/abs/2612.46673) (2026). It gives a shorter proof of the first result below.

Eli Root, December 24, 2026. Second result added December 26, 2026\
We prove that in pure AdS₄, for nearly light-like regions, classical HRT entropies can violate a five-region inequality that every static (RT) entropy obeys. So, at any fine enough common cutoff, HRT entropies in 3+1 can lie outside the RT entropy cone. We also prove that the same inequality can fail when all the regions lie at one time on a flat, static boundary, if the bulk moves ([second result](#second-result-all-regions-at-one-time)).

**Why it matters.** HRT obeys the RT inequalities in 2+1 if the bulk is simply connected (Czech and Dong 2019). Grado-White et al. (2024) thought this “very likely” in all dimensions. Our result shows otherwise. Still, some of these inequalities survive: monogamy does in general (Wall 2012), and in [a separate post](https://github.com/eli-root/rt-hrt-cyclic-inequality) we prove that the cyclic five-region inequality does in two settings, under conditions stated there.

**The inequality.** Cut the boundary into H, 1, 2, 3, 4 and the rest, O. Static areas S obey\
Δ = S(H13)+S(H14)+S(H23)+S(H24)+S(H34) − S(H12)−S(H3)−S(H4)−S(H134)−S(H234) ≥ 0.\
Δ is the third five-region inequality of Bao et al. (2015, Section 4.3) plus I(1:2) + I(3:4). So Δ < 0 breaks that too, assuming ordinary subadditivity for the static areas of 1, 2, 3 and 4. As 1 never touches 2, nor 3 touches 4, the divergences cancel in Δ.

![Two drawings of one folded boundary slice. Panel a shows H on the left and O on the right, with teeth 1 and 2 cut into H and teeth 3 and 4 cut into O, all running back in time close to light rays. Panel b shows the region H13, whose edge goes around 2 and 3.](RT-HRT-4D_One-Pager-Picture_2026-12-24_v1.png)

**The idea.** H12 has a straight edge. Leaving out 1 or 2 pushes it nearly along one light ray, and adding 3 or 4 nearly along the other. An exactly light-like push along one ray costs no area, as the surface stays on a null plane. The signs in Δ leave a four-region term and a tilt cost:\
Δ = −½ h⁴ ∫ z⁻² (∇Φ₁·∇Φ₂)(∇Φ₃·∇Φ₄) dy dz − λh² ∫ z⁻² (∇Φ₁·∇Φ₂ + ∇Φ₃·∇Φ₄) dy dz + …\
Here h scales the tooth depth in t ± x, λ is the tilt off light-like, and Φᵢ solves ∇·(z⁻²∇Φᵢ) = 0 with tooth i’s unit shape at z = 0. If 1 alternates with 2, and 3 with 4, in ever finer teeth, then Φ₁ → Φ₂, Φ₃ → Φ₄, and the first integral has a positive limit. So Δ < 0 at small h if λ = h⁴.

**Why believe it.** The proof covers small h. Its Section F computes the teeth drawn (h = 0.3, λ = 10⁻⁸). Two kinds of program give −6.06 × 10⁻⁹, within 0.3% of the formula, but no certified error bounds.

**Why HRT.** AdS is static, but RT also needs the regions to be time-symmetric (Grimaldi and Headrick 2026). They find no violation near one light cone. We use two light directions.

**What it rests on.** Our proof rests on uniqueness, by a maximum principle: no other spacelike extremal surface has the same edge, however steep. Section F uses null rays instead.

## Second result: all regions at one time

We prove that there are six regions H, 1, 2, 3, 4 and O, all at time t = 0 on a boundary that is flat and static for a short time before and after, and a moving vacuum bulk in 3+1, for which HRT entropies violate the same inequality, Δ < 0. So the failure does not need a tilted cut.

![Two drawings. Panel a shows the flat cut at time zero, with teeth 1 and 2 cut out of H and teeth 3 and 4 cut out of O. Panel b shows the boundary and the bulk beside it. A short kick stops the motion of the boundary, and light rays carry any rival surface back to the old slice.](flat-cut/RT-HRT-4D_Flat-Cut_Picture_2026-12-26_v1.png)

**What it builds on.** It starts from a violation on a tilted cut of empty AdS₄, which Arhan Canli posted first. The sign comes from our own proof of that case above.

**The idea.** In a suitable conformal frame the tilted cut is flat, but the boundary around it moves. We stop this motion with a short kick of duration ε that ends on the cut. The kick changes each area by a finite amount near the edge, but these changes cancel in Δ up to order ε. Light rays show that no other extremal surface undercuts the old ones by more than that. So Δ stays negative if the kick is short enough. The same areas occur in a bulk whose boundary is static both before and after the cut.

**Why believe it.** For a mild, uniform motion we solved the full vacuum equations through the kick and found all ten surfaces. Δ approaches its old value as ε shrinks, with a difference of −1.5 × 10⁻⁵ at ε = 0.1 and −8.6 × 10⁻⁷ at ε = 0.025. Δ is positive in that test, so it checks the convergence and not the sign.

**What it rests on.** Our proof rests on the vacuum solution near the kick, which we construct by hand (Appendix A), and on the first result. Appendix A is what to check first. The violation is as tiny as in the first proof, the kick gets more violent as ε shrinks, and we do not compute how short it must be.

**What is new.** As far as we know, this is the first violation of a static inequality with all regions at one time on a flat, static boundary.

## Lean proof

The first result is also proved in Lean 4, in the folder [lean](lean). The proof covers the four teeth in Table I of the paper by Xin-Xiang Ju and Eli Root ([arXiv:2612.46673](https://arxiv.org/abs/2612.46673)), and it includes the existence of the HRT surfaces. AI wrote the Lean code under our direction. The [guide](lean/README.md) says where to start.

## Open questions, files and credits

**Open questions.** (1) Does the violation survive the excised-buffer regulator (Grado-White et al. 2025)? (2) Can a gentle motion of the bulk also break the inequality? (3) How long can the boundary stay static? (4) Is the vacuum HRT entropy cone polyhedral? [A separate page](https://github.com/eli-root/rt-hrt-cone-polyhedral) gives a smaller test that could settle it.

**Files**

- [First result: the proof](RT-HRT-4D_Proof_2026-12-29_v10.pdf) (PDF, version 10, with [LaTeX source](RT-HRT-4D_Proof_2026-12-29_v10.tex)). Same proof as [version 9](RT-HRT-4D_Proof_2026-12-25_v9.pdf) of December 25, 2026
- [First result: the checker](RT-HRT-4D_Checker_2026-12-29_v4.py) for the computed example. It needs Python 3 and numpy, and runs in under a minute: `python RT-HRT-4D_Checker_2026-12-29_v4.py`
- [First result: the Lean proof](lean) (added December 29, 2026)
- [Second result: the proof](flat-cut/RT-HRT-4D_Flat-Cut_2026-12-26_v5.pdf) (PDF, 33 pages, with [LaTeX source](flat-cut/RT-HRT-4D_Flat-Cut_2026-12-26_v5.tex)) and a [one-page summary](flat-cut/RT-HRT-4D_Flat-Cut_One-Pager_2026-12-26_v2.pdf)
- [Second result: the programs](flat-cut/RT-HRT-4D_Flat-Cut_Programs_2026-12-26_v1.zip) (ZIP, Python 3) behind the tests described in the proof

**Note added.** After proving the first result, we learned that Arhan Canli had independently found the same violation and posted it first, on December 23, 2026 ([link](https://github.com/arhancanli/quantavane-hrt-entropy-cone-violation)). Houssam Ennoura’s paper ([arXiv:2612.41508](https://arxiv.org/abs/2612.41508)), submitted on December 24, 2026, reports the same kind of violation in four or more bulk dimensions.

**AI use.** AI systems (Claude and ChatGPT) found, proved and cross-checked both results under the author's direction.

**Acknowledgments.** We thank Xin-Xiang Ju for pointing us to this question.
