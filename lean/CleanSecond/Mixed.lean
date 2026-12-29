import CleanSecond.MixedC

/-! `MixedCutoff`: the common cutoff on the displaced surfaces may be replaced by the cutoff on the
generators in the mixed difference. The displacements at the edge are linear in the affine distance,
so their contributions cancel. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace Mixed

variable {g : Fin 4 → ℝ → ℝ} {δ C : ℝ}

/-- Dependence on the region only through `removed`, `added`. -/
lemma regions_eq (g : Fin 4 → ℝ → ℝ) {C₀ : Finset (Fin 4)}
    (hC : C₀ ∈ ({{2},{3},{2,3}} : Finset (Finset (Fin 4)))) :
    removed g (insert 0 C₀) = g 1 ∧ removed g (insert 1 C₀) = g 0 ∧
    removed g C₀ = (fun y => g 0 y + g 1 y) ∧ removed g ({0,1} ∪ C₀) = 0 ∧
    added g (insert 0 C₀) = added g C₀ ∧ added g (insert 1 C₀) = added g C₀ ∧
    added g ({0,1} ∪ C₀) = added g C₀ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext y <;> simp [rem_eq, add_eq]

lemma ext_zero (s : Plane) : ext 0 s = 0 := by simp [ext]

/-- On the undisplaced box the four densities combine to the integrand of `mixedIntegral`. -/
lemma box_sum (hg : Teeth g) (L : LinPack g δ C) {h : ℝ} (small : h ^ 2 * C ^ 2 ≤ 1 / 2)
    {C₀ : Finset (Fin 4)} (hC : C₀ ∈ ({{2},{3},{2,3}} : Finset (Finset (Fin 4))))
    (formula : ∀ s ∈ upper, mixedGenerators g h C₀ s =
      h^2 * (ext (g 0) s * ext (g 1) s * shearSq (baseGraph g h C₀) s / s.2^2))
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    boxInt g h (insert 0 C₀) ε + boxInt g h (insert 1 C₀) ε - boxInt g h C₀ ε
      - boxInt g h ({0,1} ∪ C₀) ε = mixedIntegral g h C₀ ε := by
  obtain ⟨r0, r1, r2, r3, a0, a1, a3⟩ := regions_eq g hC
  have b (I) (e : added g I = added g C₀) : baseGraph g h I = baseGraph g h C₀ := by
    funext s; unfold baseGraph; rw [e]
  have int (I) : IntegrableOn (fun s => ch (Ub 0 0 ε s) * ((1 - EE g h I s) * w s)) upper := by
    have D := (disp hg L small I).zero'
    have iE := EE_int hg L h I
    have i2 : IntegrableOn (fun s => ch (Ub 0 0 ε s) * (EE g h I s * w s)) upper := by
      refine iE.norm.mono' (((ch_measurable (Ub_measurable D.mm D.mψ ε)).mul
        ((EE_measurable hg h I).mul w_measurable)).aestronglyMeasurable) (.of_forall fun s => ?_)
      rw [norm_mul, Real.norm_of_nonneg (ch_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (ch_le _)
    refine ((Ub_int D h0 h1).sub i2).congr (.of_forall fun s => ?_)
    simp only [Pi.sub_apply]; ring
  let F (I : Finset (Fin 4)) : Plane → ℝ := fun s => ch (Ub 0 0 ε s) * ((1 - EE g h I s) * w s)
  change (∫ s in upper, F (insert 0 C₀) s) + (∫ s in upper, F (insert 1 C₀) s)
    - (∫ s in upper, F C₀ s) - (∫ s in upper, F ({0,1} ∪ C₀) s) = _
  unfold mixedIntegral
  have i01 : IntegrableOn (F (insert 0 C₀) + F (insert 1 C₀)) upper := (int _).add (int _)
  have i012 : IntegrableOn (F (insert 0 C₀) + F (insert 1 C₀) - F C₀) upper := i01.sub (int _)
  rw [← integral_add' (int _) (int _), ← integral_sub' i01 (int _), ← integral_sub' i012 (int _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  have hz : 0 < s.2 := hs
  have box : s ∈ generatorBox ε ↔ Ub 0 0 ε s := by
    unfold generatorBox Ub
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, add_zero, and_assoc]
    refine and_congr ?_ (and_congr ?_ Iff.rfl)
    · rw [div_le_div_iff₀ hz h0]; constructor <;> intro <;> linarith
    · rw [le_div_iff₀ h0, le_div_iff₀ hz]; constructor <;> intro <;> linarith
  have E0 : EE g h (insert 0 C₀) s = (-h * ext (g 1) s) ^ 2 * shearSq (baseGraph g h C₀) s / 2 := by
    unfold EE affineShift; rw [r0, b _ a0]
  have E1 : EE g h (insert 1 C₀) s = (-h * ext (g 0) s) ^ 2 * shearSq (baseGraph g h C₀) s / 2 := by
    unfold EE affineShift; rw [r1, b _ a1]
  have E2 : EE g h C₀ s
      = (-h * (ext (g 0) s + ext (g 1) s)) ^ 2 * shearSq (baseGraph g h C₀) s / 2 := by
    unfold EE affineShift
    rw [r2, ext_add (hg.smooth 0).continuous (hg.compact 0) (hg.smooth 1).continuous (hg.compact 1)]
  have E3 : EE g h ({0,1} ∪ C₀) s = 0 := by
    unfold EE affineShift; rw [r3, ext_zero]; ring
  by_cases H : Ub 0 0 ε s
  · rw [indicator_of_mem (box.2 H), formula s hs]
    simp only [Pi.add_apply, Pi.sub_apply, F, ch_t H, E0, E1, E2, E3, w]
    field_simp
    ring
  · rw [indicator_of_notMem (fun a => H (box.1 a))]
    simp only [Pi.add_apply, Pi.sub_apply, F, ch_f H]
    ring

end Mixed

open Mixed

/-- **The cutoff condition of `mixed_transfer` holds.** -/
theorem mixedCutoff {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {δ C : ℝ} (L : LinPack g δ C) :
    MixedCutoff g := by
  intro C₀ hC
  have small : ∀ᶠ h : ℝ in 𝓝[>] 0, h ^ 2 * C ^ 2 ≤ 1 / 2 := by
    have t : Tendsto (fun h : ℝ => h ^ 2 * C ^ 2) (𝓝 0) (𝓝 (0 ^ 2 * C ^ 2)) :=
      (tendsto_id.pow 2).mul_const _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at t
    exact ((t.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num))).mono
      fun _ h => le_of_lt h
  filter_upwards [small, generator_formula hg C₀] with h hs formula
  obtain ⟨r0, r1, r2, r3, a0, a1, a3⟩ := regions_eq g hC
  obtain ⟨J0, i0, l0, t0⟩ := one_limit hg L hs (insert 0 C₀)
  obtain ⟨J1, i1, l1, t1⟩ := one_limit hg L hs (insert 1 C₀)
  obtain ⟨J2, i2, l2, t2⟩ := one_limit hg L hs C₀
  obtain ⟨J3, i3, l3, t3⟩ := one_limit hg L hs ({0,1} ∪ C₀)
  have e3 : ∀ y, J3 y = 0 := fun y => by
    refine tendsto_nhds_unique (l3 y) (tendsto_const_nhds.congr fun z => ?_)
    unfold mm; rw [r3, ext_zero]; ring
  have e2 : ∀ y, J2 y = J0 y + J1 y := fun y => by
    refine tendsto_nhds_unique (l2 y) (((l0 y).add (l1 y)).congr fun z => ?_)
    unfold mm
    rw [r0, r1, r2, a0, a1, ext_add (hg.smooth 0).continuous (hg.compact 0)
      (hg.smooth 1).continuous (hg.compact 1)]
    ring
  have T := ((t0.add t1).sub t2).sub t3
  have v : (∫ y, J0 y) + (∫ y, J1 y) - (∫ y, J2 y) - (∫ y, J3 y) = 0 := by
    simp only [e2, e3]
    rw [integral_add i0 i1]; simp
  rw [v] at T
  refine T.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)] with ε h0 h1
  rw [← box_sum hg L hs hC formula h0 (le_of_lt h1),
    show ((exactSurface g h ({0,1} ∪ C₀)).area ε).toReal = displacedArea g h ({0,1} ∪ C₀) ε by
      unfold displacedArea; rw [nullDeform_zero h r3]]
  ring

/-- Theorem 2 from Theorem 1 and the bounds for the linear solution. -/
theorem theorem2_of_theorem1 {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {δ C : ℝ} (L : LinPack g δ C)
    (H : Theorem1 g) : Theorem2 g :=
  mixed_transfer hg H (mixedCutoff hg L)

end CleanHRT

#print axioms CleanHRT.mixedCutoff
#print axioms CleanHRT.theorem2_of_theorem1
