import CleanExist.Nonlinear

/-! # Continuity in the tilt, part A: fixed points and coefficients

Two fixed points of `G = -S - P (D + J G)` in the small ball differ by at most a multiple of the
difference of the data `(D, S)`; the coefficients of the edge data are affine in the tilt. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff NNReal

noncomputable section
namespace CleanHRT

section Fix
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Small fixed points depend on the data in a Lipschitz way. -/
theorem fix_lipschitz {P : Y → X} (hP : HasStrictFDerivAt P (0 : Y →L[ℂ] X) 0) (J : X →L[ℂ] Y) :
    ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ (D : Y) (S : X) (D' : Y) (S' : X), ‖D‖ ≤ δ → ‖D'‖ ≤ δ → ∀ G G' : X,
      ‖G‖ ≤ 4 * δ → ‖G'‖ ≤ 4 * δ → G = -S - P (D + J G) → G' = -S' - P (D' + J G') →
      ‖G - G'‖ ≤ 2 * (‖S - S'‖ + ‖D - D'‖) := by
  set M : ℝ := ‖J‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  let ε : ℝ≥0 := ⟨1 / (2 * (M + 1)), by positivity⟩
  have hεv : (ε : ℝ) = 1 / (2 * (M + 1)) := rfl
  have hε0 : 0 < (ε : ℝ) := by rw [hεv]; positivity
  have hεM : (ε : ℝ) * (M + 1) = 1 / 2 := by rw [hεv]; field_simp
  obtain ⟨s, hs, hL⟩ := hP.exists_lipschitzOnWith_of_nnNorm_lt ε (by
    rw [nnNorm_zero]; exact_mod_cast hε0)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  have hL' : ∀ x y, ‖x‖ < r → ‖y‖ < r → ‖P x - P y‖ ≤ ε * ‖x - y‖ := fun x y hx hy => by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hL.dist_le_mul x (hrs (by simpa using hx)) y (hrs (by simpa using hy))
  refine ⟨r / (2 * (4 * M + 1)), by positivity,
    fun δ hδ hδ₀ D S D' S' hD hD' G G' hG hG' e e' => ?_⟩
  have hsm : (4 * M + 1) * δ < r := by
    have : (4 * M + 1) * δ ≤ r / 2 := by
      calc (4 * M + 1) * δ ≤ (4 * M + 1) * (r / (2 * (4 * M + 1))) := by gcongr
        _ = r / 2 := by field_simp
    linarith
  have harg : ∀ (D : Y) (G : X), ‖D‖ ≤ δ → ‖G‖ ≤ 4 * δ → ‖D + J G‖ < r := fun D G hD hG => by
    refine lt_of_le_of_lt ?_ hsm
    calc ‖D + J G‖ ≤ ‖D‖ + ‖J‖ * ‖G‖ := (norm_add_le _ _).trans (by gcongr; exact J.le_opNorm G)
      _ ≤ δ + M * (4 * δ) := by gcongr
      _ = _ := by ring
  have h1 := hL' _ _ (harg D G hD hG) (harg D' G' hD' hG')
  have h2 : D + J G - (D' + J G') = (D - D') + J (G - G') := by rw [map_sub]; abel
  have h3 : ‖D + J G - (D' + J G')‖ ≤ ‖D - D'‖ + M * ‖G - G'‖ := by
    rw [h2]; exact (norm_add_le _ _).trans (by gcongr; exact J.le_opNorm _)
  have h4 : G - G' = -(S - S') - (P (D + J G) - P (D' + J G')) := by
    conv_lhs => rw [e, e']
    abel
  have h5 : ‖G - G'‖ ≤ ‖S - S'‖ + ‖P (D + J G) - P (D' + J G')‖ := by
    conv_lhs => rw [h4]
    have := norm_sub_le (-(S - S')) (P (D + J G) - P (D' + J G'))
    rwa [norm_neg] at this
  have h6 : (ε : ℝ) * ‖D + J G - (D' + J G')‖ ≤ ε * (‖D - D'‖ + M * ‖G - G'‖) := by gcongr
  have n1 := norm_nonneg (G - G')
  have n2 := norm_nonneg (D - D')
  have h7 : (ε : ℝ) * M ≤ 1 / 2 := by nlinarith
  have h8 : (ε : ℝ) ≤ 1 / 2 := by nlinarith
  have h9 : (ε : ℝ) * M * ‖G - G'‖ ≤ 1 / 2 * ‖G - G'‖ := by gcongr
  have h10 : (ε : ℝ) * ‖D - D'‖ ≤ 1 / 2 * ‖D - D'‖ := by gcongr
  nlinarith

end Fix

/-! ### The coefficients are affine in the tilt -/

theorem cU_affine (h τ : ℝ) (I : Finset (Fin 4)) (i : Fin 4) :
    cU h τ I i = cU h 0 I i + τ * (cU h 1 I i - cU h 0 I i) := by
  unfold cU; split_ifs <;> ring

theorem cV_affine (h τ : ℝ) (I : Finset (Fin 4)) (i : Fin 4) :
    cV h τ I i = cV h 0 I i + τ * (cV h 1 I i - cV h 0 I i) := by
  unfold cV; split_ifs <;> ring

theorem abs_cU_sub {h : ℝ} (hh : 0 ≤ h) (I : Finset (Fin 4)) (i : Fin 4) :
    |cU h 1 I i - cU h 0 I i| ≤ h := by
  unfold cU; split_ifs <;> simp [abs_of_nonneg, *]

theorem abs_cV_sub {h : ℝ} (hh : 0 ≤ h) (I : Finset (Fin 4)) (i : Fin 4) :
    |cV h 1 I i - cV h 0 I i| ≤ h := by
  unfold cV; split_ifs <;> simp [abs_of_nonneg, *]

/-- Jets of data that are affine in the tilt. -/
theorem data_affine (hD : DataJets) {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) :
    ∃ C > 0, ∀ h : ℝ, 0 ≤ h → ∀ c : ℝ → Fin 4 → ℝ, (∀ i, |c 0 i| ≤ h) →
      (∀ i, |c 1 i - c 0 i| ≤ h) → (∀ τ i, c τ i = c 0 i + τ * (c 1 i - c 0 i)) →
      ∃ j : ℝ → Fin 6 → AA, ∃ G : ℝ → AA,
        (∀ τ, HJ (refE fun y => ∑ i, c τ i * g i y) (j τ) (G τ)) ∧
        (∀ τ a, IsHerm (j τ a)) ∧ (∀ τ, IsHerm (G τ)) ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, ‖j τ‖ ≤ C * h ∧ ‖G τ‖ ≤ C * h ∧ ‖j τ - j 0‖ ≤ C * h * τ ∧
          ‖G τ - G 0‖ ≤ C * h * τ := by
  obtain ⟨C, hC, H⟩ := data_comb hD hg
  refine ⟨2 * C, by positivity, fun h hh c h0 h1 hc => ?_⟩
  obtain ⟨j0, G0, a0, b0, d0, e0, f0⟩ := H h hh (c 0) h0
  obtain ⟨j1, G1, a1, b1, d1, e1, f1⟩ := H h hh (fun i => c 1 i - c 0 i) h1
  have hCh : 0 ≤ C * h := by positivity
  have t1 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x y : E), ‖x‖ ≤ C * h →
      ‖y‖ ≤ C * h → ∀ τ ∈ Icc (0 : ℝ) 1, ‖x + (τ : ℂ) • y‖ ≤ 2 * C * h ∧
        ‖x + (τ : ℂ) • y - (x + ((0 : ℝ) : ℂ) • y)‖ ≤ 2 * C * h * τ := by
    intro E _ _ x y hx hy τ hτ
    have n : ‖(τ : ℂ) • y‖ ≤ τ * (C * h) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
      exact mul_le_mul_of_nonneg_left hy hτ.1
    have m : τ * (C * h) ≤ C * h := mul_le_of_le_one_left hCh hτ.2
    have m0 : 0 ≤ τ * (C * h) := mul_nonneg hτ.1 hCh
    constructor
    · refine (norm_add_le _ _).trans ?_; linarith
    · have : x + (τ : ℂ) • y - (x + ((0 : ℝ) : ℂ) • y) = (τ : ℂ) • y := by simp
      rw [this]; linarith
  refine ⟨fun τ => j0 + (τ : ℂ) • j1, fun τ => G0 + (τ : ℂ) • G1, fun τ => ?_, fun τ a => ?_,
    fun τ => ?_, fun τ hτ => ?_⟩
  · refine (a0.add (a1.smul τ)).congr fun s => ?_
    simp only [refE, Fin.sum_univ_four]
    rw [hc τ 0, hc τ 1, hc τ 2, hc τ 3]; ring
  · exact (b0 a).add ((b1 a).smul τ)
  · exact d0.add (d1.smul τ)
  · exact ⟨(t1 j0 j1 e0 e1 τ hτ).1, (t1 G0 G1 f0 f1 τ hτ).1, (t1 j0 j1 e0 e1 τ hτ).2,
      (t1 G0 G1 f0 f1 τ hτ).2⟩

end CleanHRT
