import CleanExist.NonlinearAlg

/-!
# Fixed points, and maps that vanish to second order
-/

open MeasureTheory Filter Topology Set
open scoped NNReal

noncomputable section
namespace CleanHRT

section Fix
variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Contraction principle for `G = -S - P (D + J G)` with `P` of second order at `0`, inside a
closed set `K`, with a radius linear in the size of the data. -/
theorem exists_fix [CompleteSpace X] {P : Y → X} (hP0 : P 0 = 0)
    (hP : HasStrictFDerivAt P (0 : Y →L[ℂ] X) 0) (J : X →L[ℂ] Y) :
    ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ D S, ‖D‖ ≤ δ → ‖S‖ ≤ δ → ∀ K : Set X, IsClosed K →
      0 ∈ K → (∀ G ∈ K, -S - P (D + J G) ∈ K) →
      ∃ G ∈ K, ‖G‖ ≤ 4 * δ ∧ G = -S - P (D + J G) := by
  set M : ℝ := ‖J‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  let ε : ℝ≥0 := ⟨1 / (4 * (M + 1)), by positivity⟩
  have hεv : (ε : ℝ) = 1 / (4 * (M + 1)) := rfl
  have hε0 : 0 < (ε : ℝ) := by rw [hεv]; positivity
  have hεM : (ε : ℝ) * (M + 1) = 1 / 4 := by rw [hεv]; field_simp
  obtain ⟨s, hs, hL⟩ := hP.exists_lipschitzOnWith_of_nnNorm_lt ε (by
    rw [nnNorm_zero]; exact_mod_cast hε0)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  have hL' : ∀ x y, ‖x‖ < r → ‖y‖ < r → ‖P x - P y‖ ≤ ε * ‖x - y‖ := fun x y hx hy => by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hL.dist_le_mul x (hrs (by simpa using hx)) y (hrs (by simpa using hy))
  refine ⟨r / (2 * (4 * M + 1)), by positivity, fun δ hδ hδ₀ D S hD hS K hK h0 hmap => ?_⟩
  have hsm : (4 * M + 1) * δ < r := by
    have : (4 * M + 1) * δ ≤ r / 2 := by
      calc (4 * M + 1) * δ ≤ (4 * M + 1) * (r / (2 * (4 * M + 1))) := by gcongr
        _ = r / 2 := by field_simp
    linarith
  have harg : ∀ G : X, ‖G‖ ≤ 4 * δ → ‖D + J G‖ ≤ (4 * M + 1) * δ := fun G hG => by
    calc ‖D + J G‖ ≤ ‖D‖ + ‖J‖ * ‖G‖ := (norm_add_le _ _).trans (by gcongr; exact J.le_opNorm G)
      _ ≤ δ + M * (4 * δ) := by gcongr
      _ = _ := by ring
  let T : X → X := fun G => -S - P (D + J G)
  let B : Set X := K ∩ Metric.closedBall 0 (4 * δ)
  have hB : ∀ G ∈ B, ‖G‖ ≤ 4 * δ := fun G hG => by simpa using hG.2
  have hmaps : MapsTo T B B := by
    intro G hG
    refine ⟨hmap G hG.1, ?_⟩
    have h1 := harg G (hB G hG)
    have h2 := hL' (D + J G) 0 (h1.trans_lt hsm) (by simpa using hr)
    rw [hP0, sub_zero, sub_zero] at h2
    have h3 : (ε : ℝ) * ((4 * M + 1) * δ) ≤ δ := by nlinarith
    have h4 : ‖T G‖ ≤ ‖S‖ + ‖P (D + J G)‖ := by
      simpa [T] using norm_sub_le (-S) (P (D + J G))
    have h5 : (ε : ℝ) * ‖D + J G‖ ≤ ε * ((4 * M + 1) * δ) := by gcongr
    simpa using (by linarith : ‖T G‖ ≤ 4 * δ)
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict T B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h2 := hL' (D + J b) (D + J a) ((harg _ (hB _ b.2)).trans_lt hsm)
      ((harg _ (hB _ a.2)).trans_lt hsm)
    have e1 : (hmaps.restrict T B B a : X) - hmaps.restrict T B B b
        = P (D + J b) - P (D + J a) := by
      change (-S - P (D + J a)) - (-S - P (D + J b)) = _; abel
    have e2 : D + J (b : X) - (D + J a) = J ((b : X) - a) := by rw [map_sub]; abel
    rw [e2] at h2
    rw [e1]
    have h3 := J.le_opNorm ((b : X) - a)
    rw [norm_sub_rev (b : X) a] at h3
    have h4 : (ε : ℝ) * ‖J ((b : X) - a)‖ ≤ ε * (M * ‖(a : X) - b‖) := by gcongr
    have h5 := norm_nonneg ((a : X) - b)
    have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    nlinarith
  have hBc : IsComplete B := (hK.inter Metric.isClosed_closedBall).isComplete
  have h0B : (0 : X) ∈ B := ⟨h0, by simpa using hδ⟩
  obtain ⟨G, hG, hfix, -⟩ := hcontr.exists_fixedPoint' hBc hmaps h0B (edist_ne_top _ _)
  exact ⟨G, hG.1, hB G hG, hfix.symm⟩

/-- Vanishing at `0`, strictly differentiable there. -/
def O1 (f : Y → X) : Prop := f 0 = 0 ∧ ∃ f' : Y →L[ℂ] X, HasStrictFDerivAt f f' 0

/-- Vanishing to second order at `0`. -/
def O2 (f : Y → X) : Prop := f 0 = 0 ∧ HasStrictFDerivAt f (0 : Y →L[ℂ] X) 0

theorem O2.o1 {f : Y → X} (h : O2 f) : O1 f := ⟨h.1, _, h.2⟩

theorem O1.clm (f : Y →L[ℂ] X) : O1 f := ⟨map_zero f, f, f.hasStrictFDerivAt⟩

theorem O2.bilin (B : X →L[ℂ] Z →L[ℂ] W) {f : Y → X} {g : Y → Z} (hf : O1 f) (hg : O1 g) :
    O2 fun y => B (f y) (g y) := by
  obtain ⟨hf0, f', hf⟩ := hf
  obtain ⟨hg0, g', hg⟩ := hg
  refine ⟨by simp [hf0], ?_⟩
  have := B.hasStrictFDerivAt_of_bilinear hf hg
  convert this using 1
  ext y
  simp [hf0, hg0]

theorem O2.add {f g : Y → X} (hf : O2 f) (hg : O2 g) : O2 fun y => f y + g y :=
  ⟨by simp [hf.1, hg.1], by have := hf.2.add hg.2; rw [add_zero] at this; exact this⟩

theorem O2.sub {f g : Y → X} (hf : O2 f) (hg : O2 g) : O2 fun y => f y - g y :=
  ⟨by simp [hf.1, hg.1], by have := hf.2.sub hg.2; rw [sub_zero] at this; exact this⟩

theorem O2.smul {f : Y → X} (hf : O2 f) (c : ℂ) : O2 fun y => c • f y :=
  ⟨by simp [hf.1], by have := hf.2.const_smul c; rw [smul_zero] at this; exact this⟩

theorem O2.pi {f : Y → Fin 2 → X} (hf : ∀ i, O2 fun y => f y i) : O2 f :=
  ⟨funext fun i => (hf i).1, by
    rw [hasStrictFDerivAt_pi']
    intro i
    rw [ContinuousLinearMap.comp_zero]
    exact (hf i).2⟩

end Fix
end CleanHRT
