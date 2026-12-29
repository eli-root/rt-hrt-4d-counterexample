import CleanHRT.Exact

/-!
# Algebra of the notes, and the null-plane violation from eq. (12)

Everything in this file is proved. `Statement.lean` uses it to reduce the main theorem to the open
targets listed there.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

/-- `Δ` at the cutoff `ε` for a choice of surfaces for the ten regions. -/
def DeltaAt (S : Finset (Fin 4) → Surface) (ε : ℝ) : ℝ := Delta fun I => ((S I).area ε).toReal

/-- **Eq. (1)**, with `∅ ∪ {1,2} = H12` and so on:
`Δ = I(1:2|H3) + I(1:2|H4) - I(1:2|H34) + I(3:4|H12)`. -/
theorem eq1 (S : Finset (Fin 4) → ℝ) :
    Delta S = (S {0, 2} + S {1, 2} - S {2} - S {0, 1, 2}) + (S {0, 3} + S {1, 3} - S {3} - S {0, 1, 3})
      - (S {0, 2, 3} + S {1, 2, 3} - S {2, 3} - S {0, 1, 2, 3})
      + (S {0, 1, 2} + S {0, 1, 3} - S {0, 1} - S {0, 1, 2, 3}) := by
  unfold Delta; ring

/-- The shear is linear, `σ_H1234 = σ_H123 + σ_H124`. -/
theorem shear_add {f₁ f₂ : Plane → ℝ} (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂) (s : Plane) :
    shear (fun s => f₁ s + f₂ s) s = shear f₁ s + shear f₂ s := by
  have d₁ : Differentiable ℝ f₁ := h₁.differentiable (by norm_num)
  have d₂ : Differentiable ℝ f₂ := h₂.differentiable (by norm_num)
  have e : ∀ i, pd i (fun s => f₁ s + f₂ s) = fun s => pd i f₁ s + pd i f₂ s := fun i => by
    funext x; unfold pd; rw [fderiv_fun_add (d₁ x) (d₂ x)]; rfl
  have e2 : ∀ i j, pd i (pd j fun s => f₁ s + f₂ s) s = pd i (pd j f₁) s + pd i (pd j f₂) s := by
    intro i j
    rw [e j]
    unfold pd
    rw [fderiv_fun_add]
    · rfl
    · exact pd_differentiable h₁.contDiffAt j
    · exact pd_differentiable h₂.contDiffAt j
  ext i j
  simp only [shear, Matrix.of_apply, Matrix.add_apply, e2]
  rw [e 1]
  split_ifs <;> ring

/-- The cross term that gives the violation:
`|σ₃|² + |σ₄|² - |σ₃ + σ₄|² = -2 tr(σ₃ σ₄)`. -/
theorem cross_term (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * A).trace + (B * B).trace - ((A + B) * (A + B)).trace = -2 * (A * B).trace := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
  ring

/-! ### The surfaces on one null plane all have the same area -/

/-- At every cutoff the exact surfaces of eq. (3) have the area of the straight one. -/
theorem exactSurface_area {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (h : ℝ) (I J : Finset (Fin 4)) (ε : ℝ) :
    (exactSurface g h I).area ε = (exactSurface g h J).area ε := by
  have hd : ∀ I, Differentiable ℝ (baseGraph g h I) := fun I =>
    (contDiff_const.mul (ext_contDiff (added_smooth hg I) (added_compact hg I))).differentiable
      (by norm_num)
  have e : ∀ I n, (exactSurface g h I).D' n ∩ (exactSurface g h I).φ n ⁻¹' cutoffBox ε
      = (if n = 0 then upper else ∅) ∩ {s : Plane | ε ≤ s.2 ∧ s.2 ≤ 1 / ε ∧ |s.1| ≤ 1 / ε} := by
    intro I n; ext s; simp [exactSurface, graphSurface, cutoffBox, ofUV]
  unfold Surface.area
  refine tsum_congr fun n => ?_
  rw [e I n, e J n]
  have hm : MeasurableSet ((if n = 0 then upper else ∅) ∩
      {s : Plane | ε ≤ s.2 ∧ s.2 ≤ 1 / ε ∧ |s.1| ≤ 1 / ε}) := by
    refine MeasurableSet.inter (by split_ifs <;> simp [isOpen_upper.measurableSet]) ?_
    exact (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_le measurable_fst.abs measurable_const))
  refine setLIntegral_congr_fun hm fun s hs => ?_
  have hs' : 0 < s.2 := by
    have := hs.1; split_ifs at this
    · exact this
    · exact absurd this (by simp)
  show ENNReal.ofReal (areaDensity (fun s => ofUV (baseGraph g h I s) 0 s.1 s.2) s)
    = ENNReal.ofReal (areaDensity (fun s => ofUV (baseGraph g h J s) 0 s.1 s.2) s)
  rw [areaDensity_null (hd I s) hs', areaDensity_null (hd J s) hs']

/-- With no tooth removed the null deformation is the exact surface itself. -/
lemma nullDeform_zero {g : Fin 4 → ℝ → ℝ} (h : ℝ) {I : Finset (Fin 4)} (hr : removed g I = 0) :
    nullDeform (baseGraph g h I) (affineShift g h I) = exactSurface g h I := by
  have h0 : affineShift g h I = fun _ => 0 := by
    funext s; simp [affineShift, hr, ext]
  simp [nullDeform, exactSurface, graphSurface, h0, nullPoint]

/-- The null-plane violation follows from eq. (12) and the sign of its integral. -/
theorem violation_null_of_eq12 (g : Fin 4 → ℝ → ℝ) (hpos : 0 < shearOverlap g)
    (h12 : ∀ η > 0, ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∀ S : Finset (Fin 4) → Surface,
      (∀ I ∈ regions, IsHRT (edge g h 0 I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧
        |DeltaAt S ε + 2 * h ^ 4 * shearOverlap g| ≤ η * h ^ 4) :
    ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∃ m > 0, ∀ S : Finset (Fin 4) → Surface,
      (∀ I ∈ regions, IsHRT (edge g h 0 I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧ DeltaAt S ε ≤ -m := by
  obtain ⟨h₁, h₁0, H⟩ := h12 (shearOverlap g) hpos
  refine ⟨h₁, h₁0, fun h hh => ⟨h ^ 4 * shearOverlap g, mul_pos (pow_pos hh.1 4) hpos, ?_⟩⟩
  intro S hS
  filter_upwards [H h hh S hS] with ε hε
  refine ⟨hε.1, ?_⟩
  have := (abs_le.1 hε.2).2
  linarith


/-- Theorem 1 as a statement about `g`. -/
def Theorem1 (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∀ I ∈ regions, ∀ S, IsHRT (edge g h 0 I) S →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      S.area ε ≠ ⊤ ∧ (nullDeform (baseGraph g h I) (affineShift g h I)).area ε ≠ ⊤ ∧
      |((nullDeform (baseGraph g h I) (affineShift g h I)).area ε).toReal - (S.area ε).toReal|
        ≤ η * h ^ 4

/-- Theorem 2 as a statement about `g`. -/
def Theorem2 (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∀ C ∈ ({{2}, {3}, {2, 3}} : Finset (Finset (Fin 4))),
    ∀ S : Finset (Fin 4) → Surface, (∀ I ∈ regions, IsHRT (edge g h 0 I) (S I)) →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |((S (insert 0 C)).area ε).toReal + ((S (insert 1 C)).area ε).toReal
          - ((S C).area ε).toReal - ((exactSurface g h ({0, 1} ∪ C)).area ε).toReal
        - h ^ 2 * ∫ s in upper, ext (g 0) s * ext (g 1) s *
            shearSq (baseGraph g h C) s / s.2 ^ 2| ≤ η * h ^ 4

/-- The integrals in (8), (10) and (12) converge. -/
def OverlapIntegrable (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∀ h : ℝ, ∀ C : Finset (Fin 4), IntegrableOn
    (fun s => ext (g 0) s * ext (g 1) s * shearSq (baseGraph g h C) s / s.2 ^ 2) upper

/-- **Eqs. (10) to (12)**: Theorem 2 for `C = 3, 4, 34`, minus the exact cancellation on one null
plane, gives `Δ = -2 h² ∫ Φ₁ Φ₂ tr(σ_H123 σ_H124) dA₀ + o(h⁴)`. -/
theorem eq12_of_theorems {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (T1 : Theorem1 g) (T2 : Theorem2 g)
    (hint : OverlapIntegrable g) :
    ∀ η > 0, ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∀ S : Finset (Fin 4) → Surface,
      (∀ I ∈ regions, IsHRT (edge g h 0 I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧
        |DeltaAt S ε + 2 * h ^ 4 * shearOverlap g| ≤ η * h ^ 4 := by
  intro η hη
  obtain ⟨a, a0, Ha⟩ := T1 (η / 4) (by positivity)
  obtain ⟨b, b0, Hb⟩ := T2 (η / 4) (by positivity)
  refine ⟨min a b, lt_min a0 b0, fun h hh S hS => ?_⟩
  have ha : h ∈ Ioo 0 a := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hb : h ∈ Ioo 0 b := ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
  have hfin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ I ∈ regions, (S I).area ε ≠ ⊤ :=
    (Filter.eventually_all_finset regions).2 fun I hI => (Ha h ha I hI (S I) (hS I hI)).mono
      fun _ hx => hx.1
  have k3 := Hb h hb {2} (by simp) S hS
  have k4 := Hb h hb {3} (by simp) S hS
  have k34 := Hb h hb {2, 3} (by simp) S hS
  have k12 := Ha h ha {0, 1} (by simp [regions]) _ (hS {0, 1} (by simp [regions]))
  rw [nullDeform_zero h (by funext y; simp [rem_eq])] at k12
  -- the integrals combine
  have sm := fun i => ext_contDiff (hg.smooth i) (hg.compact i)
  have e2 : baseGraph g h {2} = fun s => -h * ext (g 2) s := by
    have : added g {2} = g 2 := funext fun y => by simp [add_eq]
    funext s; rw [baseGraph, this]
  have e3 : baseGraph g h {3} = fun s => -h * ext (g 3) s := by
    have : added g {3} = g 3 := funext fun y => by simp [add_eq]
    funext s; rw [baseGraph, this]
  have e23 : baseGraph g h {2, 3} = fun s => baseGraph g h {2} s + baseGraph g h {3} s := by
    have : added g {2, 3} = fun y => g 2 y + g 3 y := funext fun y => by simp [add_eq]
    funext s
    rw [baseGraph, this, ext_add (hg.smooth 2).continuous (hg.compact 2) (hg.smooth 3).continuous
      (hg.compact 3), e2, e3]
    ring
  have c2 : ContDiff ℝ 2 (baseGraph g h {2}) := by rw [e2]; exact contDiff_const.mul (sm 2)
  have c3 : ContDiff ℝ 2 (baseGraph g h {3}) := by rw [e3]; exact contDiff_const.mul (sm 3)
  have key : (∫ s in upper, ext (g 0) s * ext (g 1) s * shearSq (baseGraph g h {2}) s / s.2 ^ 2)
      + (∫ s in upper, ext (g 0) s * ext (g 1) s * shearSq (baseGraph g h {3}) s / s.2 ^ 2)
      - (∫ s in upper, ext (g 0) s * ext (g 1) s * shearSq (baseGraph g h {2, 3}) s / s.2 ^ 2)
      = -2 * h ^ 2 * shearOverlap g := by
    have i1 := hint h {2}
    have i2 := hint h {3}
    have i3 := hint h {2, 3}
    have i12 : IntegrableOn (fun s => ext (g 0) s * ext (g 1) s * shearSq (baseGraph g h {2}) s / s.2 ^ 2
        + ext (g 0) s * ext (g 1) s * shearSq (baseGraph g h {3}) s / s.2 ^ 2) upper := i1.add i2
    rw [← integral_add i1 i2, ← integral_sub i12 i3, shearOverlap, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    have t := cross_term (shear (baseGraph g h {2}) s) (shear (baseGraph g h {3}) s)
    have p : (shear (baseGraph g h {2}) s * shear (baseGraph g h {3}) s).trace
        = h ^ 2 * (shear (ext (g 2)) s * shear (ext (g 3)) s).trace := by
      rw [e2, e3, shear_smul _ (sm 2), shear_smul _ (sm 3), Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.trace_smul, smul_eq_mul]
      ring
    have q : shearSq (baseGraph g h {2, 3}) s = ((shear (baseGraph g h {2}) s
        + shear (baseGraph g h {3}) s) * (shear (baseGraph g h {2}) s
        + shear (baseGraph g h {3}) s)).trace := by
      rw [e23, shearSq, shear_add c2 c3]
    simp only [q]
    unfold shearSq
    rw [p] at t
    linear_combination (ext (g 0) s * ext (g 1) s / s.2 ^ 2) * t
  filter_upwards [hfin, k3, k4, k34, k12] with ε f0 f3 f4 f34 f12
  refine ⟨f0, ?_⟩
  have q12 := f12.2.2
  have A : ∀ I, ((exactSurface g h I).area ε).toReal = ((exactSurface g h {0, 1}).area ε).toReal :=
    fun I => by rw [exactSurface_area hg h I {0, 1} ε]
  rw [A] at f3 f4 f34
  have s1 : (insert 0 {2} : Finset (Fin 4)) = {0, 2} := rfl
  have s2 : (insert 1 {2} : Finset (Fin 4)) = {1, 2} := rfl
  have s3 : (insert 0 {3} : Finset (Fin 4)) = {0, 3} := rfl
  have s4 : (insert 1 {3} : Finset (Fin 4)) = {1, 3} := rfl
  have s5 : (insert 0 {2, 3} : Finset (Fin 4)) = {0, 2, 3} := rfl
  have s6 : (insert 1 {2, 3} : Finset (Fin 4)) = {1, 2, 3} := rfl
  rw [s1, s2] at f3
  rw [s3, s4] at f4
  rw [s5, s6] at f34
  have key' : 2 * h ^ 4 * shearOverlap g = -(h ^ 2 * (-2 * h ^ 2 * shearOverlap g)) := by ring
  rw [key', ← key]
  have f3 := abs_le.1 f3
  have f4 := abs_le.1 f4
  have f34 := abs_le.1 f34
  have q12 := abs_le.1 q12
  unfold DeltaAt Delta
  rw [abs_le]
  constructor <;> linarith [f3.1, f3.2, f4.1, f4.2, f34.1, f34.2, q12.1, q12.2]

end CleanHRT
