import TwoTeeth.Main
import CleanSecond.Extra

/-!
# Teeth of any height, and teeth 1 and 2 in either order

`Teeth g` asks for profiles with values in `[0, 1]`. Only `h g` enters the regions, so nothing is lost:
profiles with values in `[0, N]` at height `h` are the profiles `g / N` at height `N h`. This file
restates the results for such profiles, without changing them. It also allows the order 1, 2, 3, 4
along the edge besides 2, 1, 3, 4: the integral in (12) is symmetric in teeth 1 and 2.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT

/-- Tooth profiles as in `Teeth`, with values in `[0, N]` in place of `[0, 1]`. -/
structure TeethUpTo (N : ℝ) (g : Fin 4 → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (g i)
  compact : ∀ i, HasCompactSupport (g i)
  nonneg : ∀ i y, 0 ≤ g i y
  le : ∀ i y, g i y ≤ N
  separated : Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))

/-- `ViolatesNearNull` for profiles with values in `[0, N]`: for every small enough height `h` there is
an amount `m > 0` such that, for every small enough tilt `τ > 0`, the regions `H ∪ I` built from `g`
lie on the spacelike boundary slice `t = -(1-τ)/(1+τ) min(|x|, N h)`, with the edges `edge g h τ I`;
the ten regions of `Δ` have HRT surfaces; and the HRT entropies satisfy `Δ ≤ -m` at every small
enough common cutoff. -/
def ViolatesNearNullUpTo (N : ℝ) (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, ∃ m > 0, ∃ τ₀ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₀,
    IsBoundarySlice (slice (N * h) τ) ∧ IsPartition g h τ ∧
    (∀ I, region g h τ I = {q | q.1 ≤ (edge g h τ I).X q.2} ∧
      ∀ y, slice (N * h) τ ((edge g h τ I).X y) y = (edge g h τ I).T y) ∧
    (∀ I ∈ regions, ∃ S, IsHRTFor (slice (N * h) τ) (region g h τ I) S) ∧
    ∀ S : Finset (Fin 4) → Surface,
      (∀ I ∈ regions, IsHRTFor (slice (N * h) τ) (region g h τ I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧
        Delta (fun I => ((S I).area ε).toReal) ≤ -m

/-- With `N = 1` this is `ViolatesNearNull`. -/
theorem violatesNearNullUpTo_one {g : Fin 4 → ℝ → ℝ} :
    ViolatesNearNullUpTo 1 g ↔ ViolatesNearNull g := by
  simp only [ViolatesNearNullUpTo, ViolatesNearNull, one_mul]

/-! ### Rescaling the profiles -/

/-- The profiles divided by `N`. -/
def scaled (N : ℝ) (g : Fin 4 → ℝ → ℝ) : Fin 4 → ℝ → ℝ := fun i y => g i y / N

section scale
variable {N : ℝ} {g : Fin 4 → ℝ → ℝ}

lemma tsupport_scaled_eq (hN : 0 < N) (i : Fin 4) : tsupport (scaled N g i) = tsupport (g i) := by
  have : Function.support (scaled N g i) = Function.support (g i) := by
    ext y
    simp [scaled, hN.ne']
  rw [tsupport, tsupport, this]

theorem TeethUpTo.scaled (hN : 0 < N) (hg : TeethUpTo N g) : Teeth (scaled N g) := by
  refine ⟨fun i => (hg.smooth i).div_const N, fun i => ?_, fun i y => div_nonneg (hg.nonneg i y) hN.le,
    fun i y => (div_le_one hN).2 (hg.le i y), fun i j hij => ?_⟩
  · rw [HasCompactSupport, tsupport_scaled_eq hN]
    exact hg.compact i
  · simp only [tsupport_scaled_eq hN]
    exact hg.separated hij

lemma edge_scaled (hN : 0 < N) (h τ : ℝ) (I : Finset (Fin 4)) :
    edge (scaled N g) (N * h) τ I = edge g h τ I := by
  have r (y) : removed (scaled N g) I y = removed g I y / N := by
    simp only [removed, scaled, Finset.sum_div]
  have a (y) : added (scaled N g) I y = added g I y / N := by
    simp only [added, scaled, Finset.sum_div]
  have u (y) : uEdge (scaled N g) (N * h) τ I y = uEdge g h τ I y := by
    simp only [uEdge, r, a]; field_simp
  have v (y) : vEdge (scaled N g) (N * h) τ I y = vEdge g h τ I y := by
    simp only [vEdge, r, a]; field_simp
  simp only [edge, u, v]

private lemma coef (hN : 0 < N) (h τ x : ℝ) :
    (1 + τ) * (N * h) / 2 * (x / N) = (1 + τ) * h / 2 * x := by field_simp

lemma toothRegion_scaled (hN : 0 < N) (h τ : ℝ) (i : Fin 4) :
    toothRegion (scaled N g) (N * h) τ i = toothRegion g h τ i := by
  simp only [toothRegion, scaled, coef hN]

lemma regionH_scaled (hN : 0 < N) (h τ : ℝ) :
    regionH (scaled N g) (N * h) τ = regionH g h τ := by
  simp only [regionH, scaled, ← add_div, coef hN]

lemma regionO_scaled (hN : 0 < N) (h τ : ℝ) :
    regionO (scaled N g) (N * h) τ = regionO g h τ := by
  simp only [regionO, scaled, ← add_div, coef hN]

lemma region_scaled (hN : 0 < N) (h τ : ℝ) (I : Finset (Fin 4)) :
    region (scaled N g) (N * h) τ I = region g h τ I := by
  simp only [region, regionH_scaled hN, toothRegion_scaled hN]

lemma isPartition_scaled (hN : 0 < N) (h τ : ℝ) :
    IsPartition (scaled N g) (N * h) τ ↔ IsPartition g h τ := by
  simp only [IsPartition, regionH_scaled hN, regionO_scaled hN, toothRegion_scaled hN]

lemma ext_div (a : ℝ → ℝ) (N : ℝ) : ext (fun y => a y / N) = fun s => N⁻¹ * ext a s := by
  funext s
  simp only [ext, ← integral_const_mul]
  congr 1
  funext r
  ring

lemma shear_ext_div {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (N : ℝ) (s : Plane) :
    shear (ext fun y => a y / N) s = N⁻¹ • shear (ext a) s := by
  rw [ext_div]
  exact shear_smul _ (ext_contDiff ha hc) s

/-- The integral in (12) is linear in each of the four profiles. -/
theorem shearOverlap_scaled (hN : 0 < N) (hg : TeethUpTo N g) :
    N ^ 4 * shearOverlap (scaled N g) = shearOverlap g := by
  simp only [shearOverlap, ← integral_const_mul]
  congr 1
  funext s
  have e (i) : ext (scaled N g i) s = N⁻¹ * ext (g i) s := congrFun (ext_div (g i) N) s
  have f (i) : shear (ext (scaled N g i)) s = N⁻¹ • shear (ext (g i)) s :=
    shear_ext_div (hg.smooth i) (hg.compact i) N s
  have hN := hN.ne'
  rw [e, e, f, f, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul]
  field_simp

/-- **The violation for profiles of any height.** -/
theorem violatesNearNullUpTo_of_overlap_pos (hN : 0 < N) (hg : TeethUpTo N g)
    (hpos : 0 < shearOverlap g) : ViolatesNearNullUpTo N g := by
  have hp : 0 < shearOverlap (scaled N g) := by
    rw [← shearOverlap_scaled hN hg] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  obtain ⟨h₀, h0, K⟩ := violatesNearNull_of_overlap_pos (hg.scaled hN) hp
  refine ⟨h₀ / N, div_pos h0 hN, fun h hh => ?_⟩
  have hl : N * h < h₀ := by have := (lt_div_iff₀ hN).1 hh.2; linarith
  obtain ⟨m, m0, τ₀, t0, L⟩ := K (N * h) ⟨mul_pos hN hh.1, hl⟩
  refine ⟨m, m0, τ₀, t0, fun τ hτ => ?_⟩
  have := L τ hτ
  simpa only [region_scaled hN, edge_scaled hN, isPartition_scaled hN] using this

/-- **The leading term of `Δ`, for profiles of any height.** On the two null planes, at every small
enough height `h`, the ten HRT surfaces exist, and `Δ / h⁴` at every small enough cutoff is within `η`
of `-2 ∫ Φ₁ Φ₂ tr(σ₃ σ₄) dA₀`, with `σ` taken at `h = 1`. This is eq. (12) of the notes. -/
theorem delta_leading (hN : 0 < N) (hg : TeethUpTo N g) :
    ∀ η > 0, ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, (∀ I ∈ regions, ∃ S, IsHRT (edge g h 0 I) S) ∧
      ∀ S : Finset (Fin 4) → Surface, (∀ I ∈ regions, IsHRT (edge g h 0 I) (S I)) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧
          |DeltaAt S ε / h ^ 4 - -2 * shearOverlap g| ≤ η := by
  intro η hη
  have hT := hg.scaled hN
  have H := hrtGraphsExist hT
  obtain ⟨h₁, h1, H1⟩ := eq12 _ hT H (η / N ^ 4) (by positivity)
  obtain ⟨h₂, h2, H2⟩ := H.exists_hrt hT
  refine ⟨min h₁ h₂ / N, div_pos (lt_min h1 h2) hN, fun h hh => ?_⟩
  have hl : N * h < min h₁ h₂ := by have := (lt_div_iff₀ hN).1 hh.2; linarith
  have hNh : 0 < N * h := mul_pos hN hh.1
  refine ⟨fun I hI => ?_, fun S hS => ?_⟩
  · obtain ⟨τ₁, t1, T⟩ := H2 (N * h) ⟨hNh, hl.trans_le (min_le_right _ _)⟩
    obtain ⟨f, -, hf⟩ := T 0 ⟨le_rfl, t1.le⟩ I hI
    rw [edge_scaled hN] at hf
    exact ⟨_, hf⟩
  · have K := H1 (N * h) ⟨hNh, hl.trans_le (min_le_left _ _)⟩ S
      (by simpa only [edge_scaled hN] using hS)
    filter_upwards [K] with ε hε
    refine ⟨hε.1, ?_⟩
    have h4 : 0 < h ^ 4 := pow_pos hh.1 4
    have e1 : 2 * (N * h) ^ 4 * shearOverlap (scaled N g) = 2 * h ^ 4 * shearOverlap g := by
      rw [← shearOverlap_scaled hN hg]; ring
    have e2 : η / N ^ 4 * (N * h) ^ 4 = η * h ^ 4 := by
      have := hN.ne'
      field_simp
    have hb := hε.2
    rw [e1, e2] at hb
    have e3 : DeltaAt S ε / h ^ 4 - -2 * shearOverlap g
        = (DeltaAt S ε + 2 * h ^ 4 * shearOverlap g) / h ^ 4 := by
      have : 2 * h ^ 4 * shearOverlap g / h ^ 4 = 2 * shearOverlap g := by
        rw [mul_right_comm, mul_div_cancel_right₀ _ h4.ne']
      rw [add_div, this]
      ring
    rw [e3, abs_div, abs_of_pos h4, div_le_iff₀ h4]
    exact hb

/-- The coefficient of `h⁴` in `I(1:2|HC)`, eqs. (8) and (10): `∫ Φ₁ Φ₂ |σ_H12C|² dA₀` with `σ` taken at
`h = 1`. The sets `C = {2}, {3}, {2, 3}` are the teeth 3, 4, 34. -/
def infoCoeff (g : Fin 4 → ℝ → ℝ) (C : Finset (Fin 4)) : ℝ :=
  ∫ s in upper, ext (g 0) s * ext (g 1) s * shearSq (ext (added g C)) s / s.2 ^ 2

/-- **The leading term of `I(1:2|H3)`, `I(1:2|H4)` and `I(1:2|H34)`, for profiles of any height.** On the
two null planes, at every small enough height `h`, the HRT surfaces exist, and
`(S_H1C + S_H2C - S_HC - S_H12C) / h⁴` at every small enough cutoff is within `η` of `infoCoeff g C`. -/
theorem info_leading (hN : 0 < N) (hg : TeethUpTo N g) :
    ∀ η > 0, ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁,
      (∀ I, (I ∈ regions ∨ {0, 1} ⊆ I) → ∃ S, IsHRT (edge g h 0 I) S) ∧
      ∀ C ∈ ({{2}, {3}, {2, 3}} : Finset (Finset (Fin 4))), ∀ S : Finset (Fin 4) → Surface,
        (∀ I, (I ∈ regions ∨ {0, 1} ⊆ I) → IsHRT (edge g h 0 I) (S I)) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((S (insert 0 C)).area ε ≠ ⊤ ∧ (S (insert 1 C)).area ε ≠ ⊤ ∧
          (S C).area ε ≠ ⊤ ∧ (S ({0, 1} ∪ C)).area ε ≠ ⊤) ∧
          |(((S (insert 0 C)).area ε).toReal + ((S (insert 1 C)).area ε).toReal
              - ((S C).area ε).toReal - ((S ({0, 1} ∪ C)).area ε).toReal) / h ^ 4
            - infoCoeff g C| ≤ η := by
  intro η hη
  have hT := hg.scaled hN
  obtain ⟨h₁, h1, H1⟩ := Extra.theorem2_full hT (η / N ^ 4) (by positivity)
  obtain ⟨h₂, h2, H2⟩ := (hrtGraphsExist hT).exists_hrt hT
  obtain ⟨h₃, h3, H3⟩ := Extra.exact_isHRT hT
  refine ⟨min h₁ (min h₂ h₃) / N, div_pos (lt_min h1 (lt_min h2 h3)) hN, fun h hh => ?_⟩
  have hl : N * h < min h₁ (min h₂ h₃) := by have := (lt_div_iff₀ hN).1 hh.2; linarith
  simp only [lt_min_iff] at hl
  have hNh : 0 < N * h := mul_pos hN hh.1
  refine ⟨fun I hI => ?_, fun C hC S hS => ?_⟩
  · rcases hI with hI | hI
    · obtain ⟨τ₁, t1, T⟩ := H2 (N * h) ⟨hNh, hl.2.1⟩
      obtain ⟨f, -, hf⟩ := T 0 ⟨le_rfl, t1.le⟩ I hI
      rw [edge_scaled hN] at hf
      exact ⟨_, hf⟩
    · have := (H3 (N * h) ⟨hNh, hl.2.2⟩ I hI).1
      rw [edge_scaled hN] at this
      exact ⟨_, this⟩
  have K := H1 (N * h) ⟨hNh, hl.1⟩ C hC S (by simpa only [edge_scaled hN] using hS)
  have hN' := hN.ne'
  have a (y) : added (scaled N g) C y = added g C y / N := by
    simp only [added, scaled, Finset.sum_div]
  have hsm : ContDiff ℝ ∞ (added g C) := by unfold added; exact ContDiff.sum fun i _ => hg.smooth i
  have hco : HasCompactSupport (added g C) := by
    have := added_compact hT C
    have e : added g C = fun y => N * added (scaled N g) C y := by
      funext y; rw [a]; field_simp
    rw [e]
    exact this.mul_left
  have e0 : (N * h) ^ 2 * ∫ s in upper, ext (scaled N g 0) s * ext (scaled N g 1) s *
      shearSq (baseGraph (scaled N g) (N * h) C) s / s.2 ^ 2 = h ^ 4 * infoCoeff g C := by
    rw [infoCoeff, ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext s
    have e (i) : ext (scaled N g i) s = N⁻¹ * ext (g i) s := congrFun (ext_div (g i) N) s
    have b : baseGraph (scaled N g) (N * h) C = fun s => -h * ext (added g C) s := by
      funext s
      have : ext (added (scaled N g) C) s = N⁻¹ * ext (added g C) s := by
        rw [show added (scaled N g) C = fun y => added g C y / N from funext a, ext_div]
      rw [baseGraph, this]
      field_simp
    have sq : shearSq (fun s => -h * ext (added g C) s) s = h ^ 2 * shearSq (ext (added g C)) s := by
      rw [shearSq, shear_smul (-h) (ext_contDiff hsm hco) s, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, shearSq]
      ring
    rw [e, e, b, sq]
    field_simp
  filter_upwards [K] with ε hε
  refine ⟨hε.1, ?_⟩
  have h4 : 0 < h ^ 4 := pow_pos hh.1 4
  have e2 : η / N ^ 4 * (N * h) ^ 4 = η * h ^ 4 := by
    field_simp
  have hb := hε.2
  rw [e0, e2] at hb
  have e3 (x : ℝ) : x / h ^ 4 - infoCoeff g C = (x - h ^ 4 * infoCoeff g C) / h ^ 4 := by
    have : h ^ 4 * infoCoeff g C / h ^ 4 = infoCoeff g C := mul_div_cancel_left₀ _ h4.ne'
    rw [sub_div, this]
  rw [e3, abs_div, abs_of_pos h4, div_le_iff₀ h4]
  exact hb

end scale

/-! ### Teeth 1 and 2 in the other order -/

/-- The same four teeth with the names 1 and 2 exchanged. -/
def swap12 (g : Fin 4 → ℝ → ℝ) : Fin 4 → ℝ → ℝ := ![g 1, g 0, g 2, g 3]

lemma swap12_zero (g : Fin 4 → ℝ → ℝ) : swap12 g 0 = g 1 := rfl
lemma swap12_one (g : Fin 4 → ℝ → ℝ) : swap12 g 1 = g 0 := rfl
lemma swap12_two (g : Fin 4 → ℝ → ℝ) : swap12 g 2 = g 2 := rfl
lemma swap12_three (g : Fin 4 → ℝ → ℝ) : swap12 g 3 = g 3 := rfl

lemma shearOverlap_swap12 (g : Fin 4 → ℝ → ℝ) : shearOverlap (swap12 g) = shearOverlap g := by
  simp only [shearOverlap, swap12]
  congr 1
  funext s
  show ext (g 1) s * ext (g 0) s * _ / _ = _
  rw [mul_comm (ext (g 1) s)]
  rfl

lemma TeethUpTo.swap12 {N : ℝ} {g : Fin 4 → ℝ → ℝ} (hg : TeethUpTo N g) : TeethUpTo N (swap12 g) := by
  have hs := hg.separated
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [hg.smooth 1, hg.smooth 0, hg.smooth 2, hg.smooth 3]
  · intro i; fin_cases i
    exacts [hg.compact 1, hg.compact 0, hg.compact 2, hg.compact 3]
  · intro i; fin_cases i
    exacts [hg.nonneg 1, hg.nonneg 0, hg.nonneg 2, hg.nonneg 3]
  · intro i; fin_cases i
    exacts [hg.le 1, hg.le 0, hg.le 2, hg.le 3]
  · intro i j hij
    have key : ∀ i : Fin 4, TwoTeeth.swap12 g i = g (Equiv.swap 0 1 i) := by
      intro i; fin_cases i <;> rfl
    simp only [key]
    exact hs ((Equiv.swap (0 : Fin 4) 1).injective.ne hij)

lemma swap12_ne_zero {g : Fin 4 → ℝ → ℝ} (h : ∀ i, g i ≠ 0) (i : Fin 4) : swap12 g i ≠ 0 := by
  fin_cases i
  exacts [h 1, h 0, h 2, h 3]

/-- The integral in (12) in closed form, for profiles of any height, in the order 2, 1, 3, 4. -/
theorem overlap_closed_upTo {N : ℝ} (hN : 0 < N) {g : Fin 4 → ℝ → ℝ} (hg : TeethUpTo N g)
    (hord : ∀ b ∈ tsupport (g 1), ∀ a ∈ tsupport (g 0), ∀ s ∈ tsupport (g 2), ∀ t ∈ tsupport (g 3),
      b < a ∧ a < s ∧ s < t) :
    shearOverlap g = 9 / (2 * Real.pi ^ 3) *
      ∫ q : ℝ × ℝ × ℝ × ℝ, g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2
        * (crossVal (1 / crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
          / ((q.2.2.1 - q.1) * (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1) * (q.2.2.2 - q.2.1)) ^ 2) := by
  rw [← shearOverlap_scaled hN hg, overlap_closed (hg.scaled hN)
    (by simpa only [tsupport_scaled_eq hN] using hord), ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  congr 1
  funext q
  have := hN.ne'
  simp only [scaled]
  field_simp

/-- The coefficient of `h⁴` in `Δ`, in closed form, for profiles of any height in the order 1, 2, 3, 4.
Here `a` is a point of tooth 2, `b` of tooth 1, `s` of tooth 3 and `t` of tooth 4. -/
theorem delta_closed_swap {N : ℝ} (hN : 0 < N) {g : Fin 4 → ℝ → ℝ} (hg : TeethUpTo N g)
    (hc : ∀ b ∈ tsupport (g 0), ∀ a ∈ tsupport (g 1), ∀ s ∈ tsupport (g 2), ∀ t ∈ tsupport (g 3),
      b < a ∧ a < s ∧ s < t) :
    -2 * shearOverlap g = -(9 / Real.pi ^ 3) * ∫ q : ℝ × ℝ × ℝ × ℝ,
      g 1 q.1 * g 0 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2
        * (crossVal (1 / crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
          / ((q.2.2.1 - q.1) * (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1) * (q.2.2.2 - q.2.1)) ^ 2) := by
  have e : -(9 / Real.pi ^ 3) = -2 * (9 / (2 * Real.pi ^ 3)) := by
    have := Real.pi_pos.ne'
    field_simp
  rw [← shearOverlap_swap12, overlap_closed_upTo hN hg.swap12 hc, e, mul_assoc]
  simp only [swap12_zero, swap12_one, swap12_two, swap12_three]

/-- Close teeth with values in `[0, N]`, in the order 2, 1, 3, 4, make the integral in (12) positive. -/
theorem overlap_pos_upTo {N : ℝ} (hN : 0 < N) {g : Fin 4 → ℝ → ℝ} (hg : TeethUpTo N g)
    (hne : ∀ i, g i ≠ 0) (hc : Close 1.2378 g) : 0 < shearOverlap g := by
  rw [← shearOverlap_scaled hN hg]
  refine mul_pos (by positivity) (overlap_pos_of_close (hg.scaled hN) (fun i e => hne i ?_) ?_)
  · funext y
    have := congrFun e y
    simpa [scaled, hN.ne'] using this
  · simpa only [Close, tsupport_scaled_eq hN] using hc

/-- **Main theorem for profiles of any height, with teeth 1 and 2 in either order.** Four single teeth,
1 and 2 to the left of 3, and 3 to the left of 4, with all cross-ratios at most `1.2378`, give the
violation. -/
theorem violation_of_close_profiles {N : ℝ} (hN : 0 < N) {g : Fin 4 → ℝ → ℝ} (hg : TeethUpTo N g)
    (h1 : ∀ i, IsSingleTooth (g i)) (hc : Close 1.2378 g ∨ Close 1.2378 (swap12 g)) :
    ViolatesNearNullUpTo N g := by
  refine violatesNearNullUpTo_of_overlap_pos hN hg ?_
  rcases hc with hc | hc
  · exact overlap_pos_upTo hN hg (fun i => (h1 i).ne_zero) hc
  · rw [← shearOverlap_swap12]
    exact overlap_pos_upTo hN hg.swap12 (swap12_ne_zero fun i => (h1 i).ne_zero) hc

end CleanHRT.TwoTeeth
