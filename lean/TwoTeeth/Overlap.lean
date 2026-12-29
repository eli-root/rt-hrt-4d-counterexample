import TwoTeeth.Fubini
import TwoTeeth.Kernel
import TwoTeeth.Targets

/-!
# T2, and the overlap integral for the teeth of T3 and T4

`Close c g` says that teeth 3 and 4 are close to each other compared with their distance to teeth 1
and 2, in terms of the cross-ratio.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT

/-- **T2, in the largest range covered here.** Four teeth in the order 2, 1, 3, 4 whose points all
have cross-ratio at most `1.2378` make the integral in (12) positive. -/
theorem overlap_pos_of_close {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (hne : ∀ i, g i ≠ 0)
    (hc : Close 1.2378 g) : 0 < shearOverlap g := by
  refine overlap_pos hg hne fun a ha b hb s hs t ht => ?_
  obtain ⟨hba, has, hst, hX⟩ := hc b hb a ha s hs t ht
  refine pointKernel_pos hba has hst ?_
  rwa [crossRatio, div_le_iff₀ (mul_pos (by linarith) (by linarith))]

/-- **The integral in (12) in closed form**, for teeth in the order 2, 1, 3, 4: an average over one
point `a, b, s, t` in each of the teeth 1, 2, 3, 4 of an explicit function of the cross-ratio, with
the weight `1 / ((s - a)(t - a)(s - b)(t - b))²`. -/
theorem overlap_closed {g : Fin 4 → ℝ → ℝ} (hg : Teeth g)
    (hord : ∀ b ∈ tsupport (g 1), ∀ a ∈ tsupport (g 0), ∀ s ∈ tsupport (g 2), ∀ t ∈ tsupport (g 3),
      b < a ∧ a < s ∧ s < t) :
    shearOverlap g = 9 / (2 * Real.pi ^ 3) *
      ∫ q : ℝ × ℝ × ℝ × ℝ, g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2
        * (crossVal (1 / crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
          / ((q.2.2.1 - q.1) * (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1) * (q.2.2.2 - q.2.1)) ^ 2) := by
  rw [overlap_eq hg, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  by_cases hq : g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 = 0
  · simp only [hq, zero_mul, mul_zero]
  have h := hq
  simp only [mul_eq_zero, not_or] at h
  obtain ⟨hba, has, hst⟩ := hord _ (subset_tsupport _ h.1.1.2) _ (subset_tsupport _ h.1.1.1)
    _ (subset_tsupport _ h.1.2) _ (subset_tsupport _ h.2)
  have hp := Real.pi_pos.ne'
  have e1 : q.2.2.1 - q.1 ≠ 0 := by linarith
  have e2 : q.2.2.2 - q.1 ≠ 0 := by linarith
  have e3 : q.2.2.1 - q.2.1 ≠ 0 := by linarith
  have e4 : q.2.2.2 - q.2.1 ≠ 0 := by linarith
  simp only [pointKernel_closed hba has hst]
  field_simp
  ring

lemma Close.mono {c d : ℝ} {g : Fin 4 → ℝ → ℝ} (h : Close c g) (hcd : c ≤ d) : Close d g := by
  intro b hb a ha s hs t ht
  obtain ⟨hba, has, hst, hX⟩ := h b hb a ha s hs t ht
  exact ⟨hba, has, hst, hX.trans (mul_le_mul_of_nonneg_right hcd
    (mul_nonneg (by linarith) (by linarith)))⟩

theorem T2_holds : T2 (6 / 5) :=
  ⟨by norm_num, fun _ hg hne hc => overlap_pos_of_close hg hne (hc.mono (by norm_num))⟩

theorem T2_holds_wide : T2 1.2378 :=
  ⟨by norm_num, fun _ hg hne hc => overlap_pos_of_close hg hne hc⟩

/-- A simple sufficient condition for closeness. -/
lemma close_of_gap {c : ℝ} (hc : 1 ≤ c) {b a s t : ℝ} (hba : b < a) (has : a < s) (hst : s < t)
    (h : t - s ≤ (c - 1) * (s - a)) : (t - a) * (s - b) ≤ c * ((t - b) * (s - a)) := by
  have h1 : (t - s) * (a - b) ≤ (c - 1) * (s - a) * (t - b) :=
    mul_le_mul h (by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
  nlinarith

lemma IsSingleTooth.ne_zero {f : ℝ → ℝ} (h : IsSingleTooth f) : f ≠ 0 := by
  obtain ⟨a, b, hab, H⟩ := h
  intro e
  have := (H ((a + b) / 2)).2 ⟨by linarith, by linarith⟩
  simp [e] at this

/-- Teeth 3 and 4 are neighbours: no tooth is present between them. -/
theorem nothing_between {c : ℝ} {g : Fin 4 → ℝ → ℝ} (hne : ∀ i, g i ≠ 0) (hc : Close c g) {y : ℝ}
    (h3 : ∀ s ∈ tsupport (g 2), s < y) (h4 : ∀ t ∈ tsupport (g 3), y < t) (i : Fin 4) :
    g i y = 0 := by
  have ne : ∀ i, (tsupport (g i)).Nonempty := fun i => by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (hne i)
    exact ⟨x, subset_tsupport _ hx⟩
  obtain ⟨b, hb⟩ := ne 1
  obtain ⟨a, ha⟩ := ne 0
  obtain ⟨s, hs⟩ := ne 2
  obtain ⟨t, ht⟩ := ne 3
  by_contra h
  have hy := subset_tsupport (g i) h
  fin_cases i
  · exact absurd (h3 s hs) (not_lt.2 (hc b hb y hy s hs t ht).2.1.le)
  · have := hc y hy a ha s hs t ht
    exact absurd (h3 s hs) (not_lt.2 (this.1.trans this.2.1).le)
  · exact lt_irrefl _ (h3 y hy)
  · exact lt_irrefl _ (h4 y hy)

/-! ### T4: the numbers -/

lemma tsupport_bumpAt {c r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ tsupport (bumpAt c r hr)) :
    |y - c| ≤ r := by
  rw [bumpAt, ContDiffBump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hy
  exact hy

lemma bumpAt_single (c r : ℝ) (hr : 0 < r) : IsSingleTooth (bumpAt c r hr) := by
  refine ⟨c - r, c + r, by linarith, fun y => ?_⟩
  have h0 : 0 ≤ bumpAt c r hr y := ContDiffBump.nonneg _
  have : y ∈ Function.support (bumpAt c r hr) ↔ y ∈ Metric.ball c r := by
    rw [bumpAt, ContDiffBump.support_eq]
  rw [Function.mem_support, Metric.mem_ball, Real.dist_eq, abs_lt] at this
  rw [h0.lt_iff_ne', this, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem fourTeeth_single (i : Fin 4) : IsSingleTooth (fourTeeth i) := by
  fin_cases i
  all_goals exact bumpAt_single _ _ (by norm_num)

theorem fourTeeth_teeth : Teeth fourTeeth := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> exact ContDiffBump.contDiff _
  · intro i; fin_cases i <;> exact ContDiffBump.hasCompactSupport _
  · intro i y; fin_cases i <;> exact ContDiffBump.nonneg _
  · intro i y; fin_cases i <;> exact ContDiffBump.le_one _
  · intro i j hij
    rw [disjoint_left]
    intro y hi hj
    fin_cases i <;> fin_cases j <;> simp [fourTeeth] at hi hj hij
    all_goals
      have H := tsupport_bumpAt _ hi
      have G := tsupport_bumpAt _ hj
      rw [abs_le] at H G
      linarith

theorem fourTeeth_close : Close (6 / 5) fourTeeth := by
  intro b hb a ha s hs t ht
  have hb := abs_le.1 (tsupport_bumpAt (c := -2) (r := 1 / 4) (by norm_num) hb)
  have ha := abs_le.1 (tsupport_bumpAt (c := -1) (r := 1 / 4) (by norm_num) ha)
  have hs := abs_le.1 (tsupport_bumpAt (c := 1) (r := 1 / 10) (by norm_num) hs)
  have ht := abs_le.1 (tsupport_bumpAt (c := 5 / 4) (r := 1 / 10) (by norm_num) ht)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have h1 : (t - s) * (a - b) ≤ 0.45 * 1.5 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have h2 : 2.9 * 1.65 ≤ (t - b) * (s - a) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  nlinarith

theorem fourTeeth_overlap_pos : 0 < shearOverlap fourTeeth :=
  T2_holds.2 _ fourTeeth_teeth (fun i => (fourTeeth_single i).ne_zero) fourTeeth_close

/-! ### T3: narrow teeth -/

section narrow
variable {φ : ℝ → ℝ} {s₀ κ δ : ℝ}

lemma tsupport_scaled (hφ : tsupport φ ⊆ Icc (-1) 1) (hδ : 0 < δ) (k : ℝ) {y : ℝ}
    (hy : y ∈ tsupport fun y => φ ((y - s₀) / δ - k)) :
    s₀ + (k - 1) * δ ≤ y ∧ y ≤ s₀ + (k + 1) * δ := by
  have hsub : tsupport (fun y => φ ((y - s₀) / δ - k)) ⊆ (fun y => (y - s₀) / δ - k) ⁻¹' Icc (-1) 1 :=
    closure_minimal (fun x hx => hφ (subset_tsupport φ hx)) (isClosed_Icc.preimage (by fun_prop))
  obtain ⟨h1, h2⟩ := hsub hy
  have h1 : -1 ≤ (y - s₀) / δ - k := h1
  have h2 : (y - s₀) / δ - k ≤ 1 := h2
  have e : (y - s₀) / δ * δ = y - s₀ := div_mul_cancel₀ _ hδ.ne'
  constructor <;> nlinarith

lemma scaled_smooth (h : ContDiff ℝ ∞ φ) (k : ℝ) : ContDiff ℝ ∞ fun y => φ ((y - s₀) / δ - k) := by
  fun_prop

lemma scaled_compact (hφ : tsupport φ ⊆ Icc (-1) 1) (hδ : 0 < δ) (k : ℝ) :
    HasCompactSupport fun y => φ ((y - s₀) / δ - k) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    fun _ hy => tsupport_scaled hφ hδ k hy

lemma scaled_single (h : IsSingleTooth φ) (hδ : 0 < δ) (k : ℝ) :
    IsSingleTooth fun y => φ ((y - s₀) / δ - k) := by
  obtain ⟨a, b, hab, H⟩ := h
  refine ⟨s₀ + (a + k) * δ, s₀ + (b + k) * δ, by nlinarith, fun y => ?_⟩
  have e : (y - s₀) / δ * δ = y - s₀ := div_mul_cancel₀ _ hδ.ne'
  rw [H, mem_Ioo, mem_Ioo, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hδ, div_lt_iff₀ hδ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end narrow

/-- For the teeth of T3: admissible, single, and as close as we like, once `δ` is small. -/
theorem narrowPair_close {g₁ g₂ φ : ℝ → ℝ} {s₀ κ c : ℝ} (hc : 1 < c)
    (H : ∀ f ∈ ({g₁, g₂, φ} : Set (ℝ → ℝ)), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ IsSingleTooth f)
    (hφ : tsupport φ ⊆ Icc (-1) 1) (hκ : 2 < κ)
    (hord : ∀ b ∈ tsupport g₂, ∀ a ∈ tsupport g₁, b < a ∧ a < s₀) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Teeth (narrowPair g₁ g₂ φ s₀ κ δ) ∧
      (∀ i, IsSingleTooth (narrowPair g₁ g₂ φ s₀ κ δ i)) ∧ Close c (narrowPair g₁ g₂ φ s₀ κ δ) := by
  obtain ⟨m1, c1, r1, S1⟩ := H g₁ (by simp)
  obtain ⟨m2, c2, r2, S2⟩ := H g₂ (by simp)
  obtain ⟨m3, c3, r3, S3⟩ := H φ (by simp)
  have ne : ∀ f : ℝ → ℝ, IsSingleTooth f → (tsupport f).Nonempty := fun f hf => by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hf.ne_zero
    exact ⟨x, subset_tsupport f hx⟩
  obtain ⟨b₀, hb₀⟩ := ne _ S2
  obtain ⟨A, hA, hmax⟩ := c1.isCompact.exists_isMaxOn (ne _ S1) continuousOn_id
  have hmax : ∀ a ∈ tsupport g₁, a ≤ A := fun a ha => hmax ha
  have hAs : A < s₀ := (hord b₀ hb₀ A hA).2
  -- the smallness conditions
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < (s₀ - A) / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  have hq : 0 < (c - 1) * ((s₀ - A) / 2) / (κ + 2) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < (c - 1) * ((s₀ - A) / 2) / (κ + 2) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hq)
  filter_upwards [e1, e2, self_mem_nhdsWithin] with δ d1 d2 d0
  have d0 : 0 < δ := d0
  have hz : (fun y => φ ((y - s₀) / δ)) = fun y => φ ((y - s₀) / δ - 0) := by simp
  -- positions
  have p3 : ∀ y ∈ tsupport (fun y => φ ((y - s₀) / δ)), s₀ - δ ≤ y ∧ y ≤ s₀ + δ := by
    intro y hy
    rw [hz] at hy
    have := tsupport_scaled hφ d0 0 hy
    constructor <;> linarith [this.1, this.2]
  have p4 : ∀ y ∈ tsupport (fun y => φ ((y - s₀) / δ - κ)),
      s₀ + (κ - 1) * δ ≤ y ∧ y ≤ s₀ + (κ + 1) * δ := fun y hy => tsupport_scaled hφ d0 κ hy
  have hκδ : δ < (κ - 1) * δ := by nlinarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact m1
    · exact m2
    · show ContDiff ℝ ∞ fun y => φ ((y - s₀) / δ)
      rw [hz]; exact scaled_smooth m3 0
    · exact scaled_smooth m3 κ
  · intro i
    fin_cases i
    · exact c1
    · exact c2
    · show HasCompactSupport fun y => φ ((y - s₀) / δ)
      rw [hz]; exact scaled_compact hφ d0 0
    · exact scaled_compact hφ d0 κ
  · intro i y
    fin_cases i
    exacts [(r1 y).1, (r2 y).1, (r3 _).1, (r3 _).1]
  · intro i y
    fin_cases i
    exacts [(r1 y).2, (r2 y).2, (r3 _).2, (r3 _).2]
  · have key : ∀ i j : Fin 4, i < j → Disjoint (tsupport (narrowPair g₁ g₂ φ s₀ κ δ i))
        (tsupport (narrowPair g₁ g₂ φ s₀ κ δ j)) := by
      intro i j hij
      rw [disjoint_left]
      intro y hi hj
      fin_cases i <;> fin_cases j <;> simp [narrowPair] at hi hj hij
      · exact lt_irrefl _ (hord y hj y hi).1
      · have := p3 y hj; have := hmax y hi; linarith
      · have := p4 y hj; have := hmax y hi; linarith
      · have := p3 y hj; have := (hord y hi A hA).1; linarith
      · have := p4 y hj; have := (hord y hi A hA).1; linarith
      · have := p4 y hj; have := p3 y hi; linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    exacts [key i j h, (key j i h).symm]
  · intro i
    fin_cases i
    · exact S1
    · exact S2
    · show IsSingleTooth fun y => φ ((y - s₀) / δ)
      rw [hz]; exact scaled_single S3 d0 0
    · exact scaled_single S3 d0 κ
  · intro b hb a ha s hs t ht
    have hs := p3 s hs
    have ht := p4 t ht
    have hba := (hord b hb a ha).1
    have haA := hmax a ha
    have has : a < s := by linarith
    have hst : s < t := by linarith
    refine ⟨hba, has, hst, close_of_gap hc.le hba has hst ?_⟩
    rw [lt_div_iff₀ (by linarith)] at d2
    have : (c - 1) * ((s₀ - A) / 2) ≤ (c - 1) * (s - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

end CleanHRT.TwoTeeth
