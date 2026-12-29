import Mathlib

/-! One-dimensional part of the change of cutoff: a half-line cut at `R = 1/ε` (and at `ε`), with the end
displaced by `M ζ`, in the coordinate `ζ = 1/z`. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT.Mixed

/-- `1` on `p`, `0` off it. -/
def ch (p : Prop) : ℝ := by classical exact if p then 1 else 0

lemma ch_t {p : Prop} (h : p) : ch p = 1 := by simp [ch, h]
lemma ch_f {p : Prop} (h : ¬ p) : ch p = 0 := by simp [ch, h]
lemma ch_nonneg (p : Prop) : 0 ≤ ch p := by unfold ch; split_ifs <;> norm_num
lemma ch_le (p : Prop) : ch p ≤ 1 := by unfold ch; split_ifs <;> norm_num
lemma ch_sub_le (p q : Prop) : |ch p - ch q| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [ch_nonneg p, ch_le p, ch_nonneg q, ch_le q]
lemma ch_sub_le' {p q r : Prop} (h : ¬ r → (p ↔ q)) : |ch p - ch q| ≤ ch r := by
  by_cases hr : r
  · rw [ch_t hr]; exact ch_sub_le p q
  · rw [ch_f hr, show ch p = ch q from congrArg ch (propext (h hr))]; simp
lemma ch_measurable {α} [MeasurableSpace α] {p : α → Prop} (h : MeasurableSet {a | p a}) :
    Measurable fun a => ch (p a) := by
  have : (fun a => ch (p a)) = {a | p a}.indicator fun _ => (1:ℝ) := by
    funext a; by_cases ha : p a
    · rw [ch_t ha, indicator_of_mem (by exact ha)]
    · rw [ch_f ha, indicator_of_notMem (by exact ha)]
  rw [this]; exact measurable_const.indicator h

lemma ch_Icc (a b x : ℝ) : ch (x ∈ Icc a b) = (Icc a b).indicator (fun _ => (1:ℝ)) x := by
  by_cases h : x ∈ Icc a b
  · rw [ch_t h, indicator_of_mem h]
  · rw [ch_f h, indicator_of_notMem h]

lemma ch_Icc_int (a b : ℝ) : Integrable fun x => ch (x ∈ Icc a b) := by
  simp only [ch_Icc]
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))

lemma ch_Icc_integral {a b : ℝ} (h : a ≤ b) : ∫ x, ch (x ∈ Icc a b) = b - a := by
  simp only [ch_Icc]
  rw [integral_indicator measurableSet_Icc]
  simp [h]

/-- `∫ (1(η ≤ J) - 1(η ≤ 0)) dη = J`. -/
lemma integral_step (J : ℝ) : ∫ η, (ch (η ≤ J) - ch (η ≤ 0)) = J := by
  rcases le_total 0 J with h | h
  · have e : (fun η => ch (η ≤ J) - ch (η ≤ 0)) = (Ioc 0 J).indicator fun _ => (1:ℝ) := by
      funext η
      by_cases h1 : η ≤ 0
      · rw [ch_t h1, ch_t (h1.trans h), indicator_of_notMem (fun H : η ∈ Ioc _ _ => absurd H.1 (not_lt.2 h1))]; ring
      · by_cases h2 : η ≤ J
        · rw [ch_f h1, ch_t h2, indicator_of_mem (show η ∈ Ioc 0 J from ⟨not_le.1 h1, h2⟩)]; ring
        · rw [ch_f h1, ch_f h2, indicator_of_notMem (fun H : η ∈ Ioc _ _ => h2 H.2)]; ring
    rw [e, integral_indicator measurableSet_Ioc]; simp [h]
  · have e : (fun η => ch (η ≤ J) - ch (η ≤ 0)) = (Ioc J 0).indicator fun _ => (-1:ℝ) := by
      funext η
      by_cases h1 : η ≤ J
      · rw [ch_t h1, ch_t (h1.trans h), indicator_of_notMem (fun H : η ∈ Ioc _ _ => absurd H.1 (not_lt.2 h1))]; ring
      · by_cases h2 : η ≤ 0
        · rw [ch_f h1, ch_t h2, indicator_of_mem (show η ∈ Ioc J 0 from ⟨not_le.1 h1, h2⟩)]; ring
        · rw [ch_f h1, ch_f h2, indicator_of_notMem (fun H : η ∈ Ioc _ _ => h2 H.2)]; ring
    rw [e, integral_indicator measurableSet_Ioc]; simp [h]

/-- The displaced cut in `ζ`. -/
def cutp (M : ℝ → ℝ) (ε ζ : ℝ) : Prop := ζ - M ζ ≤ 1 / ε ∧ ε ≤ ζ - M ζ

lemma cutp_measurable {M : ℝ → ℝ} (hM : Measurable M) (ε : ℝ) : MeasurableSet {ζ | cutp M ε ζ} :=
  (measurableSet_le (measurable_id.sub hM) measurable_const).inter
    (measurableSet_le measurable_const (measurable_id.sub hM))

/-- Uniform bound for one line. -/
lemma line_bound {M : ℝ → ℝ} {k : ℝ} (hk : ∀ ζ > 0, |M ζ| ≤ k) (ε : ℝ) :
    |∫ ζ in Ioi 0, (ch (cutp M ε ζ) - ch (cutp (fun _ => 0) ε ζ))| ≤ 4 * k := by
  have k0 : 0 ≤ k := (abs_nonneg _).trans (hk 1 one_pos)
  let G : ℝ → ℝ := fun ζ => ch (ζ ∈ Icc (1/ε - k) (1/ε + k)) + ch (ζ ∈ Icc (ε - k) (ε + k))
  have iG : Integrable G := (ch_Icc_int _ _).add (ch_Icc_int _ _)
  have b := norm_integral_le_of_norm_le (f := fun ζ => ch (cutp M ε ζ) - ch (cutp (fun _ => 0) ε ζ))
    (iG.integrableOn (s := Ioi 0)) ?_
  · refine (show |_| ≤ _ from b).trans ((setIntegral_le_integral iG
      (.of_forall fun x => add_nonneg (ch_nonneg _) (ch_nonneg _))).trans_eq ?_)
    change ∫ ζ, (ch (ζ ∈ Icc (1/ε - k) (1/ε + k)) + ch (ζ ∈ Icc (ε - k) (ε + k))) = _
    rw [integral_add (ch_Icc_int _ _) (ch_Icc_int _ _), ch_Icc_integral (by linarith),
      ch_Icc_integral (by linarith)]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    have h := abs_le.1 (hk ζ hζ)
    refine (ch_sub_le' (r := ζ ∈ Icc (1/ε - k) (1/ε + k) ∨ ζ ∈ Icc (ε - k) (ε + k)) ?_).trans ?_
    · intro hr
      push Not at hr
      obtain ⟨h1, h2⟩ := hr
      simp only [mem_Icc, not_and_or, not_le] at h1 h2
      unfold cutp
      constructor
      · rintro ⟨a, b⟩
        constructor
        · rcases h1 with h1 | h1 <;> linarith
        · rcases h2 with h2 | h2 <;> linarith
      · rintro ⟨a, b⟩
        constructor
        · rcases h1 with h1 | h1 <;> linarith
        · rcases h2 with h2 | h2 <;> linarith
    · by_cases a : ζ ∈ Icc (1/ε - k) (1/ε + k)
      · rw [ch_t (Or.inl a)]
        change _ ≤ ch _ + ch _
        rw [ch_t a]; linarith [ch_nonneg (ζ ∈ Icc (ε - k) (ε + k))]
      · by_cases b : ζ ∈ Icc (ε - k) (ε + k)
        · rw [ch_t (Or.inr b)]
          change _ ≤ ch _ + ch _
          rw [ch_t b]; linarith [ch_nonneg (ζ ∈ Icc (1/ε - k) (1/ε + k))]
        · rw [ch_f (by tauto)]
          exact add_nonneg (ch_nonneg _) (ch_nonneg _)

lemma inv_atTop : Tendsto (fun ε : ℝ => 1/ε) (𝓝[>] 0) atTop := by
  simpa only [one_div] using tendsto_inv_nhdsGT_zero

/-- The end at `ζ = 1/ε`. -/
lemma line_bot {M : ℝ → ℝ} {J k : ℝ} (hM : Measurable M) (hk : ∀ ζ > 0, |M ζ| ≤ k)
    (hJ : Tendsto M atTop (𝓝 J)) :
    Tendsto (fun ε => ∫ ζ in Ioi 0, (ch (ζ - M ζ ≤ 1/ε) - ch (ζ ≤ 1/ε))) (𝓝[>] 0) (𝓝 J) := by
  have e (ε : ℝ) : ∫ ζ in Ioi 0, (ch (ζ - M ζ ≤ 1/ε) - ch (ζ ≤ 1/ε))
      = ∫ η, (Ioi 0).indicator (fun ζ => ch (ζ - M ζ ≤ 1/ε) - ch (ζ ≤ 1/ε)) (1/ε + η) := by
    rw [integral_add_left_eq_self (fun x => (Ioi 0).indicator
      (fun ζ => ch (ζ - M ζ ≤ 1/ε) - ch (ζ ≤ 1/ε)) x) (1/ε), integral_indicator measurableSet_Ioi]
  simp only [e]
  rw [← integral_step J]
  refine tendsto_integral_filter_of_dominated_convergence (fun η => ch (η ∈ Icc (-k) k))
    (.of_forall fun ε => ?_) (.of_forall fun ε => .of_forall fun η => ?_) (ch_Icc_int _ _) ?_
  · have m1 : Measurable fun ζ => ch (ζ - M ζ ≤ 1/ε) - ch (ζ ≤ 1/ε) :=
      (ch_measurable (measurableSet_le (measurable_id.sub hM) measurable_const)).sub
        (ch_measurable (measurableSet_le measurable_id measurable_const))
    exact ((m1.indicator measurableSet_Ioi).comp (measurable_const_add (1/ε))).aestronglyMeasurable
  · by_cases h : (1/ε + η) ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem h]
      have h1 : -k ≤ M (1/ε + η) ∧ M (1/ε + η) ≤ k := abs_le.1 (hk (1/ε + η) h)
      refine ch_sub_le' fun hr => ?_
      simp only [mem_Icc, not_and_or, not_le] at hr
      constructor <;> intro <;> rcases hr with hr | hr <;> linarith
    · rw [indicator_of_notMem h, norm_zero]; exact ch_nonneg _
  · have h0 : ∀ᵐ η : ℝ, η ≠ J := by simp [ae_iff, measure_singleton]
    filter_upwards [h0] with η hη
    have t : Tendsto (fun ε : ℝ => 1/ε + η) (𝓝[>] 0) atTop := tendsto_atTop_add_const_right _ _ inv_atTop
    have tM := hJ.comp t
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hη with h | h
    · filter_upwards [t.eventually (eventually_gt_atTop 0), tM.eventually (lt_mem_nhds h)] with ε h1 h2
      rw [indicator_of_mem (show 1/ε + η ∈ Ioi (0:ℝ) from h1), ch_t h.le,
        ch_t (show 1/ε + η - M (1/ε + η) ≤ 1/ε by simp only [Function.comp] at h2; linarith)]
      congr 2
      exact propext ⟨fun a : η ≤ 0 => by linarith, fun a : 1/ε + η ≤ 1/ε => by linarith⟩
    · filter_upwards [t.eventually (eventually_gt_atTop 0), tM.eventually (gt_mem_nhds h)] with ε h1 h2
      rw [indicator_of_mem (show 1/ε + η ∈ Ioi (0:ℝ) from h1), ch_f (not_le.2 h),
        ch_f (show ¬ 1/ε + η - M (1/ε + η) ≤ 1/ε by simp only [Function.comp] at h2; linarith)]
      congr 2
      exact propext ⟨fun a : η ≤ 0 => by linarith, fun a : 1/ε + η ≤ 1/ε => by linarith⟩

/-- The end at `ζ = ε`. -/
lemma line_top {M : ℝ → ℝ} {k : ℝ} (hM : Measurable M) (hk : ∀ ζ > 0, |M ζ| ≤ k)
    (h2 : ∀ ζ > 0, M ζ < ζ) :
    Tendsto (fun ε => ∫ ζ in Ioi 0, (ch (ζ - M ζ < ε) - ch (ζ < ε))) (𝓝[>] 0) (𝓝 0) := by
  suffices H : Tendsto (fun ε => ∫ ζ in Ioi 0, (ch (ζ - M ζ < ε) - ch (ζ < ε))) (𝓝[>] 0)
      (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) by simpa using H
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)
  refine tendsto_integral_filter_of_dominated_convergence (fun η => ch (η ∈ Icc (-k) (1+k)))
    (.of_forall fun ε => ?_) (hlt.mono fun ε h1 => ?_) (ch_Icc_int _ _).integrableOn ?_
  · exact ((ch_measurable (measurableSet_lt (measurable_id.sub hM) measurable_const)).sub
        (ch_measurable (measurableSet_lt measurable_id measurable_const))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    have h0 : 0 < ζ := hζ
    have h := abs_le.1 (hk ζ hζ)
    refine ch_sub_le' fun hr => ?_
    simp only [mem_Icc, not_and_or, not_le] at hr
    constructor <;> intro <;> rcases hr with hr | hr <;> linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    have h0 : 0 < ζ := hζ
    have h1 : 0 < ζ - M ζ := by linarith [h2 ζ hζ]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h0),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h1)] with ε a b
    rw [ch_f (not_lt.2 a.le), ch_f (not_lt.2 b.le)]; ring

/-- The displacement of the two ends contributes `lim M` in the limit. -/
theorem line_limit {M : ℝ → ℝ} {J k : ℝ} (hM : Measurable M) (hk : ∀ ζ > 0, |M ζ| ≤ k)
    (h2 : ∀ ζ > 0, M ζ < ζ) (hJ : Tendsto M atTop (𝓝 J)) :
    Tendsto (fun ε => ∫ ζ in Ioi 0, (ch (cutp M ε ζ) - ch (cutp (fun _ => 0) ε ζ)))
      (𝓝[>] 0) (𝓝 J) := by
  have H := (line_bot hM hk hJ).sub (line_top hM hk h2)
  rw [sub_zero] at H
  refine H.congr' ?_
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)
  filter_upwards [hlt, self_mem_nhdsWithin] with ε h1 h0
  have h0 : 0 < ε := h0
  have h3 : 1 < 1/ε := by rw [lt_div_iff₀ h0]; linarith
  -- both integrands are bounded, with support in a bounded set
  have k0 : 0 ≤ k := (abs_nonneg _).trans (hk 1 one_pos)
  have i1 : IntegrableOn (fun ζ => ch (ζ - M ζ ≤ 1/ε) - ch (ζ ≤ 1/ε)) (Ioi 0) := by
    refine ((ch_Icc_int (-k) (1/ε+k)).integrableOn).mono' ?_ ?_
    · exact ((ch_measurable (measurableSet_le (measurable_id.sub hM) measurable_const)).sub
        (ch_measurable (measurableSet_le measurable_id measurable_const))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
      have hz : 0 < ζ := hζ
      have h := abs_le.1 (hk ζ hζ)
      refine ch_sub_le' fun hr => ?_
      simp only [mem_Icc, not_and_or, not_le] at hr
      constructor <;> intro <;> rcases hr with hr | hr <;> linarith
  have i2 : IntegrableOn (fun ζ => ch (ζ - M ζ < ε) - ch (ζ < ε)) (Ioi 0) := by
    refine ((ch_Icc_int (-k) (ε+k)).integrableOn).mono' ?_ ?_
    · exact ((ch_measurable (measurableSet_lt (measurable_id.sub hM) measurable_const)).sub
        (ch_measurable (measurableSet_lt measurable_id measurable_const))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
      have hz : 0 < ζ := hζ
      have h := abs_le.1 (hk ζ hζ)
      refine ch_sub_le' fun hr => ?_
      simp only [mem_Icc, not_and_or, not_le] at hr
      constructor <;> intro <;> rcases hr with hr | hr <;> linarith
  rw [← integral_sub i1 i2]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  have key (x : ℝ) : ch (x ≤ 1/ε) - ch (x < ε) = ch (x ≤ 1/ε ∧ ε ≤ x) := by
    by_cases a : x < ε
    · rw [ch_t a, ch_t (by linarith), ch_f (fun H => absurd H.2 (not_le.2 a))]; ring
    · by_cases b : x ≤ 1/ε
      · rw [ch_f a, ch_t b, ch_t ⟨b, not_lt.1 a⟩]; ring
      · rw [ch_f a, ch_f b, ch_f (fun H => b H.1)]; ring
  have k1 := key (ζ - M ζ)
  have k2 := key ζ
  simp only [cutp, sub_zero]
  linarith

/-- `dz/z² = dζ` for `ζ = 1/z`. -/
lemma inv_subst (F : ℝ → ℝ) : ∫ z in Ioi (0:ℝ), F (1/z) * (z^2)⁻¹ = ∫ ζ in Ioi (0:ℝ), F ζ := by
  rw [← integral_comp_rpow_Ioi F (p := -1) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have h : (0:ℝ) < z := hz
  have e1 : z ^ ((-1:ℝ) - 1) = (z^2)⁻¹ := by
    rw [show ((-1:ℝ) - 1) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg h.le, Real.rpow_natCast]
  simp only [e1, Real.rpow_neg_one, abs_neg, abs_one, one_mul, smul_eq_mul, one_div]
  ring

end CleanHRT.Mixed
