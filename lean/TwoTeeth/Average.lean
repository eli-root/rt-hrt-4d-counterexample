import TwoTeeth.Fubini
import TwoTeeth.Kernel

/-!
# An averaged criterion: not every cross-ratio has to be close to 1

The kernel for point teeth has the sign of `crossVal (1 / X)`, `X` the cross-ratio, and this is
negative for `1.238 ≤ X ≤ 2`. Here it is bounded below by the straight line `10 (6/5 - X)`. So the
integral in (12) is positive as soon as `6/5 - X` has a positive average over the four teeth, with
the weight `1 / ((s - a)(t - a)(s - b)(t - b))²` of the kernel. Single points of the teeth may well
have a larger cross-ratio.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT

/-! ### A straight line below the kernel -/

namespace Average

/-- Lower bound for `-log (1 - U)`, good for small `U`. -/
lemma neg_log_ge_div {U : ℝ} (h0 : 0 ≤ U) (h1 : U < 1) : 2 * U / (2 - U) ≤ -Real.log (1 - U) := by
  have h2 : 0 < 1 - U := sub_pos.2 h1
  have h3 := Real.le_log_one_add_of_nonneg (div_nonneg h0 h2.le)
  have e1 : 1 + U / (1 - U) = (1 - U)⁻¹ := by field_simp; ring
  have e2 : 2 * (U / (1 - U)) / (U / (1 - U) + 2) = 2 * U / (2 - U) := by
    have h4 : 2 - U ≠ 0 := by linarith
    have h5 : U / (1 - U) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rwa [e1, e2, Real.log_inv] at h3

/-- Lower bound for `-log (1 - U)`: the tangent line at `U = 4 / 5`. -/
lemma neg_log_ge_line {U : ℝ} (h1 : U < 1) : 5 * U - 2.391 ≤ -Real.log (1 - U) := by
  have h2 : 0 < 1 - U := sub_pos.2 h1
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 5 * (1 - U) by positivity)
  rw [Real.log_mul (by norm_num) h2.ne'] at h3
  linarith [Real.log_five_gt_d9]

/-- The numerator of `crossVal U - 10 (6 / 5 - 1 / U)`. -/
lemma line_num_nonneg {U : ℝ} (h0 : 0 < U) (h1 : U < 1) :
    0 ≤ (48 + 48 * U ^ 6 - 18 * U - 18 * U ^ 5) * -Real.log (1 - U)
      + 6 * U ^ 5 * (8 * U - 3) * Real.log U
      - 48 * U + 114 * U ^ 2 - 151 * U ^ 3 - 6 * U ^ 4 - 48 * U ^ 5 := by
  have ha := Radial.coef_nonneg h0.le h1.le
  have hl : 1 - U⁻¹ ≤ Real.log U := Real.one_sub_inv_le_log_of_pos h0
  have hb : 3 / 8 ≤ U →
      6 * U ^ 4 * (8 * U - 3) * (U - 1) ≤ 6 * U ^ 5 * (8 * U - 3) * Real.log U := by
    intro h
    have h3 : 0 ≤ 6 * U ^ 5 * (8 * U - 3) := mul_nonneg (by positivity) (by linarith)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl h3)
    field_simp
  rcases le_total U (2 / 3) with h2 | h2
  · have h3 : 0 < 2 - U := by linarith
    have e1 := mul_le_mul_of_nonneg_left (neg_log_ge_div h0.le h1) ha
    -- after multiplication by `2 - U` a polynomial is left
    suffices H : 0 ≤ (48 + 48 * U ^ 6 - 18 * U - 18 * U ^ 5) * (2 * U / (2 - U))
        + 6 * U ^ 5 * (8 * U - 3) * Real.log U
        - 48 * U + 114 * U ^ 2 - 151 * U ^ 3 - 6 * U ^ 4 - 48 * U ^ 5 by linarith
    refine nonneg_of_mul_nonneg_left (b := 2 - U) ?_ h3
    have e2 : (48 + 48 * U ^ 6 - 18 * U - 18 * U ^ 5) * (2 * U / (2 - U)) * (2 - U)
        = (48 + 48 * U ^ 6 - 18 * U - 18 * U ^ 5) * (2 * U) := by field_simp
    rcases le_total U (3 / 8) with h4 | h4
    · have h5 : 0 ≤ 6 * U ^ 5 * (8 * U - 3) * Real.log U :=
        mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
          (Real.log_nonpos h0.le h1.le)
      have h6 : 0 ≤ U ^ 2 *
          (240 - 416 * U + 139 * U ^ 2 - 90 * U ^ 3 + 12 * U ^ 4 + 96 * U ^ 5) := by
        have : U ^ 3 ≤ U := pow_le_of_le_one h0.le h1.le (by norm_num)
        have : 0 ≤ 139 * U ^ 2 + 12 * U ^ 4 + 96 * U ^ 5 := by positivity
        exact mul_nonneg (by positivity) (by linarith)
      nlinarith [mul_nonneg h5 h3.le]
    · have h5 := mul_le_mul_of_nonneg_right (hb h4) h3.le
      have h6 : 0 ≤ U ^ 2 * (240 - 416 * U + 139 * U ^ 2 - 90 * U ^ 3 + 12 * U ^ 4 + 96 * U ^ 5
          + 6 * U ^ 2 * (8 * U - 3) * (U - 1) * (2 - U)) := by
        refine mul_nonneg (by positivity) ?_
        have hx : 0 ≤ U - 3 / 8 := by linarith
        have hy : 0 ≤ 2 / 3 - U := by linarith
        have hB := fun j k : ℕ => mul_nonneg (pow_nonneg hx j) (pow_nonneg hy k)
        linarith [hB 0 5, hB 1 4, hB 2 3, hB 3 2, hB 4 1, hB 5 0]
      linarith
  · have e1 := mul_le_mul_of_nonneg_left (neg_log_ge_line h1) ha
    have e2 := hb (by linarith)
    have hx : 0 ≤ U - 2 / 3 := by linarith
    have hy : 0 ≤ 1 - U := by linarith
    have hB := fun j k : ℕ => mul_nonneg (pow_nonneg hx j) (pow_nonneg hy k)
    linarith [hB 0 7, hB 1 6, hB 2 5, hB 3 4, hB 4 3, hB 5 2, hB 6 1, hB 7 0]

/-- The weight in `overlap_pos_of_mean` is continuous where the four points are in order. -/
lemma weight_continuousOn {K : Set (ℝ × ℝ × ℝ × ℝ)}
    (h : ∀ q ∈ K, q.2.1 < q.1 ∧ q.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ => (6 / 5 - crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
      / ((q.2.2.1 - q.1) * (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1) * (q.2.2.2 - q.2.1)) ^ 2) K := by
  have p1 : ∀ q ∈ K, 0 < q.2.2.1 - q.1 := fun q hq => by linarith [h q hq]
  have p2 : ∀ q ∈ K, 0 < q.2.2.2 - q.1 := fun q hq => by linarith [h q hq]
  have p3 : ∀ q ∈ K, 0 < q.2.2.1 - q.2.1 := fun q hq => by linarith [h q hq]
  have p4 : ∀ q ∈ K, 0 < q.2.2.2 - q.2.1 := fun q hq => by linarith [h q hq]
  unfold crossRatio
  have c1 : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ => (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1)
      / ((q.2.2.2 - q.2.1) * (q.2.2.1 - q.1))) K :=
    ContinuousOn.div₀ (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun q hq => (mul_pos (p4 q hq) (p1 q hq)).ne'
  exact ContinuousOn.div₀ (continuousOn_const.sub c1) (Continuous.continuousOn (by fun_prop))
    fun q hq =>
      (pow_pos (mul_pos (mul_pos (mul_pos (p1 q hq) (p2 q hq)) (p3 q hq)) (p4 q hq)) 2).ne'

lemma weight_measurable :
    Measurable fun q : ℝ × ℝ × ℝ × ℝ => (6 / 5 - crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
      / ((q.2.2.1 - q.1) * (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1) * (q.2.2.2 - q.2.1)) ^ 2 := by
  unfold crossRatio
  fun_prop

end Average

/-- A straight line below the kernel. -/
theorem crossVal_ge_line {X : ℝ} (hX : 1 < X) : 10 * (6 / 5 - X) ≤ crossVal (1 / X) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨U, rfl⟩ : ∃ U, X = 1 / U := ⟨1 / X, by simp⟩
  have h0 : 0 < U := by simpa using hX0
  have h1 : U < 1 := by rwa [lt_one_div one_pos h0, div_one] at hX
  rw [one_div_one_div]
  unfold crossVal
  rw [le_div_iff₀ (by positivity)]
  have e : 10 * (6 / 5 - 1 / U) * (12 * U ^ 3) = 144 * U ^ 3 - 120 * U ^ 2 := by
    field_simp
    ring
  rw [e]
  linarith [Average.line_num_nonneg h0 h1]

/-! ### The criterion -/

section
variable {g : Fin 4 → ℝ → ℝ}

/-- Teeth in the order 2, 1, 3, 4 whose weighted mean cross-ratio is below 6/5 make (12)
positive. -/
theorem overlap_pos_of_mean (hg : Teeth g)
    (hord : ∀ b ∈ tsupport (g 1), ∀ a ∈ tsupport (g 0), ∀ s ∈ tsupport (g 2), ∀ t ∈ tsupport (g 3),
      b < a ∧ a < s ∧ s < t)
    (hmean : 0 < ∫ q : ℝ × ℝ × ℝ × ℝ, g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2
        * ((6 / 5 - crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
          / ((q.2.2.1 - q.1) * (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1) * (q.2.2.2 - q.2.1)) ^ 2)) :
    0 < shearOverlap g := by
  have hπ := Real.pi_pos
  have hI := Integrable.of_integral_ne_zero hmean.ne'
  rw [overlap_eq hg]
  refine mul_pos (by positivity)
    ((mul_pos (show 0 < 10 * Real.pi / 16 by positivity) hmean).trans_le ?_)
  rw [← integral_const_mul]
  refine integral_mono (hI.const_mul _) (overlap_integrand_integrable hg) fun q => ?_
  have n := hg.nonneg
  have w : 0 ≤ g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (n 0 _) (n 1 _)) (n 2 _)) (n 3 _)
  by_cases hq : g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 = 0
  · simp only [hq, zero_mul, mul_zero, le_refl]
  simp only [mul_ne_zero_iff] at hq
  obtain ⟨hba, has, hst⟩ := hord _ (subset_tsupport _ hq.1.1.2) _ (subset_tsupport _ hq.1.1.1)
    _ (subset_tsupport _ hq.1.2) _ (subset_tsupport _ hq.2)
  have hl := crossVal_ge_line (one_lt_crossRatio hba has hst)
  simp only
  rw [pointKernel_closed hba has hst, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ w
  have hc : 0 ≤ Real.pi / (16 * ((q.2.2.1 - q.1) * (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1)
      * (q.2.2.2 - q.2.1)) ^ 2) := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl hc)
  generalize (q.2.2.1 - q.1) * (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1) * (q.2.2.2 - q.2.1) = D
  ring

/-- The integrand of the mean in `overlap_pos_of_mean` is integrable: its denominator does not
vanish on the four compact supports. -/
theorem mean_integrable (hg : Teeth g)
    (hord : ∀ b ∈ tsupport (g 1), ∀ a ∈ tsupport (g 0), ∀ s ∈ tsupport (g 2), ∀ t ∈ tsupport (g 3),
      b < a ∧ a < s ∧ s < t) :
    Integrable fun q : ℝ × ℝ × ℝ × ℝ => g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2
        * ((6 / 5 - crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
          / ((q.2.2.1 - q.1) * (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1) * (q.2.2.2 - q.2.1)) ^ 2) := by
  have hK : IsCompact (tsupport (g 0) ×ˢ tsupport (g 1) ×ˢ tsupport (g 2) ×ˢ tsupport (g 3)) :=
    (hg.compact 0).isCompact.prod ((hg.compact 1).isCompact.prod
      ((hg.compact 2).isCompact.prod (hg.compact 3).isCompact))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (Average.weight_continuousOn fun q hq => hord _ hq.2.1 _ hq.1 _ hq.2.2.1 _ hq.2.2.2)
  have m (i) := (hg.smooth i).continuous.measurable
  have n := hg.nonneg
  have I (i) : Integrable (g i) :=
    (hg.smooth i).continuous.integrable_of_hasCompactSupport (hg.compact i)
  refine ((Fubini.quad_integrable (I 0) (I 1) (I 2) (I 3)).const_mul C).mono' ?_
    (ae_of_all _ fun q => ?_)
  · exact ((((m 0).comp (by fun_prop)).mul ((m 1).comp (by fun_prop))).mul
      ((m 2).comp (by fun_prop))).mul ((m 3).comp (by fun_prop)) |>.mul
        Average.weight_measurable |>.aestronglyMeasurable
  have w : 0 ≤ g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (n 0 _) (n 1 _)) (n 2 _)) (n 3 _)
  have e : C * (g 0 q.1 * (g 1 q.2.1 * (g 2 q.2.2.1 * g 3 q.2.2.2)))
      = g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 * C := by ring
  rw [norm_mul, Real.norm_of_nonneg w, e]
  by_cases hq : g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 = 0
  · rw [hq, zero_mul, zero_mul]
  simp only [mul_ne_zero_iff] at hq
  exact mul_le_mul_of_nonneg_left (hC q ⟨subset_tsupport _ hq.1.1.1, subset_tsupport _ hq.1.1.2,
    subset_tsupport _ hq.1.2, subset_tsupport _ hq.2⟩) w

end

end CleanHRT.TwoTeeth

-- `#print axioms` for `crossVal_ge_line`, `overlap_pos_of_mean`, `mean_integrable`:
-- [propext, Classical.choice, Quot.sound]
