import TwoTeeth.Interface

/-!
# The last integral for point teeth, and its sign

`angleVal (exp (-|l + h|)) (exp (-|l - h|))` is the angular integral at the coordinate `l`, divided
by `π`. Here it is integrated over `l ∈ ℝ`. The result is `crossVal U`, an elementary function of
`U = exp (-2 h)`, the inverse of the cross-ratio.

* The integrand is even in `l`, continuous, and at most a constant times `exp (-4 |l|)`.
* For `0 ≤ l ≤ h` it is a Laurent polynomial in `exp l`, with antiderivative `innerPrim`.
* For `l ≥ h` it is a rational function of `v = exp (-2 l)`, with antiderivative `-outerPrim U v`.

Sign: `crossVal U > 0` for `5000 / 6189 ≤ U < 1` (cross-ratio at most `1.2378`), in particular for
`5 / 6 ≤ U < 1`; and `crossVal U < 0` for `1 / 2 ≤ U ≤ 500 / 619` (cross-ratio from `1.238` to `2`).
The zero in between is at cross-ratio `1.23788...`.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT

namespace Radial

/-- The integrand as a function of `l`. -/
def radFun (h l : ℝ) : ℝ := angleVal (Real.exp (-|l + h|)) (Real.exp (-|l - h|))

/-! ### Symmetry, continuity, decay -/

lemma angleVal_symm (x y : ℝ) : angleVal x y = angleVal y x := by
  unfold angleVal
  rw [mul_comm y x]
  congr 1
  ring

lemma radFun_neg (h l : ℝ) : radFun h (-l) = radFun h l := by
  unfold radFun
  rw [angleVal_symm, show -l - h = -(l + h) by ring, show -l + h = -(l - h) by ring, abs_neg,
    abs_neg]

lemma radFun_abs (h l : ℝ) : radFun h |l| = radFun h l := by
  rcases abs_choice l with e | e <;> rw [e]
  exact radFun_neg h l

lemma exp_mul_exp (h l : ℝ) :
    Real.exp (-|l + h|) * Real.exp (-|l - h|) = Real.exp (-(|l + h| + |l - h|)) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma exp_mul_exp_le (h l : ℝ) :
    Real.exp (-|l + h|) * Real.exp (-|l - h|) ≤ Real.exp (-2 * h) := by
  rw [exp_mul_exp]
  have h1 := le_abs_self (l + h)
  have h2 := neg_abs_le (l - h)
  exact Real.exp_le_exp.2 (by linarith)

lemma exp_neg_two_lt {h : ℝ} (hh : 0 < h) : Real.exp (-2 * h) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith)

lemma exp_neg_sq (l : ℝ) : Real.exp (-l) ^ 2 = Real.exp (-2 * l) := by
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

lemma radFun_continuous {h : ℝ} (hh : 0 < h) : Continuous (radFun h) := by
  unfold radFun angleVal
  refine Continuous.div₀ (by fun_prop) (by fun_prop) fun l => ?_
  have h1 := exp_mul_exp_le h l
  have h2 := exp_neg_two_lt hh
  have : 0 < 1 - Real.exp (-|l + h|) * Real.exp (-|l - h|) := by linarith
  positivity

/-- `angleVal x y / (x y)²`. -/
def radCof (x y : ℝ) : ℝ :=
  (7*x^7*y + 12*x^6*y^2 - 9*x^6 + 15*x^5*y^3 - 34*x^5*y + 16*x^4*y^4 - 49*x^4*y^2
    + 26*x^4 + 15*x^3*y^5 - 54*x^3*y^3 + 56*x^3*y + 12*x^2*y^6 - 49*x^2*y^4 + 66*x^2*y^2 - 24*x^2
    + 7*x*y^7 - 34*x*y^5 + 56*x*y^3 - 34*x*y - 9*y^6 + 26*y^4 - 24*y^2 + 6)
    / (4 * (1 - x * y) ^ 3)

lemma angleVal_eq_radCof (x y : ℝ) : angleVal x y = (x * y) ^ 2 * radCof x y := by
  unfold angleVal radCof
  ring

/-- `(x y)² ≤ exp (-4 |l|) ≤ 1 / (1 + l²)`. -/
lemma exp_mul_exp_sq_le (h l : ℝ) :
    (Real.exp (-|l + h|) * Real.exp (-|l - h|)) ^ 2 ≤ (1 + l ^ 2)⁻¹ := by
  rw [exp_mul_exp, ← Real.exp_natCast_mul, le_inv_comm₀ (Real.exp_pos _) (by positivity),
    ← Real.exp_neg]
  have h1 : 2 * |l| ≤ |l + h| + |l - h| := by
    have := abs_add_le (l + h) (l - h)
    rwa [show l + h + (l - h) = 2 * l by ring, abs_mul, abs_two] at this
  have h2 := Real.quadratic_le_exp_of_nonneg (x := 4 * |l|) (by positivity)
  have h3 : Real.exp (4 * |l|) ≤ Real.exp (-((2 : ℕ) * -(|l + h| + |l - h|))) :=
    Real.exp_le_exp.2 (by push_cast; linarith)
  have h4 : |l| ^ 2 = l ^ 2 := sq_abs l
  nlinarith [abs_nonneg l]

theorem radFun_integrable {h : ℝ} (hh : 0 < h) : Integrable (radFun h) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
      {p : ℝ × ℝ | p.1 * p.2 ≤ Real.exp (-2 * h)}, ‖radCof p.1 p.2‖ ≤ C := by
    refine ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (by fun_prop) continuous_const)).exists_bound_of_continuousOn ?_
    unfold radCof
    refine ContinuousOn.div₀ (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
    have h1 : p.1 * p.2 ≤ Real.exp (-2 * h) := hp.2
    have h2 := exp_neg_two_lt hh
    have : 0 < 1 - p.1 * p.2 := by linarith
    positivity
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (radFun_continuous hh).aestronglyMeasurable (ae_of_all _ fun l => ?_)
  have e0 : ∀ t : ℝ, Real.exp (-|t|) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by simp)⟩
  have h1 := hC (Real.exp (-|l + h|), Real.exp (-|l - h|)) ⟨⟨e0 _, e0 _⟩, exp_mul_exp_le h l⟩
  unfold radFun
  rw [angleVal_eq_radCof, norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul h1 (exp_mul_exp_sq_le h l) (sq_nonneg _) ((norm_nonneg _).trans h1)

/-! ### The middle part, `|l| ≤ h` -/

/-- For `|l| ≤ h` the integrand is a Laurent polynomial in `p = exp l`. Here `q = p⁻¹` and
`u = exp (-h)`. -/
lemma angleVal_inner {u p q : ℝ} (hpq : q * p = 1) :
    angleVal (u * q) (u * p)
      = (2 * u ^ 4 * (u ^ 2 - 1) ^ 3 * (8 * u ^ 2 - 3)
          + u ^ 6 * (15 * u ^ 6 - 49 * u ^ 4 + 56 * u ^ 2 - 24) * (p ^ 2 + q ^ 2)
          + 2 * u ^ 8 * (6 * u ^ 4 - 17 * u ^ 2 + 13) * (p ^ 4 + q ^ 4)
          + u ^ 10 * (7 * u ^ 2 - 9) * (p ^ 6 + q ^ 6)) / (4 * (1 - u ^ 2) ^ 3) := by
  have hp : p ≠ 0 := right_ne_zero_of_mul_eq_one hpq
  obtain rfl : q = p⁻¹ := eq_inv_of_mul_eq_one_left hpq
  have e : u * p⁻¹ * (u * p) = u ^ 2 := by field_simp
  unfold angleVal
  rw [e]
  congr 1
  field_simp
  ring

/-- An antiderivative of the integrand for `|l| ≤ h`; `u = exp (-h)`. -/
def innerPrim (u l : ℝ) : ℝ :=
  (2 * u ^ 4 * (u ^ 2 - 1) ^ 3 * (8 * u ^ 2 - 3) * l
    + u ^ 6 * (15 * u ^ 6 - 49 * u ^ 4 + 56 * u ^ 2 - 24) / 2
        * (Real.exp l ^ 2 - Real.exp (-l) ^ 2)
    + u ^ 8 * (6 * u ^ 4 - 17 * u ^ 2 + 13) / 2 * (Real.exp l ^ 4 - Real.exp (-l) ^ 4)
    + u ^ 10 * (7 * u ^ 2 - 9) / 6 * (Real.exp l ^ 6 - Real.exp (-l) ^ 6))
    / (4 * (1 - u ^ 2) ^ 3)

lemma hasDerivAt_exp_neg (l : ℝ) :
    HasDerivAt (fun l : ℝ => Real.exp (-l)) (Real.exp (-l) * -1) l :=
  (hasDerivAt_neg l).exp

lemma innerPrim_hasDerivAt (u l : ℝ) :
    HasDerivAt (innerPrim u) (angleVal (u * Real.exp (-l)) (u * Real.exp l)) l := by
  have e : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.hasDerivAt_exp l
  have hq := hasDerivAt_exp_neg l
  rw [angleVal_inner e]
  have := (((((hasDerivAt_id l).const_mul (2 * u ^ 4 * (u ^ 2 - 1) ^ 3 * (8 * u ^ 2 - 3))).fun_add
    (((hp.fun_pow 2).fun_sub (hq.fun_pow 2)).const_mul
      (u ^ 6 * (15 * u ^ 6 - 49 * u ^ 4 + 56 * u ^ 2 - 24) / 2))).fun_add
    (((hp.fun_pow 4).fun_sub (hq.fun_pow 4)).const_mul
      (u ^ 8 * (6 * u ^ 4 - 17 * u ^ 2 + 13) / 2))).fun_add
    (((hp.fun_pow 6).fun_sub (hq.fun_pow 6)).const_mul
      (u ^ 10 * (7 * u ^ 2 - 9) / 6))).div_const (4 * (1 - u ^ 2) ^ 3)
  refine this.congr_deriv ?_
  congr 1
  push_cast
  ring

lemma radFun_inner {h l : ℝ} (h1 : -h ≤ l) (h2 : l ≤ h) :
    radFun h l = angleVal (Real.exp (-h) * Real.exp (-l)) (Real.exp (-h) * Real.exp l) := by
  unfold radFun
  rw [abs_of_nonneg (by linarith : 0 ≤ l + h), abs_of_nonpos (by linarith : l - h ≤ 0),
    ← Real.exp_add, ← Real.exp_add]
  congr 2 <;> ring

lemma integral_inner {h : ℝ} (hh : 0 < h) :
    ∫ l in (0 : ℝ)..h, radFun h l = innerPrim (Real.exp (-h)) h := by
  have h0 : innerPrim (Real.exp (-h)) 0 = 0 := by simp [innerPrim]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := innerPrim (Real.exp (-h)))
    (fun l hl => ?_) ((radFun_continuous hh).intervalIntegrable _ _), h0, sub_zero]
  rw [uIcc_of_le hh.le] at hl
  rw [radFun_inner (by linarith [hl.1]) hl.2]
  exact innerPrim_hasDerivAt _ _

/-! ### The outer part, `l ≥ h` -/

/-- An antiderivative in `v = exp (-2 l)` for `l ≥ h`, with value 0 at `v = 0`; `U = exp (-2 h)`. -/
def outerPrim (U v : ℝ) : ℝ :=
  -((7*U^6 + 12*U^5 + 15*U^4 + 16*U^3 + 15*U^2 + 12*U + 7) * v ^ 3
    + 3 * (6*U^6 + U^5 - 2*U^4 - 3*U^3 - 2*U^2 + U + 6) * v ^ 2
    + 3 * (15*U^6 - 4*U^5 - U^4 - U^2 - 4*U + 15) * v
    + 3 * ((1 - U) ^ 2 * (U ^ 4 + 1)) * (v / (1 - v) ^ 2)
    + 6 * (8*U^6 - 3*U^5 - 3*U + 8) * Real.log (1 - v)) / (24 * U ^ 3)

/-- The derivative of `outerPrim U`. -/
def outerDer (U v : ℝ) : ℝ :=
  -((7*U^6 + 12*U^5 + 15*U^4 + 16*U^3 + 15*U^2 + 12*U + 7) * (3 * v ^ 2)
    + 3 * (6*U^6 + U^5 - 2*U^4 - 3*U^3 - 2*U^2 + U + 6) * (2 * v)
    + 3 * (15*U^6 - 4*U^5 - U^4 - U^2 - 4*U + 15)
    + 3 * ((1 - U) ^ 2 * (U ^ 4 + 1)) * ((1 + v) / (1 - v) ^ 3)
    + 6 * (8*U^6 - 3*U^5 - 3*U + 8) * (-1 / (1 - v))) / (24 * U ^ 3)

lemma outerPrim_hasDerivAt (U : ℝ) {v : ℝ} (hv : 1 - v ≠ 0) :
    HasDerivAt (outerPrim U) (outerDer U v) v := by
  have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 1
  have h2 : HasDerivAt (fun v : ℝ => v / (1 - v) ^ 2) ((1 + v) / (1 - v) ^ 3) v := by
    refine ((hasDerivAt_id v).fun_div (h1.fun_pow 2) (pow_ne_zero 2 hv)).congr_deriv ?_
    simp only [id]
    field_simp
    push_cast
    ring
  have h3 : HasDerivAt (fun v : ℝ => Real.log (1 - v)) (-1 / (1 - v)) v := h1.log hv
  have := ((((((((hasDerivAt_id v).fun_pow 3).const_mul
      (7*U^6 + 12*U^5 + 15*U^4 + 16*U^3 + 15*U^2 + 12*U + 7)).fun_add
    (((hasDerivAt_id v).fun_pow 2).const_mul
      (3 * (6*U^6 + U^5 - 2*U^4 - 3*U^3 - 2*U^2 + U + 6)))).fun_add
    ((hasDerivAt_id v).const_mul
      (3 * (15*U^6 - 4*U^5 - U^4 - U^2 - 4*U + 15)))).fun_add
    (h2.const_mul (3 * ((1 - U) ^ 2 * (U ^ 4 + 1))))).fun_add
    (h3.const_mul (6 * (8*U^6 - 3*U^5 - 3*U + 8)))).fun_neg).div_const (24 * U ^ 3)
  refine this.congr_deriv ?_
  unfold outerDer
  simp

/-- The integrand for `l ≥ h`, with `r = exp (-l)` and `u = exp (-h)`. -/
lemma angleVal_outer {u r : ℝ} (hu : u ≠ 0) (hr : 1 - r ^ 2 ≠ 0) :
    angleVal (u * r) (r / u) = 2 * r ^ 2 * outerDer (u ^ 2) (r ^ 2) := by
  have e : u * r * (r / u) = r ^ 2 := by field_simp
  unfold angleVal outerDer
  rw [e]
  field_simp
  ring

lemma radFun_outer {h l : ℝ} (hh : 0 < h) (hl : h ≤ l) :
    radFun h l = angleVal (Real.exp (-h) * Real.exp (-l)) (Real.exp (-l) / Real.exp (-h)) := by
  unfold radFun
  rw [abs_of_nonneg (by linarith : 0 ≤ l + h), abs_of_nonneg (by linarith : 0 ≤ l - h),
    ← Real.exp_add, ← Real.exp_sub]
  congr 2 <;> ring

lemma outer_hasDerivAt {h l : ℝ} (hh : 0 < h) (hl : h ≤ l) :
    HasDerivAt (fun l => -outerPrim (Real.exp (-h) ^ 2) (Real.exp (-l) ^ 2)) (radFun h l) l := by
  have h1 : 1 - Real.exp (-l) ^ 2 ≠ 0 := by
    rw [exp_neg_sq]
    exact (sub_pos.2 (exp_neg_two_lt (hh.trans_le hl))).ne'
  rw [radFun_outer hh hl, angleVal_outer (Real.exp_pos _).ne' h1]
  refine ((outerPrim_hasDerivAt _ h1).comp l
    ((hasDerivAt_exp_neg l).fun_pow 2)).fun_neg.congr_deriv ?_
  push_cast
  ring

lemma outer_tendsto (U : ℝ) :
    Tendsto (fun l => -outerPrim U (Real.exp (-l) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun l : ℝ => Real.exp (-l) ^ 2) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  have h2 : ContinuousAt (outerPrim U) 0 := (outerPrim_hasDerivAt U (by norm_num)).continuousAt
  have h3 : outerPrim U 0 = 0 := by simp [outerPrim]
  have h4 := (h2.tendsto.comp h1).neg
  rwa [h3, neg_zero] at h4

lemma integral_outer {h : ℝ} (hh : 0 < h) :
    ∫ l in Ioi h, radFun h l = outerPrim (Real.exp (-h) ^ 2) (Real.exp (-h) ^ 2) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun l hl => outer_hasDerivAt hh hl)
    (radFun_integrable hh).integrableOn (outer_tendsto _)]
  simp

/-- The two parts add up to half of `crossVal`; `u = exp (-h)`. -/
lemma inner_add_outer {h : ℝ} (hh : 0 < h) :
    2 * (innerPrim (Real.exp (-h)) h + outerPrim (Real.exp (-h) ^ 2) (Real.exp (-h) ^ 2))
      = crossVal (Real.exp (-h) ^ 2) := by
  have hlog : Real.log (Real.exp (-h) ^ 2) = -2 * h := by rw [exp_neg_sq, Real.log_exp]
  have hU : 1 - Real.exp (-h) ^ 2 ≠ 0 := by
    rw [exp_neg_sq]
    exact (sub_pos.2 (exp_neg_two_lt hh)).ne'
  have hinv : Real.exp h = (Real.exp (-h))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have hu : Real.exp (-h) ≠ 0 := (Real.exp_pos _).ne'
  unfold crossVal innerPrim outerPrim
  rw [hlog, hinv]
  generalize Real.exp (-h) = u at *
  generalize Real.log (1 - u ^ 2) = L
  field_simp
  ring

/-! ### Tangent lines for the logarithms -/

lemma log_125_24 : Real.log (125 / 24) = 3 * Real.log 5 - 3 * Real.log 2 - Real.log 3 := by
  rw [show (125 / 24 : ℝ) = 5 ^ 3 / (2 ^ 3 * 3) by norm_num, Real.log_div (by norm_num)
    (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  ring

lemma log_5_4 : Real.log (5 / 4) = Real.log 5 - 2 * Real.log 2 := by
  rw [show (5 / 4 : ℝ) = 5 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast
  ring

/-- Lower bound for `-log (1 - U)`: the tangent line at `1 - U = 24 / 125`. -/
lemma neg_log_ge {U : ℝ} (h1 : U < 1) :
    1.65025 + 1 - 125 / 24 * (1 - U) ≤ -Real.log (1 - U) := by
  have h2 : 0 < 1 - U := sub_pos.2 h1
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 125 / 24 * (1 - U) by positivity)
  rw [Real.log_mul (by norm_num) h2.ne', log_125_24] at h3
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]

/-- Lower bound for `log U`, with equality at `U = 4 / 5` up to rounding. -/
lemma log_ge {U : ℝ} (h0 : 0 < U) : -0.22315 + 1 - 4 / 5 / U ≤ Real.log U := by
  have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < 5 / 4 * U by positivity)
  have h5 : (5 / 4 * U)⁻¹ = 4 / 5 / U := by field_simp
  rw [Real.log_mul (by norm_num) h0.ne', log_5_4, h5] at h3
  linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]

/-- Upper bound for `log U`: the tangent line at `U = 4 / 5`. -/
lemma log_le {U : ℝ} (h0 : 0 < U) : Real.log U ≤ -0.22314 - 1 + 5 / 4 * U := by
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 5 / 4 * U by positivity)
  rw [Real.log_mul (by norm_num) h0.ne', log_5_4] at h3
  linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]

/-- Upper bound for `-(1 - U) log (1 - U)`, best near `1 - U = 24 / 125`. -/
lemma neg_mul_log_le {U : ℝ} (h1 : U < 1) :
    (1 - U) * -Real.log (1 - U) ≤ (1.65026 - 1) * (1 - U) + 24 / 125 := by
  have h2 : 0 < 1 - U := sub_pos.2 h1
  have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < 125 / 24 * (1 - U) by positivity)
  rw [Real.log_mul (by norm_num) h2.ne', log_125_24] at h3
  have h4 : -Real.log (1 - U) ≤ 1.65026 - 1 + (125 / 24 * (1 - U))⁻¹ := by
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  refine (mul_le_mul_of_nonneg_left h4 h2.le).trans_eq ?_
  field_simp

/-- Upper bound for `-(1 - U) log (1 - U)`, best near `1 - U = 2 / 5`. -/
lemma neg_mul_log_le' {U : ℝ} (h1 : U < 1) :
    (1 - U) * -Real.log (1 - U) ≤ (0.9163 - 1) * (1 - U) + 2 / 5 := by
  have h2 : 0 < 1 - U := sub_pos.2 h1
  have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < 5 / 2 * (1 - U) by positivity)
  rw [Real.log_mul (by norm_num) h2.ne', Real.log_div (by norm_num) (by norm_num)] at h3
  have h4 : -Real.log (1 - U) ≤ 0.9163 - 1 + (5 / 2 * (1 - U))⁻¹ := by
    linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]
  refine (mul_le_mul_of_nonneg_left h4 h2.le).trans_eq ?_
  field_simp

lemma coef_nonneg {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    0 ≤ 48 + 48 * U ^ 6 - 18 * U - 18 * U ^ 5 := by
  have h2 : U ^ 5 ≤ 1 := pow_le_one₀ h0 h1
  have h3 : 0 ≤ U ^ 6 := by positivity
  linarith

lemma coef_nonneg' {U : ℝ} (h0 : 1 / 2 ≤ U) : 0 ≤ 6 * U ^ 5 * (8 * U - 3) := by
  have h1 : 0 ≤ 8 * U - 3 := by linarith
  have h2 : 0 ≤ U := by linarith
  positivity

end Radial

open Radial

/-! ### The main statements -/

theorem angleVal_integrable {h : ℝ} (hh : 0 < h) :
    Integrable fun l : ℝ => angleVal (Real.exp (-|l + h|)) (Real.exp (-|l - h|)) :=
  radFun_integrable hh

theorem integral_angleVal {h : ℝ} (hh : 0 < h) :
    ∫ l : ℝ, angleVal (Real.exp (-|l + h|)) (Real.exp (-|l - h|))
      = crossVal (Real.exp (-2 * h)) := by
  have hI := radFun_integrable hh
  have e1 : ∫ l, radFun h l = 2 * ∫ l in Ioi (0 : ℝ), radFun h l := by
    rw [← integral_comp_abs]
    exact integral_congr_ae (ae_of_all _ fun l => (radFun_abs h l).symm)
  change ∫ l, radFun h l = _
  rw [e1, ← intervalIntegral.integral_interval_add_Ioi hI.integrableOn hI.integrableOn (b := h),
    integral_inner hh, integral_outer hh, inner_add_outer hh, exp_neg_sq]

/-- `crossVal` is positive for `1 / U ≤ 1.2378`. -/
theorem crossVal_pos_of_ge {U : ℝ} (h0 : 5000 / 6189 ≤ U) (h1 : U < 1) : 0 < crossVal U := by
  have hU : 0 < U := lt_of_lt_of_le (by norm_num) h0
  unfold crossVal
  refine div_pos ?_ (by positivity)
  have e1 := mul_le_mul_of_nonneg_left (neg_log_ge h1) (coef_nonneg hU.le h1.le)
  have e2 := mul_le_mul_of_nonneg_left (log_ge hU) (coef_nonneg' (le_trans (by norm_num) h0))
  have e3 : 6 * U ^ 5 * (8 * U - 3) * (-0.22315 + 1 - 4 / 5 / U)
      = 6 * U ^ 4 * (8 * U - 3) * ((-0.22315 + 1) * U - 4 / 5) := by
    field_simp
  have key : 0 < (48 + 48 * U ^ 6 - 18 * U - 18 * U ^ 5) * (1.65025 + 1 - 125 / 24 * (1 - U))
      + 6 * U ^ 4 * (8 * U - 3) * ((-0.22315 + 1) * U - 4 / 5)
      - 48 * U - 6 * U ^ 2 - 7 * U ^ 3 - 6 * U ^ 4 - 48 * U ^ 5 := by
    -- all Taylor coefficients at `5000 / 6189` are positive
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ U = 5000 / 6189 + s :=
      ⟨U - 5000 / 6189, by linarith, by ring⟩
    clear e1 e2 e3 h0 h1 hU
    ring_nf
    positivity
  rw [e3] at e2
  linarith

theorem crossVal_pos {U : ℝ} (h0 : 5 / 6 ≤ U) (h1 : U < 1) : 0 < crossVal U :=
  crossVal_pos_of_ge (le_trans (by norm_num) h0) h1

/-- `crossVal` is negative for `1.238 ≤ 1 / U ≤ 2`. So the range in `crossVal_pos_of_ge` cannot be
extended to cross-ratio `1.238`. -/
theorem crossVal_neg_of_mem {U : ℝ} (h0 : 1 / 2 ≤ U) (h1 : U ≤ 500 / 619) : crossVal U < 0 := by
  have hU : 0 < U := lt_of_lt_of_le (by norm_num) h0
  have hU1 : U < 1 := lt_of_le_of_lt h1 (by norm_num)
  have hd : 0 < 1 - U := sub_pos.2 hU1
  unfold crossVal
  refine div_neg_of_neg_of_pos (neg_of_mul_neg_left (b := 1 - U) ?_ hd.le) (by positivity)
  have ha := coef_nonneg hU.le hU1.le
  have e2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (log_le hU) (coef_nonneg' h0)) hd.le
  -- below, the polynomials have negative Bernstein coefficients on the two intervals
  rcases le_total U (7 / 10) with h2 | h2
  · have e1 := mul_le_mul_of_nonneg_left (neg_mul_log_le' hU1) ha
    have hx : 0 ≤ U - 1 / 2 := by linarith
    have hy : 0 ≤ 7 / 10 - U := by linarith
    have hB := fun j k : ℕ => mul_nonneg (pow_nonneg hx j) (pow_nonneg hy k)
    linarith [hB 0 8, hB 1 7, hB 2 6, hB 3 5, hB 4 4, hB 5 3, hB 6 2, hB 7 1, hB 8 0]
  · have e1 := mul_le_mul_of_nonneg_left (neg_mul_log_le hU1) ha
    have hx : 0 ≤ U - 7 / 10 := by linarith
    have hy : 0 ≤ 500 / 619 - U := by linarith
    have hB := fun j k : ℕ => mul_nonneg (pow_nonneg hx j) (pow_nonneg hy k)
    linarith [hB 0 8, hB 1 7, hB 2 6, hB 3 5, hB 4 4, hB 5 3, hB 6 2, hB 7 1, hB 8 0]

/-- The value `U = 1 / 2` (cross-ratio 2). -/
theorem crossVal_neg : crossVal (1 / 2) < 0 :=
  crossVal_neg_of_mem le_rfl (by norm_num)

/-- The integral is positive if the cross-ratio `exp (2 h)` is at most `1.2378`. -/
theorem integral_angleVal_pos {h : ℝ} (hh : 0 < h) (hX : Real.exp (2 * h) ≤ 1.2378) :
    0 < ∫ l : ℝ, angleVal (Real.exp (-|l + h|)) (Real.exp (-|l - h|)) := by
  rw [integral_angleVal hh]
  refine crossVal_pos_of_ge ?_ (exp_neg_two_lt hh)
  rw [neg_mul, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  exact hX.trans (by norm_num)

end CleanHRT.TwoTeeth

-- `#print axioms` on each main statement gives [propext, Classical.choice, Quot.sound].
