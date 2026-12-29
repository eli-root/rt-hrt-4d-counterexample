import CleanExist.Ode

/-! # The kernel functions `p`, `q`, their integrals, and the derivatives of the solution -/

open MeasureTheory Filter Topology Set

noncomputable section
namespace CleanHRT.Ode

variable {κ : ℝ}

lemma pp_hasDerivAt (κ z : ℝ) : HasDerivAt (pp κ) (pp' κ z) z := by
  have h1 : HasDerivAt (fun z => κ * z) κ z := by simpa using (hasDerivAt_id z).const_mul κ
  have := (h1.const_add 1).mul (h1.fun_neg.exp)
  refine this.congr_deriv ?_
  simp only [pp']; ring

lemma qq_hasDerivAt (κ z : ℝ) : HasDerivAt (qq κ) (qq' κ z) z := by
  have h1 : HasDerivAt (fun z => κ * z) κ z := by simpa using (hasDerivAt_id z).const_mul κ
  have := (h1.mul h1.cosh).sub h1.sinh
  refine this.congr_deriv ?_
  simp only [qq']; ring

lemma pp'_hasDerivAt (κ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (pp' κ) (κ ^ 2 * pp κ z + 2 / z * pp' κ z) z := by
  have h1 : HasDerivAt (fun z => κ * z) κ z := by simpa using (hasDerivAt_id z).const_mul κ
  have := (((hasDerivAt_id z).const_mul (κ ^ 2)).mul (h1.fun_neg.exp)).neg
  refine this.congr_deriv ?_
  simp only [pp', pp, id]; field_simp; ring

lemma qq'_hasDerivAt (κ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (qq' κ) (κ ^ 2 * qq κ z + 2 / z * qq' κ z) z := by
  have h1 : HasDerivAt (fun z => κ * z) κ z := by simpa using (hasDerivAt_id z).const_mul κ
  have := ((hasDerivAt_id z).const_mul (κ ^ 2)).mul h1.sinh
  refine this.congr_deriv ?_
  simp only [qq', qq, id]; field_simp; ring

lemma wronskian (κ z : ℝ) : pp κ z * qq' κ z - pp' κ z * qq κ z = κ ^ 3 * z ^ 2 := by
  have h : Real.exp (-(κ * z)) * (Real.cosh (κ * z) + Real.sinh (κ * z)) = 1 := by
    rw [Real.cosh_add_sinh, ← Real.exp_add]; simp
  simp only [pp, pp', qq, qq']
  linear_combination (κ ^ 3 * z ^ 2) * h

lemma pp_nonneg (hκ : 0 < κ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ pp κ z := by unfold pp; positivity

lemma pp_le_one (hκ : 0 < κ) {z : ℝ} (hz : 0 ≤ z) : pp κ z ≤ 1 := by
  unfold pp
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (κ * z)]

lemma one_sub_pp_le (hκ : 0 < κ) {z : ℝ} (hz : 0 ≤ z) : 1 - pp κ z ≤ κ * z := by
  have hx : 0 ≤ κ * z := by positivity
  rcases le_total (κ * z) 1 with h | h
  · have := Real.add_one_le_exp (-(κ * z))
    unfold pp; nlinarith
  · linarith [pp_nonneg hκ hz]

lemma qq_nonneg (hκ : 0 < κ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ qq κ z := by
  have hm : MonotoneOn (qq κ) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (qq_hasDerivAt κ x).continuousAt.continuousWithinAt)
      (fun x _ => (qq_hasDerivAt κ x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    rw [(qq_hasDerivAt κ x).deriv]
    have := Real.sinh_nonneg_iff.2 (by positivity : 0 ≤ κ * x)
    unfold qq'; positivity
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hz) hz
  simpa [qq] using this

/-- `q ≤ κ² z² sinh κz`. -/
lemma qq_le (hκ : 0 < κ) {z : ℝ} (hz : 0 ≤ z) : qq κ z ≤ κ ^ 2 * z ^ 2 * Real.sinh (κ * z) := by
  have d : ∀ x, HasDerivAt (fun z => κ ^ 2 * z ^ 2 * Real.sinh (κ * z) - qq κ z)
      (κ ^ 2 * x * Real.sinh (κ * x) + κ ^ 3 * x ^ 2 * Real.cosh (κ * x)) x := fun x => by
    have h1 : HasDerivAt (fun z => κ * z) κ x := by simpa using (hasDerivAt_id x).const_mul κ
    have h2 : HasDerivAt (fun z => κ ^ 2 * z ^ 2) (κ ^ 2 * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (κ ^ 2))
    refine ((h2.mul h1.sinh).sub (qq_hasDerivAt κ x)).congr_deriv ?_
    simp only [qq']; ring
  have hm : MonotoneOn (fun z => κ ^ 2 * z ^ 2 * Real.sinh (κ * z) - qq κ z) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    rw [(d x).deriv]
    have := Real.sinh_nonneg_iff.2 (by positivity : 0 ≤ κ * x)
    have := Real.cosh_pos (κ * x)
    positivity
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hz) hz
  simp only [qq] at this ⊢
  norm_num at this
  linarith

lemma qk_nonneg (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) : 0 ≤ qq κ t / t ^ 2 :=
  div_nonneg (qq_nonneg hκ ht.le) (by positivity)

lemma qk_le (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) : qq κ t / t ^ 2 ≤ κ ^ 2 * Real.sinh (κ * t) := by
  rw [div_le_iff₀ (by positivity)]
  linarith [qq_le hκ ht.le]

lemma pk_nonneg (hκ : 0 < κ) {t : ℝ} (ht : 0 < t) : 0 ≤ pp κ t / t ^ 2 :=
  div_nonneg (pp_nonneg hκ ht.le) (by positivity)

lemma qk_cont (κ : ℝ) : ContinuousOn (fun t => qq κ t / t ^ 2) (Ioi 0) := by
  have : Continuous (qq κ) := by unfold qq; fun_prop
  exact this.continuousOn.div (by fun_prop) fun t ht => by have : 0 < t := ht; positivity

lemma pk_cont (κ : ℝ) : ContinuousOn (fun t => pp κ t / t ^ 2) (Ioi 0) := by
  have : Continuous (pp κ) := by unfold pp; fun_prop
  exact this.continuousOn.div (by fun_prop) fun t ht => by have : 0 < t := ht; positivity

lemma qk_int (hκ : 0 < κ) (z : ℝ) : IntegrableOn (fun t => qq κ t / t ^ 2) (Ioc 0 z) := by
  have h1 : IntegrableOn (fun t => κ ^ 2 * Real.sinh (κ * t)) (Ioc 0 z) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  refine h1.mono' (((qk_cont κ).mono fun t (ht : t ∈ Ioc 0 z) => ht.1).aestronglyMeasurable measurableSet_Ioc) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
  rw [Real.norm_of_nonneg (qk_nonneg hκ ht.1)]
  exact qk_le hκ ht.1

/-- `(-e^{-κt}/t)' = p/t²`. -/
lemma pk_prim (κ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t => -(Real.exp (-(κ * t)) / t)) (pp κ t / t ^ 2) t := by
  have h1 : HasDerivAt (fun z => κ * z) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  refine ((h1.fun_neg.exp).div (hasDerivAt_id t) ht).neg.congr_deriv ?_
  simp only [pp, id]; field_simp; ring

/-- `(sinh κt / t)' = q/t²`. -/
lemma qk_prim (κ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t => Real.sinh (κ * t) / t) (qq κ t / t ^ 2) t := by
  have h1 : HasDerivAt (fun z => κ * z) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  refine (h1.sinh.div (hasDerivAt_id t) ht).congr_deriv ?_
  simp only [qq, id]; field_simp

lemma pk_lim (hκ : 0 < κ) : Tendsto (fun t => -(Real.exp (-(κ * t)) / t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have : Tendsto (fun t => Real.exp (-(κ * t)) / t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [eventually_gt_atTop 0] with t ht; positivity
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [div_eq_mul_inv]
      have : Real.exp (-(κ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      exact mul_le_of_le_one_left (by positivity) this
  simpa using this.neg

lemma pk_int (hκ : 0 < κ) {z : ℝ} (hz : 0 < z) : IntegrableOn (fun t => pp κ t / t ^ 2) (Ioi z) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t ht => pk_prim κ (hz.trans_le ht).ne')
    (fun t ht => pk_nonneg hκ (hz.trans ht)) (pk_lim hκ)

lemma pk_integral (hκ : 0 < κ) {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi z, pp κ t / t ^ 2 = Real.exp (-(κ * z)) / z := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => pk_prim κ (hz.trans_le ht).ne')
    (pk_int hκ hz) (pk_lim hκ)]
  ring

lemma qk_integral (hκ : 0 < κ) {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioc 0 z, qq κ t / t ^ 2 = Real.sinh (κ * z) / z - κ := by
  rw [← intervalIntegral.integral_of_le hz.le]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hz
    (fun t ht => qk_prim κ ht.1.ne') ?_ ?_ ?_
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le]; exact qk_int hκ z
  · have h1 : HasDerivAt (fun z => κ * z) κ 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul κ
    have h2 := h1.sinh.tendsto_slope_zero_right
    simp only [zero_add, mul_zero, Real.sinh_zero, sub_zero, Real.cosh_zero, one_mul, smul_eq_mul]
      at h2
    exact h2.congr fun t => by ring
  · exact ((qk_prim κ hz.ne').continuousAt.tendsto).mono_left nhdsWithin_le_nhds

/-! ### Integrals with a source -/

variable {F : ℝ → ℂ} {B : ℝ}

lemma src_nonneg (hF : ∀ t > 0, ‖F t‖ ≤ B / (1 + t)) : 0 ≤ B := by
  have := (norm_nonneg _).trans (hF 1 one_pos)
  by_contra h
  have : B / (1 + 1) < 0 := div_neg_of_neg_of_pos (not_le.1 h) (by norm_num)
  linarith

lemma src_le (hF : ∀ t > 0, ‖F t‖ ≤ B / (1 + t)) {t : ℝ} (ht : 0 < t) : ‖F t‖ ≤ B :=
  (hF t ht).trans (div_le_self (src_nonneg hF) (by linarith))

lemma I0_int (hκ : 0 < κ) (hc : ContinuousOn F (Ioi 0)) (hb : ∀ t > 0, ‖F t‖ ≤ B) (z : ℝ) :
    IntegrableOn (fun t => ((qq κ t / t ^ 2 : ℝ) : ℂ) * F t) (Ioc 0 z) := by
  refine ((qk_int hκ z).mul_const B).mono' (((Complex.continuous_ofReal.comp_continuousOn
    (qk_cont κ)).mul hc).mono (fun t (ht : t ∈ Ioc 0 z) => ht.1) |>.aestronglyMeasurable measurableSet_Ioc) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (qk_nonneg hκ ht.1)]
  exact mul_le_mul_of_nonneg_left (hb t ht.1) (qk_nonneg hκ ht.1)

lemma I1_int (hκ : 0 < κ) (hc : ContinuousOn F (Ioi 0)) (hb : ∀ t > 0, ‖F t‖ ≤ B) {z : ℝ}
    (hz : 0 < z) : IntegrableOn (fun t => ((pp κ t / t ^ 2 : ℝ) : ℂ) * F t) (Ioi z) := by
  refine ((pk_int hκ hz).mul_const B).mono' (((Complex.continuous_ofReal.comp_continuousOn
    (pk_cont κ)).mul hc).mono (fun t (ht : t ∈ Ioi z) => hz.trans ht) |>.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
  have ht : 0 < t := hz.trans ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pk_nonneg hκ ht)]
  exact mul_le_mul_of_nonneg_left (hb t ht) (pk_nonneg hκ ht)

lemma I0_norm (hκ : 0 < κ) (hb : ∀ t > 0, ‖F t‖ ≤ B) {z : ℝ} (hz : 0 < z) :
    ‖I0 κ F z‖ ≤ (Real.sinh (κ * z) / z - κ) * B := by
  rw [← qk_integral hκ hz, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((qk_int hκ z).mul_const B) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (qk_nonneg hκ ht.1)]
  exact mul_le_mul_of_nonneg_left (hb t ht.1) (qk_nonneg hκ ht.1)

lemma I1_norm (hκ : 0 < κ) (hb : ∀ t > 0, ‖F t‖ ≤ B) {z : ℝ} (hz : 0 < z) :
    ‖I1 κ F z‖ ≤ Real.exp (-(κ * z)) / z * B := by
  rw [← pk_integral hκ hz, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((pk_int hκ hz).mul_const B) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
  have ht : 0 < t := hz.trans ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pk_nonneg hκ ht)]
  exact mul_le_mul_of_nonneg_left (hb t ht) (pk_nonneg hκ ht)

lemma I0_hasDerivAt (hκ : 0 < κ) (hc : ContinuousOn F (Ioi 0)) (hb : ∀ t > 0, ‖F t‖ ≤ B) {z : ℝ}
    (hz : 0 < z) : HasDerivAt (I0 κ F) (((qq κ z / z ^ 2 : ℝ) : ℂ) * F z) z := by
  have hco : ContinuousOn (fun t => ((qq κ t / t ^ 2 : ℝ) : ℂ) * F t) (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (qk_cont κ)).mul hc
  have h := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := z)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).2 (I0_int hκ hc hb z))
    (hco.stronglyMeasurableAtFilter isOpen_Ioi z hz) (hco.continuousAt (isOpen_Ioi.mem_nhds (mem_Ioi.2 hz)))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.2 hz)] with w hw
  rw [I0, intervalIntegral.integral_of_le (le_of_lt hw)]

lemma I1_hasDerivAt (hκ : 0 < κ) (hc : ContinuousOn F (Ioi 0)) (hb : ∀ t > 0, ‖F t‖ ≤ B) {z : ℝ}
    (hz : 0 < z) : HasDerivAt (I1 κ F) (-(((pp κ z / z ^ 2 : ℝ) : ℂ) * F z)) z := by
  have hco : ContinuousOn (fun t => ((pp κ t / t ^ 2 : ℝ) : ℂ) * F t) (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (pk_cont κ)).mul hc
  have h2 : 0 < z / 2 := by positivity
  have hi := I1_int hκ hc hb h2
  have h := intervalIntegral.integral_hasDerivAt_right (a := z / 2) (b := z)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      (hi.mono_set Ioc_subset_Ioi_self))
    (hco.stronglyMeasurableAtFilter isOpen_Ioi z hz) (hco.continuousAt (isOpen_Ioi.mem_nhds (mem_Ioi.2 hz)))
  refine (h.const_sub (I1 κ F (z / 2))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (show z ∈ Ioi (z / 2) from half_lt_self hz)] with w hw
  have hw : z / 2 < w := hw
  rw [I1, I1, intervalIntegral.integral_of_le hw.le, ← Ioc_union_Ioi_eq_Ioi hw.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi hw.le))]
  ring

theorem deriv_ok (hκ : 0 < κ) (hc : ContinuousOn F (Ioi 0)) (hb : ∀ t > 0, ‖F t‖ ≤ B) {z : ℝ}
    (hz : 0 < z) :
    HasDerivAt (sol κ F) (dsol κ F z) z ∧ HasDerivAt (dsol κ F) (ddsol κ F z) z := by
  have h0 := I0_hasDerivAt hκ hc hb hz
  have h1 := I1_hasDerivAt hκ hc hb hz
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  constructor
  · refine ((((pp_hasDerivAt κ z).ofReal_comp.mul h0).add
      ((qq_hasDerivAt κ z).ofReal_comp.mul h1)).neg.div_const ((κ : ℂ) ^ 3)).congr_deriv ?_
    unfold dsol
    push_cast
    ring
  · refine ((((pp'_hasDerivAt κ hz.ne').ofReal_comp.mul h0).add
      ((qq'_hasDerivAt κ hz.ne').ofReal_comp.mul h1)).neg.div_const ((κ : ℂ) ^ 3)).congr_deriv ?_
    have w : (pp κ z : ℂ) * qq' κ z - pp' κ z * qq κ z = κ ^ 3 * z ^ 2 := by
      exact_mod_cast wronskian κ z
    unfold ddsol dsol sol
    push_cast
    field_simp
    linear_combination (F z) * w

theorem deriv_holds : Deriv := fun _ hκ _ _ hc hF _ hz => deriv_ok hκ hc (fun _ ht => src_le hF ht) hz

end CleanHRT.Ode
