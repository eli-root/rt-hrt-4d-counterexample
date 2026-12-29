import Mathlib

/-!
# Convolution on `L¹(ℝ; R)` for a complex Banach algebra `R`
-/

open MeasureTheory Filter Topology Set
open scoped Convolution

noncomputable section
namespace CleanHRT.Conv

section General
variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- The multiplication as a bilinear map. -/
abbrev M (R : Type*) [NormedCommRing R] [NormedAlgebra ℂ R] : R →L[ℂ] R →L[ℂ] R :=
  ContinuousLinearMap.mul ℂ R

/-- Pointwise convolution. -/
def cfun (a b : ℝ → R) : ℝ → R := a ⋆[M R, volume] b

omit [CompleteSpace R] in
theorem cfun_apply (a b : ℝ → R) (k : ℝ) : cfun a b k = ∫ t, a t * b (k - t) := rfl

omit [CompleteSpace R] in
theorem cfun_congr {a a' b b' : ℝ → R} (ha : a =ᵐ[volume] a') (hb : b =ᵐ[volume] b') :
    cfun a b = cfun a' b' := convolution_congr (M R) ha hb

omit [CompleteSpace R] in
theorem ae_exists {a b : ℝ → R} (ha : Integrable a) (hb : Integrable b) :
    ∀ᵐ k : ℝ, Integrable fun t => a t * b (k - t) :=
  Integrable.ae_convolution_exists (L := M R) ha hb

omit [CompleteSpace R] in
theorem integrable_cfun {a b : ℝ → R} (ha : Integrable a) (hb : Integrable b) :
    Integrable (cfun a b) := ha.integrable_convolution (M R) hb

omit [CompleteSpace R] in
theorem integral_norm_cfun_le {a b : ℝ → R} (ha : Integrable a) (hb : Integrable b) :
    ∫ k, ‖cfun a b k‖ ≤ (∫ k, ‖a k‖) * ∫ k, ‖b k‖ := by
  have h1 := integral_convolution (μ := (volume : Measure ℝ)) (ν := volume)
    (ContinuousLinearMap.mul ℝ ℝ) ha.norm hb.norm
  have h2 := ha.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hb.norm
  simp only [ContinuousLinearMap.mul_apply'] at h1
  rw [← h1]
  refine integral_mono_ae (integrable_cfun ha hb).norm h2 ?_
  filter_upwards [ae_exists ha hb, ha.norm.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ)
    hb.norm] with k hk hk'
  rw [cfun_apply, convolution_def]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hk.norm hk' fun t => ?_)
  exact norm_mul_le _ _

/-- Convolution on `L¹`. -/
def cL (a b : Lp R 1 (volume : Measure ℝ)) : Lp R 1 (volume : Measure ℝ) :=
  (integrable_cfun (L1.integrable_coeFn a) (L1.integrable_coeFn b)).toL1 _

omit [CompleteSpace R] in
theorem coe_cL (a b : Lp R 1 (volume : Measure ℝ)) : cL a b =ᵐ[volume] cfun a b :=
  Integrable.coeFn_toL1 _

omit [CompleteSpace R] in
theorem norm_cL_le (a b : Lp R 1 (volume : Measure ℝ)) : ‖cL a b‖ ≤ ‖a‖ * ‖b‖ := by
  have h : ∫ k, ‖cL a b k‖ = ∫ k, ‖cfun (a : ℝ → R) b k‖ :=
    integral_congr_ae ((coe_cL a b).fun_comp norm)
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, h]
  exact integral_norm_cfun_le (L1.integrable_coeFn a) (L1.integrable_coeFn b)

omit [CompleteSpace R] in
theorem cL_add_left (a a' b : Lp R 1 (volume : Measure ℝ)) :
    cL (a + a') b = cL a b + cL a' b := by
  apply Lp.ext
  have ha := L1.integrable_coeFn a
  have ha' := L1.integrable_coeFn a'
  have hb := L1.integrable_coeFn b
  filter_upwards [coe_cL (a + a') b, coe_cL a b, coe_cL a' b, Lp.coeFn_add (cL a b) (cL a' b),
    ae_exists ha hb, ae_exists ha' hb] with k h1 h2 h3 h4 h5 h6
  rw [h1, h4, Pi.add_apply, h2, h3, cfun_congr (Lp.coeFn_add a a') EventuallyEq.rfl,
    cfun_apply, cfun_apply, cfun_apply, ← integral_add h5 h6]
  simp only [Pi.add_apply, add_mul]

omit [CompleteSpace R] in
theorem cL_add_right (a b b' : Lp R 1 (volume : Measure ℝ)) :
    cL a (b + b') = cL a b + cL a b' := by
  apply Lp.ext
  have ha := L1.integrable_coeFn a
  have hb' := L1.integrable_coeFn b'
  have hb := L1.integrable_coeFn b
  filter_upwards [coe_cL a (b + b'), coe_cL a b, coe_cL a b', Lp.coeFn_add (cL a b) (cL a b'),
    ae_exists ha hb, ae_exists ha hb'] with k h1 h2 h3 h4 h5 h6
  rw [h1, h4, Pi.add_apply, h2, h3, cfun_congr EventuallyEq.rfl (Lp.coeFn_add b b'),
    cfun_apply, cfun_apply, cfun_apply, ← integral_add h5 h6]
  simp only [Pi.add_apply, mul_add]

omit [CompleteSpace R] in
theorem cL_smul_left (c : ℂ) (a b : Lp R 1 (volume : Measure ℝ)) :
    cL (c • a) b = c • cL a b := by
  apply Lp.ext
  filter_upwards [coe_cL (c • a) b, coe_cL a b, Lp.coeFn_smul c (cL a b)] with k h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, cfun_congr (Lp.coeFn_smul c a) EventuallyEq.rfl,
    cfun_apply, cfun_apply, ← integral_smul]
  simp only [Pi.smul_apply, smul_mul_assoc]

omit [CompleteSpace R] in
theorem cL_smul_right (c : ℂ) (a b : Lp R 1 (volume : Measure ℝ)) :
    cL a (c • b) = c • cL a b := by
  apply Lp.ext
  filter_upwards [coe_cL a (c • b), coe_cL a b, Lp.coeFn_smul c (cL a b)] with k h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, cfun_congr EventuallyEq.rfl (Lp.coeFn_smul c b),
    cfun_apply, cfun_apply, ← integral_smul]
  simp only [Pi.smul_apply, mul_smul_comm]

/-- Convolution as a continuous bilinear map. -/
def cvL (R : Type*) [NormedCommRing R] [NormedAlgebra ℂ R] :
    Lp R 1 (volume : Measure ℝ) →L[ℂ] Lp R 1 (volume : Measure ℝ) →L[ℂ]
      Lp R 1 (volume : Measure ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ cL cL_add_left cL_smul_left cL_add_right cL_smul_right) 1
    fun a b => by simpa using norm_cL_le a b

omit [CompleteSpace R] in
theorem cvL_apply (a b : Lp R 1 (volume : Measure ℝ)) : cvL R a b = cL a b := rfl

/-- Integrals against a character are multiplicative. -/
theorem integral_char (χ : R →L[ℂ] ℂ) (hχ : ∀ x y, χ (x * y) = χ x * χ y) (y : ℝ)
    (a b : Lp R 1 (volume : Measure ℝ)) :
    ∫ k : ℝ, Complex.exp (Complex.I * k * y) * χ (cL a b k) =
      (∫ k : ℝ, Complex.exp (Complex.I * k * y) * χ (a k)) *
        ∫ k : ℝ, Complex.exp (Complex.I * k * y) * χ (b k) := by
  have ha := L1.integrable_coeFn a
  have hb := L1.integrable_coeFn b
  have key : ∀ c : Lp R 1 (volume : Measure ℝ),
      Integrable fun k : ℝ => Complex.exp (Complex.I * k * y) * χ (c k) := by
    intro c
    refine (χ.integrable_comp (L1.integrable_coeFn c)).bdd_mul (c := 1)
      (by fun_prop) (ae_of_all _ fun k => ?_)
    have : Complex.I * k * y = ((k * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h1 := integral_convolution (μ := (volume : Measure ℝ)) (ν := volume)
    (ContinuousLinearMap.mul ℂ ℂ) (key a) (key b)
  rw [ContinuousLinearMap.mul_apply'] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [coe_cL a b, ae_exists ha hb] with k h2 h3
  rw [h2, cfun_apply, ← χ.integral_comp_comm h3, convolution_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ContinuousLinearMap.mul_apply', hχ]
  have : Complex.exp (Complex.I * k * y) =
      Complex.exp (Complex.I * t * y) * Complex.exp (Complex.I * ((k - t : ℝ) : ℂ) * y) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

end General
end CleanHRT.Conv
