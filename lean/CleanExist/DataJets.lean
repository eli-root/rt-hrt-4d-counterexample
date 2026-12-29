import CleanExist.NonlinearAlg

/-!
# Jets of the edge data

`e(y) / (1+z²)²` and its derivatives are sums of products `φ(y) r(z)` with `φ ∈ {e, e', e''}`.
Each product is `lam` of a scalar `L¹` function of the frequency times a fixed element of `EE`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction ComplexConjugate FourierTransform

noncomputable section
namespace CleanHRT

/-- Mathlib's Fourier transform of a smooth function with compact support. -/
theorem exists_fourier {φ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) :
    ∃ b : ℝ → ℂ, Integrable b ∧ (∀ k, b (-k) = conj (b k)) ∧
      ∀ y : ℝ, ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * y) : ℝ) : ℂ) * Complex.I) * b ξ
        = (φ y : ℂ) := by
  have h1' : ContDiff ℝ ∞ (fun y => (φ y : ℂ)) := Complex.ofRealCLM.contDiff.comp h1
  have h2' : HasCompactSupport (fun y => (φ y : ℂ)) := h2.comp_left Complex.ofReal_zero
  let F : SchwartzMap ℝ ℂ := h2'.toSchwartzMap h1'
  have hF : ∀ y, F y = (φ y : ℂ) := fun y => rfl
  have hF' : (F : ℝ → ℂ) = fun y => (φ y : ℂ) := rfl
  have hI : Integrable (𝓕 (F : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 F).integrable
  refine ⟨𝓕 (F : ℝ → ℂ), hI, fun k => ?_, fun y => ?_⟩
  · rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hF, smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    congr 2
    push_cast; ring
  · have h3 := congrFun (F.continuous.fourierInv_fourier_eq F.integrable hI) y
    rw [Real.fourierInv_eq', hF] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm ξ y]

/-- A smooth function with compact support is `∫ exp(iky) a(k) dk` with `a` integrable. -/
theorem exists_transform {φ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) :
    ∃ a : ℝ → ℂ, Integrable a ∧ (∀ k, a (-k) = conj (a k)) ∧
      ∀ y : ℝ, ∫ k : ℝ, Complex.exp (Complex.I * k * y) * a k = (φ y : ℂ) := by
  obtain ⟨b, hb, hbc, hbi⟩ := exists_fourier h1 h2
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨fun k => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * b (k / (2 * Real.pi)),
    (hb.comp_div hpi).const_mul _, fun k => ?_, fun y => ?_⟩
  · beta_reduce
    rw [map_mul, neg_div, hbc, ← Complex.ofReal_inv, Complex.conj_ofReal]
  · have h4 := Measure.integral_comp_div (fun ξ : ℝ =>
      Complex.exp (((2 * Real.pi * (ξ * y) : ℝ) : ℂ) * Complex.I) * b ξ) (2 * Real.pi)
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), hbi, Complex.real_smul] at h4
    rw [← inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hpi) (φ y : ℂ), ← h4,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have : ((2 * Real.pi * (k / (2 * Real.pi) * y) : ℝ) : ℂ) * Complex.I
        = Complex.I * k * y := by
      have : 2 * Real.pi * (k / (2 * Real.pi) * y) = k * y := by field_simp
      rw [this]; push_cast; ring
    simp only [this]; ring

/-- A product `φ(y) r(z)` is in the image of `lam`. -/
theorem exists_lam {φ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) {r : ℝ → ℝ}
    (hr : Continuous r) {C : ℝ} (hC : ∀ z > 0, |r z| ≤ C) :
    ∃ j : AA, IsHerm j ∧ ∀ s ∈ upper, ((φ s.1 * r s.2 : ℝ) : ℂ) = lam j s := by
  obtain ⟨a, ha, hac, hai⟩ := exists_transform h1 h2
  let ζ : EE := BoundedContinuousFunction.ofNormedAddCommGroup (fun z : HL => ((r z : ℝ) : ℂ))
    (by fun_prop) C fun z => by rw [Complex.norm_real]; exact hC z z.2
  have hζ : ∀ z : HL, ζ z = ((r z : ℝ) : ℂ) := fun z => rfl
  have hint : Integrable fun k => a k • ζ := ha.smul_const ζ
  have hco := hint.coeFn_toL1
  refine ⟨hint.toL1 _, ?_, fun s hs => ?_⟩
  · filter_upwards [hco, ae_neg hco] with k h3 h4 z
    rw [h3, h4, hac, smul_apply, smul_apply, hζ, smul_eq_mul, smul_eq_mul, map_mul,
      Complex.conj_ofReal]
  · have hs' : 0 < s.2 := hs
    rw [lam_eq _ hs', Complex.ofReal_mul, ← hai, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [hco] with k h3
    rw [h3, map_smul, smul_eq_mul, mul_assoc]; rfl

/-! ### The profile in `z` -/

def r0 (z : ℝ) : ℝ := 1 / (1 + z ^ 2) ^ 2
def r1 (z : ℝ) : ℝ := -4 * z / (1 + z ^ 2) ^ 3
def r2 (z : ℝ) : ℝ := (20 * z ^ 2 - 4) / (1 + z ^ 2) ^ 4

theorem hasDerivAt_r0 (z : ℝ) : HasDerivAt r0 (r1 z) z := by
  have h : HasDerivAt (fun z : ℝ => (1 + z ^ 2)) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add 1
  have h0 : (1 + z ^ 2) ≠ 0 := by positivity
  refine ((hasDerivAt_const z (1 : ℝ)).div (h.pow 2) (pow_ne_zero 2 h0)).congr_deriv ?_
  simp only [r1, Pi.pow_apply]; field_simp; ring

theorem hasDerivAt_r1 (z : ℝ) : HasDerivAt r1 (r2 z) z := by
  have h : HasDerivAt (fun z : ℝ => (1 + z ^ 2)) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add 1
  have h0 : (1 + z ^ 2) ≠ 0 := by positivity
  refine (((hasDerivAt_id z).const_mul (-4)).div (h.pow 3) (pow_ne_zero 3 h0)).congr_deriv ?_
  simp only [r2, id, Pi.pow_apply]; field_simp; ring

theorem cont_r0 : Continuous r0 := by
  unfold r0; fun_prop (disch := intros; positivity)
theorem cont_r1 : Continuous r1 := by
  unfold r1; fun_prop (disch := intros; positivity)
theorem cont_r2 : Continuous r2 := by
  unfold r2; fun_prop (disch := intros; positivity)

/-- The weighted profile of `U_z / z`. -/
def rw' (z : ℝ) : ℝ := (1 + z) * (-4) / (1 + z ^ 2) ^ 3

theorem cont_rw : Continuous rw' := by
  unfold rw'; fun_prop (disch := intros; positivity)

theorem frac_bound {N C z : ℝ} {m n : ℕ} (hC : 0 ≤ C) (h : |N| ≤ C * (1 + z ^ 2) ^ m)
    (hmn : m ≤ n) : |N / (1 + z ^ 2) ^ n| ≤ C := by
  have h1 : (1 : ℝ) ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg z]
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + z ^ 2) ^ n), div_le_iff₀ (by positivity)]
  exact h.trans (by gcongr)

theorem one_add_le {z : ℝ} : 1 + z ≤ 2 * (1 + z ^ 2) := by nlinarith [sq_nonneg (z - 1), sq_nonneg z]

theorem b0 {z : ℝ} : |r0 z| ≤ 1 := frac_bound (m := 0) (by norm_num) (by simp) (by norm_num)

theorem b1 {z : ℝ} (hz : 0 < z) : |r1 z| ≤ 4 :=
  frac_bound (m := 1) (by norm_num) (by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z - 1), sq_nonneg z]) (by norm_num)

theorem b0' {z : ℝ} (hz : 0 < z) : |(1 + z) * r0 z| ≤ 2 := by
  rw [r0, mul_one_div]
  refine frac_bound (m := 1) (by norm_num) ?_ (by norm_num)
  rw [abs_of_pos (by positivity), pow_one]; exact one_add_le

theorem b1' {z : ℝ} (hz : 0 < z) : |(1 + z) * r1 z| ≤ 8 := by
  rw [r1, ← mul_div_assoc]
  refine frac_bound (m := 2) (by norm_num) ?_ (by norm_num)
  have h1 : z ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (z - 1), sq_nonneg z]
  have h2 : (1 + z) * z ≤ 2 * (1 + z ^ 2) * (1 + z ^ 2) :=
    mul_le_mul one_add_le h1 hz.le (by positivity)
  rw [abs_mul, abs_mul, abs_of_pos hz, abs_of_pos (by positivity : 0 < 1 + z)]
  norm_num; linarith

theorem b2' {z : ℝ} (hz : 0 < z) : |(1 + z) * r2 z| ≤ 40 := by
  rw [r2, ← mul_div_assoc]
  refine frac_bound (m := 2) (by norm_num) ?_ (by norm_num)
  have h1 : |20 * z ^ 2 - 4| ≤ 20 * (1 + z ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + z)]
  calc (1 + z) * |20 * z ^ 2 - 4| ≤ (2 * (1 + z ^ 2)) * (20 * (1 + z ^ 2)) :=
        mul_le_mul one_add_le h1 (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem bw {z : ℝ} (hz : 0 < z) : |rw' z| ≤ 8 := by
  rw [rw']
  refine frac_bound (m := 1) (by norm_num) ?_ (by norm_num)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + z)]
  norm_num; linarith [one_add_le (z := z)]

/-! ### Derivatives of products -/

theorem pd_prod {φ φ' r r' : ℝ → ℝ} (hφ : ∀ y, HasDerivAt φ (φ' y) y)
    (hr : ∀ z, HasDerivAt r (r' z) z) :
    (pd 0 fun s => φ s.1 * r s.2) = (fun s => φ' s.1 * r s.2) ∧
    (pd 1 fun s => φ s.1 * r s.2) = fun s => φ s.1 * r' s.2 := by
  have h : ∀ s : Plane, fderiv ℝ (fun s : Plane => φ s.1 * r s.2) s = _ := fun s =>
    (((hφ s.1).hasFDerivAt.comp s hasFDerivAt_fst).mul
      ((hr s.2).hasFDerivAt.comp s hasFDerivAt_snd)).fderiv
  constructor
  · funext s; rw [pd, h]; simp [pbasis]; ring
  · funext s; rw [pd, h]; simp [pbasis]

theorem dataJets : DataJets := by
  intro e he hc
  have he1 : ContDiff ℝ ∞ (deriv e) := (contDiff_infty_iff_deriv.1 he).2
  have he2 : ContDiff ℝ ∞ (deriv (deriv e)) := (contDiff_infty_iff_deriv.1 he1).2
  have d0 : ∀ y, HasDerivAt e (deriv e y) y := fun y =>
    ((he.differentiable (by simp)) y).hasDerivAt
  have d1 : ∀ y, HasDerivAt (deriv e) (deriv (deriv e) y) y := fun y =>
    ((he1.differentiable (by simp)) y).hasDerivAt
  have cw : Continuous fun z : ℝ => 1 + z := by fun_prop
  obtain ⟨jy, hy, ly⟩ := exists_lam he1 hc.deriv cont_r0 fun z _ => b0
  obtain ⟨jz, hz, lz⟩ := exists_lam he hc cont_r1 fun z h => b1 h
  obtain ⟨jyy, hyy, lyy⟩ := exists_lam he2 hc.deriv.deriv (r := fun z => (1 + z) * r0 z) (cw.mul cont_r0) fun z h => b0' h
  obtain ⟨jyz, hyz, lyz⟩ := exists_lam he1 hc.deriv (r := fun z => (1 + z) * r1 z) (cw.mul cont_r1) fun z h => b1' h
  obtain ⟨jzz, hzz, lzz⟩ := exists_lam he hc (r := fun z => (1 + z) * r2 z) (cw.mul cont_r2) fun z h => b2' h
  obtain ⟨jw, hw, lw⟩ := exists_lam he hc cont_rw fun z h => bw h
  have hU : (fun s : Plane => e s.1 / (1 + s.2 ^ 2) ^ 2) = fun s => e s.1 * r0 s.2 := by
    funext s; rw [r0, mul_one_div]
  have p0 := pd_prod d0 hasDerivAt_r0
  have py := pd_prod d1 hasDerivAt_r0
  have pz := pd_prod d0 hasDerivAt_r1
  refine ⟨jy, jz, jyy, jyz, jzz, jw, jyy + jzz - (2 : ℂ) • jw, ?_, ?_⟩
  · have h2 : IsHerm ((2 : ℂ) • jw) := by simpa using hw.smul 2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hy, hz, hyy, hyz, hzz, hw, (hyy.add hzz).sub h2]
  · rw [hU]
    constructor
    · have : ContDiff ℝ 2 fun s : Plane => e s.1 * (1 / (1 + s.2 ^ 2) ^ 2) := by
        refine ((contDiff_infty.1 he 2).comp contDiff_fst).mul
          (contDiff_const.div (by fun_prop) fun s => by positivity)
      exact this.contDiffOn
    · intro s hs; rw [p0.1, ly s hs]
    · intro s hs; rw [p0.2, lz s hs]
    · intro s hs; rw [p0.1, py.1, ← lyy s hs]; congr 1; ring
    · intro s hs; rw [p0.2, pz.1, ← lyz s hs]; congr 1; ring
    · intro s hs; rw [p0.1, py.2, ← lyz s hs]; congr 1; ring
    · intro s hs; rw [p0.2, pz.2, ← lzz s hs]; congr 1; ring
    · intro s hs
      have hs' : (s.2 : ℝ) ≠ 0 := ne_of_gt hs
      rw [p0.2, ← lw s hs]; congr 1
      simp only [r1, rw']; field_simp
    · rfl

end CleanHRT
