import TwoTeeth.Interface

/-!
# The change of variables for the kernel of four point teeth

`pointKernel a b s t` is an integral over the upper half-plane. In the coordinates
`p = (t w + s) / (w + 1)`, `w = m exp (l + i θ)`, it becomes the integral of `stripFun h l θ` over
the strip `0 < θ < π`, times an explicit positive factor (`pointKernel_eq`). For `h > 0` the
function `stripFun h` is absolutely integrable over the strip, so the integral over `θ` may be done
first, and `angleInt h` is integrable (`angleInt_integrable`).

The Jacobian is taken once, for the composite map on `ℂ`: its real derivative is multiplication by a
complex number, whose real determinant is `Complex.normSq`.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT

namespace Strip

/-! ### Integrability over the strip -/

lemma stripFun_measurable (h : ℝ) : Measurable fun q : ℝ × ℝ => stripFun h q.1 q.2 := by
  unfold stripFun
  fun_prop

lemma one_add_sq_le_cosh_sq (l : ℝ) : 1 + l ^ 2 ≤ Real.cosh l ^ 2 := by
  have h1 : |l| ≤ |Real.sinh l| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg l)
  have h2 := sq_le_sq.2 h1
  rw [Real.cosh_sq']
  linarith

lemma cosh_mul_le {l h : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) :
    Real.cosh l * Real.cosh h ≤ Real.cosh (l + h) := by
  rw [Real.cosh_add]
  have := mul_nonneg (Real.sinh_nonneg_iff.2 hl) (Real.sinh_nonneg_iff.2 hh)
  linarith

/-- With `c = cos θ`, `σ = sin θ`: the factor `A + c` is at least `K`, and `σ⁴ ≤ 4 (B + c)²` makes
up for the other one. -/
lemma angular_bound {A B c σ K : ℝ} (hσ : σ ^ 2 + c ^ 2 = 1) (h0 : 0 < σ) (hK : 0 < K)
    (hA : 1 + K ≤ A) (hB : 1 ≤ B) :
    σ ^ 6 / ((A + c) ^ 2 * (B + c) ^ 2) ≤ 4 / K ^ 2 := by
  have hc : c ^ 2 < 1 := by nlinarith
  obtain ⟨c1, c2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one c).1 hc)
  have a1 : K ≤ A + c := by linarith
  have b1 : σ ^ 2 ≤ 2 * (B + c) := by nlinarith
  have b0 : 0 < B + c := by linarith
  have a0 : 0 < A + c := by linarith
  have e1 : σ ^ 4 ≤ 4 * (B + c) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg σ) b1 2
    nlinarith
  have e2 : σ ^ 6 ≤ σ ^ 4 := pow_le_pow_of_le_one h0.le (by nlinarith) (by norm_num)
  have e3 : K ^ 2 ≤ (A + c) ^ 2 := pow_le_pow_left₀ hK.le a1 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc σ ^ 6 * K ^ 2 ≤ (4 * (B + c) ^ 2) * (A + c) ^ 2 :=
        mul_le_mul (e2.trans e1) e3 (by positivity) (by positivity)
    _ = 4 * ((A + c) ^ 2 * (B + c) ^ 2) := by ring

/-- A bound uniform in `θ` and integrable in `l`. For `l ≥ 0` use `cosh (l + h) ≥ cosh l cosh h`,
for `l ≤ 0` the same for `l - h`. -/
lemma stripFun_bound {h l θ : ℝ} (hh : 0 < h) (hθ : θ ∈ Ioo 0 Real.pi) :
    |stripFun h l θ| ≤ 4 / (Real.cosh h - 1) ^ 2 * (1 + l ^ 2)⁻¹ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have h1 : 0 < Real.cosh h - 1 := sub_pos.2 (Real.one_lt_cosh.2 hh.ne')
  have hl0 : 1 ≤ Real.cosh l := Real.one_le_cosh l
  have hK : 0 < Real.cosh l * (Real.cosh h - 1) := by positivity
  have key : Real.sin θ ^ 6 / ((Real.cosh (l + h) + Real.cos θ) ^ 2
      * (Real.cosh (l - h) + Real.cos θ) ^ 2) ≤ 4 / (Real.cosh l * (Real.cosh h - 1)) ^ 2 := by
    rcases le_total 0 l with hl | hl
    · have := cosh_mul_le hl hh.le
      exact angular_bound (Real.sin_sq_add_cos_sq θ) hs hK (by nlinarith) (Real.one_le_cosh _)
    · have := cosh_mul_le (neg_nonneg.2 hl) hh.le
      rw [Real.cosh_neg, show -l + h = -(l - h) by ring, Real.cosh_neg] at this
      rw [mul_comm ((Real.cosh (l + h) + Real.cos θ) ^ 2)]
      exact angular_bound (Real.sin_sq_add_cos_sq θ) hs hK (by nlinarith) (Real.one_le_cosh _)
  have e1 : |stripFun h l θ| ≤ Real.sin θ ^ 6 / ((Real.cosh (l + h) + Real.cos θ) ^ 2
      * (Real.cosh (l - h) + Real.cos θ) ^ 2) := by
    unfold stripFun
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sin θ ^ 6),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.cosh (l + h) + Real.cos θ) ^ 2
        * (Real.cosh (l - h) + Real.cos θ) ^ 2)]
    gcongr
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  refine (e1.trans key).trans ?_
  rw [mul_pow, mul_comm, ← div_div, div_eq_mul_inv]
  gcongr
  exact one_add_sq_le_cosh_sq l

/-- `stripFun h` is absolutely integrable over `ℝ × (0, π)`. -/
lemma stripFun_integrable {h : ℝ} (hh : 0 < h) :
    Integrable (fun q : ℝ × ℝ => stripFun h q.1 q.2)
      (volume.prod (volume.restrict (Ioo 0 Real.pi))) := by
  have h1 : Integrable (fun q : ℝ × ℝ => 4 / (Real.cosh h - 1) ^ 2 * (1 + q.1 ^ 2)⁻¹)
      (volume.prod (volume.restrict (Ioo 0 Real.pi))) :=
    (integrable_inv_one_add_sq.const_mul (4 / (Real.cosh h - 1) ^ 2)).comp_fst _
  refine h1.mono' (stripFun_measurable h).aestronglyMeasurable ?_
  have e : (volume : Measure ℝ).prod (volume.restrict (Ioo 0 Real.pi))
      = (volume.prod volume).restrict (univ ×ˢ Ioo 0 Real.pi) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with q hq
  exact stripFun_bound hh hq.2

lemma angleInt_eq_Ioo (h l : ℝ) :
    angleInt h l = ∫ θ in Ioo 0 Real.pi, stripFun h l θ := by
  rw [angleInt, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

/-- Fubini on the strip. -/
lemma integral_angleInt {h : ℝ} (hh : 0 < h) :
    ∫ l, angleInt h l = ∫ q in univ ×ˢ Ioo 0 Real.pi, stripFun h q.1 q.2 := by
  have e : (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioo 0 Real.pi)
      = (volume : Measure ℝ).prod (volume.restrict (Ioo 0 Real.pi)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [e, integral_prod _ (stripFun_integrable hh)]
  exact integral_congr_ae (.of_forall fun l => angleInt_eq_Ioo h l)

/-! ### The map from the strip to the upper half-plane -/

/-- The open strip `0 < im ζ < π`. -/
def stripC : Set ℂ := {ζ | 0 < ζ.im ∧ ζ.im < Real.pi}

/-- `w = m exp ζ`. -/
def expMap (m : ℝ) (ζ : ℂ) : ℂ := m * Complex.exp ζ

/-- `p = (t w + s) / (w + 1)`, `w = m exp ζ`. -/
def stripMap (s t m : ℝ) (ζ : ℂ) : ℂ := (t * expMap m ζ + s) / (expMap m ζ + 1)

lemma isOpen_stripC : IsOpen stripC :=
  (isOpen_Ioo (a := (0 : ℝ)) (b := Real.pi)).preimage Complex.continuous_im

lemma expMap_im_pos {m : ℝ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ∈ stripC) : 0 < (expMap m ζ).im := by
  have hs : 0 < Real.sin ζ.im := Real.sin_pos_of_pos_of_lt_pi hζ.1 hζ.2
  rw [expMap, Complex.im_ofReal_mul, Complex.exp_im]
  positivity

lemma add_one_ne_zero_of_im {w : ℂ} (hw : 0 < w.im) : w + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma expMap_hasDerivAt (m : ℝ) (ζ : ℂ) : HasDerivAt (expMap m) (expMap m ζ) ζ :=
  (Complex.hasDerivAt_exp ζ).const_mul (m : ℂ)

lemma stripMap_hasDerivAt {s t m : ℝ} {ζ : ℂ} (hw : expMap m ζ + 1 ≠ 0) :
    HasDerivAt (stripMap s t m) ((t - s) * expMap m ζ / (expMap m ζ + 1) ^ 2) ζ := by
  have h1 := expMap_hasDerivAt m ζ
  refine (((h1.const_mul (t : ℂ)).add_const (s : ℂ)).div (h1.add_const 1) hw).congr_deriv ?_
  ring

/-- The real determinant of multiplication by `c`. -/
lemma det_mulC (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = Complex.normSq c := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq]

lemma stripMap_injOn {s t m : ℝ} (hst : s < t) (hm : 0 < m) : InjOn (stripMap s t m) stripC := by
  intro x hx y hy h
  have hx1 := add_one_ne_zero_of_im (expMap_im_pos hm hx)
  have hy1 := add_one_ne_zero_of_im (expMap_im_pos hm hy)
  have hts : (t : ℂ) - s ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact_mod_cast (sub_pos.2 hst).ne'
  rw [stripMap, stripMap, div_eq_div_iff hx1 hy1] at h
  have h2 : ((t : ℂ) - s) * (expMap m x - expMap m y) = 0 := by linear_combination h
  have h3 : expMap m x = expMap m y := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hts)
  have h4 : Complex.exp x = Complex.exp y :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hm.ne') h3
  have hp := Real.pi_pos
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hx.1]) hx.2.le
    (by linarith [hy.1]) hy.2.le h4

/-- The strip is mapped onto the upper half-plane; the inverse is `ζ = log (w / m)`,
`w = (p - s) / (t - p)`. -/
lemma stripMap_image {s t m : ℝ} (hst : s < t) (hm : 0 < m) :
    stripMap s t m '' stripC = {p : ℂ | 0 < p.im} := by
  have hts : 0 < t - s := sub_pos.2 hst
  ext p
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    have hw := expMap_im_pos hm hζ
    have hn : 0 < Complex.normSq (expMap m ζ + 1) :=
      Complex.normSq_pos.2 (add_one_ne_zero_of_im hw)
    have : (stripMap s t m ζ).im
        = (t - s) * (expMap m ζ).im / Complex.normSq (expMap m ζ + 1) := by
      rw [stripMap, Complex.div_im]
      simp
      field_simp
      ring
    show 0 < (stripMap s t m ζ).im
    rw [this]
    positivity
  · intro hp
    have hp : 0 < p.im := hp
    have h1 : (t : ℂ) - p ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    have hn : 0 < Complex.normSq ((t : ℂ) - p) := Complex.normSq_pos.2 h1
    have hw : 0 < ((p - s) / (t - p)).im := by
      have : ((p - s) / (t - p)).im = (t - s) * p.im / Complex.normSq ((t : ℂ) - p) := by
        rw [Complex.div_im]
        simp
        field_simp
        ring
      rw [this]
      positivity
    set w : ℂ := (p - s) / (t - p) with hwdef
    have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    have hv : 0 < (w / m).im := by
      rw [Complex.div_ofReal_im]
      positivity
    have hv0 : w / m ≠ 0 := by
      intro h
      rw [h] at hv
      simp at hv
    have hE : expMap m (Complex.log (w / m)) = w := by
      rw [expMap, Complex.exp_log hv0]
      field_simp
    refine ⟨Complex.log (w / m), ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.log_im]
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hv.le) fun h => ?_
      exact hv.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    · rw [Complex.log_im]
      exact Complex.arg_lt_pi_iff.2 (Or.inr hv.ne')
    · rw [stripMap, hE, hwdef]
      have h2 : (t : ℂ) - s ≠ 0 := by
        rw [← Complex.ofReal_sub]
        exact_mod_cast hts.ne'
      have h3 : (p - s) / (t - p) + 1 ≠ 0 := by
        rw [div_add_one h1]
        have : p - s + (t - p) = (t : ℂ) - s := by ring
        rw [this]
        exact div_ne_zero h2 h1
      rw [div_eq_iff h3]
      field_simp
      ring

/-! ### The integrand in the new coordinates -/

lemma pow_four_re (w : ℂ) : (w ^ 4).re = w.re ^ 4 - 6 * w.re ^ 2 * w.im ^ 2 + w.im ^ 4 := by
  rw [show w ^ 4 = w * w * w * w by ring]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

lemma pow_four_im (w : ℂ) : (w ^ 4).im = 4 * w.re * w.im * (w.re ^ 2 - w.im ^ 2) := by
  rw [show w ^ 4 = w * w * w * w by ring]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

/-- `shearNum s t p = Re ((p - s)⁴ conj (p - t)⁴)`. -/
lemma shearNum_complex (s t : ℝ) (p : ℂ) :
    shearNum s t (p.re, p.im) = ((p - s) ^ 4 * (starRingEnd ℂ) ((p - t) ^ 4)).re := by
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, pow_four_re, pow_four_re, pow_four_im,
    pow_four_im]
  simp only [shearNum, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma sq_add_sq_complex (x : ℝ) (p : ℂ) :
    (p.re - x) ^ 2 + p.im ^ 2 = Complex.normSq (p - x) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

lemma cos_four_mul (θ : ℝ) :
    Real.cos (4 * θ) = Real.cos θ ^ 4 - 6 * Real.cos θ ^ 2 * Real.sin θ ^ 2 + Real.sin θ ^ 4 := by
  rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]
  linear_combination (7 * Real.cos θ ^ 2 - Real.sin θ ^ 2 - 1) * Real.sin_sq_add_cos_sq θ

/-- `|P w + Q|² = 2 P Q |w| (cosh k + cos θ)` for `w = R (c + i σ)`, `P R = Q exp k`. -/
lemma lin_sq {P Q R k c σ : ℝ} (hσ : σ ^ 2 + c ^ 2 = 1) (hP : P * R = Q * Real.exp k) :
    (P * (R * c) + Q) ^ 2 + (P * (R * σ)) ^ 2 = 2 * P * Q * R * (Real.cosh k + c) := by
  have he : Real.exp k * Real.exp (-k) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.cosh_eq]
  linear_combination P ^ 2 * R ^ 2 * hσ + (P * R - Q * Real.exp (-k)) * hP - Q ^ 2 * he

/-- Jacobian times integrand is `stripFun`, up to the constant. Here `m` is fixed by
`(t - a) m = (s - a) exp h` and `(t - b) m = (s - b) exp (-h)`. -/
lemma kern_stripMap {a b s t h m : ℝ} (hba : b < a) (has : a < s) (hst : s < t) (hm : 0 < m)
    (h1 : (t - a) * m = (s - a) * Real.exp h) (h2 : (t - b) * m = (s - b) * Real.exp (-h))
    {ζ : ℂ} (hζ : ζ ∈ stripC) :
    Complex.normSq ((t - s) * expMap m ζ / (expMap m ζ + 1) ^ 2)
        * kern a b s t ((stripMap s t m ζ).re, (stripMap s t m ζ).im)
      = 1 / (16 * ((s - a) * (t - a) * (s - b) * (t - b)) ^ 2) * stripFun h ζ.re ζ.im := by
  have hw := expMap_im_pos hm hζ
  have hw1 := add_one_ne_zero_of_im hw
  have hre : (expMap m ζ).re = m * Real.exp ζ.re * Real.cos ζ.im := by
    rw [expMap, Complex.re_ofReal_mul, Complex.exp_re, mul_assoc]
  have him : (expMap m ζ).im = m * Real.exp ζ.re * Real.sin ζ.im := by
    rw [expMap, Complex.im_ofReal_mul, Complex.exp_im, mul_assoc]
  have hP1 : (t - a) * (m * Real.exp ζ.re) = (s - a) * Real.exp (ζ.re + h) := by
    rw [Real.exp_add]
    linear_combination Real.exp ζ.re * h1
  have hP2 : (t - b) * (m * Real.exp ζ.re) = (s - b) * Real.exp (ζ.re - h) := by
    rw [sub_eq_add_neg ζ.re h, Real.exp_add]
    linear_combination Real.exp ζ.re * h2
  have hR : 0 < m * Real.exp ζ.re := by positivity
  have hσ := Real.sin_sq_add_cos_sq ζ.im
  have hs0 : 0 < Real.sin ζ.im := Real.sin_pos_of_pos_of_lt_pi hζ.1 hζ.2
  have hc : -1 < Real.cos ζ.im := by nlinarith [Real.neg_one_le_cos ζ.im]
  have hE1 : 0 < Real.cosh (ζ.re + h) + Real.cos ζ.im := by
    linarith [Real.one_le_cosh (ζ.re + h)]
  have hE2 : 0 < Real.cosh (ζ.re - h) + Real.cos ζ.im := by
    linarith [Real.one_le_cosh (ζ.re - h)]
  have hW : 0 < Complex.normSq (expMap m ζ + 1) := Complex.normSq_pos.2 hw1
  -- `p - x = ((t - x) w + (s - x)) / (w + 1)` for real `x`, and its square norm
  have hlin : ∀ x : ℝ, stripMap s t m ζ - x
      = (((t - x : ℝ) : ℂ) * expMap m ζ + ((s - x : ℝ) : ℂ)) / (expMap m ζ + 1) := by
    intro x
    rw [stripMap]
    push_cast
    field_simp
    ring
  have hN : ∀ x : ℝ, Complex.normSq (stripMap s t m ζ - x)
      = (((t - x) * (m * Real.exp ζ.re * Real.cos ζ.im) + (s - x)) ^ 2
          + ((t - x) * (m * Real.exp ζ.re * Real.sin ζ.im)) ^ 2)
        / Complex.normSq (expMap m ζ + 1) := by
    intro x
    rw [hlin x, map_div₀]
    congr 1
    rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, hre, him]
    ring
  have hw0 : (m * Real.exp ζ.re * Real.cos ζ.im) ^ 2 + (m * Real.exp ζ.re * Real.sin ζ.im) ^ 2
      = (m * Real.exp ζ.re) ^ 2 := by linear_combination (m * Real.exp ζ.re) ^ 2 * hσ
  have Na := hN a
  rw [lin_sq hσ hP1] at Na
  have Nb := hN b
  rw [lin_sq hσ hP2] at Nb
  have Ns : Complex.normSq (stripMap s t m ζ - s)
      = (t - s) ^ 2 * (m * Real.exp ζ.re) ^ 2 / Complex.normSq (expMap m ζ + 1) := by
    rw [hN s]
    congr 1
    linear_combination (t - s) ^ 2 * hw0
  have Nt : Complex.normSq (stripMap s t m ζ - t)
      = (t - s) ^ 2 / Complex.normSq (expMap m ζ + 1) := by
    rw [hN t]
    congr 1
    ring
  -- the height, the shears and the Jacobian
  have hIm : (stripMap s t m ζ).im
      = (t - s) * (m * Real.exp ζ.re * Real.sin ζ.im) / Complex.normSq (expMap m ζ + 1) := by
    rw [← him, stripMap, Complex.div_im, ← sub_div]
    congr 1
    simp only [Complex.add_im, Complex.add_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  have hSh : shearNum s t ((stripMap s t m ζ).re, (stripMap s t m ζ).im)
      = (t - s) ^ 8 / Complex.normSq (expMap m ζ + 1) ^ 4
        * ((m * Real.exp ζ.re) ^ 4 * Real.cos (4 * ζ.im)) := by
    have h4 : (expMap m ζ ^ 4).re = (m * Real.exp ζ.re) ^ 4 * Real.cos (4 * ζ.im) := by
      rw [pow_four_re, hre, him, cos_four_mul]
      ring
    have hz : (stripMap s t m ζ - s) ^ 4 * (starRingEnd ℂ) ((stripMap s t m ζ - t) ^ 4)
        = (((t - s) ^ 8 / Complex.normSq (expMap m ζ + 1) ^ 4 : ℝ) : ℂ) * expMap m ζ ^ 4 := by
      rw [hlin s, hlin t, map_pow, map_div₀]
      simp only [sub_self, Complex.ofReal_zero, add_zero, zero_mul, zero_add, Complex.conj_ofReal]
      rw [div_pow, div_pow, div_mul_div_comm, ← mul_pow (expMap m ζ + 1), Complex.mul_conj]
      push_cast
      ring
    rw [shearNum_complex, hz, Complex.re_ofReal_mul, h4]
  have hJ : Complex.normSq ((t - s) * expMap m ζ / (expMap m ζ + 1) ^ 2)
      = (t - s) ^ 2 * (m * Real.exp ζ.re) ^ 2 / Complex.normSq (expMap m ζ + 1) ^ 2 := by
    rw [map_div₀, map_mul, map_pow, ← Complex.ofReal_sub, Complex.normSq_ofReal]
    congr 1
    rw [Complex.normSq_apply (expMap m ζ), hre, him]
    linear_combination (t - s) ^ 2 * hw0
  have hk : kern a b s t ((stripMap s t m ζ).re, (stripMap s t m ζ).im)
      = (stripMap s t m ζ).im ^ 6 * shearNum s t ((stripMap s t m ζ).re, (stripMap s t m ζ).im)
        / (Complex.normSq (stripMap s t m ζ - a) ^ 2 * Complex.normSq (stripMap s t m ζ - b) ^ 2
          * Complex.normSq (stripMap s t m ζ - s) ^ 4
          * Complex.normSq (stripMap s t m ζ - t) ^ 4) := by
    simp only [← sq_add_sq_complex, kern]
  rw [hk, hSh, hIm, Na, Nb, Ns, Nt, hJ, stripFun]
  have d1 : 0 < t - s := sub_pos.2 hst
  have d2 : 0 < s - a := sub_pos.2 has
  have d3 : 0 < t - a := by linarith
  have d4 : 0 < s - b := by linarith
  have d5 : 0 < t - b := by linarith
  -- what is left is an identity between monomials in positive quantities
  generalize Complex.normSq (expMap m ζ + 1) = W at *
  generalize m * Real.exp ζ.re = R at *
  generalize Real.cosh (ζ.re + h) + Real.cos ζ.im = E1 at *
  generalize Real.cosh (ζ.re - h) + Real.cos ζ.im = E2 at *
  generalize Real.sin ζ.im = σ at *
  generalize Real.cos (4 * ζ.im) = C4 at *
  generalize t - s = x1 at *
  generalize s - a = x2 at *
  generalize t - a = x3 at *
  generalize s - b = x4 at *
  generalize t - b = x5 at *
  clear * - hW hR hE1 hE2 d1 d2 d3 d4 d5
  field_simp
  ring

end Strip

open Strip

/-! ### The two results -/

/-- The angular integral is integrable over the line. -/
theorem angleInt_integrable {h : ℝ} (hh : 0 < h) : Integrable (angleInt h) :=
  (stripFun_integrable hh).integral_prod_left.congr
    (.of_forall fun l => (angleInt_eq_Ioo h l).symm)

/-- **The kernel of four point teeth** is a positive factor times a function of the cross-ratio
`X = exp (2 h)` alone. -/
theorem pointKernel_eq {a b s t h : ℝ} (hba : b < a) (has : a < s) (hst : s < t)
    (hX : Real.exp (2 * h) = (t - a) * (s - b) / ((t - b) * (s - a))) :
    pointKernel a b s t
      = 1 / (16 * ((s - a) * (t - a) * (s - b) * (t - b)) ^ 2) * ∫ l, angleInt h l := by
  have d1 : 0 < t - s := sub_pos.2 hst
  have d2 : 0 < s - a := sub_pos.2 has
  have d3 : 0 < t - a := by linarith
  have d4 : 0 < s - b := by linarith
  have d5 : 0 < t - b := by linarith
  have hh : 0 < h := by
    have h1 : 1 < Real.exp (2 * h) := by
      rw [hX, one_lt_div (by positivity)]
      nlinarith [mul_pos d1 (sub_pos.2 hba)]
    linarith [Real.one_lt_exp_iff.1 h1]
  obtain ⟨m, hmdef⟩ : ∃ m, m = (s - a) / (t - a) * Real.exp h := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; positivity
  have h1 : (t - a) * m = (s - a) * Real.exp h := by
    rw [hmdef]
    field_simp
  have h2 : (t - b) * m = (s - b) * Real.exp (-h) := by
    have e1 : Real.exp h * Real.exp (-h) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (2 * h) = Real.exp h * Real.exp h := by rw [← Real.exp_add]; ring_nf
    rw [eq_div_iff (by positivity), e2] at hX
    have e3 : (t - a) * ((t - b) * m) = (t - a) * ((s - b) * Real.exp (-h)) := by
      linear_combination (t - b) * h1 + Real.exp (-h) * hX
        - (t - b) * (s - a) * Real.exp h * e1
    exact mul_left_cancel₀ d3.ne' e3
  have hmeas := Complex.volume_preserving_equiv_real_prod
  have hemb := Complex.measurableEquivRealProd.measurableEmbedding
  -- the upper half-plane as a subset of `ℂ`
  have s1 : pointKernel a b s t = ∫ p in {p : ℂ | 0 < p.im}, kern a b s t (p.re, p.im) :=
    (hmeas.setIntegral_preimage_emb hemb (kern a b s t) upper).symm
  -- the change of variables
  have s2 : ∫ p in {p : ℂ | 0 < p.im}, kern a b s t (p.re, p.im)
      = ∫ ζ in stripC, 1 / (16 * ((s - a) * (t - a) * (s - b) * (t - b)) ^ 2)
          * stripFun h ζ.re ζ.im := by
    rw [← stripMap_image hst hm, integral_image_eq_integral_abs_det_fderiv_smul volume
      isOpen_stripC.measurableSet
      (fun ζ hζ => ((stripMap_hasDerivAt (s := s) (t := t)
        (add_one_ne_zero_of_im (expMap_im_pos hm hζ))).hasFDerivAt.restrictScalars
          ℝ).hasFDerivWithinAt)
      (stripMap_injOn hst hm)]
    refine setIntegral_congr_fun isOpen_stripC.measurableSet fun ζ hζ => ?_
    simp only [smul_eq_mul]
    rw [det_mulC, abs_of_nonneg (Complex.normSq_nonneg _)]
    exact kern_stripMap hba has hst hm h1 h2 hζ
  -- the strip as a subset of `ℝ × ℝ`
  have s3 : ∫ ζ in stripC, stripFun h ζ.re ζ.im
      = ∫ q in univ ×ˢ Ioo 0 Real.pi, stripFun h q.1 q.2 := by
    rw [← hmeas.setIntegral_preimage_emb hemb (fun q : ℝ × ℝ => stripFun h q.1 q.2)
      (univ ×ˢ Ioo 0 Real.pi)]
    congr 2
    ext ζ
    simp [stripC]
  rw [s1, s2, integral_const_mul, s3, integral_angleInt hh]

end CleanHRT.TwoTeeth

-- #print axioms CleanHRT.TwoTeeth.angleInt_integrable  -- propext, Classical.choice, Quot.sound
-- #print axioms CleanHRT.TwoTeeth.pointKernel_eq  -- propext, Classical.choice, Quot.sound
