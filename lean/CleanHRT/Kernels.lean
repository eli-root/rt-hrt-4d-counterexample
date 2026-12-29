import CleanHRT.Overlap

/-! Move both derivatives from the profile onto the kernel. This makes
estimates independent of how fast the profile oscillates. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

lemma compact_affine {a : ℝ → ℝ} (hc : HasCompactSupport a) (s : Plane) (hs : s ∈ upper) :
    HasCompactSupport fun r => a (s.1 - s.2*r) :=
  (hc.comp_homeomorph (Homeomorph.subLeft s.1)).comp_smul (c := s.2) (ne_of_gt hs)

lemma iaff {a k : ℝ → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hk : Continuous k) (s : Plane) (hs : s ∈ upper) :
    Integrable fun r => k r * a (s.1-s.2*r) :=
  (hk.mul (ha.comp (show Continuous (fun r => s.1-s.2*r) by fun_prop))).integrable_of_hasCompactSupport
    ((compact_affine hc s hs).mul_left (f := k))

lemma E_parts {a k l : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hk : ∀ r, HasDerivAt k (l r) r) (hl : Continuous l) (s : Plane) (hs : s ∈ upper) :
    E l a s = s.2 * E k (deriv a) s := by
  have ck : Continuous k := continuous_iff_continuousAt.mpr fun x => (hk x).continuousAt
  have da := (contDiff_infty_iff_deriv.mp ha).2
  have dv (r : ℝ) : HasDerivAt (fun r => a (s.1-s.2*r))
      (deriv a (s.1-s.2*r) * (-s.2)) r := by
    have e : HasDerivAt (fun r => s.1-s.2*r) (-s.2) r := by
      simpa using ((hasDerivAt_id r).const_mul s.2).const_sub s.1
    exact ((ha.differentiable (by simp)) _).hasDerivAt.comp r e
  have t := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := k) (u' := l) (v := fun r => a (s.1-s.2*r))
    (v' := fun r => deriv a (s.1-s.2*r) * (-s.2)) (fun x _ => hk x) (fun x _ => dv x)
    (by simp only [Pi.mul_def, ← mul_assoc]
        exact (iaff da.continuous hc.deriv ck s hs).mul_const _)
    (iaff ha.continuous hc hl s hs) (iaff ha.continuous hc ck s hs)
  simp only [← mul_assoc, integral_mul_const] at t
  unfold E
  linarith

def Kx (r : ℝ) := (2 / Real.pi) * (-6+36*r^2-6*r^4) / (1+r^2)^4
def Ky (r : ℝ) := (2 / Real.pi) * (12*r*(r^2-1)) / (1+r^2)^4

lemma smooth_Kx : ContDiff ℝ ∞ Kx := by unfold Kx; fun_prop (disch := intro x; positivity)
lemma smooth_Ky : ContDiff ℝ ∞ Ky := by unfold Ky; fun_prop (disch := intro x; positivity)

private lemma KD (a b c : ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun t => (2/Real.pi) * (a + b*t+c*t^2)/(1+t^2)^n)
      ((((0 + b*1)+c*(2*r))*(2/Real.pi)*(1+r^2)^n -
        (2/Real.pi)*(a+b*r+c*r^2)*(n*(1+r^2)^(n-1)*(2*r)))/( (1+r^2)^n )^2) r := by
  have t := ((hasDerivAt_const r a).add ((hasDerivAt_id' r).const_mul b)).add
    ((hasDerivAt_pow 2 r).const_mul c)
  have p := ((hasDerivAt_pow 2 r).const_add 1).pow n
  refine (((t.const_mul (2/Real.pi)).div p (by change (1+r^2)^n ≠ 0; positivity))).congr_deriv ?_
  simp
  ring

private lemma diffX (r : ℝ) :
    HasDerivAt (fun x => P x-x*(x*P x))
    ((2/Real.pi)*(2*r^3-6*r)/(1+r^2)^3) r := by
  have h := KD 1 0 (-1) 2 r
  refine (h.congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
  · unfold P; field_simp; ring
  · norm_num; field_simp; ring

private lemma diffX' (r : ℝ) :
    HasDerivAt (fun r => (2/Real.pi)*(2*r^3-6*r)/(1+r^2)^3) (Kx r) r := by
  have t := ((hasDerivAt_pow 3 r).const_mul 2).sub ((hasDerivAt_id' r).const_mul 6)
  have p := ((hasDerivAt_pow 2 r).const_add 1).pow 3
  refine ((t.const_mul (2/Real.pi)).div p (by change (1+r^2)^3 ≠ 0; positivity)).congr_deriv ?_
  unfold Kx; norm_num; field_simp; ring

private lemma diffY (r : ℝ) :
    HasDerivAt (fun x => x*P x) ((2/Real.pi)*(1-3*r^2)/(1+r^2)^3) r := by
  have h := KD 0 1 0 2 r
  refine (h.congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
  · unfold P; field_simp; ring
  · norm_num; field_simp; ring

private lemma diffY' (r : ℝ) :
    HasDerivAt (fun r => (2/Real.pi)*(1-3*r^2)/(1+r^2)^3) (Ky r) r := by
  have h := KD 1 0 (-3) 3 r
  refine (h.congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
  · ring
  · unfold Ky; norm_num; field_simp; ring

theorem shear_kernels {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (s : Plane) (hs : s ∈ upper) :
    xx a s = E Kx a s/(4*s.2^2) ∧ xy a s = -E Ky a s/(2*s.2^2) := by
  have hz : 0 < s.2 := hs
  have da := (contDiff_infty_iff_deriv.mp ha).2
  have dda := (contDiff_infty_iff_deriv.mp da).2
  constructor
  · rw [E_parts ha hc diffX' smooth_Kx.continuous s hs,
      E_parts da hc.deriv diffX (by fun_prop (disch := intro x; positivity)) s hs]
    unfold xx E
    simp only [sub_mul]
    rw [integral_sub (iaff dda.continuous hc.deriv.deriv P_continuous s hs)
      (iaff (k := fun r => r*(r*P r)) dda.continuous hc.deriv.deriv
        (continuous_id.mul (continuous_id.mul P_continuous)) s hs)]
    field_simp
  · rw [E_parts ha hc diffY' smooth_Ky.continuous s hs,
      E_parts da hc.deriv diffY (by fun_prop (disch := intro x; positivity)) s hs]
    unfold xy
    field_simp

lemma kernel_bounds (r : ℝ) : |Kx r| ≤ 24 * P r ∧ |Ky r| ≤ 24 * P r := by
  have h : ∀ x : ℝ, |x| ≤ 24 * (1+r^2)^2 →
      |2 / Real.pi * x / (1+r^2)^4| ≤ 24 * P r := by
    intro x hx
    rw [abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 2/Real.pi by positivity),
      abs_of_pos (show (0:ℝ) < (1+r^2)^4 by positivity)]
    unfold P
    field_simp
    linarith
  constructor
  · apply h
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg r, sq_nonneg (r^2)]
  · apply h
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12)]
    have ha : |r| ≤ 1+r^2 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (r+1),sq_nonneg (r-1)])
    have hb : |r^2-1| ≤ 1+r^2 := abs_le.mpr (by constructor <;> nlinarith)
    nlinarith [mul_le_mul ha hb (abs_nonneg _) (by positivity),sq_nonneg (1+r^2)]

lemma E_dom {k a b : ℝ → ℝ} (hk : ∀ r, |k r| ≤ 24 * P r)
    (hb : Continuous b) (hc : HasCompactSupport b) (ha : ∀ r, |a r| ≤ b r) (s : Plane) :
    |E k a s| ≤ 24 * ext b s := by
  obtain ⟨B,t⟩ := hc.exists_bound_of_continuous hb
  rw [ext_eq, E, E, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := fun r => k r * a (s.1-s.2*r)) ((E_integrable P_int hb t s).const_mul 24)
    (.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul (hk r) (ha _) (abs_nonneg _) (mul_nonneg (by norm_num) (P_nonneg r))

lemma shear_dom {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hb : Continuous b) (hd : HasCompactSupport b) (hab : ∀ r, |a r| ≤ b r)
    (s : Plane) (hs : s ∈ upper) :
    |xx a s| ≤ 24 * ext b s / s.2^2 ∧ |xy a s| ≤ 24 * ext b s / s.2^2 := by
  have hz : 0 < s.2 := hs
  have px := E_dom (k := Kx) (fun r => (kernel_bounds r).1) hb hd hab s
  have py := E_dom (k := Ky) (fun r => (kernel_bounds r).2) hb hd hab s
  rw [(shear_kernels ha hc s hs).1, (shear_kernels ha hc s hs).2, abs_div, abs_div, abs_neg,
    abs_of_pos (show 0 < 4*s.2^2 by positivity), abs_of_pos (show 0 < 2*s.2^2 by positivity)]
  constructor <;> field_simp <;> linarith [abs_nonneg (E Kx a s), abs_nonneg (E Ky a s)]

end CleanHRT
