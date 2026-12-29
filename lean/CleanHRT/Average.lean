import CleanHRT.Kernels

/-! Weak averaging of a smooth periodic mask against a compactly supported test function. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

def meanMask (m : ℝ → ℝ) := (∫ t in (0:ℝ)..2*Real.pi, m t) / (2*Real.pi)

lemma mask_primitive {m : ℝ → ℝ} (hm : Continuous m) (hp : Function.Periodic m (2*Real.pi)) :
    ∃ F : ℝ → ℝ, (∀ x, HasDerivAt F (m x - meanMask m) x) ∧ ∃ C, ∀ x, |F x| ≤ C := by
  let F (x : ℝ) := (∫ t in (0:ℝ)..x, m t) - x * meanMask m
  have D : ∀ x, HasDerivAt F (m x - meanMask m) x := by
    intro x
    simpa [F, Pi.sub_def] using ((hm.integral_hasStrictDerivAt 0 x).hasDerivAt.sub
      ((hasDerivAt_id' x).mul_const (meanMask m)))
  have p : Function.Periodic F (2*Real.pi) := by
    intro x
    dsimp [F]
    rw [hp.intervalIntegral_add_eq_add 0 x (fun _ _ => hm.intervalIntegrable _ _), zero_add]
    unfold meanMask
    field_simp
    ring
  obtain ⟨C,hC⟩ := (p.isBounded_of_continuous (by positivity)
    (continuous_iff_continuousAt.mpr fun x => (D x).continuousAt)).exists_norm_le
  exact ⟨F,D,C,fun x => hC _ (mem_range_self x)⟩

set_option maxHeartbeats 600000 in
theorem mask_average {m w : ℝ → ℝ} (hm : Continuous m) (hp : Function.Periodic m (2*Real.pi))
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (s : Plane) (hs : s ∈ upper) :
    Tendsto (fun n : ℕ => ∫ r, w r * m (n * (s.1-s.2*r))) atTop
      (𝓝 ((∫ r, w r) * meanMask m)) := by
  have hz : 0 < s.2 := hs
  obtain ⟨F,D,C,hC⟩ := mask_primitive hm hp
  have cf := continuous_iff_continuousAt.mpr fun x => (D x).continuousAt
  have iw := hw.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  have dw := (contDiff_infty_iff_deriv.mp hw).2.continuous
  have idw := dw.integrable_of_hasCompactSupport hc.deriv (μ := volume)
  let u (n : ℕ) (r : ℝ) := (n:ℝ)*(s.1-s.2*r)
  let T (n : ℕ) := ∫ r, deriv w r * F (u n r)
  have B : ∀ n, ‖T n‖ ≤ (∫ r, ‖deriv w r‖)*C := by
    intro n
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (idw.norm.mul_const C) (.of_forall fun r => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have Z : Tendsto (fun n : ℕ => T n / ((n:ℝ)*s.2)) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv]
    exact squeeze_zero_norm (a := fun n : ℕ => ((∫ r, ‖deriv w r‖)*C)*((n:ℝ)*s.2)⁻¹)
      (fun n => by
        rw [norm_mul, Real.norm_eq_abs ((↑n*s.2)⁻¹), abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (B n) (by positivity))
      (by simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hz)).const_mul ((∫ r, ‖deriv w r‖)*C))
  refine (show Tendsto (fun n : ℕ => (∫ r, w r)*meanMask m + T n/((n:ℝ)*s.2)) atTop
    (𝓝 ((∫ r, w r)*meanMask m)) by simpa using Z.const_add ((∫ r, w r)*meanMask m)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have cn : Continuous (u n) := by unfold u; fun_prop
  have dv (r) : HasDerivAt (fun r => F (u n r)) ((m (u n r)-meanMask m)*(n*(-s.2))) r := by
    have e : HasDerivAt (fun r => s.1-s.2*r) (-s.2) r := by
      simpa using ((hasDerivAt_id r).const_mul s.2).const_sub s.1
    exact (D _).comp r (e.const_mul _)
  have im : Integrable (fun r => w r*m (u n r)) :=
    (hw.continuous.mul (hm.comp cn)).integrable_of_hasCompactSupport
      (hc.mul_right (f' := m ∘ u n))
  have t := integral_mul_deriv_eq_deriv_mul_of_integrable (u := w) (u' := deriv w)
    (v := fun r => F (u n r)) (v' := fun r => (m (u n r)-meanMask m)*(n*(-s.2)))
    (fun x _ => (hw.differentiable (by simp) x).hasDerivAt) (fun x _ => dv x)
    (by simp only [Pi.mul_def, ← mul_assoc _ _ ((n:ℝ)*(-s.2)), mul_sub]
        exact (im.sub (iw.mul_const _)).mul_const _)
    ((dw.mul (cf.comp cn)).integrable_of_hasCompactSupport (hc.deriv.mul_right (f' := F ∘ u n)))
    ((hw.continuous.mul (cf.comp cn)).integrable_of_hasCompactSupport (hc.mul_right (f' := F ∘ u n)))
  simp only [← mul_assoc _ _ ((n:ℝ)*(-s.2)), mul_sub, integral_mul_const, integral_sub im (iw.mul_const _)] at t
  change _ + T n / ((n:ℝ)*s.2) = ∫ r, w r*m (u n r)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold T
  field_simp
  linarith

def masked (a m : ℝ → ℝ) (n : ℕ) (y : ℝ) := a y * m (n*y)

lemma E_average {a k m : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hk : ContDiff ℝ ∞ k) (hm : Continuous m) (hp : Function.Periodic m (2*Real.pi))
    (s : Plane) (hs : s ∈ upper) :
    Tendsto (fun n => E k (masked a m n) s) atTop (𝓝 (E k a s * meanMask m)) := by
  have h := mask_average (w := fun r => k r * a (s.1-s.2*r)) hm hp (by fun_prop)
    ((compact_affine hc s hs).mul_left (f := k)) s hs
  simpa only [E,masked,mul_assoc] using h

end CleanHRT
