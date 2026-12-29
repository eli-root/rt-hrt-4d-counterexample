import CleanSecond.LinBoundsB

/-! The slope in `z`, the comparison with the edge data, and the limit at the edge. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace LB

variable {a : ℝ → ℝ}

/-- `ρ ≤ K` near the support, and `ρ ≤ L (1 + z)` above it. -/
lemma rho_geom (hc : HasCompactSupport a) {δ : ℝ} (hd : 0 < δ) :
    ∃ K ≥ 1, (∀ s ∈ upper, Near δ a s → rho s ≤ K) ∧
      ∀ s ∈ upper, s.1 ∈ tsupport a → rho s ≤ K * (1 + s.2) := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.exists_norm_le
  refine ⟨1+|R|+δ,by linarith [abs_nonneg R],fun s hs h => ?_,fun s hs h => ?_⟩
  all_goals
    have hz : 0 < s.2 := hs
    rw [rho, Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hz,add_max]
  · obtain ⟨h1,h2⟩ := h
    obtain ⟨x,hx,e⟩ := Metric.mem_thickening_iff.mp h2
    have h3 : |x| ≤ |R| := (hR x hx).trans (le_abs_self _)
    rw [Real.dist_eq] at e
    have := abs_add_le (s.1-x) x
    rw [sub_add_cancel] at this
    apply max_le <;> linarith [abs_nonneg R]
  · have h3 : |s.1| ≤ |R| := (hR _ h).trans (le_abs_self _)
    have : 0 ≤ |R| * s.2 := by positivity
    apply max_le <;> nlinarith [abs_nonneg R]

lemma near_top {δ : ℝ} (hd : 0 < δ) {s : Plane} (h : ¬ Near δ a s) (h' : s.1 ∈ tsupport a) :
    δ ≤ s.2 := by
  by_contra! H
  exact h ⟨H, Metric.self_subset_thickening hd _ h'⟩

section
variable (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {δ : ℝ} (hd : 0 < δ)
include ha hc

lemma g_dz : Bd All (pd 1 (ext a)) fun s => s.2 / rho s^2 := by
  have hd : (0:ℝ) < 1 := one_pos
  obtain ⟨K,hK,k1,-⟩ := rho_geom hc hd
  obtain ⟨C,c0,h⟩ := g_b ha hc
  obtain ⟨D,d0,h'⟩ := f_d ha hc hd 1
  refine ⟨C*K^2+D,by positivity,fun s hs _ => ?_⟩
  have hz : 0 < s.2 := hs
  have hr := rhoS_pos s
  by_cases n : Near 1 a s
  · have t := h s hs trivial
    rw [bq, abs_div, abs_of_pos hz, div_le_iff₀ hz, mul_one] at t
    have q : 1 ≤ K^2 / rho s^2 := by
      rw [one_le_div (by positivity)]; gcongr; exact k1 s hs n
    calc _ ≤ _ := t
      _ ≤ C * s.2 * (K^2 / rho s^2) := le_mul_of_one_le_right (by positivity) q
      _ = C*K^2 * (s.2 / rho s^2) := by ring
      _ ≤ _ := by gcongr; linarith
  · refine (h' s hs n).trans ?_
    have q : s.2^2 / rho s^3 ≤ s.2 / rho s^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (snd_le_rho s) (show 0 ≤ s.2 * rho s^2 by positivity)]
    calc _ ≤ D * (s.2 / rho s^2) := by gcongr
      _ ≤ _ := by gcongr; linarith [show 0 ≤ C*K^2 by positivity]

/-- The value close to the edge. -/
lemma edge_diff : ∃ C ≥ 0, ∀ s ∈ upper, |ext a s - a s.1| ≤ C * s.2^2 := by
  obtain ⟨C,c0,h⟩ := g_b ha hc
  refine ⟨C,c0,fun s hs => ?_⟩
  have hz : 0 < s.2 := hs
  have d (t : ℝ) : HasDerivAt (fun t => ext a (s.1,t)) (pd 1 (ext a) (s.1,t)) t := by
    have h1 := ((ext_contDiff ha hc).differentiable (by norm_num) (s.1,t)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (s.1,t)) ((0:ℝ),(1:ℝ)) t :=
      (hasDerivAt_const t s.1).prodMk (hasDerivAt_id t)
    exact (h1.comp_hasDerivAt t h2).congr_deriv (by simp [pd,pbasis])
  obtain ⟨c,hc1,hc2⟩ := exists_hasDerivAt_eq_slope (fun t => ext a (s.1,t)) _ hz
    (fun t _ => (d t).continuousAt.continuousWithinAt) fun t _ => d t
  have hc3 := h (s.1,c) hc1.1 trivial
  rw [bq, abs_div, abs_of_pos hc1.1, div_le_iff₀ hc1.1, mul_one, hc2, ext_boundary, sub_zero,
    abs_div, abs_of_pos hz, div_le_iff₀ hz] at hc3
  calc _ ≤ _ := hc3
    _ ≤ C * s.2 * s.2 := by gcongr; exact hc1.2.le
    _ = _ := by ring

lemma g_e' : Bd All (fun s => ext a s - a s.1 / (1+s.2^2)^2) fun s => s.2^2 / rho s^3 := by
  have hd : (0:ℝ) < 1 := one_pos
  obtain ⟨K,hK,k1,k2⟩ := rho_geom hc hd
  obtain ⟨C,c0,h⟩ := edge_diff ha hc
  obtain ⟨D,d0,h'⟩ := f_v ha hc hd
  obtain ⟨B,b0,-,-⟩ := profile_bounds ha hc
  have B0 := (abs_nonneg _).trans (b0 0)
  refine ⟨(C+2*B)*K^3+(D+B*(2*K)^3),by positivity,fun s hs _ => ?_⟩
  have hz : 0 < s.2 := hs
  have hr := rhoS_pos s
  by_cases n : Near 1 a s
  · have q : 1 ≤ K^3 / rho s^3 := by
      rw [one_le_div (by positivity)]; gcongr; exact k1 s hs n
    have t1 := h s hs
    have t2 : |a s.1 - a s.1 / (1+s.2^2)^2| ≤ 2*B*s.2^2 := by
      have e : a s.1 - a s.1 / (1+s.2^2)^2 = a s.1 * ((2*s.2^2+s.2^4)/(1+s.2^2)^2) := by
        field_simp; ring
      have f : (2*s.2^2+s.2^4)/(1+s.2^2)^2 ≤ 2*s.2^2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [show 0 ≤ s.2^4 by positivity, show 0 ≤ s.2^6 by positivity]
      rw [e, abs_mul, abs_of_nonneg (show 0 ≤ (2*s.2^2+s.2^4)/(1+s.2^2)^2 by positivity)]
      calc _ ≤ B * (2*s.2^2) := by gcongr; exact b0 _
        _ = _ := by ring
    have t3 : |ext a s - a s.1 / (1+s.2^2)^2| ≤ (C+2*B)*s.2^2 := by
      have := abs_add_le (ext a s - a s.1) (a s.1 - a s.1 / (1+s.2^2)^2)
      rw [sub_add_sub_cancel] at this
      linarith
    calc _ ≤ _ := t3
      _ ≤ (C+2*B)*s.2^2 * (K^3 / rho s^3) := le_mul_of_one_le_right (by positivity) q
      _ = (C+2*B)*K^3 * (s.2^2 / rho s^3) := by ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ D+B*(2*K)^3 by positivity]
  · have q : s.2^3 / rho s^4 ≤ s.2^2 / rho s^3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (snd_le_rho s) (show 0 ≤ s.2^2 * rho s^3 by positivity)]
    have t1 : |ext a s| ≤ D * (s.2^2 / rho s^3) := (h' s hs n).trans (by gcongr)
    have t2 : |a s.1 / (1+s.2^2)^2| ≤ B*(2*K)^3 * (s.2^2 / rho s^3) := by
      by_cases m : a s.1 = 0
      · rw [m]; simp only [zero_div, abs_zero]; positivity
      have m' := subset_tsupport a m
      have z1 := near_top hd n m'
      have r1 : rho s ≤ 2*K*s.2 := by nlinarith [k2 s hs m']
      have r2 : rho s^3 ≤ (2*K*s.2)^3 := by gcongr
      have w : s.2 ≤ (1+s.2^2)^2 := by nlinarith [sq_nonneg (s.2^2), sq_nonneg (s.2-1)]
      rw [abs_div, abs_of_pos (show 0 < (1+s.2^2)^2 by positivity), ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc |a s.1| * rho s^3 ≤ B * (2*K*s.2)^3 := by gcongr; exact b0 _
        _ = B*(2*K)^3*s.2^2*s.2 := by ring
        _ ≤ _ := by gcongr
    have := (abs_sub (ext a s) (a s.1 / (1+s.2^2)^2)).trans (add_le_add t1 t2)
    calc _ ≤ _ := this
      _ = (D+B*(2*K)^3) * (s.2^2 / rho s^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (C+2*B)*K^3 by positivity])
          (by positivity)

lemma g_e : Bd All (fun s => ext a s - a s.1 / (1+s.2^2)^2) fun s => s.2^2 / rho s^2 := by
  obtain ⟨C,c0,h⟩ := g_e' ha hc
  refine ⟨C,c0,fun s hs t => (h s hs t).trans ?_⟩
  have := rhoS_pos s
  change C * (s.2^2 / rho s^3) ≤ C * (s.2^2 / rho s^2)
  gcongr
  · exact one_le_rho s
  · norm_num

lemma pd_ref (s : Plane) :
    pd 0 (fun s => ext a s - a s.1 / (1+s.2^2)^2) s = ext (deriv a) s - deriv a s.1 / (1+s.2^2)^2 ∧
    pd 1 (fun s => ext a s - a s.1 / (1+s.2^2)^2) s
      = pd 1 (ext a) s + a s.1 * (4*s.2/(1+s.2^2)^3) := by
  have h1 := ((ext_contDiff ha hc).differentiable (by norm_num) s).hasFDerivAt
  have h2 : HasFDerivAt (fun s : Plane => a s.1) _ s :=
    ((ha.differentiable (by simp) s.1).hasDerivAt).comp_hasFDerivAt s
      (hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) s)
  have hne : (1+s.2^2)^2 ≠ 0 := by positivity
  have h3 : HasDerivAt (fun z : ℝ => ((1+z^2)^2)⁻¹) (-(4*s.2/(1+s.2^2)^3)) s.2 := by
    have := (((hasDerivAt_pow 2 s.2).const_add 1).pow 2).inv hne
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have h4 : HasFDerivAt (fun s : Plane => ((1+s.2^2)^2)⁻¹) _ s :=
    h3.comp_hasFDerivAt s (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) s)
  have h5 : HasFDerivAt (fun s : Plane => ext a s - a s.1 / (1+s.2^2)^2) _ s := h1.sub (h2.mul h4)
  constructor
  · rw [pd, h5.fderiv, show ext (deriv a) s = pd 0 (ext a) s from (congrFun (pd_ext ha hc).1 s).symm]
    simp [pbasis, pd]; ring
  · rw [pd, h5.fderiv]
    simp [pbasis, pd]

lemma g_ed (i) : Bd All (pd i (fun s => ext a s - a s.1 / (1+s.2^2)^2)) fun s => s.2 / rho s^2 := by
  fin_cases i
  · obtain ⟨C,c0,h⟩ := g_e' (sm1 ha) hc.deriv
    refine ⟨C,c0,fun s hs t => ?_⟩
    change |pd 0 _ s| ≤ _
    rw [(pd_ref ha hc s).1]
    refine (h s hs t).trans ?_
    have hz : 0 < s.2 := hs
    have hr := rhoS_pos s
    gcongr C * ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (snd_le_rho s) (show 0 ≤ s.2 * rho s^2 by positivity)]
  · obtain ⟨K,hK,-,k2⟩ := rho_geom hc one_pos
    obtain ⟨C,c0,h⟩ := g_dz ha hc
    obtain ⟨B,b0,-,-⟩ := profile_bounds ha hc
    have B0 := (abs_nonneg _).trans (b0 0)
    refine ⟨C+B*(8*K^2),by positivity,fun s hs t => ?_⟩
    change |pd 1 _ s| ≤ _
    rw [(pd_ref ha hc s).2]
    have hz : 0 < s.2 := hs
    have hr := rhoS_pos s
    have t2 : |a s.1 * (4*s.2/(1+s.2^2)^3)| ≤ B*(8*K^2) * (s.2 / rho s^2) := by
      by_cases m : a s.1 = 0
      · rw [m]; simp only [zero_mul, abs_zero]; positivity
      have r1 := k2 s hs (subset_tsupport a m)
      have r2 : rho s^2 ≤ (K*(1+s.2))^2 := by gcongr
      have r3 : (1+s.2)^2 ≤ 2*(1+s.2^2)^3 := by
        nlinarith [sq_nonneg (s.2-1), sq_nonneg (s.2^2), show 0 ≤ s.2^6 by positivity]
      have r4 : rho s^2 ≤ K^2*(2*(1+s.2^2)^3) := by
        rw [mul_pow] at r2; exact r2.trans (by gcongr)
      rw [abs_mul, abs_of_pos (show 0 < 4*s.2/(1+s.2^2)^3 by positivity), mul_assoc]
      gcongr
      · exact b0 _
      · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 4*s.2*rho s^2 ≤ 4*s.2*(K^2*(2*(1+s.2^2)^3)) := by gcongr
          _ = _ := by ring
    calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (h s hs t) t2)
      _ = _ := by ring

end
end LB
end CleanHRT
