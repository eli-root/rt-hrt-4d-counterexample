import CleanHRT.Statement
import CleanExist.Main

/-!
# The deformed surface of Theorem 1 ends on the edge of the region

`Theorem1` compares areas. Here: the points of `N(λ)` over `s` tend to the edge point over `y` when
`s → (y, 0)` from inside, at every height. The edge is that of the region at zero tilt.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

variable {a : ℝ → ℝ}

lemma E_zero (k b : ℝ → ℝ) (y : ℝ) : E k b (y, 0) = (∫ r, k r) * b y := by
  simp [E, integral_mul_const]

lemma ext_tendsto (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (y : ℝ) :
    Tendsto (ext a) (𝓝[upper] (y, 0)) (𝓝 (a y)) := by
  have := (ext_contDiff ha hc).continuous.tendsto ((y, 0) : Plane)
  rw [ext_boundary] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma pd_ext_tendsto (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (y : ℝ) :
    Tendsto (pd 0 (ext a)) (𝓝[upper] (y, 0)) (𝓝 (deriv a y)) ∧
    Tendsto (fun s : Plane => pd 1 (ext a) s / s.2) (𝓝[upper] (y, 0))
      (𝓝 ((1 + ∫ r, r * (r * P r)) / 2 * deriv (deriv a) y)) := by
  have h1 : ContDiff ℝ ∞ (deriv a) := (contDiff_infty_iff_deriv.1 ha).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv a)) := (contDiff_infty_iff_deriv.1 h1).2
  obtain ⟨B, -, b1, b2⟩ := profile_bounds ha hc
  have e0 : pd 0 (ext a) = ext (deriv a) := (pd_ext ha hc).1
  have e00 : pd 0 (pd 0 (ext a)) = ext (deriv (deriv a)) := by rw [e0]; exact (pd_ext h1 hc.deriv).1
  have e11 : pd 1 (pd 1 (ext a)) = E (fun r => r * (r * P r)) (deriv (deriv a)) := by
    rw [(pd_ext ha hc).2]
    funext s
    have := (E_hasFDerivAt rP_int r2P_int (h1.of_le (by simp)) b1 b2 s).neg
    have this : fderiv ℝ (fun s => -E (fun r => r * P r) (deriv a) s) s = _ := this.fderiv
    rw [pd, this]
    simp [pbasis]
  have c11 := (E_continuous r2P_int h2.continuous b2).tendsto ((y, 0) : Plane)
  rw [E_zero] at c11
  refine ⟨by rw [e0]; exact ext_tendsto h1 hc.deriv y, ?_⟩
  have := ((ext_tendsto h2 hc.deriv.deriv y).add (c11.mono_left nhdsWithin_le_nhds)).div_const 2
  refine (this.congr' ?_).trans (by apply le_of_eq; congr 1; ring)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s.2 := hs
  have := ext_pde ha hc hs.ne'
  rw [e00, e11] at this
  rw [mul_div_assoc] at this
  linarith

/-- **`N(λ)` is anchored at the edge.** -/
theorem nullDeform_anchor {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (h : ℝ) (I : Finset (Fin 4)) (y : ℝ) :
    Tendsto ((nullDeform (baseGraph g h I) (affineShift g h I)).φ 0) (𝓝[upper] (y, 0))
      (𝓝 ![(edge g h 0 I).T y, (edge g h 0 I).X y, y, 0]) := by
  have pa : ContDiff ℝ ∞ (added g I) ∧ HasCompactSupport (added g I) := ⟨added_smooth hg I, added_compact hg I⟩
  have pr : ContDiff ℝ ∞ (removed g I) ∧ HasCompactSupport (removed g I) := by
    have e : removed g I = fun y => (if 0 ∈ I then 0 else g 0 y) + (if 1 ∈ I then 0 else g 1 y) :=
      funext (rem_eq g I)
    rw [e]
    have a := hg.smooth 0
    have b := hg.smooth 1
    refine ⟨by split_ifs <;> fun_prop, ?_⟩
    split_ifs <;> try simp
    all_goals first
      | exact hg.compact _
      | exact HasCompactSupport.zero
      | exact (hg.compact 0).add (hg.compact 1)
  -- where a tooth is removed nothing is added, near `y`
  have dis : removed g I y = 0 ∨ (added g I y = 0 ∧ deriv (added g I) y = 0 ∧
      deriv (deriv (added g I)) y = 0) := by
    by_cases hr : removed g I y = 0
    · exact Or.inl hr
    right
    have hev : added g I =ᶠ[𝓝 y] fun _ => 0 := by
      have ho : ∀ᶠ y' in 𝓝 y, removed g I y' ≠ 0 :=
        (pr.1.continuous.continuousAt).eventually_ne hr
      filter_upwards [ho] with y' hy'
      rw [rem_eq] at hy'
      rw [add_eq]
      rcases cases4 hg y' with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;>
        simp only [a, b, d] at hy' ⊢ <;> split_ifs at hy' ⊢ <;> simp_all
    have h1 := hev.deriv
    have h2 := h1.deriv
    refine ⟨hev.eq_of_nhds, ?_, ?_⟩
    · rw [h1.eq_of_nhds]; simp
    · rw [h2.eq_of_nhds]; simp
  have dext : Differentiable ℝ (ext (added g I)) := (ext_contDiff pa.1 pa.2).differentiable (by norm_num)
  have pb : ∀ i s, pd i (baseGraph g h I) s = -h * pd i (ext (added g I)) s := fun i s => by
    have := (dext s).hasFDerivAt.const_mul (-h)
    show fderiv ℝ (fun s => -h * ext (added g I) s) s _ = _
    rw [this.fderiv]; simp [pd]
  set K := (1 + ∫ r, r * (r * P r)) / 2
  set F := 𝓝[upper] ((y, 0) : Plane) with hF
  obtain ⟨t0, tz⟩ := pd_ext_tendsto pa.1 pa.2 y
  have f0 : Tendsto (baseGraph g h I) F (𝓝 (-h * added g I y)) :=
    (ext_tendsto pa.1 pa.2 y).const_mul (-h)
  have l0 : Tendsto (affineShift g h I) F (𝓝 (-h * removed g I y)) :=
    (ext_tendsto pr.1 pr.2 y).const_mul (-h)
  have ty : Tendsto (pd 0 (baseGraph g h I)) F (𝓝 (-h * deriv (added g I) y)) := by
    simpa only [← pb] using t0.const_mul (-h)
  have tq : Tendsto (fun s : Plane => pd 1 (baseGraph g h I) s / (2 * s.2)) F
      (𝓝 (-h / 2 * (K * deriv (deriv (added g I)) y))) := by
    refine (tz.const_mul (-h / 2)).congr fun s => ?_
    rw [pb]
    rcases eq_or_ne s.2 0 with hs | hs
    · simp [hs]
    · field_simp
  have z0 : Tendsto (fun s : Plane => s.2) F (𝓝 0) := by
    have : Tendsto (fun s : Plane => s.2) (𝓝 ((y, 0) : Plane)) (𝓝 0) :=
      (continuous_snd (X := ℝ) (Y := ℝ)).tendsto (y, 0)
    exact this.mono_left nhdsWithin_le_nhds
  have y0 : Tendsto (fun s : Plane => s.1) F (𝓝 y) := by
    have : Tendsto (fun s : Plane => s.1) (𝓝 ((y, 0) : Plane)) (𝓝 y) :=
      (continuous_fst (X := ℝ) (Y := ℝ)).tendsto (y, 0)
    exact this.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (pd 1 (baseGraph g h I)) F (𝓝 0) := by
    have := (tq.mul z0).const_mul 2
    simp only [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : s.2 ≠ 0 := ne_of_gt hs
    field_simp
  have den : Tendsto (fun s : Plane => 1 - pd 1 (baseGraph g h I) s / (2 * s.2) * affineShift g h I s)
      F (𝓝 1) := by
    have := (tq.mul l0).const_sub 1
    refine this.trans (le_of_eq ?_)
    congr 1
    rcases dis with d | ⟨-, -, d⟩ <;> simp [d]
  have c0 := l0.div den one_ne_zero
  rw [div_one] at c0
  have g1 := f0.add (c0.mul (((ty.pow 2).add (t1.pow 2)).div_const 4))
  have g2 := y0.add (c0.mul (ty.div_const 2))
  have g3 := z0.add (c0.mul (t1.div_const 2))
  have v1 : -h * added g I y + -h * removed g I y * (((-h * deriv (added g I) y) ^ 2 + 0 ^ 2) / 4)
      = uEdge g h 0 I y := by
    rcases dis with d | ⟨-, d, -⟩ <;> simp [d, uEdge]
  have v2 : y + -h * removed g I y * (-h * deriv (added g I) y / 2) = y := by
    rcases dis with d | ⟨-, d, -⟩ <;> simp [d]
  have v3 : -h * removed g I y = vEdge g h 0 I y := by simp [vEdge]
  rw [v1] at g1
  rw [v2] at g2
  rw [zero_div, mul_zero, add_zero] at g3
  rw [v3] at c0
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact (g1.add c0).div_const 2
  · exact (c0.sub g1).div_const 2
  · exact g2
  · exact g3

end CleanHRT

