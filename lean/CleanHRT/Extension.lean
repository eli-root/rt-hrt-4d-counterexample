import CleanHRT.Shear

/-!
# Eq. (4): the bulk extension solves the linear extremal equation

`ext g (y, z) = ∫ P(r) g(y - z r) dr`, `P(r) = (2/π)(1 + r²)⁻²`. It is `C²` on the whole plane, has
boundary value `g`, and satisfies `(∂_y² + ∂_z² - 2 z⁻¹ ∂_z) Φ = 0`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

/-- The profile kernel. -/
def P (r : ℝ) : ℝ := 2 / (Real.pi * (1 + r ^ 2) ^ 2)

/-- `∫ k(r) g(y - z r) dr`. -/
def E (k g : ℝ → ℝ) (s : Plane) : ℝ := ∫ r : ℝ, k r * g (s.1 - s.2 * r)

lemma ext_eq (g : ℝ → ℝ) : ext g = E P g := rfl

lemma P_continuous : Continuous P := by
  have : ∀ r : ℝ, Real.pi * (1 + r ^ 2) ^ 2 ≠ 0 := fun r => by positivity
  unfold P; fun_prop (disch := assumption)

/-- A continuous function bounded by `C / (1 + r²)` is integrable. -/
lemma integrable_of_le {k : ℝ → ℝ} (hk : Continuous k) (C : ℝ)
    (h : ∀ r, |k r| ≤ C * (1 + r ^ 2)⁻¹) : Integrable k :=
  (integrable_inv_one_add_sq.const_mul C).mono' hk.aestronglyMeasurable (.of_forall h)

lemma P_mul (r : ℝ) : P r * (1 + r ^ 2) = 2 / Real.pi * (1 + r ^ 2)⁻¹ := by
  have := Real.pi_pos.ne'; unfold P; field_simp

lemma P_nonneg (r : ℝ) : 0 ≤ P r := by unfold P; positivity

lemma P_int : Integrable P :=
  integrable_of_le P_continuous (2 / Real.pi) fun r => by
    rw [← P_mul, abs_of_nonneg (P_nonneg r)]
    nlinarith [P_nonneg r, sq_nonneg r, mul_nonneg (P_nonneg r) (sq_nonneg r)]

lemma rP_int : Integrable fun r => r * P r :=
  integrable_of_le (continuous_id.mul P_continuous) (2 / Real.pi) fun r => by
    rw [← P_mul, abs_mul, abs_of_nonneg (P_nonneg r), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (P_nonneg r)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (r - 1), sq_nonneg (r + 1)]

lemma r2P_int : Integrable fun r => r * (r * P r) :=
  integrable_of_le (continuous_id.mul (continuous_id.mul P_continuous)) (2 / Real.pi) fun r => by
    rw [← P_mul, ← mul_assoc, abs_mul, abs_of_nonneg (P_nonneg r), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (P_nonneg r)
    rw [abs_of_nonneg (mul_self_nonneg r)]; nlinarith

section deriv
variable {k g : ℝ → ℝ}

lemma E_integrable (hk : Integrable k) (hg : Continuous g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
    (s : Plane) : Integrable fun r => k r * g (s.1 - s.2 * r) :=
  hk.mul_bdd (c := B) (by fun_prop) (.of_forall fun r => hB _)

lemma E_continuous (hk : Integrable k) (hg : Continuous g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) :
    Continuous (E k g) := by
  refine continuous_of_dominated (bound := fun r => ‖k r‖ * B) ?_ ?_ (hk.norm.mul_const B) ?_
  · exact fun s => (E_integrable hk hg hB s).aestronglyMeasurable
  · refine fun s => .of_forall fun r => ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · exact .of_forall fun r => by fun_prop

lemma E_hasFDerivAt (hk : Integrable k) (hrk : Integrable fun r => r * k r) (hg : ContDiff ℝ 1 g)
    {B B' : ℝ} (hB : ∀ y, |g y| ≤ B) (hB' : ∀ y, |deriv g y| ≤ B') (s : Plane) :
    HasFDerivAt (E k g) (E k (deriv g) s • ContinuousLinearMap.fst ℝ ℝ ℝ
      - E (fun r => r * k r) (deriv g) s • ContinuousLinearMap.snd ℝ ℝ ℝ) s := by
  have hg' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  let F' : Plane → ℝ → (Plane →L[ℝ] ℝ) := fun s r =>
    (k r * deriv g (s.1 - s.2 * r)) • ContinuousLinearMap.fst ℝ ℝ ℝ
      - (r * k r * deriv g (s.1 - s.2 * r)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have i1 := E_integrable hk hg' hB' s
  have i2 := E_integrable hrk hg' hB' s
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun (s : Plane) r => k r * g (s.1 - s.2 * r)) (F' := F') (x₀ := s) (s := univ)
    (bound := fun r => ‖k r‖ * B' + ‖r * k r‖ * B') univ_mem
    (.of_forall fun s => (E_integrable hk hg.continuous hB s).aestronglyMeasurable)
    (E_integrable hk hg.continuous hB s)
    ((i1.smul_const _).sub (i2.smul_const _)).aestronglyMeasurable
    (.of_forall fun r x _ => ?_) ((hk.norm.mul_const B').add (hrk.norm.mul_const B'))
    (.of_forall fun r x _ => ?_)
  · refine key.congr_fderiv ?_
    show ∫ r, F' s r = _
    rw [integral_sub (i1.smul_const _) (i2.smul_const _), integral_smul_const, integral_smul_const]
    rfl
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_mul]
      calc _ ≤ ‖k r‖ * B' * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (hB' _) (norm_nonneg _))
            (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) ((abs_nonneg _).trans (hB' 0)))
        _ = _ := mul_one _
    · rw [norm_smul, norm_mul]
      calc _ ≤ ‖r * k r‖ * B' * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (hB' _) (norm_nonneg _))
            (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) ((abs_nonneg _).trans (hB' 0)))
        _ = _ := mul_one _
  · have h1 : HasFDerivAt (fun s : Plane => s.1 - s.2 * r)
        (ContinuousLinearMap.fst ℝ ℝ ℝ - r • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
      hasFDerivAt_fst.sub (hasFDerivAt_snd.mul_const r)
    have h2 := ((hg.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt x h1).const_mul (k r)
    refine h2.congr_fderiv ?_
    ext <;> simp [F'] <;> ring

lemma E_contDiff_one (hk : Integrable k) (hrk : Integrable fun r => r * k r) (hg : ContDiff ℝ 1 g)
    {B B' : ℝ} (hB : ∀ y, |g y| ≤ B) (hB' : ∀ y, |deriv g y| ≤ B') : ContDiff ℝ 1 (E k g) := by
  have hd := E_hasFDerivAt hk hrk hg hB hB'
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun s => (hd s).differentiableAt, ?_⟩
  have : fderiv ℝ (E k g) = fun s => E k (deriv g) s • ContinuousLinearMap.fst ℝ ℝ ℝ
      - E (fun r => r * k r) (deriv g) s • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun s => (hd s).fderiv
  rw [this]
  have hg' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have c1 := E_continuous hk hg' hB'
  have c2 := E_continuous hrk hg' hB'
  fun_prop

end deriv

/-- Bounds for a profile and its first two derivatives. -/
lemma profile_bounds {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ B, (∀ y, |g y| ≤ B) ∧ (∀ y, |deriv g y| ≤ B) ∧ ∀ y, |deriv (deriv g) y| ≤ B := by
  have h1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.1 h1).2
  obtain ⟨B0, b0⟩ := hc.exists_bound_of_continuous hg.continuous
  obtain ⟨B1, b1⟩ := hc.deriv.exists_bound_of_continuous h1.continuous
  obtain ⟨B2, b2⟩ := hc.deriv.deriv.exists_bound_of_continuous h2.continuous
  exact ⟨max B0 (max B1 B2), fun y => (b0 y).trans (le_max_left _ _),
    fun y => (b1 y).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun y => (b2 y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

section ext
variable {g : ℝ → ℝ}

lemma pd_ext (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    pd 0 (ext g) = E P (deriv g) ∧ pd 1 (ext g) = fun s => -E (fun r => r * P r) (deriv g) s := by
  obtain ⟨B, b0, b1, -⟩ := profile_bounds hg hc
  have h := E_hasFDerivAt P_int rP_int (hg.of_le (by simp)) b0 b1
  constructor <;> funext s <;> simp [pd, pbasis, ext_eq, (h s).fderiv]

/-- `Φ` is `C²` on the whole `(y, z)` plane, up to and across the boundary `z = 0`. -/
theorem ext_contDiff (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : ContDiff ℝ 2 (ext g) := by
  obtain ⟨B, b0, b1, b2⟩ := profile_bounds hg hc
  have h1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have h := E_hasFDerivAt P_int rP_int (hg.of_le (by simp)) b0 b1
  have e1 := E_contDiff_one P_int rP_int (h1.of_le (by simp)) b1 b2
  have e2 := E_contDiff_one rP_int r2P_int (h1.of_le (by simp)) b1 b2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun s => (h s).differentiableAt, by simp, ?_⟩
  have : fderiv ℝ (ext g) = fun s => E P (deriv g) s • ContinuousLinearMap.fst ℝ ℝ ℝ
      - E (fun r => r * P r) (deriv g) s • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun s => (h s).fderiv
  rw [this]
  exact (e1.smul contDiff_const).sub (e2.smul contDiff_const)

/-- **Eq. (4)**: `(∂_y² + ∂_z² - 2 z⁻¹ ∂_z) Φ = 0` for `z ≠ 0`. -/
theorem ext_pde (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {s : Plane} (hs : s.2 ≠ 0) :
    pd 0 (pd 0 (ext g)) s + pd 1 (pd 1 (ext g)) s - 2 * pd 1 (ext g) s / s.2 = 0 := by
  obtain ⟨B, b0, b1, b2⟩ := profile_bounds hg hc
  have h1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have h2 : Continuous (deriv (deriv g)) := (contDiff_infty_iff_deriv.1 h1).2.continuous
  have d1 := E_hasFDerivAt P_int rP_int (h1.of_le (by simp)) b1 b2 s
  have d2 := (E_hasFDerivAt rP_int r2P_int (h1.of_le (by simp)) b1 b2 s).neg
  have p00 : pd 0 (pd 0 (ext g)) s = E P (deriv (deriv g)) s := by
    rw [(pd_ext hg hc).1]; simp [pd, pbasis, d1.fderiv]
  have p11 : pd 1 (pd 1 (ext g)) s = E (fun r => r * (r * P r)) (deriv (deriv g)) s := by
    rw [(pd_ext hg hc).2, pd]
    have : fderiv ℝ (fun s => -E (fun r => r * P r) (deriv g) s) s = _ := d2.fderiv
    rw [this]; simp [pbasis]
  have p1 : pd 1 (ext g) s = -E (fun r => r * P r) (deriv g) s := by rw [(pd_ext hg hc).2]
  rw [p00, p11, p1]
  have i0 := E_integrable P_int h2 b2 s
  have i2 := E_integrable r2P_int h2 b2 s
  have i1 := E_integrable rP_int h1.continuous b1 s
  have i02 : Integrable fun r => P r * deriv (deriv g) (s.1 - s.2 * r)
      + r * (r * P r) * deriv (deriv g) (s.1 - s.2 * r) := i0.add i2
  -- integrate the derivative of `Q(r) g'(y - z r)`, `Q = (2/π)/(1 + r²)`
  let Q : ℝ → ℝ := fun r => 2 / Real.pi * (1 + r ^ 2)⁻¹
  have hQ : Integrable Q := integrable_inv_one_add_sq.const_mul _
  have hder : ∀ r, HasDerivAt (fun r => Q r * deriv g (s.1 - s.2 * r))
      (-2 * (r * P r * deriv g (s.1 - s.2 * r)) - s.2 * (P r * deriv (deriv g) (s.1 - s.2 * r)
        + r * (r * P r) * deriv (deriv g) (s.1 - s.2 * r))) r := by
    intro r
    have hne : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
    have q1 : HasDerivAt Q (2 / Real.pi * (-(2 * r) / (1 + r ^ 2) ^ 2)) r := by
      have := (((hasDerivAt_pow 2 r).const_add 1).inv hne).const_mul (2 / Real.pi)
      simpa using this
    have q2 : HasDerivAt (fun r => deriv g (s.1 - s.2 * r))
        (deriv (deriv g) (s.1 - s.2 * r) * (-s.2)) r := by
      have a : HasDerivAt (fun r => s.1 - s.2 * r) (-s.2) r := by
        simpa using ((hasDerivAt_id r).const_mul s.2).const_sub s.1
      exact ((h1.differentiable (by simp)) _).hasDerivAt.comp r a
    refine (q1.mul q2).congr_deriv ?_
    have e : Q r = P r + r * (r * P r) := by
      have := P_mul r; simp only [Q]; rw [← this]; ring
    rw [e]
    have e2 : 2 / Real.pi * (-(2 * r) / (1 + r ^ 2) ^ 2) = -2 * (r * P r) := by
      have := Real.pi_pos.ne'; unfold P; field_simp
    rw [e2]; ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hder
    ((i1.const_mul (-2)).sub (i02.const_mul s.2)) (E_integrable hQ h1.continuous b1 s)
  rw [integral_sub (i1.const_mul _) (i02.const_mul _), integral_const_mul,
    integral_const_mul, integral_add i0 i2] at hz
  have hz' : -2 * E (fun r => r * P r) (deriv g) s
      - s.2 * (E P (deriv (deriv g)) s + E (fun r => r * (r * P r)) (deriv (deriv g)) s) = 0 := hz
  generalize E (fun r => r * P r) (deriv g) s = a at *
  generalize E P (deriv (deriv g)) s = b at *
  generalize E (fun r => r * (r * P r)) (deriv (deriv g)) s = c at *
  field_simp
  linarith

/-- The kernel has total mass one. -/
lemma integral_P : ∫ r, P r = 1 := by
  let G : ℝ → ℝ := fun r => 1 / Real.pi * (r * (1 + r ^ 2)⁻¹ + Real.arctan r)
  have hG : ∀ r, HasDerivAt G (P r) r := fun r => by
    have hne : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
    have := (((hasDerivAt_id r).mul (((hasDerivAt_pow 2 r).const_add 1).inv hne)).add
      (Real.hasDerivAt_arctan r)).const_mul (1 / Real.pi)
    refine this.congr_deriv ?_
    have := Real.pi_pos.ne'
    simp only [P, id, Pi.inv_apply]
    field_simp
    ring
  have h0 : Tendsto (fun r : ℝ => r * (1 + r ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun r => ‖r‖⁻¹) (fun r => ?_)
      (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (show (0:ℝ) < 1 + r ^ 2 by positivity), ← div_eq_mul_inv,
        div_le_iff₀ (by positivity), ← sq_abs]
      have : 0 < |r| := abs_pos.2 hr
      field_simp
      nlinarith
  have t1 : Tendsto G atTop (𝓝 (1 / Real.pi * (0 + Real.pi / 2))) :=
    ((h0.mono_left atTop_le_cocompact).add
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)).const_mul _
  have t2 : Tendsto G atBot (𝓝 (1 / Real.pi * (0 + -(Real.pi / 2)))) :=
    ((h0.mono_left atBot_le_cocompact).add
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)).const_mul _
  rw [integral_of_hasDerivAt_of_tendsto hG P_int t2 t1]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- Boundary value `Φ(y, 0) = g(y)`. -/
theorem ext_boundary (g : ℝ → ℝ) (y : ℝ) : ext g (y, 0) = g y := by
  have : ext g (y, 0) = ∫ r, P r * g y := by simp [ext, P]
  rw [this, integral_mul_const, integral_P, one_mul]

/-- `Φ ≥ 0` for a nonnegative profile: the weight `Φ₁ Φ₂` in (8) and (12) is nonnegative. -/
theorem ext_nonneg (hg : ∀ y, 0 ≤ g y) (s : Plane) : 0 ≤ ext g s :=
  integral_nonneg fun r => mul_nonneg (P_nonneg r) (hg _)

/-- Linearity of the extension: `Φ₃₄ = Φ₃ + Φ₄`. -/
theorem ext_add {g₁ g₂ : ℝ → ℝ} (h₁ : Continuous g₁) (c₁ : HasCompactSupport g₁)
    (h₂ : Continuous g₂) (c₂ : HasCompactSupport g₂) (s : Plane) :
    ext (fun y => g₁ y + g₂ y) s = ext g₁ s + ext g₂ s := by
  obtain ⟨B₁, b₁⟩ := c₁.exists_bound_of_continuous h₁
  obtain ⟨B₂, b₂⟩ := c₂.exists_bound_of_continuous h₂
  simp only [ext_eq, E, mul_add]
  exact integral_add (E_integrable P_int h₁ b₁ s) (E_integrable P_int h₂ b₂ s)

end ext

end CleanHRT
