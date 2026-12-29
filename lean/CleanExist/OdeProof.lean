import CleanExist.OdeKernel

/-! # Uniform bounds, uniqueness and the resolvent identity -/

open MeasureTheory Filter Topology Set

noncomputable section
namespace CleanHRT.Ode

variable {κ : ℝ} {F : ℝ → ℂ} {B : ℝ}

/-! ### Rough bounds -/

lemma sol_rough (hκ : 0 < κ) (hb : ∀ t > 0, ‖F t‖ ≤ B) {z : ℝ} (hz : 0 < z) :
    κ ^ 2 * ‖sol κ F z‖ ≤ B * (1 - pp κ z) := by
  have hE : Real.exp (-(κ * z)) * (Real.cosh (κ * z) + Real.sinh (κ * z)) = 1 := by
    rw [Real.cosh_add_sinh, ← Real.exp_add]; simp
  have hp := pp_nonneg hκ hz.le
  have hq := qq_nonneg hκ hz.le
  have h1 : ‖(pp κ z : ℂ) * I0 κ F z + (qq κ z : ℂ) * I1 κ F z‖ ≤
      pp κ z * ((Real.sinh (κ * z) / z - κ) * B) + qq κ z * (Real.exp (-(κ * z)) / z * B) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp,
      Real.norm_of_nonneg hq]
    exact add_le_add (mul_le_mul_of_nonneg_left (I0_norm hκ hb hz) hp)
      (mul_le_mul_of_nonneg_left (I1_norm hκ hb hz) hq)
  have h2 : pp κ z * ((Real.sinh (κ * z) / z - κ) * B) + qq κ z * (Real.exp (-(κ * z)) / z * B)
      = κ * (B * (1 - pp κ z)) := by
    simp only [pp, qq]
    field_simp
    linear_combination (B * κ * z) * hE
  have h3 : ‖sol κ F z‖ = ‖(pp κ z : ℂ) * I0 κ F z + (qq κ z : ℂ) * I1 κ F z‖ / κ ^ 3 := by
    rw [sol, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ.le]
  rw [h3, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [h2] at h1
  calc _ ≤ κ ^ 2 * (κ * (B * (1 - pp κ z))) := by gcongr
    _ = _ := by ring

lemma dsol_rough (hκ : 0 < κ) (hb : ∀ t > 0, ‖F t‖ ≤ B) {z : ℝ} (hz : 0 < z) :
    κ * ‖dsol κ F z‖ ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 1 one_pos)
  have hx : 0 < κ * z := by positivity
  have hE : Real.exp (-(κ * z)) * (2 * Real.sinh (κ * z)) ≤ 1 := by
    have h1 : Real.exp (-(κ * z)) * (Real.cosh (κ * z) + Real.sinh (κ * z)) = 1 := by
      rw [Real.cosh_add_sinh, ← Real.exp_add]; simp
    have h2 := (Real.sinh_lt_cosh (κ * z)).le
    nlinarith [Real.exp_pos (-(κ * z))]
  have hs := Real.sinh_nonneg_iff.2 hx.le
  have hq : 0 ≤ qq' κ z := by unfold qq'; positivity
  have hp : pp' κ z ≤ 0 := by unfold pp'; simp only [Left.neg_nonpos_iff]; positivity
  have h1 : ‖(pp' κ z : ℂ) * I0 κ F z + (qq' κ z : ℂ) * I1 κ F z‖ ≤
      -pp' κ z * ((Real.sinh (κ * z) / z - κ) * B) + qq' κ z * (Real.exp (-(κ * z)) / z * B) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonpos hp,
      Real.norm_of_nonneg hq]
    exact add_le_add (mul_le_mul_of_nonneg_left (I0_norm hκ hb hz) (by linarith))
      (mul_le_mul_of_nonneg_left (I1_norm hκ hb hz) hq)
  have h2 : -pp' κ z * ((Real.sinh (κ * z) / z - κ) * B) + qq' κ z * (Real.exp (-(κ * z)) / z * B)
      = κ ^ 2 * B * (Real.exp (-(κ * z)) * (2 * Real.sinh (κ * z)))
        - κ ^ 2 * B * (Real.exp (-(κ * z)) * (κ * z)) := by
    simp only [pp', qq']
    field_simp
    ring
  have h4 : κ ^ 2 * B * (Real.exp (-(κ * z)) * (2 * Real.sinh (κ * z)))
      - κ ^ 2 * B * (Real.exp (-(κ * z)) * (κ * z)) ≤ κ ^ 2 * B := by
    have a : κ ^ 2 * B * (Real.exp (-(κ * z)) * (2 * Real.sinh (κ * z))) ≤ κ ^ 2 * B * 1 := by gcongr
    have b : 0 ≤ κ ^ 2 * B * (Real.exp (-(κ * z)) * (κ * z)) := by positivity
    linarith
  have h3 : ‖dsol κ F z‖ = ‖(pp' κ z : ℂ) * I0 κ F z + (qq' κ z : ℂ) * I1 κ F z‖ / κ ^ 3 := by
    rw [dsol, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ.le]
  rw [h3, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc _ ≤ κ * (κ ^ 2 * B) := by gcongr; exact h1.trans (h2.trans_le h4)
    _ = _ := by ring

/-! ### Maximum principle -/

lemma second_nonpos {f f' : ℝ → ℝ} {f'' z : ℝ} (h1 : ∀ᶠ t in 𝓝 z, HasDerivAt f (f' t) t)
    (h2 : HasDerivAt f' f'' z) (hm : IsLocalMax f z) : f' z = 0 ∧ f'' ≤ 0 := by
  have h0 : f' z = 0 := hm.hasDerivAt_eq_zero h1.self_of_nhds
  refine ⟨h0, ?_⟩
  by_contra h
  have h := not_le.1 h
  have e1 : deriv f =ᶠ[𝓝 z] f' := h1.mono fun t ht => ht.deriv
  have e2 : deriv (deriv f) z = f'' := e1.deriv_eq.trans h2.deriv
  have hmin := isLocalMin_of_deriv_deriv_pos (f := f) (x₀ := z) (by rw [e2]; exact h)
    (by rw [e1.self_of_nhds, h0]) h1.self_of_nhds.continuousAt
  have hconst : f =ᶠ[𝓝 z] fun _ => f z := by
    filter_upwards [hm, hmin] with t a b using le_antisymm a b
  have e3 : deriv f =ᶠ[𝓝 z] fun _ => 0 := by
    have := hconst.deriv
    simpa using this
  have : deriv (deriv f) z = 0 := by rw [e3.deriv_eq]; simp
  linarith

/-- Maximum principle for `φ'' - (2/z) φ' - κ² φ` on the half-line. -/
theorem max_principle (κ : ℝ) {φ φ' φ'' : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ z > 0, HasDerivAt φ (φ' z) z) (h2 : ∀ z > 0, HasDerivAt φ' (φ'' z) z)
    (hL : ∀ z > 0, 0 ≤ φ'' z - 2 / z * φ' z - κ ^ 2 * φ z)
    (hM : ∀ z > 0, φ z ≤ M) (hz : ∀ z > 0, φ z ≤ M * z) : ∀ z > 0, φ z ≤ 0 := by
  -- it is enough to bound `φ` by `δ z²`
  suffices H : ∀ δ > 0, ∀ z > 0, φ z ≤ δ * z ^ 2 by
    intro z hz0
    by_contra h
    have h := not_le.1 h
    have := H (φ z / (2 * z ^ 2)) (by positivity) z hz0
    have e : φ z / (2 * z ^ 2) * z ^ 2 = φ z / 2 := by field_simp
    linarith
  intro δ hδ z0 hz0
  by_contra hcon
  have hcon := not_le.1 hcon
  set ψ : ℝ → ℝ := fun z => φ z - δ * z ^ 2 with hψ
  have hp0 : 0 < ψ z0 := by simp only [hψ]; linarith
  have hM0 : 0 < M := by
    have := hM z0 hz0
    have : 0 < δ * z0 ^ 2 := by positivity
    linarith
  -- the maximum sits in a compact interval
  set a := min z0 (ψ z0 / (2 * M)) with ha
  set b := max z0 (M / δ + 1) with hb
  have ha0 : 0 < a := lt_min hz0 (by positivity)
  have hab : z0 ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hcont : ContinuousOn ψ (Icc a b) := fun t ht =>
    ((h1 t (ha0.trans_le ht.1)).continuousAt.sub (by fun_prop)).continuousWithinAt
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨z0, hab⟩ hcont
  have hm0 : 0 < m := ha0.trans_le hm.1
  have hglob : ∀ t > 0, ψ t ≤ ψ m := by
    intro t ht
    have hz0m : ψ z0 ≤ ψ m := hmax hab
    by_cases h3 : t < a
    · have : t ≤ ψ z0 / (2 * M) := h3.le.trans (min_le_right _ _)
      have h5 : M * t ≤ ψ z0 / 2 := by
        calc M * t ≤ M * (ψ z0 / (2 * M)) := by gcongr
          _ = _ := by field_simp
      have : ψ t ≤ M * t := by
        have := hz t ht
        have : 0 ≤ δ * t ^ 2 := by positivity
        simp only [hψ]; linarith
      linarith
    · by_cases h4 : b < t
      · have h5 : M / δ + 1 ≤ t := (le_max_right _ _).trans h4.le
        have h6 : 0 < M / δ := by positivity
        have h7 : M ≤ δ * t ^ 2 := by
          have : M / δ ≤ t ^ 2 := by nlinarith
          calc M = δ * (M / δ) := by field_simp
            _ ≤ _ := by gcongr
        have := hM t ht
        simp only [hψ] at hp0 hz0m ⊢
        linarith
      · exact hmax ⟨not_lt.1 h3, not_lt.1 h4⟩
  have hloc : IsLocalMax ψ m := by
    filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.2 hm0)] with t ht using hglob t ht
  have d1 : ∀ᶠ t in 𝓝 m, HasDerivAt ψ (φ' t - δ * (2 * t)) t := by
    filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.2 hm0)] with t ht
    refine (h1 t ht).sub ?_
    simpa using (hasDerivAt_pow 2 t).const_mul δ
  have d2 : HasDerivAt (fun t => φ' t - δ * (2 * t)) (φ'' m - δ * 2) m := by
    refine (h2 m hm0).sub ?_
    simpa using ((hasDerivAt_id m).const_mul 2).const_mul δ
  obtain ⟨e1, e2⟩ := second_nonpos d1 d2 hloc
  have h8 := hL m hm0
  have h9 : 2 / m * φ' m = 4 * δ := by
    have : φ' m = δ * (2 * m) := by linarith
    rw [this]; field_simp; ring
  have h10 : 0 < φ m := by
    have := hglob z0 hz0
    have : 0 ≤ δ * m ^ 2 := by positivity
    simp only [hψ] at *; linarith
  have : 0 ≤ κ ^ 2 * φ m := by positivity
  linarith

/-- Real parts of rotated complex functions. -/
lemma re_deriv {f : ℝ → ℂ} {f' : ℂ} {z : ℝ} (c : ℂ) (h : HasDerivAt f f' z) :
    HasDerivAt (fun t => (c * f t).re) (c * f').re z :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (h.const_mul c))

lemma norm_le_of_rot {w : ℂ} {b : ℝ} (h : ∀ c : ℂ, ‖c‖ ≤ 1 → (c * w).re ≤ b) : ‖w‖ ≤ b := by
  by_cases hw : w = 0
  · have := h 0 (by simp); simpa [hw] using this
  · have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
    have := h ((starRingEnd ℂ) w / ‖w‖) (by
      rw [norm_div, RCLike.norm_conj]; simp [hw])
    have e : (starRingEnd ℂ) w / ‖w‖ * w = ((‖w‖ : ℝ) : ℂ) := by
      field_simp
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rwa [e, Complex.ofReal_re] at this

lemma re_mul_le {c w : ℂ} (hc : ‖c‖ ≤ 1) : (c * w).re ≤ ‖w‖ :=
  (Complex.re_le_norm _).trans (by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hc)

/-! ### The weighted bound by comparison with `z/(1+κ²z²)` -/

def om (κ z : ℝ) : ℝ := z / (1 + κ ^ 2 * z ^ 2)
def om' (κ z : ℝ) : ℝ := (1 - κ ^ 2 * z ^ 2) / (1 + κ ^ 2 * z ^ 2) ^ 2
def om'' (κ z : ℝ) : ℝ := 2 * κ ^ 2 * z * (κ ^ 2 * z ^ 2 - 3) / (1 + κ ^ 2 * z ^ 2) ^ 3

lemma om_d1 (κ z : ℝ) : HasDerivAt (om κ) (om' κ z) z := by
  have hD : HasDerivAt (fun z => 1 + κ ^ 2 * z ^ 2) (κ ^ 2 * (2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_mul (κ ^ 2)).const_add 1
  have h0 : (1 + κ ^ 2 * z ^ 2) ≠ 0 := by positivity
  refine ((hasDerivAt_id z).div hD h0).congr_deriv ?_
  simp only [om', id]; field_simp; ring

lemma om_d2 (κ z : ℝ) : HasDerivAt (om' κ) (om'' κ z) z := by
  have hD : HasDerivAt (fun z => 1 + κ ^ 2 * z ^ 2) (κ ^ 2 * (2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_mul (κ ^ 2)).const_add 1
  have hN : HasDerivAt (fun z => 1 - κ ^ 2 * z ^ 2) (-(κ ^ 2 * (2 * z))) z := by
    simpa using ((hasDerivAt_pow 2 z).const_mul (κ ^ 2)).const_sub 1
  have h0 : (1 + κ ^ 2 * z ^ 2) ≠ 0 := by positivity
  refine (hN.div (hD.fun_pow 2) (by positivity)).congr_deriv ?_
  simp only [om'']; push_cast; field_simp; ring

lemma om_super {z : ℝ} (κ : ℝ) (hz : 0 < z) :
    om'' κ z - 2 / z * om' κ z - κ ^ 2 * om κ z ≤ -(2 / 5) / z := by
  set s := κ ^ 2 * z ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have e : om'' κ z - 2 / z * om' κ z - κ ^ 2 * om κ z
      = -((s ^ 3 - 2 * s ^ 2 + 7 * s + 2) / (1 + s) ^ 3) / z := by
    simp only [om, om', om'', ← hs]
    have : (1 + s) ≠ 0 := by positivity
    field_simp
    rw [hs]; ring
  rw [e]
  have h : 2 / 5 ≤ (s ^ 3 - 2 * s ^ 2 + 7 * s + 2) / (1 + s) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs0 (sq_nonneg (s - 2)), mul_nonneg hs0 (sq_nonneg (s - 3)), sq_nonneg (s - 1)]
  exact div_le_div_of_nonneg_right (neg_le_neg h) hz.le

lemma sol_ode (κ : ℝ) (F : ℝ → ℂ) (z : ℝ) :
    ddsol κ F z - 2 / (z : ℂ) * dsol κ F z - (κ : ℂ) ^ 2 * sol κ F z = F z := by
  unfold ddsol; ring

lemma re_ode (κ : ℝ) (F : ℝ → ℂ) (c : ℂ) (z : ℝ) :
    (c * ddsol κ F z).re - 2 / z * (c * dsol κ F z).re - κ ^ 2 * (c * sol κ F z).re
      = (c * F z).re := by
  have h := congrArg (fun w => (c * w).re) (sol_ode κ F z)
  have e : c * (ddsol κ F z - 2 / (z : ℂ) * dsol κ F z - (κ : ℂ) ^ 2 * sol κ F z)
      = c * ddsol κ F z - ((2 / z : ℝ) : ℂ) * (c * dsol κ F z) - ((κ ^ 2 : ℝ) : ℂ) * (c * sol κ F z) := by
    push_cast; ring
  simp only [e, Complex.sub_re, Complex.re_ofReal_mul] at h
  exact h

lemma sol_bdd (hκ : 0 < κ) (hb : ∀ t > 0, ‖F t‖ ≤ B) {z : ℝ} (hz : 0 < z) :
    ‖sol κ F z‖ ≤ B / κ ^ 2 ∧ ‖sol κ F z‖ ≤ B / κ * z := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 1 one_pos)
  have h := sol_rough hκ hb hz
  have hp := pp_nonneg hκ hz.le
  have hq := one_sub_pp_le hκ hz.le
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · have : κ ^ 2 * ‖sol κ F z‖ ≤ B * (κ * z) := h.trans (by gcongr)
    have e : B / κ * z = B * (κ * z) / κ ^ 2 := by field_simp
    rw [e, le_div_iff₀ (by positivity)]; linarith

theorem sol_le_om (hκ : 0 < κ) (hc : ContinuousOn F (Ioi 0)) (hF : ∀ t > 0, ‖F t‖ ≤ B / (1 + t))
    {z : ℝ} (hz : 0 < z) : ‖sol κ F z‖ ≤ 5 / 2 * B * om κ z := by
  have hB := src_nonneg hF
  have hb : ∀ t > 0, ‖F t‖ ≤ B := fun t ht => src_le hF ht
  refine norm_le_of_rot fun c hc1 => ?_
  have hd := fun t (ht : (0:ℝ) < t) => deriv_ok hκ hc hb ht
  have hom : ∀ t > 0, 0 ≤ om κ t := fun t ht => by unfold om; positivity
  have key := max_principle κ (φ := fun t => (c * sol κ F t).re - 5 / 2 * B * om κ t)
    (φ' := fun t => (c * dsol κ F t).re - 5 / 2 * B * om' κ t)
    (φ'' := fun t => (c * ddsol κ F t).re - 5 / 2 * B * om'' κ t) (M := B / κ ^ 2 + B / κ)
    (fun t ht => (re_deriv c (hd t ht).1).sub ((om_d1 κ t).const_mul _))
    (fun t ht => (re_deriv c (hd t ht).2).sub ((om_d2 κ t).const_mul _))
    (fun t ht => by
      have h1 := re_ode κ F c t
      have h2 := mul_le_mul_of_nonneg_left (om_super κ ht) (by positivity : 0 ≤ 5 / 2 * B)
      have h3 : -(B / t) ≤ (c * F t).re := by
        have h4 : (-c * F t).re ≤ ‖F t‖ := re_mul_le (by simpa using hc1)
        have h5 : B / (1 + t) ≤ B / t := by gcongr; linarith
        have h6 : (-c * F t).re = -(c * F t).re := by simp
        have := hF t ht
        linarith
      have h7 : 5 / 2 * B * (-(2 / 5) / t) = -(B / t) := by ring
      rw [h7] at h2
      linarith)
    (fun t ht => by
      have h1 := (re_mul_le (w := sol κ F t) hc1).trans (sol_bdd hκ hb ht).1
      have := mul_nonneg (by positivity : 0 ≤ 5 / 2 * B) (hom t ht)
      have : 0 ≤ B / κ := by positivity
      linarith)
    (fun t ht => by
      have h1 := (re_mul_le (w := sol κ F t) hc1).trans (sol_bdd hκ hb ht).2
      have := mul_nonneg (by positivity : 0 ≤ 5 / 2 * B) (hom t ht)
      have : 0 ≤ B / κ ^ 2 * t := by positivity
      linarith) z hz
  linarith

/-! ### Uniqueness, linearity, resolvent -/

/-- A bounded solution of the homogeneous equation that vanishes at `0` vanishes. -/
theorem unique_zero (κ : ℝ) {f f' f'' : ℝ → ℂ} {M : ℝ}
    (h1 : ∀ z > 0, HasDerivAt f (f' z) z) (h2 : ∀ z > 0, HasDerivAt f' (f'' z) z)
    (hL : ∀ z : ℝ, 0 < z → f'' z - 2 / (z : ℂ) * f' z - (κ : ℂ) ^ 2 * f z = 0)
    (hM : ∀ z > 0, ‖f z‖ ≤ M) (hz : ∀ z > 0, ‖f z‖ ≤ M * z) : ∀ z > 0, f z = 0 := by
  intro z hz0
  rw [← norm_le_zero_iff]
  refine norm_le_of_rot fun c hc => ?_
  refine max_principle κ (fun t ht => re_deriv c (h1 t ht)) (fun t ht => re_deriv c (h2 t ht))
    (fun t ht => ?_) (fun t ht => (re_mul_le hc).trans (hM t ht))
    (fun t ht => (re_mul_le hc).trans (hz t ht)) z hz0
  have h := congrArg (fun w => (c * w).re) (hL t ht)
  have e : c * (f'' t - 2 / (t : ℂ) * f' t - (κ : ℂ) ^ 2 * f t)
      = c * f'' t - ((2 / t : ℝ) : ℂ) * (c * f' t) - ((κ ^ 2 : ℝ) : ℂ) * (c * f t) := by
    push_cast; ring
  simp only [e, Complex.sub_re, Complex.re_ofReal_mul, mul_zero, Complex.zero_re] at h
  exact h.ge

theorem linear : Linear := by
  intro κ hκ F G B hF hG bF bG c z hz
  have hb1 : ∀ t > 0, ‖F t‖ ≤ B := fun t ht => src_le bF ht
  have hb2 : ∀ t > 0, ‖G t‖ ≤ B := fun t ht => src_le bG ht
  have e0 : I0 κ (fun t => c * F t + G t) z = c * I0 κ F z + I0 κ G z := by
    simp only [I0]
    rw [← integral_const_mul, ← integral_add ((I0_int hκ hF hb1 z).const_mul c) (I0_int hκ hG hb2 z)]
    exact integral_congr_ae (ae_of_all _ fun t => by simp only; ring)
  have e1 : I1 κ (fun t => c * F t + G t) z = c * I1 κ F z + I1 κ G z := by
    simp only [I1]
    rw [← integral_const_mul,
      ← integral_add ((I1_int hκ hF hb1 hz).const_mul c) (I1_int hκ hG hb2 hz)]
    exact integral_congr_ae (ae_of_all _ fun t => by simp only; ring)
  constructor
  · simp only [sol, e0, e1]; ring
  · simp only [dsol, e0, e1]; ring

lemma sol_cont (hκ : 0 < κ) (hc : ContinuousOn F (Ioi 0)) (hb : ∀ t > 0, ‖F t‖ ≤ B) :
    ContinuousOn (sol κ F) (Ioi 0) := fun _ ht =>
  (deriv_ok hκ hc hb ht).1.continuousAt.continuousWithinAt

lemma sol_weighted (hκ : 0 < κ) (hc : ContinuousOn F (Ioi 0)) (hF : ∀ t > 0, ‖F t‖ ≤ B / (1 + t))
    {z : ℝ} (hz : 0 < z) : (1 + z) * (κ ^ 2 * ‖sol κ F z‖) ≤ 7 / 2 * B := by
  have hB := src_nonneg hF
  have h1 := (sol_bdd hκ (fun t ht => src_le hF ht) hz).1
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 := sol_le_om hκ hc hF hz
  have h3 : z * (κ ^ 2 * om κ z) ≤ 1 := by
    unfold om
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_one (by positivity)]
    nlinarith
  have h4 : z * (κ ^ 2 * ‖sol κ F z‖) ≤ 5 / 2 * B := by
    calc _ ≤ z * (κ ^ 2 * (5 / 2 * B * om κ z)) := by gcongr
      _ = 5 / 2 * B * (z * (κ ^ 2 * om κ z)) := by ring
      _ ≤ 5 / 2 * B * 1 := by gcongr
      _ = _ := by ring
  linarith

theorem resolvent : Resolvent := by
  intro κ hκ l hl F B hc hF
  have hB := src_nonneg hF
  have hb : ∀ t > 0, ‖F t‖ ≤ B := fun t ht => src_le hF ht
  set a := sol l F with ha
  have hac : ContinuousOn a (Ioi 0) := sol_cont hl hc hb
  set B' := B / l ^ 2 with hB'
  have hB0 : 0 ≤ B' := by positivity
  have hab : ∀ t > 0, ‖a t‖ ≤ B' := fun t ht => (sol_bdd hl hb ht).1
  set r : ℂ := ((κ ^ 2 - l ^ 2 : ℝ) : ℂ) with hr
  set f : ℝ → ℂ := fun t => sol κ F t - a t - r * sol κ a t with hf
  set f' : ℝ → ℂ := fun t => dsol κ F t - dsol l F t - r * dsol κ a t with hf'
  set f'' : ℝ → ℂ := fun t => ddsol κ F t - ddsol l F t - r * ddsol κ a t with hf''
  have h1 : ∀ z > 0, HasDerivAt f (f' z) z := fun z hz =>
    ((deriv_ok hκ hc hb hz).1.sub (deriv_ok hl hc hb hz).1).sub
      ((deriv_ok hκ hac hab hz).1.const_mul r)
  have h2 : ∀ z > 0, HasDerivAt f' (f'' z) z := fun z hz =>
    ((deriv_ok hκ hc hb hz).2.sub (deriv_ok hl hc hb hz).2).sub
      ((deriv_ok hκ hac hab hz).2.const_mul r)
  set M := (B / κ ^ 2 + B / κ) + (B / l ^ 2 + B / l) + ‖r‖ * (B' / κ ^ 2 + B' / κ) with hM
  have p1 : 0 ≤ B / κ ^ 2 := by positivity
  have p2 : 0 ≤ B / κ := by positivity
  have p3 : 0 ≤ B / l ^ 2 := by positivity
  have p4 : 0 ≤ B / l := by positivity
  have p5 : 0 ≤ ‖r‖ * (B' / κ ^ 2) := by positivity
  have p6 : 0 ≤ ‖r‖ * (B' / κ) := by positivity
  have hn : ∀ z, ‖f z‖ ≤ ‖sol κ F z‖ + ‖a z‖ + ‖r‖ * ‖sol κ a z‖ := fun z =>
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_mul_le _ _))
  have hz0 : ∀ z > 0, f z = 0 := by
    refine unique_zero κ (M := M) h1 h2 (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
    · have e1 := sol_ode κ F z
      have e2 := sol_ode l F z
      have e3 := sol_ode κ a z
      simp only [hf, hf', hf'']
      rw [← ha] at e2
      rw [hr]; push_cast
      linear_combination e1 - e2 - ((κ:ℂ) ^ 2 - (l:ℂ) ^ 2) * e3
    · have a1 := (sol_bdd hκ hb hz).1
      have a2 := (sol_bdd hl hb hz).1
      have a3 := mul_le_mul_of_nonneg_left (sol_bdd hκ hab hz).1 (norm_nonneg r)
      have := hn z
      rw [← ha] at a2
      rw [hM, mul_add]; linarith
    · have a1 := (sol_bdd hκ hb hz).2
      have a2 := (sol_bdd hl hb hz).2
      have a3 := mul_le_mul_of_nonneg_left (sol_bdd hκ hab hz).2 (norm_nonneg r)
      have := hn z
      rw [← ha] at a2
      have q1 := mul_nonneg p1 hz.le
      have q3 := mul_nonneg p3 hz.le
      have q5 := mul_nonneg p5 hz.le
      have : M * z = (B / κ ^ 2 * z + B / κ * z) + (B / l ^ 2 * z + B / l * z)
          + (‖r‖ * (B' / κ ^ 2) * z + ‖r‖ * (B' / κ * z)) := by rw [hM]; ring
      rw [this]; linarith
  intro z hz
  refine ⟨?_, ?_⟩
  · have := hz0 z hz
    simp only [hf] at this
    linear_combination this
  · have e : f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.2 hz)] with t ht using hz0 t ht
    have h3 : f' z = 0 := (h1 z hz).unique ((hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq e)
    simp only [hf'] at h3
    linear_combination h3

/-! ### Bounds for the derivatives -/

/-- A function that tends to `0` at infinity is bounded by a comparison function. -/
lemma decay_bound {f f' : ℝ → ℂ} {G G' : ℝ → ℝ} (h1 : ∀ z > 0, HasDerivAt f (f' z) z)
    (h2 : ∀ z > 0, HasDerivAt G (G' z) z) (h3 : ∀ z > 0, ‖f' z‖ ≤ -G' z)
    (hf : Tendsto f atTop (𝓝 0)) (hG : Tendsto G atTop (𝓝 0)) : ∀ z > 0, ‖f z‖ ≤ G z := by
  intro z hz
  refine norm_le_of_rot fun c hc => ?_
  have hm : MonotoneOn (fun t => (c * f t).re - G t) (Ici z) := by
    have hd : ∀ t ∈ Ici z, HasDerivAt (fun t => (c * f t).re - G t) ((c * f' t).re - G' t) t :=
      fun t ht => (re_deriv c (h1 t (hz.trans_le ht))).sub (h2 t (hz.trans_le ht))
    refine monotoneOn_of_deriv_nonneg (convex_Ici z)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv]
    have ht0 : 0 < t := hz.trans_le (interior_subset ht : t ∈ Ici z)
    have h4 : (-c * f' t).re ≤ ‖f' t‖ := re_mul_le (by simpa using hc)
    have h6 : (-c * f' t).re = -(c * f' t).re := by simp
    have := h3 t ht0
    linarith
  have hl : Tendsto (fun t => (c * f t).re - G t) atTop (𝓝 0) := by
    have h5 : Tendsto (fun t => (c * f t).re) atTop (𝓝 (c * 0).re) :=
      (Complex.continuous_re.tendsto _).comp (hf.const_mul c)
    simpa using h5.sub hG
  have : (c * f z).re - G z ≤ 0 := by
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop z] with t ht
    exact hm (mem_Ici.2 le_rfl) ht ht
  linarith

lemma dsol_bounds (hκ : 0 < κ) (hc : ContinuousOn F (Ioi 0)) (hF : ∀ t > 0, ‖F t‖ ≤ B / (1 + t))
    {z : ℝ} (hz : 0 < z) : ‖dsol κ F z‖ ≤ 9 / 2 * B * z ∧ ‖dsol κ F z‖ ≤ 9 / 2 * B := by
  have hB := src_nonneg hF
  have hb : ∀ t > 0, ‖F t‖ ≤ B := fun t ht => src_le hF ht
  set f : ℝ → ℂ := fun t => dsol κ F t * (((t ^ 2)⁻¹ : ℝ) : ℂ) with hf
  set f' : ℝ → ℂ := fun t => (F t + (κ : ℂ) ^ 2 * sol κ F t) * (((t ^ 2)⁻¹ : ℝ) : ℂ) with hf'
  have hinv : ∀ t > 0, HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-2 / t ^ 3) t := fun t ht => by
    refine ((hasDerivAt_pow 2 t).fun_inv (by positivity)).congr_deriv ?_
    have := ht.ne'
    push_cast; field_simp
  have h1 : ∀ t > 0, HasDerivAt f (f' t) t := fun t ht => by
    refine ((deriv_ok hκ hc hb ht).2.mul (hinv t ht).ofReal_comp).congr_deriv ?_
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [hf', ddsol]; push_cast; field_simp; ring
  have hsrc : ∀ t > 0, ‖F t + (κ : ℂ) ^ 2 * sol κ F t‖ ≤ 9 / 2 * B / (1 + t) := fun t ht => by
    have h2 := sol_weighted hκ hc hF ht
    have h3 : κ ^ 2 * ‖sol κ F t‖ ≤ 7 / 2 * B / (1 + t) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h4 : ‖(κ : ℂ) ^ 2 * sol κ F t‖ = κ ^ 2 * ‖sol κ F t‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    calc _ ≤ ‖F t‖ + ‖(κ : ℂ) ^ 2 * sol κ F t‖ := norm_add_le _ _
      _ ≤ B / (1 + t) + 7 / 2 * B / (1 + t) := by rw [h4]; exact add_le_add (hF t ht) h3
      _ = _ := by ring
  have hfn : ∀ t > 0, ‖f' t‖ = ‖F t + (κ : ℂ) ^ 2 * sol κ F t‖ * (t ^ 2)⁻¹ := fun t ht => by
    simp only [hf']; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ => B / κ * (t ^ 2)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul (B / κ)
      simpa using this
    refine squeeze_zero_norm' ?_ hsq
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [hf]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    rw [le_div_iff₀ hκ]; linarith [dsol_rough hκ hb ht]
  have back : ∀ G : ℝ, ‖f z‖ ≤ G → ‖dsol κ F z‖ ≤ G * z ^ 2 := fun G hG => by
    simp only [hf] at hG
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)] at hG
    exact hG
  constructor
  · have hG : ∀ t > 0, HasDerivAt (fun t : ℝ => 9 / 2 * B * t⁻¹) (9 / 2 * B * (-(t ^ 2)⁻¹)) t :=
      fun t ht => (hasDerivAt_inv ht.ne').const_mul _
    have := decay_bound h1 hG (fun t ht => ?_) hlim
      (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (9 / 2 * B)) z hz
    · refine (back _ this).trans (le_of_eq ?_); field_simp
    · rw [hfn t ht]
      have : 9 / 2 * B / (1 + t) ≤ 9 / 2 * B := div_le_self (by positivity) (by linarith)
      calc _ ≤ 9 / 2 * B * (t ^ 2)⁻¹ := by gcongr; exact (hsrc t ht).trans this
        _ = _ := by ring
  · have hG : ∀ t > 0, HasDerivAt (fun t : ℝ => 9 / 2 * B * (t ^ 2)⁻¹) (9 / 2 * B * (-2 / t ^ 3)) t :=
      fun t ht => (hinv t ht).const_mul _
    have := decay_bound h1 hG (fun t ht => ?_) hlim (by
      have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul
        (9 / 2 * B)
      simpa using this) z hz
    · refine (back _ this).trans (le_of_eq ?_); field_simp
    · rw [hfn t ht]
      have : 9 / 2 * B / (1 + t) ≤ 9 / 2 * B / t := by gcongr; linarith
      calc _ ≤ 9 / 2 * B / t * (t ^ 2)⁻¹ := by gcongr; exact (hsrc t ht).trans this
        _ ≤ 9 / 2 * B / t * (t ^ 2)⁻¹ + 9 / 2 * B / t * (t ^ 2)⁻¹ :=
            le_add_of_nonneg_right (by positivity)
        _ = _ := by field_simp; ring

/-- Interpolation: the first derivative from the function and the second derivative. -/
lemma landau {f f' f'' : ℝ → ℂ} {z l A D : ℝ} (hl : 0 < l) (hz : 0 < z)
    (h1 : ∀ z > 0, HasDerivAt f (f' z) z) (h2 : ∀ z > 0, HasDerivAt f' (f'' z) z)
    (hA : ∀ t ≥ z, ‖f t‖ ≤ A) (hD : ∀ t ≥ z, ‖f'' t‖ ≤ D) : l * ‖f' z‖ ≤ 2 * A + D * l * l := by
  have pos : ∀ t ∈ Icc z (z + l), 0 < t := fun t ht => hz.trans_le ht.1
  have zm : z ∈ Icc z (z + l) := ⟨le_rfl, by linarith⟩
  have lm : z + l ∈ Icc z (z + l) := ⟨by linarith, le_rfl⟩
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD z le_rfl)
  have s1 : ∀ t ∈ Icc z (z + l), ‖f' t - f' z‖ ≤ D * l := fun t ht => by
    have := (convex_Icc z (z + l)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (h2 x (pos x hx)).hasDerivWithinAt) (fun x hx => hD x hx.1) zm ht
    refine this.trans ?_
    gcongr
    rw [Real.norm_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have s2 := (convex_Icc z (z + l)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => f t - (t : ℂ) * f' z) (f' := fun t => f' t - f' z) (C := D * l)
    (fun x hx => (((h1 x (pos x hx)).sub
      (((hasDerivAt_id x).ofReal_comp.mul_const (f' z)).congr_deriv (by simp)))).hasDerivWithinAt)
    s1 zm lm
  have e : f (z + l) - ((z + l : ℝ) : ℂ) * f' z - (f z - (z : ℂ) * f' z)
      = f (z + l) - f z - (l : ℂ) * f' z := by push_cast; ring
  simp only [e] at s2
  have e2 : ‖(z + l) - z‖ = l := by rw [Real.norm_of_nonneg (by linarith)]; ring
  rw [e2] at s2
  have e3 : l * ‖f' z‖ = ‖(l : ℂ) * f' z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have e4 : (l : ℂ) * f' z = f (z + l) - f z - (f (z + l) - f z - (l : ℂ) * f' z) := by ring
  rw [e3, e4]
  calc _ ≤ ‖f (z + l) - f z‖ + ‖f (z + l) - f z - (l : ℂ) * f' z‖ := norm_sub_le _ _
    _ ≤ (‖f (z + l)‖ + ‖f z‖) + D * l * l := add_le_add (norm_sub_le _ _) s2
    _ ≤ _ := by linarith [hA (z + l) (by linarith), hA z le_rfl]

theorem bounds : Bounds := by
  refine ⟨40, by norm_num, fun κ hκ F B hc hF z hz => ?_⟩
  have hB := src_nonneg hF
  have hb : ∀ t > 0, ‖F t‖ ≤ B := fun t ht => src_le hF ht
  have hs := sol_le_om hκ hc hF hz
  have hd := dsol_bounds hκ hc hF hz
  have hw := fun t (ht : (0:ℝ) < t) => sol_weighted hκ hc hF ht
  -- second derivative
  have hdd : ∀ t > 0, (1 + t) * ‖ddsol κ F t‖ ≤ 23 * B := fun t ht => by
    have h1 := hF t ht
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 := hw t ht
    have h3 := dsol_bounds hκ hc hF ht
    have h4 : (1 + t) * (‖dsol κ F t‖ / t) ≤ 9 * B := by
      have a1 : ‖dsol κ F t‖ / t ≤ 9 / 2 * B := by rw [div_le_iff₀ ht]; exact h3.1
      have a2 : t * (‖dsol κ F t‖ / t) = ‖dsol κ F t‖ := by field_simp
      linarith [h3.2]
    have h5 : ‖ddsol κ F t‖ ≤ ‖F t‖ + κ ^ 2 * ‖sol κ F t‖ + 2 * (‖dsol κ F t‖ / t) := by
      unfold ddsol
      refine (norm_add₃_le).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hκ.le, Real.norm_of_nonneg ht.le, Complex.norm_ofNat]
      ring
    calc _ ≤ (1 + t) * (‖F t‖ + κ ^ 2 * ‖sol κ F t‖ + 2 * (‖dsol κ F t‖ / t)) := by gcongr
      _ = ‖F t‖ * (1 + t) + (1 + t) * (κ ^ 2 * ‖sol κ F t‖)
          + 2 * ((1 + t) * (‖dsol κ F t‖ / t)) := by ring
      _ ≤ _ := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : om κ z ≤ z := div_le_self hz.le (by nlinarith [sq_nonneg (κ * z)])
    calc _ ≤ 5 / 2 * B * z := hs.trans (by gcongr)
      _ ≤ _ := by gcongr; norm_num
  · have h3 : κ * om κ z ≤ 1 := by
      unfold om
      rw [← mul_div_assoc, div_le_one (by positivity)]
      nlinarith [sq_nonneg (κ * z - 1)]
    calc _ ≤ κ * (5 / 2 * B * om κ z) := by gcongr
      _ = 5 / 2 * B * (κ * om κ z) := by ring
      _ ≤ 5 / 2 * B * 1 := by gcongr
      _ ≤ _ := by linarith
  · linarith [hw z hz]
  · linarith [hd.2]
  · have h1 : ∀ t ≥ z, ‖sol κ F t‖ ≤ 7 / 2 * B / (κ ^ 2 * (1 + z)) := fun t ht => by
      have h0 := hw t (hz.trans_le ht)
      rw [le_div_iff₀ (by positivity)]
      calc _ = (1 + z) * (κ ^ 2 * ‖sol κ F t‖) := by ring
        _ ≤ (1 + t) * (κ ^ 2 * ‖sol κ F t‖) := by gcongr
        _ ≤ _ := h0
    have h2 : ∀ t ≥ z, ‖ddsol κ F t‖ ≤ 23 * B / (1 + z) := fun t ht => by
      have h0 := hdd t (hz.trans_le ht)
      rw [le_div_iff₀ (by positivity)]
      calc _ = (1 + z) * ‖ddsol κ F t‖ := by ring
        _ ≤ (1 + t) * ‖ddsol κ F t‖ := by gcongr
        _ ≤ _ := h0
    have h3 := landau (l := 1 / κ) (by positivity) hz (fun t ht => (deriv_ok hκ hc hb ht).1)
      (fun t ht => (deriv_ok hκ hc hb ht).2) h1 h2
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (1 + z) * κ ^ 2)
    have e1 : (1 + z) * κ ^ 2 * (1 / κ * ‖dsol κ F z‖) = (1 + z) * (κ * ‖dsol κ F z‖) := by
      field_simp
    have e2 : (1 + z) * κ ^ 2 * (2 * (7 / 2 * B / (κ ^ 2 * (1 + z)))
        + 23 * B / (1 + z) * (1 / κ) * (1 / κ)) = 30 * B := by
      field_simp; ring
    rw [e1, e2] at h4
    linarith
  · have a1 : ‖dsol κ F z‖ / z ≤ 9 / 2 * B := by rw [div_le_iff₀ hz]; exact hd.1
    have a2 : z * (‖dsol κ F z‖ / z) = ‖dsol κ F z‖ := by field_simp
    linarith [hd.2]
  · linarith [hdd z hz]

end CleanHRT.Ode
