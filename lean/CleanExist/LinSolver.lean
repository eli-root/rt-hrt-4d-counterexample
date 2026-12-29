import CleanExist.LinSolverMult
import CleanExist.LinSolverDiff

/-!
# The linear solver on the Wiener space

`linSolver`: from the one-frequency facts (`Ode.Deriv`, `Ode.Bounds`, `Ode.Resolvent`, `Ode.Linear`)
to bounded jet operators on `AA` and classical `C²` solutions.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction

noncomputable section
namespace CleanHRT
namespace LinS

/-- `J k z = w(z) φ_k(z)` for almost every `k` and all `z`. -/
def Rep (J : AA) (w : ℝ → ℝ) (φ : ℝ → ℝ → ℂ) : Prop :=
  ∀ᵐ k : ℝ, ∀ z : HL, J k z = (w z : ℂ) * φ k z

theorem eval_aesm {f : ℝ → EE} (hf : AEStronglyMeasurable f (volume : Measure ℝ)) (z : HL) :
    AEStronglyMeasurable (fun k => f k z) (volume : Measure ℝ) :=
  (BoundedContinuousFunction.lipschitz_eval_const z).continuous.comp_aestronglyMeasurable hf

theorem norm_int (J : AA) : Integrable (fun k => ‖J k‖) (volume : Measure ℝ) :=
  (L1.integrable_coeFn J).norm

namespace Rep
variable {J : AA} {w : ℝ → ℝ} {φ : ℝ → ℝ → ℂ}

theorem aesm (h : Rep J w φ) (hw : ∀ z > 0, 1 ≤ w z) (z : ℝ) (hz : z > 0) :
    AEStronglyMeasurable (fun k => φ k z) (volume : Measure ℝ) := by
  refine ((eval_aesm (Lp.aestronglyMeasurable J) ⟨z, hz⟩).const_mul ((w z : ℂ)⁻¹)).congr ?_
  filter_upwards [h] with k hk
  have : (w z : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hw z hz] : w z ≠ 0)
  rw [hk ⟨z, hz⟩, inv_mul_cancel_left₀ this]

theorem bound (h : Rep J w φ) (hw : ∀ z > 0, 1 ≤ w z) :
    ∀ᵐ k : ℝ, ∀ z > 0, ‖φ k z‖ ≤ ‖J k‖ := by
  filter_upwards [h] with k hk z hz
  have h1 := (J k).norm_coe_le_norm ⟨z, hz⟩
  have h2 := hw z hz
  rw [hk ⟨z, hz⟩, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
  exact (le_mul_of_one_le_left (norm_nonneg _) h2).trans h1

theorem cont (h : Rep J w φ) (hw : ∀ z > 0, 1 ≤ w z) (hwc : ContinuousOn w (Ioi 0)) :
    ∀ᵐ k : ℝ, ContinuousOn (φ k) (Ioi 0) := by
  filter_upwards [h] with k hk
  have h1 : ContinuousOn (fun z : ℝ => (w z : ℂ)⁻¹) (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn hwc).inv₀ fun z hz => by
      rw [Function.comp_apply, Complex.ofReal_ne_zero]; linarith [hw z hz]
  rw [continuousOn_iff_continuous_domRestrict] at h1 ⊢
  refine (h1.mul (J k).continuous).congr fun z => ?_
  have : (w z : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hw z z.2] : w z ≠ 0)
  change (w z : ℂ)⁻¹ * J k z = φ k z
  rw [hk z, inv_mul_cancel_left₀ this]

theorem integrable (h : Rep J w φ) (hw : ∀ z > 0, 1 ≤ w z) (z : ℝ) (hz : z > 0) :
    Integrable (fun k => φ k z) (volume : Measure ℝ) :=
  (norm_int J).mono' (h.aesm hw z hz) (by filter_upwards [h.bound hw] with k hk using hk z hz)

theorem osc_cont (h : Rep J w φ) (hw : ∀ z > 0, 1 ≤ w z) (hwc : ContinuousOn w (Ioi 0)) :
    ContinuousOn (osc φ) upper :=
  osc_continuousOn (norm_int J) (h.aesm hw) (h.bound hw) (h.cont hw hwc)

theorem lam_eq (h : Rep J w φ) (s : Plane) (hs : s ∈ upper) :
    lam J s = (w s.2 : ℂ) * osc φ s := by
  have hs' : 0 < s.2 := hs
  rw [lam, dite_eq_left hs', osc, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h] with k hk
  rw [hk ⟨s.2, hs'⟩]; ring
end Rep

theorem lam_real (J : AA) (hJ : IsHerm J) (s : Plane) : (starRingEnd ℂ) (lam J s) = lam J s := by
  by_cases hs : 0 < s.2
  · rw [lam, dite_eq_left hs, ← integral_conj,
      ← integral_neg_eq_self (fun k : ℝ => Complex.exp (Complex.I * k * s.1) * (J k) ⟨s.2, hs⟩)]
    refine integral_congr_ae ?_
    filter_upwards [hJ] with k hk
    rw [hk, map_mul, ← Complex.exp_conj]
    simp
  · rw [lam, dite_eq_right hs, map_zero]

theorem Rep.re_eq {J : AA} {w : ℝ → ℝ} {φ : ℝ → ℝ → ℂ} (h : Rep J w φ) (hJ : IsHerm J)
    (s : Plane) (hs : s ∈ upper) : ((w s.2 * (osc φ s).re : ℝ) : ℂ) = lam J s := by
  rw [← Complex.re_ofReal_mul, ← h.lam_eq s hs]
  exact Complex.conj_eq_iff_re.1 (lam_real J hJ s)

/-! ### The jets of `sol` -/

section jets
variable {C : ℝ} {M : EE →L[ℂ] EE} {P Q W : ℝ → EE →L[ℂ] EE} (h : Fam C M P Q W) (G : AA)

/-- The solution at frequency `k`. -/
def aa (G : AA) (k z : ℝ) : ℂ := Ode.sol |k| (src (G k)) z
def az (G : AA) (k z : ℝ) : ℂ := Ode.dsol |k| (src (G k)) z
def azz (G : AA) (k z : ℝ) : ℂ := Ode.ddsol |k| (src (G k)) z
def ay (G : AA) (k z : ℝ) : ℂ := Complex.I * k * aa G k z
def ayy (G : AA) (k z : ℝ) : ℂ := Complex.I * k * ay G k z
def ayz (G : AA) (k z : ℝ) : ℂ := Complex.I * k * az G k z

theorem val_smul (c : ℂ) (g : EE) (z : HL) : (c • g) z = c * g z := rfl

include h

theorem rep_y : Rep (h.good_y.op G) (fun _ => 1) (ay G) := by
  filter_upwards [h.good_y.op_coe G, ae_ne_zero] with k hk h0 z
  rw [hk, sm_apply, val_smul, ContinuousLinearMap.comp_apply, h.M_apply,
    (h.ops _ (abs_pos.2 h0)).P_apply, mul_div_cancel_left₀ _ (one_add_ne z), Complex.ofReal_one,
    one_mul]
  rfl

theorem rep_z : Rep (h.good_z.op G) (fun _ => 1) (az G) := by
  filter_upwards [h.good_z.op_coe G, ae_ne_zero] with k hk h0 z
  rw [hk, ContinuousLinearMap.comp_apply, h.M_apply,
    (h.ops _ (abs_pos.2 h0)).Q_apply, mul_div_cancel_left₀ _ (one_add_ne z), Complex.ofReal_one,
    one_mul]
  rfl

theorem rep_yy : Rep (h.good_yy.op G) (fun z => 1 + z) (ayy G) := by
  filter_upwards [h.good_yy.op_coe G, ae_ne_zero] with k hk h0 z
  rw [hk, sm_apply, val_smul, (h.ops _ (abs_pos.2 h0)).P_apply, ayy, ay, aa]
  linear_combination (-(k : ℂ) ^ 2 * ((1 + z : ℝ) : ℂ) * Ode.sol |k| (src (G k)) z) * Complex.I_sq

theorem rep_yz : Rep (h.good_yz.op G) (fun z => 1 + z) (ayz G) := by
  filter_upwards [h.good_yz.op_coe G, ae_ne_zero] with k hk h0 z
  rw [hk, sm_apply, val_smul, (h.ops _ (abs_pos.2 h0)).Q_apply, ayz, az]
  ring

theorem rep_w : Rep (h.good_w.op G) (fun z => (1 + z) / z) (az G) := by
  filter_upwards [h.good_w.op_coe G, ae_ne_zero] with k hk h0 z
  rw [hk, (h.ops _ (abs_pos.2 h0)).W_apply, az, Complex.ofReal_div]
  ring

theorem rep_zz : Rep (h.good_zz.op G) (fun z => 1 + z) (azz G) := by
  filter_upwards [h.good_zz.op_coe G, ae_ne_zero] with k hk h0 z
  rw [hk, ab_apply]
  change G k z - (sm (-(k : ℂ) ^ 2) (P |k|)) (G k) z + 2 * (W |k|) (G k) z = _
  rw [sm_apply, val_smul, (h.ops _ (abs_pos.2 h0)).P_apply, (h.ops _ (abs_pos.2 h0)).W_apply,
    azz, Ode.ddsol, src_pos _ z.2]
  have h1 : ((|k| : ℝ) : ℂ) ^ 2 = (k : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  rw [h1, mul_add, mul_add, mul_div_cancel₀ _ (one_add_ne z)]
  ring

theorem aa_aesm (z : ℝ) (hz : z > 0) :
    AEStronglyMeasurable (fun k => aa G k z) (volume : Measure ℝ) := by
  have h1 := aesm_apply (aesm_of_continuousAt_ne (Fam.cont_abs h.contP)) (Lp.aestronglyMeasurable G)
  refine ((eval_aesm h1 ⟨z, hz⟩).const_mul (((1 + z : ℝ) : ℂ)⁻¹)).congr ?_
  filter_upwards [ae_ne_zero] with k h0
  rw [(h.ops _ (abs_pos.2 h0)).P_apply]
  exact inv_mul_cancel_left₀ (one_add_ne ⟨z, hz⟩) _

end jets

theorem aa_bound {C : ℝ} (G : AA) (hs : ∀ κ > 0, ∀ (g : EE), ∀ z > 0,
      ‖Ode.sol κ (src g) z‖ ≤ C * ‖g‖ * z) (z : ℝ) (hz : z > 0) :
    ∀ᵐ k : ℝ, ‖aa G k z‖ ≤ C * ‖G k‖ * z := by
  filter_upwards [ae_ne_zero] with k h0 using hs _ (abs_pos.2 h0) _ z hz

theorem deriv_aa (hD : Ode.Deriv) (G : AA) : ∀ᵐ k : ℝ, ∀ z > 0,
    HasDerivAt (aa G k) (az G k z) z ∧ HasDerivAt (az G k) (azz G k z) z := by
  filter_upwards [ae_ne_zero] with k h0 z hz
  exact hD _ (abs_pos.2 h0) _ _ (src_cont (G k)) (src_bound (G k)) z hz

end LinS

open LinS in
/-- **Linear solver on the Wiener space.** -/
theorem linSolver (hD : Ode.Deriv) (hB : Ode.Bounds) (hR : Ode.Resolvent) (hL : Ode.Linear) :
    LinSolver := by
  obtain ⟨C, M, P, Q, W, h, hs⟩ := exists_fam hD hB hR hL
  refine ⟨C, h.good_y.op, h.good_z.op, h.good_yy.op, h.good_yz.op, h.good_zz.op, h.good_w.op,
    ?_, ?_⟩
  · intro J hJ G hG
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.good_y.op_herm G hG
    · exact h.good_z.op_herm G hG
    · exact h.good_yy.op_herm G hG
    · exact h.good_yz.op_herm G hG
    · exact h.good_zz.op_herm G hG
    · exact h.good_w.op_herm G hG
  intro G hG
  have w1 : ∀ z > (0 : ℝ), (1 : ℝ) ≤ (fun _ => 1) z := fun _ _ => le_rfl
  have w2 : ∀ z > (0 : ℝ), 1 ≤ (fun z : ℝ => 1 + z) z := fun z hz => by dsimp only; linarith
  have c1 : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := continuousOn_const
  have c2 : ContinuousOn (fun z : ℝ => 1 + z) (Ioi 0) := by fun_prop
  have ry := rep_y h G
  have rz := rep_z h G
  have ryy := rep_yy h G
  have ryz := rep_yz h G
  have rzz := rep_zz h G
  have rw' := rep_w h G
  have hd := deriv_aa hD G
  have hai : ∀ z > 0, Integrable (fun k => aa G k z) volume := fun z hz =>
    (((norm_int G).const_mul C).mul_const z).mono' (aa_aesm h G z hz) (aa_bound G hs z hz)
  -- first derivatives of `osc a`
  have d1 := partials_re (u := osc (aa G)) (uy := osc (ay G)) (uz := osc (az G))
    (osc_hasDerivAt_y (norm_int _) hai (Eventually.of_forall fun k z _ => rfl) (ry.aesm w1)
      (ry.bound w1))
    (osc_hasDerivAt_z (norm_int _) (aa_aesm h G) hai (rz.aesm w1) (rz.bound w1)
      (hd.mono fun k hk z hz => (hk z hz).1))
  -- derivatives of `osc ay`
  have d2 := partials_re (u := osc (ay G)) (uy := osc (ayy G)) (uz := osc (ayz G))
    (osc_hasDerivAt_y (norm_int _) (ry.integrable w1) (Eventually.of_forall fun k z _ => rfl)
      (ryy.aesm w2) (ryy.bound w2))
    (osc_hasDerivAt_z (norm_int _) (ry.aesm w1) (ry.integrable w1) (ryz.aesm w2) (ryz.bound w2)
      (hd.mono fun k hk z hz => (hk z hz).1.const_mul (Complex.I * k)))
  -- derivatives of `osc az`
  have d3 := partials_re (u := osc (az G)) (uy := osc (ayz G)) (uz := osc (azz G))
    (osc_hasDerivAt_y (norm_int _) (rz.integrable w1) (Eventually.of_forall fun k z _ => rfl)
      (ryz.aesm w2) (ryz.bound w2))
    (osc_hasDerivAt_z (norm_int _) (rz.aesm w1) (rz.integrable w1) (rzz.aesm w2) (rzz.bound w2)
      (hd.mono fun k hk z hz => (hk z hz).2))
  have re_cont : ∀ {u : Plane → ℂ}, ContinuousOn u upper → ContinuousOn (fun s => (u s).re) upper :=
    fun hu => Complex.continuous_re.comp_continuousOn hu
  obtain ⟨smooth, hp⟩ := c2_of_partials d1 d2 d3 (re_cont (ry.osc_cont w1 c1))
    (re_cont (rz.osc_cont w1 c1)) (re_cont (ryy.osc_cont w2 c2)) (re_cont (ryz.osc_cont w2 c2))
    (re_cont (ryz.osc_cont w2 c2)) (re_cont (rzz.osc_cont w2 c2))
  refine ⟨fun s => (osc (aa G) s).re, ⟨smooth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.src_rel G⟩, ?_⟩
  · intro s hs
    rw [(hp s hs).1, ← ry.re_eq (h.good_y.op_herm G hG) s hs, one_mul]
  · intro s hs
    rw [(hp s hs).2.1, ← rz.re_eq (h.good_z.op_herm G hG) s hs, one_mul]
  · intro s hs
    rw [(hp s hs).2.2.1]; exact ryy.re_eq (h.good_yy.op_herm G hG) s hs
  · intro s hs
    rw [(hp s hs).2.2.2.1]; exact ryz.re_eq (h.good_yz.op_herm G hG) s hs
  · intro s hs
    rw [(hp s hs).2.2.2.2.1]; exact ryz.re_eq (h.good_yz.op_herm G hG) s hs
  · intro s hs
    rw [(hp s hs).2.2.2.2.2]; exact rzz.re_eq (h.good_zz.op_herm G hG) s hs
  · intro s hs
    rw [(hp s hs).2.1, ← rw'.re_eq (h.good_w.op_herm G hG) s hs]
    congr 1; ring
  · intro s hs'
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_osc_le (((norm_int G).const_mul C).mul_const s.2) (aa_bound G hs s.2 hs')).trans ?_
    rw [integral_mul_const, integral_const_mul, ← L1.norm_eq_integral_norm]

end CleanHRT
