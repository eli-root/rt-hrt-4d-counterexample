import CleanExist.LinSolverLp
import CleanExist.LinSolverOps

/-!
# The six jet operators on `AA = L¹(ℝ; C_b((0,∞)))`

Each is a multiplier `k ↦ S k`, uniformly bounded, norm-continuous for `k ≠ 0`, and compatible
with complex conjugation.
-/

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

noncomputable section
namespace CleanHRT.LinS

section general
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Scalar times operator. Named, so that on `EE` the instances are found once and for all. -/
def sm (c : ℂ) (A : X →L[ℂ] X) : X →L[ℂ] X := c • A

/-- `1 - A + 2 B`. -/
def ab (A B : X →L[ℂ] X) : X →L[ℂ] X := ContinuousLinearMap.id ℂ X - A + (2 : ℂ) • B

theorem sm_apply (c : ℂ) (A : X →L[ℂ] X) (g : X) : sm c A g = c • A g := rfl

theorem ab_apply (A B : X →L[ℂ] X) (g : X) : ab A B g = g - A g + (2 : ℂ) • B g := rfl

theorem cont_ab {A B : ℝ → X →L[ℂ] X} {k : ℝ} (hA : ContinuousAt A k)
    (hB : ContinuousAt B k) : ContinuousAt (fun k => ab (A k) (B k)) k :=
  (continuousAt_const.sub hA).add (hB.const_smul (2 : ℂ))

theorem norm_ab (A B : X →L[ℂ] X) {C : ℝ} (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) :
    ‖ab A B‖ ≤ 1 + 3 * C := by
  have h1 : ‖(2 : ℂ) • B‖ ≤ 2 * C := by
    rw [norm_smul, Complex.norm_ofNat]; linarith
  have h2 := norm_add_le (ContinuousLinearMap.id ℂ X - A) ((2 : ℂ) • B)
  have h3 := norm_sub_le (ContinuousLinearMap.id ℂ X) A
  have h4 := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := X)
  unfold ab
  linarith

theorem norm_Ik (k : ℝ) (A : X →L[ℂ] X) : ‖sm (Complex.I * k) A‖ = |k| * ‖A‖ := by
  rw [sm, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem norm_kk (k : ℝ) (A : X →L[ℂ] X) : ‖sm (-(k : ℂ) ^ 2) A‖ = |k| ^ 2 * ‖A‖ := by
  rw [sm, norm_smul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]

theorem cont_Ik {R : ℝ → X →L[ℂ] X} {k : ℝ} (hR : ContinuousAt R k) :
    ContinuousAt (fun k : ℝ => sm (Complex.I * k) (R k)) k := by
  have hc : Continuous fun k : ℝ => (Complex.I * k : ℂ) := by fun_prop
  have := hc.continuousAt (x := k) |>.smul hR
  exact this

theorem cont_kk {R : ℝ → X →L[ℂ] X} {k : ℝ} (hR : ContinuousAt R k) :
    ContinuousAt (fun k : ℝ => sm (-(k : ℂ) ^ 2) (R k)) k := by
  have hc : Continuous fun k : ℝ => (-(k : ℂ) ^ 2 : ℂ) := by fun_prop
  have := hc.continuousAt (x := k) |>.smul hR
  exact this

theorem cont_comp (M : X →L[ℂ] X) {R : ℝ → X →L[ℂ] X} {k : ℝ} (hR : ContinuousAt R k) :
    ContinuousAt (fun k : ℝ => M.comp (R k)) k := continuousAt_const.clm_comp hR
end general

theorem star_Ik (k : ℝ) (g : EE) :
    (Complex.I * ((-k : ℝ) : ℂ)) • star g = star ((Complex.I * k) • g) :=
  BoundedContinuousFunction.ext fun z => by
    change Complex.I * ((-k : ℝ) : ℂ) * (starRingEnd ℂ) (g z) =
      (starRingEnd ℂ) (Complex.I * k * g z)
    simp

theorem star_kk (k : ℝ) (g : EE) :
    (-(((-k : ℝ) : ℂ)) ^ 2) • star g = star ((-(k : ℂ) ^ 2) • g) :=
  BoundedContinuousFunction.ext fun z => by
    change -(((-k : ℝ) : ℂ)) ^ 2 * (starRingEnd ℂ) (g z) = (starRingEnd ℂ) (-(k : ℂ) ^ 2 * g z)
    simp

theorem star_smul_EE (c : ℂ) (g : EE) : star (c • g) = (starRingEnd ℂ) c • star g :=
  BoundedContinuousFunction.ext fun z => by
    change (starRingEnd ℂ) (c * g z) = (starRingEnd ℂ) c * (starRingEnd ℂ) (g z)
    exact map_mul _ _ _

/-- The one-frequency operators for all `κ > 0` with everything we need about them. -/
structure Fam (C : ℝ) (M : EE →L[ℂ] EE) (P Q W : ℝ → EE →L[ℂ] EE) : Prop where
  C_pos : 0 < C
  M_apply : ∀ g (z : HL), M g z = g z / (1 + z : ℝ)
  ops : ∀ κ > 0, OpsAt C κ (P κ) (Q κ) (W κ)
  P0 : P 0 = 0
  Q0 : Q 0 = 0
  W0 : W 0 = 0
  MP : ∀ κ > 0, κ * ‖M.comp (P κ)‖ ≤ C
  MQ : ∀ κ > 0, ‖M.comp (Q κ)‖ ≤ C
  contP : ∀ κ > 0, ContinuousAt P κ
  contQ : ∀ κ > 0, ContinuousAt Q κ
  contW : ∀ κ > 0, ContinuousAt W κ

theorem exists_fam (hD : Ode.Deriv) (hB : Ode.Bounds) (hR : Ode.Resolvent) (hL : Ode.Linear) :
    ∃ C M P Q W, Fam C M P Q W ∧ ∀ κ > 0, ∀ (g : EE), ∀ z > 0,
      ‖Ode.sol κ (src g) z‖ ≤ C * ‖g‖ * z := by
  obtain ⟨C, hC, hB⟩ := hB
  obtain ⟨M, -, hM⟩ := exists_M
  have h := fun κ (hκ : 0 < κ) => exists_ops hD hL hC hB hκ
  choose! P₀ Q₀ W₀ h₀ using h
  let P : ℝ → EE →L[ℂ] EE := fun κ => if 0 < κ then P₀ κ else 0
  let Q : ℝ → EE →L[ℂ] EE := fun κ => if 0 < κ then Q₀ κ else 0
  let W : ℝ → EE →L[ℂ] EE := fun κ => if 0 < κ then W₀ κ else 0
  have hO : ∀ κ > 0, OpsAt C κ (P κ) (Q κ) (W κ) := fun κ hκ => by
    have : 0 < κ := hκ
    simp only [P, Q, W, this, ite_true]; exact h₀ κ hκ
  have hres := fun κ (hκ : κ > 0) l (hl : l > 0) => (hO κ hκ).resolvent hR hκ hl (hO l hl)
  refine ⟨C, M, P, Q, W, ⟨hC, hM, hO, by simp [P], by simp [Q], by simp [W], ?_, ?_, ?_, ?_, ?_⟩,
    fun κ hκ g z hz => (hB κ hκ _ _ (src_cont g) (src_bound g) z hz).1⟩
  · intro κ hκ
    rw [← le_div_iff₀' hκ]
    refine opNorm_le _ _ (by positivity) fun g z => ?_
    have h1 := (hB κ hκ _ _ (src_cont g) (src_bound g) z z.2).2.1
    rw [ContinuousLinearMap.comp_apply, hM, (hO κ hκ).P_apply, mul_div_cancel_left₀ _ (one_add_ne z),
      div_mul_eq_mul_div, le_div_iff₀' hκ]
    exact h1
  · intro κ hκ
    refine opNorm_le _ _ hC.le fun g z => ?_
    have h1 := (hB κ hκ _ _ (src_cont g) (src_bound g) z z.2).2.2.2.1
    rw [ContinuousLinearMap.comp_apply, hM, (hO κ hκ).Q_apply, mul_div_cancel_left₀ _ (one_add_ne z)]
    exact h1
  · exact fun l hl => continuousAt_of_resolvent (b := fun κ => C / κ ^ 2)
      (fun κ hκ => continuousAt_const.div (by fun_prop) (by positivity))
      (fun κ hκ => (hO κ hκ).P_norm) (fun κ hκ l hl => (hres κ hκ l hl).1) hl
  · exact fun l hl => continuousAt_of_resolvent (b := fun κ => C / κ)
      (fun κ hκ => continuousAt_const.div (by fun_prop) (ne_of_gt hκ))
      (fun κ hκ => (hO κ hκ).Q_norm) (fun κ hκ l hl => (hres κ hκ l hl).2.1) hl
  · exact fun l hl => continuousAt_of_resolvent (b := fun _ => C)
      (fun κ hκ => continuousAt_const)
      (fun κ hκ => (hO κ hκ).W_norm) (fun κ hκ l hl => (hres κ hκ l hl).2.2) hl

/-- A multiplier that is admissible. -/
structure Good (K : ℝ) (S : ℝ → EE →L[ℂ] EE) : Prop where
  cont : ∀ k, k ≠ 0 → ContinuousAt S k
  bd : ∀ k, ‖S k‖ ≤ K
  symm : ∀ k g, S (-k) (star g) = star (S k g)

theorem isHerm_iff (a : AA) : IsHerm a ↔ ∀ᵐ k : ℝ, a (-k) = star (a k) :=
  by
  refine eventually_congr (Eventually.of_forall fun k => ?_)
  constructor
  · exact fun h => BoundedContinuousFunction.ext fun z => h z
  · intro h z; rw [h]; rfl

theorem ae_neg {p : ℝ → Prop} (h : ∀ᵐ k : ℝ, p k) : ∀ᵐ k : ℝ, p (-k) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h

theorem ae_ne_zero : ∀ᵐ k : ℝ, k ≠ 0 := by simp [ae_iff]

namespace Good
variable {K : ℝ} {S : ℝ → EE →L[ℂ] EE}

/-- The operator on `AA`. -/
def op (h : Good K S) : AA →L[ℂ] AA := mult S (aesm_of_continuousAt_ne h.cont) K h.bd

theorem op_coe (h : Good K S) (G : AA) : ∀ᵐ k : ℝ, (h.op G) k = S k (G k) :=
  mult_coe S _ K h.bd G

theorem op_herm (h : Good K S) (G : AA) (hG : IsHerm G) : IsHerm (h.op G) := by
  rw [isHerm_iff] at *
  filter_upwards [hG, h.op_coe G, ae_neg (h.op_coe G)] with k h1 h2 h3
  rw [h3, h2, h1, h.symm]
end Good

namespace Fam
variable {C : ℝ} {M : EE →L[ℂ] EE} {P Q W : ℝ → EE →L[ℂ] EE} (h : Fam C M P Q W)

theorem cont_abs {R : ℝ → EE →L[ℂ] EE} (hR : ∀ κ > 0, ContinuousAt R κ) (k : ℝ) (hk : k ≠ 0) :
    ContinuousAt (fun k => R |k|) k :=
  ContinuousAt.comp (f := fun k : ℝ => |k|) (g := R) (hR _ (abs_pos.2 hk)) (by fun_prop)

include h

theorem M_star (g : EE) : M (star g) = star (M g) := by
  refine BoundedContinuousFunction.ext fun z => ?_
  rw [BoundedContinuousFunction.star_apply, h.M_apply, h.M_apply,
    BoundedContinuousFunction.star_apply]
  simp only [RCLike.star_def, map_div₀, Complex.conj_ofReal]

theorem ops_star (k : ℝ) (g : EE) : P |k| (star g) = star (P |k| g) ∧
    Q |k| (star g) = star (Q |k| g) ∧ W |k| (star g) = star (W |k| g) := by
  rcases (abs_nonneg k).eq_or_lt with h0 | h0
  · rw [← h0, h.P0, h.Q0, h.W0]; simp
  · exact (h.ops _ h0).star_comm g

theorem norm_y (k : ℝ) : ‖sm (Complex.I * k) (M.comp (P |k|))‖ ≤ 1 + 3 * C := by
  have hC := h.C_pos
  rw [norm_Ik]
  rcases (abs_nonneg k).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  · linarith [h.MP _ h0]

theorem symm_y (k : ℝ) (g : EE) : (sm (Complex.I * ((-k : ℝ) : ℂ)) (M.comp (P |(-k)|))) (star g) =
    star ((sm (Complex.I * k) (M.comp (P |k|))) g) := by
  rw [sm_apply, sm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, abs_neg, (h.ops_star k _).1, h.M_star, star_Ik]

theorem good_y : Good (1 + 3 * C) fun k => sm (Complex.I * k) (M.comp (P |k|)) :=
  ⟨fun k hk => cont_Ik (cont_comp M (cont_abs h.contP k hk)), h.norm_y, h.symm_y⟩

theorem norm_z (k : ℝ) : ‖M.comp (Q |k|)‖ ≤ 1 + 3 * C := by
  have hC := h.C_pos
  rcases (abs_nonneg k).eq_or_lt with h0 | h0
  · rw [← h0, h.Q0, ContinuousLinearMap.comp_zero, norm_zero]; positivity
  · linarith [h.MQ _ h0]

theorem symm_z (k : ℝ) (g : EE) : (M.comp (Q |(-k)|)) (star g) = star ((M.comp (Q |k|)) g) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, abs_neg,
    (h.ops_star k _).2.1, h.M_star]

theorem good_z : Good (1 + 3 * C) fun k => M.comp (Q |k|) :=
  ⟨fun k hk => cont_comp M (cont_abs h.contQ k hk), h.norm_z, h.symm_z⟩

theorem norm_yy (k : ℝ) : ‖sm (-(k : ℂ) ^ 2) (P |k|)‖ ≤ C := by
  rw [norm_kk]
  rcases (abs_nonneg k).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero, zero_mul]; exact h.C_pos.le
  · have := (h.ops _ h0).P_norm
    rwa [le_div_iff₀' (by positivity)] at this

theorem norm_w (k : ℝ) : ‖W |k|‖ ≤ C := by
  rcases (abs_nonneg k).eq_or_lt with h0 | h0
  · rw [← h0, h.W0, norm_zero]; exact h.C_pos.le
  · exact (h.ops _ h0).W_norm

theorem symm_yy (k : ℝ) (g : EE) : (sm (-(((-k : ℝ) : ℂ)) ^ 2) (P |(-k)|)) (star g) =
    star ((sm (-(k : ℂ) ^ 2) (P |k|)) g) := by
  rw [sm_apply, sm_apply, abs_neg, (h.ops_star k _).1, star_kk]

theorem good_yy : Good (1 + 3 * C) fun k => sm (-(k : ℂ) ^ 2) (P |k|) :=
  ⟨fun k hk => cont_kk (cont_abs h.contP k hk),
    fun k => (h.norm_yy k).trans (by linarith [h.C_pos]), h.symm_yy⟩

theorem norm_yz (k : ℝ) : ‖sm (Complex.I * k) (Q |k|)‖ ≤ C := by
  rw [norm_Ik]
  rcases (abs_nonneg k).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact h.C_pos.le
  · have := (h.ops _ h0).Q_norm
    rwa [le_div_iff₀' h0] at this

theorem symm_yz (k : ℝ) (g : EE) : (sm (Complex.I * ((-k : ℝ) : ℂ)) (Q |(-k)|)) (star g) =
    star ((sm (Complex.I * k) (Q |k|)) g) := by
  rw [sm_apply, sm_apply, abs_neg, (h.ops_star k _).2.1, star_Ik]

theorem good_yz : Good (1 + 3 * C) fun k => sm (Complex.I * k) (Q |k|) :=
  ⟨fun k hk => cont_Ik (cont_abs h.contQ k hk),
    fun k => (h.norm_yz k).trans (by linarith [h.C_pos]), h.symm_yz⟩

theorem symm_w (k : ℝ) (g : EE) : (W |(-k)|) (star g) = star ((W |k|) g) := by
  rw [abs_neg, (h.ops_star k _).2.2]

theorem good_w : Good (1 + 3 * C) fun k => W |k| :=
  ⟨fun k hk => cont_abs h.contW k hk,
    fun k => (h.norm_w k).trans (by linarith [h.C_pos]), h.symm_w⟩

theorem symm_zz (k : ℝ) (g : EE) :
    (ab (sm (-(((-k : ℝ) : ℂ)) ^ 2) (P |(-k)|)) (W |(-k)|)) (star g) =
    star ((ab (sm (-(k : ℂ) ^ 2) (P |k|)) (W |k|)) g) := by
  rw [ab_apply, ab_apply, h.symm_yy, h.symm_w, star_add, star_sub, star_smul_EE,
    map_ofNat]

theorem good_zz : Good (1 + 3 * C) fun k =>
    ab (sm (-(k : ℂ) ^ 2) (P |k|)) (W |k|) :=
  ⟨fun k hk => cont_ab (h.good_yy.cont k hk) (h.good_w.cont k hk),
    fun k => norm_ab _ _ (h.norm_yy k) (h.norm_w k), h.symm_zz⟩

/-- The source relation `jyy + jzz - 2 jw = G`. -/
theorem src_rel (G : AA) : h.good_yy.op G + h.good_zz.op G - (2 : ℂ) • h.good_w.op G = G := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (h.good_yy.op G + h.good_zz.op G) ((2 : ℂ) • h.good_w.op G),
    Lp.coeFn_add (h.good_yy.op G) (h.good_zz.op G), Lp.coeFn_smul (2 : ℂ) (h.good_w.op G),
    h.good_yy.op_coe G, h.good_zz.op_coe G, h.good_w.op_coe G] with k h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6]
  rw [ab_apply]
  abel

end Fam

end CleanHRT.LinS
