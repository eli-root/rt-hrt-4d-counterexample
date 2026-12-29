import CleanSecond.Iface
import CleanExist.Areas

/-! Piece C, part A: the map `Ψ(s) = s + ψ(s)` of the light rays, and pointwise bounds on it. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace Ray

lemma opn {A : Plane →L[ℝ] ℝ} {c : ℝ} (h0 : |A (pbasis 0)| ≤ c) (h1 : |A (pbasis 1)| ≤ c) :
    ‖A‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans h0
  refine A.opNorm_le_bound (by positivity) fun w => ?_
  have e : A w = w.1 * A (pbasis 0) + w.2 * A (pbasis 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1; ext <;> simp [pbasis]
  have a1 : |w.1| ≤ ‖w‖ := norm_fst_le w
  have a2 : |w.2| ≤ ‖w‖ := norm_snd_le w
  rw [e, Real.norm_eq_abs]
  calc |w.1 * A (pbasis 0) + w.2 * A (pbasis 1)|
      ≤ |w.1| * |A (pbasis 0)| + |w.2| * |A (pbasis 1)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖w‖ * c + ‖w‖ * c := by gcongr
    _ = 2 * c * ‖w‖ := by ring

lemma norm_pbasis (i : Fin 2) : ‖pbasis i‖ = 1 := by fin_cases i <;> simp [pbasis, Prod.norm_def]

lemma pd_le {f : Plane → ℝ} {s : Plane} (i : Fin 2) : |pd i f s| ≤ ‖fderiv ℝ f s‖ := by
  have := (fderiv ℝ f s).le_opNorm (pbasis i)
  rwa [norm_pbasis, mul_one] at this

/-- The gradient as a vector. -/
def gr (Q : Plane → ℝ) (s : Plane) : Plane := (pd 0 Q s, pd 1 Q s)

lemma gr_cd {Q : Plane → ℝ} (hQ : ContDiff ℝ 2 Q) : ContDiff ℝ 1 (gr Q) := by
  have h : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (by norm_num)
  exact (h.clm_apply contDiff_const).prodMk (h.clm_apply contDiff_const)

/-- What the light-ray graph needs to know. `P = Φ_A`, `Q = Φ_C`, `T = P / (1 - h² P Q_z / (2 z))`. -/
structure Hyp (P Q T : Plane → ℝ) (h K : ℝ) : Prop where
  h0 : 0 < h
  K1 : 1 ≤ K
  hK : h ^ 2 * K ^ 6 ≤ 1 / 100
  P2 : ContDiff ℝ 2 P
  Q2 : ContDiff ℝ 2 Q
  T1 : ∀ s ∈ upper, ContDiffAt ℝ 1 T s
  dP : ∀ s ∈ upper, ‖fderiv ℝ P s‖ ≤ K
  dQ : ∀ s ∈ upper, ‖fderiv ℝ Q s‖ ≤ K
  lP : ∀ s ∈ upper, ∀ t ∈ upper, ‖fderiv ℝ P t - fderiv ℝ P s‖ ≤ K * ‖t - s‖
  lQ : ∀ s ∈ upper, ∀ t ∈ upper, ‖fderiv ℝ Q t - fderiv ℝ Q s‖ ≤ K * ‖t - s‖
  cases : ∀ s ∈ upper,
    (rho s ≤ K ∧ |T s| ≤ K * s.2 ^ 3 ∧ ‖fderiv ℝ T s‖ ≤ K * s.2 ^ 2 ∧ ‖gr Q s‖ ≤ K ∧
      ‖fderiv ℝ (gr Q) s‖ ≤ K ∧ |T s - P s| ≤ K * h ^ 2 * s.2 ^ 3 ∧
      ‖fderiv ℝ T s - fderiv ℝ P s‖ ≤ K * h ^ 2 * s.2 ^ 2) ∨
    (|T s| ≤ K ∧ ‖fderiv ℝ T s‖ ≤ K ∧ ‖gr Q s‖ ≤ K * (s.2 ^ 2 / rho s ^ 3) ∧
      ‖fderiv ℝ (gr Q) s‖ ≤ K * (s.2 / rho s ^ 2) ∧ |T s - P s| ≤ K * h ^ 2 * (s.2 / rho s ^ 3) ∧
      ‖fderiv ℝ T s - fderiv ℝ P s‖ ≤ K * h ^ 2 * (1 / rho s))

/-- The displacement `ψ` in the `(y, z)` plane. -/
def psi (Q T : Plane → ℝ) (h : ℝ) (s : Plane) : Plane := (h ^ 2 / 2 * T s) • gr Q s
def Psi (Q T : Plane → ℝ) (h : ℝ) (s : Plane) : Plane := s + psi Q T h s
/-- `u` and `v` at the point that leaves from `s`. -/
def NN (Q T : Plane → ℝ) (s : Plane) : ℝ := T s * (((gr Q s).1 ^ 2 + (gr Q s).2 ^ 2) / 4)
def uu (Q T : Plane → ℝ) (h : ℝ) (s : Plane) : ℝ := -h * Q s - h ^ 3 * NN Q T s
def vv (T : Plane → ℝ) (h : ℝ) (s : Plane) : ℝ := -h * T s

variable {P Q T : Plane → ℝ} {h K : ℝ}

/-- Bounds for the product `T • G`. -/
lemma psi_bound {s : Plane} (hT : DifferentiableAt ℝ T s) (hG : DifferentiableAt ℝ (gr Q) s)
    {t0 t1 g0 g1 : ℝ} (a0 : |T s| ≤ t0) (a1 : ‖fderiv ℝ T s‖ ≤ t1) (b0 : ‖gr Q s‖ ≤ g0)
    (b1 : ‖fderiv ℝ (gr Q) s‖ ≤ g1) :
    DifferentiableAt ℝ (psi Q T h) s ∧ ‖psi Q T h s‖ ≤ h ^ 2 / 2 * (t0 * g0) ∧
    ‖fderiv ℝ (psi Q T h) s‖ ≤ h ^ 2 / 2 * (t0 * g1 + t1 * g0) := by
  have hc : HasFDerivAt (fun s => h ^ 2 / 2 * T s) ((h ^ 2 / 2) • fderiv ℝ T s) s :=
    hT.hasFDerivAt.const_mul _
  have H := hc.smul hG.hasFDerivAt
  have p0 : 0 ≤ t0 := (abs_nonneg _).trans a0
  have p1 : 0 ≤ t1 := (norm_nonneg _).trans a1
  have hh : 0 ≤ h ^ 2 / 2 := by positivity
  refine ⟨H.differentiableAt, ?_, ?_⟩
  · rw [psi, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh, mul_assoc]
    gcongr
  · have e : fderiv ℝ (psi Q T h) s = _ := H.fderiv
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh, mul_assoc]
      gcongr
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh,
        mul_assoc]
      gcongr

lemma NN_bound {s : Plane} (hT : DifferentiableAt ℝ T s) (hG : DifferentiableAt ℝ (gr Q) s)
    {t0 t1 g0 g1 : ℝ} (a0 : |T s| ≤ t0) (a1 : ‖fderiv ℝ T s‖ ≤ t1) (b0 : ‖gr Q s‖ ≤ g0)
    (b1 : ‖fderiv ℝ (gr Q) s‖ ≤ g1) :
    DifferentiableAt ℝ (NN Q T) s ∧ |NN Q T s| ≤ t0 * g0 ^ 2 / 2 ∧
    ‖fderiv ℝ (NN Q T) s‖ ≤ t0 * g0 * g1 + t1 * g0 ^ 2 / 2 := by
  have p0 : 0 ≤ t0 := (abs_nonneg _).trans a0
  have p1 : 0 ≤ t1 := (norm_nonneg _).trans a1
  have q0 : 0 ≤ g0 := (norm_nonneg _).trans b0
  have q1 : 0 ≤ g1 := (norm_nonneg _).trans b1
  have c1 : |(gr Q s).1| ≤ g0 := (norm_fst_le (gr Q s)).trans b0
  have c2 : |(gr Q s).2| ≤ g0 := (norm_snd_le (gr Q s)).trans b0
  have s1 : (gr Q s).1 ^ 2 ≤ g0 ^ 2 := sq_le_sq' (abs_le.1 c1).1 (abs_le.1 c1).2
  have s2 : (gr Q s).2 ^ 2 ≤ g0 ^ 2 := sq_le_sq' (abs_le.1 c2).1 (abs_le.1 c2).2
  have h1 : HasFDerivAt (fun s => (gr Q s).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (gr Q) s)) s :=
    hG.hasFDerivAt.fst
  have h2 : HasFDerivAt (fun s => (gr Q s).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (gr Q) s)) s :=
    hG.hasFDerivAt.snd
  have n1 : ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (gr Q) s)‖ ≤ g1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans b1
  have n2 : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (gr Q) s)‖ ≤ g1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans b1
  have H := hT.hasFDerivAt.mul (((h1.mul h1).add (h2.mul h2)).const_mul (1/4 : ℝ))
  have eN : NN Q T = fun s => T s * (1/4 * ((gr Q s).1 * (gr Q s).1 + (gr Q s).2 * (gr Q s).2)) := by
    funext s; unfold NN; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [eN]; exact H.differentiableAt
  · unfold NN
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((gr Q s).1 ^ 2 + (gr Q s).2 ^ 2) / 4)]
    calc |T s| * (((gr Q s).1 ^ 2 + (gr Q s).2 ^ 2) / 4) ≤ t0 * ((g0 ^ 2 + g0 ^ 2) / 4) := by gcongr
      _ ≤ t0 * g0 ^ 2 / 2 := by ring_nf; rfl
  · rw [eN]
    refine (congrArg norm H.fderiv).le.trans ?_
    clear H
    generalize (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (gr Q) s) = A1 at *
    generalize (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (gr Q) s) = A2 at *
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, norm_smul]
      have k1 : ‖(gr Q s).1 • A1‖ ≤ g0 * g1 := by
        rw [norm_smul, Real.norm_eq_abs]; gcongr
      have k2 : ‖(gr Q s).2 • A2‖ ≤ g0 * g1 := by
        rw [norm_smul, Real.norm_eq_abs]; gcongr
      calc _ ≤ t0 * (1/4 * ((g0*g1 + g0*g1) + (g0*g1+g0*g1))) := by
            rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
            gcongr
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add k1 k1))
              ((norm_add_le _ _).trans (add_le_add k2 k2)))
        _ = _ := by ring
    · rw [norm_smul]
      have k : ‖(1/4 : ℝ) * ((gr Q s).1 * (gr Q s).1 + (gr Q s).2 * (gr Q s).2)‖ ≤ g0 ^ 2 / 2 := by
        rw [← sq, ← sq, Real.norm_of_nonneg (by positivity)]
        linarith
      calc _ ≤ (g0 ^ 2 / 2) * t1 := mul_le_mul k a1 (norm_nonneg _) (by positivity)
        _ = _ := by ring

/-- Change of a function with Lipschitz derivative under a small displacement. -/
lemma shift_bound {F : Plane → ℝ} {φ : Plane → Plane} {s : Plane} (hF : ContDiff ℝ 2 F)
    (hφ : DifferentiableAt ℝ φ s) {f1 a b : ℝ} (hK : 0 ≤ K)
    (dF : ∀ s ∈ upper, ‖fderiv ℝ F s‖ ≤ K)
    (lF : ∀ s ∈ upper, ∀ t ∈ upper, ‖fderiv ℝ F t - fderiv ℝ F s‖ ≤ K * ‖t - s‖)
    (hs : s ∈ upper) (hs' : s + φ s ∈ upper) (e1 : ‖fderiv ℝ F s‖ ≤ f1)
    (ha : ‖φ s‖ ≤ a) (hb : ‖fderiv ℝ φ s‖ ≤ b) :
    DifferentiableAt ℝ (fun s => F (s + φ s) - F s) s ∧ |F (s + φ s) - F s| ≤ K * a ∧
    ‖fderiv ℝ F (s + φ s)‖ ≤ f1 + K * a ∧
    ‖fderiv ℝ (fun s => F (s + φ s) - F s) s‖ ≤ K * a + (f1 + K * a) * b := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have a0 : 0 ≤ a := (norm_nonneg _).trans ha
  have H : HasFDerivAt (fun s => F (s + φ s) - F s)
      ((fderiv ℝ F (s + φ s)).comp (ContinuousLinearMap.id ℝ Plane + fderiv ℝ φ s) - fderiv ℝ F s) s :=
    ((hd _).hasFDerivAt.comp s ((hasFDerivAt_id s).add hφ.hasFDerivAt)).sub (hd s).hasFDerivAt
  have l1 : ‖fderiv ℝ F (s + φ s) - fderiv ℝ F s‖ ≤ K * a := by
    refine (lF s hs _ hs').trans ?_
    rw [add_sub_cancel_left]; gcongr
  have l2 : ‖fderiv ℝ F (s + φ s)‖ ≤ f1 + K * a := by
    calc _ = ‖fderiv ℝ F s + (fderiv ℝ F (s + φ s) - fderiv ℝ F s)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add e1 l1)
  refine ⟨H.differentiableAt, ?_, l2, ?_⟩
  · have cv : Convex ℝ upper := convex_halfSpace_gt (f := fun s : Plane => s.2) (by
      constructor <;> simp) 0
    have := cv.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) dF hs hs'
    rw [add_sub_cancel_left] at this
    exact this.trans (by gcongr)
  · rw [H.fderiv]
    have e : (fderiv ℝ F (s + φ s)).comp (ContinuousLinearMap.id ℝ Plane + fderiv ℝ φ s) - fderiv ℝ F s
        = (fderiv ℝ F (s + φ s) - fderiv ℝ F s) + (fderiv ℝ F (s + φ s)).comp (fderiv ℝ φ s) := by
      ext <;> simp <;> ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add l1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_))
    have := (norm_nonneg _).trans l2
    gcongr

end Ray
end CleanHRT
