import CleanExist.Interface2
import CleanHRT.Graphs

/-! # Calculus for piece B: second derivatives, interior maxima, linearity of the graph operator -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- Second directional derivative. `pd a (pd b φ) s` is `D2 φ s (pbasis a) (pbasis b)`. -/
def D2 (φ : Plane → ℝ) (s v w : Plane) : ℝ := fderiv ℝ (fun s' => fderiv ℝ φ s' w) s v

lemma ends_pd_pd_eq (φ : Plane → ℝ) (s : Plane) (a b : Fin 2) :
    pd a (pd b φ) s = D2 φ s (pbasis a) (pbasis b) := rfl

lemma differentiableAt_fderiv {φ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s) :
    DifferentiableAt ℝ (fderiv ℝ φ) s :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

lemma D2_eq {φ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s) (v w : Plane) :
    D2 φ s v w = fderiv ℝ (fderiv ℝ φ) s v w := by
  unfold D2
  rw [((differentiableAt_fderiv h).hasFDerivAt.clm_apply (hasFDerivAt_const w s)).fderiv]
  simp

lemma D2_symm {φ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s) (v w : Plane) :
    D2 φ s v w = D2 φ s w v := by
  rw [D2_eq h, D2_eq h]
  exact (h.isSymmSndFDerivAt (by simp)) v w

lemma eventually_cd2 {φ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s) :
    ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 φ t := h.eventually (by norm_num)

lemma cd2_diff {φ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s) : DifferentiableAt ℝ φ s :=
  h.differentiableAt (by norm_num)

/-! ### Linearity -/

lemma ends_pd_add {φ ψ : Plane → ℝ} {s : Plane} (h : DifferentiableAt ℝ φ s)
    (h' : DifferentiableAt ℝ ψ s) (a : Fin 2) :
    pd a (fun x => φ x + ψ x) s = pd a φ s + pd a ψ s := by
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L (pbasis a)) (h.hasFDerivAt.add h'.hasFDerivAt).fderiv

lemma ends_pd_smul {φ : Plane → ℝ} {s : Plane} (h : DifferentiableAt ℝ φ s) (c : ℝ) (a : Fin 2) :
    pd a (fun x => c * φ x) s = c * pd a φ s := by
  unfold pd; rw [(h.hasFDerivAt.const_mul c).fderiv]; rfl

lemma differentiableAt_pd {φ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s) (b : Fin 2) :
    DifferentiableAt ℝ (pd b φ) s :=
  (differentiableAt_fderiv h).clm_apply (differentiableAt_const _)

lemma ends_pd_pd_add {φ ψ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s) (h' : ContDiffAt ℝ 2 ψ s)
    (a b : Fin 2) :
    pd a (pd b (fun x => φ x + ψ x)) s = pd a (pd b φ) s + pd a (pd b ψ) s := by
  rw [← ends_pd_add (differentiableAt_pd h b) (differentiableAt_pd h' b)]
  unfold pd
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [eventually_cd2 h, eventually_cd2 h'] with t ht ht'
  exact ends_pd_add (cd2_diff ht) (cd2_diff ht') b

lemma ends_pd_pd_smul {φ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s) (c : ℝ) (a b : Fin 2) :
    pd a (pd b (fun x => c * φ x)) s = c * pd a (pd b φ) s := by
  rw [← ends_pd_smul (differentiableAt_pd h b)]
  unfold pd
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [eventually_cd2 h] with t ht
  exact ends_pd_smul (cd2_diff ht) c b

lemma graphOp_add (f : Plane → ℝ × ℝ) {φ ψ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s)
    (h' : ContDiffAt ℝ 2 ψ s) :
    graphOp f (fun x => φ x + ψ x) s = graphOp f φ s + graphOp f ψ s := by
  unfold graphOp
  rw [ends_pd_pd_add h h', ends_pd_pd_add h h', ends_pd_pd_add h h', ends_pd_add (cd2_diff h) (cd2_diff h')]
  ring

lemma graphOp_smul (f : Plane → ℝ × ℝ) {φ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s)
    (c : ℝ) : graphOp f (fun x => c * φ x) s = c * graphOp f φ s := by
  unfold graphOp
  rw [ends_pd_pd_smul h, ends_pd_pd_smul h, ends_pd_pd_smul h, ends_pd_smul (cd2_diff h)]
  ring

/-! ### Interior maxima -/

lemma second_nonpos_of_isLocalMax {g : ℝ → ℝ} (hg : ContinuousAt g 0) (h : IsLocalMax g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra hc
  push Not at hc
  have hmin := isLocalMin_of_deriv_deriv_pos hc h.deriv_eq_zero hg
  have hev : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [h, hmin] with t h1 h2 using le_antisymm h1 h2
  have h3 : deriv (deriv g) 0 = 0 := by
    rw [hev.deriv.deriv_eq]; simp
  linarith

lemma localMax_D2 {φ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s) (hm : IsLocalMax φ s)
    (v : Plane) : D2 φ s v v ≤ 0 := by
  let l : ℝ → Plane := fun t => s + t • v
  have hl : ∀ t, HasDerivAt l v t := fun t => by
    have := ((hasDerivAt_id t).smul_const v).const_add s
    rwa [one_smul] at this
  have hl0 : l 0 = s := by simp [l]
  have hlc : Tendsto l (𝓝 0) (𝓝 s) := by
    have := (hl 0).continuousAt.tendsto; rwa [hl0] at this
  have h1 : deriv (φ ∘ l) =ᶠ[𝓝 0] fun t => fderiv ℝ φ (l t) v := by
    filter_upwards [hlc.eventually (eventually_cd2 h)] with t ht
    exact ((cd2_diff ht).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have h2 : deriv (deriv (φ ∘ l)) 0 = D2 φ s v v := by
    rw [h1.deriv_eq]
    have h3 : DifferentiableAt ℝ (fun s' => fderiv ℝ φ s' v) (l 0) := by
      rw [hl0]; exact (differentiableAt_fderiv h).clm_apply (differentiableAt_const _)
    have := (h3.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hl 0)).deriv
    rw [hl0] at this
    exact this
  rw [← h2]
  apply second_nonpos_of_isLocalMax
  · exact ContinuousAt.comp (by rw [hl0]; exact h.continuousAt) (hl 0).continuousAt
  · have := hlc.eventually hm
    filter_upwards [this] with t ht
    simpa [hl0] using ht

/-- At an interior maximum: gradient zero, `φ_aa ≤ 0`, `2|φ_01| ≤ -(φ_00 + φ_11)`. -/
lemma localMax_pd {φ : Plane → ℝ} {s : Plane} (h : ContDiffAt ℝ 2 φ s) (hm : IsLocalMax φ s) :
    (∀ a, pd a φ s = 0) ∧ pd 0 (pd 0 φ) s ≤ 0 ∧ pd 1 (pd 1 φ) s ≤ 0 ∧
      2 * |pd 0 (pd 1 φ) s| ≤ -(pd 0 (pd 0 φ) s + pd 1 (pd 1 φ) s) := by
  refine ⟨fun a => by simp [pd, hm.fderiv_eq_zero], localMax_D2 h hm _, localMax_D2 h hm _, ?_⟩
  simp only [ends_pd_pd_eq]
  have h1 := localMax_D2 h hm (pbasis 0 + pbasis 1)
  have h2 := localMax_D2 h hm (pbasis 0 - pbasis 1)
  have h3 := D2_symm h (pbasis 1) (pbasis 0)
  simp only [D2_eq h, map_add, map_sub, add_apply,
    sub_apply] at h1 h2 h3 ⊢
  have : |((fderiv ℝ (fderiv ℝ φ) s) (pbasis 0)) (pbasis 1)| ≤
      -(((fderiv ℝ (fderiv ℝ φ) s) (pbasis 0)) (pbasis 0)
        + ((fderiv ℝ (fderiv ℝ φ) s) (pbasis 1)) (pbasis 1)) / 2 := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-! ### Affine changes of variables -/

lemma fderiv_comp_affine {φ : Plane → ℝ} (T : Plane →L[ℝ] Plane) (p x v : Plane)
    (h : DifferentiableAt ℝ φ (p + T x)) :
    fderiv ℝ (fun x => φ (p + T x)) x v = fderiv ℝ φ (p + T x) (T v) := by
  have h1 : HasFDerivAt (fun x => p + T x) T x := T.hasFDerivAt.const_add p
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) (h.hasFDerivAt.comp x h1).fderiv

lemma cd2_comp_affine {φ : Plane → ℝ} (T : Plane →L[ℝ] Plane) (p x : Plane)
    (h : ContDiffAt ℝ 2 φ (p + T x)) : ContDiffAt ℝ 2 (fun x => φ (p + T x)) x :=
  ContDiffAt.comp x h (contDiffAt_const.add T.contDiff.contDiffAt)

lemma D2_comp_affine {φ : Plane → ℝ} (T : Plane →L[ℝ] Plane) (p x v w : Plane)
    (h : ContDiffAt ℝ 2 φ (p + T x)) :
    D2 (fun x => φ (p + T x)) x v w = D2 φ (p + T x) (T v) (T w) := by
  have h1 : HasFDerivAt (fun x => p + T x) T x := T.hasFDerivAt.const_add p
  have h2 : (fun x' => fderiv ℝ (fun x => φ (p + T x)) x' w)
      =ᶠ[𝓝 x] fun x' => fderiv ℝ φ (p + T x') (T w) := by
    filter_upwards [h1.continuousAt.tendsto.eventually (eventually_cd2 h)] with t ht
    exact fderiv_comp_affine T p t w (cd2_diff ht)
  unfold D2
  rw [h2.fderiv_eq]
  have h3 : DifferentiableAt ℝ (fun s' => fderiv ℝ φ s' (T w)) (p + T x) :=
    (differentiableAt_fderiv h).clm_apply (differentiableAt_const _)
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) (h3.hasFDerivAt.comp x h1).fderiv

/-! ### Computing partial derivatives along coordinate lines -/

lemma pd0_of_line {φ : Plane → ℝ} {s : Plane} {d : ℝ} (h : DifferentiableAt ℝ φ s)
    (hd : HasDerivAt (fun t => φ (t, s.2)) d s.1) : pd 0 φ s = d := by
  have h1 : HasDerivAt (fun t : ℝ => ((t, s.2) : Plane)) (1, 0) s.1 :=
    (hasDerivAt_id s.1).prodMk (hasDerivAt_const _ _)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((t, s.2) : Plane)) s.1
    h.hasFDerivAt h1).unique hd

lemma pd1_of_line {φ : Plane → ℝ} {s : Plane} {d : ℝ} (h : DifferentiableAt ℝ φ s)
    (hd : HasDerivAt (fun t => φ (s.1, t)) d s.2) : pd 1 φ s = d := by
  have h1 : HasDerivAt (fun t : ℝ => ((s.1, t) : Plane)) (0, 1) s.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id s.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((s.1, t) : Plane)) s.2
    h.hasFDerivAt h1).unique hd

end CleanHRT
