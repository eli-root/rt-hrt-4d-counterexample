import CleanSecond.Iface
import CleanExist.Areas
import CleanSecond.GraphDataDef

/-! Piece F1: the bounds of the HRT graphs, uniform in the height, the tilt and the region. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace F1
open Slope

lemma rhoP (s : Plane) : 0 < rho s := by unfold rho; positivity

variable {g : Fin 4 → ℝ → ℝ}

lemma endWeight_le {s : Plane} (hs : s ∈ upper) : endWeight s ≤ 2 * (s.2 ^ 2 / rho s ^ 2) := by
  have hz : 0 < s.2 := hs
  have hr := rhoP s
  have h1 : (1:ℝ) ≤ 1 + s.1 ^ 2 + s.2 ^ 2 := by nlinarith [sq_nonneg s.1, sq_nonneg s.2]
  have h2 : (1 + s.1 ^ 2 + s.2 ^ 2) ^ (-(5 / 4) : ℝ) ≤ (1 + s.1 ^ 2 + s.2 ^ 2)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have h3 : rho s ^ 2 ≤ 2 * (1 + s.1 ^ 2 + s.2 ^ 2) := by
    have h4 : ‖s‖ ^ 2 ≤ s.1 ^ 2 + s.2 ^ 2 := by
      rw [Prod.norm_def]
      rcases max_choice ‖s.1‖ ‖s.2‖ with e | e <;> rw [e, Real.norm_eq_abs, sq_abs] <;>
        nlinarith [sq_nonneg s.1, sq_nonneg s.2]
    unfold rho
    nlinarith [sq_nonneg (1 - ‖s‖)]
  have h5 : (1 + s.1 ^ 2 + s.2 ^ 2)⁻¹ ≤ 2 / rho s ^ 2 := by
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by norm_num)]
    linarith
  unfold endWeight
  calc _ ≤ s.2 ^ 2 * (2 / rho s ^ 2) := by gcongr; exact h2.trans h5
    _ = _ := by ring

lemma far_le {C : ℝ} (hC : 0 ≤ C) {s : Plane} (hs : s ∈ upper) :
    C * s.2 ^ 2 / rho s ^ 3 ≤ C * s.2 / rho s ^ 2 := by
  have hz : 0 < s.2 := hs
  have hr := rhoP s
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := snd_le_rho s
  calc C * s.2 ^ 2 * rho s ^ 2 = C * s.2 * rho s ^ 2 * s.2 := by ring
    _ ≤ C * s.2 * rho s ^ 2 * rho s := by gcongr
    _ = _ := by ring

lemma comb_le {τ a b M h : ℝ} (hh : 0 ≤ h) (ht : τ ∈ Icc (0:ℝ) 1) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |h * (τ * a - b)| ≤ 2 * M * h := by
  rw [abs_mul, abs_of_nonneg hh, mul_comm]
  gcongr
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ht.1]
  have := mul_le_of_le_one_left (abs_nonneg a) ht.2
  linarith

lemma pd_comb {a b : Plane → ℝ} {s : Plane} (ha : DifferentiableAt ℝ a s)
    (hb : DifferentiableAt ℝ b s) (h τ : ℝ) (i : Fin 2) :
    pd i (fun s => h * (τ * a s - b s)) s = h * (τ * pd i a s - pd i b s) := by
  have := ((ha.hasFDerivAt.const_mul τ).fun_sub hb.hasFDerivAt).const_mul h
  unfold pd
  rw [HasFDerivAt.fderiv this]
  simp

lemma ext_dAt {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (s : Plane) :
    DifferentiableAt ℝ (ext a) s := (ext_contDiff ha hc).differentiable (by norm_num) s

section
variable {δ C : ℝ} (L : LinPack g δ C)
include L

lemma LP_dA (I) (s) : DifferentiableAt ℝ (ext (removed g I)) s :=
  ext_dAt (L.rem I).smooth (L.rem I).compact s
lemma LP_dC (I) (s) : DifferentiableAt ℝ (ext (added g I)) s :=
  ext_dAt (L.add I).smooth (L.add I).compact s

lemma LP_pdu (h τ : ℝ) (I) (i) (s) : pd i (fu (linear g h τ I)) s
    = h * (τ * pd i (ext (removed g I)) s - pd i (ext (added g I)) s) :=
  pd_comb ((LP_dA L) I s) ((LP_dC L) I s) h τ i
lemma LP_pdv (h τ : ℝ) (I) (i) (s) : pd i (fv (linear g h τ I)) s
    = h * (τ * pd i (ext (added g I)) s - pd i (ext (removed g I)) s) :=
  pd_comb ((LP_dC L) I s) ((LP_dA L) I s) h τ i

/-- One radius outside of all supports. -/
lemma LP_radius : ∃ R₀ : ℝ, ∀ I, ∀ s : Plane, R₀ ≤ |s.1| →
    ¬ Near δ (removed g I) s ∧ ¬ Near δ (added g I) s := by
  have H : ∀ a : ℝ → ℝ, HasCompactSupport a → ∃ R : ℝ, 0 ≤ R ∧
      ∀ y ∈ Metric.thickening δ (tsupport a), |y| < R := fun a ha => by
    obtain ⟨R, hR⟩ := (ha.isCompact.isBounded.thickening (δ := δ)).exists_norm_le
    exact ⟨|R| + 1, by positivity, fun y hy => by
      have := hR y hy; rw [Real.norm_eq_abs] at this; linarith [le_abs_self R]⟩
  choose A A0 hA using fun I => H _ (L.rem I).compact
  choose B B0 hB using fun I => H _ (L.add I).compact
  refine ⟨∑ I, (A I + B I), fun I s hs => ?_⟩
  have h1 : A I + B I ≤ ∑ I, (A I + B I) :=
    Finset.single_le_sum (f := fun I => A I + B I) (fun I _ => add_nonneg (A0 I) (B0 I))
      (Finset.mem_univ I)
  exact ⟨fun h => by linarith [hA I _ h.2, B0 I], fun h => by linarith [hB I _ h.2, A0 I]⟩

lemma lbounds {C' R₀ h τ : ℝ} (hR : ∀ I, ∀ s : Plane, R₀ ≤ |s.1| →
    ¬ Near δ (removed g I) s ∧ ¬ Near δ (added g I) s) (h1 : 2 * C ≤ C') (h2 : C ^ 2 ≤ C')
    (hh : 0 ≤ h) (ht : τ ∈ Icc (0:ℝ) 1) (I) : LBounds g C' R₀ h τ I := by
  have C0 := L.C0
  have up : ∀ s ∈ upper, 2 * (C * s.2 / rho s ^ 2) * h ≤ C' * h * s.2 / rho s ^ 2 := fun s hs => by
    have hz : 0 < s.2 := hs
    have hr := rhoP s
    calc _ = 2 * C * h * s.2 / rho s ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨fun s hs i => ?_, fun s hs => ?_, fun s hs hR' i => ?_, ?_⟩
  · have a := (L.rem I).d s hs i
    have b := (L.add I).d s hs i
    rw [LP_pdu L, LP_pdv L]
    have k : 2 * C * h ≤ C' * h := by gcongr
    exact ⟨(comb_le hh ht a b).trans k, (comb_le hh ht b a).trans k⟩
  · have a := (L.rem I).dz s hs
    have b := (L.add I).dz s hs
    rw [LP_pdu L, LP_pdv L]
    exact ⟨(comb_le hh ht a b).trans (up s hs), (comb_le hh ht b a).trans (up s hs)⟩
  · obtain ⟨n1, n2⟩ := hR I s hR'
    have a := ((L.rem I).fd s hs n1 i).trans (far_le C0 hs)
    have b := ((L.add I).fd s hs n2 i).trans (far_le C0 hs)
    rw [LP_pdu L, LP_pdv L]
    exact ⟨(comb_le hh ht a b).trans (up s hs), (comb_le hh ht b a).trans (up s hs)⟩
  · rintro rfl s hs i j
    have hz : 0 < s.2 := hs
    have hr := rhoP s
    rw [LP_pdu L, LP_pdv L]
    have key : |pd i (ext (added g I)) s| * |pd j (ext (removed g I)) s| ≤ C * (C * s.2 / rho s ^ 2) := by
      by_cases n : Near δ (removed g I) s
      · have n' : ¬ Near δ (added g I) s := fun n' => L.sep I I s ⟨n, n'⟩
        rw [mul_comm]
        exact mul_le_mul ((L.rem I).d s hs j) (((L.add I).fd s hs n' i).trans (far_le C0 hs))
          (abs_nonneg _) C0
      · exact mul_le_mul ((L.add I).d s hs i) (((L.rem I).fd s hs n j).trans (far_le C0 hs))
          (abs_nonneg _) C0
    have e : |h * (0 * pd i (ext (removed g I)) s - pd i (ext (added g I)) s)
        * (h * (0 * pd j (ext (added g I)) s - pd j (ext (removed g I)) s))|
        = h ^ 2 * (|pd i (ext (added g I)) s| * |pd j (ext (removed g I)) s|) := by
      simp only [zero_mul, zero_sub, abs_mul, abs_neg, abs_of_nonneg hh]; ring
    rw [e]
    calc _ ≤ h ^ 2 * (C * (C * s.2 / rho s ^ 2)) := by gcongr
      _ = C ^ 2 * h ^ 2 * s.2 / rho s ^ 2 := by ring
      _ ≤ _ := by gcongr

end

/-- The reference extension of one profile. -/
def refx (a : ℝ → ℝ) (s : Plane) : ℝ := a s.1 / (1 + s.2 ^ 2) ^ 2

lemma refx_diff {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : Differentiable ℝ (refx a) := by
  have h1 : Differentiable ℝ a := ha.differentiable (by simp)
  have h2 : ∀ s : Plane, (1 + s.2 ^ 2) ^ 2 ≠ 0 := fun s => by positivity
  have h3 : Differentiable ℝ fun s : Plane => (1 + s.2 ^ 2) ^ 2 := by fun_prop
  unfold refx
  simp only [div_eq_mul_inv]
  exact (h1.comp differentiable_fst).mul
    (Differentiable.inv h3 h2)

/-- `linear - edgeExt` in one component. -/
lemma comp_split {φ A B rA rB E : Plane → ℝ} {s : Plane} {h τ M N M' N' : ℝ}
    (hh : 0 ≤ h) (ht : τ ∈ Icc (0:ℝ) 1)
    (dφ : DifferentiableAt ℝ φ s) (dA : DifferentiableAt ℝ A s) (dB : DifferentiableAt ℝ B s)
    (dr : DifferentiableAt ℝ rA s) (dr' : DifferentiableAt ℝ rB s)
    (hE : E = fun s => h * (τ * rA s - rB s))
    (e1 : |φ s - E s| ≤ M) (e2 : ∀ i, |pd i (fun s => φ s - E s) s| ≤ M')
    (a1 : |A s - rA s| ≤ N) (b1 : |B s - rB s| ≤ N)
    (a2 : ∀ i, |pd i (fun s => A s - rA s) s| ≤ N') (b2 : ∀ i, |pd i (fun s => B s - rB s) s| ≤ N') :
    |φ s - h * (τ * A s - B s)| ≤ M + 2 * N * h ∧
    ∀ i, |pd i φ s - pd i (fun s => h * (τ * A s - B s)) s| ≤ M' + 2 * N' * h := by
  subst hE
  constructor
  · rw [show φ s - h * (τ * A s - B s) = (φ s - h * (τ * rA s - rB s))
      - h * (τ * (A s - rA s) - (B s - rB s)) by ring]
    exact (abs_sub _ _).trans (add_le_add e1 (comb_le hh ht a1 b1))
  · intro i
    have dE : DifferentiableAt ℝ (fun s => h * (τ * rA s - rB s)) s :=
      ((dr.const_mul τ).sub dr').const_mul h
    have k1 : pd i (fun s => φ s - h * (τ * rA s - rB s)) s
        = pd i φ s - h * (τ * pd i rA s - pd i rB s) := by
      rw [← pd_comb dr dr' h τ i]; unfold pd; rw [fderiv_fun_sub dφ dE]; rfl
    have k2 : pd i (fun s => A s - rA s) s = pd i A s - pd i rA s := by
      unfold pd; rw [fderiv_fun_sub dA dr]; rfl
    have k3 : pd i (fun s => B s - rB s) s = pd i B s - pd i rB s := by
      unfold pd; rw [fderiv_fun_sub dB dr']; rfl
    rw [pd_comb dA dB h τ i, show pd i φ s - h * (τ * pd i A s - pd i B s)
      = pd i (fun s => φ s - h * (τ * rA s - rB s)) s
        - h * (τ * pd i (fun s => A s - rA s) s - pd i (fun s => B s - rB s) s) by
        rw [k1, k2, k3]; ring]
    exact (abs_sub _ _).trans (add_le_add (e2 i) (comb_le hh ht (a2 i) (b2 i)))

/-- Components of a plane-valued bound. -/
lemma comp_fderiv {F : Plane → ℝ × ℝ} {s : Plane} (hF : DifferentiableAt ℝ F s) {M : ℝ}
    (h : ‖fderiv ℝ F s‖ ≤ M) (i : Fin 2) :
    |pd i (fun s => (F s).1) s| ≤ M ∧ |pd i (fun s => (F s).2) s| ≤ M := by
  have h1 : ‖fderiv ℝ F s (pbasis i)‖ ≤ M := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rwa [show ‖pbasis i‖ = 1 by fin_cases i <;> simp [pbasis, Prod.norm_def], mul_one]
  have hu : pd i (fun s => (F s).1) s = (fderiv ℝ F s (pbasis i)).1 := by
    unfold pd; rw [(hF.hasFDerivAt.fst).fderiv]; rfl
  have hv : pd i (fun s => (F s).2) s = (fderiv ℝ F s (pbasis i)).2 := by
    unfold pd; rw [(hF.hasFDerivAt.snd).fderiv]; rfl
  rw [hu, hv]
  exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩

end F1
open F1 Slope

/-- **Piece F1**, from the existence theorem. -/
theorem graphData_of (SG : SmallGraphs g) {δ C : ℝ} (L : LinPack g δ C) : GraphData g := by
  obtain ⟨K, K0, h₀, h0, H⟩ := SG
  obtain ⟨R₀, hR⟩ := LP_radius L
  have C0 := L.C0
  set C' := 2 * K + 2 * C + C ^ 2 with hC'
  have C'0 : 0 < C' := by positivity
  refine ⟨C', C'0.le, R₀, min h₀ (1 / (100 * C')), lt_min h0 (by positivity), fun h hh => ?_⟩
  have hh0 := hh.1.le
  obtain ⟨-, H⟩ := H h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have small : C' * h ≤ 1 / 100 := by
    have h2 := hh.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith
  refine ⟨small, fun τ ht I => ⟨lbounds L hR (by rw [hC']; nlinarith [sq_nonneg C])
    (by rw [hC']; nlinarith) hh0 ht I, ?_⟩⟩
  have small' : K * h ≤ 1 / 100 := le_trans (by gcongr; rw [hC']; nlinarith [sq_nonneg C]) small
  obtain ⟨f, f1, f2, fs, f3, f4⟩ := H τ ht I
  have df : ∀ s ∈ upper, DifferentiableAt ℝ f s := fun s hs =>
    (f1.contDiffAt (isOpen_upper.mem_nhds hs)).differentiableAt (by norm_num)
  have dE : Differentiable ℝ (edgeExt g h τ I) := by
    have r1 := refx_diff (L.rem I).smooth
    have r2 := refx_diff (L.add I).smooth
    have e : edgeExt g h τ I = fun s => (h * (τ * refx (removed g I) s - refx (added g I) s),
        h * (τ * refx (added g I) s - refx (removed g I) s)) := by
      funext s; simp only [edgeExt, uEdge, vEdge, refx]; ext <;> simp <;> ring
    rw [e]; fun_prop
  have main : ∀ s ∈ upper,
      (|fu f s - fu (linear g h τ I) s| ≤ K * h * endWeight s + 2 * (C * s.2 ^ 2 / rho s ^ 2) * h ∧
        ∀ i, |pd i (fu f) s - pd i (fu (linear g h τ I)) s|
          ≤ K * h * endWeight s / s.2 + 2 * (C * s.2 / rho s ^ 2) * h) ∧
      (|fv f s - fv (linear g h τ I) s| ≤ K * h * endWeight s + 2 * (C * s.2 ^ 2 / rho s ^ 2) * h ∧
        ∀ i, |pd i (fv f) s - pd i (fv (linear g h τ I)) s|
          ≤ K * h * endWeight s / s.2 + 2 * (C * s.2 / rho s ^ 2) * h) := by
    intro s hs
    obtain ⟨t1, t2⟩ := f3 s hs
    have d : DifferentiableAt ℝ (fun s' => f s' - edgeExt g h τ I s') s := (df s hs).sub (dE s)
    have t2' := comp_fderiv d t2
    have rA := refx_diff (L.rem I).smooth s
    have rB := refx_diff (L.add I).smooth s
    constructor
    · exact comp_split (E := fun s => (edgeExt g h τ I s).1) hh0 ht (df s hs).fst ((LP_dA L) I s)
        ((LP_dC L) I s) rA rB (by funext s; simp only [edgeExt, uEdge, refx]; ring)
        ((norm_fst_le _).trans t1) (fun i => (t2' i).1) ((L.rem I).e s hs) ((L.add I).e s hs)
        ((L.rem I).ed s hs) ((L.add I).ed s hs)
    · exact comp_split (E := fun s => (edgeExt g h τ I s).2) hh0 ht (df s hs).snd ((LP_dC L) I s)
        ((LP_dA L) I s) rB rA (by funext s; simp only [edgeExt, vEdge, refx]; ring)
        ((norm_snd_le _).trans t1) (fun i => (t2' i).2) ((L.add I).e s hs) ((L.rem I).e s hs)
        ((L.add I).ed s hs) ((L.rem I).ed s hs)
  have w1 : ∀ s ∈ upper, K * h * endWeight s + 2 * (C * s.2 ^ 2 / rho s ^ 2) * h
      ≤ C' * h * s.2 ^ 2 / rho s ^ 2 := fun s hs => by
    have hr := rhoP s
    have hz : 0 < s.2 := hs
    calc _ ≤ K * h * (2 * (s.2 ^ 2 / rho s ^ 2)) + 2 * (C * s.2 ^ 2 / rho s ^ 2) * h := by
          gcongr; exact endWeight_le hs
      _ = (2 * K + 2 * C) * h * s.2 ^ 2 / rho s ^ 2 := by ring
      _ ≤ _ := by gcongr; rw [hC']; nlinarith [sq_nonneg C]
  have w2 : ∀ s ∈ upper, K * h * endWeight s / s.2 + 2 * (C * s.2 / rho s ^ 2) * h
      ≤ C' * h * s.2 / rho s ^ 2 := fun s hs => by
    have hr := rhoP s
    have hz : 0 < s.2 := hs
    calc _ ≤ K * h * (2 * (s.2 ^ 2 / rho s ^ 2)) / s.2 + 2 * (C * s.2 / rho s ^ 2) * h := by
          gcongr; exact endWeight_le hs
      _ = (2 * K + 2 * C) * h * s.2 / rho s ^ 2 := by field_simp
      _ ≤ _ := by gcongr; rw [hC']; nlinarith [sq_nonneg C]
  exact ⟨f, ⟨f1, f2, fs, K * h, f3⟩,
    fun S hS ε => area_eq_of_carrier (f1.differentiableOn (by norm_num)) hS.surface
      (f4 S hS) ε,
    fun s hs => ⟨(main s hs).1.1.trans (w1 s hs), (main s hs).2.1.trans (w1 s hs)⟩,
    fun s hs i => ⟨((main s hs).1.2 i).trans (w2 s hs), ((main s hs).2.2 i).trans (w2 s hs)⟩⟩

end CleanHRT

#print axioms CleanHRT.graphData_of
