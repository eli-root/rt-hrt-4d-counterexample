import CleanExist.EndsCalc

/-! # Piece B0: comparison principle and the bound by the edge data -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- The growing barrier. -/
def barr (s : Plane) : ℝ := 1 + s.2 ^ 2 + s.1 ^ 2 / 2

lemma barr_cd (s : Plane) : ContDiffAt ℝ 2 barr s := by unfold barr; fun_prop

lemma pd0_barr : pd 0 barr = fun s => s.1 := by
  ext s
  refine pd0_of_line (cd2_diff (barr_cd s)) ?_
  have := (((hasDerivAt_id s.1).pow 2).div_const 2).const_add (1 + s.2 ^ 2)
  exact this.congr_deriv (by simp)

lemma pd1_barr : pd 1 barr = fun s => 2 * s.2 := by
  ext s
  refine pd1_of_line (cd2_diff (barr_cd s)) ?_
  have := (((hasDerivAt_id s.2).pow 2).const_add 1).add_const (s.1 ^ 2 / 2)
  exact this.congr_deriv (by simp)

lemma pd00_barr (s : Plane) : pd 0 (pd 0 barr) s = 1 := by
  rw [pd0_barr]
  exact pd0_of_line (by fun_prop) (hasDerivAt_id _)

lemma pd01_barr (s : Plane) : pd 0 (pd 1 barr) s = 0 := by
  rw [pd1_barr]
  exact pd0_of_line (by fun_prop) (hasDerivAt_const _ _)

lemma pd11_barr (s : Plane) : pd 1 (pd 1 barr) s = 2 := by
  rw [pd1_barr]
  exact pd1_of_line (by fun_prop) (((hasDerivAt_id s.2).const_mul 2).congr_deriv (by simp))

/-- The determinant `det(1+q)` is close to one. -/
lemma det_bounds {a b c : ℝ} (ha : |a| ≤ 1 / 100) (hb : |b| ≤ 1 / 100) (hc : |c| ≤ 1 / 100) :
    |(1 + a) * (1 + b) - c ^ 2 - 1| ≤ 3 / 100 := by
  have h1 : |a * b| ≤ 1 / 10000 := by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have h2 : c ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
  rw [abs_le] at *
  constructor <;> nlinarith [sq_nonneg c]

lemma graphOp_barr {f : Plane → ℝ × ℝ} {s : Plane} (hs : s ∈ upper)
    (hq : ∀ a b, |qq f a b s| ≤ 1 / 100) : graphOp f barr s ≤ -(1 / 2) := by
  have hz : s.2 ≠ 0 := (show 0 < s.2 from hs).ne'
  unfold graphOp
  rw [pd00_barr, pd01_barr, pd11_barr, pd1_barr]
  have h := abs_le.1 (det_bounds (hq 0 0) (hq 1 1) (hq 0 1))
  have e : 2 * s.2 / s.2 = 2 := by field_simp
  have h0 := abs_le.1 (hq 0 0)
  have h1 := abs_le.1 (hq 1 1)
  simp only [e]
  linarith [h.1]

lemma graphOp_nonpos_of_max {f : Plane → ℝ × ℝ} {φ : Plane → ℝ} {s : Plane}
    (hq : ∀ a b, |qq f a b s| ≤ 1 / 100) (h : ContDiffAt ℝ 2 φ s) (hm : IsLocalMax φ s) :
    graphOp f φ s ≤ 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := localMax_pd h hm
  unfold graphOp
  rw [h0 1]
  have a0 := abs_le.1 (hq 0 0)
  have a1 := abs_le.1 (hq 1 1)
  have a2 : |qq f 0 1 s * pd 0 (pd 1 φ) s| ≤ 1 / 100 * |pd 0 (pd 1 φ) s| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hq 0 1) (abs_nonneg _)
  have a3 := (abs_le.1 a2).1
  simp only [zero_div, mul_zero, sub_zero]
  nlinarith

/-- **Comparison principle.** -/
theorem comparison {f : Plane → ℝ × ℝ} {ψ : Plane → ℝ}
    (hq : ∀ s ∈ upper, ∀ a b, |qq f a b s| ≤ 1 / 100) (hψ : ContDiffOn ℝ 2 ψ upper) {M : ℝ}
    (hM : ∀ s ∈ upper, ψ s ≤ M * s.2) (hP : ∀ s ∈ upper, 0 < ψ s → 0 ≤ graphOp f ψ s) :
    ∀ s ∈ upper, ψ s ≤ 0 := by
  wlog hM0 : 0 < M generalizing M
  · refine this (M := 1) (fun s hs => (hM s hs).trans ?_) one_pos
    have : 0 < s.2 := hs
    nlinarith
  have key : ∀ ε > 0, ∀ s ∈ upper, ψ s - ε * barr s ≤ 0 := by
    intro ε hε
    by_contra hc
    push Not at hc
    obtain ⟨s₀, hs₀, h₀⟩ := hc
    set φ : Plane → ℝ := fun s => ψ s + (-ε) * barr s with hφ
    have hcd : ∀ s ∈ upper, ContDiffAt ℝ 2 ψ s := fun s hs => hψ.contDiffAt (isOpen_upper.mem_nhds hs)
    have hφcd : ∀ s ∈ upper, ContDiffAt ℝ 2 φ s := fun s hs =>
      (hcd s hs).add (contDiffAt_const.mul (barr_cd s))
    set S : Set Plane := Icc (-(2 * M / ε)) (2 * M / ε) ×ˢ Icc (ε / M) (M / ε) with hS
    have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hSu : S ⊆ upper := fun s hs => lt_of_lt_of_le (by positivity) hs.2.1
    have hmem : ∀ s ∈ upper, 0 < φ s → s ∈ S := by
      intro s hs hp
      have hz : 0 < s.2 := hs
      have h1 : ε * (1 + s.2 ^ 2 + s.1 ^ 2 / 2) < M * s.2 := by
        have := hM s hs
        simp only [hφ, barr] at hp; linarith
      have p1 := mul_nonneg hε.le (sq_nonneg s.2)
      have p2 := mul_nonneg hε.le (sq_nonneg s.1)
      have h2 : ε / M ≤ s.2 := by rw [div_le_iff₀ hM0]; nlinarith
      have h3 : s.2 ≤ M / ε := by
        rw [le_div_iff₀ hε]
        by_contra h; push Not at h
        nlinarith
      have h4 : s.1 ^ 2 ≤ (2 * M / ε) ^ 2 := by
        have : ε * s.1 ^ 2 ≤ 2 * (M * s.2) := by nlinarith
        have h5 : M * s.2 ≤ M * (M / ε) := mul_le_mul_of_nonneg_left h3 hM0.le
        have h6 : s.1 ^ 2 ≤ 2 * (M * (M / ε)) / ε := by rw [le_div_iff₀ hε]; linarith
        have h7 : 2 * (M * (M / ε)) / ε = 2 * M ^ 2 / ε ^ 2 := by field_simp
        have h8 : (2 * M / ε) ^ 2 = 2 * M ^ 2 / ε ^ 2 + 2 * M ^ 2 / ε ^ 2 := by ring
        have h9 : 0 ≤ 2 * M ^ 2 / ε ^ 2 := by positivity
        linarith
      exact ⟨abs_le.1 (abs_le_of_sq_le_sq h4 (by positivity)), h2, h3⟩
    have h₀' : 0 < φ s₀ := by simp only [hφ]; linarith
    obtain ⟨s₁, hs₁, hmax⟩ := hSc.exists_isMaxOn ⟨s₀, hmem s₀ hs₀ h₀'⟩
      (fun s hs => (hφcd s (hSu hs)).continuousAt.continuousWithinAt)
    have hu₁ := hSu hs₁
    have hpos : 0 < φ s₁ := h₀'.trans_le (hmax (hmem s₀ hs₀ h₀'))
    have hloc : IsLocalMax φ s₁ := by
      filter_upwards [isOpen_upper.mem_nhds hu₁] with s hs
      by_cases h : 0 < φ s
      · exact hmax (hmem s hs h)
      · exact (not_lt.1 h).trans hpos.le
    have h1 := graphOp_nonpos_of_max (hq s₁ hu₁) (hφcd s₁ hu₁) hloc
    have h2 : graphOp f φ s₁ = graphOp f ψ s₁ + (-ε) * graphOp f barr s₁ := by
      rw [← graphOp_smul f (barr_cd s₁)]
      exact graphOp_add f (hcd s₁ hu₁) (contDiffAt_const.mul (barr_cd s₁))
    have hψpos : 0 < ψ s₁ := by
      have hb : 0 < barr s₁ := by unfold barr; positivity
      have := mul_pos hε hb
      simp only [hφ] at hpos; linarith
    have h3 := hP s₁ hu₁ hψpos
    have h4 := graphOp_barr hu₁ (hq s₁ hu₁)
    nlinarith
  intro s hs
  have hb : 0 < barr s := by unfold barr; positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := key (δ / barr s) (by positivity) s hs
  rw [div_mul_cancel₀ _ hb.ne'] at this
  linarith

/-! ### Small solutions -/

lemma SmallSol.K_nonneg {K : ℝ} {e : ℝ → ℝ × ℝ} {f : Plane → ℝ × ℝ} (h : SmallSol K e f) :
    0 ≤ K := (abs_nonneg _).trans (h.d1 (0, 1) (show (0:ℝ) < 1 by norm_num) 0).1

lemma SmallSol.qq_le {K : ℝ} {e : ℝ → ℝ × ℝ} {f : Plane → ℝ × ℝ} (h : SmallSol K e f)
    (hK : K ≤ 1 / 100) (s : Plane) (hs : s ∈ upper) (a b : Fin 2) : |qq f a b s| ≤ 1 / 100 := by
  have h0 := h.K_nonneg
  obtain ⟨a1, a2⟩ := h.d1 s hs a
  obtain ⟨b1, b2⟩ := h.d1 s hs b
  have m : ∀ x y : ℝ, |x| ≤ K → |y| ≤ K → |x * y| ≤ 1 / 100 := fun x y hx hy => by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have c1 := abs_le.1 (m _ _ a1 b2)
  have c2 := abs_le.1 (m _ _ a2 b1)
  unfold qq
  rw [abs_le]; constructor <;> linarith

lemma SmallSol.cd_fu {K : ℝ} {e : ℝ → ℝ × ℝ} {f : Plane → ℝ × ℝ} (h : SmallSol K e f) :
    ContDiffOn ℝ 2 (fu f) upper := h.smooth.fst

lemma SmallSol.cd_fv {K : ℝ} {e : ℝ → ℝ × ℝ} {f : Plane → ℝ × ℝ} (h : SmallSol K e f) :
    ContDiffOn ℝ 2 (fv f) upper := h.smooth.snd

lemma graphOp_const (f : Plane → ℝ × ℝ) (c : ℝ) (s : Plane) : graphOp f (fun _ => c) s = 0 := by
  have h : ∀ a, pd a (fun _ : Plane => c) = fun _ => 0 := fun a => by ext s; simp [pd]
  have h' : ∀ a, pd a (fun _ : Plane => (0:ℝ)) = fun _ => 0 := fun a => by ext s; simp [pd]
  unfold graphOp
  simp [h, h']

/-- A component of a small solution is bounded by the size of its edge value. -/
lemma component_le {K : ℝ} {f : Plane → ℝ × ℝ} {w : Plane → ℝ} {c : ℝ → ℝ}
    (hq : ∀ s ∈ upper, ∀ a b, |qq f a b s| ≤ 1 / 100) (hw : ContDiffOn ℝ 2 w upper)
    (hP : ∀ s ∈ upper, graphOp f w s = 0) (ht : ∀ s ∈ upper, |w s - c s.1| ≤ K * s.2)
    (hc : ∀ y, |c y| ≤ K) : ∀ s ∈ upper, |w s| ≤ K := by
  have main : ∀ δ : ℝ, |δ| = 1 → ∀ s ∈ upper, δ * w s + -K ≤ 0 := by
    intro δ hδ
    refine comparison hq ((contDiffOn_const.mul hw).add contDiffOn_const) (M := K) ?_ ?_
    · intro s hs
      have h1 : δ * w s ≤ |w s| := by
        calc _ ≤ |δ * w s| := le_abs_self _
          _ = _ := by rw [abs_mul, hδ, one_mul]
      have h2 : |w s| ≤ |w s - c s.1| + |c s.1| := by
        simpa using abs_add_le (w s - c s.1) (c s.1)
      linarith [ht s hs, hc s.1]
    · intro s hs _
      have hcd := hw.contDiffAt (isOpen_upper.mem_nhds hs)
      rw [graphOp_add f (contDiffAt_const.mul hcd) contDiffAt_const, graphOp_smul f hcd,
        hP s hs, graphOp_const]
      simp
  intro s hs
  have h1 := main 1 (by simp) s hs
  have h2 := main (-1) (by simp) s hs
  rw [abs_le]; constructor <;> linarith

/-- **Piece B0.** -/
theorem pieceBdd : PieceBdd := by
  refine ⟨1 / 100, by norm_num, fun K hK e f he hf s hs => ?_⟩
  have hq := hf.qq_le hK
  have h1 := component_le (w := fu f) (c := fun y => (e y).1) hq hf.cd_fu
    (fun s hs => (hf.eq s hs).1) (fun s hs => (norm_fst_le _).trans (hf.trace s hs))
    (fun y => (norm_fst_le _).trans (he.small y)) s hs
  have h2 := component_le (w := fv f) (c := fun y => (e y).2) hq hf.cd_fv
    (fun s hs => (hf.eq s hs).2) (fun s hs => (norm_snd_le _).trans (hf.trace s hs))
    (fun y => (norm_snd_le _).trans (he.small y)) s hs
  exact max_le h1 h2

end CleanHRT
