import CleanExist.OdeProof
import CleanExist.LinSolver
import CleanExist.DataJets
import CleanExist.Nonlinear
import CleanExist.Ends
import CleanExist.ExtremalGraph
import CleanExist.ExtremalPatch
import CleanExist.RivalD
import CleanExist.Areas2
import CleanHRT.Candidate

/-!
# The hypothesis `HRTGraphsExist g` is a theorem

`hrtGraphsExist : Teeth g → HRTGraphsExist g`, and a stronger form `smallGraphs` for later use:
one constant for all heights and tilts, quantitative end bounds, and uniqueness.
"Least area" is obtained from uniqueness: every candidate has the same points as the graph.

Sources of the ideas.
* From E. Root's public proof (version 9, 25 Dec 2026), Section B: the graph equation, the weight
  `z²(1+y²+z²)^(-5/4)` with its barrier, and the form of the bounds. Section C: the barrier
  `1 - uv + y² + z²`, the comparison of a rival with the graph at its own `(y, z)`, and the matrix
  identity that handles folds. The comparison function and the end of the argument are new here.
* The slice `t = T(y, z)` in `CleanHRT.Candidate` belongs to the companion project.
* Existence does not follow that proof, which uses Hölder spaces and Schauder estimates. Here: the
  Fourier transform in `y`, `L¹` in frequency with a supremum in `z` inside, an explicit kernel for
  each frequency, and a contraction. Such `L¹`-in-frequency norms are standard for small-data
  problems in fluid equations. No systematic search for this use of them has been made.
Written by AI systems under the authors' direction.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

theorem linSolver_holds : LinSolver :=
  linSolver Ode.deriv_holds Ode.bounds Ode.resolvent Ode.linear

/-- Existence of small solutions, with one constant for all small heights and all tilts. -/
theorem pieceA : PieceA := nonlinearFromLinear linSolver_holds dataJets

theorem pieceD_holds : PieceD := pieceD pieceBdd patchEq

/-! ### Size of the edge data -/

lemma deriv_le_of_combo {φ : Fin 4 → ℝ → ℝ × ℝ} {B : ℝ} (hB : ∀ i y, ‖φ i y‖ ≤ B) (y : ℝ) :
    ‖∑ i, φ i y‖ ≤ 4 * B := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _i : Fin 4, B := Finset.sum_le_sum fun i _ => hB i y
    _ = _ := by simp

/-- Coefficient of tooth `i` in `(u, v)/h`. -/
def cf (τ : ℝ) (I : Finset (Fin 4)) (i : Fin 4) : ℝ × ℝ :=
  if i ∈ ({0, 1} : Finset (Fin 4)) \ I then (τ, -1)
  else if i ∈ ({2, 3} : Finset (Fin 4)) ∩ I then (-1, τ) else 0

lemma cf_norm {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (I : Finset (Fin 4)) (i : Fin 4) :
    ‖cf τ I i‖ ≤ 1 := by
  have h : |τ| ≤ 1 := by rw [abs_of_nonneg hτ.1]; exact hτ.2
  unfold cf
  split_ifs <;> simp [Prod.norm_def, h]

lemma edgeData_eq (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I : Finset (Fin 4)) :
    edgeData g h τ I = fun y => ∑ i, g i y • (h • cf τ I i) := by
  funext y
  have h0 : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
  have h2 : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
  have h3 : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
  have r : removed g I y = (if 0 ∈ I then 0 else g 0 y) + (if 1 ∈ I then 0 else g 1 y) := by
    unfold removed
    rw [Finset.sdiff_eq_filter, Finset.sum_filter, Finset.sum_pair (by decide)]
    simp only [ite_not]
  have a : added g I y = (if 2 ∈ I then g 2 y else 0) + (if 3 ∈ I then g 3 y else 0) := by
    unfold added
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter, Finset.sum_pair (by decide)]
  simp only [edgeData, uEdge, vEdge, r, a, Fin.sum_univ_four, cf, Finset.mem_sdiff,
    Finset.mem_inter, h0, h1, h2, h3, false_and, if_false]
  ext <;> by_cases i0 : (0 : Fin 4) ∈ I <;> by_cases i1 : (1 : Fin 4) ∈ I <;>
    by_cases i2 : (2 : Fin 4) ∈ I <;> by_cases i3 : (3 : Fin 4) ∈ I <;>
    simp [i0, i1, i2, i3] <;> ring

/-- The edge data and two derivatives are `O(h)`, with support in a fixed interval. -/
lemma edgeData_bounds {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) :
    ∃ A > 0, ∃ R : ℝ, ∀ h ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ I : Finset (Fin 4),
      EdgeOK (A * h) (edgeData g h τ I) ∧ (∀ y, ‖deriv (edgeData g h τ I) y‖ ≤ A * h) ∧
      (∀ y, ‖deriv (deriv (edgeData g h τ I)) y‖ ≤ A * h) ∧
      ∀ y, R < |y| → edgeData g h τ I y = 0 := by
  have hd : ∀ i, ContDiff ℝ ∞ (deriv (g i)) := fun i =>
    (contDiff_infty_iff_deriv.1 (hg.smooth i)).2
  have hdd : ∀ i, ContDiff ℝ ∞ (deriv (deriv (g i))) := fun i =>
    (contDiff_infty_iff_deriv.1 (hd i)).2
  have b : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → ∃ C, ∀ y, ‖φ y‖ ≤ C :=
    fun φ h1 h2 => h2.exists_bound_of_continuous h1
  choose A0 hA0 using fun i => b _ (hg.smooth i).continuous (hg.compact i)
  choose A1 hA1 using fun i => b _ (hd i).continuous (hg.compact i).deriv
  choose A2 hA2 using fun i => b _ (hdd i).continuous (hg.compact i).deriv.deriv
  choose R hR using fun i => (hg.compact i).isBounded.subset_closedBall (0 : ℝ)
  set A := ∑ i, (|A0 i| + |A1 i| + |A2 i|) + 1 with hA
  have le : ∀ i, |A0 i| + |A1 i| + |A2 i| ≤ A := fun i => by
    have := Finset.single_le_sum (f := fun i => |A0 i| + |A1 i| + |A2 i|)
      (fun j _ => by positivity) (Finset.mem_univ i)
    linarith
  have hA1' : 0 < A := by positivity
  refine ⟨4 * A, by positivity, ∑ i, |R i|, fun h hh τ hτ I => ?_⟩
  have hc : ∀ i, ‖h • cf τ I i‖ ≤ h := fun i => by
    rw [norm_smul, Real.norm_of_nonneg hh.1.le]
    exact mul_le_of_le_one_right hh.1.le (cf_norm hτ I i)
  have hbd : ∀ (φ : Fin 4 → ℝ → ℝ), (∀ i y, ‖φ i y‖ ≤ A) → ∀ y,
      ‖∑ i, φ i y • (h • cf τ I i)‖ ≤ 4 * A * h := fun φ hφ y => by
    have := deriv_le_of_combo (φ := fun i y => φ i y • (h • cf τ I i)) (B := A * h)
      (fun i y => by
        rw [norm_smul]; exact mul_le_mul (hφ i y) (hc i) (norm_nonneg _) hA1'.le) y
    linarith
  have e0 := edgeData_eq g h τ I
  have dsum : ∀ (φ : Fin 4 → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (φ i)) →
      deriv (fun y => ∑ i, φ i y • (h • cf τ I i)) = fun y => ∑ i, deriv (φ i) y • (h • cf τ I i) :=
    fun φ hφ => by
      funext y
      exact (HasDerivAt.fun_sum fun i _ => (((hφ i).differentiable (by simp)) y).hasDerivAt.smul_const
        (h • cf τ I i)).deriv
  have e1 : deriv (edgeData g h τ I) = fun y => ∑ i, deriv (g i) y • (h • cf τ I i) := by
    rw [e0]; exact dsum g hg.smooth
  have e2 : deriv (deriv (edgeData g h τ I)) = fun y => ∑ i, deriv (deriv (g i)) y • (h • cf τ I i) := by
    rw [e1]; exact dsum _ hd
  have zero : ∀ y, ∑ i, |R i| < |y| → edgeData g h τ I y = 0 := fun y hy => by
    rw [e0]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : g i y = 0 := by
      by_contra hne
      have h1 := hR i (subset_tsupport _ hne)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
      have h2 := Finset.single_le_sum (f := fun i => |R i|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
      have := le_abs_self (R i)
      linarith
    simp [this]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, zero⟩
  · rw [e0]
    exact ContDiff.sum fun i _ => (hg.smooth i).smul contDiff_const
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) (∑ i, |R i|)) fun y hy => ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    by_contra hlt
    exact hy (zero y (not_le.1 hlt))
  · intro y; rw [e0]
    exact hbd g (fun i y => (hA0 i y).trans (by
      have := le i; have := le_abs_self (A0 i); have := abs_nonneg (A1 i)
      have := abs_nonneg (A2 i); linarith)) y
  · intro y; rw [e1]
    exact hbd _ (fun i y => (hA1 i y).trans (by
      have := le i; have := le_abs_self (A1 i); have := abs_nonneg (A0 i)
      have := abs_nonneg (A2 i); linarith)) y
  · intro y; rw [e2]
    exact hbd _ (fun i y => (hA2 i y).trans (by
      have := le i; have := le_abs_self (A2 i); have := abs_nonneg (A0 i)
      have := abs_nonneg (A1 i); linarith)) y

lemma SmallSol.mono {K K' : ℝ} {e f} (h : SmallSol K e f) (hK : K ≤ K') : SmallSol K' e f where
  smooth := h.smooth
  eq := h.eq
  d1 s hs a := ⟨(h.d1 s hs a).1.trans hK, (h.d1 s hs a).2.trans hK⟩
  dz s hs := by
    have : 0 < s.2 := hs
    have h2 : K * (s.2 / (1 + s.2)) ≤ K' * (s.2 / (1 + s.2)) := by gcongr
    exact ⟨(h.dz s hs).1.trans h2, (h.dz s hs).2.trans h2⟩
  d2 s hs a b := by
    have : 0 < s.2 := hs
    have h2 : K / (1 + s.2) ≤ K' / (1 + s.2) := by gcongr
    exact ⟨(h.d2 s hs a b).1.trans h2, (h.d2 s hs a b).2.trans h2⟩
  trace s hs := by
    have : 0 < s.2 := hs
    exact (h.trace s hs).trans (by gcongr)

/-- **Strong form.** For given teeth there are constants `C, h₀` such that at every height
`h < h₀`, every tilt `τ ∈ [0, 1]` and every region there is a small solution with all bounds
`O(h)`, end bounds `O(h)`, extremal, and equal as a set to every competing surface. -/
theorem smallGraphs {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) :
    ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, C * h ≤ 1 / 100 ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ I : Finset (Fin 4), ∃ f, SmallSol (C * h) (edgeData g h τ I) f ∧
        IsExtremal (graphSurface f) ∧
        (∀ s ∈ upper, ‖f s - edgeExt g h τ I s‖ ≤ C * h * endWeight s ∧
          ‖fderiv ℝ (fun s' => f s' - edgeExt g h τ I s') s‖ ≤ C * h * endWeight s / s.2) ∧
        ∀ S, IsCandidate (edge g h τ I) S → S.carrier = (graphSurface f).carrier := by
  obtain ⟨CA, CA0, hA, hA0, HA⟩ := pieceA g hg
  obtain ⟨A, A0, R, HE⟩ := edgeData_bounds hg
  obtain ⟨KB, KB0, HB⟩ := pieceBStrong
  obtain ⟨CB, HB⟩ := HB R
  obtain ⟨KC, KC0, HC⟩ := pieceC
  obtain ⟨KD, KD0, HD⟩ := pieceD_holds
  set L := max CA A with hL
  have L0 : 0 < L := lt_max_of_lt_left CA0
  set C := L * (|CB| + 1) with hC
  have hLC : L ≤ C := by rw [hC]; nlinarith [abs_nonneg CB]
  have C0 : 0 < C := L0.trans_le hLC
  set K := min (min KB KC) (min KD (1 / 100)) with hK
  have K0 : 0 < K := lt_min (lt_min KB0 KC0) (lt_min KD0 (by norm_num))
  refine ⟨C, C0, min (min hA 1) (K / C), lt_min (lt_min hA0 one_pos) (by positivity),
    fun h hh => ?_⟩
  have h1 : h < hA := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : h < 1 := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : C * h ≤ K := by
    have := hh.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ C0] at this; linarith
  have hLh : L * h ≤ C * h := mul_le_mul_of_nonneg_right hLC hh.1.le
  refine ⟨h3.trans ((min_le_right _ _).trans (min_le_right _ _)), fun τ hτ I => ?_⟩
  obtain ⟨f, hf⟩ := HA h ⟨hh.1, h1⟩ τ hτ I
  obtain ⟨E1, E2, E3, E4⟩ := HE h ⟨hh.1, h2⟩ τ hτ I
  have hfL : SmallSol (L * h) (edgeData g h τ I) f :=
    hf.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.1.le)
  have hAL : A * h ≤ L * h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh.1.le
  have E1' : EdgeOK (L * h) (edgeData g h τ I) := ⟨E1.smooth, E1.compact, fun y => (E1.small y).trans hAL⟩
  have hLK : L * h ≤ K := hLh.trans h3
  refine ⟨f, hf.mono ((mul_le_mul_of_nonneg_right (le_max_left _ _) hh.1.le).trans hLh),
    HC _ (hLK.trans ((min_le_left _ _).trans (min_le_right _ _))) _ _ hfL, fun s hs => ?_,
    fun S hS => HD _ (hLK.trans ((min_le_right _ _).trans (min_le_left _ _))) _ _ E1' hfL S hS⟩
  have hs' : 0 < s.2 := hs
  have hw : 0 ≤ endWeight s := by unfold endWeight; positivity
  have hle : CB * (L * h) ≤ C * h := by
    have : CB ≤ |CB| + 1 := (le_abs_self _).trans (by linarith)
    calc CB * (L * h) ≤ (|CB| + 1) * (L * h) :=
          mul_le_mul_of_nonneg_right this (mul_nonneg L0.le hh.1.le)
      _ = _ := by rw [hC]; ring
  obtain ⟨t1, t2⟩ := HB (L * h) ⟨mul_pos L0 hh.1, hLK.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    _ _ E1' (fun y => (E2 y).trans hAL) (fun y => (E3 y).trans hAL) E4 hfL s hs
  rw [extRef_edgeData] at t1 t2
  exact ⟨t1.trans (mul_le_mul_of_nonneg_right hle hw), t2.trans (by gcongr)⟩

lemma SmallSol.slope {K : ℝ} {e f} (h : SmallSol K e f) (hK : K ≤ 1 / 100) :
    ∀ s ∈ upper, ‖fderiv ℝ f s‖ ≤ 1 / 10 := by
  intro s hs
  have hd : DifferentiableAt ℝ f s :=
    (h.smooth.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hs)).differentiableAt
      (by norm_num)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (h.d1 s hs 0).1
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  have hu : ∀ w, (fderiv ℝ f s w).1 = fderiv ℝ (fu f) s w := fun w => by
    have := (hd.hasFDerivAt.fst).fderiv
    change _ = fderiv ℝ (fun s => (f s).1) s w
    rw [this]; rfl
  have hv : ∀ w, (fderiv ℝ f s w).2 = fderiv ℝ (fv f) s w := fun w => by
    have := (hd.hasFDerivAt.snd).fderiv
    change _ = fderiv ℝ (fun s => (f s).2) s w
    rw [this]; rfl
  have key : ∀ φ : Plane → ℝ, (∀ a, |pd a φ s| ≤ K) → |fderiv ℝ φ s w| ≤ 1 / 10 * ‖w‖ := by
    intro φ hφ
    have e : w = w.1 • pbasis 0 + w.2 • pbasis 1 := by ext <;> simp [pbasis]
    have e2 : fderiv ℝ φ s w = w.1 * pd 0 φ s + w.2 * pd 1 φ s := by
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul]; rfl
    rw [e2]
    have a1 : |w.1| ≤ ‖w‖ := norm_fst_le w
    have a2 : |w.2| ≤ ‖w‖ := norm_snd_le w
    calc _ ≤ |w.1| * |pd 0 φ s| + |w.2| * |pd 1 φ s| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖w‖ * K + ‖w‖ * K := by gcongr <;> [exact hφ 0; exact hφ 1]
      _ ≤ _ := by nlinarith [norm_nonneg w]
  rw [Prod.norm_def, max_le_iff, hu, hv]
  exact ⟨key _ fun a => (h.d1 s hs a).1, key _ fun a => (h.d1 s hs a).2⟩

/-- Part 1 of the hypothesis is a theorem. -/
theorem extremalGraphsExist {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) : ExtremalGraphsExist g := by
  obtain ⟨C, _, h₀, h0, H⟩ := smallGraphs hg
  refine ⟨h₀, h0, fun h hh => ⟨1, one_pos, fun τ hτ I _ => ?_⟩⟩
  obtain ⟨hC, H⟩ := H h hh
  obtain ⟨f, h1, h2, h3, _⟩ := H τ hτ I
  exact ⟨f, h1.smooth, h2, h1.slope hC, C * h, h3⟩

/-- Part 2 of the hypothesis is a theorem. -/
theorem extremalGraphsLeast {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) : ExtremalGraphsLeast g := by
  obtain ⟨C, _, h₀, h0, H⟩ := smallGraphs hg
  refine ⟨h₀, h0, fun h hh => ⟨1, one_pos, fun τ hτ I _ f' hf' => ?_⟩⟩
  obtain ⟨_, H⟩ := H h hh
  obtain ⟨f, _, _, _, h4⟩ := H τ hτ I
  refine isLeast_of_carrier (hf'.smooth.differentiableOn (by norm_num)) fun S hS => ?_
  rw [h4 S hS, h4 _ (hf'.isCandidate hg)]

/-- **The hypothesis of the main theorem holds for all teeth.** -/
theorem hrtGraphsExist {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) : HRTGraphsExist g :=
  ⟨extremalGraphsExist hg, extremalGraphsLeast hg⟩

end CleanHRT
