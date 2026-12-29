import CleanSecond.Iface
import CleanSecond.TiltContB
import CleanExist.OdeProof
import CleanExist.LinSolver
import CleanExist.DataJets
import CleanExist.RivalD
import CleanExist.EndsBdd
import CleanExist.ExtremalPatch
import CleanExist.Areas
import CleanHRT.Candidate

/-! # Continuity of the HRT graph in the tilt

`tiltCont : Teeth g → TiltCont g`. Every good graph is a candidate, hence by uniqueness (piece D)
equal to the constructed graph; the constructed graphs form a Lipschitz family.

The few facts needed from `CleanExist.Main` are proved again here under other names. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- Two graphs with the same points are equal. -/
theorem eq_of_carrier {f f' : Plane → ℝ × ℝ}
    (H : (graphSurface f).carrier = (graphSurface f').carrier) : ∀ s ∈ upper, f s = f' s := by
  intro s hs
  rw [carrier_graph, carrier_graph] at H
  obtain ⟨r, -, e⟩ : graphMap f s ∈ graphMap f' '' upper := H ▸ mem_image_of_mem _ hs
  have hr : r = s := by rw [← yz_graphMap f' r, e, yz_graphMap]
  subst hr
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [graphMap, ofUV, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  exact Prod.ext (by linarith) (by linarith)

/-- The edge data are admissible, of size `4h`. -/
theorem edgeOK_tilt {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {h τ : ℝ} (hh : 0 ≤ h)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (I : Finset (Fin 4)) : EdgeOK (4 * h) (edgeData g h τ I) := by
  have e : edgeData g h τ I = fun y => (∑ i, cU h τ I i * g i y, ∑ i, cV h τ I i * g i y) :=
    funext fun y => Prod.ext (uEdge_eq g h τ I y) (vEdge_eq g h τ I y)
  have hc : ∀ c : Fin 4 → ℝ, HasCompactSupport fun y => ∑ i, c i * g i y := fun c => by
    have h4 : (fun y => ∑ i, c i * g i y)
        = ((fun y => c 0 * g 0 y) + fun y => c 1 * g 1 y) + (fun y => c 2 * g 2 y)
          + fun y => c 3 * g 3 y := by
      funext y; simp [Fin.sum_univ_four]
    rw [h4]
    exact (((hg.compact 0).mul_left.add (hg.compact 1).mul_left).add
      (hg.compact 2).mul_left).add (hg.compact 3).mul_left
  have hs : ∀ c : Fin 4 → ℝ, ContDiff ℝ ∞ fun y => ∑ i, c i * g i y := fun c =>
    ContDiff.sum fun i _ => contDiff_const.mul (hg.smooth i)
  refine ⟨?_, ?_, fun y => ?_⟩
  · rw [e]; exact (hs _).prodMk (hs _)
  · rw [e]
    refine HasCompactSupport.of_support_subset_isCompact
      ((hc (cU h τ I)).isCompact.union (hc (cV h τ I)).isCompact) fun y hy => ?_
    by_contra hn
    rw [mem_union, not_or] at hn
    have h1 := image_eq_zero_of_notMem_tsupport hn.1
    have h2 := image_eq_zero_of_notMem_tsupport hn.2
    exact hy (Prod.ext h1 h2)
  · rw [e, Prod.norm_def, sup_le_iff]
    exact ⟨comb_le hg (abs_cU hh hτ I) y, comb_le hg (abs_cV hh hτ I) y⟩

/-- The bounds of a small solution may be weakened. -/
theorem smallSol_weaken {K K' : ℝ} {e f} (h : SmallSol K e f) (hK : K ≤ K') : SmallSol K' e f where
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

/-- Uniqueness and the Lipschitz family together. -/
theorem goodGraph_lipschitz {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) :
    ∃ h₀ > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ I : Finset (Fin 4), ∃ C' : ℝ,
      ∀ F : ℝ → Plane → ℝ × ℝ, (∀ τ ∈ Icc (0 : ℝ) 1, GoodGraph g h τ I (F τ)) →
        ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ upper, ∀ i,
          |pd i (fu (F τ)) s - pd i (fu (F 0)) s| ≤ C' * τ ∧
          |pd i (fv (F τ)) s - pd i (fv (F 0)) s| ≤ C' * τ := by
  obtain ⟨C, hC, h₁, hh₁, HF⟩ := smallFamily (linSolver Ode.deriv_holds Ode.bounds Ode.resolvent Ode.linear) dataJets hg
  obtain ⟨K₀, hK₀, HD⟩ := pieceD pieceBdd patchEq
  have hM : 0 < max C 4 := lt_max_of_lt_left hC
  refine ⟨min h₁ (K₀ / max C 4), by positivity, fun h hh I => ?_⟩
  have h0 : 0 < h := hh.1
  have h2 : h < h₁ := hh.2.trans_le (min_le_left _ _)
  have h4 : max C 4 * h ≤ K₀ := by
    have := (lt_div_iff₀ hM).1 (hh.2.trans_le (min_le_right _ _)); linarith
  obtain ⟨f, C', Hf⟩ := HF h ⟨h0, h2⟩ I
  refine ⟨C', fun F hF => ?_⟩
  have key : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ upper, F τ s = f τ s := fun τ hτ => by
    have hE := edgeOK_tilt hg h0.le hτ I
    have hE' : EdgeOK (max C 4 * h) (edgeData g h τ I) := ⟨hE.smooth, hE.compact, fun y =>
      (hE.small y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0.le)⟩
    have hS := smallSol_weaken (Hf τ hτ).1 (mul_le_mul_of_nonneg_right (le_max_left C 4) h0.le)
    exact eq_of_carrier (HD _ h4 _ _ hE' hS _ ((hF τ hτ).isCandidate hg))
  intro τ hτ s hs i
  have eu : ∀ τ ∈ Icc (0 : ℝ) 1, pd i (fu (F τ)) s = pd i (fu (f τ)) s := fun τ hτ =>
    pd_congr (fun t ht => congrArg Prod.fst (key τ hτ t ht)) hs i
  have ev : ∀ τ ∈ Icc (0 : ℝ) 1, pd i (fv (F τ)) s = pd i (fv (f τ)) s := fun τ hτ =>
    pd_congr (fun t ht => congrArg Prod.snd (key τ hτ t ht)) hs i
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [eu τ hτ, eu 0 m0, ev τ hτ, ev 0 m0]
  exact (Hf τ hτ).2 s hs i

/-- **Piece E.** -/
theorem tiltCont {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) : TiltCont g := by
  obtain ⟨h₀, hh₀, H⟩ := goodGraph_lipschitz hg
  refine ⟨h₀, hh₀, fun h hh I F hF s hs i => ?_⟩
  obtain ⟨C', H⟩ := H h hh I
  have lim : ∀ φ : ℝ → ℝ, (∀ τ ∈ Icc (0 : ℝ) 1, |φ τ - φ 0| ≤ C' * τ) →
      Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) := fun φ hφ => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun τ : ℝ => C' * τ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun τ : ℝ => C' * τ) (𝓝 0) (𝓝 (C' * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun τ => norm_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one' ℝ))] with τ h2 h3
    exact hφ τ ⟨le_of_lt h2, le_of_lt h3⟩
  exact ⟨lim (fun τ => pd i (fu (F τ)) s) fun τ hτ => (H F hF τ hτ s hs i).1,
    lim (fun τ => pd i (fv (F τ)) s) fun τ hτ => (H F hF τ hτ s hs i).2⟩

end CleanHRT

#print axioms CleanHRT.tiltCont
