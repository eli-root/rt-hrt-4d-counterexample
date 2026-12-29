import CleanExist.EndsExt

/-! # Piece B: the value bound -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- `|w - E| ≤ 24 D L z² ρ^(-5/4)`. -/
theorem value_bound {f : Plane → ℝ × ℝ} {w : Plane → ℝ} {c : ℝ → ℝ} {K R L : ℝ}
    (hq : ∀ s ∈ upper, ∀ a b, |qq f a b s| ≤ 1 / 1000) (hw : ContDiffOn ℝ 2 w upper)
    (hP : ∀ s ∈ upper, graphOp f w s = 0) (ht : ∀ s ∈ upper, |w s - c s.1| ≤ K * s.2)
    (hc : CompData R L c) : ∀ s ∈ upper, |w s - cext c s| ≤ 24 * (DR R * L) * endWeight s := by
  have hq' : ∀ s ∈ upper, ∀ a b, |qq f a b s| ≤ 1 / 100 := fun s hs a b =>
    (hq s hs a b).trans (by norm_num)
  have hDL : 0 ≤ DR R * L := mul_nonneg (DR_pos R).le hc.L_nonneg
  have main : ∀ δ : ℝ, |δ| = 1 → ∀ s ∈ upper,
      δ * w s + ((-δ) * cext c s + (-(24 * (DR R * L))) * endWeight s) ≤ 0 := by
    intro δ hδ
    refine comparison hq' ((contDiffOn_const.mul hw).add
      ((contDiff_const.mul hc.cd).add (contDiff_const.mul endWeight_cd)).contDiffOn)
      (M := K + 2 * L) ?_ ?_
    · intro s hs
      have h1 : δ * (w s - cext c s) ≤ |w s - cext c s| := by
        calc _ ≤ |δ * (w s - cext c s)| := le_abs_self _
          _ = _ := by rw [abs_mul, hδ, one_mul]
      have h2 : |w s - cext c s| ≤ |w s - c s.1| + |cext c s - c s.1| := by
        have := abs_sub (w s - c s.1) (cext c s - c s.1)
        simpa using this
      have h3 := hc.near hs
      have h4 := mul_nonneg hDL (mul_nonneg (sq_nonneg s.2) (rr_pos s).le)
      rw [← endWeight_eq] at h4
      linarith [ht s hs]
    · intro s hs _
      have hcd := hw.contDiffAt (isOpen_upper.mem_nhds hs)
      have hE : ContDiffAt ℝ 2 (cext c) s := hc.cd.contDiffAt
      have hW : ContDiffAt ℝ 2 endWeight s := endWeight_cd.contDiffAt
      rw [graphOp_add f (contDiffAt_const.mul hcd)
        ((contDiffAt_const.mul hE).add (contDiffAt_const.mul hW)),
        graphOp_add f (contDiffAt_const.mul hE) (contDiffAt_const.mul hW),
        graphOp_smul f hcd, graphOp_smul f hE, graphOp_smul f hW, hP s hs]
      have h1 : δ * graphOp f (cext c) s ≤ 6 * (DR R * L * endR s) := by
        calc _ ≤ |δ * graphOp f (cext c) s| := le_abs_self _
          _ = |graphOp f (cext c) s| := by rw [abs_mul, hδ, one_mul]
          _ ≤ _ := hc.graphOp_le hs (hq' s hs)
      have h2 := mul_le_mul_of_nonneg_left (graphOp_W hs (hq s hs)) hDL
      linarith
  intro s hs
  have h1 := main 1 (by simp) s hs
  have h2 := main (-1) (by simp) s hs
  rw [abs_le]; constructor <;> linarith

end CleanHRT
