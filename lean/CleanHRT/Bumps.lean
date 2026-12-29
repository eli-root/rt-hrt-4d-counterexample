import CleanHRT.Overlap
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

def tooth (c : ℝ) : ContDiffBump c := ⟨1/4,1/2,by norm_num,by norm_num⟩
def bump (c : ℝ) : ℝ → ℝ := tooth c

lemma bump_smooth (c) : ContDiff ℝ ∞ (bump c) := (tooth c).contDiff
lemma bump_compact (c) : HasCompactSupport (bump c) := (tooth c).hasCompactSupport
lemma bump_nn (c x) : 0 ≤ bump c x := (tooth c).nonneg
lemma bump_le (c x) : bump c x ≤ 1 := (tooth c).le_one
lemma bump_center (c) : bump c c = 1 :=
  (tooth c).one_of_mem_closedBall (Metric.mem_closedBall_self (tooth c).rIn_pos.le)
lemma bump_loc {c x} (h : x ∈ tsupport (bump c)) : |x-c| ≤ 1/2 := by
  rw [bump, (tooth c).tsupport_eq, Metric.mem_closedBall,Real.dist_eq] at h
  exact h

lemma bump_ext_pos (c : ℝ) (s : Plane) (hs : s ∈ upper) : 0 < ext (bump c) s := by
  have hz : 0 < s.2 := hs
  have i := E_integrable P_int (bump_smooth c).continuous
    (B := 1) (fun y => by rw [abs_of_nonneg (bump_nn c y)]; exact bump_le _ _) s
  have cb := (bump_smooth c).continuous
  have cp := P_continuous
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (s.1-c)/s.2) (by fun_prop (disch := intro r; positivity)) i
    (fun r => mul_nonneg (P_nonneg _) (bump_nn _ _)) ?_
  rw [show s.1-s.2*((s.1-c)/s.2) = c by field_simp; ring,bump_center]
  positivity
end CleanHRT
