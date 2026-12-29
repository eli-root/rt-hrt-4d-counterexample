import CleanSecond.RayD
import CleanSecond.RayF

/-! # Piece C: the light-ray surface `N(λ)` as a graph -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace Ray

lemma near_bdd {a : ℝ → ℝ} (ha : HasCompactSupport a) (δ : ℝ) :
    ∃ R, ∀ s ∈ upper, Near δ a s → rho s ≤ R := by
  obtain ⟨r, hr⟩ := ha.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨1 + (|r| + δ), fun s hs hn => ?_⟩
  obtain ⟨h1, h2⟩ := hn
  obtain ⟨x, hx, hd⟩ := Metric.mem_thickening_iff.1 h2
  have h3 : |x| ≤ r := by simpa using hr hx
  rw [Real.dist_eq] at hd
  have hz : 0 < s.2 := hs
  have h4 : |s.1| ≤ |r| + δ := by
    have := abs_add_le (s.1 - x) x
    rw [sub_add_cancel] at this
    linarith [le_abs_self r]
  have h5 : |s.2| ≤ |r| + δ := by
    rw [abs_of_pos hz]; linarith [abs_nonneg r]
  have : ‖s‖ ≤ |r| + δ := norm_prod_le_iff.2 ⟨h4, h5⟩
  unfold rho; linarith

lemma linear_fu (g : Fin 4 → ℝ → ℝ) (h : ℝ) (I : Finset (Fin 4)) :
    fu (Slope.linear g h 0 I) = lu (ext (added g I)) h := by
  funext s; simp [fu, Slope.linear, lu]
lemma linear_fv (g : Fin 4 → ℝ → ℝ) (h : ℝ) (I : Finset (Fin 4)) :
    fv (Slope.linear g h 0 I) = lu (ext (removed g I)) h := by
  funext s; simp [fv, Slope.linear, lu]

lemma nullPoint_eq {g : Fin 4 → ℝ → ℝ} {h : ℝ} {I : Finset (Fin 4)}
    (hQ : ContDiff ℝ 2 (ext (added g I))) (s : Plane) :
    nullPoint (baseGraph g h I) (affineShift g h I s) s
      = ofUV (uu (ext (added g I)) (TT (ext (removed g I)) (be (added g I)) h) h s)
          (vv (TT (ext (removed g I)) (be (added g I)) h) h s)
          (Psi (ext (added g I)) (TT (ext (removed g I)) (be (added g I)) h) h s).1
          (Psi (ext (added g I)) (TT (ext (removed g I)) (be (added g I)) h) h s).2 := by
  have hp (i) : pd i (baseGraph g h I) s = -h * pd i (ext (added g I)) s := pd_lu hQ h s i
  have hc : affineShift g h I s / (1 - pd 1 (baseGraph g h I) s / (2 * s.2) * affineShift g h I s)
      = -h * TT (ext (removed g I)) (be (added g I)) h s := by
    rw [hp, affineShift, TT, be, bq, mul_div_assoc]
    congr 2
    ring
  unfold nullPoint
  dsimp only
  rw [hc, hp, hp]
  unfold uu vv Psi psi NN gr baseGraph
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
  congr 1 <;> ring

end Ray

open Ray in
/-- **Piece C.** The deformed surface `N(λ)` is a `C¹` graph, `O(h³)`-close to the first-order
solution, with weights. -/
theorem rayGraph {g : Fin 4 → ℝ → ℝ} (_hg : Teeth g) {δ C : ℝ} (L : LinPack g δ C) : RayGraph g := by
  choose R hR using fun I => near_bdd (L.add I).compact δ
  set M : ℝ := 1 + C + ∑ I, |R I| with hM
  have hs0 : 0 ≤ ∑ I, |R I| := Finset.sum_nonneg fun I _ => abs_nonneg _
  have h1M : 1 ≤ M := by linarith [L.C0]
  have hCM : C ≤ M := by linarith
  have hRM (I) : R I ≤ M := by
    have := Finset.single_le_sum (f := fun I => |R I|) (fun I _ => abs_nonneg _) (Finset.mem_univ I)
    linarith [le_abs_self (R I), L.C0]
  set K : ℝ := 24 * M ^ 12 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨3072 * K ^ 9, by positivity, 1 / (10 * K ^ 3), by positivity, fun h hh I => ?_⟩
  have h0 : 0 < h := hh.1
  have hh2 : h ^ 2 * K ^ 6 ≤ 1 / 100 := by
    calc h ^ 2 * K ^ 6 ≤ (1 / (10 * K ^ 3)) ^ 2 * K ^ 6 := by have := hh.2.le; gcongr
      _ = 1 / 100 := by field_simp; norm_num
  have H := hyp_of (L.rem I) (L.add I) L.C0 (fun s => L.sep I I s) (hR I) h1M hCM (hRM I) h0 hh2
  refine ⟨nn (ext (added g I)) (TT (ext (removed g I)) (be (added g I)) h) h,
    fun s hs => H.nn_cd hs, fun ε _ => H.area (fun s _ => nullPoint_eq H.Q2 s) ε, fun s hs => ?_⟩
  rw [linear_fu, linear_fv]
  exact H.final hs

end CleanHRT

#print axioms CleanHRT.rayGraph
