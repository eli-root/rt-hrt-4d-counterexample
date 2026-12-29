import CleanExist.ExtremalDiv

/-!
# The pointwise extremal equation of a patch

`patchEq`: every patch of a spacelike extremal surface satisfies the extremal equation
`adj(γ)^{ij} φ_ij + b^j φ_j = -(2/z) det γ ∂_z` in the four flat components.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT.Extremal

/-- The tangential coefficients of the extremal equation. -/
def bb (φ : Plane → Bulk) (s : Plane) (i : Fin 2) : ℝ :=
  √(fdet φ s) * φ s 3 ^ 2 * (pd 0 (cf φ i 0) s + pd 1 (cf φ i 1) s)

lemma pd_add {f g : Plane → ℝ} {s : Plane} (hf : DifferentiableAt ℝ f s)
    (hg : DifferentiableAt ℝ g s) (i : Fin 2) :
    pd i (fun x => f x + g x) s = pd i f s + pd i g s := by
  unfold pd
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]; rfl

/-- The bracket, expanded and cleared of roots. -/
lemma brk_expand {φ : Plane → Bulk} {s : Plane} (h : ContDiffAt ℝ 2 φ s) (hd : 0 < fdet φ s)
    (hz : 0 < φ s 3) (μ : Fin 4) :
    √(fdet φ s) * φ s 3 ^ 2 * brk φ μ s
      = fgram φ s 1 1 * ddc φ μ 0 0 s - 2 * fgram φ s 0 1 * ddc φ μ 0 1 s
        + fgram φ s 0 0 * ddc φ μ 1 1 s
        + (bb φ s 0 * pd 0 (fun s' => φ s' μ) s + bb φ s 1 * pd 1 (fun s' => φ s' μ) s)
        + if μ = 3 then 2 * fdet φ s / φ s 3 else 0 := by
  have c := fun i j => (cf_contDiffAt h hd hz i j).differentiableAt (by norm_num)
  have p := fun i => pd_differentiable (comp_contDiffAt h μ) i
  have e : ∀ j, pd j (mom φ μ j) s
      = (pd j (cf φ 0 j) s * pd 0 (fun s' => φ s' μ) s + cf φ 0 j s * pd j (pd 0 fun s' => φ s' μ) s)
      + (pd j (cf φ 1 j) s * pd 1 (fun s' => φ s' μ) s
        + cf φ 1 j s * pd j (pd 1 fun s' => φ s' μ) s) := fun j => by
    unfold mom
    rw [pd_add ((c 0 j).fun_mul (p 0)) ((c 1 j).fun_mul (p 1)), pd_mul (c 0 j) (p 0), pd_mul (c 1 j) (p 1)]
  have hw := (Real.sqrt_pos.2 hd).ne'
  have hw2 : fdet φ s = √(fdet φ s) ^ 2 := (Real.sq_sqrt hd.le).symm
  have hz' := hz.ne'
  rw [brk, e, e, ← pd_comm (comp_contDiffAt h μ)]
  have q : (if μ = 3 then 2 * fdet φ s / φ s 3 else 0)
      = √(fdet φ s) * φ s 3 ^ 2 * (if μ = 3 then 2 * √(fdet φ s) / φ s 3 ^ 3 else 0) := by
    split_ifs
    · nth_rw 1 [hw2]; field_simp
    · simp
  rw [q]
  generalize (if μ = 3 then 2 * √(fdet φ s) / φ s 3 ^ 3 else 0) = Q
  have r : ∀ i j, cf φ i j s = adjG φ i j s / (√(fdet φ s) * φ s 3 ^ 2) := fun _ _ => rfl
  simp only [bb, r, ddc]
  simp only [adjG]
  clear q hw2
  generalize √(fdet φ s) = w at *
  simp
  field_simp
  ring

lemma fdet_pos {S : Surface} (hS : IsSpacelikeSurface S) (n : ℕ) {s : Plane} (hs : s ∈ S.D n) :
    0 < fdet (S.φ n) s := by
  have hz := hS.bulk n s hs
  have h := (hS.spacelike n s hs).2
  have e : gram (S.φ n) s 0 0 * gram (S.φ n) s 1 1 - gram (S.φ n) s 0 1 ^ 2
      = fdet (S.φ n) s / (S.φ n s 3 ^ 2) ^ 2 := by
    simp only [gram, adsInner, fdet, fgram]; field_simp
  rw [e] at h
  exact (div_pos_iff_of_pos_right (by positivity)).1 h

/-- **Pointwise extremal equation.** -/
theorem patchEq : PatchEq := by
  intro S hS hE n s hs
  have hD := hS.isOpen_dom n
  have hd := fdet_pos hS n hs
  have hz := hS.bulk n s hs
  refine ⟨bb (S.φ n) s, fun μ => ?_⟩
  have h0 := brk_eq_zero hD (hS.smooth n) (hS.bulk n) (fun s hs => fdet_pos hS n hs) (hE n) μ s hs
  have h1 := brk_expand ((hS.smooth n).contDiffAt (hD.mem_nhds hs)) hd hz μ
  rw [h0, mul_zero] at h1
  split_ifs at h1 ⊢
  · linear_combination -h1
  · linear_combination -h1

end CleanHRT.Extremal

/-- **Pointwise extremal equation** of the patches of an extremal surface. -/
theorem CleanHRT.patchEq : CleanHRT.PatchEq := CleanHRT.Extremal.patchEq
