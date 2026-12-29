import CleanHRT.Far
import CleanHRT.Comparison

/-! Uniform cancellation when only one profile is close to the evaluation point. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace Tilt
open Slope

variable {g : Fin 4 → ℝ → ℝ}

lemma separated_scale (hg : Teeth g) :
    ∃ δ > 0, Pairwise (fun i j => Disjoint (Metric.thickening δ (tsupport (g i)))
      (Metric.thickening δ (tsupport (g j)))) := by
  suffices H : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j →
      Disjoint (Metric.thickening δ (tsupport (g i))) (Metric.thickening δ (tsupport (g j))) by
    obtain ⟨d,h,hd⟩ := (H.and self_mem_nhdsWithin).exists
    exact ⟨d,hd,fun i j => h i j⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases e : i = j
  · exact .of_forall fun _ h => (h e).elim
  obtain ⟨d,hd,h⟩ := (hg.separated e).exists_thickenings (hg.compact i) (isClosed_tsupport _)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)] with δ t
  exact fun _ => h.mono (Metric.thickening_mono (le_of_lt t) _) (Metric.thickening_mono (le_of_lt t) _)

lemma slope_bounds (hg : Teeth g) :
    ∃ B ≥ 0, ∀ s ∈ upper,
      (∀ i j, |pd j (ext (g i)) s| ≤ B) ∧
      ∃ k, ∀ i, i ≠ k → ∀ j, |pd j (ext (g i)) s| ≤ B*s.2^2*decay s := by
  obtain ⟨δ,hd,h⟩ := separated_scale hg
  choose C hC hF using fun i => pd_far (hg.smooth i) (hg.compact i) hd
  choose D hD _ hG using fun i => ext_bounds (hg.smooth i) (hg.compact i)
  obtain ⟨B,hB⟩ := (finite_range fun i => max (C i) (D i)).bddAbove
  have cb i : C i ≤ B := (le_max_left _ _).trans (hB (mem_range_self i))
  have db i : D i ≤ B := (le_max_right _ _).trans (hB (mem_range_self i))
  refine ⟨B,(hC 0).trans (cb _),fun s hs => ⟨fun i j => ?_,?_⟩⟩
  · have p : ‖pbasis j‖ = 1 := by fin_cases j <;> simp [pbasis,Prod.norm_def]
    exact ((fderiv ℝ (ext (g i)) s).le_opNorm (pbasis j)).trans (by rw [p,mul_one]; exact (hG i s).trans (db i))
  have e : ∃ k, ∀ i, i ≠ k → s.1 ∉ Metric.thickening δ (tsupport (g i)) := by
    by_cases H : ∃ i, s.1 ∈ Metric.thickening δ (tsupport (g i))
    · obtain ⟨k,hk⟩ := H
      exact ⟨k,fun i hi => disjoint_left.mp (h (Ne.symm hi)) hk⟩
    push Not at H
    exact ⟨0,fun i _ => H i⟩
  obtain ⟨k,hk⟩ := e
  exact ⟨k,fun i hi j => (hF i s hs (hk i hi) j).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cb i) (sq_nonneg _)) (decay_pos s).le)⟩

def pick (I : Finset (Fin 4)) (v : Fin 4 → X) : X :=
  (if 0 ∈ I then 0 else v 0) + (if 1 ∈ I then 0 else v 1) +
  (if 2 ∈ I then v 2 else 0) + (if 3 ∈ I then v 3 else 0)

def lone (k : Fin 4) (v : Fin 4 → X) (i : Fin 4) : X := if i = k then v i else 0

lemma balance (F : X → ℝ) (k : Fin 4) (v : Fin 4 → X) :
    Delta (fun I => F (pick I (lone k v))) = 0 := by
  fin_cases k <;> simp [Delta,pick,lone] <;> ring

lemma pick_bound {v : Fin 4 → X} {B : ℝ} (h : ∀ i j, |v i j| ≤ B) (I) (j) :
    |pick I v j| ≤ 4*B := by
  have h0 := (abs_nonneg _).trans (h 0 j)
  have p (i : Fin 4) (c : Prop) [Decidable c] : |(if c then v i else 0) j| ≤ B := by
    split
    · exact h i j
    simpa
  unfold pick
  rw [← ite_not (0 ∈ I), ← ite_not (1 ∈ I)]
  simp only [Pi.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (p _ _) (p _ _))) (p _ _))) (p _ _)).trans
    (by linarith))

lemma pick_sub (I) (u v : Fin 4 → X) : pick I (u-v) = pick I u - pick I v := by
  unfold pick
  simp only [Pi.sub_apply]
  split_ifs <;> abel

lemma delta_bound {F G : Finset (Fin 4) → ℝ} {M : ℝ}
    (h : ∀ I, |F I-G I| ≤ M) : |Delta F-Delta G| ≤ 10*M := by
  unfold Delta
  rw [abs_le]
  have e I := abs_le.mp (h I)
  constructor <;> linarith only [e {0,2},e {0,3},e {1,2},e {1,3},e {2,3},e {2},e {3},
    e {0,1},e {0,2,3},e {1,2,3}]

lemma signed_bound (v : Fin 4 → X) (k : Fin 4) {M : ℝ} (hm : 0 ≤ M)
    (hv : ∀ i j, |v i j| ≤ 1/40) (hf : ∀ i, i ≠ k → ∀ j, |v i j| ≤ M) :
    |Delta (fun I => area (pick I v))| ≤ 10*M := by
  have H i j : |lone k v i j| ≤ 1/40 := by
    unfold lone
    split
    · exact hv i j
    norm_num
  have H' i j : |(v-lone k v) i j| ≤ M := by
    simp only [lone,Pi.sub_apply]
    split
    · simpa
    · simpa using hf i (by assumption) j
  have sm (u : Fin 4 → X) (hu : ∀ i j, |u i j| ≤ 1/40) (I) : small (pick I u) := by
    have e j : |pick I u j| ≤ 1/10 := (pick_bound hu I j).trans (by norm_num)
    exact ⟨e _,e _,e _,e _⟩
  rw [← sub_zero (Delta _), ← balance area k v]
  refine delta_bound (fun I => ?_)
  have e j := pick_bound H' I j
  simp only [pick_sub,Pi.sub_apply] at e
  exact (G_diff (sm v hv I) (sm _ H I) (e 0) (e 1) (e 2) (e 3)).trans (by linarith)

end Tilt
end CleanHRT
