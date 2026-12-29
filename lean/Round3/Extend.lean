import Round3.Defs

/-! # Extending time data to an acausal slice -/

open Filter Topology Set
noncomputable section
namespace CleanHRT

/-- Euclidean distance of two points of space. -/
def ed (p q : Space) : ℝ := √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2)

/-- Time data on any set, Lipschitz with constant `k < 1`, extend to an acausal slice. -/
theorem extend_slice {A : Set Space} {t : Space → ℝ} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1)
    (H : ∀ p ∈ A, ∀ q ∈ A, |t p - t q| ≤ k * ed p q) :
    ∃ σ : Space → ℝ, IsAcausalSlice σ ∧ ∀ p ∈ A, σ p = t p := by
  let e : Space → EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
  have hd : ∀ p q, dist (e p) (e q) = ed p q := fun p q => by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
    rfl
  have L : LipschitzOnWith ⟨k, hk0⟩ (fun x : EuclideanSpace ℝ (Fin 3) => t x.ofLp) (e '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [hd, Real.dist_eq]
    exact H p hp q hq
  obtain ⟨F, hF, hE⟩ := L.extend_real
  have hF' : ∀ p q, |F (e p) - F (e q)| ≤ k * ed p q := fun p q => by
    have := hF.dist_le_mul (e p) (e q)
    rwa [hd, Real.dist_eq] at this
  refine ⟨fun p => F (e p), ⟨fun p q _ _ hne => ?_, ?_⟩, fun p hp => (hE ⟨p, hp, rfl⟩).symm⟩
  · have h1 := hF' p q
    have h2 : 0 < (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
      by_contra hc
      refine hne (funext fun i => ?_)
      have a0 := sq_nonneg (p 0 - q 0); have a1 := sq_nonneg (p 1 - q 1)
      have a2 := sq_nonneg (p 2 - q 2)
      fin_cases i
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (p 0 - q 0) ^ 2 = 0))
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (p 1 - q 1) ^ 2 = 0))
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (p 2 - q 2) ^ 2 = 0))
    have h3 : 0 < ed p q := Real.sqrt_pos.2 h2
    have h4 : ed p q ^ 2 = _ := Real.sq_sqrt h2.le
    rw [← h4]
    refine sq_lt_sq.2 ?_
    rw [abs_of_pos h3]
    exact h1.trans_lt (by nlinarith)
  · have h1 : Tendsto (fun p : Space => (1 - k) * ‖p‖ - |F (e 0)|)
        (cocompact Space ⊓ 𝓟 {p | 0 ≤ p 2}) atTop :=
      tendsto_atTop_add_const_right _ _
        (((tendsto_norm_cocompact_atTop).const_mul_atTop (by linarith)).mono_left inf_le_left)
    refine tendsto_atTop_mono (fun p => ?_) h1
    have h2 : ‖p‖ ≤ √((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
      refine Real.le_sqrt_of_sq_le ?_
      rw [Real.norm_eq_abs, sq_abs]
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    have h3 := hF' p 0
    have h4 : ed p 0 = √((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) := by simp [ed]
    rw [h4] at h3
    have h5 := abs_sub_abs_le_abs_sub (F (e p)) (F (e 0))
    show _ ≤ _ - |F (e p)|
    nlinarith

end CleanHRT
