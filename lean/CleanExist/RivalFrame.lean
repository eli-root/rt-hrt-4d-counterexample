import CleanExist.RivalJet
import CleanExist.Interface2

/-!
# Rivals, part 3: an orthonormal pair of curves through each point of an extremal surface
-/

open Filter Topology Set

noncomputable section
namespace CleanHRT.Rival

/-- Two curves in `C` through `p` with mink-orthonormal velocities `m1, m2` and accelerations
`h1, h2`, along which the extremal equation is a sum of second derivatives plus a first order term. -/
structure Frame (C : Set Bulk) (p : Bulk) (c1 c2 : ℝ → Bulk) (m1 m2 h1 h2 : Bulk) (β1 β2 : ℝ) :
    Prop where
  j1 : ∀ μ, J2 (fun t => c1 t μ) (p μ) (m1 μ) (h1 μ)
  j2 : ∀ μ, J2 (fun t => c2 t μ) (p μ) (m2 μ) (h2 μ)
  mem1 : ∀ᶠ t in 𝓝 (0 : ℝ), c1 t ∈ C
  mem2 : ∀ᶠ t in 𝓝 (0 : ℝ), c2 t ∈ C
  o11 : mink m1 m1 = 1
  o22 : mink m2 m2 = 1
  o12 : mink m1 m2 = 0
  eq : ∀ μ, h1 μ + h2 μ + (β1 * m1 μ + β2 * m2 μ) = if μ = 3 then -2 / p 3 else 0

theorem exists_frame (hp : PatchEq) {S : Surface} (hS : IsSpacelikeSurface S) (hE : IsExtremal S)
    {p : Bulk} (h : p ∈ S.carrier) :
    ∃ c1 c2 m1 m2 h1 h2 β1 β2, Frame S.carrier p c1 c2 m1 m2 h1 h2 β1 β2 := by
  obtain ⟨n, h'⟩ := mem_iUnion.1 h
  obtain ⟨s, hs, rfl⟩ := h'
  obtain ⟨b, hb⟩ := hp S hS hE n s hs
  have hz : 0 < S.φ n s 3 := hS.bulk n s hs
  obtain ⟨g1, g2⟩ := hS.spacelike n s hs
  have hφ : ContDiffAt ℝ 2 (S.φ n) s := (hS.smooth n).contDiffAt ((hS.isOpen_dom n).mem_nhds hs)
  have hμ : ∀ μ, ContDiffAt ℝ 2 (fun s' => S.φ n s' μ) s := fun μ => contDiffAt_pi.1 hφ μ
  have hd : ∀ i μ, pd i (fun s' => S.φ n s' μ) s = fderiv ℝ (S.φ n) s (pbasis i) μ := fun i μ => by
    have h1 := hasFDerivAt_pi'.1 (hφ.differentiableAt (by norm_num)).hasFDerivAt μ
    unfold pd; rw [h1.fderiv]; rfl
  have hA : 0 < fgram (S.φ n) s 0 0 := by
    have : gram (S.φ n) s 0 0 = fgram (S.φ n) s 0 0 / (S.φ n s 3) ^ 2 := rfl
    rw [this] at g1; exact (div_pos_iff_of_pos_right (by positivity)).1 g1
  have hD : 0 < fdet (S.φ n) s := by
    have : gram (S.φ n) s 0 0 * gram (S.φ n) s 1 1 - gram (S.φ n) s 0 1 ^ 2
        = fdet (S.φ n) s / (S.φ n s 3) ^ 4 := by
      simp only [gram, adsInner, fdet, fgram]; field_simp
    rw [this] at g2; exact (div_pos_iff_of_pos_right (by positivity)).1 g2
  have hAe : fgram (S.φ n) s 0 0 = mink (fun μ => pd 0 (fun s' => S.φ n s' μ) s)
      (fun μ => pd 0 (fun s' => S.φ n s' μ) s) := by simp only [hd]; rfl
  have hBe : fgram (S.φ n) s 0 1 = mink (fun μ => pd 0 (fun s' => S.φ n s' μ) s)
      (fun μ => pd 1 (fun s' => S.φ n s' μ) s) := by simp only [hd]; rfl
  have hCe : fgram (S.φ n) s 1 1 = mink (fun μ => pd 1 (fun s' => S.φ n s' μ) s)
      (fun μ => pd 1 (fun s' => S.φ n s' μ) s) := by simp only [hd]; rfl
  have hDe : fdet (S.φ n) s
    = fgram (S.φ n) s 0 0 * fgram (S.φ n) s 1 1 - fgram (S.φ n) s 0 1 ^ 2 := rfl
  have hmem : ∀ a c : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), S.φ n (s.1 + t * a, s.2 + t * c) ∈ S.carrier := by
    intro a c
    have h1 : Continuous fun t : ℝ => ((s.1 + t * a, s.2 + t * c) : Plane) := by fun_prop
    have h2 : ((s.1 + 0 * a, s.2 + 0 * c) : Plane) ∈ S.D n := by simpa using hs
    filter_upwards [h1.continuousAt.preimage_mem_nhds ((hS.isOpen_dom n).mem_nhds h2)] with t ht
    exact mem_iUnion.2 ⟨n, _, ht, rfl⟩
  simp only [ddc] at hb
  generalize hP0 : (fun μ => pd 0 (fun s' => S.φ n s' μ) s) = P0 at hAe hBe hCe
  generalize hP1 : (fun μ => pd 1 (fun s' => S.φ n s' μ) s) = P1 at hAe hBe hCe
  have hP0' : ∀ μ, pd 0 (fun s' => S.φ n s' μ) s = P0 μ := fun μ => congrFun hP0 μ
  have hP1' : ∀ μ, pd 1 (fun s' => S.φ n s' μ) s = P1 μ := fun μ => congrFun hP1 μ
  simp only [hP0', hP1'] at hb
  generalize fgram (S.φ n) s 0 0 = A at *
  generalize fgram (S.φ n) s 0 1 = B at *
  generalize fgram (S.φ n) s 1 1 = C at *
  generalize fdet (S.φ n) s = d at *
  set r := √A with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hA
  have hr2 : r ^ 2 = A := Real.sq_sqrt hA.le
  set w := √d with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 hD
  have hw2 : w ^ 2 = d := Real.sq_sqrt hD.le
  have hC : C = (w ^ 2 + B ^ 2) / r ^ 2 := by rw [hr2, hw2, hDe]; field_simp; ring
  refine ⟨fun t => S.φ n (s.1 + t * (1 / r), s.2 + t * 0),
    fun t => S.φ n (s.1 + t * (-B / (r * w)), s.2 + t * (r / w)), _, _, _, _,
    r * (b 0 + b 1 * B / r ^ 2) / w ^ 2, b 1 * (w / r) / w ^ 2,
    ⟨fun μ => J2.line (hμ μ) _ _, fun μ => J2.line (hμ μ) _ _, hmem _ _, hmem _ _, ?_, ?_, ?_, ?_⟩⟩
  · simp only [hP0', hP1']
    rw [← hr2] at hAe
    simp only [mink] at hAe ⊢
    field_simp
    linear_combination -hAe
  · simp only [hP0', hP1']
    rw [← hr2] at hAe
    rw [hC] at hCe
    simp only [mink] at hAe hBe hCe ⊢
    field_simp at hCe ⊢
    linear_combination -B ^ 2 * hAe + 2 * B * r ^ 2 * hBe - r ^ 2 * hCe
  · simp only [hP0', hP1']
    rw [← hr2] at hAe
    simp only [mink] at hAe hBe ⊢
    field_simp
    linear_combination B * hAe - r ^ 2 * hBe
  · intro μ
    have h1 := hb μ
    rw [← hw2, ← hr2, hC] at h1
    simp only [hP0', hP1']
    have h2 : (if μ = 3 then -2 / S.φ n s 3 else 0)
        = (if μ = 3 then -2 * w ^ 2 / S.φ n s 3 else 0) / w ^ 2 := by
      split_ifs
      · field_simp
      · simp
    rw [h2, ← h1]
    field_simp
    ring

end CleanHRT.Rival
