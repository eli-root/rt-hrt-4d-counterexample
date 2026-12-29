import TwoTeeth.Plumbing
import TwoTeeth.Overlap
import TwoTeeth.WideTeeth

/-!
# The violation for two single neighbouring teeth 3 and 4

`ViolatesNearNull g` is `Δ < 0` for the teeth `g` at every small enough height `h` and, for each `h`,
at every small enough tilt `τ > 0`, on the slice `t = -(1-τ)/(1+τ) min(|x|, h)`, which approaches the
two null planes near the edge as `τ → 0`. No size is given for "small enough". `Violates g` (in
`Targets.lean`) is the shorter statement of the base project: some slice. The step from `Δ` to `i₈`
needs `I(1:2) ≥ 0` and `I(3:4) ≥ 0`, which are not proved here.

T1 to T4 are the names of the four targets in `Targets.lean`. They are not Theorems 1 and 2 of the
notes.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace CleanHRT.TwoTeeth
open CleanHRT

/-- For every small enough height `h` there is an amount `m > 0` such that, for every small enough
tilt `τ > 0`, the regions `H ∪ I` built from the teeth `g` lie on the spacelike boundary slice
`t = -(1-τ)/(1+τ) min(|x|, h)`, with edges `u = h (τ removed - added)`, `v = h (τ added - removed)`
(at `τ = 0`: the two null planes); the ten regions of `Δ` have HRT surfaces; and the HRT entropies
satisfy `Δ ≤ -m` at every small enough common cutoff. -/
def ViolatesNearNull (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, ∃ m > 0, ∃ τ₀ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₀,
    IsBoundarySlice (slice h τ) ∧ IsPartition g h τ ∧
    (∀ I, region g h τ I = {q | q.1 ≤ (edge g h τ I).X q.2} ∧
      ∀ y, slice h τ ((edge g h τ I).X y) y = (edge g h τ I).T y) ∧
    (∀ I ∈ regions, ∃ S, IsHRTFor (slice h τ) (region g h τ I) S) ∧
    ∀ S : Finset (Fin 4) → Surface,
      (∀ I ∈ regions, IsHRTFor (slice h τ) (region g h τ I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧
        Delta (fun I => ((S I).area ε).toReal) ≤ -m

theorem violatesNearNull_of_overlap_pos {g : Fin 4 → ℝ → ℝ} (hg : Teeth g)
    (hpos : 0 < shearOverlap g) : ViolatesNearNull g := by
  have H := hrtGraphsExist hg
  obtain ⟨h₁, h1, H1⟩ := violation_tilted g hg hpos H
  obtain ⟨h₂, h2, H2⟩ := H.exists_hrt hg
  obtain ⟨h₃, h3, H3⟩ := isHRTFor_iff hg
  refine ⟨min (min h₁ h₂) h₃, lt_min (lt_min h1 h2) h3, fun h ⟨hh, hl⟩ => ?_⟩
  simp only [lt_min_iff] at hl
  obtain ⟨m, m0, τ₁, t1, K1⟩ := H1 h ⟨hh, hl.1.1⟩
  obtain ⟨τ₂, t2, K2⟩ := H2 h ⟨hh, hl.1.2⟩
  refine ⟨m, m0, min (min τ₁ τ₂) 1, lt_min (lt_min t1 t2) one_pos, fun τ ⟨t0, tl⟩ => ?_⟩
  simp only [lt_min_iff] at tl
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := ⟨t0, tl.2⟩
  have E := H3 h ⟨hh, hl.2⟩ τ hτ
  refine ⟨slice_isBoundarySlice hh hτ, isPartition hg hh hτ,
    fun I => ⟨region_eq hg hh hτ I, slice_edge hg hh hτ I⟩, fun I hI => ?_,
    fun S hS => K1 τ ⟨t0, tl.1.1⟩ S fun I hI => (E I _).1 (hS I hI)⟩
  obtain ⟨f, -, hf⟩ := K2 τ ⟨t0.le, tl.1.2.le⟩ I hI
  exact ⟨_, (E I _).2 hf⟩

/-- The statement of the notes contains the one of the base project. -/
theorem ViolatesNearNull.violates {g : Fin 4 → ℝ → ℝ} (H : ViolatesNearNull g) : Violates g := by
  obtain ⟨h₀, h0, K⟩ := H
  obtain ⟨m, m0, τ₀, t0, L⟩ := K (h₀ / 2) ⟨by linarith, by linarith⟩
  have p : 0 < min τ₀ 1 := lt_min t0 one_pos
  have l1 := min_le_left τ₀ 1
  have l2 := min_le_right τ₀ 1
  obtain ⟨a, b, -, c, d⟩ := L (min τ₀ 1 / 2) ⟨by linarith, by linarith⟩
  exact ⟨h₀ / 2, by linarith, min τ₀ 1 / 2, ⟨by linarith, by linarith⟩, _, a, b, c, m, m0, d⟩

/-- **Main theorem.** Take four single teeth in the order 2, 1, 3, 4 along the edge, with 3 and 4
close to each other compared with their distance to 1 and 2: `(t - a)(s - b) ≤ 1.2378 (t - b)(s - a)`
for all points `b, a, s, t` of the teeth 2, 1, 3, 4. Then the HRT entropies violate `Δ ≥ 0` for the
regions built from these teeth, at every small enough height `h` and, for each
such `h`, at every small enough tilt `τ`. -/
theorem violation_of_close_single_teeth {g : Fin 4 → ℝ → ℝ} (hg : Teeth g)
    (h1 : ∀ i, IsSingleTooth (g i)) (hc : Close 1.2378 g) : ViolatesNearNull g :=
  violatesNearNull_of_overlap_pos hg (overlap_pos_of_close hg (fun i => (h1 i).ne_zero) hc)

/-- **The same with a condition that can be read off a drawing.** Let tooth 1 end at `a₁`, tooth 3 begin
at `s₀` and tooth 4 end at `t₁`. If the pair 3, 4 together, gap included, is at most `0.2378` times as
wide as the distance from tooth 1 to tooth 3, the violation follows. -/
theorem violation_of_width {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (h1 : ∀ i, IsSingleTooth (g i))
    {a₁ s₀ t₁ : ℝ} (h21 : ∀ b ∈ tsupport (g 1), ∀ a ∈ tsupport (g 0), b < a)
    (h34 : ∀ s ∈ tsupport (g 2), ∀ t ∈ tsupport (g 3), s < t)
    (ha : ∀ a ∈ tsupport (g 0), a ≤ a₁) (hs : ∀ s ∈ tsupport (g 2), s₀ ≤ s)
    (ht : ∀ t ∈ tsupport (g 3), t ≤ t₁) (h13 : a₁ < s₀) (hw : t₁ - s₀ ≤ 0.2378 * (s₀ - a₁)) :
    ViolatesNearNull g := by
  refine violation_of_close_single_teeth hg h1 fun b hb a ha' s hs' t ht' => ?_
  have u1 := ha a ha'
  have u2 := hs s hs'
  have u3 := ht t ht'
  have has : a < s := by linarith
  exact ⟨h21 b hb a ha', has, h34 s hs' t ht',
    close_of_gap (by norm_num) (h21 b hb a ha') has (h34 s hs' t ht') (by linarith)⟩

/-- **The choice of shapes in the notes.** Teeth 1 and 2 are fixed. Teeth 3 and 4 have the same shape
`φ`, scaled by `δ`, side by side at `s₀`, with centres `κ δ` apart. For every small enough `δ` they
are four single teeth and give the violation. -/
theorem violation_of_narrow_pair {g₁ g₂ φ : ℝ → ℝ} {s₀ κ : ℝ}
    (H : ∀ f ∈ ({g₁, g₂, φ} : Set (ℝ → ℝ)), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ IsSingleTooth f)
    (hφ : tsupport φ ⊆ Icc (-1) 1) (hκ : 2 < κ)
    (hord : ∀ b ∈ tsupport g₂, ∀ a ∈ tsupport g₁, b < a ∧ a < s₀) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Teeth (narrowPair g₁ g₂ φ s₀ κ δ) ∧
      (∀ i, IsSingleTooth (narrowPair g₁ g₂ φ s₀ κ δ i)) ∧
      ViolatesNearNull (narrowPair g₁ g₂ φ s₀ κ δ) := by
  filter_upwards [narrowPair_close (c := 1.2378) (by norm_num) H hφ hκ hord] with δ ⟨hT, hS, hC⟩
  exact ⟨hT, hS, violation_of_close_single_teeth hT hS hC⟩

/-- **Four named teeth**: bumps with centres -1, -2, 1, 5/4 and radii 1/4, 1/4, 1/10, 1/10. -/
theorem violation_fourTeeth : ViolatesNearNull fourTeeth :=
  violatesNearNull_of_overlap_pos fourTeeth_teeth fourTeeth_overlap_pos

/-- **The four wide teeth**, given by a formula: the shapes of the numerical example in our 4D note.
Lean gives no value of `h` or `τ`, so it does not certify that example's `h = 0.3`. -/
theorem violation_wideTeeth : ViolatesNearNull wideTeeth :=
  violatesNearNull_of_overlap_pos wideTeeth_teeth wideTeeth_overlap_pos

/-! The targets T3 and T4 as worded in `Targets.lean`. T1 is `violates_of_overlap_pos` in
`Plumbing.lean`, and T2 is `T2_holds`, `T2_holds_wide` in `Overlap.lean`. -/

theorem T3_holds : T3 := by
  intro g₁ g₂ φ s₀ κ H hφ hκ hord
  filter_upwards [narrowPair_close (c := 6 / 5) (by norm_num) H hφ hκ hord] with δ ⟨hT, hS, hC⟩
  have hp := T2_holds.2 _ hT (fun i => (hS i).ne_zero) hC
  exact ⟨hT, hp, violates_of_overlap_pos _ hT hp⟩

theorem T4_holds : T4 :=
  ⟨fourTeeth_teeth, fourTeeth_single, violates_of_overlap_pos _ fourTeeth_teeth fourTeeth_overlap_pos⟩

end CleanHRT.TwoTeeth

#print axioms CleanHRT.TwoTeeth.violation_of_close_single_teeth
#print axioms CleanHRT.TwoTeeth.violation_of_width
#print axioms CleanHRT.TwoTeeth.violation_of_narrow_pair
#print axioms CleanHRT.TwoTeeth.violation_fourTeeth
#print axioms CleanHRT.TwoTeeth.violation_wideTeeth
#print axioms CleanHRT.TwoTeeth.violates_of_overlap_pos
#print axioms CleanHRT.TwoTeeth.overlap_closed
#print axioms CleanHRT.TwoTeeth.T2_holds
#print axioms CleanHRT.TwoTeeth.T3_holds
#print axioms CleanHRT.TwoTeeth.T4_holds
