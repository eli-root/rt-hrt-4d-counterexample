import Round3.Extend
import CleanExist.Main

/-!
# Every competing surface lies on a bulk slice that meets the boundary in the common slice

The slice is `t = -β min(|x|, h)`, `β = (1-τ)/(1+τ)`. At `z = 0` a small graph has
`T = -β|X|`, and `T`, `X` move by `O(h z²)` above it. So the time data on the union of the graph
and the whole boundary slice is Lipschitz with a constant below one, and it extends.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

/-- The common boundary slice. -/
def slice (h τ : ℝ) (x _y : ℝ) : ℝ := -((1 - τ) / (1 + τ) * min |x| h)

lemma beta_mem {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    0 < (1 - τ) / (1 + τ) ∧ (1 - τ) / (1 + τ) < 1 := by
  obtain ⟨h0, h1⟩ := hτ
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

lemma abs_min_sub (a b h : ℝ) : |min |a| h - min |b| h| ≤ |a - b| :=
  (abs_min_sub_min_le_max _ _ _ _).trans (by
    simpa using abs_abs_sub_abs_le a b)

lemma slice_sub (h : ℝ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (x y x' y' : ℝ) :
    |slice h τ x y - slice h τ x' y'| ≤ (1 - τ) / (1 + τ) * |x - x'| := by
  have e : slice h τ x y - slice h τ x' y' = -((1 - τ) / (1 + τ) * (min |x| h - min |x'| h)) := by
    unfold slice; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (beta_mem hτ).1]
  exact mul_le_mul_of_nonneg_left (abs_min_sub _ _ _) (beta_mem hτ).1.le

lemma slice_bound {h : ℝ} (hh : 0 < h) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (x y : ℝ) :
    |slice h τ x y| ≤ h := by
  have h0 : 0 ≤ min |x| h := le_min (abs_nonneg _) hh.le
  rw [slice, abs_neg, abs_mul, abs_of_pos (beta_mem hτ).1, abs_of_nonneg h0]
  nlinarith [min_le_right |x| h, (beta_mem hτ).1, (beta_mem hτ).2]

theorem slice_isBoundarySlice {h : ℝ} (hh : 0 < h) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    IsBoundarySlice (slice h τ) := by
  obtain ⟨b0, b1⟩ := beta_mem hτ
  refine ⟨fun x y x' y' hne => ?_, ?_⟩
  · have h1 := slice_sub h hτ x y x' y'
    have h2 : (slice h τ x y - slice h τ x' y') ^ 2 ≤ ((1 - τ) / (1 + τ)) ^ 2 * (x - x') ^ 2 := by
      rw [← sq_abs, ← sq_abs (x - x'), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have b2 : ((1 - τ) / (1 + τ)) ^ 2 < 1 := by nlinarith
    by_cases hx : x = x'
    · subst hx
      have hy : y - y' ≠ 0 := fun e => hne (by rw [sub_eq_zero.1 e])
      have : 0 < (y - y') ^ 2 := by positivity
      simp only [sub_self] at h2 ⊢
      nlinarith
    · have : 0 < (x - x') ^ 2 := by have := sub_ne_zero.2 hx; positivity
      nlinarith [sq_nonneg (y - y')]
  · refine tendsto_atTop_mono (fun q => ?_)
      (tendsto_atTop_add_const_right _ (-h) (tendsto_norm_cocompact_atTop (E := ℝ × ℝ)))
    have h2 : ‖q‖ ≤ √(q.1 ^ 2 + q.2 ^ 2) := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_ <;> refine Real.le_sqrt_of_sq_le ?_ <;>
        rw [Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have := slice_bound hh hτ q.1 q.2
    linarith

/-- Size of the edge data. -/
lemma edge_le {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {h τ : ℝ} (hh : 0 < h) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (I : Finset (Fin 4)) (y : ℝ) :
    |uEdge g h τ I y| ≤ h ∧ |vEdge g h τ I y| ≤ h ∧ |(edge g h τ I).X y| ≤ h := by
  have q0 := hg.nonneg 0 y; have q1 := hg.nonneg 1 y; have q2 := hg.nonneg 2 y
  have q3 := hg.nonneg 3 y
  have l0 := hg.le_one 0 y; have l1 := hg.le_one 1 y; have l2 := hg.le_one 2 y
  have l3 := hg.le_one 3 y
  obtain ⟨r0, r1, a0, a1, ra⟩ : 0 ≤ removed g I y ∧ removed g I y ≤ 1 ∧ 0 ≤ added g I y ∧
      added g I y ≤ 1 ∧ (removed g I y = 0 ∨ added g I y = 0) := by
    rw [rem_eq, add_eq]
    rcases cases4 hg y with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;>
      simp only [a, b, d] <;> split_ifs <;> simp [*]
  obtain ⟨t0, t1⟩ := hτ
  have U : |uEdge g h τ I y| ≤ h := by
    rw [uEdge, abs_mul, abs_of_pos hh]
    refine mul_le_of_le_one_right hh.le (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  have V : |vEdge g h τ I y| ≤ h := by
    rw [vEdge, abs_mul, abs_of_pos hh]
    refine mul_le_of_le_one_right hh.le (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  refine ⟨U, V, ?_⟩
  simp only [edge]
  rw [abs_le] at U V ⊢
  constructor <;> linarith

/-- Every edge lies on the slice. -/
lemma slice_edge {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {h τ : ℝ} (hh : 0 < h) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (I : Finset (Fin 4)) (y : ℝ) :
    slice h τ ((edge g h τ I).X y) y = (edge g h τ I).T y := by
  rw [slice, min_eq_left (edge_le hg hh hτ I y).2.2, X_eq, T_eq]
  have hp : 0 < 1 + τ := by linarith [hτ.1]
  have hc : 0 < (1 + τ) * h / 2 := by positivity
  have pos : ∀ i, 0 ≤ (1 + τ) * h / 2 * g i y := fun i => mul_nonneg hc.le (hg.nonneg i y)
  have : |(1 + τ) * h / 2 * (added g I y - removed g I y)|
      = (1 + τ) * h / 2 * (added g I y + removed g I y) := by
    rw [rem_eq, add_eq]
    have p0 := pos 0; have p1 := pos 1; have p2 := pos 2; have p3 := pos 3
    rcases cases4 hg y with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> simp only [a, b, d] <;>
      split_ifs <;> first
        | (rw [abs_of_nonneg (by linarith)]; ring)
        | (rw [abs_of_nonpos (by linarith)]; ring)
  rw [this]
  field_simp

lemma X_continuous {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (h τ : ℝ) (I) :
    Continuous (edge g h τ I).X := by
  have hu := uEdge_continuous hg h τ I
  have hv := vEdge_continuous hg h τ I
  show Continuous fun y => (vEdge g h τ I y - uEdge g h τ I y) / 2
  fun_prop

/-- The region is the side `x ≤ X y` of its edge. -/
lemma region_eq {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {h τ : ℝ} (hh : 0 < h) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (I : Finset (Fin 4)) : region g h τ I = {q | q.1 ≤ (edge g h τ I).X q.2} := by
  obtain ⟨_, _, _, _, hr, _⟩ := slice_ok g hg hh hτ
  exact hr I

theorem isPartition {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {h τ : ℝ} (hh : 0 < h)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) : IsPartition g h τ := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4⟩ := slice_ok g hg hh hτ
  exact ⟨h1, h2, h3, h4⟩

lemma closure_region {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {h τ : ℝ} (hh : 0 < h)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (I : Finset (Fin 4)) (x y : ℝ) :
    (x, y) ∈ closure (region g h τ I) ↔ x ≤ (edge g h τ I).X y := by
  have hc := X_continuous hg h τ I
  have : IsClosed {q : ℝ × ℝ | q.1 ≤ (edge g h τ I).X q.2} :=
    isClosed_le continuous_fst (hc.comp continuous_snd)
  rw [region_eq hg hh hτ, this.closure_eq]
  rfl

lemma interior_region {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {h τ : ℝ} (hh : 0 < h)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (I : Finset (Fin 4)) (x y : ℝ) :
    (x, y) ∈ interior (region g h τ I) ↔ x < (edge g h τ I).X y := by
  have hc := X_continuous hg h τ I
  rw [region_eq hg hh hτ]
  constructor
  · intro hm
    have ht : Tendsto (fun a : ℝ => (x + a, y)) (𝓝[>] 0) (𝓝 (x, y)) := by
      have : Continuous fun a : ℝ => (x + a, y) := by fun_prop
      have := this.tendsto 0
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), (x + a, y) ∈ {q : ℝ × ℝ | q.1 ≤ (edge g h τ I).X q.2} :=
      ht (mem_interior_iff_mem_nhds.1 hm)
    obtain ⟨a, ha, ha0⟩ := (hev.and self_mem_nhdsWithin).exists
    have ha : x + a ≤ (edge g h τ I).X y := ha
    have ha0 : 0 < a := ha0
    linarith
  · intro hm
    have ho : IsOpen {q : ℝ × ℝ | q.1 < (edge g h τ I).X q.2} :=
      isOpen_lt continuous_fst (hc.comp continuous_snd)
    have hs : {q : ℝ × ℝ | q.1 < (edge g h τ I).X q.2} ⊆ {q | q.1 ≤ (edge g h τ I).X q.2} :=
      fun q (hq : q.1 < _) => show q.1 ≤ _ from hq.le
    exact interior_maximal hs ho hm

/-- The estimate for a graph point at horizontal distance `a` and height `z` from a boundary point. -/
lemma cross_algebra {β κ k a z d : ℝ} (b0 : 0 < β) (b1 : β < 1) (κ0 : 0 < κ) (hκ : κ ≤ 1 / 100)
    (kβ : β ≤ k) (k2 : 1 / 2 ≤ k) (a0 : 0 ≤ a) (a1 : a < 1) (z0 : 0 < z) (z1 : z < 1) (hd : 0 ≤ d)
    (h : a ^ 2 + z ^ 2 ≤ d ^ 2) : β * a + 2 * κ * z ^ 2 ≤ k * d := by
  have k0 : 0 ≤ k := by linarith
  have w0 : 0 ≤ z ^ 2 := sq_nonneg z
  have w1 : z ^ 2 ≤ 1 := by nlinarith
  have ba : β * a ≤ 1 := by nlinarith
  have ba0 : 0 ≤ β * a := by positivity
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg k0 hd)).2
  have e1 : β * a * z ^ 2 ≤ z ^ 2 := mul_le_of_le_one_left w0 ba
  have z4 : z ^ 2 * z ^ 2 ≤ z ^ 2 := mul_le_of_le_one_left w0 w1
  have e2 : β ^ 2 * a ^ 2 ≤ k ^ 2 * a ^ 2 := by gcongr
  have e3 : 1 / 4 * z ^ 2 ≤ k ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) w0
  have e4 : k ^ 2 * (a ^ 2 + z ^ 2) ≤ k ^ 2 * d ^ 2 := by gcongr
  have e5 : 4 * κ * (β * a * z ^ 2) ≤ 4 * κ * z ^ 2 := by gcongr
  have e6 : 4 * κ ^ 2 * (z ^ 2 * z ^ 2) ≤ 4 * κ ^ 2 * z ^ 2 := by gcongr
  have e7 : (4 * κ + 4 * κ ^ 2) * z ^ 2 ≤ 1 / 4 * z ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) w0
  have e8 : (β * a + 2 * κ * z ^ 2) ^ 2
      = β ^ 2 * a ^ 2 + 4 * κ * (β * a * z ^ 2) + 4 * κ ^ 2 * (z ^ 2 * z ^ 2) := by ring
  rw [e8, mul_pow]
  linarith

/-- **The slice step.** At small height and any positive tilt, a surface that competes for the edge
of a region also competes for the region itself on the common slice. -/
theorem candidateFor {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) :
    ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ I : Finset (Fin 4), ∀ S,
      IsCandidate (edge g h τ I) S → IsCandidateFor (slice h τ) (region g h τ I) S := by
  obtain ⟨C, C0, h₀, h0, H⟩ := smallGraphs hg
  refine ⟨min h₀ (1 / (100 * (C + 3))), lt_min h0 (by positivity), fun h hh τ hτ I S hS => ?_⟩
  have hh0 : 0 < h := hh.1
  have hκ : (C + 3) * h ≤ 1 / 100 := by
    have := hh.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set κ := (C + 3) * h with hκd
  have κ0 : 0 < κ := by positivity
  have hle : h ≤ κ := by rw [hκd]; nlinarith
  obtain ⟨hC, H⟩ := H h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  obtain ⟨f, f1, -, f3, f4⟩ := H τ ⟨hτ.1.le, hτ.2.le⟩ I
  obtain ⟨b0, b1⟩ := beta_mem hτ
  set β := (1 - τ) / (1 + τ) with hβ
  set T : Plane → ℝ := fun s => ((f s).1 + (f s).2) / 2 with hT
  set X : Plane → ℝ := fun s => ((f s).2 - (f s).1) / 2 with hX
  -- `T` and `X` stay within `κ z²` of their edge values, and `T` is small
  have near : ∀ s ∈ upper, |T s - (edge g h τ I).T s.1| ≤ κ * s.2 ^ 2 ∧
      |X s - (edge g h τ I).X s.1| ≤ κ * s.2 ^ 2 ∧ |T s| ≤ κ := fun s hs => by
    obtain ⟨eu, ev, -⟩ := edge_le hg hh0 hτ I s.1
    have n := (f3 s hs).1
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at n
    obtain ⟨n1, n2⟩ := n
    simp only [Prod.fst_sub, Prod.snd_sub, edgeExt] at n1 n2
    have w1 := mul_le_mul_of_nonneg_left (endWeight_le s) (by positivity : 0 ≤ C * h)
    have w2 := mul_le_mul_of_nonneg_left (endWeight_le_one s) (by positivity : 0 ≤ C * h)
    have hd : 1 ≤ (1 + s.2 ^ 2) ^ 2 := by nlinarith [sq_nonneg s.2]
    have shrink : ∀ a : ℝ, |a| ≤ h → |a / (1 + s.2 ^ 2) ^ 2 - a| ≤ 2 * h * s.2 ^ 2 ∧
        |a / (1 + s.2 ^ 2) ^ 2| ≤ h := fun a ha => by
      have d0 : 0 < (1 + s.2 ^ 2) ^ 2 := by positivity
      constructor
      · have e : a / (1 + s.2 ^ 2) ^ 2 - a = -(a * (1 - 1 / (1 + s.2 ^ 2) ^ 2)) := by ring
        have k1 : 0 ≤ 1 - 1 / (1 + s.2 ^ 2) ^ 2 := by
          rw [sub_nonneg, div_le_one d0]; exact hd
        have k2 : 1 - 1 / (1 + s.2 ^ 2) ^ 2 ≤ 2 * s.2 ^ 2 := by
          rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ d0]
          nlinarith [sq_nonneg s.2, pow_nonneg (sq_nonneg s.2) 2, pow_nonneg (sq_nonneg s.2) 3]
        rw [e, abs_neg, abs_mul, abs_of_nonneg k1]
        calc |a| * _ ≤ h * (2 * s.2 ^ 2) := mul_le_mul ha k2 k1 hh0.le
          _ = _ := by ring
      · rw [abs_div, abs_of_pos d0]
        exact (div_le_self (abs_nonneg _) hd).trans ha
    obtain ⟨su, su'⟩ := shrink _ eu
    obtain ⟨sv, sv'⟩ := shrink _ ev
    have z2 := sq_nonneg s.2
    have K : κ * s.2 ^ 2 = C * h * s.2 ^ 2 + 3 * h * s.2 ^ 2 := by rw [hκd]; ring
    have K' : κ = C * h + 3 * h := by rw [hκd]; ring
    have hz : 0 ≤ h * s.2 ^ 2 := by positivity
    rw [abs_le] at n1 n2 su sv su' sv'
    simp only [hT, hX, edge]
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
  -- `T` has slope at most `1/10`
  have lip : ∀ s ∈ upper, ∀ s' ∈ upper, |T s - T s'| ≤ 1 / 10 * ‖s - s'‖ := fun s hs s' hs' => by
    have hc : Convex ℝ upper := by
      have := (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
      exact this
    have := hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := 1 / 10)
      (fun x hx => (f1.smooth.contDiffAt (isOpen_upper.mem_nhds hx)).differentiableAt (by norm_num))
      (f1.slope hC) hs' hs
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at this
    obtain ⟨a1, a2⟩ := this
    simp only [Prod.fst_sub, Prod.snd_sub] at a1 a2
    rw [abs_le] at a1 a2 ⊢
    simp only [hT]
    constructor <;> linarith
  -- time data on the union of the graph and the boundary slice
  let A : Set Space := {p | p 2 = 0} ∪ {p | 0 < p 2 ∧ p 0 = X (p 1, p 2)}
  let t : Space → ℝ := fun p => if p 2 = 0 then slice h τ (p 0) (p 1) else T (p 1, p 2)
  set k := max β (1 / 2) with hk
  have k1 : k < 1 := max_lt b1 (by norm_num)
  have kβ : β ≤ k := le_max_left _ _
  have k2 : 1 / 2 ≤ k := le_max_right _ _
  have k0 : 0 ≤ k := b0.le.trans kβ
  have ed0 : ∀ p q, 0 ≤ ed p q := fun _ _ => Real.sqrt_nonneg _
  have edsymm : ∀ p q, ed p q = ed q p := fun p q => by unfold ed; congr 1; ring
  have c0 : ∀ p q, |p 0 - q 0| ≤ ed p q := fun p q => Real.abs_le_sqrt (by
    nlinarith [sq_nonneg (p 1 - q 1), sq_nonneg (p 2 - q 2)])
  have c1 : ∀ p q, |p 1 - q 1| ≤ ed p q := fun p q => Real.abs_le_sqrt (by
    nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 2 - q 2)])
  have c2 : ∀ p q, |p 2 - q 2| ≤ ed p q := fun p q => Real.abs_le_sqrt (by
    nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)])
  -- a point of the graph against a point of the boundary slice
  have cross : ∀ p q : Space, 0 < p 2 → p 0 = X (p 1, p 2) → q 2 = 0 →
      |T (p 1, p 2) - slice h τ (q 0) (q 1)| ≤ k * ed p q := fun p q hp hpX hq => by
    have hs : ((p 1, p 2) : Plane) ∈ upper := hp
    obtain ⟨m1, m2, m3⟩ := near _ hs
    simp only at m1 m2
    have m4 := slice_bound hh0 hτ (q 0) (q 1)
    have z1 : p 2 ≤ ed p q := by
      have := c2 p q; rw [hq, sub_zero, abs_of_pos hp] at this; exact this
    by_cases hbig : 1 ≤ ed p q
    · have := abs_sub (T (p 1, p 2)) (slice h τ (q 0) (q 1))
      nlinarith
    · rw [not_le] at hbig
      have hz : p 2 < 1 := z1.trans_lt hbig
      have ha : |p 0 - q 0| < 1 := (c0 p q).trans_lt hbig
      rw [← slice_edge hg hh0 hτ I] at m1
      have s1 := slice_sub h hτ ((edge g h τ I).X (p 1)) (p 1) (q 0) (q 1)
      rw [← hβ] at s1
      have s2 := abs_sub_le (T (p 1, p 2)) (slice h τ ((edge g h τ I).X (p 1)) (p 1))
        (slice h τ (q 0) (q 1))
      have s3 := abs_sub_le ((edge g h τ I).X (p 1)) (p 0) (q 0)
      rw [← hpX, abs_sub_comm] at m2
      have zz : 0 ≤ κ * p 2 ^ 2 := by positivity
      have tot : |T (p 1, p 2) - slice h τ (q 0) (q 1)| ≤ β * |p 0 - q 0| + 2 * κ * p 2 ^ 2 := by
        have e : β * |(edge g h τ I).X (p 1) - q 0| ≤ β * (κ * p 2 ^ 2 + |p 0 - q 0|) :=
          mul_le_mul_of_nonneg_left (by linarith) b0.le
        have e' : β * (κ * p 2 ^ 2) ≤ κ * p 2 ^ 2 := mul_le_of_le_one_left zz b1.le
        linarith
      have esq : |p 0 - q 0| ^ 2 + p 2 ^ 2 ≤ ed p q ^ 2 := by
        unfold ed
        rw [Real.sq_sqrt (by positivity), hq, sq_abs]
        nlinarith [sq_nonneg (p 1 - q 1)]
      exact tot.trans (cross_algebra b0 b1 κ0 hκ kβ k2 (abs_nonneg _) ha hp hz (ed0 _ _) esq)
  have hA : ∀ p ∈ A, ∀ q ∈ A, |t p - t q| ≤ k * ed p q := by
    rintro p (hp | ⟨hp, hpX⟩) q (hq | ⟨hq, hqX⟩)
    · have hp : p 2 = 0 := hp
      have hq : q 2 = 0 := hq
      simp only [t, hp, hq, ite_true]
      exact (slice_sub h hτ _ _ _ _).trans
        (mul_le_mul kβ (c0 p q) (abs_nonneg _) k0)
    · have hp : p 2 = 0 := hp
      simp only [t, hp, hq.ne', ite_true, ite_false]
      rw [abs_sub_comm, edsymm]
      exact cross q p hq hqX hp
    · have hq : q 2 = 0 := hq
      simp only [t, hq, hp.ne', ite_true, ite_false]
      exact cross p q hp hpX hq
    · simp only [t, hp.ne', hq.ne', ite_false]
      refine (lip _ hp _ hq).trans ?_
      have : ‖((p 1, p 2) : Plane) - (q 1, q 2)‖ ≤ ed p q := by
        rw [Prod.norm_def]; exact max_le (c1 p q) (c2 p q)
      have := ed0 p q
      nlinarith
  obtain ⟨σ, hσ, hσA⟩ := extend_slice k0 k1 hA
  -- the same part `R` works on the new slice
  refine ⟨hS.surface, hS.extremal, ?_⟩
  obtain ⟨σ₀, -, -, R, hR, r1, r2, hcar⟩ := hS.homologous
  refine ⟨σ, hσ, fun x y => ?_, R, hR, fun x y => ?_, fun x y => ?_, ?_⟩
  · rw [hσA _ (Or.inl (by simp [pt]))]; simp [t, pt]
  · rw [r1, interior_region hg hh0 hτ]
  · rw [r2, closure_region hg hh0 hτ]
  · have onGraph : ∀ p ∈ S.carrier, p 0 = T (p 2, p 3) ∧ p 1 = X (p 2, p 3) := fun p hp => by
      rw [f4 S hS, carrier_graph] at hp
      obtain ⟨s, -, rfl⟩ := hp
      simp [graphMap, ofUV, hT, hX]
    have val : ∀ p : Bulk, 0 < p 3 → p 1 = X (p 2, p 3) →
        σ (pt (p 1) (p 2) (p 3)) = T (p 2, p 3) := fun p hp hx => by
      rw [hσA _ (Or.inr ⟨by simpa [pt] using hp, by simpa [pt] using hx⟩)]
      simp [t, pt, hp.ne']
    ext p
    constructor
    · intro hp
      obtain ⟨g0, g1⟩ := onGraph p hp
      rw [hcar] at hp
      exact ⟨hp.1, hp.2.1, by rw [val p hp.1 g1, g0]⟩
    · rintro ⟨p3, pR, p0⟩
      -- the point of `S` over the same `(x, y, z)`
      let p' : Bulk := ![σ₀ (pt (p 1) (p 2) (p 3)), p 1, p 2, p 3]
      have hp' : p' ∈ S.carrier := by
        rw [hcar]; exact ⟨by simpa [p'] using p3, by simpa [p'] using pR, by simp [p']⟩
      obtain ⟨g0, g1⟩ := onGraph p' hp'
      have g1 : p 1 = X (p 2, p 3) := by simpa [p'] using g1
      have : p = p' := by
        ext i
        fin_cases i
        · show p 0 = p' 0
          rw [p0, val p p3 g1, g0]; simp [p']
        all_goals simp [p']
      rw [this]; exact hp'

/-- A surface that competes for the region competes for its edge. -/
theorem IsCandidateFor.isCandidate {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {h τ : ℝ} (hh : 0 < h)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) {I : Finset (Fin 4)} {S : Surface}
    (hS : IsCandidateFor (slice h τ) (region g h τ I) S) : IsCandidate (edge g h τ I) S := by
  obtain ⟨σ, h1, h2, R, h3, h4, h5, h6⟩ := hS.homologous
  refine ⟨hS.surface, hS.extremal, σ, h1, fun y => ?_, R, h3, fun x y => ?_, fun x y => ?_, h6⟩
  · rw [h2, slice_edge hg hh hτ]
  · rw [h4, interior_region hg hh hτ]
  · rw [h5, closure_region hg hh hτ]

/-- At small height and positive tilt the two tests pick out the same HRT surfaces. -/
theorem isHRTFor_iff {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) :
    ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ I : Finset (Fin 4), ∀ S,
      IsHRTFor (slice h τ) (region g h τ I) S ↔ IsHRT (edge g h τ I) S := by
  obtain ⟨h₁, h1, H⟩ := candidateFor hg
  refine ⟨h₁, h1, fun h hh τ hτ I S => ⟨fun ⟨a, b⟩ => ⟨a.isCandidate hg hh.1 hτ, fun S' hS' =>
    b S' (H h hh τ hτ I S' hS')⟩, fun ⟨a, b⟩ => ⟨H h hh τ hτ I S a, fun S' hS' =>
    b S' (hS'.isCandidate hg hh.1 hτ)⟩⟩⟩

end CleanHRT
