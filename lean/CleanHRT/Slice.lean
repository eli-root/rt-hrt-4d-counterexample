import CleanHRT.Defs
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
lemma rem_eq (g : Fin 4 → ℝ → ℝ) (I) (y : ℝ) :
    removed g I y = (if 0 ∈ I then 0 else g 0 y) + (if 1 ∈ I then 0 else g 1 y) := by
  by_cases i0 : (0:Fin 4) ∈ I <;> by_cases i1 : (1:Fin 4) ∈ I <;>
    simp [removed, Finset.sdiff_eq_filter, Finset.sum_filter, i0, i1]
lemma add_eq (g : Fin 4 → ℝ → ℝ) (I) (y : ℝ) :
    added g I y = (if 2 ∈ I then g 2 y else 0) + (if 3 ∈ I then g 3 y else 0) := by
  by_cases i0 : (2:Fin 4) ∈ I <;> by_cases i1 : (3:Fin 4) ∈ I <;>
    simp [added, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem, Finset.sum_insert, i0, i1]
lemma teeth_mul {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) {i j : Fin 4} (hij : i ≠ j) (y : ℝ) :
    g i y = 0 ∨ g j y = 0 := by
  by_contra hc
  push Not at hc
  exact (Set.disjoint_left.1 (hg.separated hij)) (subset_tsupport _ hc.1) (subset_tsupport _ hc.2)
lemma one_tooth {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (y : ℝ) :
    ∃ k : Fin 4, ∀ i, i ≠ k → g i y = 0 := by
  by_cases h : ∃ k, g k y ≠ 0
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, fun i hi => (teeth_mul hg hi y).resolve_right hk⟩
  · push Not at h
    exact ⟨0, fun i _ => h i⟩
lemma X_eq (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I) (y : ℝ) :
    (edge g h τ I).X y = (1 + τ) * h / 2 * (added g I y - removed g I y) := by
  simp only [edge, uEdge, vEdge]; ring
lemma T_eq (g : Fin 4 → ℝ → ℝ) (h τ : ℝ) (I) (y : ℝ) :
    (edge g h τ I).T y = -((1 - τ) * h / 2 * (added g I y + removed g I y)) := by
  simp only [edge, uEdge, vEdge]; ring
/-- the four profile values: nonneg, at most one nonzero -/
lemma cases4 {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (y : ℝ) :
    (g 1 y = 0 ∧ g 2 y = 0 ∧ g 3 y = 0) ∨ (g 0 y = 0 ∧ g 2 y = 0 ∧ g 3 y = 0) ∨
    (g 0 y = 0 ∧ g 1 y = 0 ∧ g 3 y = 0) ∨ (g 0 y = 0 ∧ g 1 y = 0 ∧ g 2 y = 0) := by
  obtain ⟨k, hk⟩ := one_tooth hg y
  fin_cases k
  · exact Or.inl ⟨hk 1 (by decide), hk 2 (by decide), hk 3 (by decide)⟩
  · exact Or.inr (Or.inl ⟨hk 0 (by decide), hk 2 (by decide), hk 3 (by decide)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hk 0 (by decide), hk 1 (by decide), hk 3 (by decide)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hk 0 (by decide), hk 1 (by decide), hk 2 (by decide)⟩))

lemma m0 (g : Fin 4 → ℝ → ℝ) (h τ x y : ℝ) : (x, y) ∈ toothRegion g h τ 0 ↔ -((1 + τ) * h / 2 * g 0 y) < x ∧ x ≤ 0 := by simp [toothRegion]
lemma m1 (g : Fin 4 → ℝ → ℝ) (h τ x y : ℝ) : (x, y) ∈ toothRegion g h τ 1 ↔ -((1 + τ) * h / 2 * g 1 y) < x ∧ x ≤ 0 := by simp [toothRegion]
lemma m2 (g : Fin 4 → ℝ → ℝ) (h τ x y : ℝ) : (x, y) ∈ toothRegion g h τ 2 ↔ 0 < x ∧ x ≤ (1 + τ) * h / 2 * g 2 y := by simp [toothRegion]
lemma m3 (g : Fin 4 → ℝ → ℝ) (h τ x y : ℝ) : (x, y) ∈ toothRegion g h τ 3 ↔ 0 < x ∧ x ≤ (1 + τ) * h / 2 * g 3 y := by simp [toothRegion]
lemma mH (g : Fin 4 → ℝ → ℝ) (h τ x y : ℝ) : (x, y) ∈ regionH g h τ ↔ x ≤ -((1 + τ) * h / 2 * (g 0 y + g 1 y)) := by simp [regionH]
lemma mO (g : Fin 4 → ℝ → ℝ) (h τ x y : ℝ) : (x, y) ∈ regionO g h τ ↔ (1 + τ) * h / 2 * (g 2 y + g 3 y) < x := by simp [regionO]
lemma ex4 (P : Fin 4 → Prop) : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨i, hi⟩; fin_cases i <;> simp_all
  · rintro (h | h | h | h) <;> exact ⟨_, h⟩
lemma fe0 : ((⟨0, by decide⟩ : Fin 4)) = 0 := rfl
lemma fe1 : ((⟨1, by decide⟩ : Fin 4)) = 1 := rfl
lemma fe2 : ((⟨2, by decide⟩ : Fin 4)) = 2 := rfl
lemma fe3 : ((⟨3, by decide⟩ : Fin 4)) = 3 := rfl

/-- **All six regions lie on one spacelike boundary slice**: the common spacelike slice exists for every h > 0 and every 0 < τ < 1. -/
theorem slice_ok (g : Fin 4 → ℝ → ℝ) (hg : Teeth g) {h τ : ℝ} (hh : 0 < h) (hτ : τ ∈ Ioo (0:ℝ) 1) :
    OnCommonSlice g h τ := by
  obtain ⟨h0, h1⟩ := hτ
  have hp : 0 < 1 + τ := by linarith
  set β := (1 - τ) / (1 + τ) with hβ
  have hβ0 : 0 < β := div_pos (by linarith) hp
  have hβ1 : β < 1 := by rw [hβ, div_lt_one hp]; linarith
  have hβm : β * (1 + τ) = 1 - τ := by rw [hβ]; field_simp
  set c := (1 + τ) * h / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcb : (1 - τ) * h / 2 = β * c := by rw [hc, ← hβm]; ring
  have pos : ∀ i y, 0 ≤ c * g i y := fun i y => mul_nonneg hc0.le (hg.nonneg i y)
  refine ⟨fun x _ => -(β * |x|), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y x' y' hne
    have a1 : (|x| - |x'|) ^ 2 ≤ (x - x') ^ 2 := sq_le_sq.2 (abs_abs_sub_abs_le _ _)
    have a2 : (-(β * |x|) - -(β * |x'|)) ^ 2 = β ^ 2 * (|x| - |x'|) ^ 2 := by ring
    rw [a2]
    have hb : β ^ 2 < 1 := by nlinarith
    by_cases hx : x = x'
    · subst hx
      have hy : y - y' ≠ 0 := fun e => hne (by rw [sub_eq_zero.1 e])
      have : 0 < (y - y') ^ 2 := by positivity
      simpa using this
    · have : 0 < (x - x') ^ 2 := by have := sub_ne_zero.2 hx; positivity
      nlinarith [sq_nonneg (y - y'), sq_nonneg (|x| - |x'|), sq_nonneg β]
  · have h1 : Tendsto (fun q : ℝ × ℝ => (1 - β) * ‖q‖) (cocompact (ℝ × ℝ)) atTop :=
      (tendsto_norm_cocompact_atTop).const_mul_atTop (by linarith)
    refine tendsto_atTop_mono (fun q => ?_) h1
    have h2 : ‖q‖ ≤ √(q.1 ^ 2 + q.2 ^ 2) := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_ <;> refine Real.le_sqrt_of_sq_le ?_ <;>
        rw [Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have h3 : |-(β * |q.1|)| ≤ β * ‖q‖ := by
      rw [abs_neg, abs_mul, abs_abs, abs_of_pos hβ0]
      exact mul_le_mul_of_nonneg_left (norm_fst_le q) hβ0.le
    linarith
  · intro I y
    simp only [X_eq, T_eq, hcb, ← hc]
    have : |c * (added g I y - removed g I y)| = c * (added g I y + removed g I y) := by
      rw [rem_eq, add_eq]
      have p0 := pos 0 y; have p1 := pos 1 y; have p2 := pos 2 y; have p3 := pos 3 y
      rcases cases4 hg y with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> simp only [a, b, d] <;>
        split_ifs <;> first
          | (rw [abs_of_nonneg (by linarith)]; ring)
          | (rw [abs_of_nonpos (by linarith)]; ring)
    rw [this]; ring
  · intro I
    ext ⟨x, y⟩
    simp only [mem_union, mem_iUnion, X_eq, ← hc, rem_eq, add_eq, ex4, exists_prop, mem_ofPred_eq, m0, m1, m2, m3, mH]
    have p0 := pos 0 y; have p1 := pos 1 y; have p2 := pos 2 y; have p3 := pos 3 y
    rcases cases4 hg y with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> simp only [a, b, d] <;> grind
  · ext ⟨x, y⟩
    simp only [mem_union, mem_iUnion, ex4, m0, m1, m2, m3, mH, mO, ← hc, mem_univ, iff_true]
    have p0 := pos 0 y; have p1 := pos 1 y; have p2 := pos 2 y; have p3 := pos 3 y
    rcases cases4 hg y with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> simp only [a, b, d] <;> grind
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro ⟨x, y⟩ hi hj
    have p0 := pos 0 y; have p1 := pos 1 y; have p2 := pos 2 y; have p3 := pos 3 y
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | skip
    all_goals simp only [fe0, fe1, fe2, fe3, m0, m1, m2, m3, ← hc] at hi hj
    all_goals rcases cases4 hg y with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> simp only [a, b, d] at hi hj <;> grind
  · intro i
    constructor
    all_goals
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ hi hj
      have p0 := pos 0 y; have p1 := pos 1 y; have p2 := pos 2 y; have p3 := pos 3 y
      fin_cases i
      all_goals simp only [fe0, fe1, fe2, fe3, m0, m1, m2, m3, mH, mO, ← hc] at hi hj
      all_goals rcases cases4 hg y with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> simp only [a, b, d] at hi hj <;> grind
  · rw [Set.disjoint_left]
    rintro ⟨x, y⟩ hi hj
    have p0 := pos 0 y; have p1 := pos 1 y; have p2 := pos 2 y; have p3 := pos 3 y
    simp only [mH, mO, ← hc] at hi hj
    nlinarith

/-- At zero tilt there is no such slice as soon as any tooth is nonzero: a positive tilt is needed. -/
theorem no_slice (g : Fin 4 → ℝ → ℝ) (hg : Teeth g) {h : ℝ} (hh : 0 < h) (i : Fin 4) (y : ℝ)
    (hy : 0 < g i y) : ¬ OnCommonSlice g h 0 := by
  rintro ⟨b, hb, -, he, -⟩
  have hz : ∀ j, j ≠ i → g j y = 0 := fun j hj => (teeth_mul hg hj y).resolve_right hy.ne'
  have a := he {0, 1} y
  simp only [X_eq, T_eq, rem_eq, add_eq] at a
  simp at a
  have hp : 0 < h / 2 * g i y := by positivity
  fin_cases i
  · have c := he {1} y
    have z1 := hz 1 (by decide); have z2 := hz 2 (by decide); have z3 := hz 3 (by decide)
    simp only [X_eq, T_eq, rem_eq, add_eq] at c
    simp at c hp
    have := hb (-(h / 2 * g 0 y)) y 0 y (by intro e; have := (Prod.ext_iff.1 e).1; simp at this; rcases this with e | e <;> simp [e] at hp)
    rw [a, c] at this; nlinarith
  · have c := he {0} y
    simp only [X_eq, T_eq, rem_eq, add_eq] at c
    simp at c hp
    have := hb (-(h / 2 * g 1 y)) y 0 y (by intro e; have := (Prod.ext_iff.1 e).1; simp at this; rcases this with e | e <;> simp [e] at hp)
    rw [a, c] at this; nlinarith
  · have c := he {0, 1, 2} y
    simp only [X_eq, T_eq, rem_eq, add_eq] at c
    simp at c hp
    have := hb (h / 2 * g 2 y) y 0 y (by intro e; have := (Prod.ext_iff.1 e).1; simp at this; rcases this with e | e <;> simp [e] at hp)
    rw [a, c] at this; nlinarith
  · have c := he {0, 1, 3} y
    simp only [X_eq, T_eq, rem_eq, add_eq] at c
    simp at c hp
    have := hb (h / 2 * g 3 y) y 0 y (by intro e; have := (Prod.ext_iff.1 e).1; simp at this; rcases this with e | e <;> simp [e] at hp)
    rw [a, c] at this; nlinarith

end CleanHRT
