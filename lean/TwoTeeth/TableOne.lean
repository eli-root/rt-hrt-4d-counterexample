import TwoTeeth.Scaling

/-!
# The four teeth of Table I

Table I of X.-X. Ju's draft (28 December 2026): centres `(-2, -1, -3d/2, 3d/2)`, full widths
`(0.3, 0.3, d, d)`, and `g_i ∝ exp (-1/(1 - s²))`, `s = 2 (y - c_i)/w_i`, for `|s| < 1` and zero
elsewhere, each with integral 1. The rows are `d = 0.05, 0.025, 0.0125`. Here `0 < d ≤ 0.05`.

Lean proves the violation for these teeth (`tableI_violation`), what the numbers in the four columns
are (`tableI_info`, `tableI_delta`), an explicit formula for the last column (`tableDelta`), and that
it is negative (`tableDelta_neg`). Lean does not compute the decimals.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT Wide

/-- `bell s = exp (-1/(1 - s²))` for `|s| < 1` and zero elsewhere. -/
theorem bell_eq (s : ℝ) : bell s = if |s| < 1 then Real.exp (-1 / (1 - s ^ 2)) else 0 := by
  have e : |s| < 1 ↔ 0 < 1 - s ^ 2 := by rw [← sq_lt_one_iff_abs_lt_one, sub_pos]
  by_cases h : |s| < 1
  · rw [ite_eq_left h, bell, expNegInvGlue, ite_eq_right (not_le.2 (e.1 h)), neg_div, one_div]
  · rw [ite_eq_right h, bell, expNegInvGlue, ite_eq_left (not_lt.1 (fun h' => h (e.2 h')))]

/-- The tooth with centre `c`, full width `w` and integral 1. -/
def tableTooth (c w y : ℝ) : ℝ := bell (2 * (y - c) / w) / ∫ x, bell (2 * (x - c) / w)

/-- The teeth 1, 2, 3, 4 of Table I. -/
def tableTeeth (d : ℝ) : Fin 4 → ℝ → ℝ :=
  ![tableTooth (-2) 0.3, tableTooth (-1) 0.3, tableTooth (-(3 * d / 2)) d, tableTooth (3 * d / 2) d]

section one
variable {c w : ℝ}

lemma arg_lt (hw : 0 < w) (y : ℝ) : |2 * (y - c) / w| < 1 ↔ y ∈ Ioo (c - w / 2) (c + w / 2) := by
  rw [abs_div, abs_of_pos hw, div_lt_one hw, abs_lt, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma bell_arg_contDiff (c w : ℝ) : ContDiff ℝ ∞ fun y => bell (2 * (y - c) / w) :=
  bell_contDiff.comp (by fun_prop)

lemma bell_arg_zero (hw : 0 < w) {y : ℝ} (hy : y ∉ Ioo (c - w / 2) (c + w / 2)) :
    bell (2 * (y - c) / w) = 0 := by
  by_contra h
  exact hy ((arg_lt hw y).1 ((bell_pos_iff _).1 ((bell_nonneg _).lt_of_ne' h)))

lemma bell_arg_compact (hw : 0 < w) : HasCompactSupport fun y => bell (2 * (y - c) / w) :=
  HasCompactSupport.intro (isCompact_Icc (a := c - w / 2) (b := c + w / 2)) fun _ hy =>
    bell_arg_zero hw fun h => hy (Ioo_subset_Icc_self h)

lemma area_pos (hw : 0 < w) : 0 < ∫ x, bell (2 * (x - c) / w) := by
  refine (bell_arg_contDiff c w).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := c)
    (bell_arg_compact hw) (fun u => bell_nonneg _) ?_
  exact ((bell_pos_iff _).2 (by simp)).ne'

/-- Each tooth has integral 1. -/
theorem tableTooth_integral (hw : 0 < w) : ∫ y, tableTooth c w y = 1 := by
  simp only [tableTooth, integral_div]
  exact div_self (area_pos hw).ne'

theorem tableTooth_pos_iff (hw : 0 < w) (y : ℝ) :
    0 < tableTooth c w y ↔ y ∈ Ioo (c - w / 2) (c + w / 2) := by
  rw [tableTooth, div_pos_iff_of_pos_right (area_pos hw), bell_pos_iff, arg_lt hw]

lemma tableTooth_nonneg (hw : 0 < w) (y : ℝ) : 0 ≤ tableTooth c w y :=
  div_nonneg (bell_nonneg _) (area_pos hw).le

lemma tableTooth_single (hw : 0 < w) : IsSingleTooth (tableTooth c w) :=
  ⟨c - w / 2, c + w / 2, by linarith, tableTooth_pos_iff hw⟩

lemma tableTooth_contDiff (c w : ℝ) : ContDiff ℝ ∞ (tableTooth c w) :=
  (bell_arg_contDiff c w).div_const _

lemma tsupport_tableTooth (hw : 0 < w) {y : ℝ} (hy : y ∈ tsupport (tableTooth c w)) :
    c - w / 2 ≤ y ∧ y ≤ c + w / 2 := by
  have : tsupport (tableTooth c w) ⊆ Icc (c - w / 2) (c + w / 2) := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    exact Ioo_subset_Icc_self ((tableTooth_pos_iff hw x).1 ((tableTooth_nonneg hw x).lt_of_ne' hx))
  exact this hy

lemma tableTooth_compact (hw : 0 < w) : HasCompactSupport (tableTooth c w) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    fun _ hy => tsupport_tableTooth hw hy

end one

section table
variable {d : ℝ}

theorem tableTeeth_single (h0 : 0 < d) (i : Fin 4) : IsSingleTooth (tableTeeth d i) := by
  fin_cases i
  exacts [tableTooth_single (by norm_num), tableTooth_single (by norm_num), tableTooth_single h0,
    tableTooth_single h0]

theorem tableTeeth_integral (h0 : 0 < d) (i : Fin 4) : ∫ y, tableTeeth d i y = 1 := by
  fin_cases i
  exacts [tableTooth_integral (by norm_num), tableTooth_integral (by norm_num),
    tableTooth_integral h0, tableTooth_integral h0]

/-- Where the closed teeth lie. -/
lemma table_mem (h0 : 0 < d) :
    (∀ y ∈ tsupport (tableTeeth d 0), -2.15 ≤ y ∧ y ≤ -1.85) ∧
    (∀ y ∈ tsupport (tableTeeth d 1), -1.15 ≤ y ∧ y ≤ -0.85) ∧
    (∀ y ∈ tsupport (tableTeeth d 2), -(2 * d) ≤ y ∧ y ≤ -d) ∧
    (∀ y ∈ tsupport (tableTeeth d 3), d ≤ y ∧ y ≤ 2 * d) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have := tsupport_tableTooth (c := -2) (w := 0.3) (by norm_num) hy
    constructor <;> linarith [this.1, this.2]
  · have := tsupport_tableTooth (c := -1) (w := 0.3) (by norm_num) hy
    constructor <;> linarith [this.1, this.2]
  · have := tsupport_tableTooth (c := -(3 * d / 2)) (w := d) h0 hy
    constructor <;> linarith [this.1, this.2]
  · have := tsupport_tableTooth (c := 3 * d / 2) (w := d) h0 hy
    constructor <;> linarith [this.1, this.2]

/-- The profiles are bounded. -/
theorem tableTeeth_bounded (h0 : 0 < d) : ∃ N, ∀ i y, tableTeeth d i y ≤ N := by
  have hb (c w : ℝ) (hw : 0 < w) (y : ℝ) :
      tableTooth c w y ≤ Real.exp (-1) / ∫ x, bell (2 * (x - c) / w) :=
    div_le_div_of_nonneg_right (bell_le _) (area_pos hw).le
  have hi : ∀ i, ∃ N, ∀ y, tableTeeth d i y ≤ N := by
    intro i
    fin_cases i
    exacts [⟨_, hb _ _ (by norm_num)⟩, ⟨_, hb _ _ (by norm_num)⟩, ⟨_, hb _ _ h0⟩, ⟨_, hb _ _ h0⟩]
  choose N hN using hi
  exact ⟨∑ i, |N i|, fun i y => (hN i y).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |N i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))⟩

/-- The teeth of Table I are admissible, up to the bound `N` on their height. -/
theorem tableTeeth_upTo (h0 : 0 < d) (h1 : d ≤ 0.05) {N : ℝ} (hN : ∀ i y, tableTeeth d i y ≤ N) :
    TeethUpTo N (tableTeeth d) := by
  obtain ⟨m0, m1, m2, m3⟩ := table_mem h0
  refine ⟨?_, ?_, ?_, hN, ?_⟩
  · intro i
    fin_cases i <;> exact tableTooth_contDiff _ _
  · intro i
    fin_cases i
    exacts [tableTooth_compact (by norm_num), tableTooth_compact (by norm_num),
      tableTooth_compact h0, tableTooth_compact h0]
  · intro i
    fin_cases i
    exacts [tableTooth_nonneg (by norm_num), tableTooth_nonneg (by norm_num),
      tableTooth_nonneg h0, tableTooth_nonneg h0]
  · have key : ∀ i j : Fin 4, i < j →
        Disjoint (tsupport (tableTeeth d i)) (tsupport (tableTeeth d j)) := by
      intro i j hij
      rw [disjoint_left]
      intro y hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj hij
      · linarith [(m0 y hi).2, (m1 y hj).1]
      · linarith [(m0 y hi).2, (m2 y hj).1]
      · linarith [(m0 y hi).2, (m3 y hj).1]
      · linarith [(m1 y hi).2, (m2 y hj).1]
      · linarith [(m1 y hi).2, (m3 y hj).1]
      · linarith [(m2 y hi).2, (m3 y hj).1]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    exacts [key i j h, (key j i h).symm]

lemma bound_pos (h0 : 0 < d) {N : ℝ} (hN : ∀ i y, tableTeeth d i y ≤ N) : 0 < N := by
  obtain ⟨a, b, hab, H⟩ := tableTeeth_single h0 0
  exact ((H ((a + b) / 2)).2 ⟨by linarith, by linarith⟩).trans_le (hN 0 _)

/-- In Table I tooth 1 is the outer one, so the closeness condition is used with 1 and 2 exchanged. All
cross-ratios are at most `1.2378` (numerically at most 1.155). -/
theorem tableTeeth_close (h0 : 0 < d) (h1 : d ≤ 0.05) : Close 1.2378 (swap12 (tableTeeth d)) := by
  obtain ⟨m0, m1, m2, m3⟩ := table_mem h0
  intro b hb a ha s hs t ht
  rw [swap12_zero] at ha
  rw [swap12_one] at hb
  rw [swap12_two] at hs
  rw [swap12_three] at ht
  obtain ⟨b0, b1⟩ := m0 b hb
  obtain ⟨a0, a1⟩ := m1 a ha
  obtain ⟨s0, s1⟩ := m2 s hs
  obtain ⟨t0, t1⟩ := m3 t ht
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have u : (t - s) * (a - b) ≤ 0.2 * 1.3 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have l : 1.85 * 0.75 ≤ (t - b) * (s - a) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have e : (t - a) * (s - b) = (t - b) * (s - a) + (t - s) * (a - b) := by ring
  norm_num at u l
  rw [e]
  linarith only [u, l]

/-- **The violation for the teeth of Table I**, at every small enough height `h` and, for each such
`h`, at every small enough tilt `τ`. `N` is any bound on the heights of the profiles; it only fixes how far out the slice
`t = -(1-τ)/(1+τ) min(|x|, N h)` is tilted. -/
theorem tableI_violation (h0 : 0 < d) (h1 : d ≤ 0.05) {N : ℝ} (hN : ∀ i y, tableTeeth d i y ≤ N) :
    ViolatesNearNullUpTo N (tableTeeth d) :=
  violation_of_close_profiles (bound_pos h0 hN) (tableTeeth_upTo h0 h1 hN) (tableTeeth_single h0)
    (.inr (tableTeeth_close h0 h1))

/-- The number in the column `Δ` of Table I, as an integral over one point in each tooth: `a` in tooth
2, `b` in tooth 1, `s` in tooth 3, `t` in tooth 4. -/
def tableDelta (d : ℝ) : ℝ :=
  -(9 / Real.pi ^ 3) * ∫ q : ℝ × ℝ × ℝ × ℝ,
    tableTeeth d 1 q.1 * tableTeeth d 0 q.2.1 * tableTeeth d 2 q.2.2.1 * tableTeeth d 3 q.2.2.2
      * (crossVal (1 / crossRatio q.1 q.2.1 q.2.2.1 q.2.2.2)
        / ((q.2.2.1 - q.1) * (q.2.2.2 - q.1) * (q.2.2.1 - q.2.1) * (q.2.2.2 - q.2.1)) ^ 2)

/-- It is `-2 ∫ Φ₁ Φ₂ tr(σ₃ σ₄) dA₀`, the coefficient in eq. (12) of the notes. -/
theorem tableDelta_eq (h0 : 0 < d) (h1 : d ≤ 0.05) :
    tableDelta d = -2 * shearOverlap (tableTeeth d) := by
  obtain ⟨N, hN⟩ := tableTeeth_bounded h0
  obtain ⟨m0, m1, m2, m3⟩ := table_mem h0
  refine (delta_closed_swap (bound_pos h0 hN) (tableTeeth_upTo h0 h1 hN)
    fun b hb a ha s hs t ht => ⟨?_, ?_, ?_⟩).symm
  · linarith [(m0 b hb).2, (m1 a ha).1]
  · linarith [(m1 a ha).2, (m2 s hs).1]
  · linarith [(m2 s hs).2, (m3 t ht).1]

/-- **The column `Δ` is negative** for every `0 < d ≤ 0.05`. -/
theorem tableDelta_neg (h0 : 0 < d) (h1 : d ≤ 0.05) : tableDelta d < 0 := by
  obtain ⟨N, hN⟩ := tableTeeth_bounded h0
  have hp : 0 < shearOverlap (swap12 (tableTeeth d)) :=
    overlap_pos_upTo (bound_pos h0 hN) (tableTeeth_upTo h0 h1 hN).swap12
      (swap12_ne_zero fun i => (tableTeeth_single h0 i).ne_zero) (tableTeeth_close h0 h1)
  rw [shearOverlap_swap12] at hp
  rw [tableDelta_eq h0 h1]
  linarith

/-- **What the column `Δ` is.** On the two null planes, at every small enough height `h`, the ten HRT
surfaces exist, and `Δ / h⁴` at every small enough cutoff is within `η` of `tableDelta d`. -/
theorem tableI_delta (h0 : 0 < d) (h1 : d ≤ 0.05) :
    ∀ η > 0, ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁,
      (∀ I ∈ regions, ∃ S, IsHRT (edge (tableTeeth d) h 0 I) S) ∧
      ∀ S : Finset (Fin 4) → Surface, (∀ I ∈ regions, IsHRT (edge (tableTeeth d) h 0 I) (S I)) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧
          |DeltaAt S ε / h ^ 4 - tableDelta d| ≤ η := by
  obtain ⟨N, hN⟩ := tableTeeth_bounded h0
  rw [tableDelta_eq h0 h1]
  exact delta_leading (bound_pos h0 hN) (tableTeeth_upTo h0 h1 hN)

/-- **What the columns `I(1:2|H3)`, `I(1:2|H4)`, `I(1:2|H34)` are**: the numbers `infoCoeff (tableTeeth d) C`
for `C = {2}, {3}, {2, 3}`, in the same sense. -/
theorem tableI_info (h0 : 0 < d) (h1 : d ≤ 0.05) :
    ∀ η > 0, ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁,
      (∀ I, (I ∈ regions ∨ {0, 1} ⊆ I) → ∃ S, IsHRT (edge (tableTeeth d) h 0 I) S) ∧
      ∀ C ∈ ({{2}, {3}, {2, 3}} : Finset (Finset (Fin 4))), ∀ S : Finset (Fin 4) → Surface,
        (∀ I, (I ∈ regions ∨ {0, 1} ⊆ I) → IsHRT (edge (tableTeeth d) h 0 I) (S I)) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((S (insert 0 C)).area ε ≠ ⊤ ∧ (S (insert 1 C)).area ε ≠ ⊤ ∧
          (S C).area ε ≠ ⊤ ∧ (S ({0, 1} ∪ C)).area ε ≠ ⊤) ∧
          |(((S (insert 0 C)).area ε).toReal + ((S (insert 1 C)).area ε).toReal
              - ((S C).area ε).toReal - ((S ({0, 1} ∪ C)).area ε).toReal) / h ^ 4
            - infoCoeff (tableTeeth d) C| ≤ η := by
  obtain ⟨N, hN⟩ := tableTeeth_bounded h0
  exact info_leading (bound_pos h0 hN) (tableTeeth_upTo h0 h1 hN)

end table

/-- **The three rows of Table I.** -/
theorem tableI_rows : ∀ d ∈ ({0.05, 0.025, 0.0125} : Set ℝ), tableDelta d < 0 ∧
    ∃ N, (∀ i y, tableTeeth d i y ≤ N) ∧ ViolatesNearNullUpTo N (tableTeeth d) := by
  intro d hd
  have h : 0 < d ∧ d ≤ 0.05 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num
  obtain ⟨N, hN⟩ := tableTeeth_bounded h.1
  exact ⟨tableDelta_neg h.1 h.2, N, hN, tableI_violation h.1 h.2 hN⟩

end CleanHRT.TwoTeeth

#print axioms CleanHRT.TwoTeeth.tableI_violation
#print axioms CleanHRT.TwoTeeth.tableDelta_neg
#print axioms CleanHRT.TwoTeeth.tableI_delta
#print axioms CleanHRT.TwoTeeth.tableI_info
#print axioms CleanHRT.TwoTeeth.tableI_rows
#print axioms CleanHRT.TwoTeeth.violation_of_close_profiles
