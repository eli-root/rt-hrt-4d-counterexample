import TwoTeeth.Overlap
import CleanHRT.Statement
import CleanExist.Main

/-!
# Two single neighbours are not enough by themselves

If every cross-ratio `(t - a)(s - b) / ((t - b)(s - a))` of the four teeth is between `1.238` and `2`,
the integral in (12) is negative, and `Δ > 0` on the null planes at every small enough height.
Nothing is claimed for larger cross-ratios. (Numerically the kernel is negative up to about 17.4 and
positive again beyond.)
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT.TwoTeeth
open CleanHRT

theorem overlap_neg {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (hne : ∀ i, g i ≠ 0)
    (hK : ∀ a ∈ tsupport (g 0), ∀ b ∈ tsupport (g 1), ∀ s ∈ tsupport (g 2), ∀ t ∈ tsupport (g 3),
      pointKernel a b s t < 0) : shearOverlap g < 0 := by
  rw [overlap_eq hg]
  refine mul_neg_of_pos_of_neg (by have := Real.pi_pos; positivity) ?_
  rw [← neg_pos, ← integral_neg]
  have n := hg.nonneg
  have w (q : ℝ × ℝ × ℝ × ℝ) : 0 ≤ g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (n 0 _) (n 1 _)) (n 2 _)) (n 3 _)
  have key (q : ℝ × ℝ × ℝ × ℝ) (hq : g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 ≠ 0) :
      pointKernel q.1 q.2.1 q.2.2.1 q.2.2.2 < 0 := by
    simp only [mul_ne_zero_iff] at hq
    exact hK _ (subset_tsupport _ hq.1.1.1) _ (subset_tsupport _ hq.1.1.2)
      _ (subset_tsupport _ hq.1.2) _ (subset_tsupport _ hq.2)
  refine (integral_pos_iff_support_of_nonneg (fun q => ?_)
    (overlap_integrand_integrable hg).neg).2 ?_
  swap
  · have c (i) := (hg.smooth i).continuous
    have ho : IsOpen {q : ℝ × ℝ × ℝ × ℝ |
        g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 ≠ 0} := by
      refine isOpen_ne_fun ?_ continuous_const
      exact ((((c 0).comp (by fun_prop)).mul ((c 1).comp (by fun_prop))).mul
        ((c 2).comp (by fun_prop))).mul ((c 3).comp (by fun_prop))
    choose x hx using fun i => Function.ne_iff.1 (hne i)
    refine (ho.measure_pos volume ⟨(x 0, x 1, x 2, x 3), ?_⟩).trans_le (measure_mono ?_)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hx 0) (hx 1)) (hx 2)) (hx 3)
    · exact fun q hq => neg_ne_zero.2 (mul_ne_zero hq (key q hq).ne)
  · by_cases hq : g 0 q.1 * g 1 q.2.1 * g 2 q.2.2.1 * g 3 q.2.2.2 = 0
    · simp only [Pi.zero_apply, Pi.neg_apply, hq, zero_mul, neg_zero, le_refl]
    · exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (w q) (key q hq).le)

/-- Teeth in the order 2, 1, 3, 4 with every cross-ratio between `1.238` and `2`. -/
def Apart (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∀ b ∈ tsupport (g 1), ∀ a ∈ tsupport (g 0), ∀ s ∈ tsupport (g 2), ∀ t ∈ tsupport (g 3),
    b < a ∧ a < s ∧ s < t ∧ 1.238 ≤ crossRatio a b s t ∧ crossRatio a b s t ≤ 2

theorem overlap_neg_of_apart {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (hne : ∀ i, g i ≠ 0)
    (hc : Apart g) : shearOverlap g < 0 := by
  refine overlap_neg hg hne fun a ha b hb s hs t ht => ?_
  obtain ⟨hba, has, hst, h1, h2⟩ := hc b hb a ha s hs t ht
  exact pointKernel_neg hba has hst h1 h2

/-- With a negative overlap integral, `Δ` is positive on the null planes at every small height. -/
theorem delta_pos_of_overlap_neg {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (hneg : shearOverlap g < 0) :
    ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∃ m > 0, ∀ S : Finset (Fin 4) → Surface,
      (∀ I ∈ regions, IsHRT (edge g h 0 I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧ m ≤ DeltaAt S ε := by
  obtain ⟨h₁, h0, H⟩ := eq12 g hg (hrtGraphsExist hg) (-shearOverlap g) (by linarith)
  refine ⟨h₁, h0, fun h hh => ⟨h ^ 4 * -shearOverlap g, ?_, fun S hS => ?_⟩⟩
  · have := hh.1
    exact mul_pos (by positivity) (by linarith)
  · filter_upwards [H h hh S hS] with ε hε
    refine ⟨hε.1, ?_⟩
    have := (abs_le.1 hε.2).1
    linarith

/-- Four single teeth, 3 and 4 neighbours but apart: centres -1, -2, 0, 2, radius 1/10. -/
def farTeeth : Fin 4 → ℝ → ℝ :=
  ![bumpAt (-1) (1 / 10) (by norm_num), bumpAt (-2) (1 / 10) (by norm_num),
    bumpAt 0 (1 / 10) (by norm_num), bumpAt 2 (1 / 10) (by norm_num)]

theorem farTeeth_single (i : Fin 4) : IsSingleTooth (farTeeth i) := by
  fin_cases i
  all_goals exact bumpAt_single _ _ (by norm_num)

theorem farTeeth_teeth : Teeth farTeeth := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> exact ContDiffBump.contDiff _
  · intro i; fin_cases i <;> exact ContDiffBump.hasCompactSupport _
  · intro i y; fin_cases i <;> exact ContDiffBump.nonneg _
  · intro i y; fin_cases i <;> exact ContDiffBump.le_one _
  · intro i j hij
    rw [disjoint_left]
    intro y hi hj
    fin_cases i <;> fin_cases j <;> simp [farTeeth] at hi hj hij
    all_goals
      have H := tsupport_bumpAt _ hi
      have G := tsupport_bumpAt _ hj
      rw [abs_le] at H G
      linarith

theorem farTeeth_apart : Apart farTeeth := by
  intro b hb a ha s hs t ht
  have hb := abs_le.1 (tsupport_bumpAt (c := -2) (r := 1 / 10) (by norm_num) hb)
  have ha := abs_le.1 (tsupport_bumpAt (c := -1) (r := 1 / 10) (by norm_num) ha)
  have hs := abs_le.1 (tsupport_bumpAt (c := 0) (r := 1 / 10) (by norm_num) hs)
  have ht := abs_le.1 (tsupport_bumpAt (c := 2) (r := 1 / 10) (by norm_num) ht)
  have p : 0 < (t - b) * (s - a) := mul_pos (by linarith) (by linarith)
  have u1 : (t - s) * (a - b) ≤ 2.2 * 1.2 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have l1 : 1.8 * 0.8 ≤ (t - s) * (a - b) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have u2 : (t - b) * (s - a) ≤ 4.2 * 1.2 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have l2 : 3.8 * 0.8 ≤ (t - b) * (s - a) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [crossRatio, le_div_iff₀ p]; nlinarith
  · rw [crossRatio, div_le_iff₀ p]; nlinarith

/-- **No violation on the null planes for `farTeeth`**: at every small enough height the ten HRT
surfaces exist and `Δ > 0`. -/
theorem farTeeth_delta_pos :
    ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, (∀ I ∈ regions, ∃ S, IsHRT (edge farTeeth h 0 I) S) ∧
      ∃ m > 0, ∀ S : Finset (Fin 4) → Surface,
        (∀ I ∈ regions, IsHRT (edge farTeeth h 0 I) (S I)) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧ m ≤ DeltaAt S ε := by
  obtain ⟨h₁, h1, H1⟩ := delta_pos_of_overlap_neg farTeeth_teeth
    (overlap_neg_of_apart farTeeth_teeth (fun i => (farTeeth_single i).ne_zero) farTeeth_apart)
  obtain ⟨h₂, h2, H2⟩ := (hrtGraphsExist farTeeth_teeth).exists_hrt farTeeth_teeth
  refine ⟨min h₁ h₂, lt_min h1 h2, fun h hh => ⟨fun I hI => ?_,
    H1 h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩⟩⟩
  obtain ⟨τ₁, t1, T⟩ := H2 h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
  obtain ⟨f, -, hf⟩ := T 0 ⟨le_rfl, t1.le⟩ I hI
  exact ⟨_, hf⟩

end CleanHRT.TwoTeeth

#print axioms CleanHRT.TwoTeeth.farTeeth_delta_pos
