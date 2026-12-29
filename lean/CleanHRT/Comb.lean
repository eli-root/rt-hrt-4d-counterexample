import CleanHRT.Average
import CleanHRT.Bumps

/-! Two left teeth and a right envelope carrying disjoint periodic masks. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

def mask (c x : ℝ) := bump c (Real.cos x)
def finger (c : ℝ) (n : ℕ) := masked (bump 2) (mask c) n

lemma mask_period (c : ℝ) : Function.Periodic (mask c) (2*Real.pi) :=
  fun x => congrArg (bump c) (Real.cos_periodic x)

lemma mask_smooth (c : ℝ) : ContDiff ℝ ∞ (mask c) :=
  (bump_smooth c).comp Real.contDiff_cos

lemma mask_positive (c : ℝ) (h : c = 1 ∨ c = -1) : 0 < meanMask (mask c) := by
  have hp := Real.pi_pos
  apply div_pos _ (by positivity)
  refine intervalIntegral.integral_pos (by positivity) (mask_smooth c).continuous.continuousOn
    (fun _ _ => bump_nn _ _) ?_
  rcases h with rfl | rfl
  · exact ⟨0,⟨le_rfl, by positivity⟩,by simp [mask,bump_center]⟩
  exact ⟨Real.pi, ⟨hp.le,by linarith⟩,by simp [mask,bump_center]⟩

lemma finger_smooth (c n) : ContDiff ℝ ∞ (finger c n) := by
  have m := mask_smooth c
  have b := bump_smooth 2
  unfold finger masked
  fun_prop

lemma finger_compact (c n) : HasCompactSupport (finger c n) :=
  (bump_compact 2).mul_right (f' := fun y => mask c (n*y))

lemma finger_bound (c n y) : 0 ≤ finger c n y ∧ finger c n y ≤ bump 2 y :=
  ⟨mul_nonneg (bump_nn _ _) (bump_nn _ _), mul_le_of_le_one_right (bump_nn _ _) (bump_le _ _)⟩

lemma finger_loc {c n y} (h : y ∈ tsupport (finger c n)) :
    |y-2| ≤ 1/2 ∧ |Real.cos (n*y)-c| ≤ 1/2 := by
  refine ⟨bump_loc (tsupport_mul_subset_left (f := bump 2)
    (g := fun t => mask c (n*t)) h), ?_⟩
  have H : tsupport (finger c n) ⊆ (fun t : ℝ => Real.cos (n*t)) ⁻¹' tsupport (bump c) := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (by fun_prop))
    intro x hx
    exact subset_tsupport _ (right_ne_zero_of_mul (show bump 2 x * mask c (n*x) ≠ 0 from hx))
  exact bump_loc (H h)

def comb (n : ℕ) : Fin 4 → ℝ → ℝ := ![bump (-5),bump (-2),finger 1 n,finger (-1) n]

theorem comb_teeth (n) : Teeth (comb n) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    exacts [bump_smooth _,bump_smooth _,finger_smooth _ _,finger_smooth _ _]
  · intro i
    fin_cases i
    exacts [bump_compact _,bump_compact _,finger_compact _ _,finger_compact _ _]
  · intro i y
    fin_cases i
    exacts [bump_nn _ _,bump_nn _ _,(finger_bound _ _ _).1,(finger_bound _ _ _).1]
  · intro i y
    fin_cases i
    exacts [bump_le _ _,bump_le _ _,(finger_bound _ _ _).2.trans (bump_le _ _),
      (finger_bound _ _ _).2.trans (bump_le _ _)]
  intro i j hij
  rw [disjoint_left]
  intro y hi hj
  fin_cases i <;> fin_cases j <;> simp [comb] at hi hj hij
  all_goals
    first | have H := bump_loc hi; rw [abs_le] at H
          | have H := finger_loc hi; rw [abs_le,abs_le] at H
    first | have G := bump_loc hj; rw [abs_le] at G
          | have G := finger_loc hj; rw [abs_le,abs_le] at G
    linarith

lemma finger_average (c : ℝ) (s : Plane) (hs : s ∈ upper) :
    Tendsto (fun n => xx (finger c n) s) atTop (𝓝 (xx (bump 2) s * meanMask (mask c))) ∧
    Tendsto (fun n => xy (finger c n) s) atTop (𝓝 (xy (bump 2) s * meanMask (mask c))) := by
  have ex := E_average (bump_smooth 2) (bump_compact 2) smooth_Kx
    (mask_smooth c).continuous (mask_period c) s hs
  have ey := E_average (bump_smooth 2) (bump_compact 2) smooth_Ky
    (mask_smooth c).continuous (mask_period c) s hs
  have f n := shear_kernels (finger_smooth c n) (finger_compact c n) s hs
  have b := shear_kernels (bump_smooth 2) (bump_compact 2) s hs
  constructor
  · simp only [fun n => (f n).1,b.1,div_mul_eq_mul_div]
    exact ex.div_const _
  simp only [fun n => (f n).2,b.2,div_mul_eq_mul_div,neg_mul]
  exact ey.neg.div_const _

/-- The left extension factors and the shear pairing. -/
def density (a b : ℝ → ℝ) (s : Plane) :=
  ext (bump (-5)) s * ext (bump (-2)) s *
    (2*(xx a s*xx b s+xy a s*xy b s)) / s.2^2

lemma overlap_comb (n : ℕ) :
    shearOverlap (comb n) = ∫ s in upper, density (finger 1 n) (finger (-1) n) s := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  have H c := shear_form (finger_smooth c n) (finger_compact c n) s hs
  simp [comb, H, Matrix.trace_fin_two,density]
  ring

lemma density_cont {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b) : ContinuousOn (density a b) upper := by
  have A := shear_components ha ca
  have B := shear_components hb cb
  have L c := (ext_contDiff (bump_smooth c) (bump_compact c)).continuous
  exact (((L (-5)).mul (L (-2))).mul (continuous_const.mul
    ((A.1.mul B.1).add (A.2.1.mul B.2.1)))).continuousOn.div (continuous_snd.pow 2).continuousOn
      (fun s h => pow_ne_zero _ (ne_of_gt h))

lemma density_limit (s : Plane) (hs : s ∈ upper) :
    Tendsto (fun n => density (finger 1 n) (finger (-1) n) s) atTop
      (𝓝 (density (bump 2) (bump 2) s * (meanMask (mask 1)*meanMask (mask (-1))))) := by
  obtain ⟨a,b⟩ := finger_average 1 s hs
  obtain ⟨c,d⟩ := finger_average (-1) s hs
  convert (((a.mul c).add (b.mul d)).const_mul 2 |>.const_mul
    (ext (bump (-5)) s * ext (bump (-2)) s)).div_const (s.2^2) using 2
  all_goals unfold density
  all_goals ring
end CleanHRT
