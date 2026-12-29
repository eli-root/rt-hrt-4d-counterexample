import CleanHRT.Comb

/-! Uniform integrability for the two oscillating shear factors. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

private lemma cross_le {x y u v w : ℝ} (hx : |x| ≤ w) (hy : |y| ≤ w)
    (hu : |u| ≤ w) (hv : |v| ≤ w) : |2*(x*u+y*v)| ≤ 4*w^2 := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have t := abs_add_le (x*u) (y*v)
  rw [abs_mul,abs_mul] at t
  linarith [mul_le_mul hx hu (abs_nonneg _) ((abs_nonneg _).trans hx),
    mul_le_mul hy hv (abs_nonneg _) ((abs_nonneg _).trans hy)]

lemma density_estimate {a b : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a) (da : ∀ x, |a x| ≤ bump 2 x)
    (hb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b) (db : ∀ x, |b x| ≤ bump 2 x)
    (s : Plane) (hs : s ∈ upper) :
    |density a b s| ≤ 2304 * (ext (bump (-5)) s * ext (bump (-2)) s * ext (bump 2) s ^ 2 / s.2^6) := by
  have hz : 0 < s.2 := hs
  obtain ⟨x,y⟩ := shear_dom ha ca (bump_smooth 2).continuous (bump_compact 2) da s hs
  obtain ⟨u,v⟩ := shear_dom hb cb (bump_smooth 2).continuous (bump_compact 2) db s hs
  have p := mul_nonneg (ext_nonneg (bump_nn (-5)) s) (ext_nonneg (bump_nn (-2)) s)
  unfold density
  rw [abs_div, abs_mul, abs_of_nonneg p, abs_of_nonneg (sq_nonneg s.2)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cross_le x y u v) p)
    (sq_nonneg _)).trans_eq ?_
  ring

private lemma far_product {a b c z K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (_ua : a ≤ 1) (ub : b ≤ 1) (uc : c ≤ 1) (hz : 0 < z) (hK : 1 ≤ K)
    (h : c ≤ K*z^3 ∨ (a ≤ K*z^3 ∧ b ≤ K*z^3)) :
    a*b*c^2/z^6 ≤ (2*K^2) * ((a+c)*(1+z^2)⁻¹) := by
  have k0 : 0 ≤ K := by linarith
  by_cases h1 : z ≤ 1
  · have e : a*b*c^2 ≤ (a+c)*(K*z^3)^2 := by
      rcases h with t | ⟨t,v⟩
      · exact mul_le_mul ((mul_le_of_le_one_right ha ub).trans (le_add_of_nonneg_right hc))
          (pow_le_pow_left₀ hc t 2) (sq_nonneg _) (by positivity)
      rw [mul_comm (a*b), sq (K*z^3)]
      exact mul_le_mul ((show c^2 ≤ c by nlinarith).trans (le_add_of_nonneg_left ha))
        (mul_le_mul t v hb (by positivity)) (by positivity) (by positivity)
    calc
      _ ≤ (a+c)*(K*z^3)^2/z^6 := div_le_div_of_nonneg_right e (by positivity)
      _ = K^2*(a+c) := by field_simp
      _ ≤ _ := by
        have t : 1+z^2 ≤ 2 := by nlinarith
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left t (show 0 ≤ K^2*(a+c) by positivity)]
  have h2 : 1 ≤ z := le_of_not_ge h1
  have t : 1+z^2 ≤ 2*K^2*z^6 := by
    have u : z^2 ≤ z^6 := pow_le_pow_right₀ h2 (by decide)
    nlinarith [one_le_pow₀ (n := 6) h2,
      mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hK) (pow_nonneg hz.le 6)]
  have e : a*b*c^2 ≤ a+c :=
    (mul_le_of_le_one_right (mul_nonneg ha hb) (pow_le_one₀ hc uc)).trans
      ((mul_le_of_le_one_right ha ub).trans (le_add_of_nonneg_right hc))
  field_simp
  nlinarith only [mul_le_mul e t (by positivity) (show 0 ≤ a+c by positivity)]

private lemma bump_far (c : ℝ) :
    ∃ C, ∀ s ∈ upper, 2 ≤ |s.1 - c| → ext (bump c) s ≤ C * s.2^3 := by
  refine ⟨_, fun s hs ht => ext_far (bump_smooth c).continuous (bump_compact c) (bump_nn c)
    (δ := 1) one_pos s hs ?_⟩
  intro x hx
  have h := bump_loc (subset_tsupport _ hx)
  linarith [abs_sub_le s.1 x c]

theorem density_majorant :
    ∃ W : Plane → ℝ, Integrable W ∧ ∀ a b : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      (∀ x, |a x| ≤ bump 2 x) → ContDiff ℝ ∞ b → HasCompactSupport b → (∀ x, |b x| ≤ bump 2 x) →
      ∀ s ∈ upper, |density a b s| ≤ W s := by
  obtain ⟨A,hA⟩ := bump_far (-5)
  obtain ⟨B,hB⟩ := bump_far (-2)
  obtain ⟨C,hC⟩ := bump_far 2
  let K := max (max 1 A) (max B C)
  have hK : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have ka : A ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have kb : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have kc : C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have L c := ext_weight_integrable (bump_smooth c) (bump_compact c) (bump_nn c)
  refine ⟨_, (((L (-5)).add (L 2)).const_mul (2*K^2)).const_mul 2304,
    fun a b ha ca da hb cb db s hs => ?_⟩
  have hn c := ext_nonneg (bump_nn c) s
  have hu c := ext_le_one (bump_le c) (bump_smooth c).continuous (bump_compact c) s
  have hz : 0 < s.2 := hs
  refine (density_estimate ha ca da hb cb db s hs).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  dsimp
  rw [← add_mul]
  apply far_product (hn _) (hn _) (hn _) (hu _) (hu _) (hu _) hz hK
  by_cases h : s.1 ≤ 0
  · exact Or.inl ((hC s hs (by linarith [neg_le_abs (s.1-2)])).trans
      (mul_le_mul_of_nonneg_right kc (by positivity)))
  exact Or.inr ⟨(hA s hs (by linarith [le_abs_self (s.1- -5)])).trans
    (mul_le_mul_of_nonneg_right ka (by positivity)),
    (hB s hs (by linarith [le_abs_self (s.1- -2)])).trans
    (mul_le_mul_of_nonneg_right kb (by positivity))⟩

theorem comb_limit :
    Tendsto (fun n => shearOverlap (comb n)) atTop
      (𝓝 ((∫ s in upper, density (bump 2) (bump 2) s) * (meanMask (mask 1)*meanMask (mask (-1))))) := by
  obtain ⟨W,hW,hw⟩ := density_majorant
  simp only [overlap_comb, ← integral_mul_const]
  refine tendsto_integral_of_dominated_convergence W (fun n =>
    (density_cont (finger_smooth _ n) (finger_compact _ n) (finger_smooth _ n)
      (finger_compact _ n)).aestronglyMeasurable isOpen_upper.measurableSet)
    hW.integrableOn (fun n => ?_) ?_
  · have h c x : |finger c n x| ≤ bump 2 x := by
      rw [abs_of_nonneg (finger_bound c n x).1]; exact (finger_bound c n x).2
    filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
    exact hw _ _ (finger_smooth _ n) (finger_compact _ n) (h 1)
      (finger_smooth _ n) (finger_compact _ n) (h (-1)) s hs
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  exact density_limit s hs

end CleanHRT
