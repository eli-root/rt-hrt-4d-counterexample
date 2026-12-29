import CleanSecond.LinBoundsA

/-! Bounds for the linear extension, one lemma for each group of fields of `LinB`. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace LB

variable {a : ℝ → ℝ}

/-- `∃ C` form of an estimate, with `C ≥ 0`. -/
def Bd (p : Plane → Prop) (f w : Plane → ℝ) : Prop := ∃ C ≥ 0, ∀ s ∈ upper, p s → |f s| ≤ C * w s

lemma Bd.ev {p : Plane → Prop} {f w : Plane → ℝ} (hw : ∀ s ∈ upper, 0 ≤ w s) (h : Bd p f w) :
    ∀ᶠ C in atTop, ∀ s ∈ upper, p s → |f s| ≤ C * w s := by
  obtain ⟨C0,-,h⟩ := h
  filter_upwards [eventually_ge_atTop C0] with C hC s hs hp
  exact (h s hs hp).trans (mul_le_mul_of_nonneg_right hC (hw s hs))

lemma Bd.mk' {p : Plane → Prop} {f w : Plane → ℝ} (hw : ∀ s ∈ upper, 0 ≤ w s)
    (h : ∃ C, ∀ s ∈ upper, p s → |f s| ≤ C * w s) : Bd p f w := by
  obtain ⟨C,h⟩ := h
  exact ⟨max C 0, le_max_right _ _, fun s hs hp =>
    (h s hs hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw s hs))⟩

abbrev All (_ : Plane) : Prop := True

lemma bdc {f : Plane → ℝ} {c : ℝ} (h : ∀ s, |f s| ≤ c) : Bd All f fun _ => 1 :=
  Bd.mk' (by simp) ⟨c,fun s _ _ => (h s).trans (mul_one _).ge⟩

section global
variable (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
include ha hc

lemma g_v : Bd All (ext a) fun _ => 1 := by
  obtain ⟨B,b0,-,-⟩ := profile_bounds ha hc
  exact bdc fun s => E_bound P_int b0 s

lemma g_d (i) : Bd All (pd i (ext a)) fun _ => 1 := by
  obtain ⟨B,-,b1,-⟩ := profile_bounds ha hc
  fin_cases i
  · change Bd _ (pd 0 (ext a)) _
    rw [(pd_ext ha hc).1]
    exact bdc fun s => E_bound P_int b1 s
  · change Bd _ (pd 1 (ext a)) _
    rw [(pd_ext ha hc).2]
    exact bdc fun s => by rw [abs_neg]; exact E_bound rP_int b1 s

lemma g_dd (i j) : Bd All (pd i (pd j (ext a))) fun _ => 1 := by
  obtain ⟨B,-,-,b2⟩ := profile_bounds ha hc
  fin_cases i <;> fin_cases j
  · exact bdc fun s => ((congrArg abs (pd_two ha hc s).1).trans_le (E_bound P_int b2 s))
  · exact bdc fun s => ((congrArg abs (pd_two ha hc s).2.2.1).trans (abs_neg _)).trans_le (E_bound rP_int b2 s)
  · exact bdc fun s => ((congrArg abs (pd_two ha hc s).2.1).trans (abs_neg _)).trans_le (E_bound rP_int b2 s)
  · exact bdc fun s => ((congrArg abs (pd_two ha hc s).2.2.2).trans_le (E_bound r2P_int b2 s))

lemma g_b : Bd All (bq a) fun _ => 1 := by
  obtain ⟨C,-,h⟩ := radial_bound ha hc
  exact Bd.mk' (by simp) ⟨C,fun s hs _ => (h s hs).trans (mul_one _).ge⟩

lemma g_by : Bd All (pd 0 (bq a)) fun _ => 1 := by
  obtain ⟨C,h0,h⟩ := g_b (sm1 ha) hc.deriv
  exact ⟨C,h0,fun s hs t => by rw [pd0_bq ha hc hs]; exact h s hs t⟩

lemma g_bz : Bd All (pd 1 (bq a)) fun s => 1 / s.2 := by
  obtain ⟨C,h0,h⟩ := g_b ha hc
  obtain ⟨D,h1,h'⟩ := g_dd ha hc 1 1
  refine ⟨D+C,by positivity,fun s hs t => ?_⟩
  have hz : 0 < s.2 := hs
  rw [(pd_bq ha hc hs).2, abs_div, abs_of_pos hz, mul_one_div]
  gcongr
  have := (abs_sub (pd 1 (pd 1 (ext a)) s) (bq a s)).trans (add_le_add (h' s hs t) (h s hs t))
  linarith

end global

section far
lemma tail' {δ : ℝ} (hd : 0 < δ) {b : ℝ → ℝ} (hb : Continuous b) (hcb : HasCompactSupport b)
    (hn : ∀ s, Near δ b s → Near δ a s) (n : ℕ) (k : ℝ → ℝ)
    (hk : ∀ r, |k r| * (1+|r|)^(n+1) ≤ 8) :
    Bd (fun s => ¬ Near δ a s) (E k b) fun s => s.2^n / rho s^(n+1) := by
  obtain ⟨C,h⟩ := tail hb hcb hd n
  refine Bd.mk' (fun s hs => ?_) ⟨C,fun s hs hf => ?_⟩
  · have := rhoS_pos s; have : 0 < s.2 := hs; positivity
  · rw [← mul_div_assoc]; exact h s hs (fun H => hf (hn s H)) k hk

variable (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {δ : ℝ} (hd : 0 < δ)
include ha hc hd

lemma f_v : Bd (fun s => ¬ Near δ a s) (ext a) fun s => s.2^3 / rho s^4 :=
  tail' hd ha.continuous hc (fun _ => id) 3 P p_tail

lemma f_d (i) : Bd (fun s => ¬ Near δ a s) (pd i (ext a)) fun s => s.2^2 / rho s^3 := by
  have c := (sm1 ha).continuous
  fin_cases i
  · change Bd _ (pd 0 (ext a)) _
    rw [(pd_ext ha hc).1]
    exact tail' hd c hc.deriv (fun _ => near_deriv) 2 _ p_tail3
  · change Bd _ (pd 1 (ext a)) _
    rw [(pd_ext ha hc).2]
    simpa only [Bd, abs_neg] using tail' hd c hc.deriv (fun _ => near_deriv) 2 _ rp_tail3

lemma f_dd (i j) : Bd (fun s => ¬ Near δ a s) (pd i (pd j (ext a))) fun s => s.2 / rho s^2 := by
  have c := (sm1 (sm1 ha)).continuous
  have T := tail' hd c hc.deriv.deriv (fun _ h => near_deriv (near_deriv h)) 1
  simp only [pow_one, one_add_one_eq_two] at T
  fin_cases i <;> fin_cases j
  · change Bd _ (pd 0 (pd 0 (ext a))) _
    rw [funext fun s => (pd_two ha hc s).1]
    exact T _ p_tail2
  · change Bd _ (pd 0 (pd 1 (ext a))) _
    rw [funext fun s => (pd_two ha hc s).2.2.1]
    simpa only [Bd, abs_neg] using T _ rp_tail2
  · change Bd _ (pd 1 (pd 0 (ext a))) _
    rw [funext fun s => (pd_two ha hc s).2.1]
    simpa only [Bd, abs_neg] using T _ rp_tail2
  · change Bd _ (pd 1 (pd 1 (ext a))) _
    rw [funext fun s => (pd_two ha hc s).2.2.2]
    exact T _ r2p_tail2

lemma f_b : Bd (fun s => ¬ Near δ a s) (bq a) fun s => s.2 / rho s^3 := by
  obtain ⟨C,h0,h⟩ := f_d ha hc hd 1
  refine ⟨C,h0,fun s hs t => ?_⟩
  have hz : 0 < s.2 := hs
  rw [bq, abs_div, abs_of_pos hz, div_le_iff₀ hz]
  exact (h s hs t).trans_eq (by ring)

lemma f_by : Bd (fun s => ¬ Near δ a s) (pd 0 (bq a)) fun s => s.2 / rho s^3 := by
  obtain ⟨C,h0,h⟩ := f_b (sm1 ha) hc.deriv hd
  exact ⟨C,h0,fun s hs t => by rw [pd0_bq ha hc hs]; exact h s hs fun H => t (near_deriv H)⟩

lemma f_bz : Bd (fun s => ¬ Near δ a s) (pd 1 (bq a)) fun s => 1 / rho s^2 := by
  obtain ⟨C,h0,h⟩ := f_b ha hc hd
  obtain ⟨D,h1,h'⟩ := f_dd ha hc hd 1 1
  refine ⟨D+C,by positivity,fun s hs t => ?_⟩
  have hz : 0 < s.2 := hs
  have hr := rhoS_pos s
  rw [(pd_bq ha hc hs).2, abs_div, abs_of_pos hz, div_le_iff₀ hz]
  have e : s.2 / rho s^3 ≤ s.2 / rho s^2 := by
    gcongr
    · exact one_le_rho s
    · norm_num
  calc _ ≤ _ := (abs_sub (pd 1 (pd 1 (ext a)) s) (bq a s)).trans (add_le_add (h' s hs t) (h s hs t))
    _ ≤ D * (s.2 / rho s^2) + C * (s.2 / rho s^2) := by gcongr
    _ = _ := by ring

end far
end LB
end CleanHRT
