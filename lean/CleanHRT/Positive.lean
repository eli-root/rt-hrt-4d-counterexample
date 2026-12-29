import CleanHRT.Domination

/-! Strict positivity of the limiting diagonal form, and selection of a finite comb. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

/-- At this point the entire right envelope sees the negative lobe of Kx. -/
lemma bump_xx_neg : xx (bump 2) (2,5) < 0 := by
  have hs : ((2,5) : Plane) ∈ upper := by norm_num [upper]
  have hc := (bump_smooth 2).continuous
  have hk := smooth_Kx.continuous
  have H : E Kx (bump 2) (2,5) < 0 := by
    have i := iaff hc (bump_compact 2) hk (2,5) hs
    have q : 0 < ∫ r, -(Kx r * bump 2 (2-5*r)) := by
      refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop) i.neg ?_ ?_
      · intro r
        change 0 ≤ -(Kx r * bump 2 (2-5*r))
        by_cases h : bump 2 (2-5*r) = 0
        · simp [h]
        have e := abs_le.mp (bump_loc (subset_tsupport _ h))
        have t : r^2 ≤ 1/100 := by nlinarith [show -1/10 ≤ r by linarith,show r ≤ 1/10 by linarith]
        have b : -6+36*r^2-6*r^4 ≤ 0 := by linarith [show 0 ≤ r^4 by positivity]
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) b)
            (by positivity)) (bump_nn _ _))
      · norm_num [Kx,bump_center,Real.pi_ne_zero]
    rw [integral_neg, neg_pos] at q
    exact q
  rw [(shear_kernels (bump_smooth 2) (bump_compact 2) _ hs).1]
  exact div_neg_of_neg_of_pos H (by norm_num)

/-- The limit cannot vanish. The weight is strictly positive at (2,5), and the
diagonal pairing contains the square of the nonzero component there. -/
theorem diagonal_positive :
    0 < ∫ s in upper, density (bump 2) (bump 2) s := by
  obtain ⟨W,hW,hw⟩ := density_majorant
  have hd := density_cont (bump_smooth 2) (bump_compact 2) (bump_smooth 2) (bump_compact 2)
  have hb (x : ℝ) : |bump 2 x| ≤ bump 2 x := (abs_of_nonneg (bump_nn _ _)).le
  have hi : IntegrableOn (density (bump 2) (bump 2)) upper :=
    hW.integrableOn.mono' (hd.aestronglyMeasurable isOpen_upper.measurableSet) (by
      filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
      exact hw _ _ (bump_smooth 2) (bump_compact 2) hb (bump_smooth 2) (bump_compact 2) hb s hs)
  have hn : 0 ≤ᵐ[volume.restrict upper] density (bump 2) (bump 2) := by
    filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
    change 0 ≤ density _ _ s
    have t := bump_ext_pos (-5) s hs
    have u := bump_ext_pos (-2) s hs
    unfold density
    simp only [← sq]
    positivity
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro h
  have he := Measure.eqOn_open_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp h.symm) isOpen_upper hd continuousOn_const
  have hs : ((2,5) : Plane) ∈ upper := by norm_num [upper]
  have p : 0 < density (bump 2) (bump 2) (2,5) := by
    have t := bump_ext_pos (-5) _ hs
    have u := bump_ext_pos (-2) _ hs
    have v := sq_pos_of_ne_zero bump_xx_neg.ne
    unfold density
    simp only [← sq]
    exact div_pos (mul_pos (mul_pos t u) (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg v (sq_nonneg _)))) (by norm_num)
  exact p.ne' (he hs)

theorem comb_positive : ∀ᶠ n in atTop, 0 < shearOverlap (comb n) :=
  comb_limit.eventually (lt_mem_nhds (mul_pos diagonal_positive
    (mul_pos (mask_positive 1 (.inl rfl)) (mask_positive (-1) (.inr rfl)))))

theorem teeth_witness : ∃ g, Teeth g ∧ 0 < shearOverlap g := by
  obtain ⟨n,hn⟩ := comb_positive.exists
  exact ⟨comb n,comb_teeth n,hn⟩

end CleanHRT
