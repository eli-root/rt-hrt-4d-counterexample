import CleanSecond.Thm1C

/-! Piece F2: Theorem 1 from the pieces of the interface. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace CleanHRT
namespace F2
open Slope

/-- `∫ ρ⁻⁴`. -/
def R4 : ℝ := ∫ s, (rho s ^ 4)⁻¹

lemma R4_nonneg : 0 ≤ R4 := integral_nonneg fun s => by unfold rho; positivity

/-- Energy constant and final constant; both do not depend on the height. -/
def cE (cK C : ℝ) : ℝ := 4 + 4 * (8 * cK * C ^ 3) ^ 2 * R4
def cT' (cT C : ℝ) : ℝ := cT * (16 * (4 * C ^ 3) ^ 3)
def cF (cK cT C : ℝ) : ℝ := cT' cT C * (R4 + cE cK C) + 2

lemma cF_nonneg {cK cT C : ℝ} (h : 0 ≤ cT) (hC : 0 ≤ C) : 0 ≤ cF cK cT C := by
  have := R4_nonneg
  unfold cF cT' cE; positivity

variable {g : Fin 4 → ℝ → ℝ} {C h R₀ cK cT : ℝ} {I : Finset (Fin 4)} {f n : Plane → ℝ × ℝ}

section
variable (hg : Teeth g) (BF : BoxFlux) (hcK : 0 ≤ cK)
  (hK : ∀ x : X, small x → ∀ t k : ℝ, crossLe x t → (∀ i, |x i| ≤ k) →
      ∀ i, |flux x i - x i| ≤ cK * t * k)
  (hC : 1 ≤ C) (h0 : 0 < h) (h1 : h ≤ 1)
  (hL : LBounds g C R₀ h 0 I) (hF : FBounds g C h 0 I f) (hN : Ray g C h I n)
include hg hcK hK hC h0 h1 hL hF hN

/-- Step (2), pointwise. -/
lemma energy_pt (s : Plane) (hs : s ∈ upper) :
    energy f (linear g h 0 I) s ≤ 2 * (test1 (linear g h 0 I) f s + test2 (linear g h 0 I) f s)
      + 4 * (8 * cK * C ^ 3) ^ 2 * h ^ 6 * (rho s ^ 4)⁻¹ := by
  have hz : 0 < s.2 := hs
  have hr := rhoP s
  set l := linear g h 0 I with hl
  have df := (fdiff hF s hs).differentiableAt (by norm_num)
  have dl := (ldiff (h := h) (I := I) hg).differentiable (by norm_num) s
  obtain ⟨f0, f1, f2, f3⟩ := grad_comp df
  obtain ⟨l0, l1, l2, l3⟩ := grad_comp dl
  have e := en_le (grad f s) (grad l s)
  have k := en_bound (x := flux (grad f s) - grad f s) fun i =>
    (K_bd hg hcK hK hC h0 h1 hL hF hN s hs i).1
  have t : test1 l f s + test2 l f s
      = dot (flux (grad f s) - grad l s) (grad f s - grad l s) / s.2 ^ 2 := by
    simp only [test1, test2, fluxTest]
    rw [pd_sub (F := fu f) (G := fu l) df.fst dl.fst, pd_sub (F := fu f) (G := fu l) df.fst dl.fst,
      pd_sub (F := fv f) (G := fv l) df.snd dl.snd, pd_sub (F := fv f) (G := fv l) df.snd dl.snd,
      ← f0, ← f1, ← f2, ← f3, ← l0, ← l1, ← l2, ← l3]
    simp only [dot, Pi.sub_apply]
    ring
  rw [t]
  have e2 : energy f l s ≤ (2 * dot (flux (grad f s) - grad l s) (grad f s - grad l s)
      + 4 * (8 * cK * C ^ 3 * h ^ 3 * (s.2 / rho s ^ 2)) ^ 2) / s.2 ^ 2 := by
    unfold energy
    exact div_le_div_of_nonneg_right (e.trans (by linarith)) (sq_nonneg _)
  refine e2.trans_eq ?_
  field_simp

/-- Step (3), pointwise. -/
lemma gap_pt (hcT : 0 ≤ cT)
    (hT : ∀ x y l : X, small x → small y →
      ∀ p q r k t t' : ℝ, |x 0 - l 0| ≤ p → |x 2 - l 2| ≤ p → |x 1 - l 1| ≤ q → |x 3 - l 3| ≤ q →
      (∀ i, |y i - l i| ≤ r) → (∀ i, |l i| ≤ k) → crossLe x t → crossLe y t →
      |l 0 * (x 1 - l 1)| ≤ t' → |l 0 * (x 3 - l 3)| ≤ t' → |l 2 * (x 1 - l 1)| ≤ t' →
      |l 2 * (x 3 - l 3)| ≤ t' →
      |2 * (area x - area y) + (l 0 * (x 1 - y 1) + l 2 * (x 3 - y 3))
          + (flux y 1 * (x 0 - y 0) + flux y 3 * (x 2 - y 2))|
        ≤ cT * (p * (q + r) + t * (t' + p * q + (k + p + r) * (p + r)) + t * (k + r) * (p + r)))
    (hs1 : 2 * C * h ≤ 1 / 10) (s : Plane) (hs : s ∈ upper) :
    |2 * (area (grad n s) / s.2 ^ 2 - area (grad f s) / s.2 ^ 2)
        + (test3 (linear g h 0 I) f n s + test4 f n s)|
      ≤ cT' cT C * (h ^ 6 * (rho s ^ 4)⁻¹ + energy f (linear g h 0 I) s) := by
  have hz : 0 < s.2 := hs
  have hr := rhoP s
  have P := mkPt hg hL hF hN s hs
  obtain ⟨a0, a1, b0, ba, d0, d1, bd⟩ := scale s hs
  set l := linear g h 0 I with hl
  have df := (fdiff hF s hs).differentiableAt (by norm_num)
  have dn := (hN.reg s hs).differentiableAt (by norm_num)
  obtain ⟨f0, f1, f2, f3⟩ := grad_comp df
  obtain ⟨n0, n1, n2, n3⟩ := grad_comp dn
  have sx : small (grad n s) := by
    have k i := (P.x_le hC h0 h1 a0 a1 b0 ba d1 i).trans hs1
    exact ⟨k 0, k 1, k 2, k 3⟩
  have key := P.T_le hC h0 h1 a0 a1 b0 ba d0 d1 bd hcT hT sx (grad_small (hF.good.slope s hs))
  have t : 2 * (area (grad n s) / s.2 ^ 2 - area (grad f s) / s.2 ^ 2)
        + (test3 l f n s + test4 f n s)
      = (2 * (area (grad n s) - area (grad f s))
          + (grad l s 0 * (grad n s 1 - grad f s 1) + grad l s 2 * (grad n s 3 - grad f s 3))
          + (flux (grad f s) 1 * (grad n s 0 - grad f s 0)
            + flux (grad f s) 3 * (grad n s 2 - grad f s 2))) / s.2 ^ 2 := by
    simp only [test3, test4, fluxTest]
    rw [pd_sub (F := fu n) (G := fu f) dn.fst df.fst, pd_sub (F := fu n) (G := fu f) dn.fst df.fst,
      pd_sub (F := fv n) (G := fv f) dn.snd df.snd, pd_sub (F := fv n) (G := fv f) dn.snd df.snd,
      f0, f1, f2, f3, n0, n1, n2, n3]
    ring
  rw [t, abs_div, abs_of_nonneg (sq_nonneg s.2)]
  refine (div_le_div_of_nonneg_right key (sq_nonneg _)).trans_eq ?_
  unfold energy cT'
  field_simp

lemma energy_cont : ContinuousOn (energy f (linear g h 0 I)) upper := by
  have c1 := grad_cont (fdiff hF)
  have c2 := grad_cont (f := linear g h 0 I) fun s _ => (ldiff hg).contDiffAt
  unfold energy
  refine div_cont ?_
  unfold en dot
  simp only [Pi.sub_apply]
  exact (((((c1 0).sub (c2 0)).mul ((c1 0).sub (c2 0))).add
    (((c1 1).sub (c2 1)).mul ((c1 1).sub (c2 1)))).add
    (((c1 2).sub (c2 2)).mul ((c1 2).sub (c2 2)))).add
    (((c1 3).sub (c2 3)).mul ((c1 3).sub (c2 3)))

include BF

/-- Steps (2) to (5) at one height: the two areas differ by `O(h⁶)` once the box is large. -/
lemma fixed_height (hcT : 0 ≤ cT)
    (hT : ∀ x y l : X, small x → small y →
      ∀ p q r k t t' : ℝ, |x 0 - l 0| ≤ p → |x 2 - l 2| ≤ p → |x 1 - l 1| ≤ q → |x 3 - l 3| ≤ q →
      (∀ i, |y i - l i| ≤ r) → (∀ i, |l i| ≤ k) → crossLe x t → crossLe y t →
      |l 0 * (x 1 - l 1)| ≤ t' → |l 0 * (x 3 - l 3)| ≤ t' → |l 2 * (x 1 - l 1)| ≤ t' →
      |l 2 * (x 3 - l 3)| ≤ t' →
      |2 * (area x - area y) + (l 0 * (x 1 - y 1) + l 2 * (x 3 - y 3))
          + (flux y 1 * (x 0 - y 0) + flux y 3 * (x 2 - y 2))|
        ≤ cT * (p * (q + r) + t * (t' + p * q + (k + p + r) * (p + r)) + t * (k + r) * (p + r)))
    (hs1 : 2 * C * h ≤ 1 / 10) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), |(∫ s in generatorBox ε, area (grad n s) / s.2 ^ 2)
      - ∫ s in generatorBox ε, area (grad f s) / s.2 ^ 2| ≤ cF cK cT C * h ^ 6 := by
  obtain ⟨⟨c1, t1⟩, ⟨c2, t2⟩⟩ := van12 hg BF hcK hK hC h0 h1 hL hF hN
  obtain ⟨c3, t3⟩ := van3 hg BF hcK hK hC h0 h1 hL hF hN
  obtain ⟨c4, t4⟩ := van4 hg BF hcK hK hC h0 h1 hL hF hN
  have h6 : 0 < h ^ 6 := by positivity
  have ev {F : ℝ → ℝ} (t : Tendsto F (𝓝[>] 0) (𝓝 0)) : ∀ᶠ ε in 𝓝[>] (0:ℝ), |F ε| ≤ h ^ 6 := by
    filter_upwards [(Metric.tendsto_nhds.1 t) (h ^ 6) h6] with ε he
    rw [Real.dist_eq, sub_zero] at he; exact he.le
  filter_upwards [ev t1, ev t2, ev t3, ev t4, self_mem_nhdsWithin] with ε e1 e2 e3 e4 hε
  have hε : 0 < ε := hε
  have ca := div_cont (area_cont hN.reg)
  have cb := div_cont (area_cont (fdiff hF))
  have cen := energy_cont hg hcK hK hC h0 h1 hL hF hN
  have cr : ContinuousOn (fun s => (rho s ^ 4)⁻¹) upper := rho4_cont.continuousOn
  have R := box_rho4 ε
  have RR : ∫ s, (rho s ^ 4)⁻¹ = R4 := rfl
  rw [RR] at R
  -- the energy
  have En : ∫ s in generatorBox ε, energy f (linear g h 0 I) s ≤ cE cK C * h ^ 6 := by
    have m := box_mono cen (((c1.add c2).const_smul (2:ℝ)).add
      (cr.const_smul (4 * (8 * cK * C ^ 3) ^ 2 * h ^ 6)))
      (fun s hs => energy_pt hg hcK hK hC h0 h1 hL hF hN s hs) hε
    refine m.trans ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have i1 : IntegrableOn (fun s => 2 * (test1 (linear g h 0 I) f s
      + test2 (linear g h 0 I) f s)) (generatorBox ε) := (box_int (c1.add c2) hε).const_mul 2
    rw [integral_add i1 ((box_int cr hε).const_mul _),
      integral_const_mul, integral_const_mul, integral_add (box_int c1 hε) (box_int c2 hε)]
    have k : 4 * (8 * cK * C ^ 3) ^ 2 * h ^ 6 * ∫ s in generatorBox ε, (rho s ^ 4)⁻¹
        ≤ 4 * (8 * cK * C ^ 3) ^ 2 * h ^ 6 * R4 := by gcongr
    unfold cE
    linarith [(abs_le.1 e1).2, (abs_le.1 e2).2]
  -- the second variation
  have D0 : 0 ≤ cT' cT C := by unfold cT'; positivity
  have G : |2 * ((∫ s in generatorBox ε, area (grad n s) / s.2 ^ 2)
      - ∫ s in generatorBox ε, area (grad f s) / s.2 ^ 2)
      + ((∫ s in generatorBox ε, test3 (linear g h 0 I) f n s)
        + ∫ s in generatorBox ε, test4 f n s)| ≤ cT' cT C * (h ^ 6 * R4 + cE cK C * h ^ 6) := by
    have i1 : IntegrableOn (fun s => 2 * (area (grad n s) / s.2 ^ 2 - area (grad f s) / s.2 ^ 2))
      (generatorBox ε) := ((box_int ca hε).sub (box_int cb hε)).const_mul 2
    have i2 : IntegrableOn (fun s => test3 (linear g h 0 I) f n s + test4 f n s)
      (generatorBox ε) := (box_int c3 hε).add (box_int c4 hε)
    rw [← integral_sub (box_int ca hε) (box_int cb hε), ← integral_const_mul,
      ← integral_add (box_int c3 hε) (box_int c4 hε), ← integral_add i1 i2]
    have b : ∫ s in generatorBox ε, cT' cT C * (h ^ 6 * (rho s ^ 4)⁻¹
        + energy f (linear g h 0 I) s) ≤ cT' cT C * (h ^ 6 * R4 + cE cK C * h ^ 6) := by
      rw [integral_const_mul, integral_add ((box_int cr hε).const_mul _) (box_int cen hε),
        integral_const_mul]
      gcongr
    refine le_trans ?_ b
    have i3 : IntegrableOn (fun s => cT' cT C * (h ^ 6 * (rho s ^ 4)⁻¹
        + energy f (linear g h 0 I) s)) (generatorBox ε) :=
      (((box_int cr hε).const_mul _).add (box_int cen hε)).const_mul _
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le i3 ?_
    filter_upwards [ae_restrict_mem (box_meas ε)] with s hs
    exact gap_pt hg hcK hK hC h0 h1 hL hF hN hcT hT hs1 s (box_sub hε hs)
  have G := abs_le.1 G
  have e3 := abs_le.1 e3
  have e4 := abs_le.1 e4
  have pos : 0 ≤ cT' cT C * (h ^ 6 * R4 + cE cK C * h ^ 6) := by
    have := R4_nonneg
    unfold cE; positivity
  unfold cF
  rw [abs_le]
  constructor <;> nlinarith [G.1, G.2, e3.1, e3.2, e4.1, e4.2]

end
end F2
open F2 Slope

/-- **Theorem 1 of the notes**, from the pieces: the HRT area and the area of the light-ray surface
agree up to `o(h⁴)` (in fact `O(h⁶)`) at every small height, once the cutoff is removed. -/
theorem theorem1_of {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (BF : BoxFlux) (aK : AlgK) (aT : AlgT)
    (GD : GraphData g) (RG : RayGraph g) : Theorem1 g := by
  obtain ⟨cK, hcK, hK⟩ := aK
  obtain ⟨cT, hcT, hT⟩ := aT
  obtain ⟨C₁, C₁0, R₀, a, a0, HG⟩ := GD
  obtain ⟨C₂, C₂0, b, b0, HR⟩ := RG
  set C := C₁ + C₂ + 1 with hC
  have C1 : 1 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  have F0 := cF_nonneg (cK := cK) hcT C0.le
  intro η hη
  set c := cF cK cT C with hc
  refine ⟨min (min a b) (min (min 1 (1 / (20 * C))) (η / (c + 1))),
    lt_min (lt_min a0 b0) (lt_min (lt_min one_pos (by positivity)) (by positivity)), ?_⟩
  intro h hh I _ S hS
  have h0 := hh.1
  have ha : h < a := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hb : h < b := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h1 : h < 1 := hh.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 : h < 1 / (20 * C) :=
    hh.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h3 : h < η / (c + 1) := hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs1 : 2 * C * h ≤ 1 / 10 := by
    rw [lt_div_iff₀ (by positivity)] at h2; linarith
  have hη' : c * h ^ 6 ≤ η * h ^ 4 := by
    rw [lt_div_iff₀ (by positivity)] at h3
    have k : c * h ^ 2 ≤ η := by
      have : h ^ 2 ≤ h := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this F0]
    calc c * h ^ 6 = c * h ^ 2 * h ^ 4 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨-, HG⟩ := HG h ⟨h0, ha⟩
  obtain ⟨hL, f, hF⟩ := HG 0 ⟨le_rfl, zero_le_one⟩ I
  obtain ⟨n, n1, n2, n3⟩ := HR h ⟨h0, hb⟩ I
  have hL := L_mono (show C₁ ≤ C by linarith) h0.le hL
  have hF := F_mono (show C₁ ≤ C by linarith) h0.le hF
  have hN : Ray g C h I n := R_mono (show C₂ ≤ C by linarith) h0.le ⟨n1, n3⟩
  filter_upwards [fixed_height hg BF hcK hK C1 h0 h1.le hL hF hN hcT hT hs1,
    self_mem_nhdsWithin] with ε e hε
  have hε : 0 < ε := hε
  have p (φ : Plane → Plane) : 0 ≤ ∫ s in generatorBox ε, area (grad φ s) / s.2 ^ 2 :=
    integral_nonneg fun s => div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  rw [hF.area S hS.1 ε, n2 ε hε, area_box (fdiff hF) hε, area_box n1 hε,
    ENNReal.toReal_ofReal (p f), ENNReal.toReal_ofReal (p n)]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, e.trans hη'⟩

end CleanHRT

#print axioms CleanHRT.theorem1_of
