import CleanSecond.Thm1A
import CleanSecond.Thm1B

/-! Piece F2, part C: the estimates at one fixed height and region. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace CleanHRT
namespace F2
open Slope

/-- The bounds of `RayGraph` at one height and region. -/
structure Ray (g : Fin 4 → ℝ → ℝ) (C h : ℝ) (I : Finset (Fin 4)) (n : Plane → ℝ × ℝ) : Prop where
  reg : ∀ s ∈ upper, ContDiffAt ℝ 1 n s
  bd : ∀ s ∈ upper,
      |fu n s - fu (Slope.linear g h 0 I) s| ≤ C * h ^ 3 * s.2 ^ 2 / rho s ^ 2 ∧
      (∀ i, |pd i (fu n) s - pd i (fu (Slope.linear g h 0 I)) s| ≤ C * h ^ 3 * s.2 ^ 2 / rho s ^ 3) ∧
      (∀ i, |pd i (fv n) s - pd i (fv (Slope.linear g h 0 I)) s| ≤ C * h ^ 3 / rho s) ∧
      (∀ i j, |pd i (fu (Slope.linear g h 0 I)) s * (pd j (fv n) s - pd j (fv (Slope.linear g h 0 I)) s)|
        ≤ C * h ^ 4 * s.2 ^ 2 / rho s ^ 3) ∧
      (∀ i, |pd i (fu (Slope.linear g h 0 I)) s * (fv n s - fv (Slope.linear g h 0 I) s)|
        ≤ C * h ^ 4 * s.2 ^ 3 / rho s ^ 4)

lemma rhoP (s : Plane) : 0 < rho s := by unfold rho; positivity

/-! ### Monotonicity in the constant -/

section mono
variable {g : Fin 4 → ℝ → ℝ} {C C' h τ R₀ : ℝ} {I : Finset (Fin 4)} {f n : Plane → ℝ × ℝ}

lemma L_mono (hC : C ≤ C') (h0 : 0 ≤ h) (H : LBounds g C R₀ h τ I) : LBounds g C' R₀ h τ I := by
  have k1 : C * h ≤ C' * h := by gcongr
  have k2 : ∀ s ∈ upper, C * h * s.2 / rho s ^ 2 ≤ C' * h * s.2 / rho s ^ 2 := fun s hs => by
    have hz : 0 < s.2 := hs
    have := rhoP s
    gcongr
  refine ⟨fun s hs i => ⟨(H.d s hs i).1.trans k1, (H.d s hs i).2.trans k1⟩,
    fun s hs => ⟨(H.dz s hs).1.trans (k2 s hs), (H.dz s hs).2.trans (k2 s hs)⟩,
    fun s hs hR i => ⟨(H.far s hs hR i).1.trans (k2 s hs), (H.far s hs hR i).2.trans (k2 s hs)⟩,
    fun ht s hs i j => (H.cross ht s hs i j).trans ?_⟩
  have hz : 0 < s.2 := hs
  have := rhoP s
  gcongr

lemma F_mono (hC : C ≤ C') (h0 : 0 ≤ h) (H : FBounds g C h τ I f) : FBounds g C' h τ I f := by
  have k1 : ∀ s ∈ upper, C * h * s.2 ^ 2 / rho s ^ 2 ≤ C' * h * s.2 ^ 2 / rho s ^ 2 := fun s hs => by
    have := rhoP s
    gcongr
  have k2 : ∀ s ∈ upper, C * h * s.2 / rho s ^ 2 ≤ C' * h * s.2 / rho s ^ 2 := fun s hs => by
    have hz : 0 < s.2 := hs
    have := rhoP s
    gcongr
  exact ⟨H.good, H.area, fun s hs => ⟨(H.v s hs).1.trans (k1 s hs), (H.v s hs).2.trans (k1 s hs)⟩,
    fun s hs i => ⟨(H.d s hs i).1.trans (k2 s hs), (H.d s hs i).2.trans (k2 s hs)⟩⟩

lemma R_mono (hC : C ≤ C') (h0 : 0 ≤ h) (H : Ray g C h I n) : Ray g C' h I n := by
  refine ⟨H.reg, fun s hs => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := H.bd s hs
  have hz : 0 < s.2 := hs
  have := rhoP s
  exact ⟨a1.trans (by gcongr), fun i => (a2 i).trans (by gcongr), fun i => (a3 i).trans (by gcongr),
    fun i j => (a4 i j).trans (by gcongr), fun i => (a5 i).trans (by gcongr)⟩
end mono

/-! ### The box flux with numerators -/

lemma bf_app (BF : BoxFlux) {φ A B : Plane → ℝ} (M R₀ : ℝ)
    (hφ : ∀ s ∈ upper, ContDiffAt ℝ 1 φ s)
    (hA : ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => A s / s.2 ^ 2) s)
    (hB : ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => B s / s.2 ^ 2) s)
    (hd : ∀ s ∈ upper, fluxDiv (fun s => A s / s.2 ^ 2) (fun s => B s / s.2 ^ 2) s = 0)
    (h1 : ∀ s ∈ upper, |φ s * B s| ≤ M * s.2 ^ 3 / rho s ^ 4)
    (h2 : ∀ s ∈ upper, R₀ ≤ |s.1| → |φ s * A s| ≤ M * s.2 ^ 3 / rho s ^ 4) :
    Tendsto (fun ε => ∫ s in generatorBox ε,
      fluxTest (fun s => A s / s.2 ^ 2) (fun s => B s / s.2 ^ 2) φ s) (𝓝[>] 0) (𝓝 0) := by
  have key : ∀ s ∈ upper, ∀ x, |φ s * x| ≤ M * s.2 ^ 3 / rho s ^ 4 →
      |φ s * (x / s.2 ^ 2)| ≤ M * s.2 / rho s ^ 4 := fun s hs x hx => by
    have hz : 0 < s.2 := hs
    have := rhoP s
    rw [← mul_div_assoc, abs_div, abs_of_nonneg (sq_nonneg s.2), div_le_iff₀ (by positivity)]
    exact hx.trans_eq (by ring)
  exact BF φ _ _ M R₀ hφ hA hB hd (fun s hs => key s hs _ (h1 s hs))
    fun s hs hR => key s hs _ (h2 s hs hR)

lemma test_cont {φ A B : Plane → ℝ} (hφ : ∀ s ∈ upper, ContDiffAt ℝ 1 φ s)
    (hA : ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => A s / s.2 ^ 2) s)
    (hB : ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => B s / s.2 ^ 2) s) :
    ContinuousOn (fluxTest (fun s => A s / s.2 ^ 2) (fun s => B s / s.2 ^ 2) φ) upper := by
  have p (i) : ContinuousOn (pd i φ) upper := fun s hs =>
    (((hφ s hs).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt
  have q {F : Plane → ℝ} (hF : ∀ s ∈ upper, ContDiffAt ℝ 1 F s) : ContinuousOn F upper :=
    fun s hs => (hF s hs).continuousAt.continuousWithinAt
  exact ((q hA).mul (p 0)).add ((q hB).mul (p 1))

/-! ### One height, one region -/

section
variable {g : Fin 4 → ℝ → ℝ} {C h R₀ cK : ℝ} {I : Finset (Fin 4)} {f n : Plane → ℝ × ℝ}

lemma fdiff (hF : FBounds g C h 0 I f) : ∀ s ∈ upper, ContDiffAt ℝ 1 f s := fun s hs =>
  (hF.good.smooth.contDiffAt (isOpen_upper.mem_nhds hs)).of_le (by norm_num)

lemma ldiff (hg : Teeth g) : ContDiff ℝ 1 (linear g h 0 I) := by
  have := (lin_zero hg h I).1
  exact ((this.1.of_le (by norm_num)).prodMk (this.2.of_le (by norm_num)) :
    ContDiff ℝ 1 fun s => (fu (linear g h 0 I) s, fv (linear g h 0 I) s))

lemma scale (s : Plane) (hs : s ∈ upper) :
    0 ≤ s.2 / rho s ^ 2 ∧ s.2 / rho s ^ 2 ≤ 1 ∧ 0 ≤ s.2 ^ 2 / rho s ^ 3 ∧
    s.2 ^ 2 / rho s ^ 3 ≤ s.2 / rho s ^ 2 ∧ 0 ≤ 1 / rho s ∧ 1 / rho s ≤ 1 ∧
    s.2 ^ 2 / rho s ^ 3 * (1 / rho s) ≤ (s.2 / rho s ^ 2) ^ 2 := by
  have hz : 0 < s.2 := hs
  have r0 := rhoP s
  have r1 := one_le_rho s
  have zr := snd_le_rho s
  refine ⟨by positivity, ?_, by positivity, ?_, by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc s.2 ^ 2 * rho s ^ 2 = s.2 * rho s ^ 2 * s.2 := by ring
      _ ≤ s.2 * rho s ^ 2 * rho s := by gcongr
      _ = _ := by ring
  · rw [div_le_one r0]; exact r1
  · exact le_of_eq (by field_simp)

/-- The pointwise bounds of part A hold at every point. -/
lemma mkPt (hg : Teeth g) (hL : LBounds g C R₀ h 0 I) (hF : FBounds g C h 0 I f)
    (hN : Ray g C h I n) (s : Plane) (hs : s ∈ upper) :
    Pt C h (s.2 / rho s ^ 2) (s.2 ^ 2 / rho s ^ 3) (1 / rho s)
      (grad n s) (grad f s) (grad (linear g h 0 I) s) := by
  obtain ⟨n0, n1, n2, n3⟩ := grad_comp ((hN.reg s hs).differentiableAt (by norm_num))
  obtain ⟨f0, f1, f2, f3⟩ := grad_comp ((fdiff hF s hs).differentiableAt (by norm_num))
  obtain ⟨l0, l1, l2, l3⟩ := grad_comp ((ldiff (h := h) (I := I) hg).differentiable (by norm_num) s)
  obtain ⟨-, a2, a3, a4, -⟩ := hN.bd s hs
  have ld := hL.d s hs
  have lc := hL.cross rfl s hs
  have fd := hF.d s hs
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact l0 ▸ (ld 0).1
    · exact l1 ▸ (ld 0).2
    · exact l2 ▸ (ld 1).1
    · exact l3 ▸ (ld 1).2
  · rw [l0, l1, ← mul_div_assoc]; exact lc 0 0
  · rw [l0, l3, ← mul_div_assoc]; exact lc 0 1
  · rw [l2, l1, ← mul_div_assoc]; exact lc 1 0
  · rw [l2, l3, ← mul_div_assoc]; exact lc 1 1
  · intro i; rw [← mul_div_assoc]; fin_cases i
    · exact l0 ▸ f0 ▸ (fd 0).1
    · exact l1 ▸ f1 ▸ (fd 0).2
    · exact l2 ▸ f2 ▸ (fd 1).1
    · exact l3 ▸ f3 ▸ (fd 1).2
  · rw [n0, l0, ← mul_div_assoc]; exact a2 0
  · rw [n2, l2, ← mul_div_assoc]; exact a2 1
  · rw [n1, l1, mul_one_div]; exact a3 0
  · rw [n3, l3, mul_one_div]; exact a3 1
  · rw [n1, l1, l0, ← mul_div_assoc]; exact a4 0 0
  · rw [n3, l3, l0, ← mul_div_assoc]; exact a4 0 1
  · rw [n1, l1, l2, ← mul_div_assoc]; exact a4 1 0
  · rw [n3, l3, l2, ← mul_div_assoc]; exact a4 1 1

/-- The four flux integrals that tend to zero. -/
def test1 (l f : Plane → Plane) : Plane → ℝ :=
  fluxTest (fun s => (flux (grad f s) 0 - grad l s 0) / s.2 ^ 2)
    (fun s => (flux (grad f s) 2 - grad l s 2) / s.2 ^ 2) (fun s => fu f s - fu l s)
def test2 (l f : Plane → Plane) : Plane → ℝ :=
  fluxTest (fun s => (flux (grad f s) 1 - grad l s 1) / s.2 ^ 2)
    (fun s => (flux (grad f s) 3 - grad l s 3) / s.2 ^ 2) (fun s => fv f s - fv l s)
def test3 (l f n : Plane → Plane) : Plane → ℝ :=
  fluxTest (fun s => grad l s 0 / s.2 ^ 2) (fun s => grad l s 2 / s.2 ^ 2) (fun s => fv n s - fv f s)
def test4 (f n : Plane → Plane) : Plane → ℝ :=
  fluxTest (fun s => flux (grad f s) 1 / s.2 ^ 2) (fun s => flux (grad f s) 3 / s.2 ^ 2)
    (fun s => fu n s - fu f s)

def Vanish (F : Plane → ℝ) : Prop :=
  ContinuousOn F upper ∧ Tendsto (fun ε => ∫ s in generatorBox ε, F s) (𝓝[>] 0) (𝓝 0)

lemma lin_flux (hg : Teeth g) :
    (∀ i, ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => grad (linear g h 0 I) s i / s.2 ^ 2) s) ∧
    (∀ s ∈ upper, fluxDiv (fun s => grad (linear g h 0 I) s 0 / s.2 ^ 2)
      (fun s => grad (linear g h 0 I) s 2 / s.2 ^ 2) s = 0) ∧
    (∀ s ∈ upper, fluxDiv (fun s => grad (linear g h 0 I) s 1 / s.2 ^ 2)
      (fun s => grad (linear g h 0 I) s 3 / s.2 ^ 2) s = 0) := by
  obtain ⟨⟨cu, cv⟩, ht⟩ := lin_zero hg h I
  have c s := grad_comp ((ldiff (h := h) (I := I) hg).differentiable (by norm_num) s)
  have e0 : (fun s => grad (linear g h 0 I) s 0 / s.2 ^ 2)
      = fun s => pd 0 (fu (linear g h 0 I)) s / s.2 ^ 2 := funext fun s => by rw [(c s).1]
  have e1 : (fun s => grad (linear g h 0 I) s 1 / s.2 ^ 2)
      = fun s => pd 0 (fv (linear g h 0 I)) s / s.2 ^ 2 := funext fun s => by rw [(c s).2.1]
  have e2 : (fun s => grad (linear g h 0 I) s 2 / s.2 ^ 2)
      = fun s => pd 1 (fu (linear g h 0 I)) s / s.2 ^ 2 := funext fun s => by rw [(c s).2.2.1]
  have e3 : (fun s => grad (linear g h 0 I) s 3 / s.2 ^ 2)
      = fun s => pd 1 (fv (linear g h 0 I)) s / s.2 ^ 2 := funext fun s => by rw [(c s).2.2.2]
  refine ⟨fun i s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · fin_cases i
    · exact e0 ▸ lin_reg cu 0 hs
    · exact e1 ▸ lin_reg cv 0 hs
    · exact e2 ▸ lin_reg cu 1 hs
    · exact e3 ▸ lin_reg cv 1 hs
  · rw [e0, e2]; exact lin_div cu hs (ht s hs).1
  · rw [e1, e3]; exact lin_div cv hs (ht s hs).2

section
variable (hg : Teeth g) (BF : BoxFlux) (hcK : 0 ≤ cK)
  (hK : ∀ x : X, small x → ∀ t k : ℝ, crossLe x t → (∀ i, |x i| ≤ k) →
      ∀ i, |flux x i - x i| ≤ cK * t * k)
  (hC : 1 ≤ C) (h0 : 0 < h) (h1 : h ≤ 1)
  (hL : LBounds g C R₀ h 0 I) (hF : FBounds g C h 0 I f) (hN : Ray g C h I n)
include hg hcK hK hC h0 h1 hL hF hN

/-- `flux(∇f) - ∇f` and `flux(∇f) - ∇l`. -/
lemma K_bd (s : Plane) (hs : s ∈ upper) (i) :
    |flux (grad f s) i - grad f s i| ≤ 8 * cK * C ^ 3 * h ^ 3 * (s.2 / rho s ^ 2) ∧
    |flux (grad f s) i - grad (linear g h 0 I) s i|
      ≤ (8 * cK * C ^ 3 * h ^ 3 + C * h) * (s.2 / rho s ^ 2) := by
  have P := mkPt hg hL hF hN s hs
  obtain ⟨a0, a1, -⟩ := scale s hs
  have k := P.K_le hC h0 h1 a0 a1 hcK hK (grad_small (hF.good.slope s hs)) i
  refine ⟨k, ?_⟩
  have e : flux (grad f s) i - grad (linear g h 0 I) s i
      = (flux (grad f s) i - grad f s i) + (grad f s i - grad (linear g h 0 I) s i) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add k (P.yl i)).trans_eq (by ring))

include BF

lemma van12 : Vanish (test1 (linear g h 0 I) f) ∧ Vanish (test2 (linear g h 0 I) f) := by
  obtain ⟨f1, f2, f3⟩ := good_flux hF.good
  obtain ⟨l1, l2, l3⟩ := lin_flux (h := h) (I := I) hg
  have B s hs i := (K_bd hg hcK hK hC h0 h1 hL hF hN s hs i).2
  have cf := fdiff hF
  have cl : ∀ s ∈ upper, ContDiffAt ℝ 1 (linear g h 0 I) s := fun s _ => (ldiff hg).contDiffAt
  have pr : ∀ s ∈ upper, ∀ φ x, |φ| ≤ C * h * s.2 ^ 2 / rho s ^ 2 →
      |x| ≤ (8 * cK * C ^ 3 * h ^ 3 + C * h) * (s.2 / rho s ^ 2) →
      |φ * x| ≤ (C * h * (8 * cK * C ^ 3 * h ^ 3 + C * h)) * s.2 ^ 3 / rho s ^ 4 :=
    fun s hs φ x p q => (prod_le p q).trans_eq (by ring)
  have reg i : ∀ s ∈ upper, ContDiffAt ℝ 1
      (fun s => (flux (grad f s) i - grad (linear g h 0 I) s i) / s.2 ^ 2) s := fun s hs => by
    simp only [sub_div]; exact (f1 i s hs).sub (l1 i s hs)
  have r1 : ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => fu f s - fu (linear g h 0 I) s) s := fun s hs =>
    (cf s hs).fst.sub (cl s hs).fst
  have r2 : ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => fv f s - fv (linear g h 0 I) s) s := fun s hs =>
    (cf s hs).snd.sub (cl s hs).snd
  refine ⟨⟨test_cont r1 (reg 0) (reg 2), bf_app BF _ 0 r1 (reg 0) (reg 2) (fun s hs => ?_)
      (fun s hs => pr s hs _ _ (hF.v s hs).1 (B s hs 2))
      fun s hs _ => pr s hs _ _ (hF.v s hs).1 (B s hs 0)⟩,
    ⟨test_cont r2 (reg 1) (reg 3), bf_app BF _ 0 r2 (reg 1) (reg 3) (fun s hs => ?_)
      (fun s hs => pr s hs _ _ (hF.v s hs).2 (B s hs 3))
      fun s hs _ => pr s hs _ _ (hF.v s hs).2 (B s hs 1)⟩⟩
  · simp only [sub_div]
    exact div_sub (f1 0 s hs) (f1 2 s hs) (l1 0 s hs) (l1 2 s hs) (f2 s hs) (l2 s hs)
  · simp only [sub_div]
    exact div_sub (f1 1 s hs) (f1 3 s hs) (l1 1 s hs) (l1 3 s hs) (f3 s hs) (l3 s hs)

lemma van3 : Vanish (test3 (linear g h 0 I) f n) := by
  obtain ⟨l1, l2, -⟩ := lin_flux (h := h) (I := I) hg
  have r : ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => fv n s - fv f s) s := fun s hs =>
    (hN.reg s hs).snd.sub (fdiff hF s hs).snd
  have c s := grad_comp ((ldiff (h := h) (I := I) hg).differentiable (by norm_num) s)
  have key : ∀ s ∈ upper, ∀ i, |pd i (fu (linear g h 0 I)) s| ≤ C * h * s.2 / rho s ^ 2 →
      |(fv n s - fv f s) * pd i (fu (linear g h 0 I)) s|
        ≤ (C * h ^ 4 + (C * h) ^ 2) * s.2 ^ 3 / rho s ^ 4 := fun s hs i hi => by
    have e : (fv n s - fv f s) * pd i (fu (linear g h 0 I)) s
        = pd i (fu (linear g h 0 I)) s * (fv n s - fv (linear g h 0 I) s)
          - pd i (fu (linear g h 0 I)) s * (fv f s - fv (linear g h 0 I) s) := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((hN.bd s hs).2.2.2.2 i)
      (prod_le hi (hF.v s hs).2)).trans_eq (by ring))
  exact ⟨test_cont r (l1 0) (l1 2), bf_app BF _ R₀ r (l1 0) (l1 2) l2
    (fun s hs => by rw [(c s).2.2.1]; exact key s hs 1 (hL.dz s hs).1)
    fun s hs hR => by rw [(c s).1]; exact key s hs 0 (hL.far s hs hR 0).1⟩

lemma van4 : Vanish (test4 f n) := by
  obtain ⟨f1, -, f3⟩ := good_flux hF.good
  have B s hs i := (K_bd hg hcK hK hC h0 h1 hL hF hN s hs i).2
  have r : ∀ s ∈ upper, ContDiffAt ℝ 1 (fun s => fu n s - fu f s) s := fun s hs =>
    (hN.reg s hs).fst.sub (fdiff hF s hs).fst
  have c s := grad_comp ((ldiff (h := h) (I := I) hg).differentiable (by norm_num) s)
  have key : ∀ s ∈ upper, ∀ i, |grad (linear g h 0 I) s i| ≤ C * h * s.2 / rho s ^ 2 →
      |(fu n s - fu f s) * flux (grad f s) i|
        ≤ ((C * h ^ 3 + C * h) * (8 * cK * C ^ 3 * h ^ 3 + C * h + C * h)) * s.2 ^ 3 / rho s ^ 4 :=
    fun s hs i hi => by
    have e : fu n s - fu f s = (fu n s - fu (linear g h 0 I) s) - (fu f s - fu (linear g h 0 I) s) := by
      ring
    have k1 : |fu n s - fu f s| ≤ (C * h ^ 3 + C * h) * s.2 ^ 2 / rho s ^ 2 := by
      rw [e]
      exact (abs_sub _ _).trans ((add_le_add (hN.bd s hs).1 (hF.v s hs).1).trans_eq (by ring))
    have e2 : flux (grad f s) i = (flux (grad f s) i - grad (linear g h 0 I) s i)
        + grad (linear g h 0 I) s i := by ring
    have k2 : |flux (grad f s) i|
        ≤ (8 * cK * C ^ 3 * h ^ 3 + C * h + C * h) * (s.2 / rho s ^ 2) := by
      rw [e2]
      exact (abs_add_le _ _).trans ((add_le_add (B s hs i) hi).trans_eq (by ring))
    exact (prod_le k1 k2).trans_eq (by ring)
  exact ⟨test_cont r (f1 1) (f1 3), bf_app BF _ R₀ r (f1 1) (f1 3) f3
    (fun s hs => key s hs 3 (by rw [(c s).2.2.2]; exact (hL.dz s hs).2))
    fun s hs hR => key s hs 1 (by rw [(c s).2.1]; exact (hL.far s hs hR 0).2)⟩

end
end
end F2
end CleanHRT
