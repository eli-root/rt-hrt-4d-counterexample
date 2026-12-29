import CleanHRT.TiltLimit
import CleanHRT.Transfer
import CleanExist.Interface

/-! Interface of the second proof: the statements that pass between the files. Coordinates `s = (y, z)`,
`ρ = 1 + ‖s‖`. Index order in `Slope.X`: `u_y, v_y, u_z, v_z`. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT

def rho (s : Plane) : ℝ := 1 + ‖s‖

lemma rhoS_pos (s : Plane) : 0 < rho s := by unfold rho; positivity
lemma one_le_rho (s : Plane) : 1 ≤ rho s := by unfold rho; linarith [norm_nonneg s]
lemma snd_le_rho (s : Plane) : s.2 ≤ rho s := by
  have := (le_abs_self s.2).trans (norm_snd_le s); unfold rho; linarith
lemma fst_le_rho (s : Plane) : |s.1| ≤ rho s := by
  have := norm_fst_le s; rw [Real.norm_eq_abs] at this; unfold rho; linarith
lemma rho_continuous : Continuous rho := by unfold rho; fun_prop

lemma rho4_int : Integrable fun s : Plane => (rho s ^ 4)⁻¹ := by
  refine decay_int.mono' ((rho_continuous.pow 4).inv₀ fun s => (pow_pos (rhoS_pos s) 4).ne').aestronglyMeasurable
    (.of_forall fun s => ?_)
  have h := one_le_rho s
  rw [Real.norm_of_nonneg (by have := rhoS_pos s; positivity)]
  change (rho s ^ 4)⁻¹ ≤ (rho s ^ 3)⁻¹
  exact inv_anti₀ (pow_pos (rhoS_pos s) 3) (pow_le_pow_right₀ h (by norm_num))

/-! ### 1. Fluxes through the box -/

/-- A divergence-free flux paired with a gradient integrates to zero as the box grows, if the
product with the potential is small at the ends. (`Y, Z` include the factor `z⁻²`.) -/
def BoxFlux : Prop := ∀ (φ Y Z : Plane → ℝ) (M R₀ : ℝ),
  (∀ s ∈ upper, ContDiffAt ℝ 1 φ s) → (∀ s ∈ upper, ContDiffAt ℝ 1 Y s) →
  (∀ s ∈ upper, ContDiffAt ℝ 1 Z s) → (∀ s ∈ upper, fluxDiv Y Z s = 0) →
  (∀ s ∈ upper, |φ s * Z s| ≤ M * s.2 / rho s ^ 4) →
  (∀ s ∈ upper, R₀ ≤ |s.1| → |φ s * Y s| ≤ M * s.2 / rho s ^ 4) →
  Tendsto (fun ε => ∫ s in generatorBox ε, fluxTest Y Z φ s) (𝓝[>] 0) (𝓝 0)

/-! ### 2. The linear solution -/

/-- Close to the support of the profile. -/
def Near (δ : ℝ) (a : ℝ → ℝ) (s : Plane) : Prop :=
  s.2 < δ ∧ s.1 ∈ Metric.thickening δ (tsupport a)

/-- `Φ_z / z`. -/
def bq (a : ℝ → ℝ) (s : Plane) : ℝ := pd 1 (ext a) s / s.2

structure LinB (a : ℝ → ℝ) (δ C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  /- everywhere in the half-plane -/
  v : ∀ s ∈ upper, |ext a s| ≤ C
  d : ∀ s ∈ upper, ∀ i, |pd i (ext a) s| ≤ C
  dz : ∀ s ∈ upper, |pd 1 (ext a) s| ≤ C * s.2 / rho s ^ 2
  dd : ∀ s ∈ upper, ∀ i j, |pd i (pd j (ext a)) s| ≤ C
  b : ∀ s ∈ upper, |bq a s| ≤ C
  by' : ∀ s ∈ upper, |pd 0 (bq a) s| ≤ C
  bz : ∀ s ∈ upper, |pd 1 (bq a) s| ≤ C / s.2
  /- away from the support -/
  fv : ∀ s ∈ upper, ¬ Near δ a s → |ext a s| ≤ C * s.2 ^ 3 / rho s ^ 4
  fd : ∀ s ∈ upper, ¬ Near δ a s → ∀ i, |pd i (ext a) s| ≤ C * s.2 ^ 2 / rho s ^ 3
  fdd : ∀ s ∈ upper, ¬ Near δ a s → ∀ i j, |pd i (pd j (ext a)) s| ≤ C * s.2 / rho s ^ 2
  fb : ∀ s ∈ upper, ¬ Near δ a s → |bq a s| ≤ C * s.2 / rho s ^ 3
  fby : ∀ s ∈ upper, ¬ Near δ a s → |pd 0 (bq a) s| ≤ C * s.2 / rho s ^ 3
  fbz : ∀ s ∈ upper, ¬ Near δ a s → |pd 1 (bq a) s| ≤ C / rho s ^ 2
  /- comparison with the reference extension of the edge data -/
  e : ∀ s ∈ upper, |ext a s - a s.1 / (1 + s.2 ^ 2) ^ 2| ≤ C * s.2 ^ 2 / rho s ^ 2
  ed : ∀ s ∈ upper, ∀ i, |pd i (fun s => ext a s - a s.1 / (1 + s.2 ^ 2) ^ 2) s| ≤ C * s.2 / rho s ^ 2
  /- the limit at the edge, off the support -/
  lim : ∀ y ∉ Metric.thickening δ (tsupport a),
    ∃ L, Tendsto (fun z : ℝ => bq a (y, z) / z) (𝓝[>] 0) (𝓝 L)

/-- All bounds for the profiles of the four teeth, with one constant. -/
structure LinPack (g : Fin 4 → ℝ → ℝ) (δ C : ℝ) : Prop where
  δ0 : 0 < δ
  C0 : 0 ≤ C
  rem : ∀ I, LinB (removed g I) δ C
  add : ∀ I, LinB (added g I) δ C
  sep : ∀ I J, ∀ s : Plane, ¬ (Near δ (removed g I) s ∧ Near δ (added g J) s)

def LinBounds : Prop := ∀ g, Teeth g → ∃ δ C, LinPack g δ C

/-! ### 3. Algebra of the slopes -/

/-- The products of a `u`-slope with a `v`-slope are at most `t`. -/
def Slope.crossLe (x : Slope.X) (t : ℝ) : Prop :=
  |x 0 * x 1| ≤ t ∧ |x 0 * x 3| ≤ t ∧ |x 2 * x 1| ≤ t ∧ |x 2 * x 3| ≤ t

/-- The nonlinear part of the flux is cubic, and vanishes with the products `u`-slope times `v`-slope. -/
def AlgK : Prop := ∃ c ≥ (0:ℝ), ∀ x : Slope.X, Slope.small x → ∀ t k : ℝ, Slope.crossLe x t →
  (∀ i, |x i| ≤ k) → ∀ i, |Slope.flux x i - x i| ≤ c * t * k

/-- Second variation. `x`: slopes of the light-ray surface, `y`: of the HRT surface, `l`: of the
common first-order part. The `v`-variation is paired with the exact flux `l_u`, the `u`-variation
with the flux of the HRT surface. -/
def AlgT : Prop := ∃ c ≥ (0:ℝ), ∀ x y l : Slope.X, Slope.small x → Slope.small y →
  ∀ p q r k t t' : ℝ, |x 0 - l 0| ≤ p → |x 2 - l 2| ≤ p → |x 1 - l 1| ≤ q → |x 3 - l 3| ≤ q →
  (∀ i, |y i - l i| ≤ r) → (∀ i, |l i| ≤ k) → Slope.crossLe x t → Slope.crossLe y t →
  |l 0 * (x 1 - l 1)| ≤ t' → |l 0 * (x 3 - l 3)| ≤ t' → |l 2 * (x 1 - l 1)| ≤ t' →
  |l 2 * (x 3 - l 3)| ≤ t' →
  |2 * (Slope.area x - Slope.area y) + (l 0 * (x 1 - y 1) + l 2 * (x 3 - y 3))
      + (Slope.flux y 1 * (x 0 - y 0) + Slope.flux y 3 * (x 2 - y 2))|
    ≤ c * (p * (q + r) + t * (t' + p * q + (k + p + r) * (p + r)) + t * (k + r) * (p + r))

/-! ### 4. The light-ray surface as a graph over `(y, z)` -/

/-- `N(λ)`, `λ = -h Φ_A`, is a `C¹` graph `n` over the half-plane, and differs from the first-order
solution `l = (-h Φ_C, -h Φ_A)` by `O(h³)` in position and slope, with the weights below. -/
def RayGraph (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∃ C ≥ (0:ℝ), ∃ h₀ > (0:ℝ), ∀ h ∈ Ioo (0:ℝ) h₀, ∀ I : Finset (Fin 4), ∃ n : Plane → ℝ × ℝ,
    (∀ s ∈ upper, ContDiffAt ℝ 1 n s) ∧
    (∀ ε > 0, (nullDeform (baseGraph g h I) (affineShift g h I)).area ε = (graphSurface n).area ε) ∧
    ∀ s ∈ upper,
      |fu n s - fu (Slope.linear g h 0 I) s| ≤ C * h ^ 3 * s.2 ^ 2 / rho s ^ 2 ∧
      (∀ i, |pd i (fu n) s - pd i (fu (Slope.linear g h 0 I)) s| ≤ C * h ^ 3 * s.2 ^ 2 / rho s ^ 3) ∧
      (∀ i, |pd i (fv n) s - pd i (fv (Slope.linear g h 0 I)) s| ≤ C * h ^ 3 / rho s) ∧
      (∀ i j, |pd i (fu (Slope.linear g h 0 I)) s * (pd j (fv n) s - pd j (fv (Slope.linear g h 0 I)) s)|
        ≤ C * h ^ 4 * s.2 ^ 2 / rho s ^ 3) ∧
      (∀ i, |pd i (fu (Slope.linear g h 0 I)) s * (fv n s - fv (Slope.linear g h 0 I) s)|
        ≤ C * h ^ 4 * s.2 ^ 3 / rho s ^ 4)

/-! ### 5. The HRT surfaces -/

/-- The first-order solution `l` at height `h`, tilt `τ`. -/
structure LBounds (g : Fin 4 → ℝ → ℝ) (C R₀ h τ : ℝ) (I : Finset (Fin 4)) : Prop where
  d : ∀ s ∈ upper, ∀ i, |pd i (fu (Slope.linear g h τ I)) s| ≤ C * h ∧
    |pd i (fv (Slope.linear g h τ I)) s| ≤ C * h
  dz : ∀ s ∈ upper, |pd 1 (fu (Slope.linear g h τ I)) s| ≤ C * h * s.2 / rho s ^ 2 ∧
    |pd 1 (fv (Slope.linear g h τ I)) s| ≤ C * h * s.2 / rho s ^ 2
  far : ∀ s ∈ upper, R₀ ≤ |s.1| → ∀ i, |pd i (fu (Slope.linear g h τ I)) s| ≤ C * h * s.2 / rho s ^ 2 ∧
    |pd i (fv (Slope.linear g h τ I)) s| ≤ C * h * s.2 / rho s ^ 2
  cross : τ = 0 → ∀ s ∈ upper, ∀ i j,
    |pd i (fu (Slope.linear g h τ I)) s * pd j (fv (Slope.linear g h τ I)) s| ≤ C * h ^ 2 * s.2 / rho s ^ 2

/-- The HRT graph `f`: every candidate has its area, and it is close to `l` with constants that do
not depend on `h`, `τ` or the region. -/
structure FBounds (g : Fin 4 → ℝ → ℝ) (C h τ : ℝ) (I : Finset (Fin 4)) (f : Plane → ℝ × ℝ) : Prop where
  good : GoodGraph g h τ I f
  area : ∀ S, IsCandidate (edge g h τ I) S → ∀ ε, S.area ε = (graphSurface f).area ε
  v : ∀ s ∈ upper, |fu f s - fu (Slope.linear g h τ I) s| ≤ C * h * s.2 ^ 2 / rho s ^ 2 ∧
    |fv f s - fv (Slope.linear g h τ I) s| ≤ C * h * s.2 ^ 2 / rho s ^ 2
  d : ∀ s ∈ upper, ∀ i, |pd i (fu f) s - pd i (fu (Slope.linear g h τ I)) s| ≤ C * h * s.2 / rho s ^ 2 ∧
    |pd i (fv f) s - pd i (fv (Slope.linear g h τ I)) s| ≤ C * h * s.2 / rho s ^ 2

def GraphData (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∃ C ≥ (0:ℝ), ∃ R₀ : ℝ, ∃ h₀ > (0:ℝ), ∀ h ∈ Ioo (0:ℝ) h₀, C * h ≤ 1 / 100 ∧ ∀ τ ∈ Icc (0:ℝ) 1,
    ∀ I : Finset (Fin 4), LBounds g C R₀ h τ I ∧ ∃ f, FBounds g C h τ I f

/-- Continuity of the HRT surface in the tilt, pointwise in the slopes, at fixed small height. -/
def TiltCont (g : Fin 4 → ℝ → ℝ) : Prop :=
  ∃ h₀ > (0:ℝ), ∀ h ∈ Ioo (0:ℝ) h₀, ∀ I : Finset (Fin 4), ∀ F : ℝ → Plane → ℝ × ℝ,
    (∀ τ ∈ Icc (0:ℝ) 1, GoodGraph g h τ I (F τ)) → ∀ s ∈ upper, ∀ i,
      Tendsto (fun τ => pd i (fu (F τ)) s) (𝓝[>] 0) (𝓝 (pd i (fu (F 0)) s)) ∧
      Tendsto (fun τ => pd i (fv (F τ)) s) (𝓝[>] 0) (𝓝 (pd i (fv (F 0)) s))

end CleanHRT
