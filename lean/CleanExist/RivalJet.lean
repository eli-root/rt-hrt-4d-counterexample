import CleanHRT.Shear
import CleanHRT.Graphs

/-!
# Rivals, part 2: 2-jets along curves and the second derivative test
-/

open Filter Topology Set

noncomputable section
namespace CleanHRT.Rival

/-- `g` is twice differentiable at `0` (once near `0`), with value and derivatives `g0, g1, g2`. -/
def J2 (g : ℝ → ℝ) (g0 g1 g2 : ℝ) : Prop :=
  g 0 = g0 ∧ ∃ g' : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t) ∧ g' 0 = g1 ∧ HasDerivAt g' g2 0

namespace J2
variable {f g : ℝ → ℝ} {f0 f1 f2 g0 g1 g2 : ℝ}

lemma congr (h : J2 f f0 f1 f2) (e0 : f0 = g0) (e1 : f1 = g1) (e2 : f2 = g2) : J2 f g0 g1 g2 := by
  subst e0 e1 e2; exact h

lemma const (c : ℝ) : J2 (fun _ => c) c 0 0 :=
  ⟨rfl, fun _ => 0, Eventually.of_forall fun t => hasDerivAt_const t c, rfl, hasDerivAt_const _ _⟩

lemma affine (c d : ℝ) : J2 (fun t => c + t * d) c d 0 := by
  refine ⟨by simp, fun _ => d, Eventually.of_forall fun t => ?_, rfl, hasDerivAt_const _ _⟩
  simpa using ((hasDerivAt_id t).mul_const d).const_add c

lemma add (hf : J2 f f0 f1 f2) (hg : J2 g g0 g1 g2) :
    J2 (fun t => f t + g t) (f0 + g0) (f1 + g1) (f2 + g2) := by
  obtain ⟨a, f', b, c, d⟩ := hf
  obtain ⟨a', g', b', c', d'⟩ := hg
  exact ⟨by simp [a, a'], fun t => f' t + g' t, by filter_upwards [b, b'] with t h h' using h.add h',
    by simp [c, c'], d.add d'⟩

lemma sub (hf : J2 f f0 f1 f2) (hg : J2 g g0 g1 g2) :
    J2 (fun t => f t - g t) (f0 - g0) (f1 - g1) (f2 - g2) := by
  obtain ⟨a, f', b, c, d⟩ := hf
  obtain ⟨a', g', b', c', d'⟩ := hg
  exact ⟨by simp [a, a'], fun t => f' t - g' t, by filter_upwards [b, b'] with t h h' using h.sub h',
    by simp [c, c'], d.sub d'⟩

lemma mul (hf : J2 f f0 f1 f2) (hg : J2 g g0 g1 g2) :
    J2 (fun t => f t * g t) (f0 * g0) (f1 * g0 + f0 * g1) (f2 * g0 + 2 * (f1 * g1) + f0 * g2) := by
  obtain ⟨a, f', b, c, d⟩ := hf
  obtain ⟨a', g', b', c', d'⟩ := hg
  refine ⟨by simp [a, a'], fun t => f' t * g t + f t * g' t,
    by filter_upwards [b, b'] with t h h' using h.mul h', by simp [a, a', c, c'], ?_⟩
  have h1 := (d.mul b'.self_of_nhds).add (b.self_of_nhds.mul d')
  refine h1.congr_deriv ?_
  rw [a, a', c, c']; ring

/-- The second derivative test. -/
lemma max (hf : J2 f f0 f1 f2) (h : IsLocalMax f 0) : f1 = 0 ∧ f2 ≤ 0 := by
  obtain ⟨a, f', b, c, d⟩ := hf
  have h1 : f1 = 0 := by rw [← c]; exact h.hasDerivAt_eq_zero b.self_of_nhds
  refine ⟨h1, not_lt.1 fun hpos => ?_⟩
  have e : deriv f =ᶠ[𝓝 0] f' := b.mono fun t ht => ht.deriv
  have h2 : deriv (deriv f) 0 = f2 := by rw [e.deriv_eq, d.deriv]
  have h3 : IsLocalMin f 0 := isLocalMin_of_deriv_deriv_pos (by rw [h2]; exact hpos)
    (by rw [e.self_of_nhds, c, h1]) b.self_of_nhds.continuousAt
  have h4 : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [h, h3] with t h5 h6 using le_antisymm h5 h6
  have h5 : deriv f =ᶠ[𝓝 0] fun _ => 0 := by simpa using h4.deriv
  have h6 : deriv (deriv f) 0 = 0 := by rw [h5.deriv_eq]; simp
  linarith

end J2

lemma fderiv_pair (F : Plane → ℝ) (p : Plane) (a b : ℝ) :
    fderiv ℝ F p (a, b) = pd 0 F p * a + pd 1 F p * b := by
  have : ((a, b) : Plane) = a • pbasis 0 + b • pbasis 1 := by simp [pbasis]
  rw [this, map_add, map_smul, map_smul]; simp [pd, mul_comm]

lemma pd_differentiableAt {F : Plane → ℝ} {p : Plane} (hF : ContDiffAt ℝ 2 F p) (i : Fin 2) :
    DifferentiableAt ℝ (pd i F) p :=
  ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const _)

/-- Chain rule for a `C²` function of two variables along a curve. -/
lemma J2.comp₂ {F : Plane → ℝ} {y z : ℝ → ℝ} {y0 y1 y2 z0 z1 z2 : ℝ}
    (hF : ContDiffAt ℝ 2 F (y0, z0)) (hy : J2 y y0 y1 y2) (hz : J2 z z0 z1 z2) :
    J2 (fun t => F (y t, z t)) (F (y0, z0)) (pd 0 F (y0, z0) * y1 + pd 1 F (y0, z0) * z1)
      (pd 0 (pd 0 F) (y0, z0) * y1 ^ 2 + 2 * (pd 0 (pd 1 F) (y0, z0) * (y1 * z1))
        + pd 1 (pd 1 F) (y0, z0) * z1 ^ 2 + pd 0 F (y0, z0) * y2 + pd 1 F (y0, z0) * z2) := by
  obtain ⟨a, y', b, c, d⟩ := hy
  obtain ⟨a', z', b', c', d'⟩ := hz
  have hc : HasDerivAt (fun t => (y t, z t)) (y1, z1) 0 := by
    rw [← c, ← c']; exact b.self_of_nhds.prodMk b'.self_of_nhds
  have h0 : ((y 0, z 0) : Plane) = (y0, z0) := by rw [a, a']
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 F (y t, z t) := by
    have h1 := hF.eventually (by simp)
    exact (hc.continuousAt.tendsto.eventually (by simpa only [h0] using h1))
  refine ⟨by simp only [h0], fun t => pd 0 F (y t, z t) * y' t + pd 1 F (y t, z t) * z' t, ?_,
    by simp only [h0, c, c'], ?_⟩
  · filter_upwards [hev, b, b'] with t h1 h2 h3
    have h4 := (h1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (h2.prodMk h3)
    rw [← fderiv_pair]; exact h4
  · have key : ∀ i, HasDerivAt (fun t => pd i F (y t, z t))
        (pd 0 (pd i F) (y0, z0) * y1 + pd 1 (pd i F) (y0, z0) * z1) 0 := fun i => by
      have h1 := (pd_differentiableAt hF i).hasFDerivAt
      rw [← h0] at h1
      have h4 := h1.comp_hasDerivAt (0:ℝ) hc
      rw [h0, fderiv_pair] at h4; exact h4
    have h1 := ((key 0).mul d).add ((key 1).mul d')
    refine h1.congr_deriv ?_
    rw [h0, c, c', ← pd_comm hF]; ring

/-- A `C²` function along a line. -/
lemma J2.line {F : Plane → ℝ} {s : Plane} (hF : ContDiffAt ℝ 2 F s) (a b : ℝ) :
    J2 (fun t => F (s.1 + t * a, s.2 + t * b)) (F s) (pd 0 F s * a + pd 1 F s * b)
      (pd 0 (pd 0 F) s * a ^ 2 + 2 * (pd 0 (pd 1 F) s * (a * b)) + pd 1 (pd 1 F) s * b ^ 2) :=
  (J2.comp₂ (y0 := s.1) (z0 := s.2) hF (J2.affine s.1 a) (J2.affine s.2 b)).congr rfl rfl (by simp)

end CleanHRT.Rival
