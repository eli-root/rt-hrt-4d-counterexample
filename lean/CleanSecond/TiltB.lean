import CleanSecond.TiltA

/-! Piece B3, part B: removing the cutoff at one tilt. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace TiltAux
open Slope FluxAux

variable {g : Fin 4 → ℝ → ℝ}

lemma rem_smooth (hg : Teeth g) (I) : ContDiff ℝ ∞ (removed g I) := by
  rw [funext (rem_eq g I)]
  have a := hg.smooth 0
  have b := hg.smooth 1
  split_ifs <;> fun_prop

lemma rem_compact (hg : Teeth g) (I) : HasCompactSupport (removed g I) := by
  rw [funext (rem_eq g I)]
  split_ifs <;> try simp
  all_goals first | exact hg.compact _ | exact HasCompactSupport.zero | exact (hg.compact 0).add (hg.compact 1)

lemma linear_smooth (hg : Teeth g) (h τ : ℝ) (I) : ContDiff ℝ 2 (linear g h τ I) := by
  have a := ext_contDiff (rem_smooth hg I) (rem_compact hg I)
  have b := ext_contDiff (added_smooth hg I) (added_compact hg I)
  exact (contDiff_const.mul ((contDiff_const.mul a).sub b)).prodMk
    (contDiff_const.mul ((contDiff_const.mul b).sub a))

/-- All pointwise bounds at one point, with `V = 2 C h z / ρ²`. -/
lemma bounds {C R₀ h τ : ℝ} {I : Finset (Fin 4)} {f : Plane → Plane} (hg : Teeth g)
    (ch : C*h ≤ 1/100) (L : LBounds g C R₀ h τ I) (F : FBounds g C h τ I f)
    (s : Plane) (hs : s ∈ upper) :
    small (grad f s) ∧ small (grad (linear g h τ I) s) ∧
    (∀ i, |grad (linear g h τ I) s i - grad f s i| ≤ C*h*s.2/rho s^2) ∧
    (|grad f s 2| ≤ 2*(C*h*s.2/rho s^2) ∧ |grad f s 3| ≤ 2*(C*h*s.2/rho s^2)) ∧
    (R₀ ≤ |s.1| → |grad f s 0| ≤ 2*(C*h*s.2/rho s^2) ∧ |grad f s 1| ≤ 2*(C*h*s.2/rho s^2)) := by
  have df : DifferentiableAt ℝ f s :=
    (F.good.smooth.contDiffAt (isOpen_upper.mem_nhds hs)).differentiableAt (by norm_num)
  have dl : DifferentiableAt ℝ (linear g h τ I) s :=
    (linear_smooth hg h τ I).differentiable (by norm_num) s
  have D := F.d s hs
  have Dl := L.d s hs
  have Dz := L.dz s hs
  have far := L.far s hs
  have tri : ∀ a b B : ℝ, |a-b| ≤ B → |b| ≤ B → |a| ≤ 2*B := fun a b B h1 h2 => by
    have := abs_add_le (a-b) b
    rw [sub_add_cancel] at this
    linarith
  rw [grad_pd df, grad_pd dl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← grad_pd df]; exact grad_small (F.good.slope s hs)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (Dl 0).1.trans (by linarith)
    · exact (Dl 0).2.trans (by linarith)
    · exact (Dl 1).1.trans (by linarith)
    · exact (Dl 1).2.trans (by linarith)
  · intro i
    rw [abs_sub_comm]
    fin_cases i
    · exact (D 0).1
    · exact (D 0).2
    · exact (D 1).1
    · exact (D 1).2
  · exact ⟨tri _ _ _ (D 1).1 Dz.1, tri _ _ _ (D 1).2 Dz.2⟩
  · intro hR
    exact ⟨tri _ _ _ (D 0).1 (far hR 0).1, tri _ _ _ (D 0).2 (far hR 0).2⟩

lemma Jy_eq (f : Plane → Plane) (s : Plane) :
    Jy (0,1) f s = -(flux (grad f s) 0/s.2^2)/2 ∧ Jy (1,0) f s = -(flux (grad f s) 1/s.2^2)/2 ∧
    Jz (0,1) f s = -(flux (grad f s) 2/s.2^2)/2 ∧ Jz (1,0) f s = -(flux (grad f s) 3/s.2^2)/2 := by
  have h1 := current_J (grad f s 0) (grad f s 1) (grad f s 2) (grad f s 3) s.2
  have h2 := current_J (grad f s 2) (grad f s 3) (grad f s 0) (grad f s 1) s.2
  change -2 * Jy (0,1) f s = flux (grad f s) 0/s.2^2 ∧ -2 * Jy (1,0) f s = flux (grad f s) 1/s.2^2 at h1
  change -2 * Jz (0,1) f s = flux (grad f s) 2/s.2^2 ∧ -2 * Jz (1,0) f s = flux (grad f s) 3/s.2^2 at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [h1.1]
  · linarith [h1.2]
  · linarith [h2.1]
  · linarith [h2.2]

/-- The size of one flux term at the ends. -/
lemma end_bound {φ F K z r : ℝ} (hz : 0 < z) (hr : 0 < r) (hφ : |φ| ≤ K*z^2/r^2)
    (hF : |F| ≤ 2*(2*(K*z/r^2))) : |φ * (-(F/z^2)/2)| ≤ 2*K^2*z/r^4 := by
  have e : |-(F/z^2)/2| = |F|/(2*z^2) := by
    rw [abs_div, abs_neg, abs_div, abs_of_pos (pow_pos hz 2), abs_of_pos (by norm_num : (0:ℝ)<2)]
    field_simp
  rw [abs_mul, e]
  calc |φ| * (|F|/(2*z^2)) ≤ (K*z^2/r^2) * ((2*(2*(K*z/r^2)))/(2*z^2)) := by
        gcongr
        exact (abs_nonneg _).trans hφ
    _ = 2*K^2*z/r^4 := by field_simp

/-- Both first-variation terms vanish as the cutoff is removed. -/
lemma first_limit {C R₀ h τ : ℝ} {I : Finset (Fin 4)} {f : Plane → Plane} (hg : Teeth g)
    (BF : BoxFlux) (ch : C*h ≤ 1/100) (L : LBounds g C R₀ h τ I) (F : FBounds g C h τ I f) :
    Tendsto (fun ε => ∫ s in generatorBox ε, fluxTest (Jy (1,0) f) (Jz (1,0) f)
      (fun s => fu (linear g h τ I) s - fu f s) s) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε => ∫ s in generatorBox ε, fluxTest (Jy (0,1) f) (Jz (0,1) f)
      (fun s => fv (linear g h τ I) s - fv f s) s) (𝓝[>] 0) (𝓝 0) := by
  have cf : ∀ s ∈ upper, ContDiffAt ℝ 1 f s := fun s hs =>
    (F.good.smooth.contDiffAt (isOpen_upper.mem_nhds hs)).of_le (by norm_num)
  have cl : ∀ s, ContDiffAt ℝ 1 (linear g h τ I) s := fun s =>
    (linear_smooth hg h τ I).contDiffAt.of_le (by norm_num)
  have small' := fun s hs => bounds hg ch L F s hs
  constructor
  · refine BF _ _ _ (2*(C*h)^2) R₀ (fun s hs => (cl s).fst.sub (cf s hs).fst)
      (F.good.currents (1,0)).1 (F.good.currents (1,0)).2 (F.good.euler (1,0))
      (fun s hs => ?_) (fun s hs hR => ?_)
    · obtain ⟨sf, -, -, v, -⟩ := small' s hs
      rw [(Jy_eq f s).2.2.2]
      exact end_bound hs (rhoS_pos s) (by rw [abs_sub_comm]; exact (F.v s hs).1)
        (flux_vert sf v.1 v.2).2
    · obtain ⟨sf, -, -, v, u⟩ := small' s hs
      rw [(Jy_eq f s).2.1]
      exact end_bound hs (rhoS_pos s) (by rw [abs_sub_comm]; exact (F.v s hs).1)
        ((flux_small sf).2 (u hR).2 v.2).1
  · refine BF _ _ _ (2*(C*h)^2) R₀ (fun s hs => (cl s).snd.sub (cf s hs).snd)
      (F.good.currents (0,1)).1 (F.good.currents (0,1)).2 (F.good.euler (0,1))
      (fun s hs => ?_) (fun s hs hR => ?_)
    · obtain ⟨sf, -, -, v, -⟩ := small' s hs
      rw [(Jy_eq f s).2.2.1]
      exact end_bound hs (rhoS_pos s) (by rw [abs_sub_comm]; exact (F.v s hs).2)
        (flux_vert sf v.1 v.2).1
    · obtain ⟨sf, -, -, v, u⟩ := small' s hs
      rw [(Jy_eq f s).1]
      exact end_bound hs (rhoS_pos s) (by rw [abs_sub_comm]; exact (F.v s hs).2)
        ((flux_small sf).1 (u hR).1 v.1).1

/-- The quadratic remainder density. -/
def remD (f l : Plane → Plane) (s : Plane) : ℝ := RemX (grad l s) (grad f s)/s.2^2

lemma remD_cont (hg : Teeth g) {h τ : ℝ} {I : Finset (Fin 4)} {f : Plane → Plane}
    (hf : GoodGraph g h τ I f) : ContinuousOn (remD f (linear g h τ I)) upper := by
  refine over_z (F := fun s => RemX (grad (linear g h τ I) s) (grad f s)) fun s hs => ?_
  have a := grad_cont (linear_smooth hg h τ I).contDiffOn s hs
  have b := grad_cont hf.smooth s hs
  exact (RemX_cont (x := grad (linear g h τ I) s) (grad_small (hf.slope s hs))).comp_continuousWithinAt
    (f := fun s => (grad (linear g h τ I) s, grad f s)) (a.prodMk b)

lemma remD_bound {C R₀ h τ : ℝ} {I : Finset (Fin 4)} {f : Plane → Plane} (hg : Teeth g)
    (ch : C*h ≤ 1/100) (L : LBounds g C R₀ h τ I) (F : FBounds g C h τ I f)
    (s : Plane) (hs : s ∈ upper) :
    ‖remD f (linear g h τ I) s‖ ≤ 3*(C*h)^2*(rho s^4)⁻¹ := by
  obtain ⟨sf, sl, d, -⟩ := bounds hg ch L F s hs
  have hz : 0 < s.2 := hs
  have r := rhoS_pos s
  unfold remD
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hz 2)]
  refine (div_le_div_of_nonneg_right (RemX_bound sl sf d) (sq_nonneg _)).trans_eq ?_
  field_simp

lemma remD_int {C R₀ h τ : ℝ} {I : Finset (Fin 4)} {f : Plane → Plane} (hg : Teeth g)
    (ch : C*h ≤ 1/100) (L : LBounds g C R₀ h τ I) (F : FBounds g C h τ I f) :
    IntegrableOn (remD f (linear g h τ I)) upper := by
  refine (rho4_int.const_mul (3*(C*h)^2)).integrableOn.mono'
    ((remD_cont hg F.good).aestronglyMeasurable isOpen_upper.measurableSet) ?_
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  exact remD_bound hg ch L F s hs

lemma box_ind (F : Plane → ℝ) {ε : ℝ} (h0 : 0 < ε) :
    ∫ s in upper, (generatorBox ε).indicator F s = ∫ s in generatorBox ε, F s := by
  rw [setIntegral_indicator (box_compact ε).measurableSet, inter_eq_right.2 (box_upper h0)]

lemma int4 {a b c d : Plane → ℝ} {U : Set Plane} (ha : IntegrableOn a U) (hb : IntegrableOn b U)
    (hc : IntegrableOn c U) (hd : IntegrableOn d U) :
    ∫ s in U, (a s - b s - c s - d s/2) =
      (∫ s in U, a s) - (∫ s in U, b s) - (∫ s in U, c s) - (∫ s in U, d s)/2 := by
  have h1 : IntegrableOn (fun s => a s - b s) U := ha.sub hb
  have h2 : IntegrableOn (fun s => a s - b s - c s) U := h1.sub hc
  have h3 : IntegrableOn (fun s => d s/2) U := hd.div_const 2
  rw [integral_sub h2 h3, integral_sub h1 hc, integral_sub ha hb, integral_div]

/-- The area of the HRT graph against that of the linear solution, cutoff removed. -/
theorem area_limit {C R₀ h τ : ℝ} {I : Finset (Fin 4)} {f : Plane → Plane} (hg : Teeth g)
    (BF : BoxFlux) (ch : C*h ≤ 1/100) (L : LBounds g C R₀ h τ I) (F : FBounds g C h τ I f) :
    Tendsto (fun ε => ((graphSurface f).area ε).toReal -
      ∫ s in generatorBox ε, area (grad (linear g h τ I) s)/s.2^2) (𝓝[>] 0)
      (𝓝 (-(∫ s in upper, remD f (linear g h τ I) s)/2)) := by
  obtain ⟨t1, t2⟩ := first_limit hg BF ch L F
  have t3 := generator_exhaust (remD_int hg ch L F)
  have t := ((t1.neg).sub t2).sub (t3.div_const 2)
  have e0 : -(0:ℝ) - 0 - (∫ s in upper, remD f (linear g h τ I) s)/2 =
    -(∫ s in upper, remD f (linear g h τ I) s)/2 := by ring
  rw [e0] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε h0
  have h0 : 0 < ε := h0
  rw [(area_box F.good.smooth h0).2, box_ind _ h0]
  have sl := linear_smooth hg h τ I
  have cf : ∀ s ∈ upper, ContDiffAt ℝ 1 f s := fun s hs =>
    (F.good.smooth.contDiffAt (isOpen_upper.mem_nhds hs)).of_le (by norm_num)
  have cl : ∀ s, ContDiffAt ℝ 1 (linear g h τ I) s := fun s => sl.contDiffAt.of_le (by norm_num)
  have i1 : IntegrableOn (fluxTest (Jy (1,0) f) (Jz (1,0) f)
      (fun s => fu (linear g h τ I) s - fu f s)) (generatorBox ε) := by
    have p := pd_cont (F := fun s => fu (linear g h τ I) s - fu f s)
      fun s hs => (cl s).fst.sub (cf s hs).fst
    exact box_integrable h0 (((cont (F.good.currents (1,0)).1).mul (p 0)).add
      ((cont (F.good.currents (1,0)).2).mul (p 1)))
  have i2 : IntegrableOn (fluxTest (Jy (0,1) f) (Jz (0,1) f)
      (fun s => fv (linear g h τ I) s - fv f s)) (generatorBox ε) := by
    have p := pd_cont (F := fun s => fv (linear g h τ I) s - fv f s)
      fun s hs => (cl s).snd.sub (cf s hs).snd
    exact box_integrable h0 (((cont (F.good.currents (0,1)).1).mul (p 0)).add
      ((cont (F.good.currents (0,1)).2).mul (p 1)))
  have i3 : IntegrableOn (remD f (linear g h τ I)) (generatorBox ε) :=
    (remD_int hg ch L F).mono_set (box_upper h0)
  have i4 : IntegrableOn (fun s => area (grad (linear g h τ I) s)/s.2^2) (generatorBox ε) :=
    box_integrable h0 (over_z (area_cont.comp_continuousOn (grad_cont sl.contDiffOn)))
  have E : ∫ s in generatorBox ε, area (grad f s)/s.2^2 =
      ∫ s in generatorBox ε, (area (grad (linear g h τ I) s)/s.2^2
        - fluxTest (Jy (1,0) f) (Jz (1,0) f) (fun s => fu (linear g h τ I) s - fu f s) s
        - fluxTest (Jy (0,1) f) (Jz (0,1) f) (fun s => fv (linear g h τ I) s - fv f s) s
        - remD f (linear g h τ I) s/2) :=
    setIntegral_congr_fun (box_compact ε).measurableSet fun s hs =>
      split ((cf s (box_upper h0 hs)).differentiableAt (by norm_num))
        ((cl s).differentiableAt (by norm_num))
  rw [E.trans (int4 i4 i1 i2 i3)]
  ring

end TiltAux
end CleanHRT
