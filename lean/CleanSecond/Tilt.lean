import CleanSecond.TiltB

/-! Piece B3: the violation survives a small tilt. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace CleanHRT
namespace TiltAux
open Slope FluxAux

variable {g : Fin 4 → ℝ → ℝ}

lemma Delta_congr {F G : Finset (Fin 4) → ℝ} (h : ∀ I ∈ regions, F I = G I) : Delta F = Delta G := by
  unfold Delta
  rw [h {0,2} (by simp [regions]), h {0,3} (by simp [regions]), h {1,2} (by simp [regions]),
    h {1,3} (by simp [regions]), h {2,3} (by simp [regions]), h {2} (by simp [regions]),
    h {3} (by simp [regions]), h {0,1} (by simp [regions]), h {0,2,3} (by simp [regions]),
    h {1,2,3} (by simp [regions])]

lemma Delta_tendsto {ι : Type*} {l : Filter ι} {F : ι → Finset (Fin 4) → ℝ} {G : Finset (Fin 4) → ℝ}
    (h : ∀ I, Tendsto (fun x => F x I) l (𝓝 (G I))) : Tendsto (fun x => Delta (F x)) l (𝓝 (Delta G)) := by
  unfold Delta
  exact (((((((((h _).add (h _)).add (h _)).add (h _)).add (h _)).sub (h _)).sub (h _)).sub
    (h _)).sub (h _)).sub (h _)

lemma Delta_integral {U : Set Plane} {F : Finset (Fin 4) → Plane → ℝ}
    (h : ∀ I, IntegrableOn (F I) U) :
    Delta (fun I => ∫ s in U, F I s) = ∫ s in U, Delta (fun I => F I s) := by
  have ad : ∀ {a b : Plane → ℝ}, IntegrableOn a U → IntegrableOn b U →
      IntegrableOn (fun s => a s + b s) U := fun ha hb => ha.add hb
  have su : ∀ {a b : Plane → ℝ}, IntegrableOn a U → IntegrableOn b U →
      IntegrableOn (fun s => a s - b s) U := fun ha hb => ha.sub hb
  have i2 := ad (h {0,2}) (h {0,3})
  have i3 := ad i2 (h {1,2})
  have i4 := ad i3 (h {1,3})
  have i5 := ad i4 (h {2,3})
  have i6 := su i5 (h {2})
  have i7 := su i6 (h {3})
  have i8 := su i7 (h {0,1})
  have i9 := su i8 (h {0,2,3})
  unfold Delta
  rw [integral_sub i9 (h _), integral_sub i8 (h _), integral_sub i7 (h _), integral_sub i6 (h _),
    integral_sub i5 (h _), integral_add i4 (h _), integral_add i3 (h _), integral_add i2 (h _),
    integral_add (h _) (h _)]

/-- Limit of the regulated `Δ` at tilt `τ`. -/
def lim (g : Fin 4 → ℝ → ℝ) (h : ℝ) (F : ℝ → Finset (Fin 4) → Plane → Plane) (τ : ℝ) : ℝ :=
  Delta (fun I => -(∫ s in upper, remD (F τ I) (linear g h τ I) s)/2) + Tilt.value g h τ

lemma signed_box (hg : Teeth g) (h τ : ℝ) {ε : ℝ} (h0 : 0 < ε) :
    Delta (fun I => ∫ s in generatorBox ε, area (grad (linear g h τ I) s)/s.2^2) =
      ∫ s in upper, (generatorBox ε).indicator (Tilt.signed g h τ) s := by
  rw [box_ind _ h0, Delta_integral (F := fun I s => area (grad (linear g h τ I) s)/s.2^2)
    fun I => box_integrable h0
      (over_z (area_cont.comp_continuousOn (grad_cont (linear_smooth hg h τ I).contDiffOn)))]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [Tilt.signed, Delta]
  ring

theorem delta_limit {C R₀ h τ : ℝ} {F : ℝ → Finset (Fin 4) → Plane → Plane} (hg : Teeth g)
    (BF : BoxFlux) (ch : C*h ≤ 1/100) (L : ∀ I, LBounds g C R₀ h τ I)
    (B : ∀ I, FBounds g C h τ I (F τ I))
    (hv : Tendsto (fun ε => ∫ s in upper, (generatorBox ε).indicator (Tilt.signed g h τ) s)
          (𝓝[>] 0) (𝓝 (Tilt.value g h τ)))
    {S : Finset (Fin 4) → Surface} (hS : ∀ I ∈ regions, IsCandidate (edge g h τ I) (S I)) :
    (∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧
    Tendsto (DeltaAt S) (𝓝[>] 0) (𝓝 (lim g h F τ)) := by
  constructor
  · filter_upwards [self_mem_nhdsWithin] with ε h0 I hI
    rw [(B I).area _ (hS I hI)]
    exact (area_box (B I).good.smooth h0).1
  have t := (Delta_tendsto fun I => area_limit hg BF ch (L I) (B I)).add hv
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε h0
  rw [← signed_box hg h τ h0]
  have e : DeltaAt S ε = Delta fun I => ((graphSurface (F τ I)).area ε).toReal :=
    Delta_congr fun I hI => by rw [(B I).area _ (hS I hI)]
  rw [e]
  unfold Delta
  ring

lemma grad_linear_cont (hg : Teeth g) (h : ℝ) (I) (s : Plane) :
    Continuous fun τ => grad (linear g h τ I) s := by
  have c (i) : Continuous (fun τ => Tilt.atom h τ (fun j => Tilt.D (g j) s) i) := by
    unfold Tilt.atom
    split_ifs <;> apply continuous_pi <;> intro j <;> fin_cases j <;> simp [Tilt.V] <;> fun_prop
  simp only [Tilt.grad_linear hg, Tilt.pick]
  split_ifs <;> repeat first | exact continuous_const | exact c 0 | exact c 1 | exact c 2 | exact c 3 | apply Continuous.add

/-- The remainder is continuous at tilt zero. -/
theorem rem_tendsto {C R₀ h : ℝ} {I : Finset (Fin 4)} {F : ℝ → Plane → Plane} (hg : Teeth g)
    (ch : C*h ≤ 1/100) (L : ∀ τ ∈ Icc (0:ℝ) 1, LBounds g C R₀ h τ I)
    (B : ∀ τ ∈ Icc (0:ℝ) 1, FBounds g C h τ I (F τ))
    (T : ∀ s ∈ upper, ∀ i, Tendsto (fun τ => pd i (fu (F τ)) s) (𝓝[>] 0) (𝓝 (pd i (fu (F 0)) s)) ∧
      Tendsto (fun τ => pd i (fv (F τ)) s) (𝓝[>] 0) (𝓝 (pd i (fv (F 0)) s))) :
    Tendsto (fun τ => ∫ s in upper, remD (F τ) (linear g h τ I) s) (𝓝[>] 0)
      (𝓝 (∫ s in upper, remD (F 0) (linear g h 0 I) s)) := by
  have ev : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Icc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with τ a b
    exact ⟨le_of_lt a, le_of_lt b⟩
  have z01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun s => 3*(C*h)^2*(rho s^4)⁻¹) ?_ ?_
    (rho4_int.const_mul _).integrableOn ?_
  · filter_upwards [ev] with τ ht
    exact (remD_int hg ch (L τ ht) (B τ ht)).aestronglyMeasurable
  · filter_upwards [ev] with τ ht
    filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
    exact remD_bound hg ch (L τ ht) (B τ ht) s hs
  filter_upwards [ae_restrict_mem isOpen_upper.measurableSet] with s hs
  have df : ∀ τ ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (F τ) s := fun τ ht =>
    ((B τ ht).good.smooth.contDiffAt (isOpen_upper.mem_nhds hs)).differentiableAt (by norm_num)
  have t1 : Tendsto (fun τ => grad (F τ) s) (𝓝[>] 0) (𝓝 (grad (F 0) s)) := by
    rw [grad_pd (df 0 z01)]
    have : Tendsto (fun τ => (![pd 0 (fu (F τ)) s, pd 0 (fv (F τ)) s, pd 1 (fu (F τ)) s,
        pd 1 (fv (F τ)) s] : X)) (𝓝[>] 0) (𝓝 ![pd 0 (fu (F 0)) s, pd 0 (fv (F 0)) s,
        pd 1 (fu (F 0)) s, pd 1 (fv (F 0)) s]) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · exact (T s hs 0).1
      · exact (T s hs 0).2
      · exact (T s hs 1).1
      · exact (T s hs 1).2
    refine this.congr' ?_
    filter_upwards [ev] with τ ht
    exact (grad_pd (df τ ht)).symm
  have t2 : Tendsto (fun τ => grad (linear g h τ I) s) (𝓝[>] 0) (𝓝 (grad (linear g h 0 I) s)) :=
    ((grad_linear_cont hg h I s).tendsto 0).mono_left nhdsWithin_le_nhds
  have c := RemX_cont (x := grad (linear g h 0 I) s) (grad_small ((B 0 z01).good.slope s hs))
  exact (c.tendsto.comp (t2.prodMk_nhds t1)).div_const (s.2^2)

end TiltAux
open TiltAux

/-- **Tilt.** The violation on the null planes survives at small positive tilt. -/
theorem tilted_of {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) (BF : BoxFlux) (GD : GraphData g)
    (TC : TiltCont g) (H : HRTGraphsExist g)
    (null : ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∃ m > 0, ∀ S : Finset (Fin 4) → Surface,
      (∀ I ∈ regions, IsHRT (edge g h 0 I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧ DeltaAt S ε ≤ -m) :
    ∃ h₁ > 0, ∀ h ∈ Ioo (0 : ℝ) h₁, ∃ m > 0, ∃ τ₁ > 0, ∀ τ ∈ Ioo (0 : ℝ) τ₁,
      ∀ S : Finset (Fin 4) → Surface, (∀ I ∈ regions, IsHRT (edge g h τ I) (S I)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ I ∈ regions, (S I).area ε ≠ ⊤) ∧ DeltaAt S ε ≤ -m := by
  obtain ⟨C, -, R₀, h₂, h₂0, K2⟩ := GD
  obtain ⟨h₃, h₃0, K3⟩ := TC
  obtain ⟨h₄, h₄0, K4⟩ := H.exists_hrt hg
  obtain ⟨h₅, h₅0, K5⟩ := null
  obtain ⟨h₆, h₆0, K6⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (Tilt.linear_tilt hg)
  have h₆0 : 0 < h₆ := h₆0
  refine ⟨min h₂ (min h₃ (min h₄ (min h₅ h₆))),
    lt_min h₂0 (lt_min h₃0 (lt_min h₄0 (lt_min h₅0 h₆0))), fun h hh => ?_⟩
  obtain ⟨a0, a1⟩ := hh
  simp only [lt_min_iff] at a1
  obtain ⟨b2, b3, b4, b5, b6⟩ := a1
  obtain ⟨ch, G2⟩ := K2 h ⟨a0, b2⟩
  obtain ⟨m, m0, N⟩ := K5 h ⟨a0, b5⟩
  obtain ⟨V1, V2⟩ := K6 ⟨a0, b6⟩
  have z01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the family of HRT graphs
  have ex : ∀ τ : ℝ, ∀ I : Finset (Fin 4), ∃ f : Plane → ℝ × ℝ, τ ∈ Icc (0:ℝ) 1 → FBounds g C h τ I f := by
    intro τ I
    by_cases ht : τ ∈ Icc (0:ℝ) 1
    · obtain ⟨f, hf⟩ := (G2 τ ht I).2
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose F hF using ex
  have L : ∀ τ ∈ Icc (0:ℝ) 1, ∀ I, LBounds g C R₀ h τ I := fun τ ht I => (G2 τ ht I).1
  -- the limit at tilt zero
  have at0 : lim g h F 0 ≤ -m := by
    obtain ⟨τ₄, τ₄0, K⟩ := K4 h ⟨a0, b4⟩
    have ex : ∀ I, ∃ S : Surface, I ∈ regions → IsHRT (edge g h 0 I) S := by
      intro I
      by_cases hI : I ∈ regions
      · obtain ⟨f, -, hf⟩ := K 0 ⟨le_rfl, le_of_lt τ₄0⟩ I hI
        exact ⟨_, fun _ => hf⟩
      · exact ⟨graphSurface 0, fun h => absurd h hI⟩
    choose S hS using ex
    have t := (delta_limit hg BF ch (L 0 z01) (fun I => hF 0 I z01) (V1 0 z01).2
      (S := S) fun I hI => (hS I hI).1).2
    exact le_of_tendsto t ((N S hS).mono fun _ h => h.2)
  -- continuity in the tilt
  have ct : Tendsto (lim g h F) (𝓝[>] 0) (𝓝 (lim g h F 0)) := by
    refine Tendsto.add (Delta_tendsto fun I => ?_) V2
    exact ((rem_tendsto hg ch (fun τ ht => L τ ht I) (fun τ ht => hF τ I ht)
      (K3 h ⟨a0, b3⟩ I (fun τ => F τ I) fun τ ht => (hF τ I ht).good)).neg).div_const 2
  have ev : ∀ᶠ τ in 𝓝[>] (0:ℝ), lim g h F τ < -(m/2) := ct.eventually (gt_mem_nhds (by linarith))
  obtain ⟨τ₁, τ₁0, K7⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  have τ₁0 : 0 < τ₁ := τ₁0
  refine ⟨m/2, by linarith, min τ₁ 1, lt_min τ₁0 one_pos, fun τ ht S hS => ?_⟩
  have t01 : τ ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩
  have hl : lim g h F τ < -(m/2) := K7 ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  obtain ⟨fin, t⟩ := delta_limit hg BF ch (L τ t01) (fun I => hF τ I t01) (V1 τ t01).2
    (S := S) fun I hI => (hS I hI).1
  filter_upwards [fin, t.eventually (gt_mem_nhds hl)] with ε a b
  exact ⟨a, b.le⟩

end CleanHRT
#print axioms CleanHRT.tilted_of
