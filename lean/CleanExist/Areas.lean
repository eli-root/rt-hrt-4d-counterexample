import CleanExist.Interface
import CleanHRT.Graphs

/-! # Piece E: the cutoff area depends only on the points of the surface

A spacelike surface with the same points as a graph is, patch by patch, a reparametrization of the
graph; the area formula turns each piece into the area of its shadow in the `(y, z)` half-plane. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- The graph map. -/
def graphMap (f : Plane → ℝ × ℝ) (s : Plane) : Bulk := ofUV (f s).1 (f s).2 s.1 s.2

/-- The projection `(t, x, y, z) ↦ (y, z)`. -/
def yz : Bulk →L[ℝ] Plane :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)

@[simp] lemma yz_apply (p : Bulk) : yz p = (p 2, p 3) := rfl

@[simp] lemma yz_graphMap (f : Plane → ℝ × ℝ) (s : Plane) : yz (graphMap f s) = s := by
  simp [graphMap, ofUV]

/-- Determinant of a linear map of the plane from its values on the coordinate vectors. -/
lemma det_plane (A : Plane →L[ℝ] Plane) :
    A.det = (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- **Change of parameters** in the area element. -/
lemma areaDensity_comp {Γ φ : Plane → Bulk} {g : Plane → Plane} {A : Plane →L[ℝ] Plane} {s : Plane}
    (hφ : φ =ᶠ[𝓝 s] Γ ∘ g) (hg : HasFDerivAt g A s) (hΓ : DifferentiableAt ℝ Γ (g s)) :
    areaDensity φ s = |A.det| * areaDensity Γ (g s) := by
  have h1 : fderiv ℝ φ s = (fderiv ℝ Γ (g s)).comp A :=
    ((hΓ.hasFDerivAt.comp s hg).congr_of_eventuallyEq hφ).fderiv
  have h0 : φ s = Γ (g s) := hφ.self_of_nhds
  have h2 : ∀ w : Plane, fderiv ℝ Γ (g s) w
      = w.1 • fderiv ℝ Γ (g s) (1, 0) + w.2 • fderiv ℝ Γ (g s) (0, 1) := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  rw [areaDensity, areaDensity, det_plane, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [gram, h1, h0, ContinuousLinearMap.comp_apply, pbasis, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [h2 (A (1, 0)), h2 (A (0, 1))]
  simp only [adsInner, mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The points of a graph surface. -/
lemma carrier_graph (f : Plane → ℝ × ℝ) : (graphSurface f).carrier = graphMap f '' upper := by
  ext p
  simp only [Surface.carrier, graphSurface, mem_iUnion, mem_image, graphMap]
  constructor
  · rintro ⟨n, s, hs, rfl⟩
    by_cases hn : n = 0
    · exact ⟨s, by simpa [hn] using hs, rfl⟩
    · simp [hn] at hs
  · rintro ⟨s, hs, rfl⟩
    exact ⟨0, s, by simpa using hs, rfl⟩

lemma isClosed_cutoffBox (ε : ℝ) : IsClosed (cutoffBox ε) :=
  (isClosed_le continuous_const (continuous_apply 3)).inter
    ((isClosed_le (continuous_apply 3) continuous_const).inter
      (isClosed_le (continuous_apply 2).abs continuous_const))

/-- The area of a graph surface is one integral. -/
lemma area_graph (f : Plane → ℝ × ℝ) (ε : ℝ) : (graphSurface f).area ε
    = ∫⁻ s in upper ∩ graphMap f ⁻¹' cutoffBox ε, ENNReal.ofReal (areaDensity (graphMap f) s) := by
  rw [Surface.area, tsum_eq_single 0]
  · simp only [graphSurface, ite_true]; rfl
  · intro n hn
    simp [graphSurface, hn]

/-- **The cutoff area depends only on the points of the surface**, for surfaces whose points are
those of a differentiable graph. No smallness is needed. -/
theorem area_eq_of_carrier {f : Plane → ℝ × ℝ} (hf : DifferentiableOn ℝ f upper) {S : Surface}
    (hS : IsSpacelikeSurface S) (hc : S.carrier = (graphSurface f).carrier) (ε : ℝ) :
    S.area ε = (graphSurface f).area ε := by
  rw [carrier_graph] at hc
  have hΓ : ∀ s ∈ upper, DifferentiableAt ℝ (graphMap f) s := fun s hs => by
    have h := (hf s hs).differentiableAt (isOpen_upper.mem_nhds hs)
    have hu : DifferentiableAt ℝ (fun s => (f s).1) s := h.fst
    have hv : DifferentiableAt ℝ (fun s => (f s).2) s := h.snd
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · simpa [graphMap, ofUV, div_eq_inv_mul] using (hu.fun_add hv).const_mul (2⁻¹ : ℝ)
    · simpa [graphMap, ofUV, div_eq_inv_mul] using (hv.fun_sub hu).const_mul (2⁻¹ : ℝ)
    · simp [graphMap, ofUV]
    · simp [graphMap, ofUV]
  -- every point of a patch is the graph point over its shadow
  have hpt : ∀ n, ∀ s ∈ S.D n, yz (S.φ n s) ∈ upper ∧ graphMap f (yz (S.φ n s)) = S.φ n s := by
    intro n s hs
    have h : S.φ n s ∈ graphMap f '' upper := hc ▸ mem_iUnion.2 ⟨n, s, hs, rfl⟩
    obtain ⟨r, hr, e⟩ := h
    rw [← e, yz_graphMap]
    exact ⟨hr, rfl⟩
  have hdφ : ∀ n, ∀ s ∈ S.D n, DifferentiableAt ℝ (S.φ n) s := fun n s hs =>
    ((hS.smooth n).contDiffAt ((hS.isOpen_dom n).mem_nhds hs)).differentiableAt (by norm_num)
  have hdg : ∀ n, ∀ s ∈ S.D n, HasFDerivAt (fun r => yz (S.φ n r))
      (yz.comp (fderiv ℝ (S.φ n) s)) s := fun n s hs =>
    yz.hasFDerivAt.comp s (hdφ n s hs).hasFDerivAt
  have hinj : ∀ n, InjOn (fun r => yz (S.φ n r)) (S.D n) := fun n a ha b hb hab =>
    hS.inj n ha hb (by rw [← (hpt n a ha).2, ← (hpt n b hb).2]; exact congrArg _ hab)
  set E : ℕ → Set Plane := fun n => S.D' n ∩ S.φ n ⁻¹' cutoffBox ε with hE
  have hED : ∀ n, E n ⊆ S.D n := fun n s hs => hS.piece_sub n hs.1
  have hEm : ∀ n, MeasurableSet (E n) := fun n => by
    obtain ⟨u, hu, e⟩ := continuousOn_iff_isClosed.1 (hS.smooth n).continuousOn _
      (isClosed_cutoffBox ε)
    have : E n = S.D' n ∩ u := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (e.subset ⟨h2, hS.piece_sub n h1⟩).1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (e.symm.subset ⟨h2, hS.piece_sub n h1⟩).1⟩
    rw [this]
    exact (hS.measurable_piece n).inter hu.measurableSet
  have hd' : ∀ n, ∀ s ∈ E n, HasFDerivWithinAt (fun r => yz (S.φ n r))
      (yz.comp (fderiv ℝ (S.φ n) s)) (E n) s := fun n s hs =>
    (hdg n s (hED n hs)).hasFDerivWithinAt
  -- the area formula on each piece
  have hterm : ∀ n, ∫⁻ s in E n, ENNReal.ofReal (areaDensity (S.φ n) s)
      = ∫⁻ x in (fun r => yz (S.φ n r)) '' E n, ENNReal.ofReal (areaDensity (graphMap f) x) := by
    intro n
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hEm n) (hd' n)
      ((hinj n).mono (hED n))]
    refine setLIntegral_congr_fun (hEm n) fun s hs => ?_
    have hs' := hED n hs
    have hev : S.φ n =ᶠ[𝓝 s] graphMap f ∘ fun r => yz (S.φ n r) := by
      filter_upwards [(hS.isOpen_dom n).mem_nhds hs'] with r hr
      exact (hpt n r hr).2.symm
    rw [areaDensity_comp hev (hdg n s hs') (hΓ _ (hpt n s hs').1),
      ENNReal.ofReal_mul (abs_nonneg _)]
  -- the shadows are measurable, disjoint and cover
  have hmeas : ∀ n, MeasurableSet ((fun r => yz (S.φ n r)) '' E n) := fun n =>
    measurable_image_of_fderivWithin (hEm n) (hd' n) ((hinj n).mono (hED n))
  have hdisj : Pairwise fun m n => Disjoint ((fun r => yz (S.φ m r)) '' E m)
      ((fun r => yz (S.φ n r)) '' E n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have e : S.φ m a = S.φ n b := by
      rw [← (hpt m a (hED m ha)).2, ← (hpt n b (hED n hb)).2]; exact congrArg _ hab.symm
    exact Set.disjoint_left.1 (hS.piece_disjoint hmn) ⟨a, ha.1, rfl⟩ ⟨b, hb.1, e.symm⟩
  have hcov : (⋃ n, (fun r => yz (S.φ n r)) '' E n) = upper ∩ graphMap f ⁻¹' cutoffBox ε := by
    ext x
    simp only [mem_iUnion, mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨n, s, hs, rfl⟩
      have h := hpt n s (hED n hs)
      exact ⟨h.1, by rw [h.2]; exact hs.2⟩
    · rintro ⟨hx, hb⟩
      have h : graphMap f x ∈ ⋃ n, S.φ n '' S.D' n := by
        rw [hS.piece_cover, hc]; exact ⟨x, hx, rfl⟩
      obtain ⟨n, s, hs, e⟩ := mem_iUnion.1 h
      exact ⟨n, s, ⟨hs, by rw [mem_preimage, e]; exact hb⟩, by rw [e, yz_graphMap]⟩
  rw [area_graph, ← hcov, lintegral_iUnion hmeas hdisj]
  exact tsum_congr hterm

/-- **Piece E.** -/
theorem pieceE : PieceE :=
  ⟨1, one_pos, fun _ _ _ _ hf _ hS hc ε _ =>
    area_eq_of_carrier (hf.smooth.differentiableOn (by norm_num)) hS hc ε⟩

end CleanHRT
