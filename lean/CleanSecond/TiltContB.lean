import CleanSecond.TiltContA

/-! # Continuity in the tilt, part B: the constructed graphs form a Lipschitz family -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section
namespace CleanHRT

/-- First derivatives of functions with close jets are close. -/
theorem HJ.pd_close {U V : Plane → ℝ} {j k : Fin 6 → AA} {G H : AA} (hU : HJ U j G) (hV : HJ V k H)
    {K : ℝ} (hK : ‖j - k‖ ≤ K) {s : Plane} (hs : s ∈ upper) (a : Fin 2) :
    |pd a U s - pd a V s| ≤ K := by
  have b : ∀ {r t : ℝ} (i : Fin 6), (r : ℂ) = lam (j i) s → (t : ℂ) = lam (k i) s →
      |r - t| ≤ K := fun {r t} i h h' => by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, h, h', ← lam_sub]
    exact ((norm_lam_le _ _).trans (norm_le_pi_norm (j - k) i)).trans hK
  fin_cases a
  · exact b 0 (hU.y s hs) (hV.y s hs)
  · exact b 1 (hU.z s hs) (hV.z s hs)

/-- The set of Hermitian sources is closed. -/
theorem isClosed_hermX : IsClosed {G : XX | ∀ c, IsHerm (G c)} := by
  have : {G : XX | ∀ c, IsHerm (G c)} = ⋂ c, (fun G : XX => G c) ⁻¹' {a | IsHerm a} := by
    ext G; simp
  rw [this]
  exact isClosed_iInter fun c => isClosed_herm.preimage (continuous_apply c)

/-- A pair of vectors is bounded by the bounds of its entries. -/
theorem norm_pair_le {E : Type} [NormedAddCommGroup E] {K : ℝ} {x y : E} (hx : ‖x‖ ≤ K)
    (hy : ‖y‖ ≤ K) : ‖(![x, y] : Fin 2 → E)‖ ≤ K := by
  rw [pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans hx)]
  intro c; fin_cases c
  · exact hx
  · exact hy

/-- One solution, from data jets `D, S` and a fixed point `G`. -/
theorem smallSol_of_fix {C₁ C₂ : ℝ} {Js : Fin 6 → AA →L[ℂ] AA}
    (hsol : ∀ G : AA, IsHerm G → ∃ U : Plane → ℝ, HJ U (fun i => Js i G) G ∧
      ∀ s ∈ upper, |U s| ≤ C₁ * ‖G‖ * s.2) (J : XX →L[ℂ] YY)
    (hJ : ∀ G c i, J G c i = Js i (G c)) (hC₂ : 0 < C₂) {g : Fin 4 → ℝ → ℝ} (hg : Teeth g)
    {h τ : ℝ} (hh : 0 < h) (hτ : τ ∈ Icc (0 : ℝ) 1) (I : Finset (Fin 4)) {D : YY} {S G : XX}
    (hD0 : HJ (refE fun y => ∑ i, cU h τ I i * g i y) (D 0) (S 0))
    (hD1 : HJ (refE fun y => ∑ i, cV h τ I i * g i y) (D 1) (S 1))
    (hDn : ‖D‖ ≤ C₂ * h) (hG : ∀ c, IsHerm (G c)) (hGn : ‖G‖ ≤ 4 * (C₂ * h))
    (hGe : G = -S - PA (D + J G)) :
    ∃ f : Plane → ℝ × ℝ,
      SmallSol ((C₂ * (1 + 4 * ‖J‖) + (4 * |C₁| * C₂ + 8)) * h) (edgeData g h τ I) f ∧
      HJ (fu f) ((D + J G) 0) ((S + G) 0) ∧ HJ (fv f) ((D + J G) 1) ((S + G) 1) := by
  have hJ0 : 0 ≤ ‖J‖ := norm_nonneg J
  have hC₁ := abs_nonneg C₁
  set C : ℝ := C₂ * (1 + 4 * ‖J‖) + (4 * |C₁| * C₂ + 8) with hCdef
  set x : YY := D + J G with hx
  have hxn : ‖x‖ ≤ C₂ * (1 + 4 * ‖J‖) * h := by
    calc ‖x‖ ≤ ‖D‖ + ‖J‖ * ‖G‖ := (norm_add_le _ _).trans (by gcongr; exact J.le_opNorm G)
      _ ≤ C₂ * h + ‖J‖ * (4 * (C₂ * h)) := by gcongr
      _ = _ := by ring
  have hw := fun c => hsol (G c) (hG c)
  choose W hWj hWb using hw
  let eu : ℝ → ℝ := fun y => ∑ i, cU h τ I i * g i y
  let ev' : ℝ → ℝ := fun y => ∑ i, cV h τ I i * g i y
  let f : Plane → ℝ × ℝ := fun s => (refE eu s + W 0 s, refE ev' s + W 1 s)
  have hJG : ∀ c, (fun i => Js i (G c)) = J G c := fun c => funext fun i => (hJ G c i).symm
  have hWj' : ∀ c, HJ (W c) (J G c) (G c) := fun c => hJG c ▸ hWj c
  have hfu : HJ (fu f) (x 0) ((S + G) 0) := HJ.add (j := D 0) (k := J G 0) hD0 (hWj' 0)
  have hfv : HJ (fv f) (x 1) ((S + G) 1) := HJ.add (j := D 1) (k := J G 1) hD1 (hWj' 1)
  have hT : ∀ c, (S + G) c = -PA x c := fun c => by
    have h1 : G c = -S c - PA x c := congrFun hGe c
    rw [Pi.add_apply, h1]; abel
  have hCh : ‖x‖ ≤ C * h := by
    refine hxn.trans ?_
    gcongr
    rw [hCdef]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hC₁) hC₂.le]
  have bu : ∀ s ∈ upper, _ := fun s hs => hfu.bounds ((norm_le_pi_norm x 0).trans hCh) hs
  have bv : ∀ s ∈ upper, _ := fun s hs => hfv.bounds ((norm_le_pi_norm x 1).trans hCh) hs
  refine ⟨f, ⟨?_, fun s hs => ⟨graphOp_zero hfu hfv hfu (hT 0) hs,
    graphOp_zero hfu hfv hfv (hT 1) hs⟩, fun s hs a => ⟨(bu s hs).1 a, (bv s hs).1 a⟩,
    fun s hs => ⟨(bu s hs).2.1, (bv s hs).2.1⟩, fun s hs a b => ⟨(bu s hs).2.2 a b,
    (bv s hs).2.2 a b⟩, fun s hs => ?_⟩, hfu, hfv⟩
  · exact (hfu.smooth.prodMk hfv.smooth)
  · have hs' : 0 < s.2 := hs
    have hW : ∀ c, |W c s| ≤ 4 * |C₁| * C₂ * h * s.2 := fun c => by
      have h1 : ‖G c‖ ≤ 4 * (C₂ * h) := (norm_le_pi_norm G c).trans hGn
      calc |W c s| ≤ C₁ * ‖G c‖ * s.2 := hWb c s hs
        _ ≤ |C₁| * (4 * (C₂ * h)) * s.2 := by gcongr; exact le_abs_self _
        _ = _ := by ring
    have fin : ∀ (e : ℝ → ℝ) (c : Fin 2), (∀ y, |e y| ≤ 4 * h) →
        |refE e s + W c s - e s.1| ≤ C * h * s.2 := fun e c he => by
      have h1 := refE_trace e (by positivity) he hs
      have h2 := hW c
      have h3 : 0 ≤ C₂ * (1 + 4 * ‖J‖) * h * s.2 := by positivity
      have h4 : refE e s + W c s - e s.1 = (refE e s - e s.1) + W c s := by ring
      rw [h4]
      refine (abs_add_le _ _).trans ?_
      rw [hCdef]
      linarith
    have e1 : edgeData g h τ I s.1 = (eu s.1, ev' s.1) :=
      Prod.ext (uEdge_eq g h τ I s.1) (vEdge_eq g h τ I s.1)
    rw [e1, Prod.norm_def, sup_le_iff]
    exact ⟨fin eu 0 (comb_le hg (abs_cU hh.le hτ I)), fin ev' 1 (comb_le hg (abs_cV hh.le hτ I))⟩

/-- **The constructed graphs form a Lipschitz family in the tilt**, in the first derivatives. -/
theorem smallFamily (hL : LinSolver) (hD : DataJets) {g : Fin 4 → ℝ → ℝ} (hg : Teeth g) :
    ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ I : Finset (Fin 4),
      ∃ f : ℝ → Plane → ℝ × ℝ, ∃ C' : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1,
        SmallSol (C * h) (edgeData g h τ I) (f τ) ∧ ∀ s ∈ upper, ∀ a,
          |pd a (fu (f τ)) s - pd a (fu (f 0)) s| ≤ C' * τ ∧
          |pd a (fv (f τ)) s - pd a (fv (f 0)) s| ≤ C' * τ := by
  obtain ⟨C₁, Jy, Jz, Jyy, Jyz, Jzz, Jw, hJherm, hsol⟩ := hL
  obtain ⟨C₂, hC₂, hdata⟩ := data_affine hD hg
  let Js : Fin 6 → AA →L[ℂ] AA := ![Jy, Jz, Jyy, Jyz, Jzz, Jw]
  have hJs : ∀ i G, IsHerm G → IsHerm (Js i G) := by
    intro i
    fin_cases i
    exacts [hJherm Jy (by simp), hJherm Jz (by simp), hJherm Jyy (by simp), hJherm Jyz (by simp),
      hJherm Jzz (by simp), hJherm Jw (by simp)]
  let J : XX →L[ℂ] YY := ContinuousLinearMap.pi fun c => ContinuousLinearMap.pi fun i =>
    (Js i).comp (ContinuousLinearMap.proj c)
  have hJ : ∀ G c i, J G c i = Js i (G c) := fun _ _ _ => rfl
  obtain ⟨δ₀, hδ₀, hfix⟩ := exists_fix o2_PA.1 o2_PA.2 J
  obtain ⟨δ₁, hδ₁, hlip⟩ := fix_lipschitz o2_PA.2 J
  have hJ0 : 0 ≤ ‖J‖ := norm_nonneg J
  have hC₁ := abs_nonneg C₁
  refine ⟨C₂ * (1 + 4 * ‖J‖) + (4 * |C₁| * C₂ + 8), by positivity, min δ₀ δ₁ / C₂,
    by positivity, fun h hh I => ?_⟩
  have hh0 : 0 < h := hh.1
  have hδ : C₂ * h ≤ min δ₀ δ₁ := by
    have := (lt_div_iff₀ hC₂).1 hh.2; linarith
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨j0, G0, hj0, hjh0, hGh0, hn0⟩ := hdata h hh0.le (fun τ => cU h τ I)
    (abs_cU hh0.le m0 I) (abs_cU_sub hh0.le I) (fun τ i => cU_affine h τ I i)
  obtain ⟨j1, G1, hj1, hjh1, hGh1, hn1⟩ := hdata h hh0.le (fun τ => cV h τ I)
    (abs_cV hh0.le m0 I) (abs_cV_sub hh0.le I) (fun τ i => cV_affine h τ I i)
  let D : ℝ → YY := fun τ => ![j0 τ, j1 τ]
  let S : ℝ → XX := fun τ => ![G0 τ, G1 τ]
  have hDh : ∀ τ c i, IsHerm (D τ c i) := by
    intro τ c i; fin_cases c
    · exact hjh0 τ i
    · exact hjh1 τ i
  have hSh : ∀ τ c, IsHerm (S τ c) := by
    intro τ c; fin_cases c
    · exact hGh0 τ
    · exact hGh1 τ
  have hDn : ∀ τ ∈ Icc (0 : ℝ) 1, ‖D τ‖ ≤ C₂ * h := fun τ hτ =>
    norm_pair_le (hn0 τ hτ).1 (hn1 τ hτ).1
  have hSn : ∀ τ ∈ Icc (0 : ℝ) 1, ‖S τ‖ ≤ C₂ * h := fun τ hτ =>
    norm_pair_le (hn0 τ hτ).2.1 (hn1 τ hτ).2.1
  have hDd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖D τ - D 0‖ ≤ C₂ * h * τ := fun τ hτ => by
    have : D τ - D 0 = ![j0 τ - j0 0, j1 τ - j1 0] := by ext1 c; fin_cases c <;> rfl
    rw [this]; exact norm_pair_le (hn0 τ hτ).2.2.1 (hn1 τ hτ).2.2.1
  have hSd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖S τ - S 0‖ ≤ C₂ * h * τ := fun τ hτ => by
    have : S τ - S 0 = ![G0 τ - G0 0, G1 τ - G1 0] := by ext1 c; fin_cases c <;> rfl
    rw [this]; exact norm_pair_le (hn0 τ hτ).2.2.2 (hn1 τ hτ).2.2.2
  have hxh : ∀ τ, ∀ G : XX, (∀ c, IsHerm (G c)) → ∀ c i, IsHerm ((D τ + J G) c i) :=
    fun τ G hG c i => (hDh τ c i).add (hJs i _ (hG c))
  have hex : ∀ τ : Icc (0 : ℝ) 1, ∃ G : XX, (∀ c, IsHerm (G c)) ∧ ‖G‖ ≤ 4 * (C₂ * h) ∧
      G = -S τ - PA (D τ + J G) := fun τ =>
    hfix (C₂ * h) (by positivity) (hδ.trans (min_le_left _ _)) (D τ) (S τ) (hDn τ τ.2) (hSn τ τ.2)
      _ isClosed_hermX (fun c => isHerm_zero)
      (fun G hG c => ((hSh τ c).neg).sub (herm_PA (hxh τ G hG) c))
  choose G hG hGn hGe using hex
  have hsol' : ∀ G : AA, IsHerm G → ∃ U : Plane → ℝ, HJ U (fun i => Js i G) G ∧
      ∀ s ∈ upper, |U s| ≤ C₁ * ‖G‖ * s.2 := fun G hG => hsol G hG
  have hf : ∀ τ : Icc (0 : ℝ) 1, _ := fun τ => smallSol_of_fix hsol' J hJ hC₂ hg hh0 τ.2 I
    (hj0 τ) (hj1 τ) (hDn τ τ.2) (hG τ) (hGn τ) (hGe τ)
  choose f hf1 hfu hfv using hf
  refine ⟨fun τ => if hτ : τ ∈ Icc (0 : ℝ) 1 then f ⟨τ, hτ⟩ else 0,
    C₂ * h + ‖J‖ * (2 * (C₂ * h + C₂ * h)), fun τ hτ => ?_⟩
  simp only [dite_eq_left hτ, dite_eq_left m0]
  refine ⟨hf1 ⟨τ, hτ⟩, ?_⟩
  have hGd : ‖G ⟨τ, hτ⟩ - G ⟨0, m0⟩‖ ≤ 2 * (C₂ * h * τ + C₂ * h * τ) := by
    refine (hlip (C₂ * h) (by positivity) (hδ.trans (min_le_right _ _)) _ _ _ _ (hDn τ hτ)
      (hDn 0 m0) _ _ (hGn ⟨τ, hτ⟩) (hGn ⟨0, m0⟩) (hGe ⟨τ, hτ⟩) (hGe ⟨0, m0⟩)).trans ?_
    linarith [hDd τ hτ, hSd τ hτ]
  have hxd : ‖(D τ + J (G ⟨τ, hτ⟩)) - (D 0 + J (G ⟨0, m0⟩))‖
      ≤ (C₂ * h + ‖J‖ * (2 * (C₂ * h + C₂ * h))) * τ := by
    have e : (D τ + J (G ⟨τ, hτ⟩)) - (D 0 + J (G ⟨0, m0⟩))
        = (D τ - D 0) + J (G ⟨τ, hτ⟩ - G ⟨0, m0⟩) := by rw [map_sub]; abel
    rw [e]
    calc _ ≤ ‖D τ - D 0‖ + ‖J‖ * ‖G ⟨τ, hτ⟩ - G ⟨0, m0⟩‖ :=
          (norm_add_le _ _).trans (by gcongr; exact J.le_opNorm _)
      _ ≤ C₂ * h * τ + ‖J‖ * (2 * (C₂ * h * τ + C₂ * h * τ)) := by
          gcongr; exact hDd τ hτ
      _ = _ := by ring
  intro s hs a
  exact ⟨HJ.pd_close (hfu ⟨τ, hτ⟩) (hfu ⟨0, m0⟩) ((norm_le_pi_norm _ 0).trans hxd) hs a,
    HJ.pd_close (hfv ⟨τ, hτ⟩) (hfv ⟨0, m0⟩) ((norm_le_pi_norm _ 1).trans hxd) hs a⟩

end CleanHRT
