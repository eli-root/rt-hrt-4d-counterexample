import CleanExist.RivalMain

/-!
# Rivals, part 7: piece D
-/

open Filter Topology Set

noncomputable section
namespace CleanHRT.Rival

variable {X : Plane → ℝ} {R O G : Set Space}

/-- The two sides of a graph `x = X (y, z)` in `z ≥ 0`; `c = 1` is the side `x < X`, `c = -1` the
side `x > X`. -/
def sideSet (X : Plane → ℝ) (c : ℝ) : Set Space := {q | 0 ≤ q 2 ∧ 0 < c * (X (q 1, q 2) - q 0)}

lemma sideSet_conn (hX : Continuous X) {c : ℝ} (hc : c * c = 1) :
    IsPreconnected (sideSet X c) := by
  have h1 : IsPreconnected {w : Space | 0 < w 0 ∧ 0 ≤ w 2} := by
    apply Convex.isPreconnected
    have a : Convex ℝ {w : Space | 0 < w 0} :=
      convex_halfSpace_gt (f := fun w : Space => w 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    have b : Convex ℝ {w : Space | 0 ≤ w 2} :=
      convex_halfSpace_ge (f := fun w : Space => w 2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    exact a.inter b
  have h2 : Continuous fun w : Space => pt (X (w 1, w 2) - c * w 0) (w 1) (w 2) :=
    continuous_pt.comp (f := fun w : Space => (X (w 1, w 2) - c * w 0, w 1, w 2)) (by fun_prop)
  convert h1.image _ h2.continuousOn using 1
  ext q
  constructor
  · rintro ⟨a, b⟩
    refine ⟨pt (c * (X (q 1, q 2) - q 0)) (q 1) (q 2), ⟨by simpa [pt] using b, by simpa [pt] using a⟩,
      ?_⟩
    have : X (q 1, q 2) - c * (c * (X (q 1, q 2) - q 0)) = q 0 := by
      linear_combination -(X (q 1, q 2) - q 0) * hc
    ext i; fin_cases i <;> simp [pt, this]
  · rintro ⟨w, ⟨a, b⟩, rfl⟩
    refine ⟨by simpa [pt] using b, ?_⟩
    have : c * (c * w 0) = w 0 := by linear_combination w 0 * hc
    simpa [pt, this] using a

/-- A connected set that misses the relative boundary is inside or outside. -/
lemma in_or_out (hO : IsOpen O) (hR : R = O ∩ {p | 0 ≤ p 2}) (hG : IsPreconnected G)
    (hG0 : ∀ q ∈ G, 0 ≤ q 2) (hd : ∀ q ∈ G, q ∉ closure R \ R) :
    G ⊆ R ∨ ∀ q ∈ G, q ∉ closure R := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, q, hq, hqR⟩ := hcon
  obtain ⟨r, hr, hrR⟩ := not_subset.1 h1
  have hin : ∀ x ∈ G, x ∈ closure R → x ∈ O := fun x hx hxR => by
    by_contra hn
    exact hd x hx ⟨hxR, fun h => hn (by rw [hR] at h; exact h.1)⟩
  obtain ⟨x, hx, hxO, hxc⟩ := hG O (closure R)ᶜ hO isClosed_closure.isOpen_compl
    (fun x hx => (em (x ∈ closure R)).imp (hin x hx) id) ⟨q, hq, hin q hq hqR⟩
    ⟨r, hr, fun h => hd r hr ⟨h, hrR⟩⟩
  exact hxc (subset_closure (by rw [hR]; exact ⟨hxO, hG0 x hx⟩))

lemma mem_graph_carrier {f : Plane → ℝ × ℝ} {p : Bulk} :
    p ∈ (graphSurface f).carrier ↔ ∃ s ∈ upper, ofUV (f s).1 (f s).2 s.1 s.2 = p := by
  simp only [Surface.carrier, graphSurface, mem_iUnion, mem_image]
  constructor
  · rintro ⟨n, s, hs, h⟩
    by_cases hn : n = 0
    · exact ⟨s, by simpa [hn] using hs, h⟩
    · simp [hn] at hs
  · rintro ⟨s, hs, h⟩
    exact ⟨0, s, by simpa using hs, h⟩

theorem carrier_eq {e : ℝ → ℝ × ℝ} {f : Plane → ℝ × ℝ} {K : ℝ} {S : Surface} (hp : PatchEq)
    (hK : K ≤ 1 / 100) (he : EdgeOK K e) (hf : SmallSol K e f) (hb : ∀ s ∈ upper, ‖f s‖ ≤ K)
    (hS : IsCandidate (edgeOf e) S) : S.carrier = (graphSurface f).carrier := by
  obtain ⟨σ, hσ, hσe, R, ⟨O, hO, hR⟩, htr, htrc, hcar0⟩ := hS.homologous
  have h : Side (edgeOf e) σ R O := ⟨hσ, hσe, hO, hR, htr, htrc⟩
  have hcar : S.carrier = {q | q ∈ cl σ R ∧ 0 < q 3} := by
    rw [hcar0]; ext q
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a.le, b, c⟩, a⟩, fun ⟨⟨_, b, c⟩, a⟩ => ⟨a, b, c⟩⟩
  have hin := fun {p} (hpm : p ∈ S.carrier) =>
    in_graph hp hS.surface hS.extremal h hcar he hf hb hK hpm
  obtain ⟨X, hX⟩ : ∃ X : Plane → ℝ, X = fun s => (VV e f s - UU e f s) / 2 := ⟨_, rfl⟩
  have hXc : Continuous X := by
    rw [hX]; exact ((VV_cont he hf).sub (UU_cont he hf)).div_const 2
  have hX1 : ∀ s ∈ upper, X s = (fv f s - fu f s) / 2 := fun s hs => by
    rw [hX]; simp only [UU_of_pos (e := e) (f := f) hs, VV_of_pos (e := e) (f := f) hs]
  have hX0 : ∀ y, X (y, 0) = (edgeOf e).X y := fun y => by
    rw [hX]; simp only [UU_zero, VV_zero, edgeOf]
  have hsp : ∀ (t : ℝ) (q : Space), sp ![t, q 0, q 1, q 2] = q := fun t q => by
    ext i; fin_cases i <;> simp [sp, pt]
  have hR0 : closure R ⊆ {p | 0 ≤ p 2} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    rw [hR]; exact inter_subset_right
  -- the relative boundary of `R` lies in the graph
  have hbd : ∀ q ∈ closure R \ R, q 0 = X (q 1, q 2) := fun q hq => by
    have h2 : 0 ≤ q 2 := hR0 hq.1
    rcases h2.lt_or_eq with h3 | h3
    · have h4 : (![σ q, q 0, q 1, q 2] : Bulk) ∈ S.carrier := by
        rw [hcar]
        exact ⟨⟨by simpa using h2, by rw [hsp]; exact hq, by rw [hsp]; rfl⟩, by simpa using h3⟩
      obtain ⟨h5, h6⟩ := hin h4
      simp at h5 h6
      rw [hX1 _ (show (q 1, q 2) ∈ upper from h3)]; linarith
    · have h4 : q = pt (q 0) (q 1) 0 := by ext i; fin_cases i <;> simp [pt, h3]
      have h5 := hq.1; have h6 := hq.2
      rw [h4, htrc] at h5; rw [h4, htr] at h6
      rw [← h3, hX0]; exact le_antisymm h5 (not_lt.1 h6)
  have side : ∀ c : ℝ, c * c = 1 → (sideSet X c ⊆ R ∨ ∀ q ∈ sideSet X c, q ∉ closure R) :=
    fun c hc => in_or_out hO hR (sideSet_conn hXc hc) (fun q hq => hq.1) fun q hq hq' => by
      have h1 := hq.2; rw [hbd q hq'] at h1; simp at h1
  have left : sideSet X 1 ⊆ R := by
    refine (side 1 (by norm_num)).resolve_right fun hc => ?_
    refine hc (pt (X (0, 0) - 1) 0 0) ⟨by simp [pt], by simp [pt]⟩ ?_
    rw [htrc, hX0]; linarith
  have right : ∀ q ∈ sideSet X (-1), q ∉ closure R := by
    refine (side (-1) (by norm_num)).resolve_left fun hc => ?_
    have h1 := hc (show pt (X (0, 0) + 1) 0 0 ∈ sideSet X (-1) from ⟨by simp [pt], by simp [pt]⟩)
    rw [htr, hX0] at h1; linarith
  apply Subset.antisymm
  · intro p hpm
    obtain ⟨h1, h2⟩ := hin hpm
    have h3 : 0 < p 3 := by rw [hcar] at hpm; exact hpm.2
    refine mem_graph_carrier.2 ⟨(p 2, p 3), h3, ?_⟩
    have h1' : (f (p 2, p 3)).1 = p 0 - p 1 := h1.symm
    have h2' : (f (p 2, p 3)).2 = p 0 + p 1 := h2.symm
    rw [h1', h2']
    ext i; fin_cases i <;> simp [ofUV]
  · intro p hpg
    obtain ⟨s, hs, rfl⟩ := mem_graph_carrier.1 hpg
    have hs0 : 0 < s.2 := hs
    have hlim : ∀ c : ℝ, Tendsto (fun n : ℝ => pt (X s - c * n) s.1 s.2) (𝓝[>] 0)
        (𝓝 (pt (X s) s.1 s.2)) := fun c => by
      have h1 : Continuous fun n : ℝ => pt (X s - c * n) s.1 s.2 :=
        continuous_pt.comp (f := fun n : ℝ => (X s - c * n, s.1, s.2)) (by fun_prop)
      have h2 := h1.tendsto 0
      simp only [mul_zero, sub_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hmem : ∀ c : ℝ, c * c = 1 → ∀ᶠ n in 𝓝[>] (0:ℝ), pt (X s - c * n) s.1 s.2 ∈ sideSet X c :=
      fun c hc => by
        filter_upwards [self_mem_nhdsWithin] with n hn
        have hn : 0 < n := hn
        refine ⟨by simpa [pt] using hs0.le, ?_⟩
        have : c * (c * n) = n := by linear_combination n * hc
        simpa [pt, this] using hn
    have hq1 : pt (X s) s.1 s.2 ∈ closure R := mem_closure_of_tendsto (hlim 1)
      ((hmem 1 (by norm_num)).mono fun n hn => left hn)
    have hq2 : pt (X s) s.1 s.2 ∉ R := fun hc => by
      have hc' : pt (X s) s.1 s.2 ∈ O := by rw [hR] at hc; exact hc.1
      obtain ⟨n, h1, h2⟩ := (((hlim (-1)).eventually (hO.mem_nhds hc')).and
        (hmem (-1) (by norm_num))).exists
      exact right _ h2 (subset_closure (by rw [hR]; exact ⟨h1, h2.1⟩))
    set q := pt (X s) s.1 s.2 with hq
    have h4 : (![σ q, q 0, q 1, q 2] : Bulk) ∈ S.carrier := by
      rw [hcar]
      exact ⟨⟨by simpa [hq, pt] using hs0.le, by rw [hsp]; exact ⟨hq1, hq2⟩, by rw [hsp]; rfl⟩,
        by simpa [hq, pt] using hs0⟩
    obtain ⟨h5, h6⟩ := hin h4
    simp [hq, pt] at h5 h6
    have h5' : (f s).1 = σ q - X s := h5.symm
    have h6' : (f s).2 = σ q + X s := h6.symm
    convert h4 using 1
    rw [h5', h6']
    ext i; fin_cases i <;> simp [ofUV, hq, pt]

end Rival

/-- **Piece D**: every candidate has the same points as the small graph. -/
theorem pieceD (hb : PieceBdd) (hp : PatchEq) : PieceD := by
  obtain ⟨K₁, hK₁, h1⟩ := hb
  refine ⟨min K₁ (1 / 100), by positivity, fun K hK e f he hf S hS => ?_⟩
  exact Rival.carrier_eq hp (hK.trans (min_le_right _ _)) he hf
    (h1 K (hK.trans (min_le_left _ _)) e f he hf) hS

end CleanHRT
