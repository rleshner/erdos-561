module

public import Erdos561.Core.MatchingCore

@[expose] public section

/-!
# Universal $(p + q - 2)$-Step Degree-$D$ Lovász Bound (ALL $s, t \ge 1$)

This module proves the universal multi-obstruction Lovász edge lower bound for ALL `s, t ≥ 1`:

1. **`multi_lovasz_no_coloring_of_deleteVerts`**:
   If `G` arrows `(starForest s n, starForest t m)` with `p = #{i | n i = n 0}` and
   `q = #{j | m j = m 0}` (`2 ≤ n 0`, `2 ≤ m 0`), then for EVERY vertex set `U` of size
   `U.card ≤ p + q - 2`, deleting all edges incident to `U` leaves a graph with NO
   `(n 0 - 1, m 0 - 1)`-edge-coloring.

2. **`multi_lovasz_edge_lower_bound`**:
   If `Δ(G) ≤ D = n 0 + m 0 - 2` and `Arrows G (starForest s n) (starForest t m)`, then
   iterated degree-`D` vertex deletion (`p + q - 2` steps) followed by Lovász's bound gives:
   $$2(p + q - 2) D + D(D + 1) \le 2 e(G).$$
-/

namespace Erdos561

open SimpleGraph Finset

section MultiLovasz

/-- Delete all edges incident to any vertex in `U : Finset (Fin N)`. -/
def deleteVertsEdges {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ u ∉ U ∧ v ∉ U
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

lemma deleteVertsEdges_le {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    deleteVertsEdges G U ≤ G := fun _ _ h => h.1

lemma deleteVertsEdges_insert {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) (v : Fin N) :
    deleteVertsEdges G (insert v U) = deleteVertexEdges (deleteVertsEdges G U) v := by
  ext x y; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]; tauto

lemma deleteVertsEdges_insert_left {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) (U : Finset (Fin N)) :
    deleteVertsEdges G (insert v U) = deleteVertsEdges (deleteVertexEdges G v) U := by
  ext x y; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]; tauto

lemma deleteVertsEdges_empty {N : ℕ} (G : SimpleGraph (Fin N)) :
    deleteVertsEdges G ∅ = G := by
  ext x y; simp [deleteVertsEdges]

lemma deleteVertsEdges_degree_le {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (U : Finset (Fin N)) [DecidableRel (deleteVertsEdges G U).Adj] (x : Fin N) :
    (deleteVertsEdges G U).degree x ≤ G.degree x :=
  Finset.card_le_card (fun y hy => by rw [mem_neighborFinset] at hy ⊢; exact (deleteVertsEdges_le G U) hy)

/-- Helper: if `F = F₀ ⊔ Inc(U)` with `Δ(F₀) ≤ d - 1` and `F` contains `starForest s seq` where
`p` stars have size `d`, then `p ≤ U.card`. -/
lemma top_stars_le_cover_card {N s d : ℕ} (F₀ F : SimpleGraph (Fin N)) [DecidableRel F₀.Adj]
    (U : Finset (Fin N)) (seq : Fin s → ℕ)
    (hF₀_deg : ∀ v : Fin N, F₀.degree v ≤ d - 1)
    (hd : 1 ≤ d)
    (hF_sub : ∀ x y : Fin N, F.Adj x y → F₀.Adj x y ∨ x ∈ U ∨ y ∈ U)
    (hcont : (starForest s seq).IsContained F) :
    (Finset.univ.filter (fun i : Fin s => seq i = d)).card ≤ U.card := by
  classical
  obtain ⟨c⟩ := hcont
  let Top := Finset.univ.filter (fun i : Fin s => seq i = d)
  have hex_u : ∀ i : {i : Fin s // i ∈ Top}, ∃ k : Fin (seq i.1 + 1), c ⟨i.1, k⟩ ∈ U := by
    rintro ⟨i, hi⟩
    have hdi : seq i = d := (Finset.mem_filter.mp hi).2
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset (Fin (seq i))).image (fun l => c ⟨i, l.succ⟩) ⊆ F₀.neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      have hadjF : F.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := c.toHom.map_rel (starForest_adj_center_leaf i l)
      rcases hF_sub _ _ hadjF with h0 | hu0 | hul
      · exact h0
      · exact absurd hu0 (hno 0)
      · exact absurd hul (hno l.succ)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hcard
    · simp only [Finset.card_univ, Fintype.card_fin, F₀.card_neighborFinset_eq_degree] at hcard
      have := hF₀_deg (c ⟨i, 0⟩); omega
    · intro l₁ l₂ h; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  choose f hfU using hex_u
  let g : {i : Fin s // i ∈ Top} → Fin N := fun i => c ⟨i.1, f i⟩
  have hg_inj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
  calc Top.card = Fintype.card {i : Fin s // i ∈ Top} := (Fintype.card_coe _).symm
    _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
    _ ≤ U.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfU i)

/-- **Universal `(p + q - 2)`-Vertex-Deletion Non-Colorability Lemma (ALL `s, t ≥ 1`)**:
Deleting ANY `≤ p + q - 2` vertices from a graph arrowing `(starForest s n, starForest t m)`
preserves `¬ HasABColoring _ (n 0 - 1) (m 0 - 1)`. -/
theorem multi_lovasz_no_coloring_of_deleteVerts {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn0 : 2 ≤ n ⟨0, hs⟩) (hm0 : 2 ≤ m ⟨0, ht⟩)
    (hArr : Arrows G (starForest s n) (starForest t m))
    (U : Finset (Fin N))
    (hU : U.card ≤ (Finset.univ.filter (fun i : Fin s => n i = n ⟨0, hs⟩)).card +
      (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card - 2) :
    ¬ HasABColoring (deleteVertsEdges G U) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1) := by
  classical
  let p := (Finset.univ.filter (fun i : Fin s => n i = n ⟨0, hs⟩)).card
  let q := (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨⟨0, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hq1 : 1 ≤ q := Finset.card_pos.mpr ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rintro ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩
  let r_sz : ℕ := min U.card (p - 1)
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (show r_sz ≤ U.card from min_le_left _ _)
  let U_B : Finset (Fin N) := U \ U_R
  have hUB_card : U_B.card ≤ q - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hUR_sub
    have h2 : r_sz ≤ p - 1 := min_le_right _ _
    change U_B.card + U_R.card = U.card at h1
    change U.card ≤ p + q - 2 at hU
    omega
  let IncR : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ (x ∈ U_R ∨ y ∈ U_R)
      symm := ⟨fun _ _ ⟨h, hv⟩ => ⟨h.symm, hv.symm⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ => G.loopless.irrefl x h⟩ }
  let R : SimpleGraph (Fin N) := R₀ ⊔ IncR
  have hRle : R ≤ G := sup_le (le_trans hR₀le (deleteVertsEdges_le G U)) (fun _ _ h => h.1)
  rcases hArr R hRle with hred | hblue
  · have hle := top_stars_le_cover_card R₀ R U_R n hR₀deg (by omega) (fun x y hxy => by
      rcases hxy with h0 | h1
      · exact Or.inl h0
      · exact Or.inr h1.2) hred
    have : r_sz ≤ p - 1 := min_le_right _ _
    change p ≤ U_R.card at hle; omega
  · have hle := top_stars_le_cover_card (deleteVertsEdges G U \ R₀) (G \ R) U_B m hB₀deg (by omega)
      (fun x y ⟨hG, hnotR⟩ => by
        by_cases hxU : x ∈ U
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxU, fun hUR => hnotR (Or.inr ⟨hG, Or.inl hUR⟩)⟩))
        · by_cases hyU : y ∈ U
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hyU, fun hUR => hnotR (Or.inr ⟨hG, Or.inr hUR⟩)⟩))
          · exact Or.inl ⟨⟨hG, hxU, hyU⟩, fun hR₀ => hnotR (Or.inl hR₀)⟩) hblue
    change q ≤ U_B.card at hle; omega

/-- Helper: `r` iterated degree-`D` vertex deletions when every `U` with `|U| ≤ r` preserves
`¬ HasABColoring (deleteVertsEdges G U) α β`. -/
lemma exists_deleteVerts_step_edges {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β r : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hnoCol : ∀ U : Finset (Fin N), U.card ≤ r → ¬ HasABColoring (deleteVertsEdges G U) α β) :
    ∃ U : Finset (Fin N), U.card = r ∧
      (deleteVertsEdges G U).edgeSet.ncard + r * (α + β) = G.edgeSet.ncard := by
  classical
  induction r with
  | zero =>
    refine ⟨∅, Finset.card_empty, ?_⟩
    rw [deleteVertsEdges_empty, zero_mul, add_zero]
  | succ r ih =>
    obtain ⟨U, hUcard, hUedges⟩ := ih (fun U hU => hnoCol U (by omega))
    let GU := deleteVertsEdges G U
    have hGU_noCol : ¬ HasABColoring GU α β := hnoCol U (by omega)
    have hGU_deg : ∀ v : Fin N, GU.degree v ≤ α + β := fun v => le_trans (deleteVertsEdges_degree_le G U v) (hdeg v)
    have hexD : ∃ v : Fin N, GU.degree v = α + β := by
      by_contra hall; push Not at hall
      exact hGU_noCol (hasABColoring_of_deg_lt GU α β hα hβ (fun v => by have := hGU_deg v; have := hall v; omega))
    obtain ⟨v, hvD⟩ := hexD
    have hv_notU : v ∉ U := by
      intro hvU
      have h0 : GU.degree v = 0 := by
        rw [← GU.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact ((mem_neighborFinset _ _ _).mp hw).2.1 hvU
      omega
    refine ⟨insert v U, by rw [Finset.card_insert_of_notMem hv_notU, hUcard], ?_⟩
    rw [deleteVertsEdges_insert]
    have hdel := edgeSet_ncard_eq_degree_add_deleteVertexEdges GU v
    change (deleteVertsEdges G U).edgeSet.ncard = GU.degree v + (deleteVertexEdges (deleteVertsEdges G U) v).edgeSet.ncard at hdel
    have hmul : (r + 1) * (α + β) = r * (α + β) + (α + β) := by ring
    omega

/-- **Universal `(p + q - 2)`-Step Degree-`D` Lovász Edge Lower Bound (ALL `s, t ≥ 1`)**:
For ANY `G` with `Δ(G) ≤ D = n 0 + m 0 - 2` arrowing `(starForest s n, starForest t m)` (`n 0, m 0 ≥ 2`),
letting `p = #{i | n i = n 0}` and `q = #{j | m j = m 0}`:
$$2 e(G) \ge 2(p + q - 2) D + D(D + 1).$$ -/
theorem multi_lovasz_edge_lower_bound {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn0 : 2 ≤ n ⟨0, hs⟩) (hm0 : 2 ≤ m ⟨0, ht⟩)
    (hdeg : ∀ v : Fin N, G.degree v ≤ n ⟨0, hs⟩ + m ⟨0, ht⟩ - 2)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    let D := n ⟨0, hs⟩ + m ⟨0, ht⟩ - 2
    let p := (Finset.univ.filter (fun i : Fin s => n i = n ⟨0, hs⟩)).card
    let q := (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card
    2 * (p + q - 2) * D + D * (D + 1) ≤ 2 * G.edgeSet.ncard := by
  classical
  intro D p q
  have hD_eq : (n ⟨0, hs⟩ - 1) + (m ⟨0, ht⟩ - 1) = D := by omega
  obtain ⟨U, hUcard, hUedges⟩ := exists_deleteVerts_step_edges G (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1) (p + q - 2)
    (by omega) (by omega) (fun v => by have := hdeg v; omega)
    (fun U hU => multi_lovasz_no_coloring_of_deleteVerts hs ht G n m hn0 hm0 hArr U hU)
  have hnoCol := multi_lovasz_no_coloring_of_deleteVerts hs ht G n m hn0 hm0 hArr U (le_of_eq hUcard)
  have hGU_deg : ∀ v : Fin N, (deleteVertsEdges G U).degree v ≤ (n ⟨0, hs⟩ - 1) + (m ⟨0, ht⟩ - 1) :=
    fun v => le_trans (deleteVertsEdges_degree_le G U v) (by have := hdeg v; omega)
  have hlov := edge_count_ge_of_not_hasABColoring lovasz_ab_factor_criterion
    (deleteVertsEdges G U) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1) (by omega) (by omega) hGU_deg hnoCol
  rw [hD_eq] at hlov hUedges
  have h2mul : 2 * (p + q - 2) * D = 2 * ((p + q - 2) * D) := by ring
  omega

end MultiLovasz

end Erdos561
