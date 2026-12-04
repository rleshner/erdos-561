module

public import Erdos561.Core.GallaiEdmonds
public import Erdos561.Core.CompSubgraph

@[expose] public section

/-!
# Universal Matching-Number Theorem ($\nu(G) \ge s + t - 1$) & General Matching-Drop

This module proves Pillar 1 of the general $s \times t$ program for Erdős Problem #561:

1. **`matchingNum_ge_of_arrows`**:
   For ALL `s, t ≥ 1` and ALL positive `n : Fin s → ℕ`, `m : Fin t → ℕ`, if
   $$\forall k' \in [1, s - 1], \quad k' + t - 1 + \left\lfloor \frac{k' + t - 1}{k' + 1} \right\rfloor \le \sum_{j=0}^{t-1} m_j,$$
   then ANY graph `G` with `Arrows G (starForest s n) (starForest t m)` satisfies
   `s + t - 1 ≤ matchingNum G` (with NO degree or edge-count assumptions).
   In particular, for all balanced pairs `t ≤ s + 1` (including `3 × 3`, `3 × 4`, `4 × 4`,
   `4 × 5`, `5 × 5`, ...), the threshold is simply `s + t - 1 ≤ ∑ j, m j`!

2. **`arrows_deleteMatching_drop_general`**:
   Deleting any `k`-matching from `G` drops `e(G)` by `k` and preserves arrowing with the first
   `s' ≤ s` left stars reduced by 1 (generalizing `arrows_deleteMatching_drop_left` to ALL `s, t`).
-/

namespace Erdos561

open SimpleGraph Finset

section UniversalMatching

/-- Any graph containing `starForest s n` (with all `n i ≥ 1`) has matching number `≥ s`. -/
lemma le_matchingNum_of_isContained_starForest {N s : ℕ} {R : SimpleGraph (Fin N)}
    {n : Fin s → ℕ} (hn1 : ∀ i, 1 ≤ n i) (h : (starForest s n).IsContained R) :
    s ≤ matchingNum R := by
  exact le_matchingNum_of_hasMatchingOfSize (exists_matching_of_isContained_starForest hn1 h)

/-- Matching number of a subgraph `R ≤ G` whose edges are either incident to `U` or lie inside
a component `C ∈ S` of `G - A` is at most `U.card + ∑ C ∈ S, C.supp.ncard / 2`. -/
lemma matchingNum_cover_union_comp_le {N : ℕ} (G R : SimpleGraph (Fin N))
    (A U : Finset (Fin N))
    (S : Finset ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe.ConnectedComponent)
    (hRle : R ≤ G)
    (hR_supp : ∀ u v : Fin N, R.Adj u v →
      u ∈ U ∨ v ∈ U ∨
      ∃ (hu : u ∉ A) (_hv : v ∉ A),
        ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe.connectedComponentMk
          ⟨u, ⟨Set.mem_univ _, hu⟩⟩ ∈ S) :
    matchingNum R ≤ U.card + ∑ C ∈ S, C.supp.ncard / 2 := by
  classical
  obtain ⟨M, hMR, deg, card⟩ := hasMatchingOfSize_matchingNum R
  rw [← card]
  exact matching_card_le_cover_add_components G M (hMR.trans hRle) deg A U S
    (fun u v edge => hR_supp u v (hMR edge))

/-- If `S` is a vertex cover of `R`, then `matchingNum R ≤ S.card`. -/
lemma matchingNum_le_card_of_vertexCover {N : ℕ} (R : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (hcov : ∀ u v : Fin N, R.Adj u v → u ∈ S ∨ v ∈ S) :
    matchingNum R ≤ S.card := by
  have h := matchingNum_cover_union_comp_le R R S S ∅ le_rfl (fun u v huv => (hcov u v huv).elim Or.inl (fun hv => Or.inr (Or.inl hv)))
  simpa using h

open Classical in
/-- Matching number of a subgraph `B ≤ G` avoiding `A₁ ⊆ A` is at most `(A \ A₁).card + ∑ C : G_A.ConnectedComponent, C.supp.ncard / 2`. -/
lemma matchingNum_sdiff_cover_le {N : ℕ} (G B : SimpleGraph (Fin N))
    (A A₁ : Finset (Fin N)) (hBle : B ≤ G)
    (havoid : ∀ u v : Fin N, B.Adj u v → u ∉ A₁ ∧ v ∉ A₁) :
    matchingNum B ≤ (A \ A₁).card +
      ∑ C : ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe.ConnectedComponent, C.supp.ncard / 2 := by
  refine matchingNum_cover_union_comp_le G B A (A \ A₁) Finset.univ hBle (fun u v huv => ?_)
  by_cases hu : u ∈ A
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨hu, (havoid u v huv).1⟩)
  · by_cases hv : v ∈ A
    · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hv, (havoid u v huv).2⟩))
    · exact Or.inr (Or.inr ⟨hu, hv, Finset.mem_univ _⟩)

open Classical in
/-- Color edges incident to `U` and edges inside the selected components of `G - A` red.
The matching capacity of one color must accommodate its entire target forest. -/
lemma arrows_component_split {N s t : ℕ} {G : SimpleGraph (Fin N)} {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hm : ∀ j, 1 ≤ m j) (arrow : Arrows G (starForest s n) (starForest t m))
    (A U : Finset (Fin N)) (S : Finset ((⊤ : G.Subgraph).deleteVerts (A : Set _)).coe.ConnectedComponent) :
    s ≤ U.card + ∑ C ∈ S, C.supp.ncard / 2 ∨
    t ≤ (A \ U).card + ∑ C ∈ Finset.univ \ S, C.supp.ncard / 2 := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts (A : Set _)).coe
  let selected (v : Fin N) := ∃ hv : v ∉ A, H.connectedComponentMk ⟨v, ⟨trivial, hv⟩⟩ ∈ S
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧ (u ∈ U ∨ v ∈ U ∨ selected u ∧ selected v)
      symm := ⟨by
        rintro u v ⟨edge, hu | hv | hs⟩
        · exact ⟨edge.symm, Or.inr (Or.inl hu)⟩
        · exact ⟨edge.symm, Or.inl hv⟩
        · exact ⟨edge.symm, Or.inr (Or.inr hs.symm)⟩⟩
      loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  have sub : R ≤ G := fun _ _ h => h.1
  rcases arrow R sub with red | blue
  · left
    apply (le_matchingNum_of_isContained_starForest hn red).trans
    apply matchingNum_cover_union_comp_le G R A U S sub
    rintro u v ⟨_, hu | hv | ⟨⟨hu, hS⟩, ⟨hv, _⟩⟩⟩
    · exact Or.inl hu
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr ⟨hu, hv, hS⟩)
  · right
    apply (le_matchingNum_of_isContained_starForest hm blue).trans
    apply matchingNum_cover_union_comp_le G (G \ R) A (A \ U) (Finset.univ \ S) sdiff_le
    intro u v edge
    by_cases hu : u ∈ A
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hu, fun h => edge.2 ⟨edge.1, Or.inl h⟩⟩)
    by_cases hv : v ∈ A
    · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hv, fun h => edge.2 ⟨edge.1, Or.inr (Or.inl h)⟩⟩))
    have adj : H.Adj ⟨u, ⟨trivial, hu⟩⟩ ⟨v, ⟨trivial, hv⟩⟩ := ⟨⟨trivial, hu⟩, ⟨trivial, hv⟩, edge.1⟩
    refine Or.inr (Or.inr ⟨hu, hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩⟩)
    exact edge.2 ⟨edge.1, Or.inr (Or.inr ⟨⟨hu, h⟩, ⟨hv, (ConnectedComponent.eq.mpr adj.reachable) ▸ h⟩⟩)⟩

/-- **Universal Matching-Number Theorem (Pillar 1 — ALL `s, t ≥ 1`)**:
For ANY `s, t ≥ 1`, ANY positive `n : Fin s → ℕ`, `m : Fin t → ℕ`, and ANY graph `G`:
if `Arrows G (starForest s n) (starForest t m)` and
$$\forall k' \in [1, s - 1],\quad k' + t - 1 + \left\lfloor \frac{k' + t - 1}{k' + 1} \right\rfloor \le \sum_{j=0}^{t-1} m_j,$$
then `s + t - 1 ≤ matchingNum G`. -/
theorem matchingNum_ge_of_arrows {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hsum : ∀ k' : ℕ, 1 ≤ k' → k' ≤ s - 1 → k' + t - 1 + (k' + t - 1) / (k' + 1) ≤ ∑ j : Fin t, m j)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    s + t - 1 ≤ matchingNum G := by
  classical
  by_contra hlt; push Not at hlt
  have hnu_le : matchingNum G ≤ s + t - 2 := by omega
  obtain ⟨A, hA⟩ := exists_tutte_berge_barrier G
  have htb := tutte_berge_component_sum G A hA
  let G_A := ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe
  -- Case 1: `s - 1 ≤ A.card`
  by_cases hA_big : s - 1 ≤ A.card
  · obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq hA_big
    have split := arrows_component_split hn1 hm1 hArr A A₁ ∅
    simp only [Finset.sum_empty, Nat.add_zero, Finset.sdiff_empty] at split
    change s ≤ A₁.card ∨ t ≤ (A \ A₁).card + ∑ C : G_A.ConnectedComponent, C.supp.ncard / 2 at split
    have count := Finset.card_sdiff_add_card_eq_card hA₁_sub
    change (∑ C : G_A.ConnectedComponent, C.supp.ncard / 2) + A.card = matchingNum G at htb
    omega
  -- Case 2: `A.card ≤ s - 2`
  push Not at hA_big
  let k : ℕ := s - 1 - A.card
  have hk_pos : 1 ≤ k := by omega
  let w : G_A.ConnectedComponent → ℕ := fun C => C.supp.ncard / 2
  let Cand : Finset (Finset G_A.ConnectedComponent) :=
    (Finset.univ : Finset G_A.ConnectedComponent).powerset.filter (fun S => ∑ C ∈ S, w C ≤ k)
  have hCand_ne : Cand.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image Cand (fun S => ∑ C ∈ S, w C) hCand_ne
  have hSw_le : ∑ C ∈ S, w C ≤ k := (Finset.mem_filter.mp hS_mem).2
  let k' : ℕ := k - ∑ C ∈ S, w C
  have hsum_split : (∑ C ∈ Finset.univ \ S, w C) + (∑ C ∈ S, w C) = ∑ C : G_A.ConnectedComponent, w C :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have outside : t ≤ ∑ C ∈ Finset.univ \ S, w C := by
    have split := arrows_component_split hn1 hm1 hArr A A S
    simp only [Finset.sdiff_self, Finset.card_empty, zero_add] at split
    change s ≤ A.card + ∑ C ∈ S, w C ∨ t ≤ ∑ C ∈ Finset.univ \ S, w C at split
    omega
  change (∑ C : G_A.ConnectedComponent, w C) + A.card = matchingNum G at htb
  have hk'_pos : 1 ≤ k' := by omega
  have hk'_le : k' ≤ s - 1 := by omega
  let Rem : Finset G_A.ConnectedComponent := (Finset.univ \ S).filter (fun C => 1 ≤ w C)
  have hRem_ge : ∀ C ∈ Rem, k' + 1 ≤ w C := by
    intro C hC
    have hC_notS : C ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hC).1).2
    by_contra hlt'; push Not at hlt'
    have hins_mem : insert C S ∈ Cand := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      rw [Finset.sum_insert hC_notS]; omega
    have hmax := hS_max (insert C S) hins_mem
    rw [Finset.sum_insert hC_notS] at hmax
    have h1 := (Finset.mem_filter.mp hC).2
    omega
  have hRem_sum : ∑ C ∈ Rem, w C ≤ k' + t - 1 := by
    have h1 : ∑ C ∈ Rem, w C ≤ ∑ C ∈ Finset.univ \ S, w C :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    change (∑ C : G_A.ConnectedComponent, w C) + A.card = matchingNum G at htb
    omega
  have hRem_card : Rem.card ≤ (k' + t - 1) / (k' + 1) := by
    have hmul : Rem.card * (k' + 1) ≤ ∑ C ∈ Rem, w C := by
      calc Rem.card * (k' + 1) = ∑ _C ∈ Rem, (k' + 1) := by simp
        _ ≤ ∑ C ∈ Rem, w C := Finset.sum_le_sum hRem_ge
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (le_trans hmul hRem_sum)
  let V_rem : Finset (Fin N) := Rem.biUnion (fun C => C.supp.toFinset.image Subtype.val)
  have hVrem_card : V_rem.card ≤ 2 * (k' + t - 1) + Rem.card := by
    have h1 : V_rem.card ≤ ∑ C ∈ Rem, (C.supp.toFinset.image Subtype.val).card := Finset.card_biUnion_le
    have h2 : ∑ C ∈ Rem, (C.supp.toFinset.image Subtype.val).card ≤ ∑ C ∈ Rem, (2 * w C + 1) := by
      refine Finset.sum_le_sum (fun C _ => ?_)
      have h3 := Finset.card_image_le (f := Subtype.val) (s := C.supp.toFinset)
      rw [← Set.ncard_eq_toFinset_card'] at h3
      dsimp only [w]; omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one] at h2
    omega
  let u_sz : ℕ := min k' V_rem.card
  obtain ⟨U_peel, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq (show u_sz ≤ V_rem.card from min_le_right _ _)
  let U : Finset (Fin N) := A ∪ U_peel
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧ (u ∈ U ∨ v ∈ U ∨
        ∃ (hu : u ∉ A), G_A.connectedComponentMk ⟨u, ⟨Set.mem_univ _, hu⟩⟩ ∈ S)
      symm := ⟨fun u v ⟨h, hcond⟩ => ⟨h.symm, by
        rcases hcond with hu | hv | ⟨hu, hS⟩
        · exact Or.inr (Or.inl hu)
        · exact Or.inl hv
        · by_cases hv : v ∈ A
          · exact Or.inl (Finset.mem_union_left _ hv)
          · right; right; refine ⟨hv, ?_⟩
            have hGA : G_A.Adj ⟨u, ⟨Set.mem_univ _, hu⟩⟩ ⟨v, ⟨Set.mem_univ _, hv⟩⟩ := ⟨by simp [hu], by simp [hv], h⟩
            rwa [ConnectedComponent.eq.mpr hGA.reachable.symm]⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · have h1 := le_matchingNum_of_isContained_starForest hn1 hred
    have h2 := matchingNum_cover_union_comp_le G R A U S hRle (fun u v h => by
      rcases h.2 with hu | hv | ⟨hu, hS⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl hv)
      · by_cases hv : v ∈ A
        · exact Or.inr (Or.inl (Finset.mem_union_left _ hv))
        · exact Or.inr (Or.inr ⟨hu, hv, hS⟩))
    have hU_le : U.card ≤ A.card + k' := by
      have h1 := Finset.card_union_le A U_peel
      have h2' : u_sz ≤ k' := min_le_left _ _
      change U.card ≤ A.card + U_peel.card at h1; omega
    change matchingNum R ≤ U.card + ∑ C ∈ S, w C at h2
    change s ≤ matchingNum R at h1
    omega
  · have h1 := starForest_noniso_card_le hm1 hblue
    have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (G \ R).degree v) ⊆ V_rem \ U_peel := by
      intro v hv
      have hpos := (Finset.mem_filter.mp hv).2
      rw [← (G \ R).card_neighborFinset_eq_degree] at hpos
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      have hadj := (mem_neighborFinset _ _ _).mp hz
      have hv_notU : v ∉ U := fun h => hadj.2 ⟨hadj.1, Or.inl h⟩
      have hz_notU : z ∉ U := fun h => hadj.2 ⟨hadj.1, Or.inr (Or.inl h)⟩
      have hv_notA : v ∉ A := fun h => hv_notU (Finset.mem_union_left _ h)
      have hz_notA : z ∉ A := fun h => hz_notU (Finset.mem_union_left _ h)
      have hv_notP : v ∉ U_peel := fun h => hv_notU (Finset.mem_union_right _ h)
      let vV : ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).verts := ⟨v, ⟨Set.mem_univ _, hv_notA⟩⟩
      let zV : ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).verts := ⟨z, ⟨Set.mem_univ _, hz_notA⟩⟩
      let Cv := G_A.connectedComponentMk vV
      have hCv_notS : Cv ∉ S := fun hS => hadj.2 ⟨hadj.1, Or.inr (Or.inr ⟨hv_notA, hS⟩)⟩
      have hGA_vz : G_A.Adj vV zV := ⟨vV.2, zV.2, hadj.1⟩
      have hCv_ge2 : 2 ≤ Cv.supp.ncard := by
        have hpair : ({vV, zV} : Finset ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).verts) ⊆ Cv.supp.toFinset := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
          rcases hx with rfl | rfl
          · rfl
          · exact ConnectedComponent.eq.mpr hGA_vz.reachable.symm
        have hne : vV ≠ zV := fun h => G.ne_of_adj hadj.1 (congrArg Subtype.val h)
        have hle := Finset.card_le_card hpair
        rw [Finset.card_pair hne, ← Set.ncard_eq_toFinset_card'] at hle; exact hle
      have hCv_in_Rem : Cv ∈ Rem :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hCv_notS⟩, by dsimp only [w]; omega⟩
      have hv_in_Vrem : v ∈ V_rem := Finset.mem_biUnion.mpr ⟨Cv, hCv_in_Rem,
        Finset.mem_image.mpr ⟨vV, Set.mem_toFinset.mpr (by rw [ConnectedComponent.mem_supp_iff]), rfl⟩⟩
      exact Finset.mem_sdiff.mpr ⟨hv_in_Vrem, hv_notP⟩
    have hle := Finset.card_le_card hsub
    have hdiff := Finset.card_sdiff_add_card_eq_card hU_sub
    have hsum_m : ∑ j : Fin t, (m j + 1) = (∑ j : Fin t, m j) + t := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hthresh := hsum k' hk'_pos hk'_le
    omega

/-- Symmetric version of `matchingNum_ge_of_arrows` (threshold on left sum `∑ i, n i`). -/
theorem matchingNum_ge_of_arrows_symm {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hsum : ∀ k' : ℕ, 1 ≤ k' → k' ≤ t - 1 → k' + s - 1 + (k' + s - 1) / (k' + 1) ≤ ∑ i : Fin s, n i)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    s + t - 1 ≤ matchingNum G := by
  have h := matchingNum_ge_of_arrows ht hs G m n hm1 hn1 hsum (arrows_symm hArr)
  omega

/-- Balanced corollary: whenever `t ≤ s + 1` and `s + t - 1 ≤ ∑ j, m j`, `s + t - 1 ≤ matchingNum G`. -/
theorem matchingNum_ge_of_arrows_balanced {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hbal : t ≤ s + 1)
    (G : SimpleGraph (Fin N)) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hsum : s + t - 1 ≤ ∑ j : Fin t, m j)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    s + t - 1 ≤ matchingNum G := by
  refine matchingNum_ge_of_arrows hs ht G n m hn1 hm1 (fun k' hk'1 hk'le => ?_) hArr
  have hdiv : (k' + t - 1) / (k' + 1) ≤ s - k' := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hge : t - 1 ≤ (k' + 1) * (s - k') := by
      by_cases hlast : k' = s - 1
      · subst hlast
        have hs1 : s - (s - 1) = 1 := by omega
        have hs2 : s - 1 + 1 = s := by omega
        rw [hs1, hs2, mul_one]; omega
      · have h1 : 2 ≤ s - k' := by omega
        have h2 : (k' + 1) * 2 ≤ (k' + 1) * (s - k') := Nat.mul_le_mul_left _ h1
        have h3 : (s - k') + k' = s := by omega
        have h4 : 2 * (s - k') ≤ (k' + 1) * (s - k') := Nat.mul_le_mul_right _ (by omega)
        omega
    have hpred : k' + 1 - 1 = k' := by omega
    rw [hpred]; omega
  omega

/-- **General Matching-Drop Lemma (ALL `s, t ≥ 1`, `s' ≤ s`)**:
Deleting any `k`-matching from `G` drops `e(G)` by `k` and preserves arrowing with the first
`s'` left stars reduced by 1 (and any remaining left stars dropped). -/
lemma arrows_deleteMatching_drop_general {N s t s' k : ℕ} (hs' : s' ≤ s)
    (G : SimpleGraph (Fin N)) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hmatch : HasMatchingOfSize G k)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    ∃ G' : SimpleGraph (Fin N), G' ≤ G ∧
      G'.edgeSet.ncard + k = G.edgeSet.ncard ∧
      Arrows G' (starForest s' (fun i : Fin s' => n ⟨i.1, by omega⟩ - 1)) (starForest t m) := by
  classical
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hmatch
  refine ⟨G \ M, sdiff_le, ?_, ?_⟩
  · have hdisj : Disjoint (G \ M).edgeSet M.edgeSet := by
      rw [Set.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | _ u v => rw [mem_edgeSet, sdiff_adj] at h1; rw [mem_edgeSet] at h2; exact h1.2 h2
    have hunion : (G \ M).edgeSet ∪ M.edgeSet = G.edgeSet := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [Set.mem_union, mem_edgeSet, sdiff_adj]
        exact ⟨fun h => h.elim And.left (fun hm => hMle hm), fun hg => by by_cases hm : M.Adj u v; exact Or.inr hm; exact Or.inl ⟨hg, hm⟩⟩
    rw [← hMcard, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
  · intro R' hR'le
    rcases hArr (R' ⊔ M) (sup_le (le_trans hR'le sdiff_le) hMle) with hred | hblue
    · left
      obtain ⟨c⟩ := hred
      have hgood : ∀ i : Fin s', ∃ f : Fin (n ⟨i.1, by omega⟩ - 1) ↪ Fin (n ⟨i.1, by omega⟩),
          ∀ l : Fin (n ⟨i.1, by omega⟩ - 1),
            R'.Adj (c ⟨⟨i.1, by omega⟩, 0⟩) (c ⟨⟨i.1, by omega⟩, (f l).succ⟩) := by
        intro i
        let ii : Fin s := ⟨i.1, by omega⟩
        let Good : Finset (Fin (n ii)) := Finset.univ.filter (fun l => R'.Adj (c ⟨ii, 0⟩) (c ⟨ii, l.succ⟩))
        let Bad : Finset (Fin (n ii)) := Finset.univ \ Good
        have hBad_le1 : Bad.card ≤ 1 := by
          by_contra hgt; push Not at hgt
          obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := Finset.one_lt_card.mp hgt
          have hM1 : M.Adj (c ⟨ii, 0⟩) (c ⟨ii, l₁.succ⟩) := by
            rcases c.toHom.map_rel (starForest_adj_center_leaf ii l₁) with hR | hM
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l₁, hR⟩) (Finset.mem_sdiff.mp hl₁).2
            · exact hM
          have hM2 : M.Adj (c ⟨ii, 0⟩) (c ⟨ii, l₂.succ⟩) := by
            rcases c.toHom.map_rel (starForest_adj_center_leaf ii l₂) with hR | hM
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l₂, hR⟩) (Finset.mem_sdiff.mp hl₂).2
            · exact hM
          have hne_v : c ⟨ii, l₁.succ⟩ ≠ c ⟨ii, l₂.succ⟩ := fun h =>
            hne (Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2))
          have hpair : ({c ⟨ii, l₁.succ⟩, c ⟨ii, l₂.succ⟩} : Finset (Fin N)) ⊆ M.neighborFinset (c ⟨ii, 0⟩) := by
            intro w hw; rw [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [mem_neighborFinset]; rcases hw with rfl | rfl; exact hM1; exact hM2
          have h2 := Finset.card_le_card hpair
          rw [Finset.card_pair hne_v, M.card_neighborFinset_eq_degree] at h2
          have := hMdeg (c ⟨ii, 0⟩); omega
        have hGood_ge : n ii - 1 ≤ Good.card := by
          have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Good)
          change Bad.card + Good.card = (Finset.univ : Finset (Fin (n ii))).card at hcard
          simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega
        obtain ⟨Sub, hSub_sub, hSub_card⟩ := Finset.exists_subset_card_eq hGood_ge
        let equiv : Fin (n ii - 1) ≃ Sub := Fintype.equivOfCardEq (by simp [hSub_card])
        refine ⟨⟨fun l => (equiv l).1, fun a b h => equiv.injective (Subtype.ext h)⟩,
          fun l => (Finset.mem_filter.mp (hSub_sub (equiv l).2)).2⟩
      choose f hf using hgood
      let ψ : (Σ i : Fin s', Fin (n ⟨i.1, by omega⟩ - 1 + 1)) → Fin N := fun x =>
        if h0 : x.2.val = 0 then c ⟨⟨x.1.1, by omega⟩, 0⟩
        else c ⟨⟨x.1.1, by omega⟩, (f x.1 ⟨x.2.val - 1, by have := x.2.isLt; omega⟩).succ⟩
      have hψ_inj : Function.Injective ψ := by
        rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
        dsimp only [ψ] at h
        split_ifs at h with h1 h2 h2
        · have hi : i₁ = i₂ := Fin.ext (by simpa using congrArg (fun z : Σ i : Fin s, Fin (n i + 1) => z.1.1) (c.injective h))
          subst hi; exact congrArg (Sigma.mk i₁) (Fin.ext (h1.trans h2.symm))
        · exfalso; have := congrArg (fun z : Σ i : Fin s, Fin (n i + 1) => z.2.val) (c.injective h); simp at this
        · exfalso; have := congrArg (fun z : Σ i : Fin s, Fin (n i + 1) => z.2.val) (c.injective h); simp at this
        · have hi : i₁ = i₂ := Fin.ext (by simpa using congrArg (fun z : Σ i : Fin s, Fin (n i + 1) => z.1.1) (c.injective h))
          subst hi
          have hval := Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
          have hidx := congrArg Fin.val ((f i₁).injective hval)
          exact congrArg (Sigma.mk i₁) (Fin.ext (by dsimp at hidx; omega))
      have hψ_hom : ∀ {x y}, (starForest s' (fun i : Fin s' => n ⟨i.1, by omega⟩ - 1)).Adj x y → R'.Adj (ψ x) (ψ y) := by
        rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hxy
        rw [starForest_adj] at hxy
        rcases hxy with ⟨hne, rfl, h0 | h0⟩
        · have hk2 : k₂.val ≠ 0 := fun h => hne (congrArg (Sigma.mk i₁) (Fin.ext (h0.trans h.symm)))
          dsimp only [ψ]; rw [dif_pos h0, dif_neg hk2]
          exact hf i₁ ⟨k₂.val - 1, by have := k₂.isLt; dsimp at this; omega⟩
        · have hk1 : k₁.val ≠ 0 := fun h => hne (congrArg (Sigma.mk i₁) (Fin.ext (h.trans h0.symm)))
          dsimp only [ψ]; rw [dif_neg hk1, dif_pos h0]
          exact (hf i₁ ⟨k₁.val - 1, by have := k₁.isLt; omega⟩).symm
      exact ⟨⟨⟨ψ, hψ_hom⟩, hψ_inj⟩⟩
    · right
      have hBle : G \ (R' ⊔ M) ≤ (G \ M) \ R' := fun _ _ ⟨hG, hnot⟩ =>
        ⟨⟨hG, fun hM => hnot (Or.inr hM)⟩, fun hR' => hnot (Or.inl hR')⟩
      obtain ⟨c⟩ := hblue
      exact ⟨⟨⟨c, fun h => hBle (c.toHom.map_rel h)⟩, c.injective⟩⟩

/-- When all `n i ≥ 2`, reducing every left star by 1 drops `targetL s t n m 0` by `s + t - 1`. -/
lemma targetL_sub_one_left_general {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn2 : ∀ i, 2 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) :
    targetL s t n m 0 = targetL s t (fun i => n i - 1) m 0 + (s + t - 1) := by
  unfold targetL
  have h1 : ∀ k ∈ Finset.Icc 2 (s + t), ell s t n m k = ell s t (fun i => n i - 1) m k + 1 := by
    intro k hk; rw [Finset.mem_Icc] at hk
    apply le_antisymm
    · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) hk.1 hk.2
      have hle := le_ell_of_add (s := s) (t := t) (n := fun i => n i - 1) (m := m) i j hij
      have := hn2 i; have := hm1 j; omega
    · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := fun i => n i - 1) (m := m) hk.1 hk.2
      have hle := le_ell_of_add (s := s) (t := t) (n := n) (m := m) i j hij
      have := hn2 i; have := hm1 j; omega
  simp only [zero_add]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

end UniversalMatching

end Erdos561
