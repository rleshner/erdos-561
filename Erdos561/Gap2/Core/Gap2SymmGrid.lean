module

public import Erdos561.Gap3.Core.Gap3CaseITools
public import Erdos561.Gap2.Core.Gap2Tools2

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Symmetry Reduction (`G' = deleteVertsEdges G X`, `b_X = b.drop X.card`, `X' = ∅`) -/

/-- `Arrows G A B → Arrows G B A` via edge complement `G \ R`. -/
lemma arrows_swap {N : ℕ} {G : SimpleGraph (Fin N)} {V V' : Type*} [Fintype V] [Fintype V']
    {A : SimpleGraph V} {B : SimpleGraph V'}
    (h : Arrows G A B) : Arrows G B A :=
  arrows_symm h

/-- `tauAB H α β = tauAB H β α` (swap Red/Blue roles in `HasABColoring`). -/
lemma hasABColoring_swap {N : ℕ} {H : SimpleGraph (Fin N)} {α β : ℕ}
    (h : HasABColoring H α β) : HasABColoring H β α :=
  hasABColoring_symm h

lemma tauAB_swap {N : ℕ} (H : SimpleGraph (Fin N)) (α β : ℕ) :
    tauAB H α β = tauAB H β α :=
  tauAB_comm H α β

/-- Deleting vertices `X` from `G` drops at most `|X|` stars from the Blue forest `b`. -/
lemma arrows_deleteVerts_drop {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (X : Finset (Fin N)) :
    Arrows (deleteVertsEdges G X) (starForestL a) (starForestL (b.drop X.card)) := by
  intro R hRle
  have hRleG : R ≤ G := le_trans hRle (deleteVertsEdges_le G X)
  rcases hArr R hRleG with hred | hblue
  · exact Or.inl hred
  · right
    obtain ⟨c⟩ := hblue
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    let J := Finset.univ \ I_X
    have hJ_card : (b.drop X.card).length ≤ J.card := by
      have hpart : J.card + I_X.card = b.length := by
        simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_X)
      rw [List.length_drop]; omega
    exact isContained_drop_of_good_stars hb c X.card J hJ_card (fun i hi l => by
      have hnotX : i ∉ I_X := (Finset.mem_sdiff.mp hi).2
      have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      have hxNotX : c ⟨i, 0⟩ ∉ X := fun hx => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩)
      have hyNotX : c ⟨i, l.succ⟩ ∉ X := fun hy => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩)
      exact ⟨⟨hBadj.1, hxNotX, hyNotX⟩, hBadj.2⟩)

/-- `delIntEdgesList` and `deleteVertsEdges` commute, and `deleteVertsEdges H ∅ = H`. -/
lemma delIntEdgesList_deleteVerts_eq {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) :
    deleteVertsEdges (delIntEdgesList (deleteVertsEdges G X) Ks) ∅ =
      deleteVertsEdges (delIntEdgesList G Ks) X := by
  ext x y
  simp only [deleteVertsEdges, Finset.notMem_empty, not_false_eq_true, and_true,
    delIntEdgesList_adj_iff]
  tauto

/-- Deleting `X` only decreases boundary degrees of `K*` in `delIntEdgesList G Ks`. -/
lemma delIntEdgesList_deleteVerts_deg_le {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (X K_star : Finset (Fin N)) :
    ∑ x ∈ K_star, (delIntEdgesList (deleteVertsEdges G X) Ks).degree x ≤
      ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x := by
  refine Finset.sum_le_sum (fun x _ => ?_)
  rw [← (delIntEdgesList (deleteVertsEdges G X) Ks).card_neighborFinset_eq_degree,
      ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
  refine Finset.card_le_card (fun y hy => ?_)
  rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hy ⊢
  exact ⟨hy.1.1, hy.2⟩

private lemma sdiff_sdiff_eq_of_subset {α : Type*} [DecidableEq α] {A B : Finset α} (h : B ⊆ A) :
    A \ (A \ B) = B := by
  ext x; simp only [Finset.mem_sdiff]; constructor
  · rintro ⟨hxA, hnot⟩; by_contra hxB; exact hnot ⟨hxA, hxB⟩
  · intro hxB; exact ⟨h hxB, fun h' => h'.2 hxB⟩

/-! ### 2. Symmetric Wrappers for `Gap2Tools` & `Gap2Tools2` -/

theorem nu_vertex_isolation_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu_lt : matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) <
      (a.drop (∑ K ∈ Ks₁, K.card / 2)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    excessSum b' + 2 * b'.length + a'.length ≤ K_star.card + 1 + matchingNum H ∧
      excessSum b' + 2 * b'.length ≤ K_star.card := by
  intro W₁ W₂ a' b' H
  have hXlt : X.card < b.length := by rw [List.length_drop] at hb'_pos; omega
  have hbX_val : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hXlt
  have hArr' : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_swap (arrows_deleteVerts_drop hb hArr X)
  have hdrop_b : (b.drop X.card).drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) = b' := by
    dsimp only [b', W₂]; rw [List.drop_drop, add_comm]
  have hdrop_a : a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ ((Ks.toFinset.erase K_star) \ Ks₁), K.card / 2) +
      (∅ : Finset (Fin N)).card) = a' := by
    rw [sdiff_sdiff_eq_of_subset hKs₁]; simp [a', W₁]
  have hH_eq := delIntEdgesList_deleteVerts_eq G Ks X
  have h := nu_vertex_isolation hbX_val ha hArr' hK (Ks₁ := (Ks.toFinset.erase K_star) \ Ks₁)
    Finset.sdiff_subset (X := ∅) (by rw [hdrop_b]; exact hb'_pos) (by rw [hH_eq, hdrop_a]; exact hnu_lt)
  dsimp only at h
  rw [hdrop_b, hdrop_a, hH_eq] at h
  exact h

theorem u43_m_obstruction_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (hb'_h : 1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) h)
    (hnot : K_star.card < excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) +
      2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe b' h + a'.length ≤ starPackCap a' K_star.card + 1 + tauAB H 0 (h - 1) := by
  intro W₁ W₂ a' b' H
  have hb'_pos : 1 ≤ b'.length := by
    have hcg : countGe b' h ≤ b'.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => h ≤ b'[i]))
    have hb'_h' : 1 ≤ countGe b' h := hb'_h
    omega
  have hXlt : X.card < b.length := by dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega
  have hbX_val : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hXlt
  have hArr' : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_swap (arrows_deleteVerts_drop hb hArr X)
  have hdrop_b : (b.drop X.card).drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) = b' := by
    dsimp only [b', W₂]; rw [List.drop_drop, add_comm]
  have hdrop_a : a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ ((Ks.toFinset.erase K_star) \ Ks₁), K.card / 2) +
      (∅ : Finset (Fin N)).card) = a' := by
    rw [sdiff_sdiff_eq_of_subset hKs₁]; simp [a', W₁]
  have hH_eq := delIntEdgesList_deleteVerts_eq G Ks X
  have hres := u43_m_obstruction hbX_val ha hArr' hK (Ks₁ := (Ks.toFinset.erase K_star) \ Ks₁)
    Finset.sdiff_subset (X := ∅) hh (by rw [hdrop_b]; exact hb'_h) (by rw [hdrop_a]; exact hnot)
  dsimp only at hres
  rw [hdrop_b, hdrop_a, hH_eq] at hres
  rwa [tauAB_swap H (h - 1) 0] at hres

theorem lemma43_q_obstruction_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 1 ≤ u) (hv : 2 ≤ v)
    (hgt : gap2Q (K_star.card / 2) bstar v <
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v)
    (ha'_u : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe b' v + countGe a' u ≤ gap2Q (K_star.card / 2) bstar v + 1 + tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  have hb'_pos : 1 ≤ b'.length := by
    have hcg : countGe b' v ≤ b'.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => v ≤ b'[i]))
    have hgt' : gap2Q (K_star.card / 2) bstar v < countGe b' v := hgt
    omega
  have hXlt : X.card < b.length := by dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega
  have hbX_val : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hXlt
  have hArr' : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_swap (arrows_deleteVerts_drop hb hArr X)
  have hdrop_b : (b.drop X.card).drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) = b' := by
    dsimp only [b', W₂]; rw [List.drop_drop, add_comm]
  have hdrop_a : a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ ((Ks.toFinset.erase K_star) \ Ks₁), K.card / 2) +
      (∅ : Finset (Fin N)).card) = a' := by
    rw [sdiff_sdiff_eq_of_subset hKs₁]; simp [a', W₁]
  have hH_eq := delIntEdgesList_deleteVerts_eq G Ks X
  have hbstar' := le_trans (delIntEdgesList_deleteVerts_deg_le G Ks X K_star) hbstar
  have hres := lemma43_q_obstruction hbX_val ha hArr' hK (Ks₁ := (Ks.toFinset.erase K_star) \ Ks₁)
    Finset.sdiff_subset (X := ∅) hbstar' hv hu (by rw [hdrop_b]; exact hgt) (by rw [hdrop_a]; exact ha'_u)
  dsimp only at hres
  rw [hdrop_b, hdrop_a, hH_eq] at hres
  rwa [tauAB_swap H (v - 1) (u - 1)] at hres

theorem super_isolation_sib_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hfit : excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let p_b := K_star.card + 1 - (excessSum b' + 2 * b'.length)
    excessSum (a'.drop p_b) + (a'.drop p_b).length ≤ H.edgeSet.ncard := by
  intro W₁ W₂ a' b' H p_b
  have hXlt : X.card < b.length := by rw [List.length_drop] at hb'_pos; omega
  have hbX_val : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hXlt
  have hArr' : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_swap (arrows_deleteVerts_drop hb hArr X)
  have hdrop_b : (b.drop X.card).drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) = b' := by
    dsimp only [b', W₂]; rw [List.drop_drop, add_comm]
  have hdrop_a : a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ ((Ks.toFinset.erase K_star) \ Ks₁), K.card / 2) +
      (∅ : Finset (Fin N)).card) = a' := by
    rw [sdiff_sdiff_eq_of_subset hKs₁]; simp [a', W₁]
  have hH_eq := delIntEdgesList_deleteVerts_eq G Ks X
  have hres := super_isolation_sib hbX_val ha hArr' hK (Ks₁ := (Ks.toFinset.erase K_star) \ Ks₁)
    Finset.sdiff_subset (X := ∅) (by rw [hdrop_b]; exact hb'_pos) (by rw [hdrop_b]; exact hfit)
  dsimp only at hres
  rw [hdrop_b, hdrop_a, hH_eq] at hres
  exact hres

/-! ### 3. `countGe` Helpers & Grid Abel Decomposition -/

lemma countGe_one_eq_length {a : List ℕ} (ha : IsValidSeq a) :
    countGe a 1 = a.length := by
  rw [countGe_eq_card_fin]
  have hall : (Finset.univ : Finset (Fin a.length)).filter (fun i => 1 ≤ a[i]) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos ha i
  rw [hall, Finset.card_univ, Fintype.card_fin]

lemma countGe_antitone_nat (a : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    countGe a j ≤ countGe a i := by
  rw [countGe_eq_card_fin, countGe_eq_card_fin]
  exact Finset.card_le_card (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hij (Finset.mem_filter.mp hk).2⟩)

lemma countGe_eq_zero_of_head_lt {a : List ℕ} (ha : IsValidSeq a) {k : ℕ}
    (hk : a[0]'(isValidSeq_length_pos ha) < k) : countGe a k = 0 := by
  rw [countGe_eq_card_fin, Finset.card_eq_zero]
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have hle : a[i] ≤ a[0]'(isValidSeq_length_pos ha) := by
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, isValidSeq_length_pos ha⟩ := Fin.ext hi0; rw [this]; exact le_rfl
    · exact List.pairwise_iff_getElem.mp ha.2.2 0 i.val (isValidSeq_length_pos ha) i.isLt (by omega)
  omega

lemma sum_countGe_drop_eq {a : List ℕ} (ha : IsValidSeq a) {W a₁ : ℕ}
    (hhead : a[0]'(isValidSeq_length_pos ha) ≤ a₁) :
    ∑ k ∈ Finset.Icc 1 a₁, countGe (a.drop W) k = excessSum (a.drop W) + (a.drop W).length := by
  by_cases h0 : (a.drop W).length = 0
  · have hnil : a.drop W = [] := List.eq_nil_of_length_eq_zero h0
    rw [hnil]; simp [excessSum, countGe]
  · have ha'_val : IsValidSeq (a.drop W) := isValidSeq_drop ha W (by rw [List.length_drop] at h0; omega)
    refine sum_countGe_eq_excessSum_add_len ha'_val (fun i => ?_)
    have hmem : (a.drop W)[i] ∈ a := List.mem_of_mem_drop (List.getElem_mem _)
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
    have hle : a[j]'hj ≤ a[0]'(isValidSeq_length_pos ha) := by
      by_cases hj0 : j = 0
      · subst hj0; exact le_rfl
      · exact List.pairwise_iff_getElem.mp ha.2.2 0 j (isValidSeq_length_pos ha) hj (by omega)
    omega

end Erdos561
