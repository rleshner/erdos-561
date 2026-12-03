module

public import Erdos561.Gap3.Core.Gap3BipartiteIso
public import Erdos561.Gap3.Core.ShiftFamK0

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Basic Graph & Star-Forest Counting Helpers -/

lemma delIntEdgesList_adj_iff {N : ℕ} (G : SimpleGraph (Fin N)) (Ks : List (Finset (Fin N)))
    (x y : Fin N) :
    (delIntEdgesList G Ks).Adj x y ↔ G.Adj x y ∧ ∀ K ∈ Ks, ¬ (x ∈ K ∧ y ∈ K) := by
  induction Ks generalizing G with
  | nil => simp [delIntEdgesList]
  | cons K L ih =>
    simp only [delIntEdgesList, ih, delIntEdges_adj, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Every edge of `G` lies in `E(Ks₁) ∪ E(K*) ∪ E(Ks₂) ∪ Inc(X) ∪ E(H)` when
`Ks.toFinset = {K*} ∪ Ks₁ ∪ Ks₂` and `H = deleteVertsEdges (delIntEdgesList G Ks) X`. -/
lemma gapSplit_edge_cover {N : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {x y : Fin N} (hxy : G.Adj x y) :
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨
      (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ X ∨ y ∈ X) ∨ H.Adj x y := by
  intro Ks₂ H
  by_cases hex : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
  · obtain ⟨K, hKmem, hxK, hyK⟩ := hex
    by_cases hEq : K = K_star
    · subst hEq; exact Or.inr (Or.inl ⟨hxK, hyK⟩)
    · have hmem_er : K ∈ Ks.toFinset.erase K_star :=
        Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKmem⟩
      by_cases h1 : K ∈ Ks₁
      · exact Or.inl ⟨K, h1, hxK, hyK⟩
      · exact Or.inr (Or.inr (Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hmem_er, h1⟩, hxK, hyK⟩))
  · push Not at hex
    by_cases hX : x ∈ X ∨ y ∈ X
    · exact Or.inr (Or.inr (Or.inr (Or.inl hX)))
    · push Not at hX
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(delIntEdgesList_adj_iff G Ks x y).mpr ⟨hxy, fun K hK ⟨hx, hy⟩ => hex K hK hx hy⟩, hX.1, hX.2⟩)))

/-- Pick any subgraph `H_B ≤ H` of exact edge cardinality `k ≤ H.edgeSet.ncard`. -/
lemma exists_subgraph_ncard {N : ℕ} (H : SimpleGraph (Fin N)) {k : ℕ} (hk : k ≤ H.edgeSet.ncard) :
    ∃ H_B : SimpleGraph (Fin N), H_B ≤ H ∧ H_B.edgeSet.ncard = k ∧
      (H \ H_B).edgeSet.ncard + k = H.edgeSet.ncard := by
  have hfin : H.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq (hfin.symm ▸ hk)
  let H_B : SimpleGraph (Fin N) :=
    { Adj := fun x y => s(x, y) ∈ E
      symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun x h => H.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp (hEsub h))⟩ }
  have hHB_le : H_B ≤ H := fun x y h => SimpleGraph.mem_edgeFinset.mp (hEsub h)
  have hHB_ef : H_B.edgeFinset = E := by
    ext e; induction e using Sym2.ind with | _ x y => simp [H_B, SimpleGraph.mem_edgeFinset]
  have hHB_nc : H_B.edgeSet.ncard = k := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hHB_ef, hEcard]
  have hdiff_ef : (H \ H_B).edgeFinset = H.edgeFinset \ E := by
    ext e; induction e using Sym2.ind with
    | _ x y => simp [H_B, SimpleGraph.mem_edgeFinset]
  have hdiff_nc : (H \ H_B).edgeSet.ncard + k = H.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hdiff_ef, ← hfin, ← hEcard,
        Finset.card_sdiff_add_card_eq_card hEsub]
  exact ⟨H_B, hHB_le, hHB_nc, hdiff_nc⟩

/-- Any copy `c : (starForestL a).Copy G` gives a matching in `G` of size `a.length`,
hence `a.length ≤ matchingNum G`. -/
lemma length_le_matchingNum_of_copy {N : ℕ} {G : SimpleGraph (Fin N)} {a : List ℕ}
    (ha : IsValidSeq a) (c : (starForestL a).Copy G) :
    a.length ≤ matchingNum G := by
  let M : SimpleGraph (Fin N) :=
    { Adj := fun x y => ∃ i : Fin a.length,
        (x = c ⟨i, 0⟩ ∧ y = c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩) ∨
        (x = c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩ ∧ y = c ⟨i, 0⟩)
      symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun x ⟨i, h⟩ => by
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · have := eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2
          simp [Fin.ext_iff] at this
        · have := eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2
          simp [Fin.ext_iff] at this⟩ }
  have hMle : M ≤ G := by
    intro x y ⟨i, h⟩
    have hadj : G.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩) :=
      c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i
        ⟨0, isValidSeq_pos ha i⟩)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  have hMdeg : ∀ [DecidableRel M.Adj] (v : Fin N), M.degree v ≤ 1 := by
    intro _ v
    rw [← M.card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
    rw [mem_neighborFinset] at hw₁ hw₂
    rcases hw₁ with ⟨i₁, h₁⟩; rcases hw₂ with ⟨i₂, h₂⟩
    rcases h₁ with ⟨hv1, rfl⟩ | ⟨hv1, rfl⟩ <;> rcases h₂ with ⟨hv2, rfl⟩ | ⟨hv2, rfl⟩
    · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective (hv1.symm.trans hv2))
      subst hi; rfl
    · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective (hv1.symm.trans hv2))
      subst hi
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective (hv1.symm.trans hv2))).2
      simp [Fin.ext_iff] at h2
    · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective (hv1.symm.trans hv2))
      subst hi
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective (hv1.symm.trans hv2))).2
      simp [Fin.ext_iff] at h2
    · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective (hv1.symm.trans hv2))
      subst hi; rfl
  have hMcard : M.edgeSet.ncard = a.length := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    let f : Fin a.length → Sym2 (Fin N) := fun i =>
      s(c ⟨i, 0⟩, c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩)
    have hEq : M.edgeFinset = Finset.univ.image f := by
      ext e; induction e using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and, f, Sym2.eq_iff]
        constructor
        · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      simp only [f, Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Sigma.fst (c.injective h1)
      · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective h1)
        subst hi
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2
        simp [Fin.ext_iff] at h2
  exact le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun v => hMdeg v, hMcard⟩

/-- Count stars in `c : (starForestL b).Copy B` touching a vertex set `S`: at most `S.card`. -/
lemma stars_touching_le_card {N : ℕ} {B : SimpleGraph (Fin N)} {b : List ℕ}
    (c : (starForestL b).Copy B) (S : Finset (Fin N)) :
    (Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ S)).card ≤ S.card := by
  let I := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ S)
  have hex : ∀ i : {i // i ∈ I}, ∃ l : Fin (b[i.1] + 1), c ⟨i.1, l⟩ ∈ S :=
    fun i => (Finset.mem_filter.mp i.2).2
  choose fl hfl using hex
  let g : {i // i ∈ I} → Fin N := fun i => c ⟨i.1, fl i⟩
  have hginj : Function.Injective g := fun i₁ i₂ h =>
    Subtype.ext (congrArg Sigma.fst (c.injective h))
  have hsub : Finset.univ.image g ⊆ S := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfl i
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe] at hc
  exact hc

/-- Antitone drop sum bound: for any `J ⊆ Fin b.length`, the sum of `b[i]` over `i ∈ J` is at least
the sum of the `J.card` smallest entries `(b.drop (b.length - J.card)).sum`. -/
lemma drop_tail_sum_le_sum_subset {b : List ℕ} (hb : b.Pairwise (· ≥ ·))
    (J : Finset (Fin b.length)) :
    (b.drop (b.length - J.card)).sum ≤ ∑ i ∈ J, b[i] := by
  set L := J.sort (· ≤ ·)
  have hLlen : L.length = J.card := J.length_sort (· ≤ ·)
  have hstrict : L.Pairwise (· < ·) := by
    have hP := J.pairwise_sort (· ≤ ·)
    have hnd := List.nodup_iff_pairwise_ne.mp (J.sort_nodup (· ≤ ·))
    rw [List.pairwise_iff_getElem] at hP hnd ⊢
    intro p q hp hq hpq
    exact lt_of_le_of_ne (hP p q hp hq hpq) (hnd p q hp hq hpq)
  have hidx_le : ∀ (j : ℕ) (hj : j < J.card), (L[j]'(by omega)).val ≤ b.length - J.card + j := by
    intro j hj
    suffices ∀ d, d ≤ J.card - 1 - j → (L[J.card - 1 - d]'(by omega)).val ≤ b.length - 1 - d by
      have hstep := this (J.card - 1 - j) le_rfl
      have h1 : J.card - 1 - (J.card - 1 - j) = j := by omega
      have h2 : b.length - 1 - (J.card - 1 - j) = b.length - J.card + j := by
        have hJle : J.card ≤ b.length := by simpa using Finset.card_le_univ J
        omega
      have hL_eq : L[J.card - 1 - (J.card - 1 - j)]'(by omega) = L[j]'(by omega) := by
        congr 1
      rw [hL_eq, h2] at hstep; exact hstep
    intro d
    induction d with
    | zero =>
      intro _; have := (L[J.card - 1]'(by omega)).isLt; omega
    | succ d ihd =>
      intro hd
      have hlt : (L[J.card - 1 - (d + 1)]'(by omega)).val < (L[J.card - 1 - d]'(by omega)).val :=
        List.pairwise_iff_getElem.mp hstrict (J.card - 1 - (d + 1)) (J.card - 1 - d)
          (by omega) (by omega) (by omega)
      have := ihd (by omega)
      omega
  have hsumL : ∑ i ∈ J, b[i] = ∑ j : Fin J.card, b[(L[j.val]'(by omega)).val] := by
    symm
    refine Finset.sum_bij (fun (j : Fin J.card) _ => L[j.val]'(by omega)) ?_ ?_ ?_ ?_
    · intro j _; exact (J.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    · intro j₁ _ j₂ _ h
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · exact absurd h (ne_of_lt (List.pairwise_iff_getElem.mp hstrict j₁.val j₂.val (by omega) (by omega) hlt))
      · exact Fin.ext heq
      · exact absurd h.symm (ne_of_lt (List.pairwise_iff_getElem.mp hstrict j₂.val j₁.val (by omega) (by omega) hgt))
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((J.mem_sort (· ≤ ·)).mpr hi)
      exact ⟨⟨j, by rw [← hLlen]; exact hj⟩, Finset.mem_univ _, rfl⟩
    · intro j _; rfl
  have hJle : J.card ≤ b.length := by simpa using Finset.card_le_univ J
  have hsumD : (b.drop (b.length - J.card)).sum =
      ∑ j : Fin J.card, b[b.length - J.card + j.val]'(by omega) := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp; omega) (fun j hj1 hj2 => by simp)
  rw [hsumL, hsumD]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hle := hidx_le j.val j.isLt
  by_cases heq : (L[j.val]'(by omega)).val = b.length - J.card + j.val
  · simp [heq]
  · exact List.pairwise_iff_getElem.mp hb _ _ (L[j.val]'(by omega)).isLt (by omega) (by omega)

/-- For any `J ⊆ Fin b.length` with `b.length - W ≤ J.card`, `countGe (b.drop W) h ≤ |{i ∈ J | h ≤ b[i]}|`. -/
lemma countGe_drop_le_subset_filter {b : List ℕ} (hb : b.Pairwise (· ≥ ·))
    {W : ℕ} {J : Finset (Fin b.length)} (hJ : b.length - W ≤ J.card) (h : ℕ) :
    countGe (b.drop W) h ≤ (J.filter (fun i => h ≤ b[i])).card := by
  have h1 : countGe (b.drop W) h = countGe b h - W := ns_countGe_drop_antitone hb W h
  have h2 : countGe b h = (Finset.univ.filter (fun i : Fin b.length => h ≤ b[i])).card :=
    countGe_eq_card_fin b h
  set A := Finset.univ.filter (fun i : Fin b.length => h ≤ b[i])
  have hsub : A \ (Finset.univ \ J) ⊆ J.filter (fun i => h ≤ b[i]) := by
    intro i hi; simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi ⊢
    exact ⟨hi.2, hi.1⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 : A.card - (Finset.univ \ J).card ≤ (A \ (Finset.univ \ J)).card :=
    Finset.le_card_sdiff _ _
  have hc3 : (Finset.univ \ J).card = b.length - J.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
  omega

/-- Extract a copy of `starForestL (b.drop W)` inside `H` from a copy of `starForestL b` where
at least `(b.drop W).length` stars lie completely inside `H`. -/
lemma isContained_drop_of_good_stars {N : ℕ} {B H : SimpleGraph (Fin N)} {b : List ℕ}
    (hb : IsValidSeq b) (c : (starForestL b).Copy B) (W : ℕ)
    (J : Finset (Fin b.length)) (hJ : (b.drop W).length ≤ J.card)
    (hJ_in_H : ∀ i ∈ J, ∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) :
    (starForestL (b.drop W)).IsContained H := by
  set b' := b.drop W
  set L := J.sort (· ≤ ·)
  have hLlen : L.length = J.card := J.length_sort (· ≤ ·)
  have hLnd : L.Nodup := J.sort_nodup (· ≤ ·)
  have hstrict : L.Pairwise (· < ·) := by
    have hP := J.pairwise_sort (· ≤ ·)
    have hnd := List.nodup_iff_pairwise_ne.mp hLnd
    rw [List.pairwise_iff_getElem] at hP hnd ⊢
    intro p q hp hq hpq
    exact lt_of_le_of_ne (hP p q hp hq hpq) (hnd p q hp hq hpq)
  have hidx_le : ∀ (j : ℕ) (hj : j < b'.length), (L[j]'(by omega)).val ≤ W + j := by
    intro j hj
    -- Actually the `j`-th smallest element of `J` satisfies `L[j] ≤ W + j` because `|Fin b.length \ J| ≤ W`!
    have hcompl : (Finset.univ \ J).card ≤ W := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
      rw [List.length_drop] at hJ; omega
    -- Number of elements of `J` strictly less than `L[j]` is `j`!
    have hlt_in_J : (J.filter (fun x : Fin b.length => x.val < (L[j]'(by omega)).val)).card = j := by
      have hEq : J.filter (fun x : Fin b.length => x.val < (L[j]'(by omega)).val) =
          (Finset.range j).attach.image (fun k => L[k.1]'(by have := Finset.mem_range.mp k.2; omega)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨hxJ, hxlt⟩
          have hxL : x ∈ L := (J.mem_sort (· ≤ ·)).mpr hxJ
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL
          have hkj : k < j := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hgt
            · omega
            · have := List.pairwise_iff_getElem.mp hstrict j k (by omega) hk hgt; omega
          exact ⟨k, Finset.mem_range.mpr hkj, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          have hkj := Finset.mem_range.mp hk
          exact ⟨(J.mem_sort (· ≤ ·)).mp (List.getElem_mem _),
                 List.pairwise_iff_getElem.mp hstrict k j (by omega) (by omega) hkj⟩
      rw [hEq, Finset.card_image_of_injective]
      · simp
      · intro k₁ k₂ h
        have h1 := Finset.mem_range.mp k₁.2; have h2 := Finset.mem_range.mp k₂.2
        rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
        · exact absurd h (ne_of_lt (List.pairwise_iff_getElem.mp hstrict k₁.1 k₂.1 (by omega) (by omega) hlt))
        · exact Subtype.ext heq
        · exact absurd h.symm (ne_of_lt (List.pairwise_iff_getElem.mp hstrict k₂.1 k₁.1 (by omega) (by omega) hgt))
    have hall : (Finset.univ.filter (fun x : Fin b.length => x.val < (L[j]'(by omega)).val)).card =
        (L[j]'(by omega)).val := by
      have hEq : Finset.univ.filter (fun x : Fin b.length => x.val < (L[j]'(by omega)).val) =
          (Finset.range (L[j]'(by omega)).val).attach.image
            (fun k => ⟨k.1, lt_trans (Finset.mem_range.mp k.2) (L[j]'(by omega)).isLt⟩) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists]
        exact ⟨fun hx => ⟨x.val, Finset.mem_range.mpr hx, Fin.ext rfl⟩,
               fun ⟨k, hk, hx⟩ => by rw [← hx]; exact Finset.mem_range.mp hk⟩
      rw [hEq, Finset.card_image_of_injective]
      · simp
      · intro k₁ k₂ h; exact Subtype.ext (congrArg Fin.val h)
    have hsub : Finset.univ.filter (fun x : Fin b.length => x.val < (L[j]'(by omega)).val) ⊆
        (J.filter (fun x : Fin b.length => x.val < (L[j]'(by omega)).val)) ∪ (Finset.univ \ J) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff] at hx ⊢
      by_cases hxJ : x ∈ J
      · exact Or.inl ⟨hxJ, hx⟩
      · exact Or.inr hxJ
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  have hge_size : ∀ (j : Fin b'.length), b'[j] ≤ b[L[j.val]'(by omega)] := fun j => by
    have hblen : b'.length = b.length - W := List.length_drop ..
    have hle := hidx_le j.val j.isLt
    have heq : b'[j] = b[W + j.val]'(by omega) := by simp [b']
    rw [heq]
    by_cases hE : (L[j.val]'(by omega)).val = W + j.val
    · simp [hE]
    · exact List.pairwise_iff_getElem.mp hb.2.2 _ _ (L[j.val]'(by omega)).isLt (by omega) (by omega)
  -- Build the embedding `starForestL b' ↪g H`
  let f : (Σ j : Fin b'.length, Fin (b'[j] + 1)) → Fin N := fun ⟨j, k⟩ =>
    c ⟨L[j.val]'(by omega), ⟨k.val, by have := hge_size j; omega⟩⟩
  have hfinj : Function.Injective f := by
    rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
    have hci := c.injective h
    have hL : L[j₁.val]'(by omega) = L[j₂.val]'(by omega) := congrArg Sigma.fst hci
    have hj : j₁ = j₂ := by
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · exact absurd hL (ne_of_lt (List.pairwise_iff_getElem.mp hstrict j₁.val j₂.val (by omega) (by omega) hlt))
      · exact Fin.ext heq
      · exact absurd hL.symm (ne_of_lt (List.pairwise_iff_getElem.mp hstrict j₂.val j₁.val (by omega) (by omega) hgt))
    subst hj
    have hk := eq_of_heq (Sigma.ext_iff.mp hci).2
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by have := congrArg Fin.val hk; dsimp only at this; exact this)))
  refine ⟨⟨⟨f, fun {u v} huv => ?_⟩, hfinj⟩⟩
  rcases u with ⟨j₁, k₁⟩; rcases v with ⟨j₂, k₂⟩
  unfold starForestL at huv; rw [starForest_adj] at huv
  rcases huv with ⟨hne, hfst, h0 | h0⟩
  · dsimp only at hfst; subst hfst; simp only at h0
    have hmemJ : L[j₁.val]'(by omega) ∈ J := (J.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hk2 : 1 ≤ k₂.val := by
      by_contra hlt; push Not at hlt
      exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
    have hlt_leaf : k₂.val - 1 < b[L[j₁.val]'(by omega)] := by have := hge_size j₁; have := k₂.isLt; omega
    have hadj := hJ_in_H _ hmemJ ⟨k₂.val - 1, hlt_leaf⟩
    have h1 : (⟨k₁.val, by have := hge_size j₁; omega⟩ : Fin (b[L[j₁.val]'(by omega)] + 1)) = 0 :=
      Fin.ext (by simp [h0])
    have h2 : (⟨k₂.val, by have := hge_size j₁; omega⟩ : Fin (b[L[j₁.val]'(by omega)] + 1)) =
        (⟨k₂.val - 1, hlt_leaf⟩ : Fin b[L[j₁.val]'(by omega)]).succ := Fin.ext (by simp; omega)
    dsimp only [f]; rw [h1, h2]; exact hadj
  · dsimp only at hfst; subst hfst; simp only at h0
    have hmemJ : L[j₁.val]'(by omega) ∈ J := (J.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hk1 : 1 ≤ k₁.val := by
      by_contra hlt; push Not at hlt
      exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
    have hlt_leaf : k₁.val - 1 < b[L[j₁.val]'(by omega)] := by have := hge_size j₁; have := k₁.isLt; omega
    have hadj := (hJ_in_H _ hmemJ ⟨k₁.val - 1, hlt_leaf⟩).symm
    have h1 : (⟨k₂.val, by have := hge_size j₁; omega⟩ : Fin (b[L[j₁.val]'(by omega)] + 1)) = 0 :=
      Fin.ext (by simp [h0])
    have h2 : (⟨k₁.val, by have := hge_size j₁; omega⟩ : Fin (b[L[j₁.val]'(by omega)] + 1)) =
        (⟨k₁.val - 1, hlt_leaf⟩ : Fin b[L[j₁.val]'(by omega)]).succ := Fin.ext (by simp; omega)
    dsimp only [f]; rw [h1, h2]; exact hadj

/-! ### 2. Lemma B (Exact `ν`-Vertex-Isolation) & Lemma C (`EB1` Edge-Budget Dichotomy) -/

/-- **Lemma B (Exact `ν`-Vertex-Isolation)**:
Under gap split `(K*, Ks₁, Ks₂, X)` with `H = deleteVertsEdges (delIntEdgesList G Ks) X`:
if `G → (a, b)`, `1 ≤ a'.length`, and `matchingNum H < b'.length`, then:
`excessSum a' + 2 * a'.length + b'.length ≤ K*.card + 1 + matchingNum H` AND
`excessSum a' + 2 * a'.length ≤ K*.card`. -/
theorem nu_vertex_isolation {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (ha'_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hnu_lt : matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) <
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    excessSum a' + 2 * a'.length + b'.length ≤ K_star.card + 1 + matchingNum H ∧
      excessSum a' + 2 * a'.length ≤ K_star.card := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set u := min K_star.card (b'.length - 1 - matchingNum H)
  have hu_le : u ≤ b'.length - 1 - matchingNum H := Nat.min_le_right _ _
  have hu_leK : u ≤ K_star.card := Nat.min_le_left _ _
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hu_leK
  set K' := K_star \ U
  have hK'card : K'.card = K_star.card - u := by
    rw [Finset.card_sdiff_of_subset hUsub, hUcard]
  -- Color `E(Ks₁) ∪ E(K')` Red, everything else Blue.
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K' ∧ y ∈ K'))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    -- Red contains `a`: `a'` lies wholly in `K'`, so `excessSum a' + 2 * a'.length ≤ K'.card`!
    have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := ⊥) (Ks₁ := Ks₁) (K_star := K')
      (fun x y hxy => by rcases hxy.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) ha c).2
      (fun v => by simp)
    have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K' = 0 := by unfold bdryEdgeCount; simp
    have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
    simp only [hb0, he0, mul_zero, add_zero, Nat.sub_zero] at h
    have h' : excessSum a' + 2 * a'.length ≤ K'.card := h
    have ha'_p : 1 ≤ a'.length := ha'_pos
    have hu_eq : u = b'.length - 1 - matchingNum H := by
      have : K'.card ≥ 2 := by omega
      dsimp only [u] at hK'card ⊢
      omega
    omega
  · obtain ⟨c⟩ := hblue
    -- Blue contains `b`: impossible because `matchingNum (G \ R) < b.length`!
    exfalso
    -- Every star of `b` in `G \ R` not touching `Ks₂ ∪ X ∪ U` lies wholly in `H`!
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_XU := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIXU_le : I_XU.card ≤ X.card + u := by
      calc I_XU.card ≤ (X ∪ U).card := stars_touching_le_card c (X ∪ U)
        _ ≤ X.card + U.card := Finset.card_union_le X U
        _ = X.card + u := by rw [hUcard]
    let J := Finset.univ \ (I_K₂ ∪ I_XU)
    have hJ_in_H : ∀ i ∈ J, ∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      intro i hi l
      have hnotK₂ : i ∉ I_K₂ := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
      have hnotXU : i ∉ I_XU := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
      · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
      · have hxNotU : c ⟨i, 0⟩ ∉ U := fun hx => hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ hx⟩)
        have hyNotU : c ⟨i, l.succ⟩ ∉ U := fun hy => hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ hy⟩)
        exact absurd ⟨hBadj.1, Or.inr ⟨Finset.mem_sdiff.mpr ⟨h2.1, hxNotU⟩, Finset.mem_sdiff.mpr ⟨h2.2, hyNotU⟩⟩⟩ hBadj.2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
      · rcases h4 with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩) hnotXU
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ hy⟩) hnotXU
      · exact h5
    -- The `J`-stars form a matching of size `J.card` in `H`!
    have hnu_lt' : matchingNum H < b'.length := hnu_lt
    have hJ_le_nu : J.card ≤ matchingNum H := by
      let b_J := b.drop (b.length - J.card)
      have hJlen : b_J.length ≤ J.card := by simp [b_J]; omega
      obtain ⟨cJ⟩ := isContained_drop_of_good_stars hb c (b.length - J.card) J hJlen hJ_in_H
      have hval : IsValidSeq b_J := isValidSeq_drop hb (b.length - J.card) (by
        have hJle : J.card ≤ b.length := by simpa using Finset.card_le_univ J
        have h1 : (I_K₂ ∪ I_XU).card ≤ W₂ + X.card + u := le_trans (Finset.card_union_le _ _) (by omega)
        have h2 : J.card + (I_K₂ ∪ I_XU).card = b.length := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_XU))
          simpa [J] using this
        have hb'_l : b'.length = b.length - (W₂ + X.card) := List.length_drop ..
        omega)
      have hle := length_le_matchingNum_of_copy hval cJ
      have hJle : J.card ≤ b.length := by simpa using Finset.card_le_univ J
      rw [List.length_drop] at hle; omega
    have h1 : (I_K₂ ∪ I_XU).card ≤ W₂ + X.card + u := le_trans (Finset.card_union_le _ _) (by omega)
    have h2 : J.card + (I_K₂ ∪ I_XU).card = b.length := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_XU))
      simpa [J] using this
    have hb'_len : b'.length = b.length - (W₂ + X.card) := List.length_drop ..
    omega

/-- **Lemma C (3-Line Edge-Budget Dichotomy — `EB1`)**:
Under gap split `(K*, Ks₁, Ks₂, X)` with `H = deleteVertsEdges (delIntEdgesList G Ks) X`:
1. If `H.edgeSet.ncard < excessSum b' + b'.length - 1`, then `excessSum a' + 2 * a'.length ≤ K*.card`.
2. If `excessSum b' + b'.length - 1 ≤ H.edgeSet.ncard`, then
   `(excessSum a' + a'.length) + (excessSum b' + b'.length) ≤ 2 * (K*.card / 2) + 1 + H.edgeSet.ncard`. -/
theorem eb1_or_both_fit {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    (H.edgeSet.ncard < excessSum b' + b'.length - 1 → excessSum a' + 2 * a'.length ≤ K_star.card) ∧
    (excessSum b' + b'.length - 1 ≤ H.edgeSet.ncard →
      (excessSum a' + a'.length) + (excessSum b' + b'.length) ≤ 2 * (K_star.card / 2) + 1 + H.edgeSet.ncard) := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  -- Helper: if `H_B ≤ H` has `H_B.edgeSet.ncard < excessSum b' + b'.length`, then `G \ R` (with `R = E(Ks₁) ∪ E(K*) ∪ (H \ H_B)`) has no `b`.
  have hno_blue : ∀ (H_B : SimpleGraph (Fin N)), H_B ≤ H → H_B.edgeSet.ncard < excessSum b' + b'.length →
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ (H \ H_B).Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rcases h2 with ⟨K, hK, hx, hy⟩ | ⟨hx, hy⟩ | h3; exact Or.inl ⟨K, hK, hy, hx⟩; exact Or.inr (Or.inl ⟨hy, hx⟩); exact Or.inr (Or.inr h3.symm)⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      ¬ (starForestL b).IsContained (G \ R) := by
    intro H_B hHB_le hHB_lt R ⟨c⟩
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    let J := Finset.univ \ (I_K₂ ∪ I_X)
    have hJ_in_HB : ∀ i ∈ J, ∀ l : Fin b[i], H_B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      intro i hi l
      have hnotK₂ : i ∉ I_K₂ := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
      have hnotX : i ∉ I_X := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
      · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
      · exact absurd ⟨hBadj.1, Or.inr (Or.inl h2)⟩ hBadj.2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
      · rcases h4 with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotX
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotX
      · by_contra hnot
        exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inr ⟨h5, hnot⟩)⟩
    -- Count edges of `J`-stars inside `H_B`: at least `excessSum b' + b'.length`!
    have hJ_card : b'.length ≤ J.card := by
      have h1 : (I_K₂ ∪ I_X).card ≤ W₂ + X.card := le_trans (Finset.card_union_le _ _) (by omega)
      have h2 : J.card + (I_K₂ ∪ I_X).card = b.length := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_X))
        simpa [J] using this
      rw [List.length_drop]; omega
    have hb'_pos : 1 ≤ b'.length := by
      by_contra h0; push Not at h0
      have hnil : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hnil] at hHB_lt; simp [excessSum] at hHB_lt
    have hb'_val : IsValidSeq b' := isValidSeq_drop hb (W₂ + X.card) (by rw [List.length_drop] at hb'_pos; omega)
    obtain ⟨cb'⟩ := isContained_drop_of_good_stars hb c (W₂ + X.card) J hJ_card hJ_in_HB
    have hedge_ge : excessSum b' + b'.length ≤ H_B.edgeSet.ncard := by
      have h1 := starForestL_edgeCount hb'_val
      have h2 : (starForestL b').edgeSet.ncard ≤ H_B.edgeSet.ncard := by
        rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
        let mapE : Sym2 _ → Sym2 (Fin N) := Sym2.map cb'
        have hinj : Function.Injective mapE := Sym2.map.injective cb'.injective
        have hsub : (starForestL b').edgeFinset.image mapE ⊆ H_B.edgeFinset := by
          intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
          induction e' using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeFinset] at he' ⊢
            exact cb'.toHom.map_rel he'
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ hinj] at hc
      omega
    omega
  constructor
  · -- Part 1: `H.edgeSet.ncard < excessSum b' + b'.length - 1` (so take `H_B = H`, `H \ H_B = ⊥`)!
    intro hlt
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ (H \ H).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rcases h2 with ⟨K, hK, hx, hy⟩ | ⟨hx, hy⟩ | h3; exact Or.inl ⟨K, hK, hy, hx⟩; exact Or.inr (Or.inl ⟨hy, hx⟩); exact Or.inr (Or.inr h3.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hRle : R ≤ G := fun _ _ h => h.1
    rcases hArr R hRle with hred | hblue
    · obtain ⟨c⟩ := hred
      have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := ⊥) (Ks₁ := Ks₁) (K_star := K_star)
        (fun x y hxy => by rcases hxy.2 with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact absurd h3.2 (not_not.mpr h3.1)) ha c).2
        (fun v => by simp)
      have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K_star = 0 := by unfold bdryEdgeCount; simp
      have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
      rw [hb0, he0] at h
      dsimp only [a', W₁] at *
      omega
    · exact absurd hblue (hno_blue H le_rfl (by omega))
  · -- Part 2: `excessSum b' + b'.length - 1 ≤ H.edgeSet.ncard`!
    intro hge
    obtain ⟨H_B, hHB_le, hHB_card, hdiff_card⟩ := exists_subgraph_ncard H hge
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ (H \ H_B).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rcases h2 with ⟨K, hK, hx, hy⟩ | ⟨hx, hy⟩ | h3; exact Or.inl ⟨K, hK, hy, hx⟩; exact Or.inr (Or.inl ⟨hy, hx⟩); exact Or.inr (Or.inr h3.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hRle : R ≤ G := fun _ _ h => h.1
    rcases hArr R hRle with hred | hblue
    · obtain ⟨c⟩ := hred
      have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := H \ H_B) (Ks₁ := Ks₁) (K_star := K_star)
        (fun x y hxy => hxy.2) ha c).1
      dsimp only [a', b', W₁, W₂, H] at *
      omega
    · exact absurd hblue (hno_blue H_B hHB_le (by have hb'_p : 1 ≤ b'.length := hb'_pos; omega))

/-- The closed neighbourhoods of a greedy cover contain every full-degree vertex. -/
theorem full_degree_count_of_cover {N D : ℕ} {H : SimpleGraph (Fin N)} (hD : 1 ≤ D)
    (hd : ∀ v, H.degree v ≤ D) {X : Finset (Fin N)}
    (low : ∀ v, (deleteVertsEdges H X).degree v ≤ D-1)
    (V : Finset (Fin N)) (full : ∀ v ∈ V, H.degree v = D) : V.card ≤ X.card*(D+1) := by
  classical
  let hood := fun u => insert u (H.neighborFinset u)
  have cover : V ⊆ X.biUnion hood := by
    intro v hv
    by_contra miss
    have outside : ∀ u ∈ X, v ∉ hood u := fun u hu hm => miss (mem_biUnion.mpr ⟨u,hu,hm⟩)
    have out : v ∉ X := fun hx => outside v hx (mem_insert_self ..)
    have nbr : (deleteVertsEdges H X).neighborFinset v = H.neighborFinset v := by
      ext u
      simp only [mem_neighborFinset]
      exact ⟨fun h => h.1,fun ha => ⟨ha,out,fun hu => outside u hu
        (mem_insert_of_mem (by rw [mem_neighborFinset]; exact ha.symm))⟩⟩
    have eq := congrArg card nbr
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,full v hv] at eq
    have := low v
    omega
  apply (card_le_card cover).trans
  refine Finset.card_biUnion_le_card_mul X hood (D+1) (fun u _ => ?_)
  have cap := card_insert_le u (H.neighborFinset u)
  rw [card_neighborFinset_eq_degree] at cap
  exact cap.trans (Nat.add_le_add_right (hd u) 1)

/-- Leave a set of components intact to supply the full-degree vertices for the shifts
of the others. The components that are cut cover the width of the top layer. -/
def HasComponentReserve {N : ℕ} (G : SimpleGraph (Fin N)) (D W : ℕ)
    (Ks : List (Finset (Fin N))) : Prop :=
  ∃ B ⊆ Ks.toFinset, (Ks.toFinset \ B).Nonempty ∧
    W ≤ ∑ K ∈ Ks.toFinset \ B, (D-bdryDef G D K)/2 ∧
    ∀ K ∈ Ks.toFinset \ B, (K.card/2-1)*(D+1) ≤ ∑ C ∈ B, C.card

/-- An extraction closes whenever the omitted components supply enough degree-D vertices
for the vertex deletions to bridge every selected component. -/
theorem shiftFam_close_of_reserved_components {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hd : ∀ v, G.degree v ≤ D) {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D+1)
    (ih : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    {Ks : List (Finset (Fin N))} (nd : Ks.Nodup) (disj : Ks.Pairwise Disjoint)
    (comp : ∀ K ∈ Ks, OddDegDComp G D K)
    (reserve : HasComponentReserve G D (layerW (shiftFam n m d S k) (D+1)) Ks) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨B,sub,nonempty,budget,size⟩ := reserve
  let L := Ks.filter (fun C => C ∉ B)
  have ls : L.Sublist Ks := List.filter_sublist
  have ndL := nd.sublist ls
  have disjL := disj.sublist ls
  have cs (K) (hk : K ∈ L) := comp K (ls.subset hk)
  have members : L.toFinset = Ks.toFinset \ B := by ext K; simp [L]
  have ne : L ≠ [] := by
    obtain ⟨K,hK⟩ := nonempty
    rw [← members,List.mem_toFinset] at hK
    exact List.ne_nil_of_mem hK
  let H := delIntEdgesList G L
  obtain ⟨X,low,_,edges⟩ := greedy_deg_extract H D (by omega)
  have hle : H ≤ G := fun v u ha => ((delIntEdgesList_adj_iff G L v u).mp ha).1
  let V := B.biUnion id
  have full (v) (hv : v ∈ V) : H.degree v = D := by
    obtain ⟨C,hC,hvC⟩ := mem_biUnion.mp hv
    have hc := List.mem_toFinset.mp (sub hC)
    have clean (K) (hK : K ∈ L) : v ∉ K := by
      have h := mem_sdiff.mp (members ▸ List.mem_toFinset.mpr hK)
      exact Finset.disjoint_left.mp (disj.forall hc (ls.subset hK) (fun eq => h.2 (eq ▸ hC))) hvC
    have nbr : H.neighborFinset v = G.neighborFinset v := by
      ext u; simp only [mem_neighborFinset]
      exact ⟨fun ha => hle ha,fun ha => (delIntEdgesList_adj_iff G L v u).mpr
        ⟨ha,fun K hK both => clean K hK both.1⟩⟩
    simpa only [card_neighborFinset_eq_degree,(comp C hc).hdeg_G v hvC] using congrArg card nbr
  have pair : (B : Set (Finset (Fin N))).PairwiseDisjoint id := fun C hc K hk neq =>
    disj.forall (List.mem_toFinset.mp (sub hc)) (List.mem_toFinset.mp (sub hk)) neq
  have bound := full_degree_count_of_cover (by omega : 1 ≤ D)
    (fun v => (degree_le_of_le (v:=v) hle).trans (hd v)) low V full
  change (B.biUnion id).card ≤ _ at bound
  rw [card_biUnion pair] at bound
  refine shiftFam_vd_shift_close_of_wtop_le hD hn hm hS hG hell ih L ndL disjL ne cs ?_ ?_ X edges ?_
  · rw [delIntEdgesList_edges_sum G L disjL]
    congr 1
    simp only [← List.sum_toFinset _ ndL,Finset.mul_sum,← Finset.sum_add_distrib]
    exact sum_congr rfl (fun K hk => oddDegDComp_edges (cs K (List.mem_toFinset.mp hk)))
  · rw [← List.sum_toFinset _ ndL,members]
    exact budget
  · left
    intro K hk
    have hs := size K (members ▸ List.mem_toFinset.mpr hk)
    have wle := Nat.le_of_mul_le_mul_right (hs.trans bound) (by omega : 0<D+1)
    omega

end Erdos561
