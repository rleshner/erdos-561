module

public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0Layer

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Deterministic Max-Cut on `K*`: there exists `A ⊆ K*` with `A.card ≤ K*.card / 2` such that
every `v ∈ K* \ A` satisfies `2 * degIn G (K* \ A) v ≤ degIn G K* v`. -/
lemma exists_maxCut_half {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    ∃ A ⊆ K, A.card ≤ K.card / 2 ∧ ∀ v ∈ K \ A, 2 * degIn G (K \ A) v ≤ degIn G K v := by
  let cutSz : Finset (Fin N) → ℕ := fun A =>
    ∑ u ∈ A, (Finset.filter (fun w => G.Adj u w) (K \ A)).card
  have hne : K.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset K⟩
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := Finset.exists_max_image K.powerset cutSz hne
  have hA₀_sub : A₀ ⊆ K := Finset.mem_powerset.mp hA₀_mem
  have hcut_symm : ∀ A ⊆ K, cutSz (K \ A) = cutSz A := fun A hA => by
    have h1 : ∀ S T : Finset (Fin N), ∑ u ∈ S, (T.filter (fun w => G.Adj u w)).card =
        ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card := fun S T => by
      rw [Finset.card_filter, Finset.sum_product]; exact Finset.sum_congr rfl (fun _ _ => Finset.card_filter ..)
    dsimp only [cutSz]
    rw [Finset.sdiff_sdiff_eq_self hA, h1, h1]
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩, rfl⟩
  set A := if A₀.card ≤ K.card / 2 then A₀ else K \ A₀
  have hA_sub : A ⊆ K := by dsimp only [A]; split_ifs; exact hA₀_sub; exact Finset.sdiff_subset
  have hA_card : A.card ≤ K.card / 2 := by
    dsimp only [A]; split_ifs with h
    · exact h
    · rw [Finset.card_sdiff_of_subset hA₀_sub]; omega
  have hA_max : ∀ S ⊆ K, cutSz S ≤ cutSz A := fun S hS => by
    have h1 := hA₀_max S (Finset.mem_powerset.mpr hS)
    dsimp only [A]; split_ifs
    · exact h1
    · rw [hcut_symm A₀ hA₀_sub]; exact h1
  refine ⟨A, hA_sub, hA_card, fun v hv => ?_⟩
  have hvK : v ∈ K := (Finset.mem_sdiff.mp hv).1
  have hvNotA : v ∉ A := (Finset.mem_sdiff.mp hv).2
  set A' := insert v A
  have hA'_sub : A' ⊆ K := Finset.insert_subset hvK hA_sub
  have hmax' := hA_max A' hA'_sub
  have hKA'_eq : K \ A' = (K \ A).erase v := by
    ext x; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  have hcut_A' : cutSz A' =
      (cutSz A - (A.filter (fun u => G.Adj u v)).card) + degIn G (K \ A) v := by
    dsimp only [cutSz]
    rw [Finset.sum_insert hvNotA, hKA'_eq]
    have hhead : ((K \ A).erase v).filter (fun w => G.Adj v w) = (K \ A).filter (fun w => G.Adj v w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨(G.ne_of_adj h2).symm, h1⟩, h2⟩⟩
    have htail : ∑ u ∈ A, (((K \ A).erase v).filter (fun w => G.Adj u w)).card +
        (A.filter (fun u => G.Adj u v)).card =
        ∑ u ∈ A, ((K \ A).filter (fun w => G.Adj u w)).card := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases huv : G.Adj u v
      · rw [if_pos huv]
        have hmem : v ∈ (K \ A).filter (fun w => G.Adj u w) := Finset.mem_filter.mpr ⟨hv, huv⟩
        have heq : ((K \ A).erase v).filter (fun w => G.Adj u w) = ((K \ A).filter (fun w => G.Adj u w)).erase v := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_add_one hmem]
      · rw [if_neg huv, add_zero]
        congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun hEq => huv (hEq ▸ h2), h1⟩, h2⟩⟩
    rw [hhead]; change degIn G (K \ A) v + _ = _; omega
  have hdeg_split : degIn G A v + degIn G (K \ A) v = degIn G K v := by
    unfold degIn
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun w h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1))]
    congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩); exact ⟨hA_sub h1, h2⟩; exact ⟨h1, h2⟩
    · intro ⟨h1, h2⟩; by_cases hA : w ∈ A; exact Or.inl ⟨hA, h2⟩; exact Or.inr ⟨⟨h1, hA⟩, h2⟩
  have hsymm_deg : (A.filter (fun u => G.Adj u v)).card = degIn G A v := by
    unfold degIn; congr 1; ext u; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  have hle_sum : (A.filter (fun u => G.Adj u v)).card ≤ cutSz A := by
    dsimp only [cutSz]
    rw [Finset.card_filter]
    exact Finset.sum_le_sum (fun u _ => by
      split_ifs with huv
      · exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩⟩
      · exact Nat.zero_le _)
  omega

/-- Helper: given an antitone list `b` and a subset `J ⊆ Fin b.length` of size `≥ (b.drop W).length`,
produces an injective map `f : Fin (b.drop W).length → Fin b.length` landing in `J` with `(b.drop W)[j] ≤ b[f j]`. -/
lemma exists_inj_drop_ge {b : List ℕ} (hb : b.Pairwise (· ≥ ·)) (W : ℕ)
    (J : Finset (Fin b.length)) (hJ : (b.drop W).length ≤ J.card) :
    ∃ f : Fin (b.drop W).length → Fin b.length,
      Function.Injective f ∧ (∀ j, f j ∈ J) ∧ (∀ j, (b.drop W)[j] ≤ b[f j]) := by
  set L := J.sort (· ≤ ·)
  have hLlen : L.length = J.card := J.length_sort (· ≤ ·)
  have hLstrict : L.Pairwise (· < ·) := by
    have hP := J.pairwise_sort (· ≤ ·)
    have hnd := List.nodup_iff_pairwise_ne.mp (J.sort_nodup (· ≤ ·))
    rw [List.pairwise_iff_getElem] at hP hnd ⊢
    intro p q hp hq hpq; exact lt_of_le_of_ne (hP p q hp hq hpq) (hnd p q hp hq hpq)
  let f : Fin (b.drop W).length → Fin b.length := fun j => L[j.val]'(by omega)
  have hfinj : Function.Injective f := fun j₁ j₂ h => by
    rcases lt_trichotomy j₁.val j₂.val with hlt | hEq | hgt
    · exact absurd h (ne_of_lt (List.pairwise_iff_getElem.mp hLstrict j₁.val j₂.val (by omega) (by omega) hlt))
    · exact Fin.ext hEq
    · exact absurd h.symm (ne_of_lt (List.pairwise_iff_getElem.mp hLstrict j₂.val j₁.val (by omega) (by omega) hgt))
  have hfmem : ∀ j, f j ∈ J := fun j => (J.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hcompl : (Finset.univ \ J).card ≤ W := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
    have := List.length_drop (i := W) (l := b)
    omega
  refine ⟨f, hfinj, hfmem, fun j => ?_⟩
  have hlt_J : (J.filter (fun x : Fin b.length => x.val < (f j).val)).card = j.val := by
    have hEq : J.filter (fun x : Fin b.length => x.val < (f j).val) =
        (Finset.range j.val).attach.image (fun k => L[k.1]'(by have := Finset.mem_range.mp k.2; omega)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨hxJ, hxlt⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((J.mem_sort (· ≤ ·)).mpr hxJ)
        have hkj : k < j.val := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact lt_irrefl _ hxlt
          · have h1 := List.pairwise_iff_getElem.mp hLstrict j.val k (by omega) hk hgt
            exact absurd (lt_trans hxlt h1) (lt_irrefl _)
        exact ⟨k, Finset.mem_range.mpr hkj, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        have hkj := Finset.mem_range.mp hk
        exact ⟨(J.mem_sort (· ≤ ·)).mp (List.getElem_mem _),
          List.pairwise_iff_getElem.mp hLstrict k j.val (by omega) (by omega) hkj⟩
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ h
      have h1 := Finset.mem_range.mp k₁.2; have h2 := Finset.mem_range.mp k₂.2
      rcases lt_trichotomy k₁.1 k₂.1 with hlt | hEq | hgt
      · exact absurd h (ne_of_lt (List.pairwise_iff_getElem.mp hLstrict k₁.1 k₂.1 (by omega) (by omega) hlt))
      · exact Subtype.ext hEq
      · exact absurd h.symm (ne_of_lt (List.pairwise_iff_getElem.mp hLstrict k₂.1 k₁.1 (by omega) (by omega) hgt))
  have hall : (Finset.univ.filter (fun x : Fin b.length => x.val < (f j).val)).card = (f j).val := by
    have hEq : Finset.univ.filter (fun x : Fin b.length => x.val < (f j).val) =
        (Finset.range (f j).val).attach.image
          (fun k => ⟨k.1, lt_trans (Finset.mem_range.mp k.2) (f j).isLt⟩) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
      exact ⟨fun hx => ⟨x.val, Finset.mem_range.mpr hx, Fin.ext rfl⟩,
        fun ⟨k, hk, hx⟩ => by rw [← hx]; exact Finset.mem_range.mp hk⟩
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h))]; simp
  have hsub : Finset.univ.filter (fun x : Fin b.length => x.val < (f j).val) ⊆
      (J.filter (fun x : Fin b.length => x.val < (f j).val)) ∪ (Finset.univ \ J) := fun x hx => by
    by_cases hxJ : x ∈ J
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxJ, (Finset.mem_filter.mp hx).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxJ⟩)
  have hidx_le : (f j).val ≤ W + j.val := by
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _); omega
  have hblen : (b.drop W).length = b.length - W := List.length_drop ..
  have hjlt : W + j.val < b.length := by have := j.isLt; omega
  have heq : (b.drop W)[j] = b[W + j.val]'hjlt := by simp
  rw [heq]
  by_cases hE : (f j).val = W + j.val
  · simp [hE]
  · exact List.pairwise_iff_getElem.mp hb _ _ (f j).isLt hjlt (by omega)

/-- **Combined Matching + Two Star-Forests Excess Bound**:
Given a matching `M` of size `matchingNum H`, a copy `c₁` of `bd` in `H`, and a second
vertex-disjoint family of stars `J₂` in `H` (from `c` via injective `f`), with `2 ≤ T_half`:
`matchingNum H + excessSum bd + ∑ j ∈ J₂, (b'[j] - T_half) ≤ H.edgeSet.ncard + ∑ i : Fin bd.length, (bd[i] - T_half)`. -/
lemma matchingNum_add_two_starForests_le {N T_half : ℕ} (hTh : 2 ≤ T_half)
    {B H : SimpleGraph (Fin N)} {bd b b' : List ℕ} (hbd_pos : ∀ x ∈ bd, 1 ≤ x)
    (c₁ : (starForestL bd).Copy H)
    (c : (starForestL b).Copy B)
    (f : Fin b'.length → Fin b.length) (hfinj : Function.Injective f)
    (hge : ∀ j, b'[j] ≤ b[f j]) (J₂ : Finset (Fin b'.length))
    (hJ₂ : ∀ j ∈ J₂, ∀ l : Fin b[f j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩)) :
    matchingNum H + excessSum bd + ∑ j ∈ J₂, (b'[j] - T_half) ≤
      H.edgeSet.ncard + ∑ i : Fin bd.length, (bd[i] - T_half) := by
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H
  let E₁ : Fin bd.length → Finset (Sym2 (Fin N)) := fun i =>
    (Finset.univ : Finset (Fin bd[i])).image (fun l => s(c₁ ⟨i, 0⟩, c₁ ⟨i, l.succ⟩))
  let E₁_all : Finset (Sym2 (Fin N)) := (Finset.univ : Finset (Fin bd.length)).biUnion E₁
  let E₂ : Fin b'.length → Finset (Sym2 (Fin N)) := fun j =>
    (Finset.univ : Finset (Fin b'[j])).image (fun l =>
      s(c ⟨f j, 0⟩, c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩))
  have hE₁_card : ∀ i, (E₁ i).card = bd[i] := fun i => by
    have hinj : Function.Injective (fun l : Fin bd[i] => s(c₁ ⟨i, 0⟩, c₁ ⟨i, l.succ⟩)) := fun l₁ l₂ h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c₁.injective h2)).2)
      · have h2 := eq_of_heq (Sigma.ext_iff.mp (c₁.injective h1)).2; simp [Fin.ext_iff] at h2
    dsimp only [E₁]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hE₂_card : ∀ j, (E₂ j).card = b'[j] := fun j => by
    have hinj : Function.Injective (fun l : Fin b'[j] =>
        s(c ⟨f j, 0⟩, c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩)) := fun l₁ l₂ h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · have h3 := eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2
        exact Fin.ext (by have := congrArg Fin.val h3; dsimp only at this; omega)
      · have h3 := eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2; simp [Fin.ext_iff] at h3
    dsimp only [E₂]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hE₁_disj : ((Finset.univ : Finset (Fin bd.length)) : Set (Fin bd.length)).PairwiseDisjoint E₁ := by
    intro i₁ _ i₂ _ hne; change Disjoint (E₁ i₁) (E₁ i₂); rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨l₂, _, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
      exact hne (congrArg Sigma.fst (c₁.injective hc.symm))
  have hE₂_disj : (J₂ : Set (Fin b'.length)).PairwiseDisjoint E₂ := by
    intro j₁ _ j₂ _ hne; change Disjoint (E₂ j₁) (E₂ j₂); rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨l₂, _, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
      exact hne (hfinj (congrArg Sigma.fst (c.injective hc.symm)))
  have hE₁_sub : ∀ i, E₁ i ⊆ H.edgeFinset := fun i e he => by
    rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact c₁.toHom.map_rel (starForest_adj_center_leaf (s := bd.length) (n := fun r => bd[r]) i l)
  have hE₂_sub : ∀ j ∈ J₂, E₂ j ⊆ H.edgeFinset := fun j hj e he => by
    rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]; exact hJ₂ j hj ⟨l.val, lt_of_lt_of_le l.isLt (hge j)⟩
  let E₁' : Fin bd.length → Finset (Sym2 (Fin N)) := fun i => E₁ i \ M.edgeFinset
  let E₂' : Fin b'.length → Finset (Sym2 (Fin N)) := fun j => E₂ j \ (E₁_all ∪ M.edgeFinset)
  have hE₁'_disj : ((Finset.univ : Finset (Fin bd.length)) : Set (Fin bd.length)).PairwiseDisjoint E₁' :=
    fun i₁ h1 i₂ h2 hne => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hE₁_disj h1 h2 hne)
  have hE₂'_disj : (J₂ : Set (Fin b'.length)).PairwiseDisjoint E₂' :=
    fun j₁ h1 j₂ h2 hne => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hE₂_disj h1 h2 hne)
  have hdisj_M1 : Disjoint M.edgeFinset (Finset.univ.biUnion E₁') := by
    rw [Finset.disjoint_left]; intro e hM hU
    rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩; exact (Finset.mem_sdiff.mp hi).2 hM
  have hdisj_12 : Disjoint (M.edgeFinset ∪ Finset.univ.biUnion E₁') (J₂.biUnion E₂') := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩
    have hnot := (Finset.mem_sdiff.mp hj).2
    rcases Finset.mem_union.mp h1 with hM | hU
    · exact hnot (Finset.mem_union_right _ hM)
    · rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩
      exact hnot (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_sdiff.mp hi).1⟩))
  have hunion_sub : (M.edgeFinset ∪ Finset.univ.biUnion E₁') ∪ J₂.biUnion E₂' ⊆ H.edgeFinset := by
    intro e he; rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_union.mp h1 with hM | hU
      · rw [SimpleGraph.mem_edgeFinset] at hM ⊢; exact SimpleGraph.edgeSet_mono hMle hM
      · rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩; exact hE₁_sub i (Finset.mem_sdiff.mp hi).1
    · rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hje⟩; exact hE₂_sub j hj (Finset.mem_sdiff.mp hje).1
  have hM_eq : M.edgeFinset.card = matchingNum H := by
    rw [← Set.ncard_coe_finset, M.coe_edgeFinset, hMcard]
  have htot_H : matchingNum H + (∑ i : Fin bd.length, (E₁' i).card) + ∑ j ∈ J₂, (E₂' j).card ≤ H.edgeSet.ncard := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← hM_eq,
        ← Finset.card_biUnion hE₁'_disj, ← Finset.card_union_of_disjoint hdisj_M1,
        ← Finset.card_biUnion hE₂'_disj, ← Finset.card_union_of_disjoint hdisj_12]
    exact Finset.card_le_card hunion_sub
  -- Every star `i` of `c₁` has `(E₁ i ∩ M.edgeFinset).card ≤ 1`!
  have hM_star : ∀ (u : Fin N) (S : Finset (Sym2 (Fin N))),
      (∀ e ∈ S, ∃ v, e = s(u, v)) → (S ∩ M.edgeFinset).card ≤ 1 := fun u S hS => by
    rw [Finset.card_le_one]
    intro e₁ h1 e₂ h2
    obtain ⟨v₁, rfl⟩ := hS e₁ (Finset.mem_inter.mp h1).1
    obtain ⟨v₂, rfl⟩ := hS e₂ (Finset.mem_inter.mp h2).1
    have hm₁ : M.Adj u v₁ := SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp h1).2
    have hm₂ : M.Adj u v₂ := SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp h2).2
    have hdeg1 := hMdeg u
    rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one] at hdeg1
    rw [hdeg1 _ ((mem_neighborFinset ..).mpr hm₁) _ ((mem_neighborFinset ..).mpr hm₂)]
  have hE₁'_ge : ∀ i, bd[i] - 1 ≤ (E₁' i).card := fun i => by
    have h1 := Finset.card_sdiff_add_card_inter (E₁ i) M.edgeFinset
    have h2 := hE₁_card i
    have h3 := hM_star (c₁ ⟨i, 0⟩) (E₁ i) (fun e he => by
      rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩; exact ⟨c₁ ⟨i, l.succ⟩, rfl⟩)
    dsimp only [E₁']; omega
  -- Split `J₂` into `J₂_hit` (center hits a center of `c₁`) and `J₂_miss`!
  set J₂_hit := J₂.filter (fun j => ∃ i : Fin bd.length, c ⟨f j, 0⟩ = c₁ ⟨i, 0⟩)
  set J₂_miss := J₂.filter (fun j => ¬ ∃ i : Fin bd.length, c ⟨f j, 0⟩ = c₁ ⟨i, 0⟩)
  have hmiss_ge : ∀ j ∈ J₂_miss, b'[j] - T_half ≤ (E₂' j).card := fun j hj => by
    have hnot_ctr : ∀ i : Fin bd.length, c ⟨f j, 0⟩ ≠ c₁ ⟨i, 0⟩ := fun i hEq =>
      (Finset.mem_filter.mp hj).2 ⟨i, hEq⟩
    have hE₁_inter_le1 : (E₂ j ∩ E₁_all).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ h1 e₂ h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, rfl⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp h1).2 with ⟨i₁, _, hi₁⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp h2).2 with ⟨i₂, _, hi₂⟩
      rcases Finset.mem_image.mp hi₁ with ⟨k₁, _, heq₁⟩
      rcases Finset.mem_image.mp hi₂ with ⟨k₂, _, heq₂⟩
      have hleaf : ∀ {i : Fin bd.length} {k : Fin bd[i]} {l : Fin b'[j]},
          s(c₁ ⟨i, 0⟩, c₁ ⟨i, k.succ⟩) = s(c ⟨f j, 0⟩, c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩) →
          c₁ ⟨i, k.succ⟩ = c ⟨f j, 0⟩ ∧ c₁ ⟨i, 0⟩ = c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩ := by
        intro i k l hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, h1'⟩
        · exact absurd h0.symm (hnot_ctr i)
        · exact ⟨h1', h0⟩
      obtain ⟨ha1, hb1⟩ := hleaf heq₁
      obtain ⟨ha2, hb2⟩ := hleaf heq₂
      have heq_sig := c₁.injective (ha1.trans ha2.symm)
      have hi_eq : i₁ = i₂ := congrArg Sigma.fst heq_sig
      subst hi_eq
      rw [← hb1, ← hb2]
    have hM_inter_le1 := hM_star (c ⟨f j, 0⟩) (E₂ j) (fun e he => by
      rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩; exact ⟨_, rfl⟩)
    have hsub : E₂ j ∩ (E₁_all ∪ M.edgeFinset) ⊆ (E₂ j ∩ E₁_all) ∪ (E₂ j ∩ M.edgeFinset) := by
      intro e he; simp only [Finset.mem_inter, Finset.mem_union] at he ⊢
      rcases he.2 with h1 | h2; exact Or.inl ⟨he.1, h1⟩; exact Or.inr ⟨he.1, h2⟩
    have hc_inter : (E₂ j ∩ (E₁_all ∪ M.edgeFinset)).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    have hpart := Finset.card_sdiff_add_card_inter (E₂ j) (E₁_all ∪ M.edgeFinset)
    have h2 := hE₂_card j
    dsimp only [E₂']; omega
  -- For `j ∈ J₂_hit`, choose its unique `i_j`!
  have hhit_ex : ∀ j : {j // j ∈ J₂_hit}, ∃ i : Fin bd.length, c ⟨f j.1, 0⟩ = c₁ ⟨i, 0⟩ :=
    fun j => (Finset.mem_filter.mp j.2).2
  choose g hg using hhit_ex
  have hginj : Function.Injective g := fun j₁ j₂ h => by
    have hc : c ⟨f j₁.1, 0⟩ = c ⟨f j₂.1, 0⟩ := by rw [hg j₁, h, ← hg j₂]
    exact Subtype.ext (hfinj (congrArg Sigma.fst (c.injective hc)))
  have hpair_ge : ∀ j : {j // j ∈ J₂_hit},
      (bd[g j] - 1) + (b'[j.1] - T_half) ≤ (E₁' (g j)).card + (E₂' j.1).card + (bd[g j] - T_half) := fun j => by
    set i := g j
    change (bd[i] - 1) + (b'[j.1] - T_half) ≤ (E₁' i).card + (E₂' j.1).card + (bd[i] - T_half)
    have hctr : c ⟨f j.1, 0⟩ = c₁ ⟨i, 0⟩ := hg j
    have hbd_i : 1 ≤ bd[i] := hbd_pos _ (List.getElem_mem _)
    have hE₁_at_u : E₂ j.1 ∩ E₁_all ⊆ E₁ i := by
      intro e he
      rcases Finset.mem_image.mp (Finset.mem_inter.mp he).1 with ⟨l, _, rfl⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp he).2 with ⟨i', _, hi'⟩
      rcases Finset.mem_image.mp hi' with ⟨k, _, hEq⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨_, h1'⟩
      · have hi_eq : i' = i := congrArg Sigma.fst (c₁.injective (h0.trans hctr))
        subst hi_eq; exact hi'
      · have hsig := c₁.injective (h1'.trans hctr)
        have hi_eq : i' = i := congrArg Sigma.fst hsig
        subst hi_eq
        have h2 := eq_of_heq (Sigma.ext_iff.mp hsig).2; simp [Fin.ext_iff] at h2
    have hpart2 := Finset.card_sdiff_add_card_inter (E₂ j.1) (E₁_all ∪ M.edgeFinset)
    have h2c := hE₂_card j.1
    by_cases hMhit : (E₁ i ∩ M.edgeFinset).Nonempty
    · obtain ⟨e0, he0⟩ := hMhit
      rcases Finset.mem_image.mp (Finset.mem_inter.mp he0).1 with ⟨k0, _, rfl⟩
      have hm0 : M.Adj (c₁ ⟨i, 0⟩) (c₁ ⟨i, k0.succ⟩) := SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp he0).2
      have hsub_all : E₂ j.1 ∩ (E₁_all ∪ M.edgeFinset) ⊆ E₁ i := by
        intro e he
        rcases Finset.mem_union.mp (Finset.mem_inter.mp he).2 with h1 | hM
        · exact hE₁_at_u (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1, h1⟩)
        · rcases Finset.mem_image.mp (Finset.mem_inter.mp he).1 with ⟨l, _, rfl⟩
          have hm1 : M.Adj (c₁ ⟨i, 0⟩) (c ⟨f j.1, ⟨l.val + 1, by have := hge j.1; omega⟩⟩) := by
            rw [← hctr]; exact SimpleGraph.mem_edgeFinset.mp hM
          have hdeg1 := hMdeg (c₁ ⟨i, 0⟩)
          rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one] at hdeg1
          have hvEq := hdeg1 _ ((mem_neighborFinset ..).mpr hm1) _ ((mem_neighborFinset ..).mpr hm0)
          rw [hctr, hvEq]; exact (Finset.mem_inter.mp he0).1
      have hc_le : (E₂ j.1 ∩ (E₁_all ∪ M.edgeFinset)).card ≤ bd[i] := by
        rw [← hE₁_card i]; exact Finset.card_le_card hsub_all
      have h1g := hE₁'_ge i
      dsimp only [E₂']; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hMhit
      have hE₁'_full : (E₁' i).card = bd[i] := by
        have h1 := Finset.card_sdiff_add_card_inter (E₁ i) M.edgeFinset
        rw [hMhit, Finset.card_empty, add_zero, hE₁_card i] at h1; exact h1
      have hM_le1 := hM_star (c ⟨f j.1, 0⟩) (E₂ j.1) (fun e he => by
        rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩; exact ⟨_, rfl⟩)
      have hsub : E₂ j.1 ∩ (E₁_all ∪ M.edgeFinset) ⊆ E₁ i ∪ (E₂ j.1 ∩ M.edgeFinset) := by
        intro e he; rcases Finset.mem_union.mp (Finset.mem_inter.mp he).2 with h1 | hM
        · exact Finset.mem_union_left _ (hE₁_at_u (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1, h1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1, hM⟩)
      have hc_le : (E₂ j.1 ∩ (E₁_all ∪ M.edgeFinset)).card ≤ bd[i] + 1 := by
        have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        rw [hE₁_card i] at h1; omega
      dsimp only [E₂']; omega
  -- Aggregate over `I_hit := J₂_hit.attach.image g`, `univ \ I_hit`, `J₂_hit`, and `J₂_miss`!
  set I_hit := J₂_hit.attach.image g
  have hsum_J₂ : ∑ j ∈ J₂, (b'[j] - T_half) =
      (∑ j ∈ J₂_hit, (b'[j] - T_half)) + ∑ j ∈ J₂_miss, (b'[j] - T_half) :=
    (Finset.sum_filter_add_sum_filter_not J₂ _ _).symm
  have hsum_E₂' : ∑ j ∈ J₂, (E₂' j).card =
      (∑ j ∈ J₂_hit, (E₂' j).card) + ∑ j ∈ J₂_miss, (E₂' j).card :=
    (Finset.sum_filter_add_sum_filter_not J₂ _ _).symm
  have hsum_bd_split : ∀ F : Fin bd.length → ℕ,
      ∑ i : Fin bd.length, F i = (∑ i ∈ I_hit, F i) + ∑ i ∈ Finset.univ \ I_hit, F i := fun F => by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun i h1 h2 => (Finset.mem_sdiff.mp h2).2 h1))]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hsum_img : ∀ F : Fin bd.length → ℕ,
      ∑ i ∈ I_hit, F i = ∑ j ∈ J₂_hit.attach, F (g j) := fun F =>
    Finset.sum_image (f := F) (g := g) (fun _ _ _ _ h => hginj h)
  have hsum_hit : (∑ i ∈ I_hit, (bd[i] - 1)) + ∑ j ∈ J₂_hit, (b'[j] - T_half) ≤
      (∑ i ∈ I_hit, (E₁' i).card) + (∑ j ∈ J₂_hit, (E₂' j).card) + ∑ i ∈ I_hit, (bd[i] - T_half) := by
    rw [hsum_img, hsum_img, hsum_img,
        ← Finset.sum_attach J₂_hit (fun j => b'[j] - T_half),
        ← Finset.sum_attach J₂_hit (fun j => (E₂' j).card),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => hpair_ge j)
  have hsum_rem : ∑ i ∈ Finset.univ \ I_hit, (bd[i] - 1) ≤ ∑ i ∈ Finset.univ \ I_hit, (E₁' i).card :=
    Finset.sum_le_sum (fun i _ => hE₁'_ge i)
  have hsum_miss : ∑ j ∈ J₂_miss, (b'[j] - T_half) ≤ ∑ j ∈ J₂_miss, (E₂' j).card :=
    Finset.sum_le_sum hmiss_ge
  have hbd_ex : excessSum bd = ∑ i : Fin bd.length, (bd[i] - 1) := rfl
  have h1 := hsum_bd_split (fun i => bd[i] - 1)
  have h2 := hsum_bd_split (fun i => (E₁' i).card)
  have h3 := hsum_bd_split (fun i => bd[i] - T_half)
  omega

/-- Helper: given Max-Cut `A ⊆ K*` (`A.card ≤ w`) and `1 ≤ w - z` (`z ≤ w`), produces `A' ⊆ K*`
of EXACT size `w - z - 1` such that `(A \ A').card ≤ z + 1` and `(K* \ A') \ (A \ A') ⊆ K* \ A`. -/
private lemma exists_maxCut_exact_A' {N w z : ℕ} (G : SimpleGraph (Fin N)) {K_star : Finset (Fin N)}
    (hK_odd : K_star.card = 2 * w + 1) (hz_lt : z < w) :
    ∃ A A' : Finset (Fin N), A ⊆ K_star ∧ A' ⊆ K_star ∧ A'.card = w - z - 1 ∧
      (A \ A').card ≤ z + 1 ∧
      (∀ v ∈ K_star \ A, 2 * degIn G (K_star \ A) v ≤ degIn G K_star v) := by
  obtain ⟨A, hA_sub, hA_card, hA_cut⟩ := exists_maxCut_half G K_star
  by_cases hle : w - z - 1 ≤ A.card
  · obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hle
    refine ⟨A, A', hA_sub, Finset.Subset.trans hA'_sub hA_sub, hA'_card, ?_, hA_cut⟩
    rw [Finset.card_sdiff_of_subset hA'_sub, hA'_card]; omega
  · push Not at hle
    have hneed : w - z - 1 - A.card ≤ (K_star \ A).card := by
      rw [Finset.card_sdiff_of_subset hA_sub]; omega
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hneed
    have hdisj : Disjoint A E := Finset.disjoint_of_subset_right hE_sub Finset.disjoint_sdiff
    refine ⟨A, A ∪ E, hA_sub, Finset.union_subset hA_sub (Finset.Subset.trans hE_sub Finset.sdiff_subset), ?_, ?_, hA_cut⟩
    · rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega
    · have hempty : A \ (A ∪ E) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
      rw [hempty, Finset.card_empty]; omega

/-- Helper: aggregates Inequality 1 (`c₁ + c₂`) from the Max-Cut Blue copy `c` and `f`. -/
private lemma maxCut_ineq1_aggregate {N D bstar b_max z : ℕ} (hD : 5 ≤ D)
    {B H : SimpleGraph (Fin N)} {b b' : List ℕ}
    (hb'_val : ∀ x ∈ b', 1 ≤ x ∧ x ≤ b_max)
    (c : (starForestL b).Copy B)
    (f : Fin b'.length → Fin b.length) (hfinj : Function.Injective f)
    (hge_size : ∀ j, b'[j] ≤ b[f j])
    (S_U S_Bbdry : Finset (Fin b'.length))
    (hSU_le : S_U.card ≤ z + 1)
    (hSB_sum : ∑ j ∈ S_Bbdry, (b'[j] - D / 2) ≤ bstar)
    (hJ₂_in_H : ∀ j ∈ (((Finset.univ : Finset (Fin b'.length)).filter (fun j => D / 2 < b'[j])) \ S_U) \ S_Bbdry,
      ∀ l : Fin b[f j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩))
    (hcopy : 0 < (b'.drop (2 * z)).length → Nonempty ((starForestL (b'.drop (2 * z))).Copy H)) :
    let T_half := D / 2
    matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (T_half - 1) +
      (z + 1) * (b_max - 1 - T_half) + countGe b' b_max + bstar := by
  intro T_half
  have hTh2 : 2 ≤ T_half := by omega
  set S_half := (Finset.univ : Finset (Fin b'.length)).filter (fun j => T_half < b'[j])
  set J₂ := (S_half \ S_U) \ S_Bbdry
  have hsum_split : ∀ (g : Fin b'.length → ℕ) (S T : Finset (Fin b'.length)),
      ∑ j ∈ S ∩ T, g j + ∑ j ∈ S \ T, g j = ∑ j ∈ S, g j := fun g S T => by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun j h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)), Finset.union_comm, Finset.sdiff_union_inter]
  have hSU_diff : ∀ S : Finset (Fin b'.length), S ⊆ S_U →
      ∑ j ∈ S, (b'[j] - T_half) ≤ (z + 1) * (b_max - 1 - T_half) + countGe b' b_max := fun S hS => by
    have hstep : ∀ j ∈ S, b'[j] - T_half ≤ (b_max - 1 - T_half) + (if b_max ≤ b'[j] then 1 else 0) := fun j _ => by
      have hle := (hb'_val b'[j] (List.getElem_mem _)).2; split_ifs <;> omega
    have hcg : (S.filter (fun j => b_max ≤ b'[j])).card ≤ countGe b' b_max := by
      rw [countGe_eq_card_fin b' b_max]
      exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    calc ∑ j ∈ S, (b'[j] - T_half)
        ≤ ∑ j ∈ S, ((b_max - 1 - T_half) + (if b_max ≤ b'[j] then 1 else 0)) := Finset.sum_le_sum hstep
      _ = S.card * (b_max - 1 - T_half) + (S.filter (fun j => b_max ≤ b'[j])).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole, Nat.cast_id]
      _ ≤ (z + 1) * (b_max - 1 - T_half) + countGe b' b_max :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hS) hSU_le)) hcg
  have hcomb : matchingNum H + excessSum (b'.drop (2 * z)) + ∑ j ∈ J₂, (b'[j] - T_half) ≤
      H.edgeSet.ncard + ∑ i : Fin (b'.drop (2 * z)).length, ((b'.drop (2 * z))[i] - T_half) := by
    by_cases hlen0 : (b'.drop (2 * z)).length = 0
    · have hnil : b'.drop (2 * z) = [] := List.eq_nil_of_length_eq_zero hlen0
      have hex0 : excessSum (b'.drop (2 * z)) = 0 := by rw [hnil]; simp [excessSum]
      have hsum0 : ∑ i : Fin (b'.drop (2 * z)).length, ((b'.drop (2 * z))[i] - T_half) = 0 :=
        Finset.sum_eq_zero (fun i _ => absurd i.isLt (by omega))
      have hstep : ∑ j ∈ J₂, (b'[j] - T_half) ≤ ∑ j ∈ J₂, (b'[j] - 1) :=
        Finset.sum_le_sum (fun j _ => by omega)
      have hstar := matchingNum_add_star_excess_le (H := H) J₂
        (fun j => c ⟨f j, 0⟩) (fun j => b'[j])
        (fun j l => c ⟨f j, ⟨l.val + 1, by have := hge_size j; omega⟩⟩)
        (fun j hj l => hJ₂_in_H j hj ⟨l.val, lt_of_lt_of_le l.isLt (hge_size j)⟩)
        (fun j _ l₁ l₂ h => by
          have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
          exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega))
        (fun j₁ _ j₂ _ hne l₁ l₂ h => by
          rcases Sym2.eq_iff.mp h with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
            exact hne (hfinj (congrArg Sigma.fst (c.injective hc))))
      omega
    · obtain ⟨cb⟩ := hcopy (by omega)
      exact matchingNum_add_two_starForests_le hTh2
        (fun x hx => (hb'_val x (List.mem_of_mem_drop hx)).1) cb c f hfinj hge_size J₂ hJ₂_in_H
  set Top := (Finset.univ : Finset (Fin b'.length)).filter (fun j => j.val < 2 * z)
  set Bot := (Finset.univ : Finset (Fin b'.length)).filter (fun j => ¬ j.val < 2 * z)
  have hbot_bij : ∀ F : ℕ → ℕ, ∑ i : Fin (b'.drop (2 * z)).length, F ((b'.drop (2 * z))[i]) =
      ∑ j ∈ Bot, F (b'[j]) := fun F => by
    have hlen : (b'.drop (2 * z)).length = b'.length - 2 * z := List.length_drop ..
    refine Finset.sum_bij (fun i _ => ⟨2 * z + i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
    · intro j hj
      have hjge : 2 * z ≤ j.val := by have := (Finset.mem_filter.mp hj).2; omega
      exact ⟨⟨j.val - 2 * z, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro i _; simp
  have hex_split : excessSum b' = (∑ j ∈ Top, (b'[j] - 1)) + excessSum (b'.drop (2 * z)) := by
    unfold excessSum
    rw [hbot_bij (fun x => x - 1)]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b'.length => j.val < 2 * z) (fun j => b'[j] - 1)).symm
  have hdiff_split : ∑ j : Fin b'.length, (b'[j] - T_half) =
      (∑ j ∈ Top, (b'[j] - T_half)) + ∑ i : Fin (b'.drop (2 * z)).length, ((b'.drop (2 * z))[i] - T_half) := by
    rw [hbot_bij (fun x => x - T_half)]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b'.length => j.val < 2 * z) (fun j => b'[j] - T_half)).symm
  have hdiff_half : ∑ j : Fin b'.length, (b'[j] - T_half) = ∑ j ∈ S_half, (b'[j] - T_half) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b'.length => T_half < b'[j]) (fun j => b'[j] - T_half)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin b'.length => ¬ T_half < b'[j]), (b'[j] - T_half) = 0 :=
      Finset.sum_eq_zero (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
    rw [h0, add_zero]
  have hp1 := hsum_split (fun j => b'[j] - T_half) S_half S_U
  have hp2 : ∑ j ∈ (S_half \ S_U) ∩ S_Bbdry, (b'[j] - T_half) + ∑ j ∈ J₂, (b'[j] - T_half) =
      ∑ j ∈ S_half \ S_U, (b'[j] - T_half) := hsum_split (fun j => b'[j] - T_half) (S_half \ S_U) S_Bbdry
  have hSU_bd := hSU_diff (S_half ∩ S_U) Finset.inter_subset_right
  have hSB_bd : ∑ j ∈ (S_half \ S_U) ∩ S_Bbdry, (b'[j] - T_half) ≤ bstar :=
    le_trans (Finset.sum_le_sum_of_subset Finset.inter_subset_right) hSB_sum
  have hTop_card : Top.card ≤ 2 * z := by
    have hsub : Top.image (fun j : Fin b'.length => j.val) ⊆ Finset.range (2 * z) := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc; exact hc
  have hTop_bd : ∑ j ∈ Top, (b'[j] - 1) ≤ 2 * z * (T_half - 1) + ∑ j ∈ Top, (b'[j] - T_half) := by
    calc ∑ j ∈ Top, (b'[j] - 1)
        ≤ ∑ j ∈ Top, ((T_half - 1) + (b'[j] - T_half)) := Finset.sum_le_sum (fun j _ => by omega)
      _ = Top.card * (T_half - 1) + ∑ j ∈ Top, (b'[j] - T_half) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * z * (T_half - 1) + ∑ j ∈ Top, (b'[j] - T_half) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hTop_card) _
  omega

/-- Helper: vertex capacity on `J_in := {j | c ⟨f j, 0⟩ ∈ K* \ A'}` (`∑_{j ∈ J_in} (b'[j] + 1) ≤ w + z + 2 + bstar`). -/
private lemma maxCut_Jin_cap_le {N w bstar z : ℕ}
    {G B H : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))} {K_star A' : Finset (Fin N)}
    (hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar)
    (hKA'_card : (K_star \ A').card = w + z + 2)
    {b b' : List ℕ} (c : (starForestL b).Copy B)
    (f : Fin b'.length → Fin b.length) (hfinj : Function.Injective f)
    (hge_size : ∀ j, b'[j] ≤ b[f j])
    (hH_le : ∀ {x y}, H.Adj x y → (delIntEdgesList G Ks).Adj x y)
    (hJrem_edge : ∀ j : Fin b'.length, ∀ l : Fin b[f j],
      (c ⟨f j, 0⟩ ∈ K_star \ A' ∧ c ⟨f j, l.succ⟩ ∈ K_star \ A') ∨ H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩)) :
    ∑ j ∈ (Finset.univ : Finset (Fin b'.length)).filter (fun j => c ⟨f j, 0⟩ ∈ K_star \ A'), (b'[j] + 1) ≤
      w + z + 2 + bstar := by
  set J_in := (Finset.univ : Finset (Fin b'.length)).filter (fun j => c ⟨f j, 0⟩ ∈ K_star \ A')
  let V_in : Fin b'.length → Finset (Fin N) := fun j =>
    insert (c ⟨f j, 0⟩) (((Finset.univ : Finset (Fin b[f j])).filter (fun l => c ⟨f j, l.succ⟩ ∈ K_star \ A')).image (fun l => c ⟨f j, l.succ⟩))
  let E_out : Fin b'.length → Finset (Fin N) := fun j =>
    ((Finset.univ : Finset (Fin b[f j])).filter (fun l => c ⟨f j, l.succ⟩ ∉ K_star \ A')).image (fun l => c ⟨f j, l.succ⟩)
  have hinj_lf : ∀ j, Function.Injective (fun l : Fin b[f j] => c ⟨f j, l.succ⟩) := fun j _ _ h =>
    Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hVin_sub : J_in.biUnion V_in ⊆ K_star \ A' := by
    intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨j, hj, hvj⟩
    rcases Finset.mem_insert.mp hvj with rfl | h2
    · exact (Finset.mem_filter.mp hj).2
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
  have hVin_disj : (J_in : Set (Fin b'.length)).PairwiseDisjoint V_in := by
    intro j₁ _ j₂ _ hne; change Disjoint (V_in j₁) (V_in j₂); rw [Finset.disjoint_left]
    intro v h1 h2
    have hg : ∀ j, v ∈ V_in j → ∃ l : Fin (b[f j] + 1), c ⟨f j, l⟩ = v := fun j hv => by
      rcases Finset.mem_insert.mp hv with rfl | h'
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l₁, hl₁⟩ := hg j₁ h1; obtain ⟨l₂, hl₂⟩ := hg j₂ h2
    exact hne (hfinj (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm))))
  have hsum_in : ∑ j ∈ J_in, (V_in j).card ≤ w + z + 2 := by
    rw [← hKA'_card, ← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
  have hEout_le : ∀ j ∈ J_in, (E_out j).card ≤ (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := fun j _ => by
    rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w' hw' => ?_)
    rcases Finset.mem_image.mp hw' with ⟨l, hl, rfl⟩
    rw [mem_neighborFinset]
    rcases hJrem_edge j l with ⟨_, hcl⟩ | hH
    · exact absurd hcl (Finset.mem_filter.mp hl).2
    · exact hH_le hH
  have hsum_out : ∑ j ∈ J_in, (E_out j).card ≤ bstar := by
    have hinj_c : Function.Injective (fun j : Fin b'.length => c ⟨f j, 0⟩) :=
      fun j₁ j₂ h => hfinj (congrArg Sigma.fst (c.injective h))
    calc ∑ j ∈ J_in, (E_out j).card
        ≤ ∑ j ∈ J_in, (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := Finset.sum_le_sum hEout_le
      _ = ∑ v ∈ J_in.image (fun j => c ⟨f j, 0⟩), (delIntEdgesList G Ks).degree v := by
            rw [Finset.sum_image (f := fun v => (delIntEdgesList G Ks).degree v)
              (g := fun j : Fin b'.length => c ⟨f j, 0⟩) (fun _ _ _ _ h => hinj_c h)]
      _ ≤ ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v :=
            Finset.sum_le_sum_of_subset (fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).2).1)
      _ ≤ bstar := hK_bdry
  have hper : ∀ j ∈ J_in, b'[j] + 1 ≤ (V_in j).card + (E_out j).card := fun j _ => by
    have hnot0 : c ⟨f j, 0⟩ ∉ ((Finset.univ : Finset (Fin b[f j])).filter (fun l => c ⟨f j, l.succ⟩ ∈ K_star \ A')).image (fun l => c ⟨f j, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
    have hVc : (V_in j).card = 1 + ((Finset.univ : Finset (Fin b[f j])).filter (fun l => c ⟨f j, l.succ⟩ ∈ K_star \ A')).card := by
      dsimp only [V_in]; rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (hinj_lf j)]; omega
    have hEc : (E_out j).card = ((Finset.univ : Finset (Fin b[f j])).filter (fun l => c ⟨f j, l.succ⟩ ∉ K_star \ A')).card := by
      dsimp only [E_out]; rw [Finset.card_image_of_injective _ (hinj_lf j)]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[f j])))
      (p := fun l => c ⟨f j, l.succ⟩ ∈ K_star \ A')
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hge := hge_size j; omega
  calc ∑ j ∈ J_in, (b'[j] + 1) ≤ ∑ j ∈ J_in, ((V_in j).card + (E_out j).card) := Finset.sum_le_sum hper
    _ = (∑ j ∈ J_in, (V_in j).card) + ∑ j ∈ J_in, (E_out j).card := Finset.sum_add_distrib
    _ ≤ w + z + 2 + bstar := Nat.add_le_add hsum_in hsum_out

/-- Helper: aggregates Inequality 2 (`|K* \ A'| = w + z + 2` vertex capacity) from the Max-Cut Blue copy `c` and `f`. -/
private lemma maxCut_ineq2_aggregate {N D w bstar b_max z : ℕ} (hD : 5 ≤ D)
    {G B H : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))} {K_star A' : Finset (Fin N)}
    (hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar)
    (hKA'_card : (K_star \ A').card = w + z + 2)
    {b b' : List ℕ} (hb'_val : ∀ x ∈ b', 1 ≤ x ∧ x ≤ b_max)
    (c : (starForestL b).Copy B)
    (f : Fin b'.length → Fin b.length) (hfinj : Function.Injective f)
    (hge_size : ∀ j, b'[j] ≤ b[f j])
    (hH_le : ∀ {x y}, H.Adj x y → (delIntEdgesList G Ks).Adj x y)
    (hJrem_edge : ∀ j : Fin b'.length, ∀ l : Fin b[f j],
      (c ⟨f j, 0⟩ ∈ K_star \ A' ∧ c ⟨f j, l.succ⟩ ∈ K_star \ A') ∨ H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩))
    (S_U S_Bbdry : Finset (Fin b'.length))
    (hSU_le : S_U.card ≤ z + 1)
    (hSB_sum : ∑ j ∈ S_Bbdry, (b'[j] - D / 2) ≤ bstar)
    (hJ₂_in_H : ∀ j ∈ (((Finset.univ : Finset (Fin b'.length)).filter (fun j => D / 2 < b'[j])) \ S_U) \ S_Bbdry,
      ∀ l : Fin b[f j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩)) :
    let T_half := D / 2
    (T_half + 1) * (matchingNum H + excessSum b') ≤ (T_half + 1) * H.edgeSet.ncard +
      2 * (z + 1) * (b_max - 1 - T_half) + 2 * countGe b' b_max +
      2 * bstar + (T_half - 1) * (w + z + 2 + bstar) := by
  intro T_half
  set S_half := (Finset.univ : Finset (Fin b'.length)).filter (fun j => T_half < b'[j])
  set J₂ := (S_half \ S_U) \ S_Bbdry
  set J_in := (Finset.univ : Finset (Fin b'.length)).filter (fun j => c ⟨f j, 0⟩ ∈ K_star \ A')
  set J_out := (Finset.univ : Finset (Fin b'.length)).filter (fun j => c ⟨f j, 0⟩ ∉ K_star \ A')
  have hsum_split : ∀ (g : Fin b'.length → ℕ) (S T : Finset (Fin b'.length)),
      ∑ j ∈ S ∩ T, g j + ∑ j ∈ S \ T, g j = ∑ j ∈ S, g j := fun g S T => by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun j h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)), Finset.union_comm, Finset.sdiff_union_inter]
  have hSU_diff : ∀ S : Finset (Fin b'.length), S ⊆ S_U →
      ∑ j ∈ S, (b'[j] - T_half) ≤ (z + 1) * (b_max - 1 - T_half) + countGe b' b_max := fun S hS => by
    have hstep : ∀ j ∈ S, b'[j] - T_half ≤ (b_max - 1 - T_half) + (if b_max ≤ b'[j] then 1 else 0) := fun j _ => by
      have hle := (hb'_val b'[j] (List.getElem_mem _)).2; split_ifs <;> omega
    have hcg : (S.filter (fun j => b_max ≤ b'[j])).card ≤ countGe b' b_max := by
      rw [countGe_eq_card_fin b' b_max]
      exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    calc ∑ j ∈ S, (b'[j] - T_half)
        ≤ ∑ j ∈ S, ((b_max - 1 - T_half) + (if b_max ≤ b'[j] then 1 else 0)) := Finset.sum_le_sum hstep
      _ = S.card * (b_max - 1 - T_half) + (S.filter (fun j => b_max ≤ b'[j])).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole, Nat.cast_id]
      _ ≤ (z + 1) * (b_max - 1 - T_half) + countGe b' b_max :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hS) hSU_le)) hcg
  have hJin_cap : ∑ j ∈ J_in, (b'[j] + 1) ≤ w + z + 2 + bstar :=
    maxCut_Jin_cap_le hK_bdry hKA'_card c f hfinj hge_size hH_le hJrem_edge
  set J_in_H := ((J_in \ S_U) \ S_Bbdry) ∩ S_half
  set J_H := J_out ∪ J_in_H
  set J_K := J_in \ J_in_H
  have hJH_H : matchingNum H + ∑ j ∈ J_H, (b'[j] - 1) ≤ H.edgeSet.ncard :=
    matchingNum_add_star_excess_le (H := H) J_H
      (fun j => c ⟨f j, 0⟩) (fun j => b'[j])
      (fun j l => c ⟨f j, ⟨l.val + 1, by have := hge_size j; omega⟩⟩)
      (fun j hj l => by
        rcases Finset.mem_union.mp hj with ho | hi
        · have hnot : c ⟨f j, 0⟩ ∉ K_star \ A' := (Finset.mem_filter.mp ho).2
          rcases hJrem_edge j ⟨l.val, lt_of_lt_of_le l.isLt (hge_size j)⟩ with ⟨hc0, _⟩ | hH
          · exact absurd hc0 hnot
          · exact hH
        · have hj2 : j ∈ J₂ := Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).2, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).1).2⟩,
             (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).2⟩
          exact hJ₂_in_H j hj2 ⟨l.val, lt_of_lt_of_le l.isLt (hge_size j)⟩)
      (fun j _ l₁ l₂ h => by
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
        exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega))
      (fun j₁ _ j₂ _ hne l₁ l₂ h => by
        rcases Sym2.eq_iff.mp h with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
          exact hne (hfinj (congrArg Sigma.fst (c.injective hc))))
  have hex_JK_JH : excessSum b' = (∑ j ∈ J_K, (b'[j] - 1)) + ∑ j ∈ J_H, (b'[j] - 1) := by
    unfold excessSum
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun j h1 h2 => by
      rcases Finset.mem_union.mp h2 with ho | hi
      · exact (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      · exact (Finset.mem_sdiff.mp h1).2 hi))]
    congr 1; ext j
    simp only [Finset.mem_univ, true_iff, Finset.mem_union]
    by_cases h1 : c ⟨f j, 0⟩ ∈ K_star \ A'
    · by_cases h2 : j ∈ J_in_H
      · exact Or.inr (Finset.mem_union_right _ h2)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩)
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
  have hJK_cap : ∑ j ∈ J_K, (b'[j] + 1) ≤ w + z + 2 + bstar :=
    le_trans (Finset.sum_le_sum_of_subset Finset.sdiff_subset) hJin_cap
  have hJK_step : (T_half + 1) * ∑ j ∈ J_K, (b'[j] - 1) ≤
      (T_half - 1) * (∑ j ∈ J_K, (b'[j] + 1)) + 2 * ∑ j ∈ J_K, (b'[j] - T_half) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => by
      have hpos := (hb'_val b'[j] (List.getElem_mem _)).1
      nlinarith [Nat.sub_add_cancel (show 1 ≤ T_half by omega), Nat.sub_add_cancel hpos,
                 Nat.le_add_of_sub_le (le_refl (b'[j] - T_half))])
  have hJK_lo0 : ∑ j ∈ (J_K \ S_U) \ S_Bbdry, (b'[j] - T_half) = 0 :=
    Finset.sum_eq_zero (fun j hj => by
      by_contra hpos
      have hj_in : j ∈ J_in := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1).1
      have hj_notH : j ∉ J_in_H := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1).2
      have hj_notU : j ∉ S_U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
      have hj_notB : j ∉ S_Bbdry := (Finset.mem_sdiff.mp hj).2
      exact hj_notH (Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hj_in, hj_notU⟩, hj_notB⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩))
  have hkp1 := hsum_split (fun j => b'[j] - T_half) J_K S_U
  have hkp2 := hsum_split (fun j => b'[j] - T_half) (J_K \ S_U) S_Bbdry
  have hJK_U := hSU_diff (J_K ∩ S_U) Finset.inter_subset_right
  have hJK_B : ∑ j ∈ (J_K \ S_U) ∩ S_Bbdry, (b'[j] - T_half) ≤ bstar :=
    le_trans (Finset.sum_le_sum_of_subset Finset.inter_subset_right) hSB_sum
  nlinarith

/-- Helper: sets up `S_U`, `S_Bbdry`, `hSB_sum`, `hJ₂_in_H` and dispatches to `maxCut_ineq1_aggregate`
and `maxCut_ineq2_aggregate`. -/
private lemma maxCut_combined_aggregate {N D w bstar b_max z : ℕ} (hD : 5 ≤ D)
    {G B H : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))} {K_star A A' : Finset (Fin N)}
    (hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar)
    (hKA'_card : (K_star \ A').card = w + z + 2)
    {b b' : List ℕ} (hb'_val : ∀ x ∈ b', 1 ≤ x ∧ x ≤ b_max)
    (c : (starForestL b).Copy B)
    (f : Fin b'.length → Fin b.length) (hfinj : Function.Injective f)
    (hge_size : ∀ j, b'[j] ≤ b[f j])
    (hH_le : ∀ {x y}, H.Adj x y → (delIntEdgesList G Ks).Adj x y)
    (hJrem_edge : ∀ j : Fin b'.length, ∀ l : Fin b[f j],
      (c ⟨f j, 0⟩ ∈ K_star \ A' ∧ c ⟨f j, l.succ⟩ ∈ K_star \ A') ∨ H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩))
    (J_U : Finset (Fin b.length)) (hJU_le : J_U.card ≤ z + 1)
    (hcenter_in_B : ∀ j : Fin b'.length, f j ∉ J_U →
        (∀ l : Fin b[f j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩)) ∨
        (c ⟨f j, 0⟩ ∈ K_star \ A ∧ b[f j] ≤ (D + (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩)) / 2)) :
    let T_half := D / 2
    ((0 < (b'.drop (2 * z)).length → Nonempty ((starForestL (b'.drop (2 * z))).Copy H)) →
      matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (T_half - 1) +
      (z + 1) * (b_max - 1 - T_half) + countGe b' b_max + bstar) ∧
    ((T_half + 1) * (matchingNum H + excessSum b') ≤ (T_half + 1) * H.edgeSet.ncard +
      2 * (z + 1) * (b_max - 1 - T_half) + 2 * countGe b' b_max +
      2 * bstar + (T_half - 1) * (w + z + 2 + bstar)) := by
  intro T_half
  set S_U := (Finset.univ : Finset (Fin b'.length)).filter (fun j => f j ∈ J_U)
  have hSU_le : S_U.card ≤ z + 1 := by
    have hsub : S_U.image f ⊆ J_U := fun i hi => by
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj] at hc; omega
  set S_Bbdry := (Finset.univ : Finset (Fin b'.length)).filter (fun j =>
    f j ∉ J_U ∧ c ⟨f j, 0⟩ ∈ K_star \ A ∧
    1 ≤ (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩))
  have hSB_per : ∀ j ∈ S_Bbdry, b'[j] - T_half ≤ (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := fun j hj => by
    have hj_notU : f j ∉ J_U := (Finset.mem_filter.mp hj).2.1
    have hj_deg1 : 1 ≤ (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := (Finset.mem_filter.mp hj).2.2.2
    have hge := hge_size j
    rcases hcenter_in_B j hj_notU with hH | ⟨_, hble⟩
    · have hle_deg : b[f j] ≤ (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := by
        rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
        have hinj : Function.Injective (fun l : Fin b[f j] => c ⟨f j, l.succ⟩) :=
          fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hsub : (Finset.univ : Finset (Fin b[f j])).image (fun l => c ⟨f j, l.succ⟩) ⊆
            (delIntEdgesList G Ks).neighborFinset (c ⟨f j, 0⟩) := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          exact (mem_neighborFinset ..).mpr (hH_le (hH l))
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
      omega
    · omega
  have hSB_sum : ∑ j ∈ S_Bbdry, (b'[j] - T_half) ≤ bstar := by
    have hinj_c : Function.Injective (fun j : Fin b'.length => c ⟨f j, 0⟩) :=
      fun j₁ j₂ h => hfinj (congrArg Sigma.fst (c.injective h))
    calc ∑ j ∈ S_Bbdry, (b'[j] - T_half)
        ≤ ∑ j ∈ S_Bbdry, (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := Finset.sum_le_sum hSB_per
      _ = ∑ v ∈ S_Bbdry.image (fun j => c ⟨f j, 0⟩), (delIntEdgesList G Ks).degree v := by
            rw [Finset.sum_image (f := fun v => (delIntEdgesList G Ks).degree v)
              (g := fun j : Fin b'.length => c ⟨f j, 0⟩) (fun _ _ _ _ h => hinj_c h)]
      _ ≤ ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v :=
            Finset.sum_le_sum_of_subset (fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).2.2.1).1)
      _ ≤ bstar := hK_bdry
  have hJ₂_in_H : ∀ j ∈ (((Finset.univ : Finset (Fin b'.length)).filter (fun j => T_half < b'[j])) \ S_U) \ S_Bbdry,
      ∀ l : Fin b[f j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩) := fun j hj => by
    have hj_half := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1).2
    have hj_notU : f j ∉ J_U := fun hm =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    have hj_notB : j ∉ S_Bbdry := (Finset.mem_sdiff.mp hj).2
    rcases hcenter_in_B j hj_notU with hH | ⟨hc0B, hble⟩
    · exact hH
    · exfalso
      have hdeg0 : (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) = 0 := by
        by_contra hpos
        exact hj_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_notU, hc0B, by omega⟩)
      have hge := hge_size j
      rw [hdeg0, add_zero] at hble; omega
  exact ⟨fun hcopy => maxCut_ineq1_aggregate hD hb'_val c f hfinj hge_size S_U S_Bbdry hSU_le hSB_sum hJ₂_in_H hcopy,
         maxCut_ineq2_aggregate hD hK_bdry hKA'_card hb'_val c f hfinj hge_size hH_le hJrem_edge S_U S_Bbdry hSU_le hSB_sum hJ₂_in_H⟩

/-- Core Max-Cut + Super-Isolation bounds: Inequality 1 needs `hcopy`, Inequality 2 is unconditional! -/
theorem maxCut_kstar_core {N D w bstar b_max z : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    (hK_deg : ∀ v ∈ K_star, G.degree v ≤ D)
    (hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hs_eq : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length = w - z)
    (hz_lt : z < w)
    (hb_le : ∀ x ∈ b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), x ≤ b_max) :
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let T_half := D / 2
    ((0 < (b'.drop (2 * z)).length → Nonempty ((starForestL (b'.drop (2 * z))).Copy H)) →
      matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (T_half - 1) +
      (z + 1) * (b_max - 1 - T_half) + countGe b' b_max + bstar) ∧
    ((T_half + 1) * (matchingNum H + excessSum b') ≤ (T_half + 1) * H.edgeSet.ncard +
      2 * (z + 1) * (b_max - 1 - T_half) + 2 * countGe b' b_max +
      2 * bstar + (T_half - 1) * (w + z + 2 + bstar)) := by
  intro W₂ b' H T_half
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨A, A', hA_sub, hA'_sub, hA'_card, hU_card, hA_cut⟩ := exists_maxCut_exact_A' G hK_odd hz_lt
  set U := A \ A'
  have hKA'_card : (K_star \ A').card = w + z + 2 := by
    rw [Finset.card_sdiff_of_subset hA'_sub, hK_odd, hA'_card]; omega
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ A' ∨ y ∈ A')))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨C, hC, hx, hy⟩ => Or.inl ⟨C, hC, hy, hx⟩)
        (fun ⟨hx, hy, hA⟩ => Or.inr ⟨hy, hx, hA.symm⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with hred | hblue
  · exfalso
    obtain ⟨c⟩ := hred
    let RK₁ : SimpleGraph (Fin N) :=
      { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_A' := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ A')
    have hIK₁_le : I_K₁.card ≤ W₁ := by convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIA'_le : I_A'.card ≤ A'.card := stars_touching_le_card c A'
    have hall : (Finset.univ : Finset (Fin a.length)) ⊆ I_K₁ ∪ I_A' := fun i _ => by
      have hpos : 0 < a[i] := isValidSeq_pos ha i
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i ⟨0, hpos⟩)
      rcases hRadj.2 with hK1 | ⟨_, _, h0 | h1⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, hpos⟩, hRadj, hK1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩, h1⟩)
    have hc := le_trans (Finset.card_le_card hall) (Finset.card_union_le I_K₁ I_A')
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hlen_a : a.length - W₁ = w - z := by simpa [W₁, List.length_drop] using hs_eq
    have hpos_a' : 1 ≤ a.length - W₁ := by simpa [W₁, List.length_drop] using hs_pos
    omega
  · obtain ⟨c⟩ := hblue
    set B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    have hIK₂_le : I_K₂.card ≤ W₂ := by convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    set J_rem := Finset.univ \ (I_K₂ ∪ I_X)
    have hJrem_card : b'.length ≤ J_rem.card := by
      have h1 : (I_K₂ ∪ I_X).card ≤ W₂ + X.card := le_trans (Finset.card_union_le _ _) (by omega)
      have h2 : J_rem.card + (I_K₂ ∪ I_X).card = b.length := by
        simpa [J_rem] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_X))
      rw [List.length_drop]; omega
    have hJrem_edge : ∀ i ∈ J_rem, ∀ l : Fin b[i],
        (c ⟨i, 0⟩ ∈ K_star \ A' ∧ c ⟨i, l.succ⟩ ∈ K_star \ A') ∨ H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      intro i hi l
      have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotX : i ∉ I_X := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
      · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
      · left
        have h0n : c ⟨i, 0⟩ ∉ A' := fun hm => hBadj.2 ⟨hBadj.1, Or.inr ⟨h2.1, h2.2, Or.inl hm⟩⟩
        have hln : c ⟨i, l.succ⟩ ∉ A' := fun hm => hBadj.2 ⟨hBadj.1, Or.inr ⟨h2.1, h2.2, Or.inr hm⟩⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨h2.1, h0n⟩, Finset.mem_sdiff.mpr ⟨h2.2, hln⟩⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
      · rcases h4 with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotX
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotX
      · exact Or.inr h5
    set J_U := J_rem.filter (fun i => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U)
    have hJU_le : J_U.card ≤ U.card := by
      have hsub : J_U ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U) :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact le_trans (Finset.card_le_card hsub) (stars_touching_le_card c U)
    have hcenter_in_B : ∀ i ∈ J_rem \ J_U,
        (∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) ∨
        (c ⟨i, 0⟩ ∈ K_star \ A ∧ b[i] ≤ (D + (delIntEdgesList G Ks).degree (c ⟨i, 0⟩)) / 2) := by
      intro i hi
      have hi_rem := (Finset.mem_sdiff.mp hi).1
      have hnotU : ∀ l : Fin (b[i] + 1), c ⟨i, l⟩ ∉ U := fun l hl =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, l, hl⟩)
      by_cases hc0B : c ⟨i, 0⟩ ∈ K_star \ A
      · right
        refine ⟨hc0B, ?_⟩
        have hc0K : c ⟨i, 0⟩ ∈ K_star := (Finset.mem_sdiff.mp hc0B).1
        have hleaf_in : ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star \ A)).card ≤
            degIn G (K_star \ A) (c ⟨i, 0⟩) := by
          unfold degIn
          have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
          rw [← Finset.card_image_of_injective _ hinj]
          refine Finset.card_le_card (fun w hw => ?_)
          rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).2,
            (c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)).1⟩
        have hleaf_out : ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star \ A)).card ≤
            (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
          rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
          have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
          rw [← Finset.card_image_of_injective _ hinj]
          refine Finset.card_le_card (fun w hw => ?_)
          rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
          rw [mem_neighborFinset]
          rcases hJrem_edge i hi_rem l with ⟨_, hcl⟩ | hH
          · exfalso
            have hclK : c ⟨i, l.succ⟩ ∈ K_star := (Finset.mem_sdiff.mp hcl).1
            have hclNotA' : c ⟨i, l.succ⟩ ∉ A' := (Finset.mem_sdiff.mp hcl).2
            have hclNotA : c ⟨i, l.succ⟩ ∉ A := fun hm => hnotU l.succ (Finset.mem_sdiff.mpr ⟨hm, hclNotA'⟩)
            exact (Finset.mem_filter.mp hl).2 (Finset.mem_sdiff.mpr ⟨hclK, hclNotA⟩)
          · exact (deleteVertsEdges_le _ _) hH
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[i])))
          (p := fun l => c ⟨i, l.succ⟩ ∈ K_star \ A)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hcut := hA_cut (c ⟨i, 0⟩) hc0B
        have hdeg_sum : degIn G K_star (c ⟨i, 0⟩) + (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) ≤ D := by
          rw [degIn_eq_card_nbrIn, ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree,
              ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun w h1 h2 => by
                have hwK := (Finset.mem_filter.mp h1).1
                have hadj := (delIntEdgesList_adj_iff G Ks _ _).mp ((mem_neighborFinset ..).mp h2)
                exact hadj.2 K_star hK ⟨hc0K, hwK⟩))]
          have hsub : nbrIn G K_star (c ⟨i, 0⟩) ∪ (delIntEdgesList G Ks).neighborFinset (c ⟨i, 0⟩) ⊆
              G.neighborFinset (c ⟨i, 0⟩) := fun w hw => by
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact (mem_neighborFinset ..).mpr (Finset.mem_filter.mp h1).2
            · exact (mem_neighborFinset ..).mpr (delIntEdgesList_le G Ks ((mem_neighborFinset ..).mp h2))
          have hc := Finset.card_le_card hsub
          exact le_trans hc (by rw [G.card_neighborFinset_eq_degree]; exact hK_deg _ hc0K)
        omega
      · left; intro l
        rcases hJrem_edge i hi_rem l with ⟨hc0, _⟩ | hH
        · exfalso
          have hc0K := (Finset.mem_sdiff.mp hc0).1
          have hc0NotA' := (Finset.mem_sdiff.mp hc0).2
          have hc0NotA : c ⟨i, 0⟩ ∉ A := fun hm => hnotU 0 (Finset.mem_sdiff.mpr ⟨hm, hc0NotA'⟩)
          exact hc0B (Finset.mem_sdiff.mpr ⟨hc0K, hc0NotA⟩)
        · exact hH
    obtain ⟨f, hfinj, hfmem, hge_size⟩ : ∃ f : Fin b'.length → Fin b.length,
        Function.Injective f ∧ (∀ j, f j ∈ J_rem) ∧ (∀ j, b'[j] ≤ b[f j]) :=
      exists_inj_drop_ge hb.2.2 (W₂ + X.card) J_rem hJrem_card
    exact maxCut_combined_aggregate hD hK_bdry hKA'_card
      (fun x hx => ⟨hb.2.1 x (List.mem_of_mem_drop hx), hb_le x hx⟩)
      c f hfinj hge_size (fun h => (deleteVertsEdges_le _ _) h) (fun j l => hJrem_edge (f j) (hfmem j) l)
      J_U (le_trans hJU_le hU_card)
      (fun j hj => hcenter_in_B (f j) (Finset.mem_sdiff.mpr ⟨hfmem j, hj⟩))

/-- **Master Max-Cut + Super-Isolation Combined Excess Bounds** (backwards-compatible wrapper). -/
theorem maxCut_kstar_combined_bounds {N D w bstar b_max z : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    (hK_deg : ∀ v ∈ K_star, G.degree v ≤ D)
    (hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hs_eq : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length = w - z)
    (hz_lt : z < w)
    (hb_le : ∀ x ∈ b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), x ≤ b_max)
    (hcopy : 0 < ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).drop (2 * z)).length →
      Nonempty ((starForestL ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).drop (2 * z))).Copy
        (deleteVertsEdges (delIntEdgesList G Ks) X))) :
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let T_half := D / 2
    (matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (T_half - 1) +
      (z + 1) * (b_max - 1 - T_half) + countGe b' b_max + bstar) ∧
    ((T_half + 1) * (matchingNum H + excessSum b') ≤ (T_half + 1) * H.edgeSet.ncard +
      2 * (z + 1) * (b_max - 1 - T_half) + 2 * countGe b' b_max +
      2 * bstar + (T_half - 1) * (w + z + 2 + bstar)) :=
  let h := maxCut_kstar_core hD ha hb hArr hK hK_odd hK_deg hK_bdry hKs₁ hs_pos hs_eq hz_lt hb_le
  ⟨h.1 hcopy, h.2⟩

end Erdos561
