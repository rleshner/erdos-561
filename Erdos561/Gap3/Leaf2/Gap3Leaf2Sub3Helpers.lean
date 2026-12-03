module

public import Erdos561.Gap3.Core.Gap3GlobalBounds
public import Erdos561.Gap3.Leaf2.Gap3Leaf2RegimeI

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma degree_le_of_le_fin {N : ℕ} {G H : SimpleGraph (Fin N)} (hle : G ≤ H) (w : Fin N) :
    G.degree w ≤ H.degree w := by
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (fun z hz => (mem_neighborFinset ..).mpr (hle ((mem_neighborFinset ..).mp hz)))

/-- For any `Δ(H) ≤ 2` graph, `e(H) ≤ ν(H) + 2 * τ₁(H)`. -/
lemma deg_le_two_e_le_nu_add_two_tau1 {N : ℕ} {H : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) :
    H.edgeSet.ncard ≤ matchingNum H + 2 * tauK H 1 := by
  have hex : ∃ S : Finset (Fin N), HasABColoring (deleteVertsEdges H S) 1 0 :=
    ⟨Finset.univ, (hasABColoring_zero_iff _ 1).mpr fun v => by
      have h0 : (deleteVertsEdges H (Finset.univ : Finset (Fin N))).neighborFinset v = ∅ := by
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw; exact ((mem_neighborFinset ..).mp hw).2.1 (Finset.mem_univ _)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, h0]; simp⟩
  have hmem : tauK H 1 ∈ { k : ℕ | ∃ S : Finset (Fin N), S.card = k ∧
      HasABColoring (deleteVertsEdges H S) 1 0 } :=
    Nat.sInf_mem (let ⟨S, hS⟩ := hex; ⟨S.card, S, rfl, hS⟩)
  rcases hmem with ⟨W, hWcard, hWcol⟩
  have hHW_deg : ∀ v : Fin N, (deleteVertsEdges H W).degree v ≤ 1 :=
    (hasABColoring_zero_iff _ 1).mp hWcol
  have hHW_nu : (deleteVertsEdges H W).edgeSet.ncard ≤ matchingNum H :=
    le_matchingNum_of_hasMatchingOfSize ⟨deleteVertsEdges H W, deleteVertsEdges_le H W,
      fun v => by convert hHW_deg v, rfl⟩
  have hsub : (deleteVertsEdges H W).edgeFinset ⊆ H.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ a b =>
    exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hsdiff : (H.edgeFinset \ (deleteVertsEdges H W).edgeFinset).card ≤ 2 * W.card := by
    have hcov : H.edgeFinset \ (deleteVertsEdges H W).edgeFinset ⊆
        W.biUnion (fun v => H.incidenceFinset v) := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heH, heHW⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := mem_edgeFinset.mp heH
      by_cases ha : a ∈ W
      · exact Finset.mem_biUnion.mpr ⟨a, ha, (H.mem_incidenceFinset a _).mpr ⟨hab, Sym2.mem_mk_left ..⟩⟩
      · have hb : b ∈ W := by
          by_contra hb; exact heHW (mem_edgeFinset.mpr ⟨hab, ha, hb⟩)
        exact Finset.mem_biUnion.mpr ⟨b, hb, (H.mem_incidenceFinset b _).mpr ⟨hab, Sym2.mem_mk_right ..⟩⟩
    calc (H.edgeFinset \ (deleteVertsEdges H W).edgeFinset).card
        ≤ (W.biUnion (fun v => H.incidenceFinset v)).card := Finset.card_le_card hcov
      _ ≤ ∑ v ∈ W, (H.incidenceFinset v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ W, 2 := Finset.sum_le_sum (fun v _ => by rw [H.card_incidenceFinset_eq_degree]; exact hdeg v)
      _ = 2 * W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hHeq : H.edgeFinset.card = H.edgeSet.ncard := by rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  have hHWeq : (deleteVertsEdges H W).edgeFinset.card = (deleteVertsEdges H W).edgeSet.ncard := by
    rw [← (deleteVertsEdges H W).coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Helper: adding a single edge `s(u, v)` to a graph increases `matchingNum` by at most 1. -/
private lemma matchingNum_sdiff_edge_le {N : ℕ} (H : SimpleGraph (Fin N)) (u v : Fin N) :
    matchingNum H ≤ matchingNum (H \ SimpleGraph.fromEdgeSet {s(u, v)}) + 1 := by
  obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum H
  let M' : SimpleGraph (Fin N) := M \ SimpleGraph.fromEdgeSet {s(u, v)}
  have hM'le : M' ≤ H \ SimpleGraph.fromEdgeSet {s(u, v)} := fun x y ⟨h1, h2⟩ => ⟨hMle h1, h2⟩
  have hM'deg : ∀ w, M'.degree w ≤ 1 := fun w =>
    le_trans (degree_le_of_le (v := w) (fun _ _ h => h.1)) (hMdeg w)
  have hM'nu : M'.edgeSet.ncard ≤ matchingNum (H \ SimpleGraph.fromEdgeSet {s(u, v)}) :=
    le_matchingNum_of_hasMatchingOfSize ⟨M', hM'le, fun w => by convert hM'deg w, rfl⟩
  have hsub : M.edgeFinset \ M'.edgeFinset ⊆ {s(u, v)} := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heM, heM'⟩
    induction e using Sym2.ind with | _ a b =>
    have hab : M.Adj a b := mem_edgeFinset.mp heM
    by_contra hne
    have hnotf : ¬ (SimpleGraph.fromEdgeSet {s(u, v)} : SimpleGraph (Fin N)).Adj a b := by
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      intro h; exact hne (Finset.mem_singleton.mpr h.1)
    exact heM' (mem_edgeFinset.mpr ⟨hab, hnotf⟩)
  have hM'sub : M'.edgeFinset ⊆ M.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hdiff : (M.edgeFinset \ M'.edgeFinset).card ≤ 1 :=
    le_trans (Finset.card_le_card hsub) (by simp)
  have hcard := Finset.card_sdiff_add_card_eq_card hM'sub
  have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
  have hM'eq : M'.edgeFinset.card = M'.edgeSet.ncard := by rw [← M'.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Helper: if `R₁` is a star centered at `v` (every edge of `R₁` touches `v`), then
`matchingNum (R₁ ⊔ R₂) ≤ matchingNum R₂ + 1`. -/
private lemma matchingNum_sup_star_le {N : ℕ} (R₁ R₂ : SimpleGraph (Fin N)) (v : Fin N)
    (hstar : ∀ x y, R₁.Adj x y → x = v ∨ y = v) :
    matchingNum (R₁ ⊔ R₂) ≤ matchingNum R₂ + 1 := by
  obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (R₁ ⊔ R₂)
  let M₂ : SimpleGraph (Fin N) := M ⊓ R₂
  have hM₂le : M₂ ≤ R₂ := inf_le_right
  have hM₂deg : ∀ w, M₂.degree w ≤ 1 := fun w =>
    le_trans (degree_le_of_le (v := w) inf_le_left) (hMdeg w)
  have hM₂nu : M₂.edgeSet.ncard ≤ matchingNum R₂ :=
    le_matchingNum_of_hasMatchingOfSize ⟨M₂, hM₂le, fun w => by convert hM₂deg w, rfl⟩
  have hsub : M₂.edgeFinset ⊆ M.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hdiff : (M.edgeFinset \ M₂.edgeFinset).card ≤ 1 := by
    have hcov : M.edgeFinset \ M₂.edgeFinset ⊆ M.incidenceFinset v := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heM, heM₂⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : M.Adj a b := mem_edgeFinset.mp heM
      have hnotR₂ : ¬ R₂.Adj a b := fun h2 => heM₂ (mem_edgeFinset.mpr ⟨hab, h2⟩)
      have hR₁ : R₁.Adj a b := (hMle hab).resolve_right hnotR₂
      rcases hstar a b hR₁ with rfl | rfl
      · exact (M.mem_incidenceFinset a _).mpr ⟨hab, Sym2.mem_mk_left ..⟩
      · exact (M.mem_incidenceFinset b _).mpr ⟨hab, Sym2.mem_mk_right ..⟩
    calc (M.edgeFinset \ M₂.edgeFinset).card
        ≤ (M.incidenceFinset v).card := Finset.card_le_card hcov
      _ = M.degree v := M.card_incidenceFinset_eq_degree v
      _ ≤ 1 := hMdeg v
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
  have hM₂eq : M₂.edgeFinset.card = M₂.edgeSet.ncard := by rw [← M₂.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Helper: in any `Δ(H) ≤ 2` graph with a degree-1 vertex `u` (neighbor `v`), deleting all edges
incident to `v` gives a star `R₁ ≤ H` with `1 ≤ R₁.edgeSet.ncard`, `matchingNum (H \ R₁) + 1 = matchingNum H`,
and every edge of `R₁` touches `v`. -/
private lemma deg_le_two_peel_deg1 {N : ℕ} {H : SimpleGraph (Fin N)}
    {u : Fin N} (hu1 : H.degree u = 1) :
    ∃ (v : Fin N) (R₁ : SimpleGraph (Fin N)), R₁ ≤ H ∧ 1 ≤ R₁.edgeSet.ncard ∧
      (∀ x y, R₁.Adj x y → x = v ∨ y = v) ∧
      matchingNum (H \ R₁) + 1 = matchingNum H := by
  have hne : (H.neighborFinset u).Nonempty := Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree]; omega)
  obtain ⟨v, hv⟩ := hne
  have huv : H.Adj u v := (mem_neighborFinset ..).mp hv
  have hu_only : ∀ w, H.Adj u w → w = v := fun w hw =>
    Finset.card_le_one.mp (by rw [H.card_neighborFinset_eq_degree]; omega)
      w ((mem_neighborFinset ..).mpr hw) v hv
  let R₁ : SimpleGraph (Fin N) :=
    { Adj := fun x y => H.Adj x y ∧ (x = v ∨ y = v)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩ }
  have hR₁le : R₁ ≤ H := fun _ _ h => h.1
  have hR₁pos : 1 ≤ R₁.edgeSet.ncard := by
    have hmem : s(u, v) ∈ R₁.edgeSet := ⟨huv, Or.inr rfl⟩
    have := Set.ncard_pos (s := R₁.edgeSet) (Set.toFinite _)
    exact this.mpr ⟨s(u, v), hmem⟩
  have hnu_ub : matchingNum H ≤ matchingNum (H \ R₁) + 1 := by
    have hEq : R₁ ⊔ (H \ R₁) = H := by
      ext x y; simp only [sup_adj, sdiff_adj]
      constructor
      · rintro (h1 | h2); exact hR₁le h1; exact h2.1
      · intro hxy; by_cases h : R₁.Adj x y; exact Or.inl h; exact Or.inr ⟨hxy, h⟩
    have := matchingNum_sup_star_le R₁ (H \ R₁) v (fun _ _ h => h.2)
    rwa [hEq] at this
  have hnu_lb : matchingNum (H \ R₁) + 1 ≤ matchingNum H := by
    obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (H \ R₁)
    have hM_notv : ∀ w, ¬ M.Adj v w := fun w hvw => (hMle hvw).2 ⟨(hMle hvw).1, Or.inl rfl⟩
    have hM_notu : ∀ w, ¬ M.Adj u w := fun w huw => by
      have hwv := hu_only w (hMle huw).1
      subst hwv; exact hM_notv u huw.symm
    let M' : SimpleGraph (Fin N) := M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hM'le : M' ≤ H := by
      intro x y hxy
      rcases hxy with h1 | h2
      · exact (hMle h1).1
      · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
        rcases h2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
    have hM'deg : ∀ w, M'.degree w ≤ 1 := fun w => by
      by_cases hwu : w = u
      · have hsub : M'.neighborFinset w ⊆ {v} := fun z hz => by
          rw [hwu] at hz
          rcases (mem_neighborFinset ..).mp hz with h1 | h2
          · exact absurd h1 (hM_notu z)
          · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
            rcases h2.1 with ⟨_, rfl⟩ | ⟨huv', _⟩
            · exact Finset.mem_singleton_self z
            · exact absurd huv' (H.ne_of_adj huv)
        rw [← M'.card_neighborFinset_eq_degree]; exact le_trans (Finset.card_le_card hsub) (by simp)
      · by_cases hwv : w = v
        · have hsub : M'.neighborFinset w ⊆ {u} := fun z hz => by
            rw [hwv] at hz
            rcases (mem_neighborFinset ..).mp hz with h1 | h2
            · exact absurd h1 (hM_notv z)
            · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
              rcases h2.1 with ⟨hvu', _⟩ | ⟨_, rfl⟩
              · exact absurd hvu' (H.ne_of_adj huv).symm
              · exact Finset.mem_singleton_self z
          rw [← M'.card_neighborFinset_eq_degree]; exact le_trans (Finset.card_le_card hsub) (by simp)
        · have hsub : M'.neighborFinset w ⊆ M.neighborFinset w := fun z hz => by
            rcases (mem_neighborFinset ..).mp hz with h1 | h2
            · exact (mem_neighborFinset ..).mpr h1
            · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
              rcases h2.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact absurd rfl hwu; exact absurd rfl hwv
          rw [← M'.card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub) (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg w)
    have hM'card : M.edgeSet.ncard + 1 ≤ M'.edgeSet.ncard := by
      have hnot : s(u, v) ∉ M.edgeFinset := fun h => hM_notu v (mem_edgeFinset.mp h)
      have hsub : insert s(u, v) M.edgeFinset ⊆ M'.edgeFinset := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | heM
        · exact mem_edgeFinset.mpr (Or.inr ⟨Set.mem_singleton _, H.ne_of_adj huv⟩)
        · induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (Or.inl (mem_edgeFinset.mp heM))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      have h1 : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      have h2 : M'.edgeFinset.card = M'.edgeSet.ncard := by rw [← M'.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hle := le_matchingNum_of_hasMatchingOfSize ⟨M', hM'le, fun w => by convert hM'deg w, rfl⟩
    omega
  exact ⟨v, R₁, hR₁le, hR₁pos, fun _ _ h => h.2, by omega⟩

/-- Exact `ν`-split for acyclic `Δ ≤ 2` graphs (every nonempty subgraph has a degree-1 vertex). -/
private lemma deg_le_two_acyclic_nu_split {N : ℕ} :
    ∀ m : ℕ, ∀ (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m →
      (∀ v : Fin N, H.degree v ≤ 2) →
      (∀ H' : SimpleGraph (Fin N), H' ≤ H → 1 ≤ H'.edgeSet.ncard → ∃ u : Fin N, H'.degree u = 1) →
      ∀ q : ℕ, ∃ R : SimpleGraph (Fin N), R ≤ H ∧ matchingNum R ≤ q ∧
        matchingNum (H \ R) + min q (matchingNum H) ≤ matchingNum H := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm hdeg hacyc q
    by_cases hbase : q = 0 ∨ H.edgeSet.ncard = 0
    · refine ⟨⊥, bot_le, ?_, ?_⟩
      · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have h0 := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
        simp at h0; omega
      · have hEq : H \ ⊥ = H := by ext x y; simp
        rw [hEq]
        rcases hbase with rfl | h0
        · simp
        · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H
          have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
          omega
    · push Not at hbase
      obtain ⟨u, hu1⟩ := hacyc H le_rfl (by omega)
      obtain ⟨v, R₁, hR₁le, hR₁pos, hR₁star, hnu1⟩ := deg_le_two_peel_deg1 hu1
      have hcard_lt : (H \ R₁).edgeSet.ncard < m := by
        have hsub : R₁.edgeFinset ⊆ H.edgeFinset := fun e he => by
          induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (hR₁le (mem_edgeFinset.mp he))
        have hsdiff : (H \ R₁).edgeFinset = H.edgeFinset \ R₁.edgeFinset := by
          ext e; induction e using Sym2.ind with | _ a b => simp [mem_edgeFinset]
        have hc := Finset.card_sdiff_add_card_eq_card hsub
        rw [← hsdiff] at hc
        have h1 : H.edgeFinset.card = H.edgeSet.ncard := by rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
        have h2 : R₁.edgeFinset.card = R₁.edgeSet.ncard := by rw [← R₁.coe_edgeFinset, Set.ncard_coe_finset]
        have h3 : (H \ R₁).edgeFinset.card = (H \ R₁).edgeSet.ncard := by
          rw [← (H \ R₁).coe_edgeFinset, Set.ncard_coe_finset]
        omega
      obtain ⟨R', hR'le, hR'nu, hR'bd⟩ := ih (H \ R₁).edgeSet.ncard hcard_lt (H \ R₁) rfl
        (fun w => le_trans (degree_le_of_le_fin (G := H \ R₁) (H := H) (fun _ _ h => h.1) w) (hdeg w))
        (fun H' hH'le hpos => hacyc H' (le_trans hH'le (fun _ _ h => h.1)) hpos) (q - 1)
      refine ⟨R₁ ⊔ R', sup_le hR₁le (le_trans hR'le (fun _ _ h => h.1)), ?_, ?_⟩
      · have := matchingNum_sup_star_le R₁ R' v hR₁star; omega
      · have hEq : H \ (R₁ ⊔ R') = (H \ R₁) \ R' := by
          ext x y; simp only [sdiff_adj, sup_adj]; tauto
        rw [hEq]; omega

/-- Helper: vertex-disjoint union of two graphs has additive `matchingNum`. -/
private lemma matchingNum_disj_add {N : ℕ} (G₁ G₂ : SimpleGraph (Fin N))
    (hdisj : ∀ x y z, G₁.Adj x y → ¬ G₂.Adj x z) :
    matchingNum (G₁ ⊔ G₂) = matchingNum G₁ + matchingNum G₂ := by
  apply le_antisymm
  · obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (G₁ ⊔ G₂)
    let M₁ := M ⊓ G₁; let M₂ := M ⊓ G₂
    have h1 : M₁.edgeSet.ncard ≤ matchingNum G₁ :=
      le_matchingNum_of_hasMatchingOfSize ⟨M₁, inf_le_right,
        fun w => by convert le_trans (degree_le_of_le (v := w) inf_le_left) (hMdeg w), rfl⟩
    have h2 : M₂.edgeSet.ncard ≤ matchingNum G₂ :=
      le_matchingNum_of_hasMatchingOfSize ⟨M₂, inf_le_right,
        fun w => by convert le_trans (degree_le_of_le (v := w) inf_le_left) (hMdeg w), rfl⟩
    have hcov : M.edgeFinset ⊆ M₁.edgeFinset ∪ M₂.edgeFinset := fun e he => by
      induction e using Sym2.ind with | _ a b =>
      have hab := mem_edgeFinset.mp he
      rcases hMle hab with h1' | h2'
      · exact Finset.mem_union_left _ (mem_edgeFinset.mpr ⟨hab, h1'⟩)
      · exact Finset.mem_union_right _ (mem_edgeFinset.mpr ⟨hab, h2'⟩)
    have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le ..)
    have heq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    have heq1 : M₁.edgeFinset.card = M₁.edgeSet.ncard := by rw [← M₁.coe_edgeFinset, Set.ncard_coe_finset]
    have heq2 : M₂.edgeFinset.card = M₂.edgeSet.ncard := by rw [← M₂.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  · obtain ⟨M₁, hM₁le, hM₁deg, hM₁c⟩ := hasMatchingOfSize_matchingNum G₁
    obtain ⟨M₂, hM₂le, hM₂deg, hM₂c⟩ := hasMatchingOfSize_matchingNum G₂
    have hdeg : ∀ w, (M₁ ⊔ M₂).degree w ≤ 1 := fun w => by
      by_cases h1 : ∃ z, M₁.Adj w z
      · rcases h1 with ⟨z, hz⟩
        have hsub : (M₁ ⊔ M₂).neighborFinset w ⊆ M₁.neighborFinset w := fun y hy => by
          rcases (mem_neighborFinset ..).mp hy with h1' | h2'
          · exact (mem_neighborFinset ..).mpr h1'
          · exact absurd (hM₂le h2') (hdisj w z y (hM₁le hz))
        rw [← (M₁ ⊔ M₂).card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [M₁.card_neighborFinset_eq_degree]; exact hM₁deg w)
      · push Not at h1
        have hsub : (M₁ ⊔ M₂).neighborFinset w ⊆ M₂.neighborFinset w := fun y hy => by
          rcases (mem_neighborFinset ..).mp hy with h1' | h2'
          · exact absurd h1' (h1 y)
          · exact (mem_neighborFinset ..).mpr h2'
        rw [← (M₁ ⊔ M₂).card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [M₂.card_neighborFinset_eq_degree]; exact hM₂deg w)
    have hdisjE : Disjoint M₁.edgeFinset M₂.edgeFinset := by
      rw [Finset.disjoint_left]; intro e he1 he2
      induction e using Sym2.ind with | _ a b =>
      exact hdisj a b b (hM₁le (mem_edgeFinset.mp he1)) (hM₂le (mem_edgeFinset.mp he2))
    have hEqE : (M₁ ⊔ M₂).edgeFinset = M₁.edgeFinset ∪ M₂.edgeFinset := by
      ext e; induction e using Sym2.ind with | _ a b => simp [mem_edgeFinset]
    have hle := le_matchingNum_of_hasMatchingOfSize ⟨M₁ ⊔ M₂, sup_le_sup hM₁le hM₂le,
      fun w => by convert hdeg w, rfl⟩
    have hc := Finset.card_union_of_disjoint hdisjE
    rw [← hEqE] at hc
    have heq : (M₁ ⊔ M₂).edgeFinset.card = (M₁ ⊔ M₂).edgeSet.ncard := by
      rw [← (M₁ ⊔ M₂).coe_edgeFinset, Set.ncard_coe_finset]
    have heq1 : M₁.edgeFinset.card = M₁.edgeSet.ncard := by rw [← M₁.coe_edgeFinset, Set.ncard_coe_finset]
    have heq2 : M₂.edgeFinset.card = M₂.edgeSet.ncard := by rw [← M₂.coe_edgeFinset, Set.ncard_coe_finset]
    omega

/-- **Matching-Number Split for `Δ(H) ≤ 2`**:
For EVERY `Δ(H) ≤ 2` graph and EVERY `q : ℕ`, there exists `R ≤ H` with `ν(R) ≤ q` and
`ν(H \ R) + min q (ν H) ≤ ν(H) + 1`! -/
theorem deg_le_two_nu_split_succ {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) (q : ℕ) :
    ∃ R : SimpleGraph (Fin N), R ≤ H ∧ matchingNum R ≤ q ∧
      matchingNum (H \ R) + min q (matchingNum H) ≤ matchingNum H + 1 := by
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m →
      (∀ v : Fin N, H.degree v ≤ 2) → ∀ q : ℕ,
      ∃ R : SimpleGraph (Fin N), R ≤ H ∧ matchingNum R ≤ q ∧
        matchingNum (H \ R) + min q (matchingNum H) ≤ matchingNum H + 1 by
    exact hmain H.edgeSet.ncard H rfl hdeg q
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm hdegH q
    by_cases hbase : q = 0 ∨ H.edgeSet.ncard = 0
    · refine ⟨⊥, bot_le, ?_, ?_⟩
      · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have h0 := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
        simp at h0; omega
      · have hEq : H \ ⊥ = H := by ext x y; simp
        rw [hEq]
        rcases hbase with rfl | h0
        · simp
        · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H
          have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
          omega
    · push Not at hbase
      by_cases hdeg1 : ∃ u : Fin N, H.degree u = 1
      · obtain ⟨u, hu1⟩ := hdeg1
        obtain ⟨v, R₁, hR₁le, hR₁pos, hR₁star, hnu1⟩ := deg_le_two_peel_deg1 hu1
        have hcard_lt : (H \ R₁).edgeSet.ncard < m := by
          have hsub : R₁.edgeFinset ⊆ H.edgeFinset := fun e he => by
            induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (hR₁le (mem_edgeFinset.mp he))
          have hsdiff : (H \ R₁).edgeFinset = H.edgeFinset \ R₁.edgeFinset := by
            ext e; induction e using Sym2.ind with | _ a b => simp [mem_edgeFinset]
          have hc := Finset.card_sdiff_add_card_eq_card hsub
          rw [← hsdiff] at hc
          have h1 : H.edgeFinset.card = H.edgeSet.ncard := by rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
          have h2 : R₁.edgeFinset.card = R₁.edgeSet.ncard := by rw [← R₁.coe_edgeFinset, Set.ncard_coe_finset]
          have h3 : (H \ R₁).edgeFinset.card = (H \ R₁).edgeSet.ncard := by
            rw [← (H \ R₁).coe_edgeFinset, Set.ncard_coe_finset]
          omega
        obtain ⟨R', hR'le, hR'nu, hR'bd⟩ := ih (H \ R₁).edgeSet.ncard hcard_lt (H \ R₁) rfl
          (fun w => le_trans (degree_le_of_le_fin (G := H \ R₁) (H := H) (fun _ _ h => h.1) w) (hdegH w)) (q - 1)
        refine ⟨R₁ ⊔ R', sup_le hR₁le (le_trans hR'le (fun _ _ h => h.1)), ?_, ?_⟩
        · have := matchingNum_sup_star_le R₁ R' v hR₁star; omega
        · have hEq : H \ (R₁ ⊔ R') = (H \ R₁) \ R' := by ext x y; simp only [sdiff_adj, sup_adj]; tauto
          rw [hEq]; omega
      · push Not at hdeg1
        have he_ne : H.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
        obtain ⟨e₀, he₀⟩ := he_ne
        induction e₀ using Sym2.ind with | _ u₀ v₀ =>
        have hu₀v₀ : H.Adj u₀ v₀ := he₀
        -- Split `H` into the connected component `C` of `u₀` and `H \ C`!
        let C : SimpleGraph (Fin N) :=
          { Adj := fun x y => H.Adj x y ∧ H.Reachable u₀ x
            symm := ⟨fun x y ⟨h1, h2⟩ => ⟨h1.symm, h2.trans h1.reachable⟩⟩
            loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩ }
        have hCle : C ≤ H := fun _ _ h => h.1
        have hdisj : ∀ x y z, C.Adj x y → ¬ (H \ C).Adj x z := fun x y z hC hrest =>
          hrest.2 ⟨hrest.1, hC.2⟩
        have hsup : C ⊔ (H \ C) = H := by
          ext x y; simp only [sup_adj, sdiff_adj]
          constructor
          · rintro (h1 | h2); exact h1.1; exact h2.1
          · intro hxy; by_cases h : C.Adj x y; exact Or.inl h; exact Or.inr ⟨hxy, h⟩
        have hnu_add : matchingNum H = matchingNum C + matchingNum (H \ C) := by
          conv_lhs => rw [← hsup]
          exact matchingNum_disj_add C (H \ C) hdisj
        have hCu₀v₀ : C.Adj u₀ v₀ := ⟨hu₀v₀, SimpleGraph.Reachable.refl u₀⟩
        have hC_pos : 1 ≤ C.edgeSet.ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u₀, v₀), hCu₀v₀⟩
        by_cases hqC : matchingNum C ≤ q
        · have hcard_lt : (H \ C).edgeSet.ncard < m := by
            have hsub : C.edgeFinset ⊆ H.edgeFinset := fun e he => by
              induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (hCle (mem_edgeFinset.mp he))
            have hsdiff : (H \ C).edgeFinset = H.edgeFinset \ C.edgeFinset := by
              ext e; induction e using Sym2.ind with | _ a b => simp [mem_edgeFinset]
            have hc := Finset.card_sdiff_add_card_eq_card hsub
            rw [← hsdiff] at hc
            have h1 : H.edgeFinset.card = H.edgeSet.ncard := by rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
            have h2 : C.edgeFinset.card = C.edgeSet.ncard := by rw [← C.coe_edgeFinset, Set.ncard_coe_finset]
            have h3 : (H \ C).edgeFinset.card = (H \ C).edgeSet.ncard := by
              rw [← (H \ C).coe_edgeFinset, Set.ncard_coe_finset]
            omega
          obtain ⟨R', hR'le, hR'nu, hR'bd⟩ := ih (H \ C).edgeSet.ncard hcard_lt (H \ C) rfl
            (fun w => le_trans (degree_le_of_le_fin (G := H \ C) (H := H) (fun _ _ h => h.1) w) (hdegH w)) (q - matchingNum C)
          refine ⟨C ⊔ R', sup_le hCle (le_trans hR'le (fun _ _ h => h.1)), ?_, ?_⟩
          · have hdisjR : ∀ x y z, C.Adj x y → ¬ R'.Adj x z := fun x y z h1 h2 => hdisj x y z h1 (hR'le h2)
            rw [matchingNum_disj_add C R' hdisjR]; omega
          · have hEq : H \ (C ⊔ R') = (H \ C) \ R' := by ext x y; simp only [sdiff_adj, sup_adj]; tauto
            rw [hEq]; omega
        · push Not at hqC
          let C' : SimpleGraph (Fin N) := C \ SimpleGraph.fromEdgeSet {s(u₀, v₀)}
          have hC'le : C' ≤ C := fun _ _ h => h.1
          have hC'_acyc : ∀ H' : SimpleGraph (Fin N), H' ≤ C' → 1 ≤ H'.edgeSet.ncard →
              ∃ u : Fin N, H'.degree u = 1 := by
            intro H' hH'le hH'pos
            by_contra hno; push Not at hno
            have hH'2 : ∀ w, H'.degree w = 0 ∨ H'.degree w = 2 := fun w => by
              have hle := le_trans (degree_le_of_le (v := w) (le_trans hH'le (le_trans hC'le hCle))) (hdegH w)
              have hne := hno w; omega
            have hne' : H'.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
            obtain ⟨e₁, he₁⟩ := hne'
            induction e₁ using Sym2.ind with | _ a₁ b₁ =>
            have hab₁ : H'.Adj a₁ b₁ := he₁
            have ha₁_reach : H.Reachable u₀ a₁ := (hC'le (hH'le hab₁)).2
            have ha₁_deg : H'.degree a₁ = 2 := by
              have hpos : 0 < H'.degree a₁ := by
                rw [← H'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b₁, (mem_neighborFinset ..).mpr hab₁⟩
              rcases hH'2 a₁ with h0 | h2; omega; exact h2
            -- Every vertex reachable from `a₁` in `H` has `H'.degree = 2` (and same neighbors in `H'` as `H`)!
            have hstep : ∀ x y, H'.degree x = 2 → H.Adj x y → H'.Adj x y ∧ H'.degree y = 2 := by
              intro x y hx2 hxy
              have hsub : H'.neighborFinset x ⊆ H.neighborFinset x := fun z hz =>
                (mem_neighborFinset ..).mpr (hCle (hC'le (hH'le ((mem_neighborFinset ..).mp hz))))
              have hHdegx : H.degree x = 2 := by
                have := le_trans (le_of_eq hx2.symm) (degree_le_of_le (v := x) (le_trans hH'le (le_trans hC'le hCle)))
                have := hdegH x; omega
              have hEqN : H'.neighborFinset x = H.neighborFinset x := Finset.eq_of_subset_of_card_le hsub (by
                rw [H'.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree]; omega)
              have hH'xy : H'.Adj x y := (mem_neighborFinset ..).mp (hEqN ▸ (mem_neighborFinset ..).mpr hxy)
              have hypos : 0 < H'.degree y := by
                rw [← H'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset ..).mpr hH'xy.symm⟩
              exact ⟨hH'xy, by rcases hH'2 y with h0 | h2; omega; exact h2⟩
            have hwalk : ∀ {x y : Fin N}, H.Walk x y → H'.degree x = 2 → H'.degree y = 2 := by
              intro x y p
              induction p with
              | nil => exact id
              | cons hxy _ ihp => intro hx; exact ihp (hstep _ _ hx hxy).2
            have hu₀_deg : H'.degree u₀ = 2 := by
              obtain ⟨p⟩ := ha₁_reach.symm; exact hwalk p ha₁_deg
            have hH'u₀v₀ : H'.Adj u₀ v₀ := (hstep u₀ v₀ hu₀_deg hu₀v₀).1
            exact (hH'le hH'u₀v₀).2 ⟨Set.mem_singleton _, H.ne_of_adj hu₀v₀⟩
          obtain ⟨R, hRle, hRnu, hRbd⟩ := deg_le_two_acyclic_nu_split C'.edgeSet.ncard C' rfl
            (fun w => le_trans (degree_le_of_le_fin (le_trans hC'le hCle) w) (hdegH w)) hC'_acyc q
          refine ⟨R, le_trans hRle (le_trans hC'le hCle), hRnu, ?_⟩
          have hdisjCR : ∀ x y z, (C \ R).Adj x y → ¬ (H \ C).Adj x z := fun x y z h1 h2 => hdisj x y z h1.1 h2
          have hEqHR : H \ R = (C \ R) ⊔ (H \ C) := by
            ext x y; simp only [sdiff_adj, sup_adj]
            constructor
            · intro ⟨hH, hnR⟩
              by_cases hC : C.Adj x y; exact Or.inl ⟨hC, hnR⟩; exact Or.inr ⟨hH, hC⟩
            · rintro (⟨hC, hnR⟩ | ⟨hH, hnC⟩)
              · exact ⟨hCle hC, hnR⟩
              · exact ⟨hH, fun hR => hnC (hC'le (hRle hR))⟩
          have hnuHR : matchingNum (H \ R) = matchingNum (C \ R) + matchingNum (H \ C) := by
            rw [hEqHR]; exact matchingNum_disj_add (C \ R) (H \ C) hdisjCR
          have hCR_sdiff : (C \ R) \ SimpleGraph.fromEdgeSet {s(u₀, v₀)} = C' \ R := by
            ext x y; simp only [sdiff_adj, C']; tauto
          have hCR_le : matchingNum (C \ R) ≤ matchingNum (C' \ R) + 1 := by
            have := matchingNum_sdiff_edge_le (C \ R) u₀ v₀
            rwa [hCR_sdiff] at this
          have hC'nu_le : matchingNum C' ≤ matchingNum C :=
            matchingNum_mono hC'le
          have hC_le_C' : matchingNum C ≤ matchingNum C' + 1 := matchingNum_sdiff_edge_le C u₀ v₀
          have hq_le_C' : q ≤ matchingNum C' := by omega
          have hminC' : min q (matchingNum C') = q := Nat.min_eq_left hq_le_C'
          rw [hminC'] at hRbd
          omega

lemma Hout_edges_add_bdry {N : ℕ} {G : SimpleGraph (Fin N)} {K_star X U : Finset (Fin N)} :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    (deleteVertsEdges H_2 K_star).edgeSet.ncard + bdryEdgeCount H_2 K_star = H_2.edgeSet.ncard := by
  intro H_2
  have hsub : (deleteVertsEdges H_2 K_star).edgeFinset ⊆ H_2.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hsdiff : H_2.edgeFinset \ (deleteVertsEdges H_2 K_star).edgeFinset =
      H_2.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_edgeFinset]
    constructor
    · rintro ⟨hH, hnot⟩
      by_cases ha : a ∈ K_star
      · exact ⟨hH, a, ha, Sym2.mem_mk_left a b⟩
      · have hb : b ∈ K_star := by by_contra hb; exact hnot ⟨hH, ha, hb⟩
        exact ⟨hH, b, hb, Sym2.mem_mk_right a b⟩
    · rintro ⟨hH, v, hv, hve⟩
      refine ⟨hH, fun hdel => ?_⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact hdel.2.1 hv
      · exact hdel.2.2 hv
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff] at hc
  have h1 : H_2.edgeFinset.card = H_2.edgeSet.ncard := by rw [← H_2.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : (deleteVertsEdges H_2 K_star).edgeFinset.card = (deleteVertsEdges H_2 K_star).edgeSet.ncard := by
    rw [← (deleteVertsEdges H_2 K_star).coe_edgeFinset, Set.ncard_coe_finset]
  unfold bdryEdgeCount; omega

lemma bdryEdgeCount_le_bdryDef_H2 {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)} (hK : OddDegDComp G D K_star) :
    bdryEdgeCount (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) K_star ≤
      bdryDef G D K_star := by
  have hbd := oddDegDComp_bdryEdgeCount_eq hK
  rw [← hbd]
  unfold bdryEdgeCount
  refine Finset.card_le_card (fun e he => ?_)
  rcases Finset.mem_filter.mp he with ⟨heH, hex⟩
  revert heH hex; induction e using Sym2.ind with | _ a b =>
  intro heH hex
  exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (mem_edgeFinset.mp heH).1.1, hex⟩

lemma wstar_add_matchingNum_Hout_le {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2) :
    K_star.card / 2 +
      matchingNum (deleteVertsEdges (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) K_star) ≤
      matchingNum G := by
  set H_out := deleteVertsEdges (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) K_star
  have hdisj : ∀ x y z, (inducedOn G K_star).Adj x y → ¬ H_out.Adj x z := fun x y z h1 h2 => h2.2.1 h1.1
  have hle : inducedOn G K_star ⊔ H_out ≤ G :=
    sup_le (fun _ _ h => h.2.2) (fun _ _ h => h.1.1.1.1)
  have hadd := matchingNum_disj_add (inducedOn G K_star) H_out hdisj
  have hmono := matchingNum_mono hle
  omega

lemma matchingNum_H2_le_Hout_add_bdry {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)} :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    matchingNum H_2 ≤ matchingNum (deleteVertsEdges H_2 K_star) + bdryEdgeCount H_2 K_star := by
  intro H_2
  obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum H_2
  let M_out := deleteVertsEdges M K_star
  have hMout_le : M_out ≤ deleteVertsEdges H_2 K_star := fun _ _ ⟨h1, h2, h3⟩ => ⟨hMle h1, h2, h3⟩
  have hMout_nu : M_out.edgeSet.ncard ≤ matchingNum (deleteVertsEdges H_2 K_star) :=
    le_matchingNum_of_hasMatchingOfSize ⟨M_out, hMout_le,
      fun w => by convert le_trans (degree_le_of_le (v := w) (deleteVertsEdges_le M K_star)) (hMdeg w), rfl⟩
  have hsub : M_out.edgeFinset ⊆ M.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hdiff : M.edgeFinset \ M_out.edgeFinset ⊆
      H_2.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heM, heMo⟩
    revert heM heMo; induction e using Sym2.ind with | _ a b =>
    intro heM heMo
    have hab : M.Adj a b := mem_edgeFinset.mp heM
    have hH : H_2.Adj a b := hMle hab
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hH, ?_⟩
    by_cases ha : a ∈ K_star
    · exact ⟨a, ha, Sym2.mem_mk_left a b⟩
    · have hb : b ∈ K_star := by by_contra hb; exact heMo (mem_edgeFinset.mpr ⟨hab, ha, hb⟩)
      exact ⟨b, hb, Sym2.mem_mk_right a b⟩
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hd := Finset.card_le_card hdiff
  have h1 : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : M_out.edgeFinset.card = M_out.edgeSet.ncard := by rw [← M_out.coe_edgeFinset, Set.ncard_coe_finset]
  unfold bdryEdgeCount at *; omega

lemma tauK_mono_subgraph {N : ℕ} {H₁ H₂ : SimpleGraph (Fin N)} (hle : H₁ ≤ H₂) (k : ℕ) :
    tauK H₁ k ≤ tauK H₂ k := by
  have hex : ∃ S : Finset (Fin N), HasABColoring (deleteVertsEdges H₂ S) k 0 :=
    ⟨Finset.univ, (hasABColoring_zero_iff _ k).mpr fun v => by
      have h0 : (deleteVertsEdges H₂ (Finset.univ : Finset (Fin N))).neighborFinset v = ∅ := by
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw; exact ((mem_neighborFinset ..).mp hw).2.1 (Finset.mem_univ _)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, h0]; simp⟩
  have hmem : tauK H₂ k ∈ { m : ℕ | ∃ S : Finset (Fin N), S.card = m ∧
      HasABColoring (deleteVertsEdges H₂ S) k 0 } :=
    Nat.sInf_mem (let ⟨S, hS⟩ := hex; ⟨S.card, S, rfl, hS⟩)
  rcases hmem with ⟨S, hSc, hScol⟩
  have hSdeg := (hasABColoring_zero_iff _ k).mp hScol
  exact Nat.sInf_le ⟨S, hSc, (hasABColoring_zero_iff _ k).mpr fun v =>
    le_trans (degree_le_of_le_fin (G := deleteVertsEdges H₁ S) (H := deleteVertsEdges H₂ S)
      (fun _ _ ⟨h1, h2, h3⟩ => ⟨hle h1, h2, h3⟩) v) (hSdeg v)⟩

private lemma blue_bx_Hout_per_star_inK_hitU {N D : ℕ}
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {b : List ℕ} (c : (starForestL b).Copy (G \ R))
    (i : Fin b.length)
    (hdisjX : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) X)
    (hc0K : c ⟨i, 0⟩ ∈ K_star) :
    let starV := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
    let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
    (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
      (starV ∩ K_star).card := by
  intro starV Us'
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hnotX : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ X := fun k =>
    Finset.disjoint_left.mp hdisjX (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hstar_adj : ∀ l : Fin b[i], (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun l =>
    c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
  let S_ex := (Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint starV (Us' h))
  have hsum_eq : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) = S_ex.card := by
    rw [← Finset.sum_filter]; simp [S_ex]
  rw [hsum_eq]
  by_cases hSne : S_ex.Nonempty
  · obtain ⟨h₀, hh₀_mem, hh₀_min⟩ : ∃ h₀ ∈ S_ex, ∀ h ∈ S_ex, h₀ ≤ h :=
      ⟨S_ex.min' hSne, Finset.min'_mem S_ex hSne, fun h hh => Finset.min'_le S_ex h hh⟩
    have hh₀_f := Finset.mem_filter.mp hh₀_mem
    have hh₀_icc : h₀ ∈ Finset.Icc 3 D := hh₀_f.1
    have hh₀_disj : Disjoint starV (Us' h₀) := hh₀_f.2.2
    have hSex_le : S_ex.card ≤ b[i] - h₀ + 1 := by
      have hsub : S_ex ⊆ Finset.Icc h₀ b[i] := fun h hh =>
        Finset.mem_Icc.mpr ⟨hh₀_min h hh, (Finset.mem_filter.mp hh).2.1⟩
      have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
    let L_out := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
    have hLout_le : L_out.card ≤ h₀ - 1 := by
      have hsub : L_out.image (fun l : Fin b[i] => c ⟨i, l.succ⟩) ⊆
          (deleteVertsEdges H (Us' h₀)).neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        have hadj := hstar_adj l
        have h0U : c ⟨i, 0⟩ ∉ Us' h₀ :=
          Finset.disjoint_left.mp hh₀_disj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
        have hlU : c ⟨i, l.succ⟩ ∉ Us' h₀ :=
          Finset.disjoint_left.mp hh₀_disj (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)
        exact (mem_neighborFinset ..).mpr
          ⟨⟨⟨hadj.1, fun hint => (Finset.mem_filter.mp hl).2 hint.2.1⟩, hnotX 0, hnotX l.succ⟩, h0U, hlU⟩
      have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj,
          (deleteVertsEdges H (Us' h₀)).card_neighborFinset_eq_degree] at hc
      have hdeg := hUs_deg h₀ hh₀_icc (c ⟨i, 0⟩); exact le_trans hc hdeg
    let L_in := (Finset.univ : Finset (Fin b[i])) \ L_out
    have hLin_sub : insert (c ⟨i, 0⟩) (L_in.image (fun l : Fin b[i] => c ⟨i, l.succ⟩)) ⊆ starV ∩ K_star := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
      · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
        have hlK : c ⟨i, l.succ⟩ ∈ K_star := by
          by_contra hno; exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩
    have hnot0 : c ⟨i, 0⟩ ∉ L_in.image (fun l : Fin b[i] => c ⟨i, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
      exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
    have hK_ge : b[i] - (h₀ - 1) + 1 ≤ (starV ∩ K_star).card := by
      have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hLin_sub
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
      have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L_out)
      change L_in.card + L_out.card = (Finset.univ : Finset (Fin b[i])).card at hpart
      simp only [Finset.card_univ, Fintype.card_fin] at hpart; omega
    have hh₀_ge3 : 3 ≤ h₀ := (Finset.mem_Icc.mp hh₀_icc).1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne; rw [hSne, Finset.card_empty]; omega

private lemma blue_bx_Hout_per_star_inK_disjU {N D : ℕ}
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    {b : List ℕ} (hb : IsValidSeq b) (c : (starForestL b).Copy (G \ R))
    (i : Fin b.length)
    (hdisjX : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) X)
    (hdisjU : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) (Us 3))
    (hc0K : c ⟨i, 0⟩ ∈ K_star) :
    let H_2' := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3) \ R
    let starV := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
    let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
    let E_bdry := ((Finset.univ : Finset (Fin b[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H_2'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
    2 + (if 3 ≤ b[i] ∧ Disjoint starV (Us 3) then 1 else 0) +
      (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
    (starV ∩ K_star).card + E_bdry.card := by
  intro H_2' starV Us' E_bdry
  have hpos_bi : 1 ≤ b[i] := isValidSeq_pos hb i
  have hSV_card : starV.card = b[i] + 1 := by
    have hinj : Function.Injective (fun l : Fin (b[i] + 1) => c ⟨i, l⟩) := fun l₁ l₂ h =>
      eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
    dsimp only [starV]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hstar_adj : ∀ l : Fin b[i], (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun l =>
    c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
  have hnotX : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ X := fun k =>
    Finset.disjoint_left.mp hdisjX (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hnotU : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ Us 3 := fun k =>
    Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  let L_out := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
  have hL_inj : Set.InjOn (fun l : Fin b[i] => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) (L_out : Set (Fin b[i])) := by
    intro l₁ _ l₂ _ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
    · exact absurd (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2).symm (Fin.succ_ne_zero l₂)
  have hL_maps : ∀ l ∈ L_out, s(c ⟨i, 0⟩, c ⟨i, l.succ⟩) ∈ E_bdry := fun l hl => by
    have hlnK : c ⟨i, l.succ⟩ ∉ K_star := (Finset.mem_filter.mp hl).2
    have hadj := hstar_adj l
    have hH2' : H_2'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      ⟨⟨⟨⟨hadj.1, fun hint => hlnK hint.2.1⟩, hnotX 0, hnotX l.succ⟩, hnotU 0, hnotU l.succ⟩, hadj.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
      hH2', c ⟨i, 0⟩, hc0K, Sym2.mem_mk_left ..⟩
  have hL_le_bdry : L_out.card ≤ E_bdry.card :=
    Finset.card_le_card_of_injOn _ (fun l hl => Finset.mem_coe.mpr (hL_maps l (Finset.mem_coe.mp hl))) hL_inj
  have hV_sdiff : (starV \ K_star).card ≤ L_out.card := by
    have hsub : starV \ K_star ⊆ L_out.image (fun l => c ⟨i, l.succ⟩) := by
      intro w hw; rcases Finset.mem_sdiff.mp hw with ⟨hwV, hwnK⟩
      rcases Finset.mem_image.mp hwV with ⟨k, _, rfl⟩
      revert hwnK; refine Fin.cases (fun hwnK => absurd hc0K hwnK) (fun l hwnK => ?_) k
      exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnK⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hsplit := Finset.card_sdiff_add_card_inter starV K_star
  have htot_v : b[i] + 1 ≤ (starV ∩ K_star).card + E_bdry.card := by omega
  by_cases hbi3 : 3 ≤ b[i]
  · have hsum_le : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤ b[i] - 2 := by
      calc (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0)
          ≤ ∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] then 1 else 0 :=
            Finset.sum_le_sum (fun h _ => by split_ifs <;> omega)
        _ = ((Finset.Icc 3 D).filter (fun h => h ≤ b[i])).card := by rw [← Finset.sum_filter]; simp
        _ ≤ (Finset.Icc 3 b[i]).card := Finset.card_le_card (fun h hh =>
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩)
        _ = b[i] - 2 := by rw [Nat.card_Icc]; omega
    rw [if_pos ⟨hbi3, hdisjU⟩]; omega
  · have hz1 : (if 3 ≤ b[i] ∧ Disjoint starV (Us 3) then (1 : ℕ) else 0) = 0 := if_neg (fun h => hbi3 h.1)
    have hz2 : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) = 0 :=
      Finset.sum_eq_zero (fun h hh => if_neg (fun h' => by have := (Finset.mem_Icc.mp hh).1; omega))
    rw [hz1, hz2]; omega

private lemma blue_bx_Hout_per_star {N D : ℕ} (hD : 4 ≤ D)
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {b : List ℕ} (hb : IsValidSeq b)
    (c : (starForestL b).Copy (G \ R))
    (i : Fin b.length)
    (hdisjX : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) X) :
    let H_2' := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3) \ R
    let H_out' := deleteVertsEdges H_2' K_star
    let starV := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
    let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
    let E_bdry := ((Finset.univ : Finset (Fin b[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H_2'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
    (if Disjoint starV (Us 3) then 2 else 0) +
      (if 3 ≤ b[i] ∧ Disjoint starV (Us 3) then 1 else 0) +
      (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
    (starV ∩ K_star).card + E_bdry.card +
      (if Disjoint starV (Us 3) ∧ ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) then 2 else 0) := by
  intro H_2' H_out' starV Us' E_bdry
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U := Us 3
  have hUs'3 : Us' 3 = U := if_pos (by omega)
  have hstar_adj : ∀ l : Fin b[i], (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun l =>
    c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
  have hnotX : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ X := fun k =>
    Finset.disjoint_left.mp hdisjX (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hpos_bi : 1 ≤ b[i] := isValidSeq_pos hb i
  have hUs'_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N, (deleteVertsEdges H (Us' h)).degree w ≤ h - 1 :=
    fun h hh w => hUs_deg h hh w
  have hnotK_hits : c ⟨i, 0⟩ ∉ K_star → ∀ h ∈ Finset.Icc 3 D, h ≤ b[i] → ¬ Disjoint starV (Us' h) := by
    intro hc0 h hh hbi hdisjU
    have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
        (deleteVertsEdges H (Us' h)).neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      have hadj := hstar_adj l
      have h0U : c ⟨i, 0⟩ ∉ Us' h :=
        Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      have hlU : c ⟨i, l.succ⟩ ∉ Us' h :=
        Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)
      exact (mem_neighborFinset ..).mpr ⟨⟨⟨hadj.1, fun hint => hc0 hint.1⟩, hnotX 0, hnotX l.succ⟩, h0U, hlU⟩
    have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        (deleteVertsEdges H (Us' h)).card_neighborFinset_eq_degree] at hc
    have := hUs'_deg h hh (c ⟨i, 0⟩); omega
  by_cases hc0K : c ⟨i, 0⟩ ∈ K_star
  · by_cases hdisjU : Disjoint starV U
    · rw [if_pos hdisjU]
      have hle : 2 + (if 3 ≤ b[i] ∧ Disjoint starV U then 1 else 0) +
          (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
          (starV ∩ K_star).card + E_bdry.card :=
        blue_bx_Hout_per_star_inK_disjU hb c i hdisjX hdisjU hc0K
      exact le_trans hle (Nat.le_add_right ..)
    · rw [if_neg hdisjU, if_neg (fun h => hdisjU h.2), zero_add, zero_add]
      have hle : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
          (starV ∩ K_star).card :=
        blue_bx_Hout_per_star_inK_hitU hUs_deg c i hdisjX hc0K
      exact le_trans hle (le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  · have hz1 : (if 3 ≤ b[i] ∧ Disjoint starV U then (1 : ℕ) else 0) = 0 :=
      if_neg (fun ⟨h3, hdu⟩ => hnotK_hits hc0K 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h3 (hUs'3 ▸ hdu))
    have hz2 : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) = 0 :=
      Finset.sum_eq_zero (fun h hh => if_neg (fun ⟨hbi, hdu⟩ => hnotK_hits hc0K h hh hbi hdu))
    rw [hz1, hz2, add_zero, add_zero]
    by_cases hdisjU : Disjoint starV U
    · rw [if_pos hdisjU]
      by_cases hexOut : ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)
      · rw [if_pos ⟨hdisjU, hexOut⟩]; exact Nat.le_add_left ..
      · rw [if_neg (fun h => hexOut h.2), add_zero]
        have hnotU : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ U := fun k =>
          Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        let l0 : Fin b[i] := ⟨0, hpos_bi⟩
        have hadj := hstar_adj l0
        have hH2' : H_2'.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩) :=
          ⟨⟨⟨⟨hadj.1, fun hint => hc0K hint.1⟩, hnotX 0, hnotX l0.succ⟩, hnotU 0, hnotU l0.succ⟩, hadj.2⟩
        have hl0K : c ⟨i, l0.succ⟩ ∈ K_star := by
          by_contra hlnK; exact hexOut ⟨l0, ⟨hH2', hc0K, hlnK⟩⟩
        have h1 : 1 ≤ (starV ∩ K_star).card := Finset.card_pos.mpr
          ⟨c ⟨i, l0.succ⟩, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hl0K⟩⟩
        have h2 : 1 ≤ E_bdry.card := Finset.card_pos.mpr ⟨s(c ⟨i, 0⟩, c ⟨i, l0.succ⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l0, Finset.mem_univ _, rfl⟩,
            hH2', c ⟨i, l0.succ⟩, hl0K, Sym2.mem_mk_right ..⟩⟩
        omega
    · rw [if_neg hdisjU]; exact Nat.zero_le _

/-- **Sharp `H_out + b_2` Blue `b_x` Bound**:
Refines `blue_bx_zero_b_matching_bound` by separating boundary edges `b_2'` of `H_2 \ R` touching `K*`
(which add `+1` each, NOT `+2`) from outside edges `H_out \ R` (which add `2 * ν(H_out \ R)`). -/
theorem blue_bx_Hout_bound {N D : ℕ} (hD : 4 ≤ D)
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {b : List ℕ} (hb : IsValidSeq b)
    (c : (starForestL b).Copy (G \ R)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    2 * (b.length - X.card - (Us 3).card) +
      (countGe b 3 - X.card - (Us 3).card) +
      (∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (if h ≤ D - 1 then (Us h).card else 0))) ≤
      K_star.card + bdryEdgeCount (H_2 \ R) K_star +
        2 * matchingNum (deleteVertsEdges (H_2 \ R) K_star) := by
  intro H_2
  set U := Us 3
  set H_2' := H_2 \ R
  set H_out' := deleteVertsEdges H_2' K_star
  let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
  let starV : Fin b.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin b.length, i ≠ j → Disjoint (starV i) (starV j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro w hwi hwj
    rcases Finset.mem_image.mp hwi with ⟨li, _, rfl⟩
    rcases Finset.mem_image.mp hwj with ⟨lj, _, hEq⟩
    exact hij (Sigma.ext_iff.mp (c.injective hEq.symm)).1
  let I_X := (Finset.univ : Finset (Fin b.length)).filter (fun i => ¬ Disjoint (starV i) X)
  let I_notX := (Finset.univ : Finset (Fin b.length)) \ I_X
  have hIX_le : I_X.card ≤ X.card := by
    have hex : ∀ i ∈ I_X, ∃ w ∈ X, w ∈ starV i := fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨w, hw2, hw1⟩
    choose f hfX hfS using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_X then f i h else c ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfX i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
  have hInotX_ge : b.length - X.card ≤ I_notX.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_X)
    change I_notX.card + I_X.card = (Finset.univ : Finset (Fin b.length)).card at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
  let I_U := I_notX.filter (fun i => ¬ Disjoint (starV i) U)
  have hIU_le : I_U.card ≤ U.card := by
    have hex : ∀ i ∈ I_U, ∃ w ∈ U, w ∈ starV i := fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨w, hw2, hw1⟩
    choose f hfU hfS using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_U then f i h else c ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfU i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
  let E_bdry : Fin b.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin b[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H_2'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
  let I_out : Finset (Fin b.length) := I_notX.filter
    (fun i => i ∉ I_U ∧ ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hper : ∀ i ∈ I_notX,
      (if i ∉ I_U then 2 else 0) + (if 3 ≤ b[i] ∧ Disjoint (starV i) U then 1 else 0) +
        (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0) ≤
      (starV i ∩ K_star).card + (E_bdry i).card + (if i ∈ I_out then 2 else 0) := by
    intro i hi
    have hdisjX : Disjoint (starV i) X := by
      by_contra hnd; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
    have hpt := blue_bx_Hout_per_star hD hUs_deg hb c i hdisjX
    have hiffU : i ∉ I_U ↔ Disjoint (starV i) U := by
      simp only [I_U, Finset.mem_filter, not_and, not_not]; exact ⟨fun h => h hi, fun h _ => h⟩
    have hiffO : i ∈ I_out ↔ Disjoint (starV i) U ∧ ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      simp only [I_out, Finset.mem_filter, hiffU]; exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
    simpa only [hiffU, hiffO] using hpt
  -- Sum `hper` over `i ∈ I_notX`:
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hS_notU : ∑ i ∈ I_notX, (if i ∉ I_U then (2 : ℕ) else 0) = 2 * (I_notX \ I_U).card := by
    rw [← Finset.sum_filter, show I_notX.filter (fun i => i ∉ I_U) = I_notX \ I_U by
      ext i; simp only [Finset.mem_filter, Finset.mem_sdiff], Finset.sum_const, smul_eq_mul, mul_comm]
  have hnotU_ge : b.length - X.card - U.card ≤ (I_notX \ I_U).card := by
    have h1 := Finset.le_card_sdiff I_U I_notX; omega
  have hS_K : ∑ i ∈ I_notX, (starV i ∩ K_star).card ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hS_bdry : ∑ i ∈ I_notX, (E_bdry i).card ≤ bdryEdgeCount H_2' K_star := by
    have hdisjE : (I_notX : Set (Fin b.length)).PairwiseDisjoint E_bdry := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro e hei hej
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hei).1 with ⟨li, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hej).1 with ⟨lj, _, hEq⟩
      have hm1 : c ⟨i, 0⟩ ∈ starV i := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      have hm2 : c ⟨i, 0⟩ ∈ starV j := by
        rcases Sym2.eq_iff.mp hEq.symm with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨lj.succ, Finset.mem_univ _, rfl⟩
      exact Finset.disjoint_left.mp (hSV_disj i j hij) hm1 hm2
    rw [← Finset.card_biUnion hdisjE]
    unfold bdryEdgeCount
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ e he => by
      have h2 := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨by convert H_2'.mem_edgeFinset.mpr h2.1, h2.2⟩)
  have hS_out : ∑ i ∈ I_notX, (if i ∈ I_out then 2 else 0) = 2 * I_out.card := by
    rw [← Finset.sum_filter, show I_notX.filter (fun i => i ∈ I_out) = I_out by
      ext i; simp only [Finset.mem_filter, I_out]; tauto, Finset.sum_const, smul_eq_mul, mul_comm]
  have hIout_le : I_out.card ≤ matchingNum H_out' := by
    choose l_out hl_out using fun (i : Fin b.length) (hi : i ∈ I_out) => (Finset.mem_filter.mp hi).2.2
    let M : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet
      ((I_out.attach.image (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_out p.1 p.2).succ⟩)) : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))
    have hMle : M ≤ H_out' := by
      intro x y ⟨hmem, _⟩
      rcases Finset.mem_image.mp hmem with ⟨⟨i, hi⟩, _, hEq⟩
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl_out i hi
      · exact (hl_out i hi).symm
    have hMdeg : ∀ v, M.degree v ≤ 1 := fun v => by
      rw [← M.card_neighborFinset_eq_degree]
      refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
      have h1 := (mem_neighborFinset ..).mp hw₁; have h2 := (mem_neighborFinset ..).mp hw₂
      rcases Finset.mem_image.mp h1.1 with ⟨⟨i₁, hi₁⟩, _, hEq₁⟩
      rcases Finset.mem_image.mp h2.1 with ⟨⟨i₂, hi₂⟩, _, hEq₂⟩
      have hvi₁ : v ∈ starV i₁ := by
        rcases Sym2.eq_iff.mp hEq₁ with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(l_out i₁ hi₁).succ, Finset.mem_univ _, rfl⟩
      have hvi₂ : v ∈ starV i₂ := by
        rcases Sym2.eq_iff.mp hEq₂ with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(l_out i₂ hi₂).succ, Finset.mem_univ _, rfl⟩
      have hi12 : i₁ = i₂ := by
        by_contra hne; exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) hvi₁ hvi₂
      subst hi12
      have hEq12 := hEq₁.symm.trans hEq₂
      rcases Sym2.eq_iff.mp hEq12 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (H_out'.ne_of_adj (hMle h2))
    have hinj : Set.InjOn (fun p : { i // i ∈ I_out } => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_out p.1 p.2).succ⟩))
        (I_out.attach : Set { i // i ∈ I_out }) := by
      intro p₁ _ p₂ _ hEq
      have hm1 : c ⟨p₁.1, 0⟩ ∈ starV p₁.1 := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      have hm2 : c ⟨p₁.1, 0⟩ ∈ starV p₂.1 := by
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨(l_out p₂.1 p₂.2).succ, Finset.mem_univ _, rfl⟩
      have h12 : p₁.1 = p₂.1 := by
        by_contra hne; exact Finset.disjoint_left.mp (hSV_disj p₁.1 p₂.1 hne) hm1 hm2
      exact Subtype.ext h12
    have hMcard : I_out.card ≤ M.edgeSet.ncard := by
      have hsub : I_out.attach.image (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_out p.1 p.2).succ⟩)) ⊆ M.edgeFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨⟨i, hi⟩, _, rfl⟩
        exact mem_edgeFinset.mpr ⟨Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩,
          H_out'.ne_of_adj (hl_out i hi)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach] at hc
      have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hle := le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun w => by convert hMdeg w, rfl⟩
    omega
  have hge_layer : ∀ h : ℕ, ∀ W : Finset (Fin N),
      countGe b h - X.card - W.card ≤
        ∑ i ∈ I_notX, if h ≤ b[i] ∧ Disjoint (starV i) W then 1 else 0 := by
    intro h W
    let I_h := (Finset.univ : Finset (Fin b.length)).filter (fun i => h ≤ b[i])
    let I_W := (Finset.univ : Finset (Fin b.length)).filter (fun i => ¬ Disjoint (starV i) W)
    have hIh_card : I_h.card = countGe b h := (countGe_eq_card_fin b h).symm
    have hIW_le : I_W.card ≤ W.card := by
      have hex : ∀ i ∈ I_W, ∃ w ∈ W, w ∈ starV i := fun i hi => by
        obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
        exact ⟨w, hw2, hw1⟩
      choose f hfW hfS using hex
      refine Finset.card_le_card_of_injOn (fun i => if hi : i ∈ I_W then f i hi else c ⟨i, 0⟩)
        (fun i hi => by
          have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
          exact Finset.mem_coe.mpr (hfW i hi')) ?_
      intro i₁ hi₁ i₂ hi₂ hEq
      have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
      dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
      by_contra hne
      exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
    have hsub : I_h \ (I_X ∪ I_W) ⊆ I_notX.filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) W) := by
      intro i hi; rcases Finset.mem_sdiff.mp hi with ⟨hih, hnot⟩
      rw [Finset.mem_union, not_or] at hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot.1⟩,
        (Finset.mem_filter.mp hih).2, ?_⟩
      by_contra hnd; exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
    have hc := Finset.card_le_card hsub
    have hsum_eq : (∑ i ∈ I_notX, if h ≤ b[i] ∧ Disjoint (starV i) W then 1 else 0) =
        (I_notX.filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) W)).card := by
      rw [← Finset.sum_filter]; simp
    have hsdiff := Finset.le_card_sdiff (I_X ∪ I_W) I_h
    have hun := Finset.card_union_le I_X I_W
    rw [hsum_eq]; omega
  have hS_3 := hge_layer 3 U
  have hS_icc : ∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (Us' h).card) ≤
      ∑ i ∈ I_notX, ∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun h _ => hge_layer h (Us' h))
  have hS_icc' : ∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (if h ≤ D - 1 then (Us h).card else 0)) =
      ∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (Us' h).card) :=
    Finset.sum_congr rfl (fun h _ => by simp only [Us']; split_ifs <;> simp)
  rw [hS_notU, hS_out] at hsum
  omega

private lemma countGe_sum_le_of_residual_degree {N D k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2)
    {R H_R : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hRsub : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    (hdeg : ∀ v : Fin N, H_R.degree v ≤ k)
    {a : List ℕ} (c : (starForestL a).Copy R) :
    (3 - k) * countGe a (k + 1) + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ K_star.card := by
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro w hwi hwj
    rcases Finset.mem_image.mp hwi with ⟨li, _, rfl⟩
    rcases Finset.mem_image.mp hwj with ⟨lj, _, hEq⟩
    exact hij (Sigma.ext_iff.mp (c.injective hEq.symm)).1
  have hper : ∀ i : Fin a.length,
      (if k + 1 ≤ a[i] then 3 - k else 0) + (∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) ≤
        (starV i ∩ K_star).card := by
    intro i
    by_cases h3 : k + 1 ≤ a[i]
    · have hc0K : c ⟨i, 0⟩ ∈ K_star := by
        by_contra hnot
        have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          exact (mem_neighborFinset ..).mpr ((hRsub _ _ hadj).resolve_left (fun h => hnot h.1))
        have hinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            H_R.card_neighborFinset_eq_degree] at hc
        have := hdeg (c ⟨i, 0⟩); omega
      let L_out := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
      have hLout_le : L_out.card ≤ k := by
        have hsub : L_out.image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          exact (mem_neighborFinset ..).mpr ((hRsub _ _ hadj).resolve_left (fun h => (Finset.mem_filter.mp hl).2 h.2))
        have hinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, H_R.card_neighborFinset_eq_degree] at hc
        exact le_trans hc (hdeg (c ⟨i, 0⟩))
      have hSV_card : (starV i).card = a[i] + 1 := by
        have hinj : Function.Injective (fun l : Fin (a[i] + 1) => c ⟨i, l⟩) := fun l₁ l₂ h =>
          eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
        dsimp only [starV]
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsdiff : (starV i \ K_star).card ≤ L_out.card := by
        have hsub : starV i \ K_star ⊆ L_out.image (fun l => c ⟨i, l.succ⟩) := by
          intro w hw; rcases Finset.mem_sdiff.mp hw with ⟨hwV, hwnK⟩
          rcases Finset.mem_image.mp hwV with ⟨k, _, rfl⟩
          revert hwnK; refine Fin.cases (fun hwnK => absurd hc0K hwnK) (fun l hwnK => ?_) k
          exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnK⟩, rfl⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hpart := Finset.card_sdiff_add_card_inter (starV i) K_star
      have hsum_le : (∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) ≤ a[i] - 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hsub : (Finset.Icc 3 D).filter (fun h => h ≤ a[i]) ⊆ Finset.Icc 3 a[i] := fun h hh =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      rw [if_pos h3]; omega
    · have hz : (∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun h hh => if_neg (fun h' => by have := (Finset.mem_Icc.mp hh).1; omega))
      rw [if_neg h3, hz]; omega
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper i)
  rw [Finset.sum_add_distrib] at hsum
  have h1 : (∑ i : Fin a.length, if k + 1 ≤ a[i] then 3 - k else 0) =
      (3 - k) * countGe a (k + 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    exact (countGe_eq_card_fin a (k + 1)).symm
  have h2 : (∑ i : Fin a.length, ∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) =
      ∑ h ∈ Finset.Icc 3 D, countGe a h := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun h _ => by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact (countGe_eq_card_fin a h).symm)
  have hK : ∑ i : Fin a.length, (starV i ∩ K_star).card ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  omega

lemma a_top_deg2_c3_add_sum_le {N D : ℕ}
    {R H_R : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hRsub : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    (hdeg : ∀ v : Fin N, H_R.degree v ≤ 2)
    {a : List ℕ} (c : (starForestL a).Copy R) :
    countGe a 3 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ K_star.card := by
  simpa only [Nat.reduceSub, Nat.reduceAdd, one_mul] using
    countGe_sum_le_of_residual_degree (k := 2) (D := D) (by decide) le_rfl hRsub hdeg c

lemma a_top_deg1_two_c2_add_sum_le {N D : ℕ}
    {R H_R : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hRsub : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    (hdeg : ∀ v : Fin N, H_R.degree v ≤ 1)
    {a : List ℕ} (c : (starForestL a).Copy R) :
    2 * countGe a 2 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ K_star.card := by
  simpa only [Nat.reduceSub, Nat.reduceAdd] using
    countGe_sum_le_of_residual_degree (k := 1) (D := D) le_rfl (by decide) hRsub hdeg c

/-- **`a_top` Dichotomy when `|U| ≤ t' - 1` (`t' = b.length - X.card`)**:
Produces either the `full` branch (greedy deg-2 peel of `H_2` exhausts all `t' - 1 - |U|` vertices)
or the `match` branch (hits `Δ(H_mid) ≤ 1` and finishes with `smart_u1_matching_bound_allKs`). -/
theorem leaf2_c2_inT_a_top_dichotomy {N D : ℕ}
    {G : SimpleGraph (Fin N)} {K_star X U : Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hUdeg : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hnu_ab : matchingNum G ≤ a.length + b.length - 2)
    (hs_gt : K_star.card / 2 + X.card < a.length)
    (hr_lt : X.card < b.length)
    (hU_le : U.card ≤ b.length - X.card - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    let w_star := K_star.card / 2
    let t' := b.length - X.card
    (excessSum a + a.length + 2 * (t' - 1) ≤ 2 * w_star + 2 * U.card + H_2.edgeSet.ncard ∧
      excessSum a + 2 * a.length + 4 * (t' - 1) ≤ 2 * w_star + 1 + 4 * U.card + 2 * H_2.edgeSet.ncard ∧
      2 * (t' - 1) ≤ 2 * U.card + H_2.edgeSet.ncard ∧
      matchingNum H_2 + (t' - 1) ≤ U.card + H_2.edgeSet.ncard ∧
      countGe a 3 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ 2 * w_star + 1) ∨
    (excessSum a + a.length + (t' - 1) ≤ w_star + X.card + 2 * U.card + H_2.edgeSet.ncard ∧
      tauK H_2 1 + (t' - 1) ≤ U.card + H_2.edgeSet.ncard ∧
      2 * countGe a 2 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ 2 * w_star + 1) := by
  intro H_2 w_star t'
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hKcard : K_star.card = 2 * w_star + 1 := by
    have hodd := hK.hodd; rcases hodd with ⟨k, hk⟩; omega
  have hred_of : ∀ (W_B : Finset (Fin N)), W_B.card ≤ t' - 1 →
      ∃ (R : SimpleGraph (Fin N)),
        (∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H W_B).Adj x y) ∧
        Nonempty ((starForestL a).Copy R) := by
    intro W_B hWc
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H W_B).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with hred | hblue
    · exact ⟨R, fun _ _ h => h.2, hred⟩
    · obtain ⟨cB⟩ := hblue; exfalso
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
          x ∈ X ∨ y ∈ X ∨ x ∈ W_B ∨ y ∈ W_B ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        by_contra hno; push Not at hno
        rcases hno with ⟨_, hxX, hyX, hxW, hyW, _⟩
        by_cases hKxy : x ∈ K_star ∧ y ∈ K_star
        · exact hnotR ⟨hGxy, Or.inl hKxy⟩
        · exact hnotR ⟨hGxy, Or.inr ⟨⟨⟨hGxy, fun h => hKxy ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxW, hyW⟩⟩
      have hle := blue_starForest_le_starCover hb hB_cov cB
      simp only [Finset.sum_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty] at hle
      omega
  have hdel_union : ∀ (G0 : SimpleGraph (Fin N)) (S1 S2 : Finset (Fin N)),
      deleteVertsEdges G0 (S1 ∪ S2) = deleteVertsEdges (deleteVertsEdges G0 S1) S2 := by
    intro G0 S1 S2; ext x y
    simp only [deleteVertsEdges, Finset.mem_union, not_or]; tauto
  obtain ⟨U_2, hU2_le, _, hU2_e, hU2_end⟩ := greedy_peel_deg_ge H_2 (d_min := 2) (by omega) ((t' - 1) - U.card)
  set H_mid := deleteVertsEdges H_2 U_2
  have hU2_tot : (U ∪ U_2).card ≤ t' - 1 := le_trans (Finset.card_union_le ..) (by omega)
  have hHmid_eq : deleteVertsEdges H (U ∪ U_2) = H_mid := hdel_union H U U_2
  rcases hU2_end with hfull | hdeg1
  · left
    obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of (U ∪ U_2) hU2_tot
    have h1 := (red_Kstar_HR_edge_bounds (Ks₁ := ∅) (K_star := K_star)
      (H_R := deleteVertsEdges H (U ∪ U_2))
      (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).1
    simp only [Finset.sum_empty, List.drop_zero, hHmid_eq] at h1
    have h1ex := (red_Kstar_HR_extra_bounds (Ks₁ := ∅) (K_star := K_star)
      (H_R := deleteVertsEdges H (U ∪ U_2))
      (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).1
    simp only [Finset.sum_empty, List.drop_zero, hHmid_eq] at h1ex
    -- Also `matchingNum H_2 ≤ U_2.card + H_mid.edgeSet.ncard`:
    have hnu_split : matchingNum H_2 ≤ U_2.card + H_mid.edgeSet.ncard := by
      obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum H_2
      let M_mid := deleteVertsEdges M U_2
      have hMmid_le : M_mid.edgeFinset ⊆ H_mid.edgeFinset := fun e he => by
        induction e using Sym2.ind with | _ x y =>
        have h := mem_edgeFinset.mp he; exact mem_edgeFinset.mpr ⟨hMle h.1, h.2.1, h.2.2⟩
      have hMmid_sub : M_mid.edgeFinset ⊆ M.edgeFinset := fun e he => by
        induction e using Sym2.ind with | _ x y => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
      have hdiff_le : (M.edgeFinset \ M_mid.edgeFinset).card ≤ U_2.card := by
        have hex : ∀ e ∈ M.edgeFinset \ M_mid.edgeFinset, ∃ u ∈ U_2, u ∈ e := fun e he => by
          rcases Finset.mem_sdiff.mp he with ⟨heM, henot⟩
          induction e using Sym2.ind with | _ x y =>
          have hab := mem_edgeFinset.mp heM
          by_cases hx : x ∈ U_2
          · exact ⟨x, hx, Sym2.mem_mk_left x y⟩
          · have hy : y ∈ U_2 := by by_contra hy; exact henot (mem_edgeFinset.mpr ⟨hab, hx, hy⟩)
            exact ⟨y, hy, Sym2.mem_mk_right x y⟩
        choose f hfU hfe using hex
        by_cases hne : (M.edgeFinset \ M_mid.edgeFinset).Nonempty
        · obtain ⟨e0, he0⟩ := hne
          refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ M.edgeFinset \ M_mid.edgeFinset then f e h else f e0 he0)
            (fun e he => by
              have he' := Finset.mem_coe.mp he; dsimp only; rw [dif_pos he']
              exact Finset.mem_coe.mpr (hfU e he')) ?_
          intro e1 he1 e2 he2 hEq
          have he1' := Finset.mem_coe.mp he1; have he2' := Finset.mem_coe.mp he2
          dsimp only at hEq; rw [dif_pos he1', dif_pos he2'] at hEq
          set u := f e1 he1'
          have hu1 : u ∈ e1 := hfe e1 he1'
          have hu2 : u ∈ e2 := hEq ▸ hfe e2 he2'
          have hM1 : e1 ∈ M.edgeFinset := (Finset.mem_sdiff.mp he1').1
          have hM2 : e2 ∈ M.edgeFinset := (Finset.mem_sdiff.mp he2').1
          have hnb : ∀ e ∈ M.edgeFinset, u ∈ e → ∃ w, M.Adj u w ∧ e = s(u, w) := by
            intro e heM hue
            revert heM hue; induction e using Sym2.ind with | _ a' b' =>
            intro heM hue
            have h' : M.Adj a' b' := mem_edgeFinset.mp heM
            rcases Sym2.mem_iff.mp hue with rfl | rfl
            · exact ⟨b', h', rfl⟩
            · exact ⟨a', h'.symm, Sym2.eq_swap⟩
          rcases hnb e1 hM1 hu1 with ⟨w1, hw1, heq1⟩
          rcases hnb e2 hM2 hu2 with ⟨w2, hw2, heq2⟩
          have hcard1 : (M.neighborFinset u).card ≤ 1 := by rw [M.card_neighborFinset_eq_degree]; exact hMdeg u
          have hw12 : w1 = w2 := Finset.card_le_one.mp hcard1 w1 ((mem_neighborFinset ..).mpr hw1)
            w2 ((mem_neighborFinset ..).mpr hw2)
          rw [heq1, heq2, hw12]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
      have hc := Finset.card_sdiff_add_card_eq_card hMmid_sub
      have hcm := Finset.card_le_card hMmid_le
      have h1' : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      have h2' : H_mid.edgeFinset.card = H_mid.edgeSet.ncard := by rw [← H_mid.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hc3 := a_top_deg2_c3_add_sum_le (D := D) (R := R) (H_R := H_mid)
      (fun x y h => by rw [← hHmid_eq]; exact hRsub x y h)
      (fun v => le_trans (degree_le_of_le (deleteVertsEdges_le H_2 U_2)) (hUdeg v)) c
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · right
    set k₁ := (t' - 1) - U.card - U_2.card
    have hHmid_le_G : H_mid ≤ G := fun _ _ h => h.1.1.1.1
    have htau_le : tauK H_2 1 ≤ U_2.card :=
      Nat.sInf_le ⟨U_2, rfl, (hasABColoring_zero_iff _ 1).mpr hdeg1⟩
    by_cases hk₁_gt : H_mid.edgeSet.ncard < k₁
    · exfalso
      let R_K : SimpleGraph (Fin N) := inducedOn G K_star
      rcases hArr R_K (fun _ _ h => h.2.2) with hred | hblue
      · obtain ⟨c⟩ := hred
        have h1 := (red_Kstar_HR_extra_bounds (Ks₁ := ∅) (K_star := K_star)
          (H_R := (⊥ : SimpleGraph (Fin N)))
          (fun _ _ (h : R_K.Adj _ _) => Or.inr (Or.inl ⟨h.1, h.2.1⟩)) ha c).1
        simp only [Finset.sum_empty, List.drop_zero, SimpleGraph.edgeSet_bot, Set.ncard_empty, mul_zero, add_zero] at h1
        omega
      · obtain ⟨cB⟩ := hblue
        have hB_cov : ∀ x y, (G \ R_K).Adj x y →
            (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
            x ∈ X ∨ y ∈ X ∨ x ∈ U ∪ U_2 ∨ y ∈ U ∪ U_2 ∨ H_mid.Adj x y := by
          intro x y ⟨hGxy, hnotRK⟩
          by_contra hno; push Not at hno
          rcases hno with ⟨_, hxX, hyX, hxU, hyU, hnotM⟩
          have hKxy : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun ⟨hx, hy⟩ => hnotRK ⟨hx, hy, hGxy⟩
          exact hnotM ⟨⟨⟨⟨hGxy, fun h => hKxy ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩,
            fun h => hxU (Finset.mem_union_left _ h), fun h => hyU (Finset.mem_union_left _ h)⟩,
            fun h => hxU (Finset.mem_union_right _ h), fun h => hyU (Finset.mem_union_right _ h)⟩
        have hle := blue_starForest_le_starCover hb hB_cov cB
        simp only [Finset.sum_empty] at hle
        have hcU := Finset.card_union_le U U_2
        omega
    · push Not at hk₁_gt
      obtain ⟨U₁, hU₁_card, hHR_sum, hsmart⟩ := smart_u1_matching_bound_allKs hHmid_le_G hdeg1
        (Ks := [K_star]) (List.nodup_singleton K_star) (List.pairwise_singleton ..)
        (fun K hK => by rw [List.mem_singleton.mp hK]; exact hnuK) hk₁_gt
      set H_R := deleteVertsEdges H_mid U₁
      have hVall : ([K_star] : List (Finset (Fin N))).toFinset.biUnion id = K_star := by simp
      rw [hVall] at hsmart
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsmart
      have hHR_eq : deleteVertsEdges H (U ∪ U_2 ∪ U₁) = H_R := by rw [hdel_union, hdel_union]
      have hUc : (U ∪ U_2 ∪ U₁).card ≤ t' - 1 :=
        le_trans (Finset.card_union_le ..) (le_trans (Nat.add_le_add_right (Finset.card_union_le ..) _) (by omega))
      obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of (U ∪ U_2 ∪ U₁) hUc
      have hHR_deg1 : ∀ v, H_R.degree v ≤ 1 := fun v =>
        le_trans (degree_le_of_le (deleteVertsEdges_le H_mid U₁)) (hdeg1 v)
      have h2 := (red_Kstar_HR_edge_bounds (Ks₁ := ∅) (K_star := K_star)
        (H_R := deleteVertsEdges H (U ∪ U_2 ∪ U₁))
        (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).2
        (fun v => by rw [hHR_eq]; exact hHR_deg1 v)
      simp only [Finset.sum_empty, List.drop_zero, hHR_eq] at h2
      have hbdry_le : bdryEdgeCount H_R K_star ≤ H_R.edgeSet.ncard := by
        unfold bdryEdgeCount
        rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
        exact Finset.card_le_card (Finset.filter_subset ..)
      have h2' : excessSum a + 2 * a.length + bdryEdgeCount H_R K_star ≤ 2 * w_star + 1 + 2 * H_R.edgeSet.ncard := by
        omega
      have hc2 := a_top_deg1_two_c2_add_sum_le (D := D) (R := R) (H_R := H_R)
        (fun x y h => by rw [← hHR_eq]; exact hRsub x y h) hHR_deg1 c
      have hmain_eq : excessSum a + a.length + (t' - 1) ≤ w_star + X.card + 2 * U.card + H_2.edgeSet.ncard := by
        rcases hsmart with hmatch | hbdry_eq
        · have hmatch' : w_star + k₁ + H_R.edgeSet.ncard ≤ a.length + (b.length - 1) - 1 + bdryEdgeCount H_R K_star := by
            have : a.length + b.length - 2 = a.length + (b.length - 1) - 1 := by omega
            have hsub : w_star + k₁ + H_R.edgeSet.ncard - bdryEdgeCount H_R K_star ≤ matchingNum G := hmatch
            omega
          omega
        · omega
      exact ⟨hmain_eq, by omega, by omega⟩

end Erdos561
