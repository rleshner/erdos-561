module

public import Erdos561.Gap2.Core.Gap2Peel

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma degree_le_of_le_fin {N : ℕ} {G H : SimpleGraph (Fin N)} (hle : G ≤ H) (w : Fin N) :
    G.degree w ≤ H.degree w := degree_le_of_le hle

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
lemma matchingNum_disj_add {N : ℕ} (G₁ G₂ : SimpleGraph (Fin N))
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

/-- Peeling at heights two and three pays for the matching and both coloring costs. -/
theorem matchingNum_add_tau10_add_tau11_le_edges {N : ℕ} (G : SimpleGraph (Fin N)) :
    matchingNum G + tauAB G 1 0 + tauAB G 1 1 ≤ G.edgeSet.ncard := by
  have bound := simultaneous_nu_tauAB_peel G 3 (fun _ => 1) (fun h => h-2)
    (fun h hh => by have := (Finset.mem_Icc.mp hh).1; omega)
  rw [show Finset.Icc 2 3 = {2,3} from by decide, Finset.sum_pair (by decide)] at bound
  exact (Nat.add_assoc ..).le.trans bound

end Erdos561
