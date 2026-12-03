module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2
public import Erdos561.Gap3.Leaf2.Gap3Leaf2RegimeI

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Subadditivity of `matchingNum` under graph union `A ⊔ B`. -/
private lemma matchingNum_sup_le {N : ℕ} (A B : SimpleGraph (Fin N)) :
    matchingNum (A ⊔ B) ≤ matchingNum A + matchingNum B := by
  obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (A ⊔ B)
  let MA : SimpleGraph (Fin N) := M ⊓ A
  let MB : SimpleGraph (Fin N) := M ⊓ B
  have hMA_le : MA ≤ A := inf_le_right
  have hMB_le : MB ≤ B := inf_le_right
  have hMA_deg : ∀ v : Fin N, MA.degree v ≤ 1 := fun v =>
    le_trans (degree_le_of_le (v := v) inf_le_left) (hMdeg v)
  have hMB_deg : ∀ v : Fin N, MB.degree v ≤ 1 := fun v =>
    le_trans (degree_le_of_le (v := v) inf_le_left) (hMdeg v)
  have hsub : M.edgeFinset ⊆ MA.edgeFinset ∪ MB.edgeFinset := by
    intro e he; induction e using Sym2.ind with | _ x y =>
    have hMxy := mem_edgeFinset.mp he
    rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset]
    rcases hMle hMxy with hA | hB
    · exact Or.inl ⟨hMxy, hA⟩
    · exact Or.inr ⟨hMxy, hB⟩
  have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
  have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
  have hMAe : MA.edgeFinset.card = MA.edgeSet.ncard := by rw [← MA.coe_edgeFinset, Set.ncard_coe_finset]
  have hMBe : MB.edgeFinset.card = MB.edgeSet.ncard := by rw [← MB.coe_edgeFinset, Set.ncard_coe_finset]
  have hnuA := le_matchingNum_of_hasMatchingOfSize ⟨MA, hMA_le, fun v => by convert hMA_deg v, rfl⟩
  have hnuB := le_matchingNum_of_hasMatchingOfSize ⟨MB, hMB_le, fun v => by convert hMB_deg v, rfl⟩
  omega

/-- Helper: If `H` has `Δ(H) ≤ 2`, `q ≤ matchingNum H`, and every nonempty subgraph `K ≤ H`
has a vertex of degree `1` (i.e. `H` is acyclic / a union of paths), then
`∃ R ≤ H, matchingNum R ≤ q ∧ matchingNum (H \ R) + q ≤ matchingNum H`. -/
private lemma deg_le_two_acyclic_nu_drop {N : ℕ} :
    ∀ (q : ℕ) (H : SimpleGraph (Fin N)),
      (∀ v : Fin N, H.degree v ≤ 2) →
      (∀ K : SimpleGraph (Fin N), K ≤ H → K.edgeSet.Nonempty → ∃ z : Fin N, K.degree z = 1) →
      q ≤ matchingNum H →
      ∃ R : SimpleGraph (Fin N), R ≤ H ∧ matchingNum R ≤ q ∧
        matchingNum (H \ R) + q ≤ matchingNum H := by
  intro q
  induction q with
  | zero =>
    intro H _ _ _
    refine ⟨⊥, bot_le, ?_, ?_⟩
    · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have hMe : M.edgeSet.ncard = 0 := by
        have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
        simp at this; omega
      omega
    · have hEq : H \ ⊥ = H := by ext x y; simp
      rw [hEq, add_zero]
  | succ q ih =>
    intro H hdeg hacyc hq
    have hHne : H.edgeSet.Nonempty := by
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H
      have hMne : M.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      exact hMne.mono (SimpleGraph.edgeSet_mono hMle)
    obtain ⟨u, hu1⟩ := hacyc H le_rfl hHne
    obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree, hu1]; omega : 0 < (H.neighborFinset u).card)
    have huv : H.Adj u v := (mem_neighborFinset ..).mp hv_mem
    -- Let `R₀` be all edges of `H` incident to `v`, and `H' := deleteVertsEdges H {v}` (`= H \ R₀`).
    let R₀ : SimpleGraph (Fin N) :=
      { Adj := fun x y => H.Adj x y ∧ (x = v ∨ y = v)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩ }
    set H' := deleteVertsEdges H {v}
    have hR0_le : R₀ ≤ H := fun _ _ h => h.1
    have hR0_nu : matchingNum R₀ ≤ 1 := by
      obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum R₀
      have hsub : M.edgeFinset ⊆ (M.neighborFinset v).image (fun w => s(v, w)) := by
        intro e he; induction e using Sym2.ind with | _ x y =>
        have hMxy := mem_edgeFinset.mp he
        rcases (hMle hMxy).2 with rfl | rfl
        · exact Finset.mem_image.mpr ⟨y, (mem_neighborFinset ..).mpr hMxy, rfl⟩
        · exact Finset.mem_image.mpr ⟨x, (mem_neighborFinset ..).mpr hMxy.symm, Sym2.eq_swap⟩
      have hc : M.edgeFinset.card ≤ 1 := le_trans (Finset.card_le_card hsub)
        (le_trans Finset.card_image_le (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg v))
      have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hH'_eq : H \ R₀ = H' := by
      ext x y; simp only [sdiff_adj, R₀, H', deleteVertsEdges, Finset.mem_singleton]; tauto
    -- Both `u` and `v` are isolated in `H'`, so any matching `M'` of `H'` extends by `s(u, v)` in `H`!
    have hu_iso : ∀ z, ¬ H'.Adj u z := fun z hz => by
      have hne : z ≠ v := fun h => hz.2.2 (Finset.mem_singleton.mpr h)
      have hsub : ({v, z} : Finset (Fin N)) ⊆ H.neighborFinset u := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
        · exact (mem_neighborFinset ..).mpr huv
        · rw [Finset.mem_singleton.mp h2]; exact (mem_neighborFinset ..).mpr hz.1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne.symm, H.card_neighborFinset_eq_degree, hu1] at hc; omega
    have hnu_drop : matchingNum H' + 1 ≤ matchingNum H := by
      obtain ⟨M', hM'le, hM'deg, hM'c⟩ := hasMatchingOfSize_matchingNum H'
      let Euv : SimpleGraph (Fin N) :=
        { Adj := fun x y => (x = u ∧ y = v) ∨ (x = v ∧ y = u)
          symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
          loopless := ⟨fun x h => by rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩; exact huv.ne h2; exact huv.ne h2.symm⟩ }
      let M := M' ⊔ Euv
      have hMle : M ≤ H := sup_le (le_trans hM'le (deleteVertsEdges_le H {v}))
        (fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm)
      have hMdeg : ∀ w : Fin N, M.degree w ≤ 1 := fun w => by
        by_cases hwu : w = u
        · subst hwu
          have heq : M.neighborFinset w = {v} := by
            ext z; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · rintro (h1 | (⟨_, rfl⟩ | ⟨h1, _⟩))
              · exact absurd (hM'le h1) (hu_iso z)
              · rfl
              · exact absurd h1 huv.ne
            · rintro rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          rw [← M.card_neighborFinset_eq_degree, heq, Finset.card_singleton]
        · by_cases hwv : w = v
          · subst hwv
            have heq : M.neighborFinset w = {u} := by
              ext z; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · rintro (h1 | (⟨h1, _⟩ | ⟨_, rfl⟩))
                · exact absurd (Finset.mem_singleton_self w) (hM'le h1).2.1
                · exact absurd h1.symm huv.ne
                · rfl
              · rintro rfl; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            rw [← M.card_neighborFinset_eq_degree, heq, Finset.card_singleton]
          · have heq : M.neighborFinset w = M'.neighborFinset w := by
              ext z; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
              exact ⟨fun h => h.elim id (fun h' => h'.elim (fun ⟨h1, _⟩ => absurd h1 hwu) (fun ⟨h1, _⟩ => absurd h1 hwv)), Or.inl⟩
            rw [← M.card_neighborFinset_eq_degree, heq, M'.card_neighborFinset_eq_degree]; exact hM'deg w
      have hnot_in : s(u, v) ∉ M'.edgeFinset := fun h => hu_iso v (hM'le (mem_edgeFinset.mp h))
      have hsub : insert s(u, v) M'.edgeFinset ⊆ M.edgeFinset := fun e he => by
        rcases Finset.mem_insert.mp he with rfl | h2
        · exact mem_edgeFinset.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · induction e using Sym2.ind with | _ x y => exact mem_edgeFinset.mpr (Or.inl (mem_edgeFinset.mp h2))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot_in] at hc
      have hM'e : M'.edgeFinset.card = M'.edgeSet.ncard := by rw [← M'.coe_edgeFinset, Set.ncard_coe_finset]
      have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      have hnuM := le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun w => by convert hMdeg w, rfl⟩
      omega
    have hH'_deg : ∀ w : Fin N, H'.degree w ≤ 2 := fun w =>
      le_trans (degree_le_of_le (deleteVertsEdges_le H {v})) (hdeg w)
    have hH'_acyc : ∀ K : SimpleGraph (Fin N), K ≤ H' → K.edgeSet.Nonempty → ∃ z : Fin N, K.degree z = 1 :=
      fun K hK => hacyc K (le_trans hK (deleteVertsEdges_le H {v}))
    by_cases hq' : q ≤ matchingNum H'
    · obtain ⟨R', hR'le, hR'nu, hR'bd⟩ := ih H' hH'_deg hH'_acyc hq'
      refine ⟨R₀ ⊔ R', sup_le hR0_le (le_trans hR'le (deleteVertsEdges_le H {v})), ?_, ?_⟩
      · exact le_trans (matchingNum_sup_le R₀ R') (by omega)
      · have hsdiff : H \ (R₀ ⊔ R') = H' \ R' := by
          ext x y; simp only [sdiff_adj, sup_adj, R₀, H', deleteVertsEdges, Finset.mem_singleton]; tauto
        rw [hsdiff]; omega
    · -- `matchingNum H' < q`: take `R := H`! `matchingNum H ≤ matchingNum H' + 1`? No, `R = R₀ ⊔ H'` has `ν(R) ≤ 1 + ν(H') ≤ q`!
      refine ⟨R₀ ⊔ H', sup_le hR0_le (deleteVertsEdges_le H {v}), ?_, ?_⟩
      · exact le_trans (matchingNum_sup_le R₀ H') (by omega)
      · have hsdiff : H \ (R₀ ⊔ H') = ⊥ := by
          ext x y; simp only [sdiff_adj, sup_adj, R₀, H', deleteVertsEdges, Finset.mem_singleton, bot_adj]
          tauto
        rw [hsdiff]
        have hbot : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
          obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
          have hMe : M.edgeSet.ncard = 0 := by
            have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
            simp at this; omega
          omega
        omega

/-- **Exact-Minus-One `Δ ≤ 2` Matching Drop**:
For ANY graph `H` with `Δ(H) ≤ 2` and ANY `q ≤ matchingNum H`:
`∃ R ≤ H, matchingNum R ≤ q ∧ matchingNum (H \ R) + q ≤ matchingNum H + 1`! -/
theorem deg_le_two_nu_drop_exact_minus_one {N : ℕ} {H : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) {q : ℕ} (hq : q ≤ matchingNum H) :
    ∃ R : SimpleGraph (Fin N), R ≤ H ∧ matchingNum R ≤ q ∧
      matchingNum (H \ R) + q ≤ matchingNum H + 1 := by
  suffices hmain : ∀ m : ℕ, ∀ (H₀ : SimpleGraph (Fin N)), H₀.edgeSet.ncard = m →
      (∀ v : Fin N, H₀.degree v ≤ 2) → ∀ q₀ : ℕ, q₀ ≤ matchingNum H₀ →
      ∃ R : SimpleGraph (Fin N), R ≤ H₀ ∧ matchingNum R ≤ q₀ ∧
        matchingNum (H₀ \ R) + q₀ ≤ matchingNum H₀ + 1 by
    exact hmain H.edgeSet.ncard H rfl hdeg q hq
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H₀ hm hdeg₀ q₀ hq₀
    by_cases hq0 : q₀ = 0
    · subst hq0
      refine ⟨⊥, bot_le, ?_, ?_⟩
      · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have hMe : M.edgeSet.ncard = 0 := by
          have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
          simp at this; omega
        omega
      · have hEq : H₀ \ ⊥ = H₀ := by ext x y; simp
        rw [hEq, add_zero]; omega
    · have hHne : H₀.edgeSet.Nonempty := by
        obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H₀
        have hMne : M.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
        exact hMne.mono (SimpleGraph.edgeSet_mono hMle)
      obtain ⟨e₀, he₀⟩ := hHne
      induction e₀ using Sym2.ind with
      | _ u₀ v₀ =>
        have huv₀ : H₀.Adj u₀ v₀ := he₀
        set C : Finset (Fin N) := Finset.univ.filter (fun w => H₀.Reachable u₀ w)
        set H_C := inducedOn H₀ C
        set H_rest := deleteVertsEdges H₀ C
        have hC_closed : ∀ x ∈ C, ∀ y, H₀.Adj x y → y ∈ C := fun x hx y hxy =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hxy.reachable⟩
        have hu0C : u₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u₀⟩
        have hv0C : v₀ ∈ C := hC_closed u₀ hu0C v₀ huv₀
        -- `H₀` is the vertex-disjoint union of `H_C` and `H_rest`, so `ν(H₀) = ν(H_C) + ν(H_rest)`!
        have hH0_eq : H₀ = H_C ⊔ H_rest := by
          ext x y; simp only [sup_adj, H_C, inducedOn, H_rest, deleteVertsEdges]
          constructor
          · intro hxy
            by_cases hx : x ∈ C
            · exact Or.inl ⟨hx, hC_closed x hx y hxy, hxy⟩
            · exact Or.inr ⟨hxy, hx, fun hy => hx (hC_closed y hy x hxy.symm)⟩
          · rintro (h1 | h2); exact h1.2.2; exact h2.1
        have hnu_split : matchingNum H₀ = matchingNum H_C + matchingNum H_rest := by
          apply le_antisymm
          · rw [hH0_eq]; exact matchingNum_sup_le H_C H_rest
          · obtain ⟨M1, hM1le, hM1deg, hM1c⟩ := hasMatchingOfSize_matchingNum H_C
            obtain ⟨M2, hM2le, hM2deg, hM2c⟩ := hasMatchingOfSize_matchingNum H_rest
            let M := M1 ⊔ M2
            have hMle : M ≤ H₀ := sup_le (fun _ _ h => (hM1le h).2.2) (fun _ _ h => (hM2le h).1)
            have hMdeg : ∀ w : Fin N, M.degree w ≤ 1 := fun w => by
              by_cases hw : w ∈ C
              · have heq : M.neighborFinset w = M1.neighborFinset w := by
                  ext z; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
                  exact ⟨fun h => h.elim id (fun h2 => absurd hw (hM2le h2).2.1), Or.inl⟩
                rw [← M.card_neighborFinset_eq_degree, heq, M1.card_neighborFinset_eq_degree]; exact hM1deg w
              · have heq : M.neighborFinset w = M2.neighborFinset w := by
                  ext z; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
                  exact ⟨fun h => h.elim (fun h1 => absurd (hM1le h1).1 hw) id, Or.inr⟩
                rw [← M.card_neighborFinset_eq_degree, heq, M2.card_neighborFinset_eq_degree]; exact hM2deg w
            have hdisj : Disjoint M1.edgeFinset M2.edgeFinset := by
              rw [Finset.disjoint_left]; intro e he1 he2
              induction e using Sym2.ind with | _ x y => exact (hM2le (mem_edgeFinset.mp he2)).2.1 (hM1le (mem_edgeFinset.mp he1)).1
            have hunion : M1.edgeFinset ∪ M2.edgeFinset = M.edgeFinset := by
              ext e; induction e using Sym2.ind with | _ x y => simp only [Finset.mem_union, mem_edgeFinset]; rfl
            have hc := Finset.card_union_of_disjoint hdisj; rw [hunion] at hc
            have h1 : M1.edgeFinset.card = M1.edgeSet.ncard := by rw [← M1.coe_edgeFinset, Set.ncard_coe_finset]
            have h2 : M2.edgeFinset.card = M2.edgeSet.ncard := by rw [← M2.coe_edgeFinset, Set.ncard_coe_finset]
            have h3 : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
            have hnuM := le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun w => by convert hMdeg w, rfl⟩
            omega
        by_cases hC_le : matchingNum H_C ≤ q₀
        · -- Take all of `H_C` into `R` and recurse on `H_rest` (which has strictly fewer edges!).
          have hrest_lt : H_rest.edgeSet.ncard < m := by
            have hsub : H_rest.edgeFinset ⊂ H₀.edgeFinset := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨fun e he => by
                induction e using Sym2.ind with | _ x y => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1, ?_⟩
              intro hEq
              have hmem : s(u₀, v₀) ∈ H_rest.edgeFinset := hEq ▸ mem_edgeFinset.mpr huv₀
              exact (mem_edgeFinset.mp hmem).2.1 hu0C
            have h1 := Finset.card_lt_card hsub
            have hre : H_rest.edgeFinset.card = H_rest.edgeSet.ncard := by rw [← H_rest.coe_edgeFinset, Set.ncard_coe_finset]
            have h0e : H₀.edgeFinset.card = H₀.edgeSet.ncard := by rw [← H₀.coe_edgeFinset, Set.ncard_coe_finset]
            omega
          have hrest_deg : ∀ w : Fin N, H_rest.degree w ≤ 2 := fun w =>
            le_trans (degree_le_of_le (deleteVertsEdges_le H₀ C)) (hdeg₀ w)
          obtain ⟨R', hR'le, hR'nu, hR'bd⟩ := ih H_rest.edgeSet.ncard hrest_lt H_rest rfl hrest_deg
            (q₀ - matchingNum H_C) (by omega)
          refine ⟨H_C ⊔ R', sup_le (fun _ _ h => h.2.2) (le_trans hR'le (deleteVertsEdges_le H₀ C)),
            le_trans (matchingNum_sup_le H_C R') (by omega), ?_⟩
          have hsdiff : H₀ \ (H_C ⊔ R') = H_rest \ R' := by
            ext x y; simp only [sdiff_adj, sup_adj, H_C, inducedOn, H_rest, deleteVertsEdges]
            constructor
            · rintro ⟨hxy, hnot⟩
              have hx : x ∉ C := fun hxC => hnot (Or.inl ⟨hxC, hC_closed x hxC y hxy, hxy⟩)
              have hy : y ∉ C := fun hyC => hx (hC_closed y hyC x hxy.symm)
              exact ⟨⟨hxy, hx, hy⟩, fun hR => hnot (Or.inr hR)⟩
            · rintro ⟨⟨hxy, hx, _⟩, hnotR⟩
              exact ⟨hxy, fun h => h.elim (fun h1 => hx h1.1) hnotR⟩
          rw [hsdiff]; omega
        · -- `q₀ < matchingNum H_C`: peel `u₀` (cost 1 in `R`), leaving acyclic `H_C - {u₀}`, then run `deg_le_two_acyclic_nu_drop`!
          let R₀ : SimpleGraph (Fin N) :=
            { Adj := fun x y => H_C.Adj x y ∧ (x = u₀ ∨ y = u₀)
              symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
              loopless := ⟨fun x h => H_C.loopless.irrefl x h.1⟩ }
          set H_C' := deleteVertsEdges H_C {u₀}
          have hR0_le : R₀ ≤ H_C := fun _ _ h => h.1
          have hR0_nu : matchingNum R₀ ≤ 1 := by
            obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum R₀
            have hsub : M.edgeFinset ⊆ (M.neighborFinset u₀).image (fun w => s(u₀, w)) := by
              intro e he; induction e using Sym2.ind with | _ x y =>
              have hMxy := mem_edgeFinset.mp he
              rcases (hMle hMxy).2 with rfl | rfl
              · exact Finset.mem_image.mpr ⟨y, (mem_neighborFinset ..).mpr hMxy, rfl⟩
              · exact Finset.mem_image.mpr ⟨x, (mem_neighborFinset ..).mpr hMxy.symm, Sym2.eq_swap⟩
            have hc : M.edgeFinset.card ≤ 1 := le_trans (Finset.card_le_card hsub)
              (le_trans Finset.card_image_le (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg u₀))
            have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
            omega
          have hHC'_deg : ∀ w : Fin N, H_C'.degree w ≤ 2 := fun w =>
            le_trans (degree_le_of_le (fun _ _ h => h.1.2.2)) (hdeg₀ w)
          -- `H_C'` is acyclic: every nonempty subgraph `K ≤ H_C'` has a degree-1 vertex!
          have hHC'_acyc : ∀ K : SimpleGraph (Fin N), K ≤ H_C' → K.edgeSet.Nonempty → ∃ z : Fin N, K.degree z = 1 := by
            intro K hKle hKne
            by_contra hall; push Not at hall
            obtain ⟨e, he⟩ := hKne
            induction e using Sym2.ind with
            | _ a b =>
              have hKab : K.Adj a b := he
              have haC : a ∈ C := (hKle hKab).1.1
              have hKa_pos : 0 < K.degree a := by
                rw [← K.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b, (mem_neighborFinset ..).mpr hKab⟩
              set S_K : Finset (Fin N) := Finset.univ.filter (fun w => K.Reachable a w)
              have ha_in : a ∈ S_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl a⟩
              have hu0_notS : u₀ ∉ S_K := by
                intro hmem
                rcases (Finset.mem_filter.mp hmem).2 with ⟨p⟩
                have hne : a ≠ u₀ := fun h => (hKle hKab).2.1 (Finset.mem_singleton.mpr h)
                have hlast : ∀ (x y : Fin N) (w : K.Walk x y), x ≠ y → ∃ z, K.Adj y z := by
                  intro x y w hxy; induction w with
                  | nil => exact absurd rfl hxy
                  | @cons x' y' z' hxy' w' ih' =>
                    by_cases hyz : y' = z'
                    · subst hyz; exact ⟨x', hxy'.symm⟩
                    · exact ih' hyz
                obtain ⟨z, hz⟩ := hlast a u₀ p hne
                exact (hKle hz).2.1 (Finset.mem_singleton_self u₀)
              -- Every `w ∈ S_K` has `K.degree w = 2 = H₀.degree w`, so all `H₀`-neighbors of `S_K` stay in `S_K`!
              have hSK_closed : ∀ w ∈ S_K, ∀ z, H₀.Adj w z → z ∈ S_K := fun w hw z hwz => by
                have hKw_pos : 0 < K.degree w := by
                  by_cases hwa : w = a
                  · rwa [hwa]
                  · rcases (Finset.mem_filter.mp hw).2 with ⟨p⟩
                    have hlast : ∀ (x y : Fin N) (p' : K.Walk x y), x ≠ y → ∃ t, K.Adj y t := by
                      intro x y p' hxy; induction p' with
                      | nil => exact absurd rfl hxy
                      | @cons x' y' z' hxy' p'' ih' =>
                        by_cases hyz : y' = z'
                        · subst hyz; exact ⟨x', hxy'.symm⟩
                        · exact ih' hyz
                    obtain ⟨t, ht⟩ := hlast a w p (Ne.symm hwa)
                    rw [← K.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨t, (mem_neighborFinset ..).mpr ht⟩
                have hKw_le2 : K.degree w ≤ 2 := le_trans (degree_le_of_le hKle) (hHC'_deg w)
                have hKw2 : K.degree w = 2 := by have := hall w; omega
                have hsub : K.neighborFinset w ⊆ H₀.neighborFinset w := fun t ht =>
                  (mem_neighborFinset ..).mpr (hKle ((mem_neighborFinset ..).mp ht)).1.2.2
                have hEq : K.neighborFinset w = H₀.neighborFinset w := Finset.eq_of_subset_of_card_le hsub
                  (by rw [K.card_neighborFinset_eq_degree, H₀.card_neighborFinset_eq_degree]; have := hdeg₀ w; omega)
                have hKwz : K.Adj w z := (mem_neighborFinset ..).mp (hEq ▸ (mem_neighborFinset ..).mpr hwz)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.trans hKwz.reachable⟩
              -- Walk in `H₀` from `a` to `u₀` (since `a ∈ C`!) must stay in `S_K`, contradicting `u₀ ∉ S_K`!
              have hreach : H₀.Reachable a u₀ := (Finset.mem_filter.mp haC).2.symm
              rcases hreach with ⟨p⟩
              have hstay : ∀ (x y : Fin N) (p' : H₀.Walk x y), x ∈ S_K → y ∈ S_K := by
                intro x y p'; induction p' with
                | nil => exact id
                | @cons x' y' z' hxy' p'' ih' => intro hx'; exact ih' (hSK_closed x' hx' y' hxy')
              exact hu0_notS (hstay a u₀ p ha_in)
          have hHC'_nu_le : matchingNum H_C' ≤ matchingNum H_C := matchingNum_mono (deleteVertsEdges_le H_C {u₀})
          by_cases hq1 : q₀ - 1 ≤ matchingNum H_C'
          · obtain ⟨R', hR'le, hR'nu, hR'bd⟩ := deg_le_two_acyclic_nu_drop (q₀ - 1) H_C' hHC'_deg hHC'_acyc hq1
            refine ⟨R₀ ⊔ R', sup_le (fun _ _ h => h.1.2.2) (fun _ _ h => (hR'le h).1.2.2),
              le_trans (matchingNum_sup_le R₀ R') (by omega), ?_⟩
            have hsdiff : H₀ \ (R₀ ⊔ R') = (H_C' \ R') ⊔ H_rest := by
              ext x y; simp only [sdiff_adj, sup_adj, R₀, H_C', H_C, H_rest, inducedOn, deleteVertsEdges, Finset.mem_singleton]
              constructor
              · rintro ⟨hxy, hnot⟩
                by_cases hx : x ∈ C
                · have hy := hC_closed x hx y hxy
                  exact Or.inl ⟨⟨⟨hx, hy, hxy⟩, fun hxu => hnot (Or.inl ⟨⟨hx, hy, hxy⟩, Or.inl hxu⟩),
                    fun hyu => hnot (Or.inl ⟨⟨hx, hy, hxy⟩, Or.inr hyu⟩)⟩, fun hR => hnot (Or.inr hR)⟩
                · exact Or.inr ⟨hxy, hx, fun hy => hx (hC_closed y hy x hxy.symm)⟩
              · rintro (⟨⟨⟨_, _, hxy⟩, hxu, hyu⟩, hnotR⟩ | ⟨hxy, hx, _⟩)
                · exact ⟨hxy, fun h => h.elim (fun h1 => h1.2.elim hxu hyu) hnotR⟩
                · exact ⟨hxy, fun h => h.elim (fun h1 => hx h1.1.1) (fun hR => hx (hR'le hR).1.1)⟩
            rw [hsdiff]
            have hle := matchingNum_sup_le (H_C' \ R') H_rest
            omega
          · -- `matchingNum H_C' < q₀ - 1`: take `R := H_C`? No, `R := R₀ ⊔ H_C' = H_C` has `ν(R) ≤ 1 + ν(H_C') ≤ q₀ - 1 < q₀`!
            refine ⟨R₀ ⊔ H_C', sup_le (fun _ _ h => h.1.2.2) (fun _ _ h => h.1.2.2),
              le_trans (matchingNum_sup_le R₀ H_C') (by omega), ?_⟩
            have hsdiff : H₀ \ (R₀ ⊔ H_C') = H_rest := by
              ext x y; simp only [sdiff_adj, sup_adj, R₀, H_C', H_C, H_rest, inducedOn, deleteVertsEdges, Finset.mem_singleton]
              constructor
              · rintro ⟨hxy, hnot⟩
                have hx : x ∉ C := fun hxC => by
                  have hyC := hC_closed x hxC y hxy
                  by_cases hxu : x = u₀; · exact hnot (Or.inl ⟨⟨hxC, hyC, hxy⟩, Or.inl hxu⟩)
                  by_cases hyu : y = u₀; · exact hnot (Or.inl ⟨⟨hxC, hyC, hxy⟩, Or.inr hyu⟩)
                  exact hnot (Or.inr ⟨⟨hxC, hyC, hxy⟩, hxu, hyu⟩)
                exact ⟨hxy, hx, fun hy => hx (hC_closed y hy x hxy.symm)⟩
              · rintro ⟨hxy, hx, _⟩
                exact ⟨hxy, fun h => h.elim (fun h1 => hx h1.1.1) (fun h2 => hx h2.1.1)⟩
            rw [hsdiff]; omega

end Erdos561
