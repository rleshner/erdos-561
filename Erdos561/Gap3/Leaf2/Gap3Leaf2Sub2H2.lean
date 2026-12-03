module

public import Erdos561.Gap2.Core.Gap2Peel

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- `tauAB H_2 1 0 ≤ matchingNum H_2` for any graph `H_2` with `Δ(H_2) ≤ 2`. -/
theorem sub2_H2_tau10_le_nu {N : ℕ} (H_2 : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H_2.degree v ≤ 2) :
    tauAB H_2 1 0 ≤ matchingNum H_2 := by
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H_2
  let hasUnm : Fin N → Prop := fun x => ∃ u : Fin N, M.degree u = 0 ∧ H_2.Adj x u
  have hex_pick : ∀ e ∈ M.edgeFinset, ∃ p : Fin N, p ∈ e ∧
      (∀ q : Fin N, e = s(p, q) → hasUnm q → hasUnm p) := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
      by_cases ha : hasUnm a
      · refine ⟨a, Sym2.mem_mk_left a b, fun q _ _ => ha⟩
      · refine ⟨b, Sym2.mem_mk_right a b, fun q hq hqU => ?_⟩
        have hab_ne : a ≠ b := M.ne_of_adj (mem_edgeFinset.mp he)
        rcases Sym2.eq_iff.mp hq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hab_ne
        · exact absurd (h1 ▸ hqU) ha
  choose pick hpick_mem hpick_pref using hex_pick
  let U : Finset (Fin N) := M.edgeFinset.attach.image (fun e => pick e.1 e.2)
  have hU_card : U.card ≤ matchingNum H_2 := by
    calc U.card ≤ M.edgeFinset.attach.card := Finset.card_image_le
      _ = M.edgeFinset.card := Finset.card_attach
      _ = M.edgeSet.ncard := by rw [← Set.ncard_coe_finset, M.coe_edgeFinset]
      _ = matchingNum H_2 := hMcard
  have hU_deg1 : ∀ v : Fin N, (deleteVertsEdges H_2 U).degree v ≤ 1 := by
    intro v
    by_cases hvU : v ∈ U
    · have h0 : (deleteVertsEdges H_2 U).degree v = 0 := by
        rw [← (deleteVertsEdges H_2 U).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact ((mem_neighborFinset ..).mp hw).2.1 hvU
      omega
    · by_cases hvM : M.degree v = 1
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [M.card_neighborFinset_eq_degree]; omega : 0 < (M.neighborFinset v).card)
        have hMvw : M.Adj v w := (mem_neighborFinset ..).mp hw
        have he : s(v, w) ∈ M.edgeFinset := mem_edgeFinset.mpr hMvw
        have hwU : w ∈ U := by
          have hpm := hpick_mem s(v, w) he
          have hpmU : pick s(v, w) he ∈ U := Finset.mem_image.mpr ⟨⟨s(v, w), he⟩, Finset.mem_attach _ _, rfl⟩
          rcases Sym2.mem_iff.mp hpm with hEq | hEq
          · exact absurd (hEq ▸ hpmU) hvU
          · exact hEq ▸ hpmU
        have hsub : (deleteVertsEdges H_2 U).neighborFinset v ⊆ (H_2.neighborFinset v).erase w := fun z hz => by
          rcases (mem_neighborFinset ..).mp hz with ⟨hHz, _, hzU⟩
          exact Finset.mem_erase.mpr ⟨fun hzw => hzU (hzw ▸ hwU), (mem_neighborFinset ..).mpr hHz⟩
        have hcard := Finset.card_le_card hsub
        rw [(deleteVertsEdges H_2 U).card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr (hMle hMvw)), H_2.card_neighborFinset_eq_degree] at hcard
        have := hdeg v; omega
      · -- `v` is `M`-unmatched (`M.degree v = 0`) and `v ∉ U`!
        have hvM0 : M.degree v = 0 := by have := hMdeg v; omega
        by_contra hge2; push Not at hge2
        obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp
          (by rw [(deleteVertsEdges H_2 U).card_neighborFinset_eq_degree]; exact hge2 : 1 < ((deleteVertsEdges H_2 U).neighborFinset v).card)
        rcases (mem_neighborFinset ..).mp hy₁ with ⟨hvy1, _, hy1U⟩
        rcases (mem_neighborFinset ..).mp hy₂ with ⟨hvy2, _, hy2U⟩
        -- `y₁` MUST be `M`-matched (else adding `{v, y₁}` beats `matchingNum H_2`)!
        have hy1M : M.degree y₁ = 1 := by
          by_contra hne1
          have hy1M0 : M.degree y₁ = 0 := by have := hMdeg y₁; omega
          have hvy1_ne : v ≠ y₁ := H_2.ne_of_adj hvy1
          let M' : SimpleGraph (Fin N) :=
            { Adj := fun p q => M.Adj p q ∨ (p = v ∧ q = y₁) ∨ (p = y₁ ∧ q = v)
              symm := ⟨fun _ _ h => h.elim (fun a => Or.inl a.symm)
                (fun a => a.elim (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨h2, h1⟩)) (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h2, h1⟩)))⟩
              loopless := ⟨fun p h => h.elim (M.loopless.irrefl p)
                (fun a => a.elim (fun ⟨h1, h2⟩ => hvy1_ne (h1.symm.trans h2)) (fun ⟨h1, h2⟩ => hvy1_ne (h2.symm.trans h1)))⟩ }
          have hM'le : M' ≤ H_2 := fun _ _ h => h.elim (fun a => hMle a)
            (fun a => a.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hvy1) (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hvy1.symm))
          have hM'deg : ∀ x : Fin N, M'.degree x ≤ 1 := fun x => by
            rw [← M'.card_neighborFinset_eq_degree]
            by_cases hxv : x = v
            · subst x
              refine le_trans (Finset.card_le_card (show M'.neighborFinset v ⊆ {y₁} from fun w hw => by
                rcases (mem_neighborFinset ..).mp hw with h1 | ⟨_, hwy⟩ | ⟨h1, _⟩
                · exfalso; have : 0 < M.degree v := by rw [← M.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset ..).mpr h1⟩
                  omega
                · rw [hwy]; exact Finset.mem_singleton_self y₁
                · exact absurd h1 hvy1_ne)) (by rw [Finset.card_singleton])
            · by_cases hxy : x = y₁
              · subst x
                refine le_trans (Finset.card_le_card (show M'.neighborFinset y₁ ⊆ {v} from fun w hw => by
                  rcases (mem_neighborFinset ..).mp hw with h1 | ⟨h1, _⟩ | ⟨_, hwv'⟩
                  · exfalso; have : 0 < M.degree y₁ := by rw [← M.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset ..).mpr h1⟩
                    omega
                  · exact absurd h1.symm hvy1_ne
                  · rw [hwv']; exact Finset.mem_singleton_self v)) (by rw [Finset.card_singleton])
              · have heq : M'.neighborFinset x = M.neighborFinset x := by
                  ext w; simp only [mem_neighborFinset, M']
                  exact ⟨fun h => h.elim id (fun a => a.elim (fun ⟨h1, _⟩ => absurd h1 hxv) (fun ⟨h1, _⟩ => absurd h1 hxy)), Or.inl⟩
                rw [heq, M.card_neighborFinset_eq_degree]; exact hMdeg x
          have hnotM : s(v, y₁) ∉ M.edgeSet := fun hm => by
            have : 0 < M.degree v := by rw [← M.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y₁, (mem_neighborFinset ..).mpr hm⟩
            omega
          have hM'es : M'.edgeSet = insert s(v, y₁) M.edgeSet := by
            ext e; induction e using Sym2.ind with | _ p q =>
              simp only [mem_edgeSet, Set.mem_insert_iff, M', Sym2.eq_iff]
              constructor
              · rintro (h1 | h2 | h3)
                · exact Or.inr h1
                · exact Or.inl (Or.inl h2)
                · exact Or.inl (Or.inr h3)
              · rintro ((h2 | h3) | h1)
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr h3)
                · exact Or.inl h1
          have hM'c : M'.edgeSet.ncard = matchingNum H_2 + 1 := by
            rw [hM'es, Set.ncard_insert_of_notMem hnotM (Set.toFinite _), hMcard]
          have := le_matchingNum_of_hasMatchingOfSize ⟨M', hM'le, fun x => by convert hM'deg x, rfl⟩
          omega
        obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by rw [M.card_neighborFinset_eq_degree]; omega : 0 < (M.neighborFinset y₁).card)
        have hMyz : M.Adj y₁ z₁ := (mem_neighborFinset ..).mp hz₁
        have he1 : s(y₁, z₁) ∈ M.edgeFinset := mem_edgeFinset.mpr hMyz
        have hz1_pick : pick s(y₁, z₁) he1 = z₁ := by
          have hpm := hpick_mem s(y₁, z₁) he1
          have hpmU : pick s(y₁, z₁) he1 ∈ U := Finset.mem_image.mpr ⟨⟨s(y₁, z₁), he1⟩, Finset.mem_attach _ _, rfl⟩
          rcases Sym2.mem_iff.mp hpm with hEq | hEq
          · exact absurd (hEq ▸ hpmU) hy1U
          · exact hEq
        have hz1_unm : hasUnm z₁ := by
          have := hpick_pref s(y₁, z₁) he1 y₁ (by rw [hz1_pick, Sym2.eq_swap]) ⟨v, hvM0, hvy1.symm⟩
          rwa [hz1_pick] at this
        obtain ⟨w₁, hw1M0, hzw1⟩ := hz1_unm
        by_cases hwv : w₁ = v
        · -- `v` is adjacent to `y₁`, `y₂`, AND `z₁` (all 3 distinct since `z₁ ∈ U` while `y₁, y₂ ∉ U`!) ⇒ `H_2.degree v ≥ 3`!
          have hz1U : z₁ ∈ U := hz1_pick ▸ Finset.mem_image.mpr ⟨⟨s(y₁, z₁), he1⟩, Finset.mem_attach _ _, rfl⟩
          have hz1_ne1 : z₁ ≠ y₁ := fun h => hy1U (h ▸ hz1U)
          have hz1_ne2 : z₁ ≠ y₂ := fun h => hy2U (h ▸ hz1U)
          have hsub : ({y₁, y₂, z₁} : Finset (Fin N)) ⊆ H_2.neighborFinset v := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact (mem_neighborFinset ..).mpr hvy1
            · rcases Finset.mem_insert.mp hx' with rfl | hx''
              · exact (mem_neighborFinset ..).mpr hvy2
              · rw [Finset.mem_singleton.mp hx'']; exact (mem_neighborFinset ..).mpr (hwv ▸ hzw1.symm)
          have hcard3 : ({y₁, y₂, z₁} : Finset (Fin N)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hy12, hz1_ne1.symm]), Finset.card_pair hz1_ne2.symm]
          have hle := Finset.card_le_card hsub
          rw [hcard3, H_2.card_neighborFinset_eq_degree] at hle
          have := hdeg v; omega
        · -- Length-3 `M`-augmenting path `v - y₁ - z₁ - w₁`!
          -- `(M \ {y₁ z₁}) ⊔ {v y₁, z₁ w₁}` has size `matchingNum H_2 + 1`!
          have hv_ne_y1 : v ≠ y₁ := H_2.ne_of_adj hvy1
          have hz1_ne_w1 : z₁ ≠ w₁ := H_2.ne_of_adj hzw1
          have hy1_ne_z1 : y₁ ≠ z₁ := M.ne_of_adj hMyz
          have hv_ne_z1 : v ≠ z₁ := fun h => by
            have : 0 < M.degree v := by rw [← M.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y₁, (mem_neighborFinset ..).mpr (h ▸ hMyz.symm)⟩
            omega
          have hw1_ne_y1 : w₁ ≠ y₁ := fun h => by
            have : 0 < M.degree w₁ := by rw [← M.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨z₁, (mem_neighborFinset ..).mpr (h ▸ hMyz)⟩
            omega
          let M_base := M \ SimpleGraph.fromEdgeSet ({s(y₁, z₁)} : Set (Sym2 (Fin N)))
          let M' : SimpleGraph (Fin N) :=
            { Adj := fun p q => M_base.Adj p q ∨ (p = v ∧ q = y₁) ∨ (p = y₁ ∧ q = v) ∨ (p = z₁ ∧ q = w₁) ∨ (p = w₁ ∧ q = z₁)
              symm := ⟨fun _ _ h => by
                rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl h1.symm
                · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
              loopless := ⟨fun p h => by
                rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact M_base.loopless.irrefl p h1
                · exact hv_ne_y1 (h1.symm.trans h2)
                · exact hv_ne_y1 (h2.symm.trans h1)
                · exact hz1_ne_w1 (h1.symm.trans h2)
                · exact hz1_ne_w1 (h2.symm.trans h1)⟩ }
          have hMbase_deg0 : ∀ x ∈ ({v, y₁, z₁, w₁} : Finset (Fin N)), M_base.degree x = 0 := by
            intro x hx
            rw [← M_base.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro u hu
            rcases (mem_neighborFinset ..).mp hu with ⟨hMxu, hnot⟩
            have hMxu_ne : s(x, u) ≠ s(y₁, z₁) := fun hEq => hnot ⟨hEq, M.ne_of_adj hMxu⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxv | hxy | hxz | hxw
            · subst x
              have : 0 < M.degree v := by rw [← M.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset ..).mpr hMxu⟩
              omega
            · subst x
              have hu_eq : u = z₁ := Finset.card_le_one.mp (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg y₁)
                u ((mem_neighborFinset ..).mpr hMxu) z₁ ((mem_neighborFinset ..).mpr hMyz)
              exact hMxu_ne (by rw [hu_eq])
            · subst x
              have hu_eq : u = y₁ := Finset.card_le_one.mp (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg z₁)
                u ((mem_neighborFinset ..).mpr hMxu) y₁ ((mem_neighborFinset ..).mpr hMyz.symm)
              exact hMxu_ne (by rw [hu_eq, Sym2.eq_swap])
            · subst x
              have : 0 < M.degree w₁ := by rw [← M.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset ..).mpr hMxu⟩
              omega
          have hM'le : M' ≤ H_2 := fun p q h => by
            rcases h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hMle h1.1
            · exact hvy1
            · exact hvy1.symm
            · exact hzw1
            · exact hzw1.symm
          have hM'deg : ∀ x : Fin N, M'.degree x ≤ 1 := fun x => by
            rw [← M'.card_neighborFinset_eq_degree]
            by_cases hx4 : x ∈ ({v, y₁, z₁, w₁} : Finset (Fin N))
            · have hx0 := hMbase_deg0 x hx4
              have hno_base : ∀ u, ¬ M_base.Adj x u := fun u hu => by
                have : 0 < M_base.degree x := by rw [← M_base.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset ..).mpr hu⟩
                omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
              rcases hx4 with hxv | hxy | hxz | hxw
              · subst x
                refine le_trans (Finset.card_le_card (show M'.neighborFinset v ⊆ {y₁} from fun u hu => by
                  rcases (mem_neighborFinset ..).mp hu with h1 | ⟨_, huy⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact absurd h1 (hno_base u)
                  · rw [huy]; exact Finset.mem_singleton_self y₁
                  · exact absurd h1 hv_ne_y1
                  · exact absurd h1 hv_ne_z1
                  · exact absurd h1.symm hwv)) (by rw [Finset.card_singleton])
              · subst x
                refine le_trans (Finset.card_le_card (show M'.neighborFinset y₁ ⊆ {v} from fun u hu => by
                  rcases (mem_neighborFinset ..).mp hu with h1 | ⟨h1, _⟩ | ⟨_, huv⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact absurd h1 (hno_base u)
                  · exact absurd h1.symm hv_ne_y1
                  · rw [huv]; exact Finset.mem_singleton_self v
                  · exact absurd h1 hy1_ne_z1
                  · exact absurd h1.symm hw1_ne_y1)) (by rw [Finset.card_singleton])
              · subst x
                refine le_trans (Finset.card_le_card (show M'.neighborFinset z₁ ⊆ {w₁} from fun u hu => by
                  rcases (mem_neighborFinset ..).mp hu with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, huw⟩ | ⟨h1, _⟩
                  · exact absurd h1 (hno_base u)
                  · exact absurd h1.symm hv_ne_z1
                  · exact absurd h1.symm hy1_ne_z1
                  · rw [huw]; exact Finset.mem_singleton_self w₁
                  · exact absurd h1 hz1_ne_w1)) (by rw [Finset.card_singleton])
              · subst x
                refine le_trans (Finset.card_le_card (show M'.neighborFinset w₁ ⊆ {z₁} from fun u hu => by
                  rcases (mem_neighborFinset ..).mp hu with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, huz⟩
                  · exact absurd h1 (hno_base u)
                  · exact absurd h1 hwv
                  · exact absurd h1 hw1_ne_y1
                  · exact absurd h1.symm hz1_ne_w1
                  · rw [huz]; exact Finset.mem_singleton_self z₁)) (by rw [Finset.card_singleton])
            · have heq : M'.neighborFinset x = M_base.neighborFinset x := by
                ext u; simp only [mem_neighborFinset, M']
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx4
                exact ⟨fun h => by rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩; exact h1; exact absurd h1 hx4.1; exact absurd h1 hx4.2.1; exact absurd h1 hx4.2.2.1; exact absurd h1 hx4.2.2.2, Or.inl⟩
              rw [heq, M_base.card_neighborFinset_eq_degree]
              exact le_trans (Finset.card_le_card (fun u hu => (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp hu).1)) (hMdeg x)
          -- `M'.edgeSet.ncard = M.edgeSet.ncard + 1`!
          have hMbase_es : M_base.edgeSet = M.edgeSet \ {s(y₁, z₁)} := by
            ext e; induction e using Sym2.ind with | _ p q =>
              simp only [M_base, mem_edgeSet, sdiff_adj, Set.mem_sdiff, Set.mem_singleton_iff, fromEdgeSet_adj]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hEq => h2 ⟨hEq, M.ne_of_adj h1⟩⟩,
                fun ⟨h1, h2⟩ => ⟨h1, fun ⟨hEq, _⟩ => h2 hEq⟩⟩
          have hMbase_card : M_base.edgeSet.ncard + 1 = matchingNum H_2 := by
            have hmem_e : s(y₁, z₁) ∈ M.edgeSet := hMyz
            rw [hMbase_es, Set.ncard_sdiff_singleton_of_mem hmem_e, hMcard]
            have : 1 ≤ matchingNum H_2 := by rw [← hMcard]; exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨s(y₁, z₁), hMyz⟩
            omega
          have hM'es : M'.edgeSet = insert s(v, y₁) (insert s(z₁, w₁) M_base.edgeSet) := by
            ext e; induction e using Sym2.ind with | _ p q =>
              simp only [M', mem_edgeSet, Set.mem_insert_iff, Sym2.eq_iff]
              constructor
              · rintro (h1 | h2 | h3 | h4 | h5)
                · exact Or.inr (Or.inr h1)
                · exact Or.inl (Or.inl h2)
                · exact Or.inl (Or.inr h3)
                · exact Or.inr (Or.inl (Or.inl h4))
                · exact Or.inr (Or.inl (Or.inr h5))
              · rintro ((h2 | h3) | (h4 | h5) | h1)
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr (Or.inl h3))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
                · exact Or.inl h1
          have hnot1 : s(z₁, w₁) ∉ M_base.edgeSet := fun hm => by
            have : 0 < M_base.degree z₁ := by rw [← M_base.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w₁, (mem_neighborFinset ..).mpr hm⟩
            have := hMbase_deg0 z₁ (by simp); omega
          have hnot2 : s(v, y₁) ∉ insert s(z₁, w₁) M_base.edgeSet := by
            intro hm; rcases Set.mem_insert_iff.mp hm with hEq | hm'
            · rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hv_ne_z1 h1
              · exact hwv h1.symm
            · have : 0 < M_base.degree v := by rw [← M_base.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y₁, (mem_neighborFinset ..).mpr hm'⟩
              have := hMbase_deg0 v (by simp); omega
          have hM'card : M'.edgeSet.ncard = matchingNum H_2 + 1 := by
            rw [hM'es, Set.ncard_insert_of_notMem hnot2 (Set.toFinite _),
              Set.ncard_insert_of_notMem hnot1 (Set.toFinite _)]; omega
          have := le_matchingNum_of_hasMatchingOfSize ⟨M', hM'le, fun x => by convert hM'deg x, rfl⟩
          omega
  exact le_trans (tauAB_le_of_coloring ⟨deleteVertsEdges H_2 U, le_rfl, fun v => by convert hU_deg1 v, fun v => by simp⟩) hU_card

end Erdos561
