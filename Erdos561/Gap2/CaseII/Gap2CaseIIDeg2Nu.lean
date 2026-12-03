module

public import Erdos561.Gap2.Core.Gap2Peel
public import Erdos561.Gap2.CaseII.Gap2CaseIICycle

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma tau11_le_of_pendant {N : ℕ} {G : SimpleGraph (Fin N)}
    (hdegG : ∀ v : Fin N, G.degree v ≤ 2) {v u : Fin N}
    (hu_nb : G.neighborFinset v = {u}) (huv : G.Adj v u) :
    tauAB G 1 1 ≤ tauAB (deleteVertexEdges G u) 1 1 := by
  set G₁ := deleteVertexEdges G u
  obtain ⟨S, ⟨R₀, hR₀le, hR₀d, hB₀d⟩, hScard⟩ := exists_min_tauAB G₁ 1 1
  refine le_trans (tauAB_le_of_coloring (U := S) ?_) (le_of_eq hScard)
  by_cases huS : u ∈ S
  · have hEq : deleteVertsEdges G S = deleteVertsEdges G₁ S := by
      ext x y; simp only [deleteVertsEdges, G₁, deleteVertexEdges]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun hx => h2 (hx ▸ huS), fun hy => h3 (hy ▸ huS)⟩, h2, h3⟩,
             fun ⟨⟨h1, _, _⟩, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hEq]; exact ⟨R₀, hR₀le, hR₀d, hB₀d⟩
  · have hc_other : ∀ w, G.Adj u w → w ≠ v → w ∉ S →
        (decide (R₀.degree w = 0) = true → R₀.degree w = 0) ∧
        (decide (R₀.degree w = 0) = false → (deleteVertsEdges G₁ S \ R₀).degree w = 0) := by
      intro w huw _ _
      have hdw_le1 : (deleteVertsEdges G₁ S).degree w ≤ 1 := by
        have hsub : (deleteVertsEdges G₁ S).neighborFinset w ⊆ (G.neighborFinset w).erase u := fun x hx =>
          Finset.mem_erase.mpr ⟨fun hxu => ((mem_neighborFinset ..).mp hx).1.2.2 hxu,
            (mem_neighborFinset G w x).mpr ((mem_neighborFinset ..).mp hx).1.1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ((mem_neighborFinset G w u).mpr huw.symm),
            G.card_neighborFinset_eq_degree, (deleteVertsEdges G₁ S).card_neighborFinset_eq_degree] at hc
        have := hdegG w; omega
      have hdeg_split : R₀.degree w + (deleteVertsEdges G₁ S \ R₀).degree w = (deleteVertsEdges G₁ S).degree w := by
        rw [← R₀.card_neighborFinset_eq_degree, ← (deleteVertsEdges G₁ S \ R₀).card_neighborFinset_eq_degree,
            ← (deleteVertsEdges G₁ S).card_neighborFinset_eq_degree]
        have hunion : R₀.neighborFinset w ∪ (deleteVertsEdges G₁ S \ R₀).neighborFinset w =
            (deleteVertsEdges G₁ S).neighborFinset w := by
          ext x; simp only [Finset.mem_union, mem_neighborFinset, SimpleGraph.sdiff_adj]
          exact ⟨fun h => h.elim (fun h1 => hR₀le h1) (fun h2 => h2.1),
                 fun h => by by_cases hr : R₀.Adj w x; exact Or.inl hr; exact Or.inr ⟨h, hr⟩⟩
        have hdisj : Disjoint (R₀.neighborFinset w) ((deleteVertsEdges G₁ S \ R₀).neighborFinset w) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact ((mem_neighborFinset ..).mp hx2).2 ((mem_neighborFinset ..).mp hx1)
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact ⟨fun ht => of_decide_eq_true ht, fun hf => by have : R₀.degree w ≠ 0 := of_decide_eq_false hf; omega⟩
    let c_other : Fin N → Bool := fun w => decide (R₀.degree w = 0)
    let hasW : Prop := ∃ w, G.Adj u w ∧ w ≠ v ∧ w ∉ S
    let uvRed : Bool := if h : hasW then !(c_other h.choose) else true
    let R : SimpleGraph (Fin N) := {
      Adj := fun x y => R₀.Adj x y ∨
        ((deleteVertsEdges G S).Adj x y ∧
          ((x = u ∧ y = v ∧ uvRed = true) ∨ (y = u ∧ x = v ∧ uvRed = true) ∨
           (x = u ∧ y ≠ v ∧ c_other y = true) ∨ (y = u ∧ x ≠ v ∧ c_other x = true)))
      symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, by
        rcases h2 with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))⟩)⟩
      loopless := ⟨fun x h => h.elim (R₀.loopless.irrefl x) (fun ⟨h1, _⟩ => (deleteVertsEdges G S).loopless.irrefl x h1)⟩
    }
    have hR_le : R ≤ deleteVertsEdges G S := fun _ _ h =>
      h.elim (fun h1 => have := hR₀le h1; ⟨this.1.1, this.2.1, this.2.2⟩) (fun h1 => h1.1)
    have hu_nb_le1 : ∀ w₁ w₂, G.Adj u w₁ → G.Adj u w₂ → w₁ ≠ v → w₂ ≠ v → w₁ = w₂ := by
      intro w₁ w₂ h1 h2 hne1 hne2; by_contra hne
      have hsub : ({v, w₁, w₂} : Finset (Fin N)) ⊆ G.neighborFinset u := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl
        · exact huv.symm
        · exact h1
        · exact h2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hne1.symm, hne2.symm]),
          Finset.card_pair hne, G.card_neighborFinset_eq_degree] at hc
      have := hdegG u; omega
    have hv_only : ∀ y, G.Adj v y → y = u := fun y hy =>
      Finset.mem_singleton.mp (by rw [← hu_nb, mem_neighborFinset]; exact hy)
    have hR₀_no_u : ∀ y, ¬ R₀.Adj u y := fun y h => (hR₀le h).1.2.1 rfl
    refine ⟨R, hR_le, fun x => ?_, fun x => ?_⟩
    · rw [← R.card_neighborFinset_eq_degree]
      by_cases hxu : x = u
      · rw [hxu]
        refine Finset.card_le_one.mpr (fun y₁ hy₁ y₂ hy₂ => ?_)
        rcases (mem_neighborFinset R u y₁).mp hy₁ with h1 | ⟨h1, h1c⟩
        · exact absurd h1 (hR₀_no_u y₁)
        rcases (mem_neighborFinset R u y₂).mp hy₂ with h2 | ⟨h2, h2c⟩
        · exact absurd h2 (hR₀_no_u y₂)
        by_cases h1v : y₁ = v <;> by_cases h2v : y₂ = v
        · rw [h1v, h2v]
        · exfalso
          have hw : hasW := ⟨y₂, h2.1, h2v, h2.2.2⟩
          have heq : hw.choose = y₂ := hu_nb_le1 _ _ hw.choose_spec.1 h2.1 hw.choose_spec.2.1 h2v
          have huv_t : uvRed = true := by
            rcases h1c with ⟨_, _, ht⟩ | ⟨huv', _, _⟩ | ⟨_, hne, _⟩ | ⟨huv', _, _⟩
            · exact ht
            · exact absurd huv' (fun h => G.loopless.irrefl _ (h ▸ h1.1))
            · exact absurd h1v hne
            · exact absurd huv' (fun h => G.loopless.irrefl _ (h ▸ h1.1))
          have hc2 : c_other y₂ = true := by
            rcases h2c with ⟨_, hv2, _⟩ | ⟨huv', _, _⟩ | ⟨_, _, ht⟩ | ⟨huv', _, _⟩
            · exact absurd hv2 h2v
            · exact absurd huv' (fun h => G.loopless.irrefl _ (h ▸ h2.1))
            · exact ht
            · exact absurd huv' (fun h => G.loopless.irrefl _ (h ▸ h2.1))
          dsimp only [uvRed] at huv_t; rw [dif_pos hw, heq, hc2] at huv_t; simp at huv_t
        · exfalso
          have hw : hasW := ⟨y₁, h1.1, h1v, h1.2.2⟩
          have heq : hw.choose = y₁ := hu_nb_le1 _ _ hw.choose_spec.1 h1.1 hw.choose_spec.2.1 h1v
          have huv_t : uvRed = true := by
            rcases h2c with ⟨_, _, ht⟩ | ⟨huv', _, _⟩ | ⟨_, hne, _⟩ | ⟨huv', _, _⟩
            · exact ht
            · exact absurd huv' (fun h => G.loopless.irrefl _ (h ▸ h2.1))
            · exact absurd h2v hne
            · exact absurd huv' (fun h => G.loopless.irrefl _ (h ▸ h2.1))
          have hc1 : c_other y₁ = true := by
            rcases h1c with ⟨_, hv1, _⟩ | ⟨huv', _, _⟩ | ⟨_, _, ht⟩ | ⟨huv', _, _⟩
            · exact absurd hv1 h1v
            · exact absurd huv' (fun h => G.loopless.irrefl _ (h ▸ h1.1))
            · exact ht
            · exact absurd huv' (fun h => G.loopless.irrefl _ (h ▸ h1.1))
          dsimp only [uvRed] at huv_t; rw [dif_pos hw, heq, hc1] at huv_t; simp at huv_t
        · exact hu_nb_le1 y₁ y₂ h1.1 h2.1 h1v h2v
      · by_cases hxv : x = v
        · rw [hxv]
          refine le_trans (Finset.card_le_card (t := {u}) (fun y hy => ?_)) (by simp)
          exact Finset.mem_singleton.mpr (hv_only y (hR_le ((mem_neighborFinset R v y).mp hy)).1)
        · by_cases hux : G.Adj u x ∧ x ∉ S ∧ c_other x = true
          · have hR0x : R₀.degree x = 0 := (hc_other x hux.1 hxv hux.2.1).1 hux.2.2
            refine le_trans (Finset.card_le_card (t := {u}) (fun y hy => ?_)) (by simp)
            rcases (mem_neighborFinset R x y).mp hy with h1 | ⟨_, h2c⟩
            · exfalso
              have hpos : 0 < R₀.degree x := by
                rw [← R₀.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr h1⟩
              omega
            · simp only [Finset.mem_singleton]
              rcases h2c with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
              · exact absurd rfl hxu
              · rfl
              · exact absurd rfl hxu
              · rfl
          · have hsub : R.neighborFinset x ⊆ R₀.neighborFinset x := fun y hy => by
              rcases (mem_neighborFinset R x y).mp hy with h1 | ⟨h1, h2c⟩
              · exact (mem_neighborFinset ..).mpr h1
              · exfalso
                rcases h2c with ⟨rfl, _, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, ht⟩
                · exact hxu rfl
                · exact hxv rfl
                · exact hxu rfl
                · exact hux ⟨h1.1.symm, h1.2.1, ht⟩
            exact le_trans (Finset.card_le_card hsub) (by rw [R₀.card_neighborFinset_eq_degree]; exact hR₀d x)
    · rw [← (deleteVertsEdges G S \ R).card_neighborFinset_eq_degree]
      by_cases hxu : x = u
      · rw [hxu]
        refine Finset.card_le_one.mpr (fun y₁ hy₁ y₂ hy₂ => ?_)
        rcases (mem_neighborFinset (deleteVertsEdges G S \ R) u y₁).mp hy₁ with ⟨h1, h1n⟩
        rcases (mem_neighborFinset (deleteVertsEdges G S \ R) u y₂).mp hy₂ with ⟨h2, h2n⟩
        by_cases h1v : y₁ = v <;> by_cases h2v : y₂ = v
        · rw [h1v, h2v]
        · exfalso
          have hw : hasW := ⟨y₂, h2.1, h2v, h2.2.2⟩
          have heq : hw.choose = y₂ := hu_nb_le1 _ _ hw.choose_spec.1 h2.1 hw.choose_spec.2.1 h2v
          have huv_f : uvRed = false := by
            cases h : uvRed
            · rfl
            · exact absurd (Or.inr ⟨h1, Or.inl ⟨rfl, h1v, h⟩⟩) h1n
          have hc2 : c_other y₂ = false := by
            cases h : c_other y₂
            · rfl
            · exact absurd (Or.inr ⟨h2, Or.inr (Or.inr (Or.inl ⟨rfl, h2v, h⟩))⟩) h2n
          dsimp only [uvRed] at huv_f; rw [dif_pos hw, heq, hc2] at huv_f; simp at huv_f
        · exfalso
          have hw : hasW := ⟨y₁, h1.1, h1v, h1.2.2⟩
          have heq : hw.choose = y₁ := hu_nb_le1 _ _ hw.choose_spec.1 h1.1 hw.choose_spec.2.1 h1v
          have huv_f : uvRed = false := by
            cases h : uvRed
            · rfl
            · exact absurd (Or.inr ⟨h2, Or.inl ⟨rfl, h2v, h⟩⟩) h2n
          have hc1 : c_other y₁ = false := by
            cases h : c_other y₁
            · rfl
            · exact absurd (Or.inr ⟨h1, Or.inr (Or.inr (Or.inl ⟨rfl, h1v, h⟩))⟩) h1n
          dsimp only [uvRed] at huv_f; rw [dif_pos hw, heq, hc1] at huv_f; simp at huv_f
        · exact hu_nb_le1 y₁ y₂ h1.1 h2.1 h1v h2v
      · by_cases hxv : x = v
        · rw [hxv]
          refine le_trans (Finset.card_le_card (t := {u}) (fun y hy => ?_)) (by simp)
          exact Finset.mem_singleton.mpr (hv_only y ((mem_neighborFinset ..).mp hy).1.1)
        · by_cases hux : G.Adj u x ∧ x ∉ S ∧ c_other x = false
          · have hB0x : (deleteVertsEdges G₁ S \ R₀).degree x = 0 := (hc_other x hux.1 hxv hux.2.1).2 hux.2.2
            refine le_trans (Finset.card_le_card (t := {u}) (fun y hy => ?_)) (by simp)
            rcases (mem_neighborFinset (deleteVertsEdges G S \ R) x y).mp hy with ⟨h1, h1n⟩
            simp only [Finset.mem_singleton]; by_contra hyu
            have hpos : 0 < (deleteVertsEdges G₁ S \ R₀).degree x := by
              rw [← (deleteVertsEdges G₁ S \ R₀).card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr ⟨⟨⟨h1.1, hxu, hyu⟩, h1.2.1, h1.2.2⟩, fun hr => h1n (Or.inl hr)⟩⟩
            omega
          · have hsub : (deleteVertsEdges G S \ R).neighborFinset x ⊆ (deleteVertsEdges G₁ S \ R₀).neighborFinset x := fun y hy => by
              rcases (mem_neighborFinset (deleteVertsEdges G S \ R) x y).mp hy with ⟨h1, h1n⟩
              rw [mem_neighborFinset]; by_cases hyu : y = u
              · subst hyu; exfalso
                have hcf : c_other x = false := by
                  cases hc : c_other x
                  · rfl
                  · exact absurd (Or.inr ⟨h1, Or.inr (Or.inr (Or.inr ⟨rfl, hxv, hc⟩))⟩) h1n
                exact hux ⟨h1.1.symm, h1.2.1, hcf⟩
              · exact ⟨⟨⟨h1.1, hxu, hyu⟩, h1.2.1, h1.2.2⟩, fun hr => h1n (Or.inl hr)⟩
            exact le_trans (Finset.card_le_card hsub)
              (by rw [(deleteVertsEdges G₁ S \ R₀).card_neighborFinset_eq_degree]; exact hB₀d x)

private lemma tau11_cycle_odd_split {N m : ℕ} {G : SimpleGraph (Fin N)}
    {f : Fin m → Fin N} (hm3 : 3 ≤ m) (hinj : Function.Injective f)
    (hnb : ∀ i : Fin m, ∀ x, G.Adj (f i) x →
      x = f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      x = f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) :
    let C := Finset.univ.image f
    tauAB G 1 1 ≤ 1 + tauAB (deleteVertsEdges G C) 1 1 := by
  intro C
  have hC_closed : ∀ u ∈ C, ∀ x, G.Adj u x → x ∈ C := fun u hu x hux => by
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    rcases hnb i x hux with rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  set G₁ := deleteVertsEdges G C
  obtain ⟨S, ⟨R₁, hR₁le, hR₁d, hB₁d⟩, hScard⟩ := exists_min_tauAB G₁ 1 1
  let v_cut := f ⟨0, by omega⟩
  refine le_trans (tauAB_le_of_coloring (U := insert v_cut S) ?_)
    (le_trans (Finset.card_insert_le v_cut S) (by omega))
  let R : SimpleGraph (Fin N) := {
    Adj := fun x y => (deleteVertsEdges G (insert v_cut S)).Adj x y ∧
      (R₁.Adj x y ∨ ∃ (i : Fin m) (_ : 1 ≤ i.val) (hi2 : i.val + 1 < m), Odd i.val ∧
        ((f i = x ∧ f ⟨i.val + 1, hi2⟩ = y) ∨ (f i = y ∧ f ⟨i.val + 1, hi2⟩ = x)))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun h => Or.inl h.symm)
      (fun ⟨i, h1i, h2i, ho, hc⟩ => Or.inr ⟨i, h1i, h2i, ho, hc.symm⟩)⟩⟩
    loopless := ⟨fun x ⟨h1, _⟩ => (deleteVertsEdges G (insert v_cut S)).loopless.irrefl x h1⟩
  }
  refine ⟨R, fun _ _ h => h.1, fun x => ?_, fun x => ?_⟩
  · rw [← R.card_neighborFinset_eq_degree]
    by_cases hxC : x ∈ C
    · rcases Finset.mem_image.mp hxC with ⟨j, _, rfl⟩
      by_cases hj_odd : Odd j.val
      · refine le_trans (Finset.card_le_card (t := {f ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩}) (fun y hy => ?_)) (by simp)
        rcases (mem_neighborFinset R _ y).mp hy with ⟨_, hr1 | ⟨i, _, h2i, hi_odd, hc⟩⟩
        · exact absurd hxC (hR₁le hr1).1.2.1
        · simp only [Finset.mem_singleton]
          rcases hc with ⟨hfi, rfl⟩ | ⟨rfl, hfi⟩
          · have hij := hinj hfi; subst hij; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt h2i])
          · have hij := congrArg Fin.val (hinj hfi); dsimp only at hij
            rcases hj_odd with ⟨a, ha⟩; rcases hi_odd with ⟨b, hb⟩; omega
      · refine le_trans (Finset.card_le_card (t := {f ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩}) (fun y hy => ?_)) (by simp)
        rcases (mem_neighborFinset R _ y).mp hy with ⟨_, hr1 | ⟨i, _, _, hi_odd, hc⟩⟩
        · exact absurd hxC (hR₁le hr1).1.2.1
        · simp only [Finset.mem_singleton]
          rcases hc with ⟨hfi, rfl⟩ | ⟨rfl, hfi⟩
          · have hij := hinj hfi; subst hij; exact absurd hi_odd hj_odd
          · have hij := congrArg Fin.val (hinj hfi); dsimp only at hij
            congr 1; exact Fin.ext (by
              have h2 : j.val + m - 1 = i.val + m := by omega
              dsimp only; rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
    · have hsub : R.neighborFinset x ⊆ R₁.neighborFinset x := fun y hy => by
        rcases (mem_neighborFinset R x y).mp hy with ⟨_, hr1 | ⟨_, _, _, _, hc⟩⟩
        · exact (mem_neighborFinset ..).mpr hr1
        · exfalso; rcases hc with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact hxC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      exact le_trans (Finset.card_le_card hsub) (by rw [R₁.card_neighborFinset_eq_degree]; exact hR₁d x)
  · rw [← (deleteVertsEdges G (insert v_cut S) \ R).card_neighborFinset_eq_degree]
    by_cases hxC : x ∈ C
    · rcases Finset.mem_image.mp hxC with ⟨j, _, rfl⟩
      by_cases hj0 : j.val = 0
      · have hv_eq : f j = v_cut := congrArg f (Fin.ext hj0)
        have hemp : (deleteVertsEdges G (insert v_cut S) \ R).neighborFinset (f j) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr (fun y hy =>
            ((mem_neighborFinset ..).mp hy).1.2.1 (hv_eq ▸ Finset.mem_insert_self v_cut S))
        rw [hemp]; simp
      · by_cases hj_odd : Odd j.val
        · refine le_trans (Finset.card_le_card (t := {f ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩}) (fun y hy => ?_)) (by simp)
          rcases (mem_neighborFinset ..).mp hy with ⟨h1, hnotR⟩
          simp only [Finset.mem_singleton]
          rcases hnb j y h1.1 with rfl | rfl
          · exfalso
            by_cases hjlast : j.val + 1 = m
            · have h0 : f ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = v_cut :=
                congrArg f (Fin.ext (by dsimp only; rw [hjlast, Nat.mod_self]))
              exact h1.2.2 (h0 ▸ Finset.mem_insert_self v_cut S)
            · have hlt : j.val + 1 < m := by omega
              have heq : f ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = f ⟨j.val + 1, hlt⟩ :=
                congrArg f (Fin.ext (Nat.mod_eq_of_lt hlt))
              exact hnotR ⟨h1, Or.inr ⟨j, by omega, hlt, hj_odd, Or.inl ⟨rfl, heq.symm⟩⟩⟩
          · rfl
        · refine le_trans (Finset.card_le_card (t := {f ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩}) (fun y hy => ?_)) (by simp)
          rcases (mem_neighborFinset ..).mp hy with ⟨h1, hnotR⟩
          simp only [Finset.mem_singleton]
          rcases hnb j y h1.1 with rfl | rfl
          · rfl
          · exfalso
            have hj2 : 2 ≤ j.val := by rcases Nat.not_odd_iff_even.mp hj_odd with ⟨a, ha⟩; omega
            let jm : Fin m := ⟨j.val - 1, by omega⟩
            have hjm_odd : Odd jm.val := by
              rcases Nat.not_odd_iff_even.mp hj_odd with ⟨a, ha⟩; exact ⟨a - 1, by dsimp only [jm]; omega⟩
            have heq1 : f ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ = f jm :=
              congrArg f (Fin.ext (by
                have h2 : j.val + m - 1 = (j.val - 1) + m := by omega
                dsimp only [jm]; rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
            have heq2 : f ⟨jm.val + 1, by dsimp only [jm]; omega⟩ = f j :=
              congrArg f (Fin.ext (by dsimp only [jm]; omega))
            exact hnotR ⟨h1, Or.inr ⟨jm, by dsimp only [jm]; omega, by dsimp only [jm]; omega,
              hjm_odd, Or.inr ⟨heq1.symm, heq2⟩⟩⟩
    · have hsub : (deleteVertsEdges G (insert v_cut S) \ R).neighborFinset x ⊆
          (deleteVertsEdges G₁ S \ R₁).neighborFinset x := fun y hy => by
        rcases (mem_neighborFinset ..).mp hy with ⟨h1, hnotR⟩
        have hyC : y ∉ C := fun h => hxC (hC_closed y h x h1.1.symm)
        exact (mem_neighborFinset ..).mpr ⟨⟨⟨h1.1, hxC, hyC⟩,
          fun hxS => h1.2.1 (Finset.mem_insert_of_mem hxS),
          fun hyS => h1.2.2 (Finset.mem_insert_of_mem hyS)⟩, fun hr1 => hnotR ⟨h1, Or.inl hr1⟩⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [(deleteVertsEdges G₁ S \ R₁).card_neighborFinset_eq_degree]; exact hB₁d x)

/-- For any graph `G` with `Δ(G) ≤ 2`, `matchingNum G + tauAB G 1 0 + tauAB G 1 1 ≤ G.edgeSet.ncard`. -/
theorem matchingNum_add_tau10_add_tau11_le_edges {N : ℕ} (G : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) :
    matchingNum G + tauAB G 1 0 + tauAB G 1 1 ≤ G.edgeSet.ncard := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      (∀ v : Fin N, G.degree v ≤ 2) →
      matchingNum G + tauAB G 1 0 + tauAB G 1 1 ≤ G.edgeSet.ncard by
    exact hmain G.edgeSet.ncard G rfl hdeg
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he hdegG
    by_cases he0 : G.edgeSet.ncard = 0
    · have hdeg0 : ∀ v, G.degree v = 0 := fun v => by
        by_contra hpos; rw [← G.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
        have hpos_e : 0 < G.edgeSet.ncard := by
          rw [Set.ncard_eq_toFinset_card' G.edgeSet]
          exact Finset.card_pos.mpr ⟨s(v, w), by simpa [mem_edgeFinset] using (mem_neighborFinset G v w).mp hw⟩
        omega
      have hnu0 : matchingNum G = 0 := by
        obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum G
        have hsub : M.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hMle
        have := Set.ncard_le_ncard hsub (Set.toFinite G.edgeSet); omega
      have h10 : tauAB G 1 0 = 0 := tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_right (fun v => by have := hdeg0 v; omega))
      have h11 : tauAB G 1 1 = 0 := tauAB_eq_zero_of_hasABColoring (hasABColoring_of_deg_lt_add (fun v => by have := hdeg0 v; omega))
      omega
    · have hdeg_le_sub : ∀ (H₁ H₂ : SimpleGraph (Fin N)), H₁ ≤ H₂ → ∀ x, H₁.degree x ≤ H₂.degree x := fun H₁ H₂ hle x => by
        rw [← H₁.card_neighborFinset_eq_degree, ← H₂.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun y hy => (mem_neighborFinset ..).mpr (hle ((mem_neighborFinset ..).mp hy)))
      by_cases hdeg1 : ∃ v : Fin N, G.degree v = 1
      · obtain ⟨v, hv1⟩ := hdeg1
        obtain ⟨u, hu_nb⟩ := Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree]; exact hv1)
        have huv : G.Adj v u := (mem_neighborFinset G v u).mp (by rw [hu_nb]; simp)
        set G₁ := deleteVertexEdges G u
        have he_eq := edgeSet_ncard_eq_degree_add_deleteVertexEdges G u
        have hdu_pos : 1 ≤ G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr huv.symm⟩
        have hih := ih G₁.edgeSet.ncard (by change G.edgeSet.ncard = G.degree u + G₁.edgeSet.ncard at he_eq; omega)
          G₁ rfl (fun x => le_trans (hdeg_le_sub G₁ G (fun _ _ h => h.1) x) (hdegG x))
        have hnu_drop : matchingNum G ≤ 1 + matchingNum G₁ := by
          have := matchingNum_le_deleteVertexEdges_succ G u; change matchingNum G ≤ matchingNum G₁ + 1 at this; omega
        have htau11 : tauAB G 1 1 ≤ tauAB G₁ 1 1 := tau11_le_of_pendant hdegG hu_nb huv
        by_cases hdu1 : G.degree u = 1
        · have htau10 : tauAB G 1 0 ≤ tauAB G₁ 1 0 := by
            obtain ⟨S, ⟨R₀, hR₀le, hR₀d, hB₀d⟩, hScard⟩ := exists_min_tauAB G₁ 1 0
            refine le_trans (tauAB_le_of_coloring (U := S) ?_) (le_of_eq hScard)
            have hG₁_deg1 : ∀ x, (deleteVertsEdges G₁ S).degree x ≤ 1 := fun x => by
              have hsub : (deleteVertsEdges G₁ S).neighborFinset x ⊆ R₀.neighborFinset x := fun y hy => by
                rw [mem_neighborFinset] at hy ⊢; by_contra hnr
                have hpos : 0 < (deleteVertsEdges G₁ S \ R₀).degree x := by
                  rw [← (deleteVertsEdges G₁ S \ R₀).card_neighborFinset_eq_degree]
                  exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr ⟨hy, hnr⟩⟩
                have := hB₀d x; omega
              rw [← (deleteVertsEdges G₁ S).card_neighborFinset_eq_degree]
              exact le_trans (Finset.card_le_card hsub) (by rw [R₀.card_neighborFinset_eq_degree]; exact hR₀d x)
            refine hasABColoring_zero_right (fun x => ?_)
            by_cases hxu : x = u
            · rw [hxu]; exact le_trans (hdeg_le_sub _ G (deleteVertsEdges_le G S) u) (by omega)
            · by_cases hxv : x = v
              · rw [hxv]; exact le_trans (hdeg_le_sub _ G (deleteVertsEdges_le G S) v) (by omega)
              · have hsub : (deleteVertsEdges G S).neighborFinset x ⊆ (deleteVertsEdges G₁ S).neighborFinset x := fun y hy => by
                  rcases (mem_neighborFinset ..).mp hy with ⟨hadj, hxS, hyS⟩
                  have hyu : y ≠ u := fun h => by
                    subst h
                    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree]; exact hdu1)
                    exact hxv ((Finset.mem_singleton.mp (by rw [← hz, mem_neighborFinset]; exact hadj.symm)).trans
                      (Finset.mem_singleton.mp (by rw [← hz, mem_neighborFinset]; exact huv.symm)).symm)
                  exact (mem_neighborFinset ..).mpr ⟨⟨hadj, hxu, hyu⟩, hxS, hyS⟩
                rw [← (deleteVertsEdges G S).card_neighborFinset_eq_degree]
                exact le_trans (Finset.card_le_card hsub) (by rw [(deleteVertsEdges G₁ S).card_neighborFinset_eq_degree]; exact hG₁_deg1 x)
          change G.edgeSet.ncard = G.degree u + G₁.edgeSet.ncard at he_eq; omega
        · have hdu2 : G.degree u = 2 := by have := hdegG u; omega
          have htau10 : tauAB G 1 0 ≤ 1 + tauAB G₁ 1 0 := by
            have := tauAB_le_deleteVertexEdges_succ G u 1 0; change tauAB G 1 0 ≤ tauAB G₁ 1 0 + 1 at this; omega
          change G.edgeSet.ncard = G.degree u + G₁.edgeSet.ncard at he_eq; omega
      · have hdeg02 : ∀ v : Fin N, G.degree v = 0 ∨ G.degree v = 2 := fun v => by
          have := hdegG v; have hne : G.degree v ≠ 1 := fun h => hdeg1 ⟨v, h⟩; omega
        have hex2 : ∃ v₀ : Fin N, G.degree v₀ = 2 := by
          by_contra hall; push Not at hall
          have h0 : ∀ v, G.degree v = 0 := fun v => (hdeg02 v).elim id (fun h => absurd h (hall v))
          have hE0 : G.edgeSet.ncard = 0 := by
            rw [Set.ncard_eq_zero (Set.toFinite G.edgeSet), Set.eq_empty_iff_forall_notMem]
            intro e' he'; induction e' using Sym2.ind with | _ x y =>
              have hpos : 0 < G.degree x := by
                rw [← G.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset G x y).mpr he'⟩
              have := h0 x; omega
          exact he0 hE0
        obtain ⟨v₀, hv₀⟩ := hex2
        obtain ⟨m, f, hm3, hinj, hadj, hnb⟩ := exists_cycle_from_deg_two hdeg02 hv₀
        let C : Finset (Fin N) := Finset.univ.image f
        have hC_card : C.card = m := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        have hC_closed : ∀ u ∈ C, ∀ x, G.Adj u x → x ∈ C := fun u hu x hux => by
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
          rcases hnb i x hux with rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        set G₁ := deleteVertsEdges G C
        have he_split : G.edgeSet.ncard = m + G₁.edgeSet.ncard := by
          have h2C : (inducedOn G C).edgeSet.ncard = m := by
            have h1 := inducedOn_twice_edges G C
            have hdeg_in : ∀ v ∈ C, degIn G C v = 2 := fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
              have hsub : C.filter (G.Adj (f i)) = G.neighborFinset (f i) := by
                ext x; simp only [Finset.mem_filter, mem_neighborFinset]
                exact ⟨fun h => h.2, fun h => ⟨hC_closed _ hv _ h, h⟩⟩
              unfold degIn; rw [hsub, G.card_neighborFinset_eq_degree]
              have hpos : 0 < G.degree (f i) := by
                rw [← G.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset ..).mpr (hadj i)⟩
              rcases hdeg02 (f i) with h0 | h2
              · omega
              · exact h2
            rw [Finset.sum_congr rfl hdeg_in, Finset.sum_const, smul_eq_mul, hC_card] at h1; omega
          have hpart : G.edgeFinset = (inducedOn G C).edgeFinset ∪ G₁.edgeFinset := by
            ext e'; induction e' using Sym2.ind with | _ x y =>
              rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset, mem_edgeFinset]
              change G.Adj x y ↔ (x ∈ C ∧ y ∈ C ∧ G.Adj x y) ∨ (G.Adj x y ∧ x ∉ C ∧ y ∉ C)
              constructor
              · intro hxy
                by_cases hx : x ∈ C
                · exact Or.inl ⟨hx, hC_closed x hx y hxy, hxy⟩
                · exact Or.inr ⟨hxy, hx, fun hy => hx (hC_closed y hy x hxy.symm)⟩
              · rintro (⟨_, _, h⟩ | ⟨h, _, _⟩) <;> exact h
          have hdisj : Disjoint (inducedOn G C).edgeFinset G₁.edgeFinset := by
            rw [Finset.disjoint_left]; intro e' he1 he2
            induction e' using Sym2.ind with | _ x y =>
              exact (mem_edgeFinset.mp he2).2.1 (mem_edgeFinset.mp he1).1
          have hcard := congrArg Finset.card hpart
          rw [Finset.card_union_of_disjoint hdisj] at hcard
          rw [Set.ncard_eq_toFinset_card' G.edgeSet, Set.ncard_eq_toFinset_card' G₁.edgeSet]
          have h1 : (inducedOn G C).edgeFinset.card = (inducedOn G C).edgeSet.ncard := by
            rw [Set.ncard_eq_toFinset_card' (inducedOn G C).edgeSet]; congr 1
          have h2 : G.edgeSet.toFinset.card = G.edgeFinset.card := by congr 1
          have h3 : G₁.edgeSet.toFinset.card = G₁.edgeFinset.card := by congr 1
          omega
        have hih := ih G₁.edgeSet.ncard (by omega) G₁ rfl (fun x => le_trans (hdeg_le_sub G₁ G (deleteVertsEdges_le G C) x) (hdegG x))
        have hnu_split : matchingNum G ≤ m / 2 + matchingNum G₁ := by
          obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
          set M_C := inducedOn M C
          set M_1 := deleteVertsEdges M C
          have hM1_le : M_1.edgeSet.ncard ≤ matchingNum G₁ :=
            le_matchingNum_of_hasMatchingOfSize ⟨M_1, fun _ _ h => ⟨hMle h.1, h.2.1, h.2.2⟩,
              fun v => by
                rw [← M_1.card_neighborFinset_eq_degree]
                exact le_trans (Finset.card_le_card (t := M.neighborFinset v)
                  (fun y hy => (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp hy).1))
                  (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg v), rfl⟩
          have hMC_le : 2 * M_C.edgeSet.ncard ≤ m := by
            have h2 := inducedOn_twice_edges M C
            change 2 * M_C.edgeSet.ncard = ∑ v ∈ C, degIn M C v at h2
            have hle1 : ∑ v ∈ C, degIn M C v ≤ C.card := by
              calc ∑ v ∈ C, degIn M C v
                  ≤ ∑ _ ∈ C, 1 := Finset.sum_le_sum (fun v _ => by
                    have hsub : C.filter (M.Adj v) ⊆ M.neighborFinset v := fun y hy =>
                      (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hy).2
                    unfold degIn; exact le_trans (Finset.card_le_card hsub) (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg v))
                _ = C.card := by simp
            omega
          have hpart : M.edgeFinset = M_C.edgeFinset ∪ M_1.edgeFinset := by
            ext e'; induction e' using Sym2.ind with | _ x y =>
              rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset, mem_edgeFinset]
              change M.Adj x y ↔ (x ∈ C ∧ y ∈ C ∧ M.Adj x y) ∨ (M.Adj x y ∧ x ∉ C ∧ y ∉ C)
              constructor
              · intro hxy
                by_cases hx : x ∈ C
                · exact Or.inl ⟨hx, hC_closed x hx y (hMle hxy), hxy⟩
                · exact Or.inr ⟨hxy, hx, fun hy => hx (hC_closed y hy x (hMle hxy).symm)⟩
              · rintro (⟨_, _, h⟩ | ⟨h, _, _⟩) <;> exact h
          have hdisj : Disjoint M_C.edgeFinset M_1.edgeFinset := by
            rw [Finset.disjoint_left]; intro e' he1 he2
            induction e' using Sym2.ind with | _ x y =>
              exact (mem_edgeFinset.mp he2).2.1 (mem_edgeFinset.mp he1).1
          have hcard := congrArg Finset.card hpart
          rw [Finset.card_union_of_disjoint hdisj] at hcard
          have h1 : M.edgeSet.ncard = M.edgeFinset.card := by rw [Set.ncard_eq_toFinset_card' M.edgeSet]; congr 1
          have h2 : M_C.edgeSet.ncard = M_C.edgeFinset.card := by rw [Set.ncard_eq_toFinset_card' M_C.edgeSet]; congr 1
          have h3 : M_1.edgeSet.ncard = M_1.edgeFinset.card := by rw [Set.ncard_eq_toFinset_card' M_1.edgeSet]; congr 1
          omega
        have htau10_split : tauAB G 1 0 ≤ m / 2 + tauAB G₁ 1 0 := by
          obtain ⟨S, ⟨R₀, hR₀le, hR₀d, hB₀d⟩, hScard⟩ := exists_min_tauAB G₁ 1 0
          let D_C : Finset (Fin N) := (Finset.univ : Finset (Fin (m / 2))).image (fun j => f ⟨2 * j.val, by omega⟩)
          have hDC_card : D_C.card ≤ m / 2 := le_trans Finset.card_image_le (by simp)
          refine le_trans (tauAB_le_of_coloring (U := D_C ∪ S) ?_)
            (le_trans (Finset.card_union_le D_C S) (by omega))
          refine hasABColoring_zero_right (fun x => ?_)
          by_cases hxC : x ∈ C
          · rcases Finset.mem_image.mp hxC with ⟨i, _, rfl⟩
            by_cases hiD : f i ∈ D_C
            · have hemp : (deleteVertsEdges G (D_C ∪ S)).neighborFinset (f i) = ∅ :=
                Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => ((mem_neighborFinset ..).mp hy).2.1 (Finset.mem_union_left S hiD))
              rw [← (deleteVertsEdges G (D_C ∪ S)).card_neighborFinset_eq_degree, hemp]; simp
            · have hnot_even : ¬ (Even i.val ∧ i.val < 2 * (m / 2)) := by
                rintro ⟨⟨j, hj⟩, hlt⟩
                exact hiD (Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, congrArg f (Fin.ext (by dsimp only; omega))⟩)
              rw [← (deleteVertsEdges G (D_C ∪ S)).card_neighborFinset_eq_degree]
              by_cases hlast : i.val = 2 * (m / 2)
              · refine le_trans (Finset.card_le_card (t := {f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩}) (fun y hy => ?_)) (by simp)
                rcases (mem_neighborFinset ..).mp hy with ⟨hadj', _, hyDS⟩
                simp only [Finset.mem_singleton]
                rcases hnb i y hadj' with rfl | rfl
                · exfalso
                  have hmod : (i.val + 1) % m = 0 := by
                    have h1 : i.val + 1 = m := by omega
                    rw [h1, Nat.mod_self]
                  exact hyDS (Finset.mem_union_left S (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
                    congrArg f (Fin.ext (by simp [hmod]))⟩))
                · rfl
              · have hi_odd : i.val % 2 = 1 := by by_contra h0; exact hnot_even ⟨⟨i.val / 2, by omega⟩, by omega⟩
                refine le_trans (Finset.card_le_card (t := {f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩}) (fun y hy => ?_)) (by simp)
                rcases (mem_neighborFinset ..).mp hy with ⟨hadj', _, hyDS⟩
                simp only [Finset.mem_singleton]
                rcases hnb i y hadj' with rfl | rfl
                · rfl
                · exfalso
                  have hmod : (i.val + m - 1) % m = i.val - 1 := by
                    have : i.val + m - 1 = (i.val - 1) + m := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  exact hyDS (Finset.mem_union_left S (Finset.mem_image.mpr ⟨⟨(i.val - 1) / 2, by omega⟩, Finset.mem_univ _,
                    congrArg f (Fin.ext (by dsimp only; rw [hmod]; omega))⟩))
          · have hsub : (deleteVertsEdges G (D_C ∪ S)).neighborFinset x ⊆ R₀.neighborFinset x := fun y hy => by
              rcases (mem_neighborFinset ..).mp hy with ⟨hadj', hxDS, hyDS⟩
              have hyC : y ∉ C := fun h => hxC (hC_closed y h x hadj'.symm)
              have hG₁S : (deleteVertsEdges G₁ S).Adj x y :=
                ⟨⟨hadj', hxC, hyC⟩, fun h => hxDS (Finset.mem_union_right D_C h), fun h => hyDS (Finset.mem_union_right D_C h)⟩
              rw [mem_neighborFinset]; by_contra hnr
              have hpos : 0 < (deleteVertsEdges G₁ S \ R₀).degree x := by
                rw [← (deleteVertsEdges G₁ S \ R₀).card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr ⟨hG₁S, hnr⟩⟩
              have := hB₀d x; omega
            rw [← (deleteVertsEdges G (D_C ∪ S)).card_neighborFinset_eq_degree]
            exact le_trans (Finset.card_le_card hsub) (by rw [R₀.card_neighborFinset_eq_degree]; exact hR₀d x)
        by_cases hm_ev : Even m
        · have htau11_split : tauAB G 1 1 ≤ tauAB G₁ 1 1 := by
            obtain ⟨S, ⟨R₁, hR₁le, hR₁d, hB₁d⟩, hScard⟩ := exists_min_tauAB G₁ 1 1
            obtain ⟨R_C, hRCle, hRCd, hBCd⟩ := hasABColoring_cycle_even (G := inducedOn G C) f hm3 hm_ev hinj
              (fun i x hx => hnb i x hx.2.2) (fun u v huv => ⟨(Finset.mem_image.mp huv.1).imp (fun _ h => h.2),
                (Finset.mem_image.mp huv.2.1).imp (fun _ h => h.2)⟩)
            refine le_trans (tauAB_le_of_coloring (U := S) ?_) (le_of_eq hScard)
            let R : SimpleGraph (Fin N) := {
              Adj := fun x y => (deleteVertsEdges G S).Adj x y ∧ (R_C.Adj x y ∨ R₁.Adj x y)
              symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
              loopless := ⟨fun x ⟨h1, _⟩ => (deleteVertsEdges G S).loopless.irrefl x h1⟩
            }
            refine ⟨R, fun _ _ h => h.1, fun x => ?_, fun x => ?_⟩
            · rw [← R.card_neighborFinset_eq_degree]
              by_cases hxC : x ∈ C
              · have hsub : R.neighborFinset x ⊆ R_C.neighborFinset x := fun y hy => by
                  rcases (mem_neighborFinset R x y).mp hy with ⟨_, h | h⟩
                  · exact (mem_neighborFinset ..).mpr h
                  · exact absurd hxC (hR₁le h).1.2.1
                exact le_trans (Finset.card_le_card hsub) (by rw [R_C.card_neighborFinset_eq_degree]; exact hRCd x)
              · have hsub : R.neighborFinset x ⊆ R₁.neighborFinset x := fun y hy => by
                  rcases (mem_neighborFinset R x y).mp hy with ⟨_, h | h⟩
                  · exact absurd (hRCle h).1 hxC
                  · exact (mem_neighborFinset ..).mpr h
                exact le_trans (Finset.card_le_card hsub) (by rw [R₁.card_neighborFinset_eq_degree]; exact hR₁d x)
            · rw [← (deleteVertsEdges G S \ R).card_neighborFinset_eq_degree]
              by_cases hxC : x ∈ C
              · have hsub : (deleteVertsEdges G S \ R).neighborFinset x ⊆ (inducedOn G C \ R_C).neighborFinset x := fun y hy => by
                  rcases (mem_neighborFinset ..).mp hy with ⟨h1, h2⟩
                  exact (mem_neighborFinset ..).mpr ⟨⟨hxC, hC_closed x hxC y h1.1, h1.1⟩, fun hrc => h2 ⟨h1, Or.inl hrc⟩⟩
                exact le_trans (Finset.card_le_card hsub) (by rw [(inducedOn G C \ R_C).card_neighborFinset_eq_degree]; exact hBCd x)
              · have hsub : (deleteVertsEdges G S \ R).neighborFinset x ⊆ (deleteVertsEdges G₁ S \ R₁).neighborFinset x := fun y hy => by
                  rcases (mem_neighborFinset ..).mp hy with ⟨h1, h2⟩
                  have hyC : y ∉ C := fun h => hxC (hC_closed y h x h1.1.symm)
                  exact (mem_neighborFinset ..).mpr ⟨⟨⟨h1.1, hxC, hyC⟩, h1.2.1, h1.2.2⟩, fun hr1 => h2 ⟨h1, Or.inr hr1⟩⟩
                exact le_trans (Finset.card_le_card hsub) (by rw [(deleteVertsEdges G₁ S \ R₁).card_neighborFinset_eq_degree]; exact hB₁d x)
          omega
        · have hm_odd : m = 2 * (m / 2) + 1 := by rcases Nat.not_even_iff_odd.mp hm_ev with ⟨k, hk⟩; omega
          have htau11_split : tauAB G 1 1 ≤ 1 + tauAB G₁ 1 1 := tau11_cycle_odd_split hm3 hinj hnb
          omega

end Erdos561
