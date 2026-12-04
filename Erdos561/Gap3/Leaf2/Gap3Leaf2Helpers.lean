module

public import Erdos561.Gap3.Core.Gap3CaseIICChitTMain
public import Erdos561.Gap3.Leaf2.Gap3Leaf2
public import Erdos561.Gap3.Leaf2.Gap3Leaf2RegimeI

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- When `Δ + 1 ≤ a.length` and `Δ(H_2) ≤ 2`,
`a.length + b.length - 1 ≤ Δ + U.card + matchingNum H_2 + 1`. -/
theorem leaf2_W1_le_nu_succ {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hs_gt : K_star.card / 2 + X.card + 1 ≤ a.length) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    a.length + b.length - 1 ≤
      (K_star.card / 2 + X.card) + U.card + matchingNum H_2 + 1 := by
  intro H_2
  set w_star := K_star.card / 2
  set Δ := w_star + X.card
  set q := a.length - 1 - Δ
  set q_U := min q U.card
  set q_H := q - q_U
  have hqH_le : q_H ≤ matchingNum H_2 := by
    by_contra hgt; push Not at hgt
    rcases hArr G le_rfl with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · have hcov : ∀ x y, G.Adj x y → (true = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
          x ∈ X ∪ U ∨ y ∈ X ∪ U ∨ H_2.Adj x y := fun x y hGxy => by
        by_cases hK' : x ∈ K_star ∧ y ∈ K_star; exact Or.inl ⟨rfl, hK'⟩
        by_cases hx : x ∈ X ∪ U; exact Or.inr (Or.inl hx)
        by_cases hy : y ∈ X ∪ U; exact Or.inr (Or.inr (Or.inl hy))
        exact Or.inr (Or.inr (Or.inr ⟨⟨⟨hGxy, fun h => hK' ⟨h.1, h.2.1⟩⟩,
          fun h => hx (Finset.mem_union_left _ h), fun h => hy (Finset.mem_union_left _ h)⟩,
          fun h => hx (Finset.mem_union_right _ h), fun h => hy (Finset.mem_union_right _ h)⟩))
      have hle := starForest_len_le_cover_matching true hcov ha cA
      simp only [↓reduceIte] at hle
      have hcu := Finset.card_union_le X U; omega
    · have hbot : G \ G = ⊥ := sdiff_self
      rw [hbot] at cB
      have hb0 := isValidSeq_pos hb ⟨0, isValidSeq_length_pos hb⟩
      exact cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun i => b[i])
        ⟨0, isValidSeq_length_pos hb⟩ ⟨0, hb0⟩)
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (show q_U ≤ U.card from Nat.min_le_right ..)
  obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_nu_drop_exact_minus_one hH2_deg2 hqH_le
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U_R ∨ y ∈ X ∪ U_R ∨ R_H.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
        (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
          (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hcB_ex : starForestL b ⊑ G \ R := by
    rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | hblue
    · exfalso
      have hle := starForest_len_le_cover_matching (G₀ := R) true
        (fun x y h => h.2.elim (fun h1 => Or.inl ⟨rfl, h1⟩)
          (fun h1 => h1.elim (fun h2 => Or.inr (Or.inl h2))
            (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr (Or.inl h3))) (fun h3 => Or.inr (Or.inr (Or.inr h3)))))) ha cA
      simp only [↓reduceIte] at hle
      have hcu := Finset.card_union_le X U_R; omega
    · exact hblue
  obtain ⟨cB⟩ := hcB_ex
  have hB_cov : ∀ x y, (G \ R).Adj x y → (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
      x ∈ U \ U_R ∨ y ∈ U \ U_R ∨ (H_2 \ R_H).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
    by_contra hno; push Not at hno
    rcases hno with ⟨_, hxU, hyU, hnotH⟩
    have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
    have hxX : x ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_left _ h))⟩
    have hyX : y ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h)))⟩
    have hxUR : x ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_right _ h))⟩
    have hyUR : y ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))⟩
    have hxU' : x ∉ U := fun h => hxU (Finset.mem_sdiff.mpr ⟨h, hxUR⟩)
    have hyU' : y ∉ U := fun h => hyU (Finset.mem_sdiff.mpr ⟨h, hyUR⟩)
    have hH2 : H_2.Adj x y := ⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU', hyU'⟩
    exact hnotH ⟨hH2, fun hRH => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr hRH))⟩⟩
  have hb_le := starForest_len_le_cover_matching false hB_cov hb cB
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hb_le
  have hUsdiff : (U \ U_R).card = U.card - q_U := by rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]
  change matchingNum (H_2 \ R_H) + q_H ≤ matchingNum H_2 + 1 at hRH_bd
  omega

/-- Deleting a maximum matching `M ≤ H_2` gives
`3 * (a.length + countGe a 2) + 3 * matchingNum H_2 ≤ 2 * K_star.card + 6 * (X.card + U.card) + 3 * H_2.edgeSet.ncard`.
Works for ANY `H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U` (even `U = ∅`!). -/
theorem leaf2_three_s_add_c2_le {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hb2 : 2 ≤ b[0]'(isValidSeq_length_pos hb))
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    3 * (a.length + countGe a 2) + 3 * matchingNum H_2 ≤
      2 * K_star.card + 6 * (X.card + U.card) + 3 * H_2.edgeSet.ncard := by
  intro H_2
  obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum H_2
  obtain ⟨cA⟩ := copy_left_sdiff_matching hMdeg hb hb2 hArr
  set S_bad := X ∪ U
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
  let starE : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).image (fun l => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))).filter
      (fun e => e ∈ (H_2 \ M).edgeFinset)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun w hw1 hw2 => by
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
  have hSE_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starE i) (starE j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun e he1 he2 => by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp he1).1 with ⟨l1, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp he2).1 with ⟨l2, _, hEq⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact hij (congrArg Sigma.fst (cA.injective h0.symm))
      · exact hij (congrArg Sigma.fst (cA.injective h0.symm)))
  let w : Fin a.length → ℕ := fun i => if 2 ≤ a[i] then 2 else 1
  have hsum_w : ∑ i : Fin a.length, w i = a.length + countGe a 2 := by
    have hsplit : ∑ i : Fin a.length, w i = ∑ i : Fin a.length, (1 + if 2 ≤ a[i] then 1 else 0) :=
      Finset.sum_congr rfl (fun i _ => by dsimp only [w]; split_ifs <;> omega)
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        ← countGe_eq_card_fin]
  let I_hit := (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starV i) S_bad)
  let I_free := (Finset.univ : Finset (Fin a.length)) \ I_hit
  have hhit_le : I_hit.card ≤ S_bad.card := by
    have hex : ∀ i ∈ I_hit, ∃ v ∈ S_bad, v ∈ starV i := fun i hi => by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨v, hv2, hv1⟩
    choose f hfS hfV using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_hit then f i h else cA ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfS i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfV i₁ hi₁') (hEq ▸ hfV i₂ hi₂')
  have hfree_pt : ∀ i ∈ I_free, 3 * w i ≤ 2 * (starV i ∩ K_star).card + 3 * (starE i).card := by
    intro i hi
    have hdisjS : Disjoint (starV i) S_bad := by
      by_contra hnd; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩)
    have hnotS : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ X ∧ cA ⟨i, k⟩ ∉ U := fun k => by
      have hm := Finset.disjoint_left.mp hdisjS (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      simp only [S_bad, Finset.mem_union, not_or] at hm; exact hm
    have hleaf_case : ∀ l : Fin a[i],
        (cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star) ∨ s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩) ∈ starE i := fun l => by
      by_cases hK' : cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star
      · exact Or.inl hK'
      · right
        have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, ?_⟩
        rw [mem_edgeFinset, mem_edgeSet]
        exact ⟨⟨⟨⟨hadj.1, fun hint => hK' ⟨hint.1, hint.2.1⟩⟩, (hnotS 0).1, (hnotS l.succ).1⟩,
          (hnotS 0).2, (hnotS l.succ).2⟩, hadj.2⟩
    by_cases h2 : 2 ≤ a[i]
    · have hw2 : w i = 2 := if_pos h2
      rw [hw2]
      let l0 : Fin a[i] := ⟨0, by omega⟩
      let l1 : Fin a[i] := ⟨1, by omega⟩
      have hne01 : cA ⟨i, 0⟩ ≠ cA ⟨i, l0.succ⟩ := fun h =>
        Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
      have hne02 : cA ⟨i, 0⟩ ≠ cA ⟨i, l1.succ⟩ := fun h =>
        Fin.succ_ne_zero l1 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
      have hne12 : cA ⟨i, l0.succ⟩ ≠ cA ⟨i, l1.succ⟩ := fun h => by
        have hEq : l0.succ = l1.succ := eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2
        have : (0 : ℕ) = 1 := congrArg Fin.val (Fin.succ_injective _ hEq); omega
      rcases hleaf_case l0 with ⟨hc0, hcl0⟩ | he0 <;> rcases hleaf_case l1 with ⟨hc0', hcl1⟩ | he1
      · have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩, cA ⟨i, l1.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hcl0⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l1.succ, Finset.mem_univ _, rfl⟩, hcl1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12] at hc; omega
      · have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hcl0⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne01] at hc
        have he := Finset.card_pos.mpr ⟨_, he1⟩; omega
      · have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l1.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0'⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l1.succ, Finset.mem_univ _, rfl⟩, hcl1⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne02] at hc
        have he := Finset.card_pos.mpr ⟨_, he0⟩; omega
      · have hne_e : s(cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩) ≠ s(cA ⟨i, 0⟩, cA ⟨i, l1.succ⟩) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact hne12 h2'
          · exact hne02 h1'
        have hsub : ({s(cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩), s(cA ⟨i, 0⟩, cA ⟨i, l1.succ⟩)} : Finset (Sym2 (Fin N))) ⊆ starE i := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl; exact he0; exact he1
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne_e] at hc; omega
    · have hw1 : w i = 1 := if_neg h2
      rw [hw1]
      let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
      have hne01 : cA ⟨i, 0⟩ ≠ cA ⟨i, l0.succ⟩ := fun h =>
        Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
      rcases hleaf_case l0 with ⟨hc0, hcl0⟩ | he0
      · have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hcl0⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne01] at hc; omega
      · have he := Finset.card_pos.mpr ⟨_, he0⟩; omega
  have hsum_hit : ∑ i ∈ I_hit, 3 * w i ≤ 6 * (X.card + U.card) := by
    calc ∑ i ∈ I_hit, 3 * w i ≤ ∑ _i ∈ I_hit, 6 :=
          Finset.sum_le_sum (fun i _ => by dsimp only [w]; split_ifs <;> omega)
      _ = I_hit.card * 6 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S_bad.card * 6 := Nat.mul_le_mul_right 6 hhit_le
      _ ≤ (X.card + U.card) * 6 := Nat.mul_le_mul_right 6 (Finset.card_union_le X U)
      _ = 6 * (X.card + U.card) := Nat.mul_comm ..
  have hsum_V : ∑ i ∈ I_free, (starV i ∩ K_star).card ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_E : ∑ i ∈ I_free, (starE i).card ≤ (H_2 \ M).edgeSet.ncard := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hSE_disj i j hij), ← (H_2 \ M).coe_edgeFinset, Set.ncard_coe_finset]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun i _ e he => (Finset.mem_filter.mp he).2))
  have hsum_free : ∑ i ∈ I_free, 3 * w i ≤ 2 * K_star.card + 3 * (H_2 \ M).edgeSet.ncard := by
    calc ∑ i ∈ I_free, 3 * w i
        ≤ ∑ i ∈ I_free, (2 * (starV i ∩ K_star).card + 3 * (starE i).card) := Finset.sum_le_sum hfree_pt
      _ = 2 * (∑ i ∈ I_free, (starV i ∩ K_star).card) + 3 * (∑ i ∈ I_free, (starE i).card) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * K_star.card + 3 * (H_2 \ M).edgeSet.ncard := by linarith only [hsum_V, hsum_E]
  have hpart : ∑ i ∈ I_free, 3 * w i + ∑ i ∈ I_hit, 3 * w i = 3 * (a.length + countGe a 2) := by
    rw [Finset.sum_sdiff (Finset.filter_subset _ _), ← Finset.mul_sum, hsum_w]
  have he_split := edgeSet_ncard_add_sdiff hMle
  linarith only [hpart, hsum_hit, hsum_free, he_split, hMc]

end Erdos561
