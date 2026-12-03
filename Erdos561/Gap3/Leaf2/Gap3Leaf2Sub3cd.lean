module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2RegimeIIB
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Helpers

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma div4_le_of_mul {a b : ℕ} (h : 4 * a ≤ 4 * b) : a ≤ b := by omega
private lemma div6_le_of_mul {a b : ℕ} (h : 6 * a ≤ 6 * b) : a ≤ b := by omega

/-- Helper: From a copy `cA : (starForestL a).Copy R` where `R ⊆ E(K_star) ∪ inc(S) ∪ E(R_H)`
with `Δ(R_H) ≤ 2`, we get simultaneously:
1. `2 * a.length + countGe a 2 ≤ K_star.card + 3 * S.card + 3 * matchingNum R_H`, and
2. `2 * a.length + 2 * countGe a 3 ≤ K_star.card + 4 * S.card + 2 * matchingNum R_H`. -/
private lemma copy_deg2_c2_c3_bounds {N : ℕ} {R R_H : SimpleGraph (Fin N)}
    {K_star S : Finset (Fin N)}
    (hRH_deg : ∀ v : Fin N, ∀ T : Finset (Fin N), (∀ w ∈ T, R_H.Adj v w) → T.card ≤ 2)
    (hR_cov : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S ∨ y ∈ S ∨ R_H.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (cA : (starForestL a).Copy R) :
    2 * a.length + countGe a 2 ≤ K_star.card + 3 * S.card + 3 * matchingNum R_H ∧
    2 * a.length + 2 * countGe a 3 ≤ K_star.card + 4 * S.card + 2 * matchingNum R_H := by
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun w hw1 hw2 => by
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
  let I_S := (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starV i) S)
  let I_H := ((Finset.univ : Finset (Fin a.length)) \ I_S).filter
    (fun i => ∃ l : Fin a[i], R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
  have hIS_le : I_S.card ≤ S.card := by
    have hex : ∀ i ∈ I_S, ∃ w ∈ S, w ∈ starV i := fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨w, hw2, hw1⟩
    choose f hfS hfV using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_S then f i h else cA ⟨i, 0⟩)
      (fun i hi => by have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']; exact Finset.mem_coe.mpr (hfS i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfV i₁ hi₁') (hEq ▸ hfV i₂ hi₂')
  have hIH_le : I_H.card ≤ matchingNum R_H :=
    starForest_hit_le_matchingNum cA (fun i hi => (Finset.mem_filter.mp hi).2)
  let k_i : Fin a.length → ℕ := fun i => (starV i ∩ K_star).card
  have hsum_K : ∑ i : Fin a.length, k_i i ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hnotS_of : ∀ i, i ∉ I_S → ∀ l : Fin (a[i] + 1), cA ⟨i, l⟩ ∉ S := fun i hi l hl =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr
      ⟨cA ⟨i, l⟩, Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hl⟩⟩)
  have hK_all : ∀ i, i ∉ I_S → i ∉ I_H → a[i] + 1 ≤ k_i i := fun i hiS hiH => by
    have hnoH : ∀ l : Fin a[i], ¬ R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := fun l hH =>
      hiH (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩, ⟨l, hH⟩⟩)
    have hsub : starV i ⊆ starV i ∩ K_star := fun w hw => by
      refine Finset.mem_inter.mpr ⟨hw, ?_⟩
      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      refine Fin.cases ?_ (fun l' => ?_) l
      · let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
        have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
        rcases hR_cov _ _ hadj with hK | h0 | h1 | hH
        · exact hK.1
        · exact absurd h0 (hnotS_of i hiS 0)
        · exact absurd h1 (hnotS_of i hiS l0.succ)
        · exact absurd hH (hnoH l0)
      · have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l')
        rcases hR_cov _ _ hadj with hK | h0 | h1 | hH
        · exact hK.2
        · exact absurd h0 (hnotS_of i hiS 0)
        · exact absurd h1 (hnotS_of i hiS l'.succ)
        · exact absurd hH (hnoH l')
    have hinj : Function.Injective (fun l : Fin (a[i] + 1) => cA ⟨i, l⟩) := fun l₁ l₂ h =>
      eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hK_ge2_of_3 : ∀ i, i ∉ I_S → 3 ≤ a[i] → 2 ≤ k_i i := fun i hiS ha3 => by
    have hexK : ∃ l : Fin a[i], cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star := by
      by_contra hno; push Not at hno
      have hadj_H : ∀ w ∈ (Finset.univ : Finset (Fin a[i])).image (fun l => cA ⟨i, l.succ⟩),
          R_H.Adj (cA ⟨i, 0⟩) w := fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hR_cov _ _ hadj with hK | h0 | h1 | hH
        · exact absurd hK.2 (hno l hK.1)
        · exact absurd h0 (hnotS_of i hiS 0)
        · exact absurd h1 (hnotS_of i hiS l.succ)
        · exact hH
      have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
      have hc := hRH_deg (cA ⟨i, 0⟩) _ hadj_H
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
      omega
    obtain ⟨l, hc0, hcl⟩ := hexK
    have hne : cA ⟨i, 0⟩ ≠ cA ⟨i, l.succ⟩ := fun h =>
      Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
    have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := fun w hw => by
      rcases Finset.mem_insert.mp hw with rfl | h2
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0⟩
      · rw [Finset.mem_singleton.mp h2]
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hcl⟩
    have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
  constructor
  · have hpt : ∀ i : Fin a.length,
        (2 + if 2 ≤ a[i] then 1 else 0) ≤ k_i i + (if i ∈ I_S then 3 else 0) + (if i ∈ I_H then 3 else 0) := fun i => by
      by_cases hiS : i ∈ I_S
      · simp [hiS]; split_ifs <;> omega
      · by_cases hiH : i ∈ I_H
        · simp [hiS, hiH]; split_ifs <;> omega
        · have hk := hK_all i hiS hiH; have hp := isValidSeq_pos ha i
          simp [hiS, hiH]; split_ifs with h2
          · change 2 ≤ a[i] at h2; omega
          · omega
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter] at hs
    have hc2 : ((Finset.univ : Finset (Fin a.length)).filter (fun i => 2 ≤ a[i])).card = countGe a 2 :=
      (countGe_eq_card_fin a 2).symm
    omega
  · have hpt : ∀ i : Fin a.length,
        (2 + if 3 ≤ a[i] then 2 else 0) ≤ k_i i + (if i ∈ I_S then 4 else 0) + (if i ∈ I_H then 2 else 0) := fun i => by
      by_cases hiS : i ∈ I_S
      · simp [hiS]; split_ifs <;> omega
      · by_cases hiH : i ∈ I_H
        · simp [hiS, hiH]
          split_ifs with h3
          · have hk := hK_ge2_of_3 i hiS h3; omega
          · omega
        · have hk := hK_all i hiS hiH; have hp := isValidSeq_pos ha i
          simp [hiS, hiH]; split_ifs with h3
          · change 3 ≤ a[i] at h3; omega
          · omega
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter] at hs
    have hc3 : ((Finset.univ : Finset (Fin a.length)).filter (fun i => 3 ≤ a[i])).card = countGe a 3 :=
      (countGe_eq_card_fin a 3).symm
    omega

/-- **Unified Blue-Blocking `c_2`/`c_3` Bound**:
When `Δ + 1 ≤ a_top.length`, `2 ≤ b_top.length`, and `Δ(H_2) ≤ 2`, choosing `R` to force
`matchingNum (G \ R) ≤ b_top.length - 1` yields BOTH:
1. `2 * a_top.length + countGe a_top 2 + 3 * b_top.length ≤ K_star.card + 3 * X.card + 3 * U.card + 3 * ν(H_2) + 6`,
2. `2 * a_top.length + 2 * countGe a_top 3 + 2 * b_top.length ≤ K_star.card + 4 * X.card + 4 * U.card + 2 * ν(H_2) + 4`. -/
theorem a_top_deg2_blocking_c2_c3 {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hbt_ge2 : 2 ≤ b.length)
    (hs_gt : K_star.card / 2 + X.card + 1 ≤ a.length)
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    2 * a.length + countGe a 2 + 3 * b.length ≤
      K_star.card + 3 * X.card + 3 * U.card + 3 * matchingNum H_2 + 6 ∧
    2 * a.length + 2 * countGe a 3 + 2 * b.length ≤
      K_star.card + 4 * X.card + 4 * U.card + 2 * matchingNum H_2 + 4 := by
  intro H_2
  have hW1_nu := leaf2_W1_le_nu_succ hH2_deg2 ha hb hArr hs_gt
  change a.length + b.length - 1 ≤ (K_star.card / 2 + X.card) + U.card + matchingNum H_2 + 1 at hW1_nu
  have ht_le_Unu : b.length - 1 ≤ U.card + matchingNum H_2 := by omega
  by_cases hnu_lt : matchingNum H_2 + 1 ≤ b.length
  · -- Case 1: `ν(H_2) < t`: color `R = K_star ∪ X ∪ U_R` with `|U_R| = |U| + ν(H_2) + 1 - t ≤ |U|`
    set q_U := U.card + matchingNum H_2 + 1 - b.length
    have hqU_le : q_U ≤ U.card := by omega
    obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq hqU_le
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U_R ∨ y ∈ X ∪ U_R)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
          (fun h => h.elim (fun h3 => Or.inr (Or.inr h3)) (fun h3 => Or.inr (Or.inl h3)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hcA_ex : starForestL a ⊑ R := by
      rcases hArr R (fun _ _ h => h.1) with hred | ⟨⟨cB⟩⟩
      · exact hred
      · exfalso
        have hB_cov : ∀ x y, (G \ R).Adj x y → (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
            x ∈ U \ U_R ∨ y ∈ U \ U_R ∨ H_2.Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
          by_contra hno; push Not at hno
          rcases hno with ⟨_, hxU, hyU, hnotH⟩
          have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
          have hxX : x ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_left _ h))⟩
          have hyX : y ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Finset.mem_union_left _ h))⟩
          have hxUR : x ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_right _ h))⟩
          have hyUR : y ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Finset.mem_union_right _ h))⟩
          have hxU' : x ∉ U := fun h => hxU (Finset.mem_sdiff.mpr ⟨h, hxUR⟩)
          have hyU' : y ∉ U := fun h => hyU (Finset.mem_sdiff.mpr ⟨h, hyUR⟩)
          exact hnotH ⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU', hyU'⟩
        have hb_le := starForest_len_le_cover_matching false hB_cov hb cB
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hb_le
        have hUsdiff : (U \ U_R).card = U.card - q_U := by rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]
        omega
    obtain ⟨cA⟩ := hcA_ex
    have hbot_deg : ∀ v : Fin N, ∀ T : Finset (Fin N), (∀ w ∈ T, (⊥ : SimpleGraph (Fin N)).Adj v w) → T.card ≤ 2 :=
      fun _ T hT => by
        have hT0 : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun w hw => hT w hw)
        rw [hT0]; simp
    have hbot_nu : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have hMe : M = ⊥ := le_bot_iff.mp hMle
      subst hMe; simp at hMc; omega
    have hcov : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U_R ∨ y ∈ X ∪ U_R ∨ (⊥ : SimpleGraph (Fin N)).Adj x y :=
      fun _ _ h => h.2.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))
    have hbd := copy_deg2_c2_c3_bounds (R := R) (R_H := ⊥) hbot_deg hcov ha cA
    rw [hbot_nu] at hbd
    have hcu := Finset.card_union_le X U_R
    omega
  · -- Case 2: `t ≤ ν(H_2)`: take `q = ν(H_2) + 2 - t ≤ ν(H_2)` and `R = K_star ∪ X ∪ U ∪ R_H`
    set q := matchingNum H_2 + 2 - b.length
    have hq_le : q ≤ matchingNum H_2 := by omega
    obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_nu_drop_exact_minus_one hH2_deg2 hq_le
    change matchingNum (H_2 \ R_H) + q ≤ matchingNum H_2 + 1 at hRH_bd
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U ∨ y ∈ X ∪ U ∨ R_H.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
          (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
            (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hcA_ex : starForestL a ⊑ R := by
      rcases hArr R (fun _ _ h => h.1) with hred | ⟨⟨cB⟩⟩
      · exact hred
      · exfalso
        have hB_le : G \ R ≤ H_2 \ R_H := fun x y ⟨hGxy, hnotR⟩ => by
          have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
          have hxX : x ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_left _ h))⟩
          have hyX : y ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h)))⟩
          have hxU : x ∉ U := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_right _ h))⟩
          have hyU : y ∉ U := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))⟩
          exact ⟨⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU, hyU⟩,
            fun hRH => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr hRH))⟩⟩
        have hnuB : matchingNum (G \ R) < b.length :=
          lt_of_le_of_lt (matchingNum_mono hB_le) (by omega)
        exact not_copy_starForest_of_matchingNum_lt hb hnuB ⟨cB⟩
    obtain ⟨cA⟩ := hcA_ex
    have hRH_deg : ∀ v : Fin N, ∀ T : Finset (Fin N), (∀ w ∈ T, R_H.Adj v w) → T.card ≤ 2 := fun v T hT => by
      have hsub : T ⊆ R_H.neighborFinset v := fun w hw => (mem_neighborFinset ..).mpr (hT w hw)
      exact le_trans (Finset.card_le_card hsub) (by rw [R_H.card_neighborFinset_eq_degree]; exact le_trans (SimpleGraph.degree_le_of_le hRH_le) (hH2_deg2 v))
    have hbd := copy_deg2_c2_c3_bounds (R := R) (R_H := R_H) hRH_deg (fun _ _ h => h.2) ha cA
    have hcu := Finset.card_union_le X U
    omega

/-- Helper: `x₀ < x` with `(n.drop x, m.drop (d - x)) ∈ F` and maximality of `x_star` implies `x ≤ x_star`,
and whenever `1 ≤ countGe (m.drop (d - x)) h`, `(n.drop x).length + countGe (m.drop (d - x)) h = a_x.length + countGe b_x h`. -/
lemma u1_le_xstar_sum_eq {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) {x₀ x_star x : ℕ}
    (hx_S : x_star ∈ S) (hxS : x ∈ S)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (hmem_x' : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    {w_star : ℕ} (hax_le : (n.drop x_star).length ≤ w_star)
    (hx_max : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ w_star → y ≤ x_star)
    (hlt : x₀ < x) {h : ℕ} (hcb_pos : 1 ≤ countGe (m.drop (d - x)) h) :
    x ≤ x_star ∧ 1 ≤ countGe (m.drop (d - x_star)) h ∧
    (n.drop x).length + countGe (m.drop (d - x)) h =
      (n.drop x_star).length + countGe (m.drop (d - x_star)) h := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hax_pos : 1 ≤ (n.drop x_star).length := isValidSeq_length_pos (hF_val _ hmem_x).1
  have hx_le : x ≤ x_star := by
    by_contra hgt; push Not at hgt
    have hlen_le : (n.drop x).length ≤ (n.drop x_star).length := by
      rw [List.length_drop, List.length_drop]; omega
    exact absurd (hx_max x hxS hlt hmem_x' (le_trans hlen_le hax_le)) (by omega)
  have h1 : (n.drop x).length = n.length - x := List.length_drop
  have h2 : (n.drop x_star).length = n.length - x_star := List.length_drop
  have h3 : countGe (m.drop (d - x)) h = countGe m h - (d - x) := ns_countGe_drop_antitone hm.2.2 (d - x) h
  have h4 : countGe (m.drop (d - x_star)) h = countGe m h - (d - x_star) := ns_countGe_drop_antitone hm.2.2 (d - x_star) h
  have hd1 := hS x hxS; have hd2 := hS x_star hx_S
  refine ⟨hx_le, by omega, by omega⟩

/-- **Subgoal 3c (`gap3_leaf2_sub3c`)**:
Closes Case B when `3 ∉ C_T`, `hWh_out` holds, and `W_2 ≤ Δ + |U| + tau1`. -/
theorem gap3_leaf2_sub3c
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) {x₀ x_star : ℕ} (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hbx_len : (n.drop x_star).length + (m.drop (d - x_star)).length = a_top.length + b_top.length)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hbx_leD : ∀ i : Fin (m.drop (d - x_star)).length, (m.drop (d - x_star))[i] ≤ D)
    {C_T : Finset ℕ}
    (hCT_def : C_T = (Finset.Icc 3 D).filter (fun h =>
      K_star.card / 2 + X.card < (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 ∧
      layerW (shiftFam n m d S 0) h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1))
    (hW2_tau : layerW (shiftFam n m d S 0) 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T,
      layerW (shiftFam n m d S 0) h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0))
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) <
      (n.drop x_star).length - 1)
    (hCT_ne : C_T.Nonempty) (h3_not_CT : 3 ∉ C_T) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set U := Us 3
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set H_2 := deleteVertsEdges H U
  set a_x := n.drop x_star
  set b_x := m.drop (d - x_star)
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1
  have hb_val := (hF_val _ hmem).2
  have hax_val := (hF_val _ hmem_x).1
  have hbx_val := (hF_val _ hmem_x).2
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg_3D 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
    rw [if_pos (by omega : 3 ≤ D - 1)] at h1; exact h1
  have hLF_eq : targetLFam F = layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell]
    have hsp1 : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by ext x; simp; omega
    have hsp2 : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by ext x; simp; omega
    rw [hsp1, Finset.sum_insert (by simp), hsp2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    omega
  let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
  have hUs_3D_eq : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega)]
    have hD0 : Us' D = 0 := if_neg (by omega)
    rw [hD0, zero_add]
    exact Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  suffices hmain : layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) ≤
      D * Δ + 2 * U.card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) + H_2.edgeSet.ncard by
    linarith only [hLF_eq, hmain, hUs_e, hG_lb, hWtop]
  have hCT_sub : C_T ⊆ Finset.Icc 3 D := by rw [hCT_def]; exact Finset.filter_subset ..
  have hCT_gt : ∀ h ∈ C_T, Δ < a_x.length + countGe b_x h - 1 := fun h hh => by
    rw [hCT_def] at hh; exact (Finset.mem_filter.mp hh).2.1
  have hWh_in : ∀ h ∈ C_T, layerW F h ≤ a_x.length + countGe b_x h - 1 := fun h hh => by
    rw [hCT_def] at hh; exact (Finset.mem_filter.mp hh).2.2
  obtain ⟨h₀, hh₀⟩ := hCT_ne
  have hh₀_I : h₀ ∈ Finset.Icc 3 D := hCT_sub hh₀
  have hcbx3_gt : Δ < a_x.length + countGe b_x 3 - 1 := by
    have h1 := hCT_gt h₀ hh₀
    have h2 := ns_countGe_antitone b_x (Finset.mem_Icc.mp hh₀_I).1
    omega
  have hW3_gt : a_x.length + countGe b_x 3 - 1 < layerW F 3 := by
    by_contra hle; push Not at hle
    exact h3_not_CT (by rw [hCT_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hcbx3_gt, hle⟩)
  -- `W_3 ≤ countGe a_top 3 + b_top.length - 1` by `shiftFam_layerW_h_cases` at `h = 3`!
  have hW3_c3 : layerW F 3 ≤ countGe a_top 3 + b_top.length - 1 := by
    rcases shiftFam_layerW_h_cases hn hm hS hx₀S ha_eq hb_eq hb_val hb2 hcb2 (le_rfl : 3 ≤ 3) with h1 | h2 | h3
    · change layerW F 3 ≤ _ at h1
      have hc2' : countGe a_top (3 - 1) ≤ Δ := hc2_le_Δ
      rcases max_cases (countGe a_top 3 + b_top.length - 1) (countGe a_top (3 - 1)) with ⟨hm1, _⟩ | ⟨hm2, _⟩
      · rw [hm1] at h1; exact h1
      · rw [hm2] at h1; omega
    · exfalso
      rcases h2 with ⟨x, hxS, hlt, hmem_x', hcb_pos, hWle⟩
      change layerW F 3 ≤ _ at hWle
      have hEq := (u1_le_xstar_sum_eq hn hm hS hx_S hxS hmem_x hmem_x' hax_le hx_max hlt hcb_pos).2.2
      change (n.drop x).length + countGe (m.drop (d - x)) 3 = a_x.length + countGe b_x 3 at hEq
      omega
    · exfalso
      rcases h3 with ⟨_, _, u, v, _, _, hu2, hv3, huv, _, _, _⟩
      omega
  have hs_gt : Δ + 1 ≤ a_top.length := by
    have h1 := ns_countGe_antitone b_x (show 2 ≤ 3 by decide)
    omega
  set s' := a_top.length - Δ
  have hs'_pos : 1 ≤ s' := by omega
  have hs_eq : a_top.length = Δ + s' := by omega
  set g := w_star - a_x.length
  have hax_g : a_x.length + g = w_star := Nat.add_sub_of_le hax_le
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  -- Blocking-blue bound on `c_3` gives `2 * W_3 + 2 * s' ≤ 2 * r + 3 + 4 * |U| + 2 * ν(H_2)`!
  have hblk := (a_top_deg2_blocking_c2_c3 hH2_deg2 ha_val hb_val hbt_ge2 hs_gt (hG _ hmem)).2
  change 2 * a_top.length + 2 * countGe a_top 3 + 2 * b_top.length ≤
    K_star.card + 4 * r + 4 * U.card + 2 * matchingNum H_2 + 4 at hblk
  have h2W3_blk : 2 * layerW F 3 + 2 * s' ≤ 2 * r + 3 + 4 * U.card + 2 * matchingNum H_2 := by omega
  have hW3_out : layerW F 3 ≤ Δ + U.card := by
    have h1 := hWh_out 3 (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h3_not_CT⟩)
    change layerW F 3 ≤ Δ + Us' 3 at h1
    have hU3 : Us' 3 = U.card := if_pos (by omega)
    omega
  -- Extract `hstar_bx` and `he_ub` from `u1_caseB_bx_star_and_he_ub`:
  obtain ⟨hstar_bx, he_ub⟩ := u1_caseB_bx_star_and_he_ub hD hK hUs_deg_3D
    hax_val hbx_val hbx_leD (hG _ hmem_x) hax_le hcaseB
  change 2 * b_x.length + countGe b_x 2 + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) +
      (a_x.length - 1 - (r + U.card + matchingNum H_2)) ≤ 2 * w_star + 1 at hstar_bx
  change ∀ h ∈ Finset.Icc 3 D,
      countGe b_x h ≤ r + Us' h + 2 * (w_star - a_x.length + 1) at he_ub
  have hstar_exp : 2 * g + 3 * s' + 2 * r + 2 * b_top.length + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) ≤
      w_star + 1 + U.card + matchingNum H_2 := by
    have hcbx2_eq : countGe b_x 2 = g + r + s' + 1 := by omega
    have hdel_eq : a_x.length - 1 - (r + U.card + matchingNum H_2) + (r + U.card + matchingNum H_2) =
        a_x.length - 1 := Nat.sub_add_cancel (by omega)
    omega
  -- Split `Icc 3 D = insert 3 (Icc 4 D)`, and `C_T ⊆ Icc 4 D`!
  have hCT_sub4 : C_T ⊆ Finset.Icc 4 D := fun h hh => by
    have hI := Finset.mem_Icc.mp (hCT_sub hh)
    have hne : h ≠ 3 := fun heq => h3_not_CT (heq ▸ hh)
    exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
  have hCT_le4 : C_T.card ≤ D - 3 := by
    have := Finset.card_le_card hCT_sub4; rw [Nat.card_Icc] at this; omega
  have hsum_3D_split : ∑ h ∈ Finset.Icc 3 D, layerW F h = layerW F 3 + ∑ h ∈ Finset.Icc 4 D, layerW F h := by
    have hsp : Finset.Icc 3 D = insert 3 (Finset.Icc 4 D) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp)]
  have hUs_3D_split : ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card = U.card + ∑ h ∈ Finset.Icc 4 D, Us' h := by
    rw [← hUs_3D_eq]
    have hsp : Finset.Icc 3 D = insert 3 (Finset.Icc 4 D) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp)]
    have hU3 : Us' 3 = U.card := if_pos (by omega)
    rw [hU3]
  -- Bound `2 * ∑_{4..D} W_h` using `he_ub` + `hstar_exp` (with `c_{b_x}(3) ≥ g + r + 2` free!):
  have hsum_4D_part : ∑ h ∈ Finset.Icc 4 D, layerW F h ≤
      ((D - 3) - C_T.card) * Δ + (∑ h ∈ Finset.Icc 4 D \ C_T, Us' h) + ∑ h ∈ C_T, layerW F h := by
    have hunion : (Finset.Icc 4 D \ C_T) ∪ C_T = Finset.Icc 4 D := Finset.sdiff_union_of_subset hCT_sub4
    conv_lhs => rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
    have h1 : ∑ h ∈ Finset.Icc 4 D \ C_T, layerW F h ≤
        ((D - 3) - C_T.card) * Δ + ∑ h ∈ Finset.Icc 4 D \ C_T, Us' h := by
      have hle : ∑ h ∈ Finset.Icc 4 D \ C_T, layerW F h ≤ ∑ h ∈ Finset.Icc 4 D \ C_T, (Δ + Us' h) :=
        Finset.sum_le_sum (fun h hh => hWh_out h (Finset.mem_sdiff.mpr
          ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).1; omega,
            (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2⟩, (Finset.mem_sdiff.mp hh).2⟩))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hCT_sub4, Nat.card_Icc] at hle
      have hc : D + 1 - 4 = D - 3 := by omega
      rwa [hc] at hle
    exact Nat.add_le_add_right h1 _
  have hhe_CT : ∑ h ∈ C_T, layerW F h ≤ C_T.card * Δ + (∑ h ∈ C_T, Us' h) + C_T.card * (g + 1) := by
    have hpt : ∀ h ∈ C_T, layerW F h ≤ Δ + Us' h + (g + 1) := fun h hh => by
      have h1 := hWh_in h hh; have h2 := he_ub h (hCT_sub hh); omega
    have hs := Finset.sum_le_sum hpt
    have hsR : ∑ h ∈ C_T, (Δ + Us' h + (g + 1)) = C_T.card * Δ + (∑ h ∈ C_T, Us' h) + C_T.card * (g + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          smul_eq_mul, smul_eq_mul]
    rwa [hsR] at hs
  have hstar_CT : (∑ h ∈ C_T, layerW F h) + C_T.card * (g + r + 1) + 3 * g + 3 * r + 3 * s' + 2 * b_top.length + 2 ≤
      C_T.card * Δ + w_star + 1 + U.card + matchingNum H_2 := by
    have hsub_sum : countGe b_x 3 + ∑ h ∈ C_T, countGe b_x h ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
      have hsub : insert 3 C_T ⊆ Finset.Icc 3 D := Finset.insert_subset (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hCT_sub
      have h1 := Finset.sum_le_sum_of_subset (f := fun h => countGe b_x h) hsub
      rwa [Finset.sum_insert h3_not_CT] at h1
    have hcb3_lb : g + r + 2 ≤ countGe b_x 3 := by omega
    have hpt : ∀ h ∈ C_T, layerW F h + (g + r + 1) ≤ Δ + countGe b_x h := fun h hh => by
      have h1 := hWh_in h hh; omega
    have hs := Finset.sum_le_sum hpt
    have hsL : ∑ h ∈ C_T, (layerW F h + (g + r + 1)) = (∑ h ∈ C_T, layerW F h) + C_T.card * (g + r + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsR : ∑ h ∈ C_T, (Δ + countGe b_x h) = C_T.card * Δ + ∑ h ∈ C_T, countGe b_x h := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    rw [hsL, hsR] at hs
    linarith only [hs, hsub_sum, hcb3_lb, hstar_exp]
  have hmul_sub : ((D - 3) - C_T.card) * Δ + C_T.card * Δ = (D - 3) * Δ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hCT_le4]
  have hUs_split : (∑ h ∈ Finset.Icc 4 D \ C_T, Us' h) + ∑ h ∈ C_T, Us' h = ∑ h ∈ Finset.Icc 4 D, Us' h := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCT_sub4]
  have hsum_4D_2x : 2 * (∑ h ∈ Finset.Icc 4 D, layerW F h) + 3 * g + 3 * r + 3 * s' + 2 * b_top.length + 2 ≤
      2 * ((D - 3) * Δ) + 2 * (∑ h ∈ Finset.Icc 4 D, Us' h) + w_star + 1 + U.card + matchingNum H_2 := by
    have hmul_gr : C_T.card * (g + 1) ≤ C_T.card * (g + r + 1) := Nat.mul_le_mul_left _ (by omega)
    have hUs_nn : 0 ≤ ∑ h ∈ C_T, Us' h := Nat.zero_le _
    linarith only [hsum_4D_part, hmul_sub, hUs_split, hhe_CT, hstar_CT, hmul_gr, hUs_nn]
  have hH2_nt : matchingNum H_2 + tauK H_2 1 ≤ H_2.edgeSet.ncard := matchingNum_add_tauK_one_le_edges H_2
  have hD3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    have h1 : 3 + (D - 3) = D := by omega
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [h1]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  have hΔ_def : Δ = w_star + r := rfl
  have h4W1' : 4 * layerW F 1 + 4 ≤ 4 * Δ + 4 * s' + 4 * b_top.length := by omega
  rw [hsum_3D_split, hUs_3D_split, hD3]
  refine div4_le_of_mul ?_
  linarith only [h4W1', hW2_tau, hW3_out, h2W3_blk, hsum_4D_2x, hH2_nt, hΔ_def]

private lemma sub3d_sum_3Dm1_2x {D w_star r ax s' t U_c nu : ℕ}
    {F : Finset (List ℕ × List ℕ)} {b_x : List ℕ} {C_T : Finset ℕ} {Us' : ℕ → ℕ}
    (hD : 4 ≤ D) (hax_pos : 1 ≤ ax) (hax_le : ax ≤ w_star) (hUs3 : Us' 3 = U_c)
    (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T, layerW F h ≤ (w_star + r) + Us' h)
    (hWh_in : ∀ h ∈ C_T, layerW F h ≤ ax + countGe b_x h - 1)
    (he_ub : ∀ h ∈ Finset.Icc 3 D, countGe b_x h ≤ r + Us' h + 2 * (w_star - ax + 1))
    (hstar_exp : 2 * (w_star - ax) + 3 * s' + 2 * r + 2 * t + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) ≤
      w_star + 1 + U_c + nu) :
    2 * (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + 2 * (w_star - ax) + 3 * s' + 2 * r + 2 * t ≤
      2 * ((D - 3) * (w_star + r)) + 2 * (∑ h ∈ Finset.Icc 3 (D - 1), Us' h) + w_star + 1 + nu := by
  set Δ := w_star + r
  set g := w_star - ax
  set C_T' := C_T.erase D
  have h3_in_CT' : 3 ∈ C_T' := Finset.mem_erase.mpr ⟨by omega, h3_in_CT⟩
  have hCT'_sub : C_T' ⊆ Finset.Icc 3 (D - 1) := fun h hh => by
    have h1 := hCT_sub (Finset.mem_of_mem_erase hh)
    have hne := Finset.ne_of_mem_erase hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, by have := (Finset.mem_Icc.mp h1).2; omega⟩
  have hCT'_le : C_T'.card ≤ D - 3 := by
    have := Finset.card_le_card hCT'_sub; rw [Nat.card_Icc] at this; omega
  have hmul_sub' : ((D - 3) - C_T'.card) * Δ + C_T'.card * Δ = (D - 3) * Δ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hCT'_le]
  have hUs_split' : (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h =
      ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCT'_sub]
  have hUs_CT'_ge : U_c ≤ ∑ h ∈ C_T', Us' h := by
    rw [← hUs3]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h3_in_CT'
  have hsum_3Dm1_part : ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤
      ((D - 3) - C_T'.card) * Δ + (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', layerW F h := by
    have hunion : (Finset.Icc 3 (D - 1) \ C_T') ∪ C_T' = Finset.Icc 3 (D - 1) := Finset.sdiff_union_of_subset hCT'_sub
    conv_lhs => rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
    have h1 : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤
        ((D - 3) - C_T'.card) * Δ + ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h := by
      have hle : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤ ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', (Δ + Us' h) :=
        Finset.sum_le_sum (fun h hh => by
          have hI : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).1,
            le_trans (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2 (by omega)⟩
          have hnotC : h ∉ C_T := fun hC => (Finset.mem_sdiff.mp hh).2 (Finset.mem_erase.mpr ⟨by
            have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2; omega, hC⟩)
          exact hWh_out h (Finset.mem_sdiff.mpr ⟨hI, hnotC⟩))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hCT'_sub, Nat.card_Icc] at hle
      have hc : D - 1 + 1 - 3 = D - 3 := by omega
      rwa [hc] at hle
    exact Nat.add_le_add_right h1 _
  have hhe_CT' : ∑ h ∈ C_T', layerW F h ≤ C_T'.card * Δ + (∑ h ∈ C_T', Us' h) + C_T'.card * (g + 1) := by
    have hpt : ∀ h ∈ C_T', layerW F h ≤ Δ + Us' h + (g + 1) := fun h hh => by
      have h1 := hWh_in h (Finset.mem_of_mem_erase hh)
      have h2 := he_ub h (hCT_sub (Finset.mem_of_mem_erase hh)); omega
    have hs := Finset.sum_le_sum hpt
    have hsR : ∑ h ∈ C_T', (Δ + Us' h + (g + 1)) = C_T'.card * Δ + (∑ h ∈ C_T', Us' h) + C_T'.card * (g + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          smul_eq_mul, smul_eq_mul]
    rwa [hsR] at hs
  have hstar_CT' : (∑ h ∈ C_T', layerW F h) + C_T'.card * (g + r + 1) + 2 * g + 3 * s' + 2 * r + 2 * t ≤
      C_T'.card * Δ + w_star + 1 + U_c + nu := by
    have hsub_sum : ∑ h ∈ C_T', countGe b_x h ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h :=
      Finset.sum_le_sum_of_subset (Finset.Subset.trans (Finset.erase_subset D C_T) hCT_sub)
    have hpt : ∀ h ∈ C_T', layerW F h + (g + r + 1) ≤ Δ + countGe b_x h := fun h hh => by
      have h1 := hWh_in h (Finset.mem_of_mem_erase hh); omega
    have hs := Finset.sum_le_sum hpt
    have hsL : ∑ h ∈ C_T', (layerW F h + (g + r + 1)) = (∑ h ∈ C_T', layerW F h) + C_T'.card * (g + r + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsR : ∑ h ∈ C_T', (Δ + countGe b_x h) = C_T'.card * Δ + ∑ h ∈ C_T', countGe b_x h := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    rw [hsL, hsR] at hs
    linarith only [hs, hsub_sum, hstar_exp]
  have hmul_gr : C_T'.card * (g + 1) ≤ C_T'.card * (g + r + 1) := Nat.mul_le_mul_left _ (by omega)
  linarith only [hsum_3Dm1_part, hmul_sub', hUs_split', hhe_CT', hstar_CT', hmul_gr, hUs_CT'_ge]

private lemma sub3d_final_arith {D w_star r g s' t U_c nu tau1 eH2 c2 W1 W2 WD S_W S_U : ℕ}
    (hW1 : W1 + 1 ≤ (w_star + r) + s' + t)
    (hW2_tau : W2 ≤ (w_star + r) + U_c + tau1)
    (hW2_max : W2 ≤ max (c2 + t - 1) ((w_star + r) + s'))
    (hWD_c2 : WD + 1 ≤ c2)
    (hWD_Δ : WD + 1 ≤ w_star + r)
    (hsum : 2 * S_W + 2 * g + 3 * s' + 2 * r + 2 * t ≤ 2 * ((D - 3) * (w_star + r)) + 2 * S_U + w_star + 1 + nu)
    (h3c2 : 3 * s' + 3 * c2 + 3 * nu ≤ w_star + 2 + 3 * r + 6 * U_c + 3 * eH2)
    (hcomb : 5 * s' + 4 * c2 + 3 * t ≤ w_star + 4 * r + 9 * U_c + 3 * eH2 + 9)
    (hnt : nu + tau1 ≤ eH2)
    (ht : 2 ≤ t) :
    W1 + W2 + (S_W + WD) ≤ 3 * (w_star + r) + (D - 3) * (w_star + r) + 2 * U_c + S_U + eH2 := by
  rcases le_max_iff.mp hW2_max with hW2_c2 | hW2_s
  · have hW2_c2' : W2 + 1 ≤ c2 + t := by omega
    refine div6_le_of_mul ?_
    linarith only [hW1, hW2_c2', hW2_tau, hsum, hWD_c2, hWD_Δ, hcomb, hnt]
  · refine div6_le_of_mul ?_
    linarith only [hW1, hW2_s, hsum, hWD_c2, h3c2]

private lemma sub3d_WD_le_c2 {D d x₀ x_star w_star : ℕ} (hD : 4 ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1)
    (hax_le : (n.drop x_star).length ≤ w_star)
    (hx_max : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ w_star → y ≤ x_star)
    (hnot_WD : ¬ (layerW (shiftFam n m d S 0) D ≤ max (max b_top.length (countGe a_top 3))
      (if countGe (m.drop (d - x_star)) D = 0 then 0 else (n.drop x_star).length + countGe (m.drop (d - x_star)) D - 1))) :
    layerW (shiftFam n m d S 0) D ≤ countGe a_top 2 - 1 := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hb_val := (hF_val _ hmem).2
  rcases shiftFam_layerW_h_cases hn hm hS hx₀S ha_eq hb_eq hb_val hb2 hcb2 (by omega : 3 ≤ D) with h1 | h2 | h3
  · exfalso
    have hcD1 : countGe a_top D + b_top.length - 1 = b_top.length := by omega
    have hcDm1 : countGe a_top (D - 1) ≤ countGe a_top 3 := ns_countGe_antitone a_top (by omega)
    rw [hcD1] at h1
    exact hnot_WD (le_trans h1 (le_trans (max_le_max le_rfl hcDm1) (le_max_left ..)))
  · exfalso
    rcases h2 with ⟨x, hxS, hlt, hmem_x', hcb_pos, hWle⟩
    have ⟨_, hcbx_pos, hEq⟩ := u1_le_xstar_sum_eq hn hm hS hx_S hxS hmem_x hmem_x' hax_le hx_max hlt hcb_pos
    have hne0 : countGe (m.drop (d - x_star)) D ≠ 0 := by omega
    refine hnot_WD (le_trans ?_ (le_max_right ..))
    rw [if_neg hne0]; omega
  · rcases h3 with ⟨x, hxS, u, v, hlt, hmem_x', hu2, hv3, _, hca_pos, _, hWle⟩
    have hant := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x hxS) hlt ha_eq hb_eq hb_val hb2 hcb2
      (isValidSeq_length_pos (hF_val _ hmem_x').1)
    have hcb_le := hant.2.1 v hv3
    have hca_x : countGe (n.drop x) u = countGe n u - x := ns_countGe_drop_antitone hn.2.2 x u
    have hca_t : countGe a_top u = countGe n u - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ u
    have hca_u2 : countGe a_top u ≤ countGe a_top 2 := ns_countGe_antitone a_top hu2
    omega

/-- **Subgoal 3d (`gap3_leaf2_sub3d`)**:
Closes Case B when `3 ∈ C_T`, `hWh_out` holds, `W_2 ≤ Δ + |U| + tau1`, and `¬ hWD_char`
(so `W_D` is achieved by `(u = 2, v = D - 1)` giving `W_D ≤ countGe a_top 2 - 1`). -/
theorem gap3_leaf2_sub3d
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) {x₀ x_star : ℕ} (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hbx_len : (n.drop x_star).length + (m.drop (d - x_star)).length = a_top.length + b_top.length)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hbx_leD : ∀ i : Fin (m.drop (d - x_star)).length, (m.drop (d - x_star))[i] ≤ D)
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card < (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T,
      layerW (shiftFam n m d S 0) h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0))
    (hWh_in : ∀ h ∈ C_T, layerW (shiftFam n m d S 0) h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1)
    (hW2_tau : layerW (shiftFam n m d S 0) 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) <
      (n.drop x_star).length - 1)
    (hnot_WD : ¬ (layerW (shiftFam n m d S 0) D ≤ max (max b_top.length (countGe a_top 3))
      (if countGe (m.drop (d - x_star)) D = 0 then 0 else (n.drop x_star).length + countGe (m.drop (d - x_star)) D - 1))) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set U := Us 3
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set H_2 := deleteVertsEdges H U
  set a_x := n.drop x_star
  set b_x := m.drop (d - x_star)
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1
  have hb_val := (hF_val _ hmem).2
  have hax_val := (hF_val _ hmem_x).1
  have hbx_val := (hF_val _ hmem_x).2
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg_3D 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
    rw [if_pos (by omega : 3 ≤ D - 1)] at h1; exact h1
  have hWD_le_c2 : layerW F D ≤ countGe a_top 2 - 1 :=
    sub3d_WD_le_c2 hD hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcaD1 hcb2 hax_le hx_max hnot_WD
  have hc2_pos : 1 ≤ countGe a_top 2 := by
    omega
  have hs_gt : Δ + 1 ≤ a_top.length := by
    have h1 := hCT_gt 3 h3_in_CT
    have h2 := ns_countGe_antitone b_x (show 2 ≤ 3 by decide)
    omega
  set s' := a_top.length - Δ
  have hs'_pos : 1 ≤ s' := by omega
  have hs_eq : a_top.length = Δ + s' := by omega
  set g := w_star - a_x.length
  have hax_g : a_x.length + g = w_star := Nat.add_sub_of_le hax_le
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  have hLF_eq : targetLFam F = layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell]
    have hsp1 : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by ext x; simp; omega
    have hsp2 : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by ext x; simp; omega
    rw [hsp1, Finset.sum_insert (by simp), hsp2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    omega
  let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
  suffices hmain : layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) ≤
      D * Δ + 2 * U.card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) + H_2.edgeSet.ncard by
    linarith only [hLF_eq, hmain, hUs_e, hG_lb, hWtop]
  -- Extract `hstar_exp`, `he_ub`, `hsum_3Dm1_2x`:
  obtain ⟨hstar_bx, he_ub⟩ := u1_caseB_bx_star_and_he_ub hD hK hUs_deg_3D
    hax_val hbx_val hbx_leD (hG _ hmem_x) hax_le hcaseB
  change 2 * b_x.length + countGe b_x 2 + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) +
      (a_x.length - 1 - (r + U.card + matchingNum H_2)) ≤ 2 * w_star + 1 at hstar_bx
  change ∀ h ∈ Finset.Icc 3 D,
      countGe b_x h ≤ r + Us' h + 2 * (w_star - a_x.length + 1) at he_ub
  have hstar_exp : 2 * g + 3 * s' + 2 * r + 2 * b_top.length + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) ≤
      w_star + 1 + U.card + matchingNum H_2 := by
    have hcbx2_eq : countGe b_x 2 = g + r + s' + 1 := by omega
    have hdel_eq : a_x.length - 1 - (r + U.card + matchingNum H_2) + (r + U.card + matchingNum H_2) =
        a_x.length - 1 := Nat.sub_add_cancel (by omega)
    omega
  have hUs_eq_3Dm1 : ∑ h ∈ Finset.Icc 3 (D - 1), Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card :=
    Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  have hsum_3Dm1_2x := sub3d_sum_3Dm1_2x hD (isValidSeq_length_pos hax_val) hax_le (if_pos (by omega) : Us' 3 = U.card)
    hCT_sub h3_in_CT hWh_out hWh_in he_ub hstar_exp
  rw [hUs_eq_3Dm1] at hsum_3Dm1_2x
  -- Core inequalities: `leaf2_three_s_add_c2_le` + `a_top_deg2_blocking_c2_c3`!
  have h3c2 := leaf2_three_s_add_c2_le (K_star := K_star) (X := X) (U := U) ha_val hb_val
    (le_of_eq hb2.symm) (hG _ hmem)
  change 3 * (a_top.length + countGe a_top 2) + 3 * matchingNum H_2 ≤
    2 * K_star.card + 6 * (r + U.card) + 3 * H_2.edgeSet.ncard at h3c2
  have hΔ_def : Δ = w_star + r := rfl
  have h3c2' : 3 * s' + 3 * countGe a_top 2 + 3 * matchingNum H_2 ≤
      w_star + 2 + 3 * r + 6 * U.card + 3 * H_2.edgeSet.ncard := by
    linarith only [h3c2, hs_eq, hK_card, hΔ_def]
  have hblk_c2 := (a_top_deg2_blocking_c2_c3 hH2_deg2 ha_val hb_val hbt_ge2 hs_gt (hG _ hmem)).1
  change 2 * a_top.length + countGe a_top 2 + 3 * b_top.length ≤
    K_star.card + 3 * r + 3 * U.card + 3 * matchingNum H_2 + 6 at hblk_c2
  have hcomb_c2 : 5 * s' + 4 * countGe a_top 2 + 3 * b_top.length ≤
      w_star + 4 * r + 9 * U.card + 3 * H_2.edgeSet.ncard + 9 := by
    linarith only [h3c2', hblk_c2, hs_eq, hK_card, hΔ_def]
  have hH2_nt : matchingNum H_2 + tauK H_2 1 ≤ H_2.edgeSet.ncard := matchingNum_add_tauK_one_le_edges H_2
  have hsum_3D_split : ∑ h ∈ Finset.Icc 3 D, layerW F h = (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega), add_comm]
  have hD3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    have h1 : 3 + (D - 3) = D := by omega
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [h1]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  have hWD_c2' : layerW F D + 1 ≤ countGe a_top 2 := by
    have := Nat.sub_add_cancel hc2_pos; linarith only [hWD_le_c2, this]
  have hWD_Δ' : layerW F D + 1 ≤ w_star + r := by linarith only [hWD_c2', hc2_le_Δ, hΔ_def]
  have hW1' : layerW F 1 + 1 ≤ (w_star + r) + s' + b_top.length := by
    have h1 : 1 ≤ a_top.length + b_top.length := by linarith only [hbt_ge2]
    have h2 := Nat.sub_add_cancel h1
    linarith only [hW1_eq, h2, hs_eq, hΔ_def]
  have hW2_max' : layerW F 2 ≤ max (countGe a_top 2 + b_top.length - 1) ((w_star + r) + s') := by
    rw [← hs_eq]; exact hW2_max
  have hW2_tau' : layerW F 2 ≤ (w_star + r) + U.card + tauK H_2 1 := hW2_tau
  rw [hsum_3D_split, hD3]
  exact sub3d_final_arith (D := D) (w_star := w_star) (r := r) (g := g) (s' := s') (t := b_top.length)
    (U_c := U.card) (nu := matchingNum H_2) (tau1 := tauK H_2 1) (eH2 := H_2.edgeSet.ncard)
    (c2 := countGe a_top 2) (W1 := layerW F 1) (W2 := layerW F 2) (WD := layerW F D)
    (S_W := ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) (S_U := ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card)
    hW1' hW2_tau' hW2_max' hWD_c2' hWD_Δ' hsum_3Dm1_2x h3c2' hcomb_c2 hH2_nt hbt_ge2

end Erdos561
