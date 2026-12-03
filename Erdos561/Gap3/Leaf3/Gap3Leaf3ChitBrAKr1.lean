module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrAGraph

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Splitting `K₀ ∈ Ks` into `Y' ⊆ K₀` of size `2 * (t_need - 1) + 1` (Blue) and `Z' = K₀ \ Y'`
of size `2 * (W_red - (t_need - 1))` (Red) forces a copy of `starForestL a_top` in
`R := E_G(Z', K₀) ∪ H`. -/
lemma kr1_split_K0_red_copy {N D : ℕ} {G : SimpleGraph (Fin N)}
    {a_top b_top : List ℕ} (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    {Ks : List (Finset (Fin N))} (_hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    {K₀ : Finset (Fin N)} (hK₀_mem : K₀ ∈ Ks)
    {W_out t_need : ℕ}
    (hW_out : W_out = ∑ K ∈ Ks.toFinset.erase K₀, K.card / 2)
    (htneed_eq : t_need = b_top.length - (W_out + X.card))
    (htneed_pos : 1 ≤ t_need) (htneed_lt : t_need ≤ K₀.card / 2 - 1) :
    ∃ Z' : Finset (Fin N), Z' ⊆ K₀ ∧ Z'.card = 2 * (K₀.card / 2 - (t_need - 1)) ∧
      ∃ R : SimpleGraph (Fin N),
        (∀ x y, R.Adj x y →
          (x ∈ K₀ ∧ y ∈ K₀ ∧ (x ∈ Z' ∨ y ∈ Z')) ∨
          (deleteVertsEdges (delIntEdgesList G Ks) X).Adj x y) ∧
        Nonempty ((starForestL a_top).Copy R) := by
  have hK₀_odd := oddDegDComp_card_eq (hcomp K₀ hK₀_mem)
  have hY_le : 2 * (t_need - 1) + 1 ≤ K₀.card := by omega
  obtain ⟨Y', hY'K, hY'card⟩ := Finset.exists_subset_card_eq hY_le
  set Z' := K₀ \ Y'
  have hZ'sub : Z' ⊆ K₀ := Finset.sdiff_subset
  have hZ'card : Z'.card = 2 * (K₀.card / 2 - (t_need - 1)) := by
    rw [Finset.card_sdiff_of_subset hY'K, hY'card]; omega
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((x ∈ K₀ ∧ y ∈ K₀ ∧ (x ∈ Z' ∨ y ∈ Z')) ∨ H.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨hx, hy, hZ⟩ | hH
        · exact Or.inl ⟨hy, hx, hZ.symm⟩
        · exact Or.inr hH.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr_ab R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · exact ⟨Z', hZ'sub, hZ'card, R, fun _ _ h => h.2, ⟨cA⟩⟩
  · exfalso
    set K_out := Ks.toFinset.erase K₀
    have hY'_not : Y' ∉ K_out := by
      intro hmem
      have hK_in : Y' ∈ Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hmem)
      have hne : Y' ≠ K₀ := (Finset.mem_erase.mp hmem).1
      have hd : Disjoint Y' K₀ := hdisj.forall hK_in hK₀_mem hne
      have hYne : Y'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hYne
      exact Finset.disjoint_left.mp hd hv (hY'K hv)
    have hB_cov : ∀ x y, (G \ R).Adj x y →
        (∃ K ∈ insert Y' K_out, x ∈ K ∧ y ∈ K) ∨
        x ∈ X ∨ y ∈ X ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
        (⊥ : SimpleGraph (Fin N)).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
      by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
      · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
        by_cases hEq : K = K₀
        · subst hEq
          have hxY : x ∈ Y' := by
            by_contra hxnot
            exact hnotR ⟨hGxy, Or.inl ⟨hxK, hyK, Or.inl (Finset.mem_sdiff.mpr ⟨hxK, hxnot⟩)⟩⟩
          have hyY : y ∈ Y' := by
            by_contra hynot
            exact hnotR ⟨hGxy, Or.inl ⟨hxK, hyK, Or.inr (Finset.mem_sdiff.mpr ⟨hyK, hynot⟩)⟩⟩
          exact Or.inl ⟨Y', Finset.mem_insert_self Y' K_out, hxY, hyY⟩
        · exact Or.inl ⟨K, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩), hxK, hyK⟩
      · have hGrem : (delIntEdgesList G Ks).Adj x y :=
          (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
        by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
        by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
        exact absurd ⟨hGxy, Or.inr ⟨hGrem, hxX, hyX⟩⟩ hnotR
    have hle := blue_starForest_le_starCover (Ks₂ := insert Y' K_out) (X := X) (U₂ := ∅) (H₂ := ⊥)
      hb_v hB_cov cB
    rw [Finset.sum_insert hY'_not, hY'card] at hle
    simp only [Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
    have hdiv : (2 * (t_need - 1) + 1) / 2 = t_need - 1 := by omega
    rw [hdiv, ← hW_out] at hle
    omega

/-- From `cA : (starForestL a_top).Copy R` where `R ⊆ E(Z', K₀) ∪ H`, for any `h ≥ 2` and any
vertex set `U_h` with `∀ v, (deleteVertsEdges H U_h).degree v ≤ h - 1`,
`countGe a_top h ≤ Z'.card + U_h.card`. -/
lemma kr1_countGe_le_Z_add_Uh {N : ℕ} {H R : SimpleGraph (Fin N)}
    {K₀ Z' U_h : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (hdeg_h : ∀ v : Fin N, (deleteVertsEdges H U_h).degree v ≤ h - 1)
    (hR_cov : ∀ x y, R.Adj x y → (x ∈ K₀ ∧ y ∈ K₀ ∧ (x ∈ Z' ∨ y ∈ Z')) ∨ H.Adj x y)
    {a_top : List ℕ} (cA : (starForestL a_top).Copy R) :
    countGe a_top h ≤ Z'.card + U_h.card := by
  set I_h := Finset.univ.filter (fun i : Fin a_top.length => h ≤ a_top[i])
  have htouch : ∀ i ∈ I_h, ∃ j : Fin (a_top[i] + 1), cA ⟨i, j⟩ ∈ Z' ∪ U_h := fun i hi => by
    by_contra hnot; push Not at hnot
    have hai : h ≤ a_top[i] := (Finset.mem_filter.mp hi).2
    have hsub : (Finset.univ : Finset (Fin a_top[i])).image (fun l => cA ⟨i, l.succ⟩) ⊆
        (deleteVertsEdges H U_h).neighborFinset (cA ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      have hadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := cA.toHom.map_rel (by
        simp only [starForestL, starForest_adj]
        exact ⟨fun h0 => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h0).2); simp at this,
          trivial, Or.inl rfl⟩)
      have h0_not := hnot 0
      have hl_not := hnot l.succ
      rw [Finset.mem_union, not_or] at h0_not hl_not
      rcases hR_cov _ _ hadj with ⟨_, _, hz | hz⟩ | hH
      · exact absurd hz h0_not.1
      · exact absurd hz hl_not.1
      · exact (mem_neighborFinset ..).mpr ⟨hH, h0_not.2, hl_not.2⟩
    have hinj : Function.Injective (fun l : Fin a_top[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ heq => by
      have h2 := eq_of_heq (Sigma.mk.inj (cA.injective heq)).2
      exact Fin.ext (by have := congrArg Fin.val h2; simp at this; exact this)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        (deleteVertsEdges H U_h).card_neighborFinset_eq_degree] at hc
    have := hdeg_h (cA ⟨i, 0⟩); omega
  have hle_touch : I_h.card ≤ (Z' ∪ U_h).card := by
    choose fj hfj using fun i : {i // i ∈ I_h} => htouch i.1 i.2
    have hginj : Function.Injective (fun i : {i // i ∈ I_h} => cA ⟨i.1, fj i⟩) := fun _ _ heq =>
      Subtype.ext (congrArg Sigma.fst (cA.injective heq))
    calc I_h.card = Fintype.card {i // i ∈ I_h} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image (fun i : {i // i ∈ I_h} => cA ⟨i.1, fj i⟩)).card := by
          rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ (Z' ∪ U_h).card := Finset.card_le_card fun _ hu => by
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfj i
  rw [countGe_eq_card_fin]
  exact le_trans hle_touch (Finset.card_union_le Z' U_h)

/-- From `cA : (starForestL a_top).Copy R` where `R ⊆ E(Z', K₀) ∪ H` and `Δ(deleteVertsEdges H U_B) ≤ 1`,
for any `A_set ⊆ Icc 2 D`:
`∑ h ∈ A_set, countGe a_top h ≤ A_set.card * Z'.card + (H.edgeSet.ncard - (deleteVertsEdges H U_B).edgeSet.ncard)`. -/
lemma kr1_EA_le_Z_add_EUB {N D : ℕ} {H R : SimpleGraph (Fin N)}
    {K₀ Z' U_B : Finset (Fin N)}
    (hH₂_deg : ∀ v : Fin N, (deleteVertsEdges H U_B).degree v ≤ 1)
    (hR_cov : ∀ x y, R.Adj x y → (x ∈ K₀ ∧ y ∈ K₀ ∧ (x ∈ Z' ∨ y ∈ Z')) ∨ H.Adj x y)
    {a_top : List ℕ} (cA : (starForestL a_top).Copy R)
    {A_set : Finset ℕ} (hA_sub : A_set ⊆ Finset.Icc 2 D) (hA_ne : A_set.Nonempty) :
    ∑ h ∈ A_set, countGe a_top h ≤
      A_set.card * Z'.card + (H.edgeSet.ncard - (deleteVertsEdges H U_B).edgeSet.ncard) := by
  set H₂ := deleteVertsEdges H U_B
  have hA_ge1 : 1 ≤ A_set.card := Finset.card_pos.mpr hA_ne
  -- Rewrite `∑ h ∈ A_set, countGe a_top h` as a sum over stars `i : Fin a_top.length`:
  have hsum_swap : ∑ h ∈ A_set, countGe a_top h =
      ∑ i : Fin a_top.length, (A_set.filter (fun h => h ≤ a_top[i])).card := by
    simp_rw [countGe_eq_card_fin, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hsum_swap]
  set I_in := Finset.univ.filter (fun i : Fin a_top.length => cA ⟨i, 0⟩ ∈ Z')
  set I_out := Finset.univ.filter (fun i : Fin a_top.length => cA ⟨i, 0⟩ ∉ Z')
  have hsplit : ∑ i : Fin a_top.length, (A_set.filter (fun h => h ≤ a_top[i])).card =
      (∑ i ∈ I_in, (A_set.filter (fun h => h ≤ a_top[i])).card) +
      (∑ i ∈ I_out, (A_set.filter (fun h => h ≤ a_top[i])).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin a_top.length => cA ⟨i, 0⟩ ∈ Z')]
  rw [hsplit]
  -- Stars with center in `Z'` contribute `≤ A_set.card` each:
  have hin_ub : ∑ i ∈ I_in, (A_set.filter (fun h => h ≤ a_top[i])).card ≤ A_set.card * I_in.card := by
    calc ∑ i ∈ I_in, (A_set.filter (fun h => h ≤ a_top[i])).card
        ≤ ∑ _i ∈ I_in, A_set.card := Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset ..)
      _ = A_set.card * I_in.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- For stars with center outside `Z'`, count leaves in `Z'` and edges in `H \ H₂`:
  let L_Z (i : Fin a_top.length) : Finset (Fin N) :=
    (Finset.univ.image (fun l : Fin a_top[i] => cA ⟨i, l.succ⟩)).filter (· ∈ Z')
  let E_H_i (i : Fin a_top.length) : Finset (Sym2 (Fin N)) :=
    ((Finset.univ : Finset (Fin a_top[i])).filter (fun l =>
      cA ⟨i, l.succ⟩ ∉ Z' ∧ (cA ⟨i, 0⟩ ∈ U_B ∨ cA ⟨i, l.succ⟩ ∈ U_B))).image
      (fun l => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))
  have hout_per : ∀ i ∈ I_out,
      (A_set.filter (fun h => h ≤ a_top[i])).card ≤ (L_Z i).card + (E_H_i i).card := by
    intro i hi
    have h0_notZ : cA ⟨i, 0⟩ ∉ Z' := (Finset.mem_filter.mp hi).2
    by_cases ha2 : a_top[i] ≤ 1
    · have hemp : A_set.filter (fun h => h ≤ a_top[i]) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro h hh; have := (Finset.mem_Icc.mp (hA_sub hh)).1; omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · push Not at ha2
      have hcard_le : (A_set.filter (fun h => h ≤ a_top[i])).card ≤ a_top[i] - 1 := by
        have hsub : A_set.filter (fun h => h ≤ a_top[i]) ⊆ Finset.Icc 2 a_top[i] := fun h hh => by
          have hf := Finset.mem_filter.mp hh
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_sub hf.1)).1, hf.2⟩
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      -- Partition `Fin a_top[i]` into leaves in `Z'`, leaves not in `Z'` touching `U_B`, and leaves in `H₂`:
      let S_Z := (Finset.univ : Finset (Fin a_top[i])).filter (fun l => cA ⟨i, l.succ⟩ ∈ Z')
      let S_UB := (Finset.univ : Finset (Fin a_top[i])).filter (fun l =>
        cA ⟨i, l.succ⟩ ∉ Z' ∧ (cA ⟨i, 0⟩ ∈ U_B ∨ cA ⟨i, l.succ⟩ ∈ U_B))
      let S_H2 := (Finset.univ : Finset (Fin a_top[i])).filter (fun l =>
        cA ⟨i, l.succ⟩ ∉ Z' ∧ ¬ (cA ⟨i, 0⟩ ∈ U_B ∨ cA ⟨i, l.succ⟩ ∈ U_B))
      have hpart : a_top[i] ≤ S_Z.card + S_UB.card + S_H2.card := by
        have hsub : (Finset.univ : Finset (Fin a_top[i])) ⊆ S_Z ∪ (S_UB ∪ S_H2) := fun l _ => by
          simp only [S_Z, S_UB, S_H2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : cA ⟨i, l.succ⟩ ∈ Z'
          · exact Or.inl h1
          · by_cases h2 : cA ⟨i, 0⟩ ∈ U_B ∨ cA ⟨i, l.succ⟩ ∈ U_B
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at h1
        have h2 := Finset.card_union_le S_Z (S_UB ∪ S_H2)
        have h3 := Finset.card_union_le S_UB S_H2
        omega
      have hinj_l : Function.Injective (fun l : Fin a_top[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ heq => by
        have h2 := eq_of_heq (Sigma.mk.inj (cA.injective heq)).2
        exact Fin.ext (by have := congrArg Fin.val h2; simp at this; exact this)
      have hSZ_eq : S_Z.card = (L_Z i).card := by
        have h1 : L_Z i = S_Z.image (fun l => cA ⟨i, l.succ⟩) := by
          ext v; simp only [L_Z, S_Z, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨l, rfl⟩, hv⟩; exact ⟨l, hv, rfl⟩
          · rintro ⟨l, hv, rfl⟩; exact ⟨⟨l, rfl⟩, hv⟩
        rw [h1, Finset.card_image_of_injective _ hinj_l]
      have hSUB_eq : S_UB.card = (E_H_i i).card := by
        have hinj_e : Function.Injective (fun l : Fin a_top[i] => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩)) :=
          fun l₁ l₂ heq => by
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hinj_l h2
            · exfalso; have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (cA.injective h1)).2); simp at h2
        exact (Finset.card_image_of_injective S_UB hinj_e).symm
      have hSH2_le : S_H2.card ≤ 1 := by
        have hsub : S_H2.image (fun l => cA ⟨i, l.succ⟩) ⊆ H₂.neighborFinset (cA ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
          have hlf := (Finset.mem_filter.mp hl).2
          have hadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := cA.toHom.map_rel (by
            simp only [starForestL, starForest_adj]
            exact ⟨fun h0 => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h0).2); simp at this,
              trivial, Or.inl rfl⟩)
          rcases hR_cov _ _ hadj with ⟨_, _, hz | hz⟩ | hH
          · exact absurd hz h0_notZ
          · exact absurd hz hlf.1
          · rw [not_or] at hlf
            exact (mem_neighborFinset ..).mpr ⟨hH, hlf.2.1, hlf.2.2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj_l, H₂.card_neighborFinset_eq_degree] at hc
        exact le_trans hc (hH₂_deg _)
      omega
  -- `I_in`'s centers and `L_Z i` (`i ∈ I_out`) are pairwise disjoint subsets of `Z'`:
  have hZ_sum : I_in.card + ∑ i ∈ I_out, (L_Z i).card ≤ Z'.card := by
    have hdisj_L : (I_out : Set (Fin a_top.length)).PairwiseDisjoint L_Z := fun i₁ _ i₂ _ hne => by
      change Disjoint (L_Z i₁) (L_Z i₂)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cA.injective heq)).symm
    have hdisj_in_L : Disjoint (I_in.image (fun i => cA ⟨i, 0⟩)) (I_out.biUnion L_Z) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_biUnion.mp hv2 with ⟨i₂, hi₂, hv2'⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv2').1 with ⟨l₂, _, heq⟩
      have h0 : i₁ = i₂ := (congrArg Sigma.fst (cA.injective heq)).symm
      subst h0
      exact (Finset.mem_filter.mp hi₂).2 (Finset.mem_filter.mp hi₁).2
    have hsub_Z : I_in.image (fun i => cA ⟨i, 0⟩) ∪ I_out.biUnion L_Z ⊆ Z' := by
      refine Finset.union_subset ?_ ?_
      · intro v hv; rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
      · intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩; exact (Finset.mem_filter.mp hvi).2
    have hcen_inj : Function.Injective (fun i : Fin a_top.length => cA ⟨i, 0⟩) := fun i₁ i₂ heq =>
      congrArg Sigma.fst (cA.injective heq)
    have hc := Finset.card_le_card hsub_Z
    rw [Finset.card_union_of_disjoint hdisj_in_L, Finset.card_image_of_injective _ hcen_inj,
        Finset.card_biUnion hdisj_L] at hc
    exact hc
  -- `E_H_i i` (`i ∈ I_out`) are pairwise disjoint subsets of `H.edgeFinset \ H₂.edgeFinset`:
  have hE_sum : ∑ i ∈ I_out, (E_H_i i).card ≤ H.edgeSet.ncard - H₂.edgeSet.ncard := by
    have hdisj_E : (I_out : Set (Fin a_top.length)).PairwiseDisjoint E_H_i := fun i₁ _ i₂ _ hne => by
      change Disjoint (E_H_i i₁) (E_H_i i₂)
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨l₂, _, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne (congrArg Sigma.fst (cA.injective h1)).symm
      · exact hne (congrArg Sigma.fst (cA.injective h1)).symm
    have hsub_E : I_out.biUnion E_H_i ⊆ H.edgeFinset \ H₂.edgeFinset := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, hi, hei⟩
      rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
      have h0_notZ : cA ⟨i, 0⟩ ∉ Z' := (Finset.mem_filter.mp hi).2
      have hlf := (Finset.mem_filter.mp hl).2
      have hadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := cA.toHom.map_rel (by
        simp only [starForestL, starForest_adj]
        exact ⟨fun h0 => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h0).2); simp at this,
          trivial, Or.inl rfl⟩)
      have hH_adj : H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := by
        rcases hR_cov _ _ hadj with ⟨_, _, hz | hz⟩ | hH
        · exact absurd hz h0_notZ
        · exact absurd hz hlf.1
        · exact hH
      refine Finset.mem_sdiff.mpr ⟨H.mem_edgeFinset.mpr hH_adj, ?_⟩
      intro hmem2
      have hH2_adj := H₂.mem_edgeFinset.mp hmem2
      rcases hlf.2 with h0U | hlU
      · exact hH2_adj.2.1 h0U
      · exact hH2_adj.2.2 hlU
    have hsub_H : H₂.edgeFinset ⊆ H.edgeFinset := fun e he =>
      H.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono (deleteVertsEdges_le H U_B) (H₂.mem_edgeFinset.mp he))
    have hc := Finset.card_le_card hsub_E
    rw [Finset.card_biUnion hdisj_E, Finset.card_sdiff_of_subset hsub_H] at hc
    have hH_nc : H.edgeSet.ncard = H.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    have hH2_nc : H₂.edgeSet.ncard = H₂.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    omega
  have hout_tot : ∑ i ∈ I_out, (A_set.filter (fun h => h ≤ a_top[i])).card ≤
      (∑ i ∈ I_out, (L_Z i).card) + ∑ i ∈ I_out, (E_H_i i).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hout_per
  have hmul : A_set.card * I_in.card + ∑ i ∈ I_out, (L_Z i).card ≤ A_set.card * Z'.card := by
    have h1 : 1 * ∑ i ∈ I_out, (L_Z i).card ≤ A_set.card * ∑ i ∈ I_out, (L_Z i).card :=
      Nat.mul_le_mul_right _ hA_ge1
    have h2 : A_set.card * (I_in.card + ∑ i ∈ I_out, (L_Z i).card) ≤ A_set.card * Z'.card :=
      Nat.mul_le_mul_left A_set.card hZ_sum
    rw [Nat.mul_add] at h2; omega
  omega

/-- Split the unique component into a blue set of size `2 * (t_need - 1) + 1` and its red complement. -/
lemma chit_brA_kr1_big_close {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)}
    {a_top b_top : List ℕ} (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_B : Finset (Fin N)}
    {W e_const w_tot Δ S_Us E_err W_red W_out t_need k₁ k₂ eHR : ℕ}
    (hW2 : 2 ≤ W) (hW_ec : 2 * W - 1 + E_err ≤ e_const)
    (hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W)
    (hG_lb : D * Δ + e_const + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hW1_eq : layerW F 1 = a_top.length + b_top.length - 1)
    {C : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D) (hCne : C.Nonempty)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ C, layerW F h ≤ countGe a_top h + b_top.length - 1)
    {K_red : Finset (Finset (Fin N))} (hKred_sub : K_red ⊆ Ks.toFinset) (hKr1 : K_red.card = 1)
    (hWred_eq : W_red = ∑ K ∈ K_red, K.card / 2)
    (hW_split : W_out + W_red = w_tot)
    (hw_tot_eq : w_tot = ∑ K ∈ Ks.toFinset, K.card / 2)
    (htneed_eq : t_need = b_top.length - (W_out + X.card))
    (htneed_pos : 1 ≤ t_need) (htneed_lt_Wred : t_need ≤ W_red - 1)
    (hk₂_eq : k₂ = U_B.card) (hk_eq : k₁ + k₂ = t_need - 1) (hk_le_Wred : k₁ + k₂ ≤ W_red)
    (hUB_e : 2 * U_B.card + S_Us + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hH₂_deg : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).degree v ≤ 1)
    (hU₁_e : eHR + k₁ = (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard)
    (hbd1' : 2 * a_top.length + (∑ h ∈ Finset.Icc 2 D \ C, countGe a_top h) + C.card ≤
      2 * W_red + 1 + 2 * eHR)
    (hsum_exact : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
      a_top.length + (∑ h ∈ Finset.Icc 2 D \ C, countGe a_top h) + (D - C.card) * (b_top.length - 1) +
        C.card * Δ + (S_Us + E_err))
    (heH_use : 2 * k₂ + k₁ + S_Us + eHR ≤ (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hD_C_t : (D - C.card) * (b_top.length - 1) + (D - C.card) * (W_red - (k₁ + k₂)) = (D - C.card) * Δ)
    (hD_C_Δ : (D - C.card) * Δ + C.card * Δ = D * Δ)
    (hS_Us_split : S_Us = 0 ∨
      ∃ (Us_c : ℕ → Finset (Fin N)) (S_C : ℕ),
        (∀ h ∈ Finset.Icc 2 D, ∀ v,
          (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us_c h)).degree v ≤ h - 1) ∧
        ∑ h ∈ C, layerW F h ≤ C.card * Δ + (S_C + E_err) ∧
        S_C ≤ S_Us ∧
        (∑ h ∈ Finset.Icc 2 D \ C, (Us_c h).card) + S_C ≤ U_B.card + S_Us) :
    targetLFam F ≤ G.edgeSet.ncard := by
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U_B
  set A_set := Finset.Icc 2 D \ C
  set E_A := ∑ h ∈ A_set, countGe a_top h
  set r := D - C.card
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hCne
  have hC_sub2 : C ⊆ Finset.Icc 2 D := fun h hh => by
    have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hC_card_le : C.card ≤ D - 2 := by
    have h1 := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at h1; omega
  have hr2 : 2 ≤ r := by dsimp only [r]; omega
  have hcard_A : A_set.card = r - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hC_sub2
    rw [Nat.card_Icc] at h1; dsimp only [A_set, r] at h1 ⊢; omega
  obtain ⟨K₀, hK₀_eq⟩ := Finset.card_eq_one.mp hKr1
  have hK₀_tf : K₀ ∈ Ks.toFinset := hKred_sub (hK₀_eq ▸ Finset.mem_singleton_self K₀)
  have hK₀_mem : K₀ ∈ Ks := List.mem_toFinset.mp hK₀_tf
  have hWred_K₀ : W_red = K₀.card / 2 := by rw [hWred_eq, hK₀_eq, Finset.sum_singleton]
  have hWout_K₀ : W_out = ∑ K ∈ Ks.toFinset.erase K₀, K.card / 2 := by
    have her := Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) hK₀_tf
    omega
  obtain ⟨Z', _, hZ'card, R_z, hRz_cov, ⟨cA_z⟩⟩ :=
    kr1_split_K0_red_copy hb_v hArr_ab hnd hdisj hcomp hK₀_mem hWout_K₀ htneed_eq htneed_pos
      (by rw [← hWred_K₀]; exact htneed_lt_Wred)
  have hZ'_eq : Z'.card = 2 * (W_red - (k₁ + k₂)) := by rw [hZ'card, hWred_K₀, hk_eq]
  have hWE1 : W + E_err + 1 ≤ e_const := by omega
  have hA_sub2D : A_set ⊆ Finset.Icc 2 D := Finset.sdiff_subset
  have hA_ne : A_set.Nonempty := Finset.card_pos.mp (by omega)
  have hr_id : 2 * W_red + 2 * (r - 1) * (W_red - (k₁ + k₂)) =
      2 * r * (W_red - (k₁ + k₂)) + 2 * (k₁ + k₂) := by
    have hr1 : 1 ≤ r := by omega
    zify [hk_le_Wred, hr1]; ring
  rcases hS_Us_split with hS0 | ⟨Us_c, S_C, hUc_deg, hC_tot_SC, hSC_le, hSA_SC⟩
  · have hEA_ub := kr1_EA_le_Z_add_EUB hH₂_deg hRz_cov cA_z hA_sub2D hA_ne
    change E_A ≤ A_set.card * Z'.card + (H.edgeSet.ncard - H₂.edgeSet.ncard) at hEA_ub
    rw [hcard_A, hZ'_eq] at hEA_ub
    have hH_split : H.edgeSet.ncard = (H.edgeSet.ncard - H₂.edgeSet.ncard) + k₁ + eHR := by
      have h1 : H₂.edgeSet.ncard ≤ H.edgeSet.ncard := by linarith only [hUB_e]
      omega
    have h2k2_le : 2 * k₂ ≤ H.edgeSet.ncard - H₂.edgeSet.ncard := by
      dsimp only [H₂, H] at hUB_e ⊢; omega
    have hmul_EA : (r - 1) * (2 * (W_red - (k₁ + k₂))) = 2 * (r - 1) * (W_red - (k₁ + k₂)) := by ring
    have h2goal : 2 * (a_top.length + E_A + (W + E_err)) ≤
        2 * (r * (W_red - (k₁ + k₂)) + e_const + H.edgeSet.ncard) := by
      linarith only [hbd1', hEA_ub, hmul_EA, hr_id, hH_split, h2k2_le, hWE1, hC_pos]
    have hgoal : a_top.length + E_A + (W + E_err) ≤
        r * (W_red - (k₁ + k₂)) + e_const + H.edgeSet.ncard := by omega
    rw [hS0, zero_add] at hsum_exact
    linarith only [hLF_sum, hsum_exact, hgoal, hD_C_t, hD_C_Δ, hG_lb]
  · have hEA_ub : E_A ≤ 2 * (r - 1) * (W_red - (k₁ + k₂)) + ∑ h ∈ A_set, (Us_c h).card := by
      calc E_A ≤ ∑ h ∈ A_set, (Z'.card + (Us_c h).card) := Finset.sum_le_sum fun h hh => by
              have hhI := Finset.mem_Icc.mp (hA_sub2D hh)
              exact kr1_countGe_le_Z_add_Uh hhI.1 (hUc_deg h (hA_sub2D hh)) hRz_cov cA_z
        _ = A_set.card * Z'.card + ∑ h ∈ A_set, (Us_c h).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = 2 * (r - 1) * (W_red - (k₁ + k₂)) + ∑ h ∈ A_set, (Us_c h).card := by
              rw [hcard_A, hZ'_eq]; ring
    have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
    have hsum_SC : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
        a_top.length + E_A + r * (b_top.length - 1) + C.card * Δ + (S_C + E_err) := by
      have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by ext x; simp; omega
      have h1_not : 1 ∉ Finset.Icc 2 D := by simp
      have hsplit_2D : ∑ h ∈ Finset.Icc 2 D, layerW F h =
          (∑ h ∈ A_set, layerW F h) + ∑ h ∈ C, layerW F h := (Finset.sum_sdiff hC_sub2).symm
      have hsum_A : ∑ h ∈ A_set, layerW F h ≤ E_A + A_set.card * (b_top.length - 1) := by
        calc ∑ h ∈ A_set, layerW F h
            ≤ ∑ h ∈ A_set, (countGe a_top h + (b_top.length - 1)) := Finset.sum_le_sum fun h hh => by
                have := hWh_A h hh; omega
          _ = E_A + A_set.card * (b_top.length - 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hmul_t : r * (b_top.length - 1) = (b_top.length - 1) + A_set.card * (b_top.length - 1) := by
        have : r = 1 + A_set.card := by omega
        rw [this, Nat.add_mul, one_mul]
      have hst1 : a_top.length + b_top.length - 1 = a_top.length + (b_top.length - 1) :=
        Nat.add_sub_assoc ht_pos a_top.length
      rw [hIcc_split, Finset.sum_insert h1_not, hW1_eq, hsplit_2D]
      linarith only [hsum_A, hC_tot_SC, hmul_t, hst1]
    have h2goal : 2 * (a_top.length + E_A + S_C + (W + E_err)) ≤
        2 * (r * (W_red - (k₁ + k₂)) + e_const + (2 * k₂ + k₁ + S_Us + eHR)) := by
      dsimp only [A_set] at hEA_ub hSA_SC ⊢
      linarith only [hbd1', hEA_ub, hr_id, hWE1, hC_pos, hSC_le, hSA_SC, hk₂_eq]
    have hgoal : a_top.length + E_A + S_C + (W + E_err) ≤
        r * (W_red - (k₁ + k₂)) + e_const + (2 * k₂ + k₁ + S_Us + eHR) := by omega
    linarith only [hLF_sum, hsum_SC, hgoal, heH_use, hD_C_t, hD_C_Δ, hG_lb]

end Erdos561
