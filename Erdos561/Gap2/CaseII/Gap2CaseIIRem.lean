module

public import Erdos561.Gap2.CaseII.Gap2CaseIIRemDef

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- **Single-Pair Upper-Envelope `exactRemQ` Arrowing (Blue absorbs `K*`)**:
Under gap split `(K*, Ks₁, Ks₂, X)` with `H = deleteVertsEdges (delIntEdgesList G Ks) X`,
`K*.card = 2 * w* + 1`, and `∑ x ∈ K*, (delIntEdgesList G Ks).degree x ≤ bstar`:
if `a' := a.drop W₁` and `b_tilde := exactRemQ (b.drop (W₂ + X.card)) (K*.card / 2) bstar` are valid,
then `Arrows H (starForestL a') (starForestL b_tilde)`! -/
theorem arrows_exactRemQ_single {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (_ha'_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length) :
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) →
    (hrem_pos : 1 ≤ exactRemQCount
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))
      (K_star.card / 2) bstar 1) →
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    Arrows H (starForestL a') (starForestL (exactRemQ b' (K_star.card / 2) bstar)) := by
  intro _ hrem_pos W₁ W₂ a' b' H R_H hRH_le
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set w := K_star.card / 2
  set b_tilde := exactRemQ b' w bstar
  have hbt_val : IsValidSeq b_tilde := isValidSeq_exactRemQ b' w bstar hrem_pos
  -- Color `E(Ks₁) ∪ R_H` Red, rest (`E(Ks₂) ∪ E(X) ∪ E(K*) ∪ (H \ R_H)`) Blue!
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ R_H.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK', hx, hy⟩ => Or.inl ⟨K, hK', hy, hx⟩)
        (fun h => Or.inr h.symm)⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G.loopless.irrefl x h1⟩ }
  have hR_le : R ≤ G := fun _ _ h => h.1
  rcases hArr R hR_le with ⟨⟨cR⟩⟩ | ⟨⟨cB⟩⟩
  · -- Red copy of `a` in `E(Ks₁) ∪ R_H` leaves `a.drop W₁` in `R_H`!
    left
    -- At most `W₁` stars of `a` use an edge inside `Ks₁`, rest lie completely in `R_H`!
    set J_in := Finset.univ.filter (fun i : Fin a.length =>
      ∀ l : Fin a[i], R_H.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩))
    have hbad_le : (Finset.univ \ J_in).card ≤ W₁ := by
      set J_bad := Finset.univ \ J_in
      have hbad_Ks1 : ∀ i ∈ J_bad, ∃ K ∈ Ks₁, ∃ l : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K := by
        intro i hi
        have hnot : i ∉ J_in := (Finset.mem_sdiff.mp hi).2
        have hex : ∃ l : Fin a[i], ¬ R_H.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
          by_contra hall; push Not at hall; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        obtain ⟨l, hnotRH⟩ := hex
        have hRadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := cR.toHom.map_rel (by
          unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases hRadj.2 with ⟨K, hK', h0, hl⟩ | hRH
        · exact ⟨K, hK', l, h0, hl⟩
        · exact absurd hRH hnotRH
      have hsum_le : J_bad.card ≤ ∑ K ∈ Ks₁, (J_bad.filter (fun i =>
          ∃ l : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)).card := by
        have hbi : J_bad ⊆ Ks₁.biUnion (fun K => J_bad.filter (fun i =>
            ∃ l : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)) := fun i hi => by
          rcases hbad_Ks1 i hi with ⟨K, hK', l, h0, hl⟩
          exact Finset.mem_biUnion.mpr ⟨K, hK', Finset.mem_filter.mpr ⟨hi, l, h0, hl⟩⟩
        exact le_trans (Finset.card_le_card hbi) Finset.card_biUnion_le
      refine le_trans hsum_le (Finset.sum_le_sum (fun K _ => ?_))
      set JK' := J_bad.filter (fun i => ∃ l : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
      have h2 : 2 * JK'.card ≤ K.card := by
        let f0 : JK' → Fin N := fun i => cR ⟨i.1, 0⟩
        let f1 : JK' → Fin N := fun i => cR ⟨i.1, (Classical.choose (Finset.mem_filter.mp i.2).2).succ⟩
        have h0_inj : Function.Injective f0 := fun x y hxy =>
          Subtype.ext (Sigma.mk.inj (cR.injective hxy)).1
        have h1_inj : Function.Injective f1 := fun x y hxy =>
          Subtype.ext (Sigma.mk.inj (cR.injective hxy)).1
        have hdisj : Disjoint (Finset.univ.image f0) (Finset.univ.image f1) := by
          rw [Finset.disjoint_left]; intro x hx0 hx1
          rcases Finset.mem_image.mp hx0 with ⟨p, _, rfl⟩
          rcases Finset.mem_image.mp hx1 with ⟨q, _, hEq⟩
          have hsig := cR.injective hEq
          have hpq : q = p := Subtype.ext (Sigma.mk.inj hsig).1
          subst hpq
          have h2' := eq_of_heq (Sigma.mk.inj hsig).2
          have hval := congrArg Fin.val h2'; simp [Fin.succ] at hval
        have hsubK : Finset.univ.image f0 ∪ Finset.univ.image f1 ⊆ K := by
          intro x hx
          rcases Finset.mem_union.mp hx with h0 | h1
          · rcases Finset.mem_image.mp h0 with ⟨p, _, rfl⟩
            exact (Classical.choose_spec (Finset.mem_filter.mp p.2).2).1
          · rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
            exact (Classical.choose_spec (Finset.mem_filter.mp p.2).2).2
        have hc := Finset.card_le_card hsubK
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ h0_inj,
            Finset.card_image_of_injective _ h1_inj, Finset.card_univ, Fintype.card_coe] at hc
        omega
      omega
    have hJin_card : a'.length ≤ J_in.card := by
      have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ J_in)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have hlen : a'.length = a.length - W₁ := List.length_drop ..
      omega
    exact isContained_drop_of_good_stars ha cR W₁ J_in hJin_card (fun i hi l => (Finset.mem_filter.mp hi).2 l)
  · -- Blue copy of `b` in `G \ R`: extract stars completely in `H \ R_H`!
    right
    set B := G \ R
    have hB_le : B ≤ G := fun _ _ h => h.1
    have hB_cov : ∀ x y, B.Adj x y →
        (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ X ∨ y ∈ X) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H.Adj x y := by
      intro x y ⟨hGxy, hnotR⟩
      rcases gapSplit_edge_cover hK hKs₁ hGxy with ⟨K, hK1, hx, hy⟩ | hKstar | ⟨K, hK2, hx, hy⟩ | hX | hH
      · exact absurd ⟨hGxy, Or.inl ⟨K, hK1, hx, hy⟩⟩ hnotR
      · exact Or.inr (Or.inr (Or.inl hKstar))
      · exact Or.inl ⟨K, hK2, hx, hy⟩
      · exact Or.inr (Or.inl hX)
      · exact Or.inr (Or.inr (Or.inr hH))
    -- Stars of `cB` whose edges ALL lie in `H` actually lie in `H \ R_H` (since `B = G \ R` avoids `R_H`)!
    set J_H := Finset.univ.filter (fun i : Fin b.length =>
      ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩))
    have hJH_in_BH : ∀ i ∈ J_H, ∀ l : Fin b[i], (H \ R_H).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      intro i hi l
      have hBadj : B.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := cB.toHom.map_rel (by
        unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      exact ⟨(Finset.mem_filter.mp hi).2 l, fun hRH => hBadj.2 ⟨hBadj.1, Or.inr hRH⟩⟩
    -- Build the sorted index list `L_H := J_H.sort (· ≤ ·)` and `r_list := L_H.map (fun i => b[i])`!
    -- Since `b` is antitone, `r_list` is ALREADY sorted descending!
    set L_H := J_H.sort (· ≤ ·)
    set r_list := L_H.map (fun i : Fin b.length => b[i])
    have hL_len : L_H.length = J_H.card := J_H.length_sort (· ≤ ·)
    have hL_nd : L_H.Nodup := J_H.sort_nodup (· ≤ ·)
    have hL_mem : ∀ i, i ∈ L_H ↔ i ∈ J_H := fun i => J_H.mem_sort (· ≤ ·)
    have hcount_r : ∀ v, 1 ≤ v → countGe b_tilde v ≤ countGe r_list v := by
      intro v hv
      rw [countGe_exactRemQ b' w bstar hv]
      unfold exactRemQCount
      refine Finset.sup_le (fun j hj => ?_)
      have hvj : v ≤ j := (Finset.mem_Icc.mp hj).1
      have hj1 : 1 ≤ j := le_trans hv hvj
      have hst := stars_bad_le_exactRemQ hodd hbstar hB_le hB_cov hb cB hj1
      dsimp only at hst
      have hcb' : countGe b' j = countGe b j - (W₂ + X.card) :=
        ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) j
      set J_good := Finset.univ.filter (fun i : Fin b.length =>
        j ≤ b[i] ∧ ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩))
      have hJgood_le : J_good.card ≤ countGe r_list v := by
        unfold countGe
        rw [List.filter_map, List.length_map]
        have hsub : J_good ⊆ (L_H.filter (fun i : Fin b.length => decide (v ≤ b[i]))).toFinset := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨_, hji, hH⟩
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨(hL_mem i).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩),
            decide_eq_true (le_trans hvj hji)⟩
        have hc := Finset.card_le_card hsub
        have hnd_flt : (L_H.filter (fun i : Fin b.length => decide (v ≤ b[i]))).Nodup := hL_nd.filter _
        rw [List.toFinset_card_of_nodup hnd_flt] at hc
        exact hc
      change countGe b j ≤ W₂ + X.card + min w (gap2Q w bstar j) + J_good.card at hst
      omega
    have hr_val : IsValidSeq r_list := by
      have hlen_pos : 1 ≤ r_list.length := by
        have h1 := hcount_r 1 le_rfl
        have hbt1 : countGe b_tilde 1 = b_tilde.length := ns_countGe_one_eq_length hbt_val
        have hbt_pos := isValidSeq_length_pos hbt_val
        have hr1 : countGe r_list 1 ≤ r_list.length := by
          unfold countGe; exact List.length_filter_le ..
        omega
      refine ⟨List.length_pos_iff.mp (by omega), fun x hx => ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        exact isValidSeq_pos hb i
      · rw [List.pairwise_map]
        exact (J_H.pairwise_sort (· ≤ ·)).imp (fun {i₁ i₂} hle => isValidSeq_antitone hb hle)
    -- Embed `starForestL r_list` into `H \ R_H`, then use `starForestL_isContained_of_countGe_le`!
    have hr_cont : (starForestL r_list).IsContained (H \ R_H) := by
      have hlen_eq : r_list.length = L_H.length := List.length_map ..
      let idxOf : Fin r_list.length → Fin b.length := fun k => L_H[k.val]'(by omega)
      have hidx_mem : ∀ k, idxOf k ∈ J_H := fun k => (hL_mem _).mp (List.getElem_mem _)
      have hidx_inj : Function.Injective idxOf := fun k₁ k₂ heq =>
        Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp heq)
      have hsz_eq : ∀ k : Fin r_list.length, b[idxOf k] = r_list[k] := fun k => by
        show b[L_H[k.val]'(by omega)] = (L_H.map (fun i : Fin b.length => b[i]))[k.val]'k.isLt
        rw [List.getElem_map]
      refine ⟨⟨⟨fun v => cB ⟨idxOf v.1, ⟨v.2.val, by rw [hsz_eq]; exact v.2.isLt⟩⟩, ?_⟩, ?_⟩⟩
      · rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hadj
        unfold starForestL at hadj; rw [starForest_adj] at hadj
        rcases hadj with ⟨hne, hk, h0 | h0⟩
        · dsimp only at hk; subst hk
          have hj10 : j₁.val = 0 := h0
          have hj2 : 0 < j₂.val := by
            by_contra h; push Not at h
            exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext (by omega : j₁.val = j₂.val))))
          let l : Fin b[idxOf k₁] := ⟨j₂.val - 1, by have := j₂.isLt; rw [hsz_eq]; omega⟩
          have hadjH := hJH_in_BH (idxOf k₁) (hidx_mem k₁) l
          have heq1 : (⟨j₁.val, by rw [hsz_eq]; exact j₁.isLt⟩ : Fin (b[idxOf k₁] + 1)) = 0 :=
            Fin.ext hj10
          have heq2 : (⟨j₂.val, by rw [hsz_eq]; exact j₂.isLt⟩ : Fin (b[idxOf k₁] + 1)) = l.succ :=
            Fin.ext (by simp [l, Fin.succ]; omega)
          rw [heq1, heq2]; exact hadjH
        · dsimp only at hk; subst hk
          have hj20 : j₂.val = 0 := h0
          have hj1 : 0 < j₁.val := by
            by_contra h; push Not at h
            exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext (by omega : j₁.val = j₂.val))))
          let l : Fin b[idxOf k₁] := ⟨j₁.val - 1, by have := j₁.isLt; rw [hsz_eq]; omega⟩
          have hadjH := (hJH_in_BH (idxOf k₁) (hidx_mem k₁) l).symm
          have heq1 : (⟨j₁.val, by rw [hsz_eq]; exact j₁.isLt⟩ : Fin (b[idxOf k₁] + 1)) = l.succ :=
            Fin.ext (by simp [l, Fin.succ]; omega)
          have heq2 : (⟨j₂.val, by rw [hsz_eq]; exact j₂.isLt⟩ : Fin (b[idxOf k₁] + 1)) = 0 :=
            Fin.ext hj20
          rw [heq1, heq2]; exact hadjH
      · rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
        have hsig := cB.injective heq
        have h1 : idxOf k₁ = idxOf k₂ := (Sigma.mk.inj hsig).1
        have hk : k₁ = k₂ := hidx_inj h1
        subst hk
        have h2 := eq_of_heq (Sigma.mk.inj hsig).2
        have hv : j₁.val = j₂.val := by
          have := congrArg Fin.val h2; dsimp only at this; exact this
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
    exact starForestL_isContained_of_countGe_le hbt_val hr_val hcount_r hr_cont

/-- Symmetric Left `exactRemQ` Arrowing (Red absorbs `K*`). -/
theorem arrows_exactRemQ_single_left {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (ha'_pos : 1 ≤ (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length)
    (hb'_pos : 1 ≤ (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)
    (hrem_pos : 1 ≤ exactRemQCount
      (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card))
      (K_star.card / 2) bstar 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop (W₁ + X.card)
    let b' := b.drop W₂
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    Arrows H (starForestL (exactRemQ a' (K_star.card / 2) bstar)) (starForestL b') := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hsdiff : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hArr_sw : Arrows G (starForestL b) (starForestL a) := arrows_symm hArr
  have hres := arrows_exactRemQ_single hb ha hArr_sw hK hKs₂_sub hodd hbstar
    hb'_pos (by rwa [hsdiff]) (by rwa [hsdiff])
  rw [hsdiff] at hres
  exact arrows_symm hres


end Erdos561
