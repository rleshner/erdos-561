module

public import Erdos561.Gap3.Core.Gap3CaseIICHelpers
public import Erdos561.Gap3.Leaf2.Gap3Leaf2RegimeI
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub2Base

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma sub2_lovasz_nu_peel_phase_exact {N h : ℕ} (hh : 3 ≤ h) (G : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, G.degree v ≤ h) :
    ∃ W : Finset (Fin N),
      (∀ v ∈ W, h ≤ G.degree v) ∧
      HasABColoring (deleteVertsEdges G W) 1 (h - 1) ∧
      matchingNum (deleteVertsEdges G W) = matchingNum G ∧
      h * W.card + (deleteVertsEdges G W).edgeSet.ncard ≤ G.edgeSet.ncard := by
  suffices hmain : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = m →
      (∀ v : Fin N, G.degree v ≤ h) →
      ∃ W : Finset (Fin N),
        (∀ v ∈ W, h ≤ G.degree v) ∧
        HasABColoring (deleteVertsEdges G W) 1 (h - 1) ∧
        matchingNum (deleteVertsEdges G W) = matchingNum G ∧
        h * W.card + (deleteVertsEdges G W).edgeSet.ncard ≤ G.edgeSet.ncard from
    hmain G.edgeSet.ncard G rfl hdeg
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G hm hGdeg
    by_cases hcol : HasABColoring G 1 (h - 1)
    · refine ⟨∅, fun _ h0 => by simp at h0, ?_, ?_, ?_⟩
      · rw [deleteVertsEdges_empty]; exact hcol
      · rw [deleteVertsEdges_empty]
      · simp [deleteVertsEdges_empty]
    · have hGdeg' : ∀ v : Fin N, G.degree v ≤ 1 + (h - 1) := fun v => by have := hGdeg v; omega
      obtain ⟨v, hv_deg, hv_nu⟩ :=
        exists_maxDeg_nu_eq_of_not_hasABColoring (α := 1) (β := h - 1) le_rfl (by omega) hGdeg' hcol
      set G' := deleteVertexEdges G v
      have hG'_e : G'.edgeSet.ncard + h = G.edgeSet.ncard := by
        have h1' := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
        change G.edgeSet.ncard = G.degree v + G'.edgeSet.ncard at h1'
        omega
      have hG'_deg : ∀ w : Fin N, G'.degree w ≤ h := fun w =>
        le_trans (degree_le_of_le (fun _ _ hxy => hxy.1)) (hGdeg w)
      obtain ⟨W', hW'_deg, hW'_col, hW'_nu, hW'_e⟩ := ih G'.edgeSet.ncard (by omega) G' rfl hG'_deg
      have hv_not : v ∉ W' := fun hvW => by
        have hge := hW'_deg v hvW
        have h0 : G'.degree v = 0 := by
          rw [← G'.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx; exact ((mem_neighborFinset ..).mp hx).2.1 rfl
        omega
      have hEq : deleteVertsEdges G (insert v W') = deleteVertsEdges G' W' := by
        ext x y; simp only [deleteVertsEdges, G', deleteVertexEdges, Finset.mem_insert, not_or]; tauto
      refine ⟨insert v W', ?_, hEq ▸ hW'_col, by rw [hEq, hW'_nu, hv_nu], ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · omega
        · exact le_trans (hW'_deg w hw') (degree_le_of_le (fun _ _ hxy => hxy.1))
      · rw [Finset.card_insert_of_notMem hv_not, hEq]; nlinarith

/-- Lovász-aware downward peeling WITH exact degree guarantee `∀ h ∈ Icc h_min d_hi, ∀ u ∈ Us h, h ≤ H.degree u`. -/
theorem greedy_peel_downwards_lovasz_exact {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 3 ≤ h_min) (hle : h_min ≤ d_hi + 1)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ d_hi) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (∀ h ∈ Finset.Icc h_min d_hi, ∀ u ∈ Us h, h ≤ H.degree u) ∧
      (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1), ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1),
        (h - 1) * (Us h).card + (∑ j ∈ Finset.Icc h d_hi, (Us j).card) +
          (deleteVertsEdges H (Us h)).edgeSet.ncard ≤ H.edgeSet.ncard) ∧
      (∀ u ∈ Finset.Icc h_min d_hi,
        matchingNum (deleteVertsEdges H (Us (u + 1))) +
          tauAB (deleteVertsEdges H (Us (u + 1))) 1 (u - 1) ≤
          (Us u \ Us (u + 1)).card + matchingNum (deleteVertsEdges H (Us u))) := by
  suffices ∀ k : ℕ, ∀ h_min : ℕ, 3 ≤ h_min → h_min + k = d_hi + 1 →
      ∃ Us : ℕ → Finset (Fin N),
        Us (d_hi + 1) = ∅ ∧
        (∀ h ∈ Finset.Icc h_min d_hi, ∀ u ∈ Us h, h ≤ H.degree u) ∧
        (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
        (∀ h ∈ Finset.Icc h_min (d_hi + 1), ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
        (∀ h ∈ Finset.Icc h_min (d_hi + 1),
          (h - 1) * (Us h).card + (∑ j ∈ Finset.Icc h d_hi, (Us j).card) +
            (deleteVertsEdges H (Us h)).edgeSet.ncard ≤ H.edgeSet.ncard) ∧
        (∀ u ∈ Finset.Icc h_min d_hi,
          matchingNum (deleteVertsEdges H (Us (u + 1))) +
            tauAB (deleteVertsEdges H (Us (u + 1))) 1 (u - 1) ≤
            (Us u \ Us (u + 1)).card + matchingNum (deleteVertsEdges H (Us u))) by
    exact this (d_hi + 1 - h_min) h_min h1 (by omega)
  intro k
  induction k with
  | zero =>
    intro h_min _ heq
    have hhm : h_min = d_hi + 1 := by omega
    subst hhm
    refine ⟨fun _ => ∅, rfl, fun h hh => by have := Finset.mem_Icc.mp hh; omega,
      fun _ _ => Finset.Subset.rfl, fun h hh v => ?_, fun h hh => ?_,
      fun u hu => by have := Finset.mem_Icc.mp hu; omega⟩
    · have hh_eq : h = d_hi + 1 := by have := Finset.mem_Icc.mp hh; omega
      subst hh_eq; rw [deleteVertsEdges_empty]; have := hHdeg v; omega
    · have hh_eq : h = d_hi + 1 := by have := Finset.mem_Icc.mp hh; omega
      subst hh_eq; simp [deleteVertsEdges_empty]
  | succ k ih =>
    intro h_min h1 heq
    obtain ⟨Us', hUtop, hUdeg_lb', hUmono, hUdeg, hUe, hUnu⟩ := ih (h_min + 1) (by omega) (by omega)
    set H_cur := deleteVertsEdges H (Us' (h_min + 1))
    have hHcur_deg : ∀ v : Fin N, H_cur.degree v ≤ h_min := fun v => by
      have h' : H_cur.degree v ≤ (h_min + 1) - 1 :=
        hUdeg (h_min + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
      omega
    obtain ⟨W_p, hWp_deg, hWp_col, hWp_nu, hWp_e⟩ := sub2_lovasz_nu_peel_phase_exact h1 H_cur hHcur_deg
    set H_mid := deleteVertsEdges H_cur W_p
    obtain ⟨U_rem, _, hrem_deg_lb, hrem_e, hrem_end⟩ :=
      greedy_peel_deg_ge_exact H_mid (d_min := h_min) (by omega) (N + 1)
    have hrem_deg : ∀ v : Fin N, (deleteVertsEdges H_mid U_rem).degree v ≤ h_min - 1 := by
      rcases hrem_end with hcard | hdeg
      · exfalso; have : U_rem.card ≤ N := le_trans (Finset.card_le_univ U_rem) (by simp); omega
      · exact hdeg
    have hdisj_Wp_rem : Disjoint W_p U_rem := Finset.disjoint_left.mpr (fun v hv1 hv2 => by
      have hge := hrem_deg_lb v hv2
      have h0 : H_mid.degree v = 0 := by
        rw [← H_mid.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; exact ((mem_neighborFinset ..).mp hx).2.1 hv1
      omega)
    set U_step := W_p ∪ U_rem
    have hdisj_step : Disjoint U_step (Us' (h_min + 1)) := Finset.disjoint_left.mpr (fun v hv1 hv2 => by
      have hge : h_min ≤ H_cur.degree v := by
        rcases Finset.mem_union.mp hv1 with h1' | h2'
        · exact hWp_deg v h1'
        · exact le_trans (hrem_deg_lb v h2') (degree_le_of_le (deleteVertsEdges_le H_cur W_p))
      have h0 : H_cur.degree v = 0 := by
        rw [← H_cur.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; exact ((mem_neighborFinset ..).mp hx).2.1 hv2
      omega)
    have hdel_union : ∀ (G : SimpleGraph (Fin N)) (A B : Finset (Fin N)),
        deleteVertsEdges (deleteVertsEdges G A) B = deleteVertsEdges G (A ∪ B) := fun G A B => by
      ext x y; simp only [deleteVertsEdges, Finset.mem_union, not_or]; tauto
    have hdel_mid : deleteVertsEdges H_cur U_step = deleteVertsEdges H_mid U_rem := by
      rw [show U_step = W_p ∪ U_rem from rfl, ← hdel_union]
    have hstep_e : h_min * U_step.card + (deleteVertsEdges H_cur U_step).edgeSet.ncard ≤
        H_cur.edgeSet.ncard := by
      rw [Finset.card_union_of_disjoint hdisj_Wp_rem, hdel_mid]; nlinarith
    let Us : ℕ → Finset (Fin N) := fun h => if h = h_min then U_step ∪ Us' (h_min + 1) else Us' h
    have hdel_eq : deleteVertsEdges H (U_step ∪ Us' (h_min + 1)) = deleteVertsEdges H_cur U_step := by
      rw [Finset.union_comm, ← hdel_union]
    refine ⟨Us, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Us]; rw [if_neg (by omega)]; exact hUtop
    · intro h hh u hu
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = h_min
      · subst hheq; dsimp only [Us] at hu; rw [if_pos rfl] at hu
        rcases Finset.mem_union.mp hu with h1' | h2'
        · rcases Finset.mem_union.mp h1' with h1a | h1b
          · exact le_trans (hWp_deg u h1a) (degree_le_of_le (deleteVertsEdges_le H _))
          · exact le_trans (hrem_deg_lb u h1b)
              (le_trans (degree_le_of_le (deleteVertsEdges_le H_cur W_p))
                (degree_le_of_le (deleteVertsEdges_le H _)))
        · by_cases htop : h + 1 ≤ d_hi
          · have := hUdeg_lb' (h + 1) (Finset.mem_Icc.mpr ⟨le_rfl, htop⟩) u h2'; omega
          · have heq' : h + 1 = d_hi + 1 := by omega
            rw [heq', hUtop] at h2'; simp at h2'
      · dsimp only [Us] at hu; rw [if_neg hheq] at hu
        exact hUdeg_lb' h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩) u hu
    · intro h hh
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = h_min
      · subst hheq; dsimp only [Us]; rw [if_pos rfl, if_neg (by omega)]; exact Finset.subset_union_right
      · dsimp only [Us]; rw [if_neg hheq, if_neg (by omega)]
        exact hUmono h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩)
    · intro h hh v
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = h_min
      · subst hheq
        have hEqG : deleteVertsEdges H (Us h) = deleteVertsEdges H_mid U_rem := by
          simp only [Us, ↓reduceIte]; rw [hdel_eq, hdel_mid]
        exact hEqG ▸ hrem_deg v
      · have hEqG : deleteVertsEdges H (Us h) = deleteVertsEdges H (Us' h) := by
          simp only [Us, hheq, ↓reduceIte]
        exact hEqG ▸ hUdeg h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩) v
    · intro h hh
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = h_min
      · subst hheq
        have hsum_split : ∑ j ∈ Finset.Icc h d_hi, (Us j).card =
            (Us h).card + ∑ j ∈ Finset.Icc (h + 1) d_hi, (Us' j).card := by
          have hIcc : Finset.Icc h d_hi = insert h (Finset.Icc (h + 1) d_hi) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          congr 1
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have := (Finset.mem_Icc.mp hj).1
          simp only [Us, if_neg (show j ≠ h by omega)]
        have hUe_prev := hUe (h + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hUs_card : (Us h).card = U_step.card + (Us' (h + 1)).card := by
          simp only [Us, ↓reduceIte]; exact Finset.card_union_of_disjoint hdisj_step
        have hUs_del : deleteVertsEdges H (Us h) = deleteVertsEdges H_cur U_step := by
          simp only [Us, ↓reduceIte]; exact hdel_eq
        rw [hsum_split, hUs_card, hUs_del]
        have hprev' : h * (Us' (h + 1)).card + ∑ j ∈ Finset.Icc (h + 1) d_hi, (Us' j).card +
            H_cur.edgeSet.ncard ≤ H.edgeSet.ncard := by simpa [H_cur] using hUe_prev
        have hmul1 : (h - 1) * (U_step.card + (Us' (h + 1)).card) + (U_step.card + (Us' (h + 1)).card) =
            h * U_step.card + h * (Us' (h + 1)).card := by
          have : h - 1 + 1 = h := by omega
          calc (h - 1) * (U_step.card + (Us' (h + 1)).card) + (U_step.card + (Us' (h + 1)).card)
              = (h - 1 + 1) * (U_step.card + (Us' (h + 1)).card) := by ring
            _ = h * (U_step.card + (Us' (h + 1)).card) := by rw [this]
            _ = h * U_step.card + h * (Us' (h + 1)).card := by ring
        omega
      · have hUs_del : deleteVertsEdges H (Us h) = deleteVertsEdges H (Us' h) := by
          simp only [Us, hheq, ↓reduceIte]
        have hUs_card : (Us h).card = (Us' h).card := by simp only [Us, hheq, ↓reduceIte]
        have hsum_eq : ∑ j ∈ Finset.Icc h d_hi, (Us j).card = ∑ j ∈ Finset.Icc h d_hi, (Us' j).card :=
          Finset.sum_congr rfl (fun j hj => by
            have := (Finset.mem_Icc.mp hj).1; simp only [Us, if_neg (show j ≠ h_min by omega)])
        rw [hUs_del, hUs_card, hsum_eq]
        exact hUe h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩)
    · intro u hu
      have huI := Finset.mem_Icc.mp hu
      by_cases hueq : u = h_min
      · subst hueq
        have h1' : Us (u + 1) = Us' (u + 1) := by simp only [Us, if_neg (show u + 1 ≠ u by omega)]
        have h2' : Us u = U_step ∪ Us' (u + 1) := by simp only [Us, ↓reduceIte]
        rw [h1', h2', hdel_eq, hdel_mid, Finset.union_sdiff_cancel_right hdisj_step,
          Finset.card_union_of_disjoint hdisj_Wp_rem]
        have htau_le : tauAB H_cur 1 (u - 1) ≤ W_p.card := tauAB_le_of_coloring hWp_col
        have hnu_mid : matchingNum H_mid ≤ U_rem.card + matchingNum (deleteVertsEdges H_mid U_rem) :=
          matchingNum_le_card_add_deleteVertsEdges H_mid U_rem
        have hstep_fin : matchingNum H_cur + tauAB H_cur 1 (u - 1) ≤
            W_p.card + U_rem.card + matchingNum (deleteVertsEdges H_mid U_rem) := by omega
        simpa [H_cur] using hstep_fin
      · have h1' : Us (u + 1) = Us' (u + 1) := by simp only [Us, if_neg (show u + 1 ≠ h_min by omega)]
        have h2' : Us u = Us' u := by simp only [Us, if_neg hueq]
        rw [h1', h2']
        exact hUnu u (Finset.mem_Icc.mpr ⟨by omega, huI.2⟩)

/-- **`W_2'` `(1, 0)`-Cover Bounds (`sub2_W2p_le_Ut1`)**:
1. `a.length ≤ w + X.card + U.card + tauAB H_2 1 0`, AND
2. `countGe a 2 + b.length - 1 ≤ w + X.card + U.card + tauAB H_2 1 0` (when `w + 1 ≤ countGe a 2`). -/
theorem sub2_W2p_le_Ut1 {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hb0 : 2 ≤ b[0]'(isValidSeq_length_pos hb))
    (hc2_ge : K_star.card / 2 + 1 ≤ countGe a 2)
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    a.length ≤ K_star.card / 2 + X.card + U.card + tauAB H_2 1 0 ∧
    countGe a 2 + b.length - 1 ≤ K_star.card / 2 + X.card + U.card + tauAB H_2 1 0 := by
  intro H_2
  obtain ⟨W10, ⟨R10, hR10le, hR10deg, hB10deg⟩, hW10card⟩ := exists_min_tauAB H_2 1 0
  have hH2W_deg1 : ∀ v : Fin N, (deleteVertsEdges H_2 W10).degree v ≤ 1 := fun v => by
    have h0 : (deleteVertsEdges H_2 W10 \ R10).degree v = 0 := by have := hB10deg v; omega
    have heq : (deleteVertsEdges H_2 W10).neighborFinset v = R10.neighborFinset v := by
      ext w; simp only [mem_neighborFinset]
      refine ⟨fun h => ?_, fun h => hR10le h⟩
      by_contra hnot
      have hpos : 0 < (deleteVertsEdges H_2 W10 \ R10).degree v := by
        rw [← (deleteVertsEdges H_2 W10 \ R10).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset ..).mpr ⟨h, hnot⟩⟩
      omega
    rw [← (deleteVertsEdges H_2 W10).card_neighborFinset_eq_degree, heq, R10.card_neighborFinset_eq_degree]
    exact hR10deg v
  let S := X ∪ U ∪ W10
  have hS_le : S.card ≤ X.card + U.card + tauAB H_2 1 0 := by
    calc S.card ≤ (X ∪ U).card + W10.card := Finset.card_union_le _ _
      _ ≤ X.card + U.card + tauAB H_2 1 0 := by rw [hW10card]; exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  constructor
  · -- Part 1: Blue = `deleteVertsEdges H_2 W10` (`Δ ≤ 1 < 2 ≤ b[0]`) ⇒ Red = `G \ Blue` contains `a`!
    obtain ⟨cA⟩ := sub2_arrows_sdiff_matching hH2W_deg1 (isValidSeq_length_pos hb) hb0 hArr
    have hcov : ∀ x y, (G \ deleteVertsEdges H_2 W10).Adj x y →
        (true = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S ∨ y ∈ S ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
      intro x y ⟨hGxy, hnot⟩
      by_cases hK : x ∈ K_star ∧ y ∈ K_star
      · exact Or.inl ⟨rfl, hK⟩
      · by_cases hx : x ∈ S
        · exact Or.inr (Or.inl hx)
        · by_cases hy : y ∈ S
          · exact Or.inr (Or.inr (Or.inl hy))
          · exfalso
            simp only [S, Finset.mem_union, not_or] at hx hy
            exact hnot ⟨⟨⟨⟨hGxy, fun h => hK ⟨h.1, h.2.1⟩⟩, hx.1.1, hy.1.1⟩, hx.1.2, hy.1.2⟩, hx.2, hy.2⟩
    have hle := starForest_len_le_cover_matching true hcov ha cA
    have hbot0 : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have hMe : M = ⊥ := le_bot_iff.mp hMle; subst hMe; simp at hMc; omega
    simp only [↓reduceIte, hbot0, add_zero] at hle
    omega
  · -- Part 2: Partition `S = S_R ⊔ S_B` with `|S_R| = min (countGe a 2 - 1 - w) S.card`,
    -- Red = `E(K_star) ∪ E_G(S_R) ∪ (H_2 - W10)`, Blue = `G \ Red ⊆ E_G(S_B)`.
    set w := K_star.card / 2
    set q := countGe a 2 - 1 - w
    obtain ⟨S_R, hSR_sub, hSR_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right q S.card)
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧
          ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S_R ∨ y ∈ S_R ∨ (deleteVertsEdges H_2 W10).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨p1, p2⟩ => Or.inl ⟨p2, p1⟩)
          (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
            (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · exfalso
      let starV : Fin a.length → Finset (Fin N) := fun i =>
        (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
      have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
        Finset.disjoint_left.mpr (fun z hz1 hz2 => by
          rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨_, _, hEq⟩
          exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
      let I_2 := (Finset.univ : Finset (Fin a.length)).filter (fun i => 2 ≤ a[i])
      let I_S := I_2.filter (fun i => ¬ Disjoint (starV i) S_R)
      let I_K := I_2 \ I_S
      have hIS_le : I_S.card ≤ S_R.card := by
        have hex : ∀ i ∈ I_S, ∃ v ∈ S_R, v ∈ starV i := fun i hi => by
          obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
          exact ⟨v, hv2, hv1⟩
        choose f hfS hfV using hex
        refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_S then f i h else cA ⟨i, 0⟩)
          (fun i hi => by have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']; exact Finset.mem_coe.mpr (hfS i hi')) ?_
        intro i₁ hi₁ i₂ hi₂ hEq
        have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
        dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
        by_contra hne
        exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfV i₁ hi₁') (hEq ▸ hfV i₂ hi₂')
      have hIK_ge2 : ∀ i ∈ I_K, 2 ≤ (starV i ∩ K_star).card := fun i hi => by
        have hi2 : 2 ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        have hdisjS : Disjoint (starV i) S_R := by
          by_contra hnd; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hnd⟩)
        have hnotSR : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ S_R := fun k =>
          Finset.disjoint_left.mp hdisjS (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        have hH2W_edge : ∀ l : Fin a[i], ¬ (cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star) →
            (deleteVertsEdges H_2 W10).Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := fun l hnotK => by
          have hadj := (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)).2
          rcases hadj with hK | h1 | h2 | h3
          · exact absurd hK hnotK
          · exact absurd h1 (hnotSR 0)
          · exact absurd h2 (hnotSR l.succ)
          · exact h3
        have hcK : cA ⟨i, 0⟩ ∈ K_star := by
          by_contra hnoK
          have hdeg : a[i] ≤ (deleteVertsEdges H_2 W10).degree (cA ⟨i, 0⟩) := by
            rw [← (deleteVertsEdges H_2 W10).card_neighborFinset_eq_degree]
            refine le_trans (by simp : a[i] ≤ (Finset.univ : Finset (Fin a[i])).card) ?_
            refine Finset.card_le_card_of_injOn (fun l => cA ⟨i, l.succ⟩)
              (fun l _ => Finset.mem_coe.mpr ((mem_neighborFinset ..).mpr (hH2W_edge l (fun h => hnoK h.1)))) ?_
            intro l₁ _ l₂ _ hEq; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
          have := hH2W_deg1 (cA ⟨i, 0⟩); omega
        have hout_le1 : ((Finset.univ : Finset (Fin a[i])).filter (fun l => cA ⟨i, l.succ⟩ ∉ K_star)).card ≤ 1 := by
          refine le_trans ?_ (hH2W_deg1 (cA ⟨i, 0⟩))
          rw [← (deleteVertsEdges H_2 W10).card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn (fun l => cA ⟨i, l.succ⟩)
            (fun l hl => Finset.mem_coe.mpr ((mem_neighborFinset ..).mpr
              (hH2W_edge l (fun h => (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2 h.2)))) ?_
          intro l₁ _ l₂ _ hEq; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
        have hsplit : ((Finset.univ : Finset (Fin a[i])).filter (fun l => cA ⟨i, l.succ⟩ ∈ K_star)).card +
            ((Finset.univ : Finset (Fin a[i])).filter (fun l => cA ⟨i, l.succ⟩ ∉ K_star)).card = a[i] := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
        obtain ⟨l0, hl0⟩ := Finset.card_pos.mp
          (by omega : 0 < ((Finset.univ : Finset (Fin a[i])).filter (fun l => cA ⟨i, l.succ⟩ ∈ K_star)).card)
        have hl0K : cA ⟨i, l0.succ⟩ ∈ K_star := (Finset.mem_filter.mp hl0).2
        have hne : cA ⟨i, 0⟩ ≠ cA ⟨i, l0.succ⟩ := fun h =>
          Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
        have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | h2
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcK⟩
          · rw [Finset.mem_singleton.mp h2]
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hl0K⟩
        have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
      have h2IK : 2 * I_K.card ≤ K_star.card := by
        calc 2 * I_K.card = ∑ _ ∈ I_K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ I_K, (starV i ∩ K_star).card := Finset.sum_le_sum hIK_ge2
          _ = (I_K.biUnion (fun i => starV i ∩ K_star)).card :=
              (Finset.card_biUnion (fun i _ j _ hij =>
                Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))).symm
          _ ≤ K_star.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
      have hpart : I_K.card + I_S.card = countGe a 2 := by
        have hsub : I_S ⊆ I_2 := Finset.filter_subset _ _
        have hI2 : I_2.card = countGe a 2 := (countGe_eq_card_fin a 2).symm
        have hsd : I_K.card = I_2.card - I_S.card := Finset.card_sdiff_of_subset hsub
        have := Finset.card_le_card hsub; omega
      have : S_R.card ≤ q := by rw [hSR_card]; exact Nat.min_le_left ..
      omega
    · have hBcov : ∀ x y, (G \ R).Adj x y →
          (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S \ S_R ∨ y ∈ S \ S_R ∨
          (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
        have hxNotSR : x ∉ S_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl h)⟩
        have hyNotSR : y ∉ S_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl h))⟩
        by_cases hx : x ∈ S
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxNotSR⟩))
        · by_cases hy : y ∈ S
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hy, hyNotSR⟩)))
          · exfalso
            simp only [S, Finset.mem_union, not_or] at hx hy
            exact hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr
              ⟨⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hx.1.1, hy.1.1⟩, hx.1.2, hy.1.2⟩, hx.2, hy.2⟩))⟩
      have hle := starForest_len_le_cover_matching false hBcov hb cB
      have hbot0 : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
        apply Nat.eq_zero_of_le_zero
        obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have hMe : M = ⊥ := le_bot_iff.mp hMle; subst hMe; simp at hMc; omega
      simp only [Bool.false_eq_true, ↓reduceIte, hbot0, add_zero] at hle
      have hsd : (S \ S_R).card = S.card - min q S.card := by
        rw [Finset.card_sdiff_of_subset hSR_sub, hSR_card]
      have hb_pos := isValidSeq_length_pos hb
      omega

/-- **Exact Zero-Loss `W_1 ≤ Δ + U + ν(H_2)` Bound (`sub2_W1_le_Unu2`)**:
When `a[0] = D ≥ 4`, `Δ + 1 ≤ a.length`, `Δ(H_2) ≤ 2`, and `G → (a, b)`:
`a.length + b.length - 1 ≤ K_star.card / 2 + X.card + U.card + matchingNum H_2`! -/
theorem sub2_W1_le_Unu2 {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (haD : a[0]'(isValidSeq_length_pos ha) = D)
    (hs_gt : K_star.card / 2 + X.card + 1 ≤ a.length)
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    a.length + b.length - 1 ≤ K_star.card / 2 + X.card + U.card + matchingNum H_2 := by
  intro H_2
  set w := K_star.card / 2
  set r := X.card
  set s_ex := a.length - (w + r + 1)
  have ha_len_eq : a.length = w + r + 1 + s_ex := by omega
  -- Helper: when `R = inducedOn G K_star ⊔ R_H` (`R_H ≤ H_2`), star `0` (`a[0] = D ≥ 4`) forces
  -- `a.length + 1 ≤ w + matchingNum R_H` (i.e., `a.length ≤ (w - 1) + matchingNum R_H`)!
  have hstar0_drop : ∀ (R_H : SimpleGraph (Fin N)), R_H ≤ H_2 →
      (starForestL a).IsContained (inducedOn G K_star ⊔ R_H) →
      a.length + 1 ≤ w + matchingNum R_H := by
    intro R_H hRH_le ⟨cA⟩
    let i0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    let starV : Fin a.length → Finset (Fin N) := fun i =>
      (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
    have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
      Finset.disjoint_left.mpr (fun z hz1 hz2 => by
        rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨_, _, hEq⟩
        exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
    have hRH_deg2 : ∀ v : Fin N, R_H.degree v ≤ 2 := fun v => le_trans (degree_le_of_le hRH_le) (hH2_deg2 v)
    have hc0K : cA ⟨i0, 0⟩ ∈ K_star := by
      by_contra hnoK
      have hdeg : a[i0] ≤ R_H.degree (cA ⟨i0, 0⟩) := by
        rw [← R_H.card_neighborFinset_eq_degree]
        refine le_trans (by simp : a[i0] ≤ (Finset.univ : Finset (Fin a[i0])).card) ?_
        refine Finset.card_le_card_of_injOn (fun l => cA ⟨i0, l.succ⟩) (fun l _ => ?_) ?_
        · have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l)
          exact Finset.mem_coe.mpr ((mem_neighborFinset ..).mpr (hadj.elim (fun h => absurd h.1 hnoK) id))
        · intro l₁ _ l₂ _ hEq; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
      have ha0D : a[i0] = D := haD
      have := hRH_deg2 (cA ⟨i0, 0⟩); omega
    let L_out0 := (Finset.univ : Finset (Fin a[i0])).filter (fun l => cA ⟨i0, l.succ⟩ ∉ K_star)
    let L_in0 := (Finset.univ : Finset (Fin a[i0])).filter (fun l => cA ⟨i0, l.succ⟩ ∈ K_star)
    have hL0_sum : L_in0.card + L_out0.card = D := by
      have ha0D : a[i0] = D := haD
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin, ha0D]
    have hLout0_le2 : L_out0.card ≤ 2 := by
      refine le_trans ?_ (hRH_deg2 (cA ⟨i0, 0⟩))
      rw [← R_H.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn (fun l => cA ⟨i0, l.succ⟩) (fun l hl => ?_) ?_
      · have hlK : cA ⟨i0, l.succ⟩ ∉ K_star := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
        have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l)
        exact Finset.mem_coe.mpr ((mem_neighborFinset ..).mpr (hadj.elim (fun h => absurd h.2.1 hlK) id))
      · intro l₁ _ l₂ _ hEq; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
    have hk0_ge : 1 + L_in0.card ≤ (starV i0 ∩ K_star).card := by
      let S_in := L_in0.image (fun l => cA ⟨i0, l.succ⟩)
      have hsub : insert (cA ⟨i0, 0⟩) S_in ⊆ starV i0 ∩ K_star := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
        · rcases Finset.mem_image.mp hz' with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
      have hnot : cA ⟨i0, 0⟩ ∉ S_in := fun hm => by
        rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
        exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
      have hcs : S_in.card = L_in0.card := Finset.card_image_of_injective _ (fun l₁ l₂ hEq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, hcs] at hle; omega
    let Others := Finset.univ.erase i0
    let I_RH := Others.filter (fun i => ∃ l : Fin a[i], R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
    let I_in := Others \ I_RH
    have hIin_ge2 : ∀ i ∈ I_in, 2 ≤ (starV i ∩ K_star).card := fun i hi => by
      have hnoRH : ∀ l : Fin a[i], ¬ R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := fun l hl =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, l, hl⟩)
      let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
      have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
      have hK := hadj.elim id (fun h => absurd h (hnoRH l0))
      have hne : cA ⟨i, 0⟩ ≠ cA ⟨i, l0.succ⟩ := fun h =>
        Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
      have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | h2
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hK.1⟩
        · rw [Finset.mem_singleton.mp h2]
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hK.2.1⟩
      have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
    have hK_sum : (starV i0 ∩ K_star).card + 2 * I_in.card ≤ K_star.card := by
      have hi0_not : i0 ∉ I_in := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have hsum : (starV i0 ∩ K_star).card + ∑ i ∈ I_in, (starV i ∩ K_star).card =
          ∑ i ∈ insert i0 I_in, (starV i ∩ K_star).card :=
        (Finset.sum_insert (f := fun i => (starV i ∩ K_star).card) hi0_not).symm
      have h2le : 2 * I_in.card ≤ ∑ i ∈ I_in, (starV i ∩ K_star).card := by
        calc 2 * I_in.card = ∑ _ ∈ I_in, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum hIin_ge2
      have hbi : ∑ i ∈ insert i0 I_in, (starV i ∩ K_star).card ≤ K_star.card := by
        rw [← Finset.card_biUnion (fun i _ j _ hij =>
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
      omega
    have hpart_oth : I_in.card + I_RH.card + 1 = a.length := by
      have hsub : I_RH ⊆ Others := Finset.filter_subset _ _
      have hO : Others.card = a.length - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      have hsd : I_in.card = Others.card - I_RH.card := Finset.card_sdiff_of_subset hsub
      have := Finset.card_le_card hsub; have := isValidSeq_length_pos ha; omega
    by_cases hL0 : L_out0.card = 0
    · -- `k_0 ≥ D + 1 ≥ 5 ≥ 4`, so `2 * |I_in| + 4 ≤ 2 * w + 1` ⇒ `|I_in| + 2 ≤ w`!
      have hIRH_le : I_RH.card ≤ matchingNum R_H :=
        starForest_hit_le_matchingNum cA (fun i hi => (Finset.mem_filter.mp hi).2)
      omega
    · -- `L_out0.card ≥ 1`: star `0` ALSO hits `R_H`, so `1 + I_RH.card ≤ matchingNum R_H` and `k_0 ≥ 3`!
      obtain ⟨l0, hl0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hL0)
      have hl0K : cA ⟨i0, l0.succ⟩ ∉ K_star := (Finset.mem_filter.mp hl0).2
      have h0RH : R_H.Adj (cA ⟨i0, 0⟩) (cA ⟨i0, l0.succ⟩) :=
        (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l0)).elim
          (fun h => absurd h.2.1 hl0K) id
      have hIRH_plus : (insert i0 I_RH).card ≤ matchingNum R_H :=
        starForest_hit_le_matchingNum cA (fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact ⟨l0, h0RH⟩
          · exact (Finset.mem_filter.mp hi').2)
      have hi0_not : i0 ∉ I_RH := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      rw [Finset.card_insert_of_notMem hi0_not] at hIRH_plus
      omega
  -- Split into Case A (`r + s_ex + 1 ≤ matchingNum H_2`) vs Case B (`matchingNum H_2 ≤ r + s_ex`)!
  by_cases hcaseA : r + s_ex + 1 ≤ matchingNum H_2
  · obtain ⟨R_H, hRH_le, hRH_nu, hRH_rem⟩ := deg_le_two_nu_drop_exact_minus_one hH2_deg2 hcaseA
    let R := inducedOn G K_star ⊔ R_H
    have hRle : R ≤ G := sup_le (fun _ _ h => h.2.2) (fun _ _ h => (hRH_le h).1.1.1)
    rcases hArr R hRle with hred | ⟨⟨cB⟩⟩
    · exfalso; have := hstar0_drop R_H hRH_le hred; omega
    · have hBcov : ∀ x y, (G \ R).Adj x y →
          (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U ∨ y ∈ X ∪ U ∨ (H_2 \ R_H).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun ⟨hx, hy⟩ => hnotR (Or.inl ⟨hx, hy, hGxy⟩)
        have hnotRH : ¬ R_H.Adj x y := fun h => hnotR (Or.inr h)
        by_cases hx : x ∈ X ∪ U
        · exact Or.inr (Or.inl hx)
        · by_cases hy : y ∈ X ∪ U
          · exact Or.inr (Or.inr (Or.inl hy))
          · simp only [Finset.mem_union, not_or] at hx hy
            exact Or.inr (Or.inr (Or.inr ⟨⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hx.1, hy.1⟩, hx.2, hy.2⟩, hnotRH⟩))
      have hb_le := starForest_len_le_cover_matching false hBcov hb cB
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hb_le
      have hXU := Finset.card_union_le X U
      change matchingNum (H_2 \ R_H) + (r + s_ex + 1) ≤ matchingNum H_2 + 1 at hRH_rem
      omega
  · push Not at hcaseA
    set q_S := r + s_ex - matchingNum H_2
    by_cases hqS0 : q_S = 0
    · let R := inducedOn G K_star ⊔ H_2
      have hRle : R ≤ G := sup_le (fun _ _ h => h.2.2) (fun _ _ h => h.1.1.1)
      rcases hArr R hRle with hred | ⟨⟨cB⟩⟩
      · exfalso; have := hstar0_drop H_2 le_rfl hred; omega
      · have hBcov : ∀ x y, (G \ R).Adj x y →
            (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U ∨ y ∈ X ∪ U ∨
            (⊥ : SimpleGraph (Fin N)).Adj x y := by
          intro x y ⟨hGxy, hnotR⟩
          have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun ⟨hx, hy⟩ => hnotR (Or.inl ⟨hx, hy, hGxy⟩)
          by_cases hx : x ∈ X ∪ U
          · exact Or.inr (Or.inl hx)
          · by_cases hy : y ∈ X ∪ U
            · exact Or.inr (Or.inr (Or.inl hy))
            · exfalso; simp only [Finset.mem_union, not_or] at hx hy
              exact hnotR (Or.inr ⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hx.1, hy.1⟩, hx.2, hy.2⟩)
        have hb_le := starForest_len_le_cover_matching false hBcov hb cB
        have hbot0 : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
          apply Nat.eq_zero_of_le_zero
          obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
          have hMe : M = ⊥ := le_bot_iff.mp hMle; subst hMe; simp at hMc; omega
        simp only [Bool.false_eq_true, ↓reduceIte, hbot0, zero_add] at hb_le
        have hXU := Finset.card_union_le X U
        omega
    · let S := X ∪ U
      obtain ⟨S_R, hSR_sub, hSR_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right q_S S.card)
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S_R ∨ y ∈ S_R ∨ H_2.Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨p1, p2⟩ => Or.inl ⟨p2, p1⟩)
            (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
              (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
      · exfalso
        have hle := starForest_len_le_cover_matching (G₀ := R) true
          (fun _ _ h => h.2.elim (fun h1 => Or.inl ⟨rfl, h1⟩)
            (fun h1 => h1.elim (fun h2 => Or.inr (Or.inl h2))
              (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
                (fun h3 => Or.inr (Or.inr (Or.inr h3)))))) ha cA
        simp only [↓reduceIte] at hle
        have : S_R.card ≤ q_S := by rw [hSR_card]; exact Nat.min_le_left ..
        omega
      · have hBcov : ∀ x y, (G \ R).Adj x y →
            (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S \ S_R ∨ y ∈ S \ S_R ∨
            (⊥ : SimpleGraph (Fin N)).Adj x y := by
          intro x y ⟨hGxy, hnotR⟩
          have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
          have hxNotSR : x ∉ S_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl h)⟩
          have hyNotSR : y ∉ S_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl h))⟩
          by_cases hx : x ∈ S
          · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxNotSR⟩))
          · by_cases hy : y ∈ S
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hy, hyNotSR⟩)))
            · exfalso; simp only [S, Finset.mem_union, not_or] at hx hy
              exact hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr
                ⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hx.1, hy.1⟩, hx.2, hy.2⟩))⟩
        have hb_le := starForest_len_le_cover_matching false hBcov hb cB
        have hbot0 : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
          apply Nat.eq_zero_of_le_zero
          obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
          have hMe : M = ⊥ := le_bot_iff.mp hMle; subst hMe; simp at hMc; omega
        simp only [Bool.false_eq_true, ↓reduceIte, hbot0, add_zero] at hb_le
        have hsd : (S \ S_R).card = S.card - min q_S S.card := by
          rw [Finset.card_sdiff_of_subset hSR_sub, hSR_card]
        have hXU : S.card ≤ X.card + U.card := Finset.card_union_le X U
        have hb_pos := isValidSeq_length_pos hb
        omega

/-- Shared context for Gap 3 Leaf 2 Subgoal 2 (`1 ∉ T`, `Δ + 1 ≤ countGe a_top 2`, `T ≠ ∅`),
equipped with the exact Lovász-aware downward peeling `Us`. -/
structure Sub2Ctx where
  N : ℕ
  D : ℕ
  G : SimpleGraph (Fin N)
  hdeg : ∀ v : Fin N, G.degree v ≤ D
  n : List ℕ
  m : List ℕ
  hn : IsValidSeq n
  hm : IsValidSeq m
  d : ℕ
  S : Finset ℕ
  hS : ∀ x ∈ S, x ≤ d
  hG : ArrowsFam G (shiftFam n m d S 0)
  hell : ellFam (shiftFam n m d S 0) 2 = D + 1
  a_top : List ℕ
  b_top : List ℕ
  x₀ : ℕ
  hx₀S : x₀ ∈ S
  hmem : (a_top, b_top) ∈ shiftFam n m d S 0
  ha_eq : a_top = n.drop x₀
  hb_eq : b_top = m.drop (d - x₀)
  ha_val : IsValidSeq a_top
  hb_val : IsValidSeq b_top
  haD : a_top[0]'(isValidSeq_length_pos ha_val) = D
  hb2 : b_top[0]'(isValidSeq_length_pos hb_val) = 2
  hcaD1 : countGe a_top D = 1
  hcb2 : countGe b_top 2 = 1
  hbt_ge2 : 2 ≤ b_top.length
  K_star : Finset (Fin N)
  X : Finset (Fin N)
  hK : OddDegDComp G D K_star
  hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1
  hWtop_lb : 1 ≤ layerW (shiftFam n m d S 0) (D + 1)
  hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1
  hW2_eq : layerW (shiftFam n m d S 0) 2 = max (countGe a_top 2 + b_top.length - 1) a_top.length
  hTne : ¬ ∀ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h ≤
    (K_star.card / 2 + X.card) +
    layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
      (finsetAdd S (achievableSet [K_star] X)) 0) h
  h1T : layerW (shiftFam n m d S 0) 1 ≤ (K_star.card / 2 + X.card) +
    layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
      (finsetAdd S (achievableSet [K_star] X)) 0) 1
  hbig_c2 : K_star.card / 2 + X.card + 1 ≤ countGe a_top 2

namespace Sub2Ctx

abbrev w (ctx : Sub2Ctx) : ℕ := ctx.K_star.card / 2
abbrev r (ctx : Sub2Ctx) : ℕ := ctx.X.card
abbrev Δ (ctx : Sub2Ctx) : ℕ := ctx.w + ctx.r
abbrev H (ctx : Sub2Ctx) : SimpleGraph (Fin ctx.N) := deleteVertsEdges (delIntEdges ctx.G ctx.K_star) ctx.X
abbrev c2_ex_nat (ctx : Sub2Ctx) : ℕ := countGe ctx.a_top 2 - (ctx.Δ + 1)
abbrev t_m2_nat (ctx : Sub2Ctx) : ℕ := ctx.b_top.length - 2
end Sub2Ctx

end Erdos561
