module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TU1Big
public import Erdos561.Gap3.Leaf3.Gap3Leaf3Br2AEndpoints
public import Erdos561.Gap3.Leaf3.Gap3Leaf3PrefixCount
public import Erdos561.Gap3.Leaf3.Gap3Leaf3No2TBrA

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Split a list when its cumulative credit first reaches the given threshold. -/
private theorem split_at_credit {α : Type*} (f : α → ℕ) {cap : ℕ} (K : List α)
    (hf : ∀ a ∈ K, f a ≤ cap) {W : ℕ} (hW : 1 ≤ W) (hpay : W ≤ (K.map f).sum) :
    ∃ P Q, K = P ++ Q ∧ W ≤ (P.map f).sum ∧ (P.map f).sum < W + cap := by
  induction K generalizing W with
  | nil => simp at hpay; omega
  | cons a L ih =>
    have ha := hf a (by simp)
    simp only [List.map_cons, List.sum_cons] at hpay
    by_cases h : W ≤ f a
    · exact ⟨[a], L, rfl, by simpa using h, by simp; omega⟩
    · obtain ⟨P, Q, hPQ, hlo, hhi⟩ := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
        (W := W - f a) (by omega) (by omega)
      exact ⟨a :: P, Q, by simp [hPQ], by simp; omega, by simp; omega⟩

/-- When the top width is at least two, extraction credit buys two disjoint
blocks. The lighter block has at most half the total component weight. -/
theorem gap3_exists_affordable_half_mass {N D W : ℕ} (hD : 5 ≤ D) (hW : 2 ≤ W)
    {G : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))}
    (hfund : D * W ≤ 2 * prefixCredit G D Ks) :
    ∃ P : List (Finset (Fin N)), P.Sublist Ks ∧ P ≠ [] ∧
      W ≤ prefixCredit G D P ∧ 2 * prefixMass P ≤ prefixMass Ks := by
  have enough : 2 * W + D / 2 ≤ prefixCredit G D Ks + 1 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hD
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hW
    simp only [Nat.add_mul, Nat.mul_add] at hfund
    omega
  obtain ⟨P, Q, hPQ, hP, hcap⟩ := split_at_credit (fun K : Finset (Fin N) => (D - bdryDef G D K) / 2)
    (cap := D / 2) Ks (fun K _ => by omega) (W := W) (by omega)
    (by change W ≤ prefixCredit G D Ks; omega)
  change W ≤ prefixCredit G D P at hP
  change prefixCredit G D P < W + D / 2 at hcap
  have es : prefixCredit G D Ks = prefixCredit G D P + prefixCredit G D Q := by
    simp [hPQ, prefixCredit]
  have ws : prefixMass Ks = prefixMass P + prefixMass Q := by simp [hPQ, prefixMass]
  have nonempty {L : List (Finset (Fin N))} (hL : W ≤ prefixCredit G D L) : L ≠ [] := by
    intro h; simp [h, prefixCredit] at hL; omega
  have hQ : W ≤ prefixCredit G D Q := by omega
  rcases le_total (prefixMass P) (prefixMass Q) with h | h
  · exact ⟨P, hPQ ▸ List.sublist_append_left .., nonempty hP, hP, by omega⟩
  · exact ⟨Q, hPQ ▸ List.sublist_append_right .., nonempty hQ, hQ, by omega⟩

private theorem component_mass_eq_prefixMass
    {N D : ℕ} {G : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))}
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) :
    (Ks.map (fun K => (K.card - 1) / 2)).sum = prefixMass Ks :=
  congrArg List.sum (List.map_congr_left fun K hK => by
    have := oddDegDComp_card_eq (hcomp K hK)
    omega)

/-- Apply extraction induction to an affordable sublist whose mass covers every row drop. -/
theorem gap3_affordable_component_drop_close
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks P : List (Finset (Fin N))} (hnod : Ks.Nodup) (hdis : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) (hP : P.Sublist Ks) (hne : P ≠ []) :
    let F := shiftFam n m d S 0
    let w := prefixMass P
    layerW F (D + 1) ≤ prefixCredit G D P →
    (∀ h ∈ Icc 1 D, layerW F h ≤ w +
        layerW (shiftFam n m (d + w) (finsetAdd S (achievableSet P ∅)) 0) h) →
    targetLFam F ≤ G.edgeSet.ncard := by
  intro F w hcredit hdrop
  have hcompP (K) (hK : K ∈ P) := hcomp K (hP.subset hK)
  have mass : (P.map (fun K => (K.card - 1) / 2)).sum = w := component_mass_eq_prefixMass hcompP
  apply gap3_case0_close hD hn hm hS hG hell ih P (hnod.sublist hP) (hdis.sublist hP)
    hne hcompP ∅ (by simp [deleteVertsEdges_empty]) hcredit
  simpa only [mass, card_empty, add_zero] using hdrop

/-- A large anchor-controlled first trap closes by extracting an affordable
sublist and using either the zero shift or the full shift at each height. -/
theorem gap3_br2a_anchor_close
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hfund : D * layerW (shiftFam n m d S 0) (D + 1) ≤ 2 * prefixCredit G D Ks)
    {Δ c : ℕ} (hmass : prefixMass Ks ≤ Δ) (hc : 3 ≤ c)
    (ht : b.length ≤ Δ)
    (hanch : layerW (shiftFam n m d S 0) c ≤ countGe a c + b.length - 1)
    (hbig : Δ + layerW (shiftFam n m d S 0) (D + 1) ≤ layerW (shiftFam n m d S 0) c) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  obtain ⟨P, hP, hne, hcredit, hhalf⟩ := gap3_exists_affordable_half_mass hD hW hfund
  apply gap3_affordable_component_drop_close (by omega) hn hm hS hG hell hIH hnd hdisj hcomp
    hP hne hcredit
  have hf := isValidFam_shiftFam hn hm d S 0 _ hab
  have hDpos : 0 < countGe a D :=
    (getElem_ge_iff_lt_countGe hf.1.2.2 (isValidSeq_length_pos hf.1) D).mp haD.ge
  have htop := (shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hab haD hb2).2.2.2
  have hcompP (K) (hK : K ∈ P) := hcomp K (hP.subset hK)
  exact br2a_half_mass_preserves_rows (by omega) hdeg hn hm hS hG hnu hab haD hb2 hc ht hanch
    (by omega) (hnd.sublist hP) (fun K hK => (hcompP K hK).hodd)
    (component_mass_eq_prefixMass hcompP) (hhalf.trans hmass)

section

variable
    {N D : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW2 : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    {h_min : ℕ} (hhmin_I : h_min ∈ Finset.Icc 3 (D - 1))
    (hhmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h_min <
      layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hWhmin_ge : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m d S 0) (D + 1) ≤ layerW (shiftFam n m d S 0) h_min)
    (hnoChit_min : layerW (shiftFam n m d S 0) h_min ≤
      max (countGe a_top h_min + b_top.length - 1) (countGe a_top (h_min - 1) + countGe b_top 2 - 1))
    (hbr2A : countGe a_top (h_min - 1) + countGe b_top 2 - 1 ≤
      countGe a_top h_min + b_top.length - 1)

include hD hdeg hn hm hS hG hell hnu hIH hmem haD hb2 hW2 hnd hdisj hK2 hcomp hnuK
  he_del hWtop_2e hHdeg he_X h1_hit hWD_bd hEr hhmin_I hhmin_lt hlo_drop hWhmin_ge hnoChit_min hbr2A

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-- Close Branch 2A when the red endpoint attains the first trapped row. -/
lemma chit_hmin_noChit_br2A_close
    (hJmulti : (Finset.Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≠ {D}) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hf := isValidFam_shiftFam hn hm d S 0 _ hmem
  have hpos : 0 < countGe a_top D :=
    (getElem_ge_iff_lt_countGe hf.1.2.2 (isValidSeq_length_pos hf.1) D).mp haD.ge
  have hbpos := isValidSeq_length_pos hf.2
  have hlast := layerW_ge_countGe_add_of_mem (isValidFam_shiftFam hn hm d S 0) hmem
    (h := D) (u := D) (v := 1) (by omega) hpos
    (by rw [ns_countGe_one_eq_length hf.2]; exact hbpos)
  rw [ns_countGe_one_eq_length hf.2] at hlast
  change countGe a_top D + b_top.length - 1 ≤ layerW (shiftFam n m d S 0) D at hlast
  rw [max_eq_left hbr2A] at hnoChit_min
  exact gap3_br2a_anchor_close hD hdeg hn hm hS hG hell hnu hIH hmem haD hb2 hW2 hnd hdisj
    hcomp hWtop_2e (by rw [← component_mass_eq_prefixMass hcomp]; exact Nat.le_add_right _ _) (mem_Icc.mp hhmin_I).1
    (by omega) hnoChit_min hWhmin_ge

end

end Erdos561
