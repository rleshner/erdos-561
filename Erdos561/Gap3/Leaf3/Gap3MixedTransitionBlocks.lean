module

public import Erdos561.Gap3.Leaf3.Gap3MixedArea
import all Erdos561.Gap3.Leaf3.Gap3SingletonLargeRedTransition
import all Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TBr2A

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

private theorem mixed_rows_area
    {N D d g : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0))) (hg : g ∈ Icc 1 D)
    {C : List (Finset (Fin N))} (hnd : C.Nodup) (hdis : C.Pairwise Disjoint)
    (hc : ∀ K ∈ C, OddDegDComp G D K) {w : ℕ}
    (hw : (C.map (fun K => (K.card - 1) / 2)).sum = w) (hwp : 0 < w)
    (cost : ℕ → ℕ) (bonus : ℕ)
    (hpaid : layerW (shiftFam n m d S 0) (D + 1) + (∑ h ∈ Icc 1 D, cost h) ≤ prefixCredit G D C)
    (hrows : ∀ h ∈ Icc 1 D, layerW (shiftFam n m d S 0) h + (if h = D then bonus else 0) ≤
      w + layerW (shiftFam n m (d + w) (finsetAdd S (achievableSet C ∅)) 0) h +
      cost h + (if h = g then bonus else 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  apply gap3_mixed_full_area hD hn hm hS hG hell ih hnd hdis hc (X := ∅)
    (by simp [deleteVertsEdges_empty]) (by simpa using hw) hwp
  have hi := Finset.sum_le_sum hrows
  have hDmem : D ∈ Icc 1 D := mem_Icc.mpr ⟨by omega, le_rfl⟩
  simp only [sum_add_distrib, Finset.sum_ite_eq', hg, if_true,
    hDmem, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hi
  omega

private theorem mixed_list_credit_le_mass {N D : ℕ} {G : SimpleGraph (Fin N)}
    {C : List (Finset (Fin N))} (hc : ∀ K ∈ C, OddDegDComp G D K) :
    prefixCredit G D C ≤ prefixMass C := by
  induction C with
  | nil => simp [prefixCredit, prefixMass]
  | cons K C ih =>
    have hrem := ih (fun L hL => hc L (by simp [hL]))
    have hb := oddDegDComp_two_mul_w_ge_D (hc K (by simp))
    change (D - bdryDef G D K) / 2 + prefixCredit G D C ≤ K.card / 2 + prefixMass C
    omega

/-- Extract one of the two funded groups or their union at a unique mixed row.
When a group exhausts the red sequence at a blue row, use the full-extraction estimate. -/
theorem mixed_transition_blocks_close {N D d g : ℕ} {G : SimpleGraph (Fin N)} {n m a b l z : List ℕ}
    {S : Finset ℕ} (hD : 5 ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0))) (hg : g ∈ Icc 4 D)
    (hanchor : (a, b) ∈ shiftFam n m d S 0) (hpair : (l, z) ∈ shiftFam n m d S 0)
    (haD : 0 < countGe a D) (hb₂ : 0 < countGe b 2)
    (htop : countGe a D + countGe b 2 - 1 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (hlen : 2 * countGe a 2 < l.length)
    (hupper : layerW (shiftFam n m d S 0) g < countGe a 2)
    (hp : 0 < countGe l 2) (hq : 0 < countGe z (g - 1))
    (hmid : layerW (shiftFam n m d S 0) g = countGe l 2 + countGe z (g - 1) - 1)
    (hlo : ∀ h ∈ Icc 1 (g - 1), 0 < countGe z h ∧
      layerW (shiftFam n m d S 0) h = l.length + countGe z h - 1)
    (hhi : ∀ h ∈ Icc (g + 1) D, countGe a h ≤ b.length ∧ countGe a (h - 1) ≤ b.length ∧
        layerW (shiftFam n m d S 0) h ≤ max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1))
    (hlast : g < D → layerW (shiftFam n m d S 0) D ≤ b.length + layerW (shiftFam n m d S 0) (D + 1) - 1)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdis : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hfund : D * layerW (shiftFam n m d S 0) (D + 1) ≤ 2 * prefixCredit G D Ks)
    (hsec : ∀ h, 4 ≤ h → countGe a (h - 1) + countGe b 2 - 1 ≤ b.length)
    (heavy : ∀ w v, w + v = prefixMass Ks → layerW (shiftFam n m d S 0) (D + 1) ≤ w → w ≤ v →
      l.length ≤ v → (layerW (shiftFam n m d S 0) g ≤ 2 * w ∨ g < D) →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let W := layerW (shiftFam n m d S 0)
  let top := W (D + 1)
  let post := fun (C : List (Finset (Fin N))) (w h : ℕ) =>
    layerW (shiftFam n m (d + w) (finsetAdd S (achievableSet C ∅)) 0) h
  let Goal := targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard
  change Goal
  change W g < countGe a 2 at hupper
  change W g = _ at hmid
  change 2 ≤ top at hW
  change _ ≤ top at htop
  have hgI := mem_Icc.mp hg
  have hg' := mem_Icc.mpr (show 1 ≤ g ∧ g ≤ D by omega)
  have hv := isValidFam_shiftFam hn hm d S 0
  have t₁ := ns_countGe_one_eq_length (hv _ hanchor).2
  have l₁ := ns_countGe_one_eq_length (hv _ hpair).1
  change countGe b 1 = b.length at t₁
  change countGe l 1 = l.length at l₁
  have b₂le : countGe b 2 ≤ b.length := List.length_filter_le ..
  let wt (C : List (Finset (Fin N))) := (C.map (fun K => (K.card - 1) / 2)).sum
  have mass {C : List (Finset (Fin N))} (hc : ∀ K ∈ C, OddDegDComp G D K) :
      wt C = prefixMass C := component_mass_eq_prefixMass hc
  have transfer {C : List (Finset (Fin N))} {w y h u j}
      (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J) (hw : wt C = w)
      (hy : y ∈ achievableSet C ∅) {r s : List ℕ} (hr : (r, s) ∈ shiftFam n m d S 0)
      (hh : 1 ≤ h) (hu : h + 1 ≤ u + j) (hrp : y < countGe r u) (hbp : w - y < countGe s j) :
      countGe r u + countGe s j - 1 ≤ w + post C w h := by
    have hd := layerW_drop_of_achievable_k0 hn hm hS hr nd (fun J hj => (co J hj).hodd)
      hy hh hu hrp (by simpa only [card_empty, Nat.add_zero, ← hw, wt] using hbp)
    change _ ≤ ((C.map _).sum + (∅ : Finset (Fin N)).card) + _ at hd
    simpa only [card_empty, Nat.add_zero, ← hw, wt, post] using hd
  have zero (C : List (Finset (Fin N))) : 0 ∈ achievableSet C ∅ :=
    mem_achievableSet_iff.mpr ⟨∅, empty_subset _, 0, by simp, by simp⟩
  have full {C : List (Finset (Fin N))} (h : C.Nodup) : prefixMass C ∈ achievableSet C ∅ :=
    mem_achievableSet_iff.mpr
      ⟨C.toFinset, Subset.rfl, 0, by simp, by rw [List.sum_toFinset _ h]; simp [prefixMass]⟩
  have low {C : List (Finset (Fin N))} (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J)
      (hl : prefixMass C < l.length) {h : ℕ} (hi : h ∈ Icc 1 (g - 1)) :
      W h ≤ prefixMass C + post C (prefixMass C) h := by
    obtain ⟨hz, he⟩ := hlo h hi
    have hd := transfer nd co (mass co) (full nd) hpair (mem_Icc.mp hi).1 (u := 1) (j := h)
      (by omega) (by omega) (by omega)
    rw [l₁] at hd
    exact he.le.trans hd
  have mid {C : List (Finset (Fin N))} (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J)
      {y : ℕ} (hy : y ∈ achievableSet C ∅) (hr : y < countGe l 2) (hb : prefixMass C - y < countGe z (g - 1)) :
      W g ≤ prefixMass C + post C (prefixMass C) g :=
    hmid.le.trans (transfer nd co (mass co) hy hpair (by omega) (by omega) hr hb)
  have choose (P Q : List (Finset (Fin N))) (heq : Ks.Perm (P ++ Q))
      (hpC : top ≤ prefixCredit G D P) (hqC : top ≤ prefixCredit G D Q)
      (hord : prefixMass P ≤ prefixMass Q) : Goal := by
    let w := prefixMass P
    let v := prefixMass Q
    let T := P ++ Q
    have nT : T.Nodup := heq.nodup_iff.mp hnd
    have dT : T.Pairwise Disjoint :=
      (heq.pairwise_iff (fun {_ _} h => Disjoint.symm h)).mp hdis
    have subP : P.Sublist T := List.sublist_append_left ..
    have subQ : Q.Sublist T := List.sublist_append_right ..
    have cT (K) (hk : K ∈ T) := hcomp K (heq.mem_iff.mpr hk)
    have cP (K) (hk : K ∈ P) := cT K (subP.subset hk)
    have cQ (K) (hk : K ∈ Q) := cT K (subQ.subset hk)
    have nP := nT.sublist subP
    have nQ := nT.sublist subQ
    have dP := dT.sublist subP
    have dQ := dT.sublist subQ
    have hwpos := mixed_list_credit_le_mass cP
    have hvpos := mixed_list_credit_le_mass cQ
    change _ ≤ w at hwpos
    change _ ≤ v at hvpos
    change w ≤ v at hord
    have sumMass : prefixMass T = w + v := by simp [T, w, v, prefixMass]
    have total : w + v = prefixMass Ks := sumMass.symm.trans ((heq.map (fun K => K.card / 2)).sum_eq.symm)
    have harea {C : List (Finset (Fin N))} (nd : C.Nodup) (dis : C.Pairwise Disjoint)
        (co : ∀ K ∈ C, OddDegDComp G D K) {s : ℕ} (hs : prefixMass C = s) (hpos : 0 < s)
        (cost : ℕ → ℕ) (bonus : ℕ) (paid : top + (∑ h ∈ Icc 1 D, cost h) ≤ prefixCredit G D C)
        (hrows : ∀ h ∈ Icc 1 D, W h + (if h = D then bonus else 0) ≤
          s + post C s h + cost h + (if h = g then bonus else 0)) : Goal :=
      mixed_rows_area (by omega) hn hm hS hG hell ih hg' nd dis co ((mass co).trans hs)
        hpos cost bonus paid hrows
    have basic {C : List (Finset (Fin N))} (nd : C.Nodup) (dis : C.Pairwise Disjoint)
        (co : ∀ K ∈ C, OddDegDComp G D K) (hc : top ≤ prefixCredit G D C)
        (hl : prefixMass C < l.length) (hmass : W g ≤ prefixMass C) : Goal := by
      apply harea nd dis co rfl (by omega : 0 < prefixMass C) (fun _ => 0) 0 (by simpa using hc)
      simp only [ite_self, Nat.add_zero]
      intro h hi
      by_cases hlow : h < g
      · exact low nd co hl (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by omega⟩)
      · have ha : W h ≤ W g := layerW_antitone_h _ (by omega)
        omega
    have fullC : prefixCredit G D T = prefixCredit G D P + prefixCredit G D Q := by simp [T, prefixCredit]
    -- If the transition width covers twice the lighter mass, an extreme shift preserves it.
    by_cases hlight : 2 * w ≤ W g ∧ (w < b.length ∨ g = D)
    · apply harea nP dP cP (s := w) rfl (by omega) (fun _ => 0) 0 (by simpa using hpC)
      simp only [ite_self, Nat.add_zero]
      intro h hi
      have hh := mem_Icc.mp hi
      rcases lt_trichotomy h g with hlow | rfl | hhigh
      · have hl := low nP cP (by change w < _; omega) (mem_Icc.mpr ⟨hh.1, by omega⟩)
        omega
      · by_cases hp' : w < countGe l 2
        · have hx := mid nP cP (full nP) hp' (by omega)
          omega
        · have hx := mid nP cP (zero P) hp (by change w - 0 < _; omega)
          omega
      · obtain ⟨_, _, hu⟩ := hhi h (mem_Icc.mpr ⟨by omega, hh.2⟩)
        change W h ≤ _ at hu
        have hn := ns_countGe_antitone a hh.2
        have htrans := transfer nP cP (mass cP) (zero P) hanchor hh.1 (u := h) (j := 1)
          (by omega) (by omega) (by change w - 0 < _; omega)
        rw [t₁] at htrans
        change _ ≤ w + post P w h at htrans
        have hsecondary := hsec h (by omega)
        omega
    by_cases hheavy : l.length ≤ v
    · apply heavy w v total (show top ≤ w by omega) hord hheavy
      change W g ≤ 2 * w ∨ g < D
      omega
    -- Once a block covers row g, monotonicity covers all subsequent rows.
    by_cases hqbig : W g ≤ v
    · exact basic nQ dQ cQ (by omega) (by omega) hqbig
    have htl : prefixMass T < l.length := by omega
    by_cases hboth : W g ≤ w + v
    · exact basic nT dT cT (by omega) htl (by omega)
    have ht : b.length ≤ w := by omega
    have hgd : g < D := by omega
    -- Use both groups. The unused mass at the terminal row pays the possible deficit at g.
    let cost := fun h : ℕ => if h = D then top else 0
    have hDm : D ∈ Icc 1 D := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsum : ∑ h ∈ Icc 1 D, cost h = top := by simp [cost, hDm]
    apply harea nT dT cT sumMass (by omega) cost v (by omega)
    intro h hi
    have hh := mem_Icc.mp hi
    rcases lt_trichotomy h g with hlo' | heq | hhi'
    · rw [if_neg (by omega : h ≠ D), if_neg hlo'.ne]
      have hlow := low nT cT htl (mem_Icc.mpr ⟨hh.1, by omega⟩)
      rw [sumMass] at hlow
      omega
    · subst h
      rw [if_neg (by omega : g ≠ D), if_pos rfl]
      have hy : w ∈ achievableSet T ∅ := mem_achievableSet_iff.mpr
        ⟨P.toFinset, fun K hk => List.mem_toFinset.mpr (subP.subset (List.mem_toFinset.mp hk)),
          0, by simp, by rw [List.sum_toFinset _ nP]; simp [w, prefixMass]⟩
      by_cases hfull : w + v < countGe l 2
      · have hm := mid nT cT (full nT) (by omega) (by omega)
        rw [sumMass] at hm
        omega
      by_cases hzero : w + v < countGe z (g - 1)
      · have hm := mid nT cT (zero T) hp (by omega)
        rw [sumMass] at hm
        omega
      by_cases hpart : w < countGe l 2 ∧ v < countGe z (g - 1)
      · have hm := mid nT cT hy hpart.1 (by omega)
        rw [sumMass] at hm
        omega
      omega
    · rw [if_neg hhi'.ne']
      by_cases hend : h = D
      · subst h
        rw [if_pos rfl]
        have hbound := hlast hgd
        change W D ≤ b.length + top - 1 at hbound
        have ec : cost D = top := if_pos rfl
        omega
      · rw [if_neg hend]
        obtain ⟨hu, hv, hs⟩ := hhi h (mem_Icc.mpr ⟨by omega, hh.2⟩)
        change W h ≤ _ at hs
        omega
  -- Stop the first block when its credit reaches the top width. The rest still covers it.
  have enough : 2 * top + D / 2 ≤ prefixCredit G D Ks + 1 := by
    change D * top ≤ 2 * prefixCredit G D Ks at hfund
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hD
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hW
    rw [ha, hb] at hfund ⊢
    simp only [Nat.add_mul, Nat.mul_add] at hfund
    omega
  obtain ⟨P, Q, hPQ, hP, hcap⟩ := split_at_credit (fun K : Finset (Fin N) => (D - bdryDef G D K) / 2)
    (cap := D / 2) Ks (fun _ _ => by omega) (W := top) (by omega)
    (by change _ ≤ prefixCredit G D Ks; omega)
  change top ≤ prefixCredit G D P at hP
  change prefixCredit G D P < top + D / 2 at hcap
  have es : prefixCredit G D Ks = prefixCredit G D P + prefixCredit G D Q := by simp [hPQ, prefixCredit]
  have hQ : top ≤ prefixCredit G D Q := by omega
  rcases le_total (prefixMass P) (prefixMass Q) with l | l
  · exact choose P Q (hPQ ▸ List.Perm.refl _) hP hQ l
  · exact choose Q P (hPQ ▸ List.perm_append_comm) hQ hP l

/-- A genuine mixed transition closes by a funded sublist or by charging its
pure-blue prefix to the red length of the transition witness. -/
theorem gap3_mixed_transition_close {N D d g x₀ c Δ : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ} (hD : 5 ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdis : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hfund : D * layerW (shiftFam n m d S 0) (D + 1) ≤ 2 * prefixCredit G D Ks)
    {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hΔ : (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card = Δ) (hc : 3 ≤ c)
    (hlow : ∀ h ∈ Icc 1 (c - 1), layerW (shiftFam n m d S 0) h ≤ Δ +
      layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) h)
    (hsec : ∀ h, 4 ≤ h → countGe a (h - 1) + countGe b 2 - 1 ≤ b.length)
    (hx₀ : x₀ ∈ S) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hg : g ∈ Icc 4 D) (hbig : b.length < countGe a 2)
    (hupper : layerW (shiftFam n m d S 0) g < countGe a 2)
    (htr : W1TransitionHeight n m d S x₀ g) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  have hd3 : 3 ≤ D := by omega
  obtain ⟨x, hx, hlt, hpair, hlen, hr, hb, hwg, hlo, hhi, hlast⟩ :=
    mixed_rows_transition hd3 hdeg hn hm hS hG hnu hp haD hb2 hx₀ hax hbx hbig hg htr
  have val := isValidFam_shiftFam hn hm d S 0
  have hDpos :=
    (getElem_ge_iff_lt_countGe (val _ hp).1.2.2 (isValidSeq_length_pos (val _ hp).1) D).mp haD.ge
  have h₂pos :=
    (getElem_ge_iff_lt_countGe (val _ hp).2.2.2 (isValidSeq_length_pos (val _ hp).2) 2).mp hb2.ge
  have hlayers := shiftFam_layerW_upper_k0 hd3 hn hm hS hp haD hb2
  have hgI := mem_Icc.mp hg
  apply mixed_transition_blocks_close hD hn hm hS hG hell ih hg hp hpair hDpos h₂pos
    hlayers.2.2.2 hW hlen hupper hr hb hwg hlo hhi hlast hnd hdis hcomp hfund hsec
  intro w v hsum hwp hwv hheavy hsmall
  have mass := component_mass_eq_prefixMass hcomp
  have hbnd : (n.drop x).length + min w (n.drop x).length ≤ Δ := by omega
  have hpos : 0 < Δ := by omega
  apply gap3_mixed_full_area hd3 hn hm hS hG hell ih hnd hdis hcomp heX hΔ hpos
  have hnuA := w1_matching_at_anchor val hlayers.1 hnu
  have h₁ := (hlo 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).2
  rw [ns_countGe_one_eq_length (val _ hpair).2] at h₁
  rw [hlayers.1] at h₁
  change a.length + b.length - 1 = (n.drop x).length + (m.drop (d - x)).length - 1 at h₁
  have hla := isValidSeq_length_pos (val _ hpair).1
  have hlb := isValidSeq_length_pos (val _ hpair).2
  change 0 < (n.drop x).length at hla
  change 0 < (m.drop (d - x)).length at hlb
  have hnuX : matchingNum G ≤ (m.drop (d - x)).length + (n.drop x).length - 2 := by omega
  -- The matching bound covers the sum of the blue counts below g in the full extraction.
  have hcon := gap3_mixed_prefix_area (W := layerW F)
    (post := layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0))
    (q := countGe (m.drop (d - x))) hc (mem_Icc.mpr ⟨by omega, hgI.2⟩) hbnd
    (show layerW F g ≤ 2 * min w (n.drop x).length ∨
      g < D ∧ 2 * layerW F g ≤ (n.drop x).length by
      change layerW F g < _ at hupper
      change layerW F g ≤ _ ∨ _ at hsmall
      omega)
    (fun h hh hlt => hlow h (mem_Icc.mpr ⟨(mem_Icc.mp hh).1, by omega⟩))
    (fun h hh _ hlt => ((hlo h (mem_Icc.mpr ⟨(mem_Icc.mp hh).1, by omega⟩)).2.le.trans (Nat.sub_le ..)))
    (fun _ _ hle => layerW_antitone_h F hle)
    (gap3_mixed_blue_tail hd3 hdeg (val _ hpair).1 (val _ hpair).2 (hG _ hpair) hnuX)
    (min_le_right ..)
  change D * layerW F (D + 1) ≤ 2 * prefixCredit G D Ks at hfund
  have h2 := Nat.mul_le_mul_right (layerW F (D + 1)) (by omega : 2 ≤ D)
  change (∑ h ∈ Icc 1 D, layerW F h) + layerW F (D + 1) ≤ _
  omega

end Erdos561
