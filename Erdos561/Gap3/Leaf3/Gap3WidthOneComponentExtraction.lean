module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3
public import Erdos561.Gap3.Leaf3.Gap3Leaf3Common

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

/-- Passing a common amount of edge credit from the terminal row to one chosen row
preserves the total bound in the singleton-width induction. -/
private theorem w1_component_area {N D d g : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} {S : Finset ℕ} (hD : 3 ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (htop : layerW (shiftFam n m d S 0) (D + 1) = 1) (hg : g ∈ Icc 1 D)
    {C : List (Finset (Fin N))} (hnd : C.Nodup) (hdis : C.Pairwise Disjoint)
    (hcomp : ∀ K ∈ C, OddDegDComp G D K) {w : ℕ}
    (hw : (C.map (fun K => (K.card - 1) / 2)).sum = w) (hwpos : 0 < w)
    (hc : 0 < (C.map (fun K => (D - bdryDef G D K) / 2)).sum) (bonus : ℕ)
    (hrows : ∀ h ∈ Icc 1 D, layerW (shiftFam n m d S 0) h + (if h = D then bonus else 0) ≤
      w + layerW (shiftFam n m (d + w) (finsetAdd S (achievableSet C ∅)) 0) h +
      (if h = g then bonus else 0)) : targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  apply multi_K_sum_drop_IH_close hD hn hm hS hG hell ih (Ks := C) hnd hdis (fun _ h => h)
    hcomp (X:=∅) (by simp [deleteVertsEdges_empty]) (by simp only [hw, card_empty, Nat.add_zero]; omega)
  simp only [hw, card_empty, Nat.add_zero]
  have hi := Finset.sum_le_sum hrows
  have hDmem : D ∈ Icc 1 D := mem_Icc.mpr ⟨by omega, le_rfl⟩
  simp only [sum_add_distrib, Finset.sum_ite_eq', hg, if_true,
    hDmem, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hi
  have hs := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  have hI : Icc 1 (D + 1) = insert (D + 1) (Icc 1 D) := by ext h; simp; omega
  rw [hI, Finset.sum_insert (by simp), htop] at hs
  have hpost := sum_layerW_Icc_le_targetLFam_l3
    (isValidFam_shiftFam hn hm (d + w) (finsetAdd S (achievableSet C ∅)) 0) D
  omega

/-- If the lower rows have one blue endpoint and the upper rows have the anchor red
endpoint, two disjoint odd components pay the sole intervening mixed row. -/
theorem w1_two_component_frontier_close {N D d g : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} {S : Finset ℕ} (hD : 3 ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (htop : layerW (shiftFam n m d S 0) (D + 1) = 1)
    {a b l z : List ℕ} (hanchor : (a, b) ∈ shiftFam n m d S 0) (hwit : (l, z) ∈ shiftFam n m d S 0)
    {K L : Finset (Fin N)} (hK : OddDegDComp G D K) (hL : OddDegDComp G D L)
    (hKL : Disjoint K L) (hord : K.card / 2 ≤ L.card / 2)
    (hlen : K.card / 2 + L.card / 2 < l.length) (hg4 : 4 ≤ g) (hgD : g ≤ D)
    (hp : 0 < countGe l 2) (hq : 0 < countGe z (g - 1))
    (hmix : layerW (shiftFam n m d S 0) g ≤ countGe l 2 + countGe z (g - 1) - 1)
    (hlo : ∀ h ∈ Icc 1 (g - 1), 0 < countGe z h ∧
      layerW (shiftFam n m d S 0) h ≤ l.length + countGe z h - 1)
    (hhi : ∀ h ∈ Icc (g + 1) D, 0 < countGe a h ∧
      layerW (shiftFam n m d S 0) h ≤ countGe a h + b.length - 1 ∧ countGe a h ≤ b.length)
    (hlast : g < D → layerW (shiftFam n m d S 0) D ≤ b.length) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let W := layerW (shiftFam n m d S 0)
  let w := K.card / 2
  let v := L.card / 2
  let p := countGe l 2
  let q := countGe z (g - 1)
  change W g ≤ p + q - 1 at hmix
  change 0 < p at hp
  change 0 < q at hq
  change w ≤ v at hord
  change w + v < l.length at hlen
  let val := isValidFam_shiftFam hn hm d S 0
  have hred1 : countGe l 1 = l.length := ns_countGe_one_eq_length (val _ hwit).1
  have hblue1 : countGe b 1 = b.length := ns_countGe_one_eq_length (val _ hanchor).2
  have cardK := oddDegDComp_card_eq hK
  have cardL := oddDegDComp_card_eq hL
  have wk : (K.card - 1) / 2 = w := by dsimp [w]; omega
  have vl : (L.card - 1) / 2 = v := by dsimp [v]; omega
  have wkpos : 0 < w := by have := hK.hge; dsimp [w]; omega
  have ek : 0 < (D - bdryDef G D K) / 2 := by have := hK.hb_le; omega
  have hne : K ≠ L := by
    rintro rfl
    have hi := Finset.card_pos.mp (show 0 < K.card by dsimp [w] at wkpos; omega)
    exact (Finset.disjoint_left.mp hKL) (hi.choose_spec) (hi.choose_spec)
  let sub := fun C : List (Finset (Fin N)) => fun mass : ℕ =>
    layerW (shiftFam n m (d + mass) (finsetAdd S (achievableSet C ∅)) 0)
  have transfer {C : List (Finset (Fin N))} {mass y h u j}
      (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J)
      (wt : (C.map (fun J => (J.card - 1) / 2)).sum = mass) (hy : y ∈ achievableSet C ∅)
      {r s : List ℕ} (hr : (r, s) ∈ shiftFam n m d S 0)
      (hpos : 1 ≤ h) (huj : h + 1 ≤ u + j) (hy1 : y < countGe r u) (hy2 : mass - y < countGe s j) :
      countGe r u + countGe s j - 1 ≤ mass + sub C mass h := by
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hr nd (fun J hi => (co J hi).hodd)
      hy hpos huj hy1 (by simpa only [card_empty, Nat.add_zero, wt] using hy2)
    simpa only [card_empty, Nat.add_zero, wt, sub] using hdrop
  have zeroAch (C : List (Finset (Fin N))) : 0 ∈ achievableSet C ∅ :=
    mem_achievableSet_iff.mpr ⟨∅, empty_subset _, 0, by simp, by simp⟩
  have lower {C : List (Finset (Fin N))} {mass h}
      (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J) (wt : (C.map (fun J => (J.card - 1) / 2)).sum = mass)
      (full : mass ∈ achievableSet C ∅) (small : mass < l.length) (hi : h ∈ Icc 1 (g - 1)) :
      W h ≤ mass + sub C mass h := by
    obtain ⟨hb, he⟩ := hlo h hi
    have hh := mem_Icc.mp hi
    have hbnd := transfer nd co wt full hwit hh.1 (u := 1) (j := h) (by omega) (by omega) (by omega)
    rw [hred1] at hbnd
    exact he.trans hbnd
  have middle {C : List (Finset (Fin N))} {mass y}
      (nd : C.Nodup) (co : ∀ J ∈ C, OddDegDComp G D J) (wt : (C.map (fun J => (J.card - 1) / 2)).sum = mass)
      (hy : y ∈ achievableSet C ∅) (hy1 : y < p) (hy2 : mass - y < q) :
      W g ≤ mass + sub C mass g := by
    have hdrop := transfer nd co wt hy hwit (h := g) (u := 2) (j := g - 1) (by omega) (by omega) hy1 hy2
    exact hmix.trans hdrop
  have hg : g ∈ Icc 1 D := mem_Icc.mpr ⟨by omega, hgD⟩
  have d2 : [K, L].Pairwise Disjoint := by simpa using hKL
  have n2 : [K, L].Nodup := by simp [hne]
  have c2 (J) (hJ : J ∈ [K, L]) : OddDegDComp G D J := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ with rfl | rfl <;> assumption
  have t2 : ([K, L].map (fun (J : Finset (Fin N)) => (J.card - 1) / 2)).sum = w + v := by simp [wk, vl]
  have a2 (x) (h : x = w ∨ x = w + v) : x ∈ achievableSet [K, L] ∅ := by
    rcases h with rfl | rfl
    · exact mem_achievableSet_iff.mpr ⟨{K}, by simp, 0, by simp, by simp [w]⟩
    · exact mem_achievableSet_iff.mpr ⟨{K, L}, by simp, 0, by simp, by simp [w, v, hne]⟩
  have hcs : ∀ J ∈ [K], OddDegDComp G D J := by simpa
  have ts : ([K].map (fun (J : Finset (Fin N)) => (J.card - 1) / 2)).sum = w := by simp [wk]
  have fas : w ∈ achievableSet [K] ∅ :=
    mem_achievableSet_iff.mpr ⟨{K}, by simp, 0, by simp, by simp [w]⟩
  -- A single component suffices if its shift preserves the upper red rows and
  -- one of the two mixed counts. Otherwise use both original components.
  by_cases small : w + v < W g ∧ (g = D ∨ w < b.length)
  · apply w1_component_area hD hn hm hS hG hell ih htop hg (List.nodup_singleton K)
      (List.pairwise_singleton ..) hcs ts wkpos (by simpa using ek) 0
    simp only [ite_self, Nat.add_zero]
    intro h hi
    have hh := mem_Icc.mp hi
    change W h ≤ w + sub [K] w h
    rcases lt_trichotomy h g with hlow | heq | hhigh
    · exact lower (List.nodup_singleton K) hcs ts fas (by omega) (mem_Icc.mpr ⟨hh.1, by omega⟩)
    · subst h
      by_cases hy : w < p
      · exact middle (List.nodup_singleton K) hcs ts fas hy (by omega)
      · exact middle (List.nodup_singleton K) hcs ts (zeroAch [K]) hp (by omega)
    · have hs := hhi h (mem_Icc.mpr ⟨by omega, hh.2⟩)
      have ht : w < b.length := by omega
      have hd := transfer (List.nodup_singleton K) hcs ts (zeroAch [K]) hanchor hh.1 (u := h) (j := 1)
        (by omega) hs.1 (by omega)
      rw [hblue1] at hd
      exact hs.2.1.trans hd
  · -- When the two weights alone fall short, the last row has at least v spare.
    let bonus := if w + v < W g then v else 0
    apply w1_component_area hD hn hm hS hG hell ih htop hg n2 d2 c2 t2 (by omega)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega) bonus
    intro h hi
    change W h + (if h = D then bonus else 0) ≤ w + v + sub [K, L] (w + v) h + (if h = g then bonus else 0)
    have hh := mem_Icc.mp hi
    rcases lt_trichotomy h g with hlow | heq | hhigh
    · have low := lower n2 c2 t2 (a2 _ (Or.inr rfl)) hlen (h := h) (mem_Icc.mpr ⟨hh.1, by omega⟩)
      rw [if_neg (by omega : h ≠ D), if_neg hlow.ne]
      omega
    · subst h
      by_cases cheap : W g ≤ w + v
      · have h0 : bonus = 0 := if_neg (by omega)
        rw [h0]; simp; omega
      · have hgd : g ≠ D := by omega
        have hv : bonus = v := if_pos (by omega)
        simp only [if_neg hgd, eq_self, if_true, hv, Nat.add_zero]
        by_cases hfull : w + v < p
        · have := middle n2 c2 t2 (a2 _ (Or.inr rfl)) hfull (by omega); omega
        by_cases hempty : w + v < q
        · have := middle n2 c2 t2 (zeroAch _) hp (by omega); omega
        by_cases hpart : w < p ∧ v < q
        · have := middle n2 c2 t2 (a2 _ (Or.inl rfl)) hpart.1 (by omega); omega
        omega
    · rw [if_neg hhigh.ne']
      have hanti := layerW_antitone_h (shiftFam n m d S 0) hhigh.le
      change W h ≤ W g at hanti
      by_cases cheap : W g ≤ w + v
      · have h0 : bonus = 0 := if_neg (by omega)
        rw [h0]; simp; omega
      · have hgd : g < D := by omega
        have ht : b.length ≤ w := by omega
        have hv : bonus = v := if_pos (by omega)
        rw [hv]
        by_cases hend : h = D
        · subst h
          rw [if_pos rfl]
          have hbound : W D ≤ b.length := hlast hgd
          omega
        · rw [if_neg hend]
          obtain ⟨_, hbound, hle⟩ := hhi h (mem_Icc.mpr ⟨by omega, hh.2⟩)
          change W h ≤ _ at hbound
          omega

end Erdos561
