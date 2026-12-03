module

public import Erdos561.Gap3.Leaf3.Gap3MixedArea
import all Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TBr2A
import all Erdos561.Gap3.Leaf3.Gap3SingletonLargeRedTransition

public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos561

private lemma mixed_fib_bound {D : ℕ} (hD : 6 ≤ D) : D + 1 < Nat.fib D := by
  induction D, hD using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hrec := @Nat.fib_add_two (n - 1)
    have hpos := Nat.fib_pos.mpr (show 0 < n - 1 by omega)
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at hrec
    omega

/-- If the top width approaches the degree, the existing prefix extraction closes directly. -/
theorem mixed_wide_top_close {N D d : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {S : Finset ℕ}
    (hD : 5 ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hfund : D * layerW (shiftFam n m d S 0) (D + 1) ≤ 2 * prefixCredit G D Ks)
    (hwidth : D - 1 ≤ layerW (shiftFam n m d S 0) (D + 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let W := layerW (shiftFam n m d S 0) (D + 1)
  change D * W ≤ _ at hfund
  change D - 1 ≤ W at hwidth
  by_cases heq : D = 5
  · subst D
    apply extraction_close_of_fibonacci_budget (by decide : 3 ≤ 5) hn hm hS hG hell ih hnd hd hc heX
      (by change 1 ≤ W; omega) 3 (by decide) (Or.inr ?_)
    change W + 3 * 2 ≤ _; omega
  have h6 : 6 ≤ D := by omega
  have hdepth := mixed_fib_bound h6
  have har : W + (D - 3) * (D / 2) ≤ prefixCredit G D Ks := by
    have hbound := Nat.mul_le_mul_left (D - 3) (show 2 * (D / 2) ≤ D by omega)
    have hW := Nat.mul_le_mul_left (D - 2) hwidth
    have h2 : D - 2 + 2 = D := by omega
    have h3 : D - 3 + 3 = D := by omega
    have h1 : D - 1 + 1 = D := by omega
    nlinarith only [hW, hbound, hfund, congrArg (· * W) h2, congrArg (· * D) h3,
      congrArg ((D - 2) * ·) h1, congrArg (· * D) h2, h1, h2, h3]
  apply extraction_close_of_fibonacci_budget (by omega) hn hm hS hG hell ih hnd hd hc heX
    (by change 1 ≤ W; omega) (D - 3) ?_ (Or.inr har)
  rwa [show D - 3 + 3 = D by omega]

/-- A red star of degree D uses one unit of the matching bound at every
height through D. This bounds the secondary anchor endpoint uniformly above height three. -/
theorem mixed_secondary_le_length {N D : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hD : 5 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (harr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    (hred : 0 < countGe a D) (hb2 : countGe b 2 ≤ D - 2) {h : ℕ} (hh : 4 ≤ h) :
    countGe a (h - 1) + countGe b 2 - 1 ≤ b.length := by
  have ht := gap3_mixed_blue_tail (by omega : 3 ≤ D) hdeg hb ha (arrows_symm harr) hnu
    (insert 3 (Icc 4 D)) (by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · have := (mem_Icc.mp hi).1
        omega)
  rw [sum_insert (by simp)] at ht
  have hs : ∑ i ∈ Icc 4 D, 1 ≤ ∑ i ∈ Icc 4 D, countGe a i :=
    sum_le_sum fun i hi => hred.trans_le (ns_countGe_antitone _ (mem_Icc.mp hi).2)
  simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at hs
  have := ns_countGe_antitone a (show 3 ≤ h - 1 by omega)
  omega

/-- At any supported shift the sum of the red length and the positive blue
height count is independent of the shift. -/
theorem mixed_blue_width_invariant {d x y h : ℕ} {n m : List ℕ} (hm : IsValidSeq m)
    (hx : x ≤ d) (hy : y ≤ d) (hlx : 0 < (n.drop x).length) (hly : 0 < (n.drop y).length)
    (hqx : 0 < countGe (m.drop (d - x)) h) (hqy : 0 < countGe (m.drop (d - y)) h) :
    (n.drop x).length + countGe (m.drop (d - x)) h =
      (n.drop y).length + countGe (m.drop (d - y)) h := by
  rw [ns_countGe_drop_antitone hm.2.2] at hqx hqy ⊢
  rw [ns_countGe_drop_antitone hm.2.2, List.length_drop, List.length_drop]
  rw [List.length_drop] at hlx hly
  omega

/-- At a wide pure-blue first trap, the red length at any shift retaining a blue
star of that height bounds both upper anchor endpoints in the small-blue case. -/
theorem mixed_short_anchor_bound {N D d x₀ x c h Δ : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hx : x ∈ S) (hpair : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hc : 3 ≤ c) (hh : 4 ≤ h) (ht : 2 * b.length ≤ Δ)
    (hbig : Δ + countGe b 2 ≤ (n.drop x).length + countGe (m.drop (d - x)) c - 1)
    (hqx : 0 < countGe (m.drop (d - x)) c) :
    max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) ≤ (n.drop x).length := by
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hp).1
  have hb : IsValidSeq b := (hf _ hp).2
  have hl : IsValidSeq (n.drop x) := (hf _ hpair).1
  have hz : IsValidSeq (m.drop (d - x)) := (hf _ hpair).2
  have hnuA := w1_matching_at_anchor hf (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).1 hnu
  have hr := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hnuA
  have hr3 := two_three_le_excess a
  have hq3 := two_three_le_excess (m.drop (d - x))
  have hca := ns_countGe_antitone a (show 3 ≤ h - 1 by omega)
  have hcz := ns_countGe_antitone (m.drop (d - x)) hc
  have hbc : countGe b c = 0 := by
    by_contra! hpos
    have := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) c).mpr (show 0 < countGe b c by omega)
    omega
  have hbpos := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hxd := hS _ hx
  have hqδ : countGe (m.drop (d - x)) c ≤ x - x₀ := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hbc
    rw [ns_countGe_drop_antitone hm.2.2] at hqx ⊢
    omega
  have hΔ2 : countGe (m.drop (d - x)) 2 = x - x₀ + countGe b 2 := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hbpos ⊢
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  have hap := isValidSeq_length_pos hl
  have hbp := isValidSeq_length_pos hb
  have hs : (n.drop x).length + (x - x₀) = a.length := by
    rw [hax, List.length_drop, List.length_drop]
    rw [List.length_drop] at hap
    omega
  have hlen : (m.drop (d - x)).length = b.length + (x - x₀) := by
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hbp
    omega
  have hnuB : matchingNum G ≤ (m.drop (d - x)).length + (n.drop x).length - 2 := by omega
  have e := w1_excess_after_twos hD hdeg hz hl (arrows_symm (hG _ hpair)) hnuB
  have e' : excessSum (m.drop (d - x)) < (n.drop x).length := by
    by_contra! hle
    have := w1_length_of_excess hD hdeg hz hl (arrows_symm (hG _ hpair)) hnuB hle
    omega
  have hred4 := mul_countGe_le_excessSum ha (show 2 ≤ h by omega)
  have h3red := Nat.mul_le_mul_right (countGe a h) (show 3 ≤ h - 1 by omega)
  apply max_le
  · by_contra! hbad
    have := w1_length_of_excess hD hdeg ha hb (hG _ hp) hnuA (by omega)
    omega
  · omega

/-- A funded block with at most half the width of row c pays every lower row.
Above c, either a long shifted red sequence transfers the pure blue endpoint, or
a long anchor blue sequence transfers the primary red endpoint. -/
theorem gap3_mixed_half_endpoint_close {N D d c Δ : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ} (hD : 3 ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (hab : (a, b) ∈ shiftFam n m d S 0) (haD : 0 < countGe a D)
    {Ks P : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdis : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) (hsub : P.Sublist Ks) (hne : P ≠ [])
    (hpay : layerW (shiftFam n m d S 0) (D + 1) ≤ prefixCredit G D P)
    (hhalf : 2 * prefixMass P ≤ Δ) (hwide : Δ ≤ layerW (shiftFam n m d S 0) c)
    (hcase : ∀ h ∈ Icc (c + 1) D,
      (∃ l z, (l, z) ∈ shiftFam n m d S 0 ∧ prefixMass P < l.length ∧ 0 < countGe z h ∧
        layerW (shiftFam n m d S 0) h ≤ l.length + countGe z h - 1) ∨
      (prefixMass P < b.length ∧ layerW (shiftFam n m d S 0) h ≤ countGe a h + b.length - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  let w := prefixMass P
  let post := layerW (shiftFam n m (d + w) (finsetAdd S (achievableSet P ∅)) 0)
  have val := isValidFam_shiftFam hn hm d S 0
  have nd := hnd.sublist hsub
  have co (K) (hK : K ∈ P) := hcomp K (hsub.subset hK)
  have wt : (P.map (fun K => (K.card - 1) / 2)).sum = w := component_mass_eq_prefixMass co
  have zero : 0 ∈ achievableSet P (∅ : Finset (Fin N)) :=
    mem_achievableSet_iff.mpr ⟨∅, empty_subset _, 0, by simp, by simp⟩
  have full : w ∈ achievableSet P (∅ : Finset (Fin N)) :=
    mem_achievableSet_iff.mpr
      ⟨P.toFinset, Subset.rfl, 0, by simp, by rw [List.sum_toFinset _ nd]; simp [w, prefixMass]⟩
  have transfer {l z : List ℕ} (hp : (l, z) ∈ F) {u v y h : ℕ}
      (hy : y ∈ achievableSet P (∅ : Finset (Fin N)))
      (hh : 1 ≤ h) (huv : h + 1 ≤ u + v) (hu : y < countGe l u) (hv : w - y < countGe z v) :
      countGe l u + countGe z v - 1 ≤ w + post h := by
    have hd := layerW_drop_of_achievable_k0 hn hm hS hp nd (fun K hK => (co K hK).hodd) hy
      hh huv hu (by simpa only [card_empty, Nat.add_zero, wt] using hv)
    simpa only [card_empty, Nat.add_zero, wt, post] using hd
  apply gap3_affordable_component_drop_close hD hn hm hS hG hell ih hnd hdis hcomp hsub hne hpay
  intro h hi
  change layerW F h ≤ w + post h
  have hh := mem_Icc.mp hi
  by_cases hlo : h ≤ c
  · have big := layerW_antitone_h F hlo
    change Δ ≤ layerW F c at hwide
    change 2 * w ≤ Δ at hhalf
    by_cases hzero : layerW F h = 0
    · omega
    obtain ⟨x, hx, u, v, hp, hu, hv, huv, hr, hb, hw⟩ :=
      layerW_achieved_pair_k0 hn hm hh.1 (by omega : 0 < layerW F h)
    change layerW F h ≤ _ at hw
    by_cases hp' : w < countGe (n.drop x) u
    · exact hw.trans (transfer hp full hh.1 huv.ge hp' (by omega))
    · exact hw.trans (transfer hp zero hh.1 huv.ge hr (by omega))
  rcases hcase h (mem_Icc.mpr ⟨by omega, hh.2⟩) with ⟨l, z, hp, hl, hz, hw⟩ | ⟨ht, hw⟩
  · have he := ns_countGe_one_eq_length (val _ hp).1
    change countGe l 1 = l.length at he
    have hd := transfer hp full hh.1 (u := 1) (v := h) (by omega) (by rwa [he]) (by omega)
    rw [he] at hd
    exact hw.trans hd
  · have he := ns_countGe_one_eq_length (val _ hab).2
    change countGe b 1 = b.length at he
    have hr := ns_countGe_antitone a hh.2
    have hd := transfer hab zero hh.1 (u := h) (v := 1) (by omega) (by omega)
      (by rw [he]; simpa only [Nat.sub_zero] using ht)
    rw [he] at hd
    exact hw.trans hd

/-- A pure blue witness at a trapped height has at most the full extraction mass
in its red sequence. A longer red sequence would preserve this cell at the full shift. -/
theorem mixed_pure_trap_red_le {N D c : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) {l z : List ℕ}
    (hwit : (l, z) ∈ shiftFam n m d S 0) {Ks : List (Finset (Fin N))}
    (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)} (hc : 1 ≤ c)
    (hq : 0 < countGe z c) (hw : layerW (shiftFam n m d S 0) c ≤ l.length + countGe z c - 1) :
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) c <
      layerW (shiftFam n m d S 0) c → l.length ≤ Δ := by
  intro Δ htrap
  have hmasses : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum :=
    congrArg List.sum (List.map_congr_left fun K hK => by
      obtain ⟨j, hj⟩ := (hcomp K hK).hodd
      omega)
  have hfull : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks.toFinset, Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hmasses]⟩
  have hl : IsValidSeq l := (isValidFam_shiftFam hn hm d S 0 _ hwit).1
  by_contra! hlong
  have hdrop := layerW_drop_of_achievable_k0 hn hm hS hwit hnd (fun K hK => (hcomp K hK).hodd)
    hfull (h := c) (u := 1) (v := c) hc (by omega)
    (by rw [ns_countGe_one_eq_length hl]; exact hlong) (by change Δ - Δ < countGe z c; omega)
  rw [ns_countGe_one_eq_length hl] at hdrop
  change l.length + countGe z c - 1 ≤
    Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) c at hdrop
  omega

end Erdos561
