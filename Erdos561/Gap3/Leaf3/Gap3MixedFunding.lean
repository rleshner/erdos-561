module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TBr2A
import all Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TBr2A
public import Erdos561.Gap3.Leaf3.Gap3Leaf3DegreeSix
public import Erdos561.Gap3.Leaf3.Gap3Leaf3LayerSlack

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

/-- Split into two blocks. Both cover the top row, and the richer block also
covers a second copy of the top width less one. -/
theorem mixed_split_double_credit {N D W : ℕ} (hD : 5 ≤ D) (hW : 2 ≤ W)
    {G : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))}
    (hfund : D * W ≤ 2 * prefixCredit G D Ks) (hcase : 7 ≤ D ∨ W = 2) :
    ∃ P Q, (Ks = P ++ Q ∨ Ks = Q ++ P) ∧
      W ≤ prefixCredit G D P ∧ 2 * W - 1 ≤ prefixCredit G D Q := by
  have htwoBlocks : 2 * W + D / 2 ≤ prefixCredit G D Ks + 1 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hD
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hW
    simp only [Nat.add_mul, Nat.mul_add] at hfund
    omega
  -- Stop the prefix as soon as its credit reaches W. Its overshoot is less than D / 2.
  obtain ⟨P, Q, hPQ, hP, hcap⟩ := split_at_credit (fun K : Finset (Fin N) => (D - bdryDef G D K) / 2)
    (cap := D / 2) Ks (fun K _ => by omega) (W := W) (by omega)
    (by change W ≤ prefixCredit G D Ks; omega)
  change W ≤ prefixCredit G D P at hP
  change prefixCredit G D P < W + D / 2 at hcap
  have hcredits : prefixCredit G D Ks = prefixCredit G D P + prefixCredit G D Q := by
    simp [hPQ, prefixCredit]
  rcases hcase with h7 | rfl
  · have hricherBlock : 3 * W + D / 2 ≤ prefixCredit G D Ks + 2 := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h7
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hW
      simp only [Nat.add_mul, Nat.mul_add] at hfund
      omega
    exact ⟨P, Q, Or.inl hPQ, hP, by omega⟩
  · by_cases h3 : 3 ≤ prefixCredit G D Q
    · exact ⟨P, Q, Or.inl hPQ, hP, h3⟩
    · exact ⟨Q, P, Or.inr hPQ, by omega, by omega⟩

/-- At degrees five and six and top width at least three, removing any
component leaves enough mass at the terminal row for the existing low-degree
closures. -/
theorem mixed_wide_low_degree_close {N D c : ℕ} (hD : 5 ≤ D) (hDmax : D ≤ 6)
    {G : SimpleGraph (Fin N)} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a, b) ∈ shiftFam n m d S 0)
    (ha : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hlen : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X A : Finset (Fin N)}
    (hA : A ∈ Ks) (hmax : ∀ K ∈ Ks, K.card / 2 ≤ A.card / 2)
    (hedge : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
        prefixCredit G D Ks + (delIntEdgesList G Ks).edgeSet.ncard)
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard) (hi : c ∈ Icc 3 (D - 1)) :
    let F := shiftFam n m d S 0
    let row := layerW F
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let post := layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0)
    3 ≤ row (D + 1) → D * row (D + 1) ≤ 2 * prefixCredit G D Ks →
    (∀ h ∈ Icc 1 (c - 1), row h ≤ Δ + post h) → Δ + post c < row c → Δ + row (D + 1) ≤ row c →
    (Icc 1 D).filter (fun h => row h < Δ) ≠ {D} →
    targetLFam F ≤ G.edgeSet.ncard := by
  intro F row Δ post hW hE hlo htrap hwide hmulti
  by_contra hfail
  have hslack := gap3_bottom_slack hD hn hm hS hG hell ih hnd hd hlen hcomp heX hE
    (show 1 ≤ row (D + 1) by omega) hfail hA (Or.inl hW)
  change row D + A.card / 2 < Δ at hslack
  have hpay : row (D + 1) ≤ prefixCredit G D Ks := by
    have := Nat.mul_le_mul_right (row (D + 1)) (show 2 ≤ D by omega)
    omega
  apply hfail
  -- At degree five only row three can be trapped. The final row pays its loss.
  rcases (show D = 5 ∨ D = 6 by omega) with rfl | rfl
  · have h4 : row 4 < Δ := by
      by_contra! hhi
      apply hmulti
      ext i
      simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨_, h5⟩, hlt⟩
        by_contra! hne
        have hanti := layerW_antitone_h F (show i ≤ 4 by omega)
        change row 4 ≤ row i at hanti
        omega
      · rintro rfl
        exact ⟨by decide, by omega⟩
    have hc : c = 3 := by
      have := mem_Icc.mp hi
      by_contra! hne
      have hanti := layerW_antitone_h F (show 4 ≤ c by omega)
      change row c ≤ row 4 at hanti
      omega
    have hpos : 1 ≤ Δ := by omega
    apply gap3_single_trap_slack_close (by decide : 3 ≤ 5) hn hm hS hG hell ih hnd hd hcomp heX
      (h0 := c) (M := A.card / 2) hpos hpay (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) _ _ hslack.le
    · intro j hj hne
      by_cases hlow : j < c
      · exact hlo j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by omega⟩)
      · have hanti := layerW_antitone_h F (show 4 ≤ j by omega)
        change row j ≤ row 4 at hanti
        change row j ≤ Δ + post j
        omega
    · obtain ⟨K, hK, _, hbnd⟩ := trapped_layer_gap_ub hn hm hS ⟨_, hab⟩ hnd
        (fun K hK => (hcomp K hK).hodd) (by omega : 1 ≤ c) htrap
      change row c + X.card + 1 ≤ Δ + K.card / 2 at hbnd
      have := hmax K hK
      change row c ≤ Δ + A.card / 2
      omega
  · exact gap3_six_layers hn hm hS hG hell ih hab ha hb hnd hd hcomp hmax hedge heX hi hlo htrap
      hwide hslack hmulti hpay

end Erdos561
