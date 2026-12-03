module

public import Erdos561.Gap3.Leaf3.Gap3MixedEndpoints
import all Erdos561.Gap3.Leaf3.Gap3MixedRowShape
import all Erdos561.Gap3.Leaf3.Gap3SingletonLargeRedTransition

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

/-- The matching obstruction has the same bound at every supported shift. -/
theorem mixed_pair_matching {N D d : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    {x₀ y : ℕ} (hx₀ : x₀ ∈ S) (hy : y ∈ S)
    (ha : a = n.drop x₀) (hb : b = m.drop (d - x₀))
    (hmemy : (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0) :
    matchingNum G ≤ (m.drop (d - y)).length + (n.drop y).length - 2 := by
  have val := isValidFam_shiftFam hn hm d S 0
  have h := w1_matching_at_anchor val (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).1 hnu
  have hap := isValidSeq_length_pos (val _ hp).1
  have hbp := isValidSeq_length_pos (val _ hp).2
  have hly := isValidSeq_length_pos (val _ hmemy).1
  have hry := isValidSeq_length_pos (val _ hmemy).2
  change 0 < a.length at hap
  change 0 < b.length at hbp
  change 0 < (n.drop y).length at hly
  change 0 < (m.drop (d - y)).length at hry
  change matchingNum G ≤ a.length + b.length - 2 at h
  rw [ha, hb, List.length_drop, List.length_drop] at h
  rw [ha, List.length_drop] at hap
  rw [hb, List.length_drop] at hbp
  rw [List.length_drop] at hly hry
  rw [List.length_drop, List.length_drop]
  have := hS y hy
  have := hS x₀ hx₀
  omega

/-- A wide pure-blue endpoint at c forces a long red sequence at every shift retaining a blue c-star. -/
theorem mixed_pure_forces_long {N D d c Δ : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ i, G.degree i ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hp : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hp' : (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0)
    (hnu : matchingNum G ≤ (m.drop (d - y)).length + (n.drop y).length - 2)
    (hc : 3 ≤ c) (hcx : 0 < countGe (m.drop (d - x)) c)
    (hcy : 0 < countGe (m.drop (d - y)) c)
    (hbig : Δ < (n.drop x).length + countGe (m.drop (d - x)) c) :
    Δ < 2 * (n.drop y).length := by
  have val := isValidFam_shiftFam hn hm d S 0
  have htail := gap3_mixed_blue_tail hD hdeg (val _ hp').1 (val _ hp').2 (hG _ hp') hnu {c}
    (by simpa using hc)
  simp only [Finset.sum_singleton] at htail
  have hwidth := mixed_blue_width_invariant hm (hS _ hx) (hS _ hy)
    (isValidSeq_length_pos (val _ hp).1) (isValidSeq_length_pos (val _ hp').1) hcx hcy
  change countGe (m.drop (d - y)) c ≤ (n.drop y).length at htail
  omega

/-- Above the first trap, the positive losses on a single pure blue endpoint use
at most its available matching budget minus the common floor. -/
theorem mixed_pure_CPW_sum {N D c Δ m : ℕ} {G : SimpleGraph (Fin N)} {l z : List ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hl : IsValidSeq l) (hz : IsValidSeq z)
    (harr : Arrows G (starForestL l) (starForestL z))
    (hnu : matchingNum G ≤ z.length + l.length - 2)
    (hc : 3 ≤ c) (hcd : c ≤ D - 1) (hfloor : m + l.length ≤ Δ)
    (R : ℕ → ℕ) (hR : ∀ h ∈ Icc c (D - 1), R h ≤ l.length + countGe z h - 1)
    (hpos : Δ < R c) :
    m + (∑ h ∈ (Icc c (D - 1)).filter (fun h => Δ < R h), (R h - Δ)) ≤ l.length := by
  let I := (Icc c (D - 1)).filter (fun h => Δ < R h)
  have hcI : c ∈ I := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hcd⟩, hpos⟩
  have each (h) (hi : h ∈ I) : (if h = c then m else 0) + (R h - Δ) ≤ countGe z h := by
    have hf := mem_filter.mp hi
    have ub := hR h hf.1
    split <;> omega
  have hs := sum_le_sum each
  simp only [sum_add_distrib, sum_ite_eq', hcI, if_true] at hs
  have htail := gap3_mixed_blue_tail hD hdeg hl hz harr hnu I
    (fun h hi => hc.trans (mem_Icc.mp (mem_filter.mp hi).1).1)
  change m + (∑ h ∈ I, (R h - Δ)) ≤ l.length
  omega

/-- Once every row below the terminal row has a common pure-blue witness, an
affordable block shorter than its red sequence loses at most one row of credit. -/
theorem mixed_pure_block_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {P : List (Finset (Fin N))} (nd : P.Nodup) (hd : P.Pairwise Disjoint)
    (comp : ∀ K ∈ P, OddDegDComp G D K)
    {w : ℕ} (wt : (P.map (fun K => (K.card - 1) / 2)).sum = w) (wpos : 0 < w)
    {l z : List ℕ} (pair : (l, z) ∈ shiftFam n m d S 0) (hsmall : w < l.length)
    (hlo : ∀ h ∈ Icc 1 (D - 1), 0 < countGe z h ∧
      layerW (shiftFam n m d S 0) h ≤ l.length + countGe z h - 1)
    (htop : layerW (shiftFam n m d S 0) D + layerW (shiftFam n m d S 0) (D + 1) ≤
      w + prefixCredit G D P) : targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  let F' := shiftFam n m (d + w) (finsetAdd S (achievableSet P ∅)) 0
  apply multi_K_sum_drop_IH_close hD hn hm hS hG hell ih nd hd (fun _ h => h)
    comp (X := ∅) (by simp [deleteVertsEdges_empty]) (by simpa [wt])
  simp only [card_empty, add_zero, wt]
  have hwt : (P.map (fun K => K.card / 2)).sum = w := by
    convert wt using 1
    congr 1
    exact List.map_congr_left fun K hK => by
      have := oddDegDComp_card_eq (comp K hK)
      omega
  have hfull : w ∈ achievableSet P (∅ : Finset (Fin N)) :=
    mem_achievableSet_iff.mpr ⟨P.toFinset, Subset.rfl, 0, by simp, by rw [List.sum_toFinset _ nd, hwt]; omega⟩
  have hl := (isValidFam_shiftFam hn hm d S 0 _ pair).1
  have per (h) (hi : h ∈ Icc 1 (D - 1)) : layerW F h ≤ w + layerW F' h := by
    obtain ⟨hp, hw⟩ := hlo h hi
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS pair nd (fun K hK => (comp K hK).hodd)
      hfull (mem_Icc.mp hi).1 (u := 1) (v := h) (by omega) (by rwa [ns_countGe_one_eq_length hl])
      (by simp only [card_empty, add_zero, wt, Nat.sub_self]; omega)
    rw [ns_countGe_one_eq_length hl] at hdrop
    exact hw.trans (by simpa only [card_empty, add_zero, wt, F'] using hdrop)
  have hs := sum_le_sum per
  rw [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, show D - 1 + 1 - 1 = D - 1 by omega] at hs
  have post := sum_layerW_Icc_le_targetLFam_l3
    (isValidFam_shiftFam hn hm (d + w) (finsetAdd S (achievableSet P ∅)) 0) (D - 1)
  change (∑ h ∈ Icc 1 (D - 1), layerW F' h) ≤ targetLFam F' at post
  have hh := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  rw [sum_Icc_succ_top (by omega), show D = (D - 1) + 1 by omega, sum_Icc_succ_top (by omega)] at hh
  change targetLFam F = (∑ h ∈ Icc 1 (D - 1), layerW F h) + layerW F ((D - 1) + 1) + layerW F ((D - 1) + 1 + 1) at hh
  rw [show D - 1 + 1 = D by omega] at hh
  change layerW F D + layerW F (D + 1) ≤ w + prefixCredit G D P at htop
  change targetLFam F ≤ D * w + prefixCredit G D P + targetLFam F'
  have he : D * w = (D - 1) * w + w := by rw [← Nat.succ_mul, show (D - 1).succ = D by omega]
  omega

/-- A wide pure endpoint at the first trap dominates every lower row if the
anchor blue length is at most half the full extraction. -/
theorem mixed_pure_extends_down
    {N D d c Δ x₀ x : ℕ} {G : SimpleGraph (Fin N)} {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hx₀ : x₀ ∈ S) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hx : x ∈ S) (hpair : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hc : 3 ≤ c) (hcd : c ≤ D) (ht : 2 * b.length ≤ Δ)
    (hshort : (n.drop x).length ≤ Δ)
    (hq : 0 < countGe (m.drop (d - x)) c)
    (hbig : Δ + layerW (shiftFam n m d S 0) (D + 1) ≤
      (n.drop x).length + countGe (m.drop (d - x)) c - 1) :
    ∀ h ∈ Icc 1 c, 0 < countGe (m.drop (d - x)) h ∧
      layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
  have val := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (val _ hp).1
  have hb : IsValidSeq b := (val _ hp).2
  have hlayers := shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2
  have hnuA := w1_matching_at_anchor val hlayers.1 hnu
  have htop := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hbpos := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have htopW := hlayers.2.2.2
  change countGe a D + countGe b 2 - 1 ≤ layerW (shiftFam n m d S 0) (D + 1) at htopW
  have h3 := two_three_le_excess a
  have era := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hnuA
  have hbzero : countGe b c = 0 := by
    by_contra! hpos
    have := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) c).mpr (by omega)
    omega
  have hxd := hS x hx
  have hx₀d := hS x₀ hx₀
  have hlt : x₀ < x := by
    have H := hq
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hbzero
    rw [ns_countGe_drop_antitone hm.2.2] at H
    omega
  have hlen : countGe a 2 ≤ (n.drop x).length := by
    by_cases hs : b.length ≤ countGe a 2
    · have hred : countGe a 2 ≤ excessSum a := by
        simpa using mul_countGe_le_excessSum ha (by decide : 2 ≤ 2)
      have hlong := mixed_rows_blue_right_long ha hb hm hD hdeg hxd hlt hax hbx hbpos
        (val _ hpair).1 (val _ hpair).2 (hG _ hp) (hG _ hpair) hnuA (hs.trans hred)
      omega
    · have hnuX := mixed_pair_matching hD hn hm hS hnu hp haD hb2 hx₀ hx hax hbx hpair
      have H := mixed_pure_forces_long hD hdeg hn hm hS hG hx hx hpair hpair hnuX hc hq hq
        (Δ := Δ) (by omega)
      omega
  have hxpos := isValidSeq_length_pos (val _ hpair).1
  change 0 < (n.drop x).length at hxpos
  have hb'pos := isValidSeq_length_pos hb
  have haLen : (n.drop x).length + (x - x₀) = a.length := by
    rw [hax, List.length_drop, List.length_drop]
    rw [List.length_drop] at hxpos
    omega
  have hbLen : (m.drop (d - x)).length = b.length + (x - x₀) := by
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hb'pos
    omega
  have htwo : countGe (m.drop (d - x)) 2 = countGe b 2 + (x - x₀) := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hbpos ⊢
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  intro h hi
  have hh := mem_Icc.mp hi
  have hqh := hq.trans_le (ns_countGe_antitone _ hh.2)
  refine ⟨hqh, ?_⟩
  by_cases h1 : h = 1
  · subst h
    rw [ns_countGe_one_eq_length (val _ hpair).2, hlayers.1]
    change a.length + b.length - 1 ≤ (n.drop x).length + (m.drop (d - x)).length - 1
    omega
  by_cases h2 : h = 2
  · subst h
    rw [hlayers.2.1]
    by_cases hr : b.length ≤ countGe a 2
    · have hred : countGe a 2 ≤ excessSum a := by
        simpa using mul_countGe_le_excessSum ha (by decide : 2 ≤ 2)
      have H := w1_length_of_excess hD hdeg ha hb (hG _ hp) hnuA (by omega)
      omega
    · have H := ns_countGe_antitone (m.drop (d - x)) (show 2 ≤ c by omega)
      omega
  have h3r := ns_countGe_antitone a (show 3 ≤ h by omega)
  have h2r := ns_countGe_antitone a (show 2 ≤ h - 1 by omega)
  have hblue := ns_countGe_antitone (m.drop (d - x)) hh.2
  by_contra! hbad
  have hexc : max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) <
      layerW (shiftFam n m d S 0) h := by omega
  rcases mixed_rows_exception_shape hD hdeg hn hm hS hG hnu hp haD hb2
      (mem_Icc.mpr ⟨by omega, by omega⟩) hexc with hwit | htransition
  · obtain ⟨y, hy, hpy, hqy, hw⟩ := hwit
    have hwidth := mixed_blue_width_invariant hm hxd (hS _ hy) hxpos
      (isValidSeq_length_pos (val _ hpy).1) hqh hqy
    omega
  ·
    omega

/-- With just the terminal anchor row left, a credit-rich block either preserves
all preceding rows or forces their total excess below the full extraction budget. -/
theorem mixed_pure_terminal_close
    {N D d c Δ x₀ x e : ℕ} {G : SimpleGraph (Fin N)} {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hx₀ : x₀ ∈ S) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hx : x ∈ S) (hpair : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    {B : List (Finset (Fin N))} (hnd : B.Nodup) (hdis : B.Pairwise Disjoint)
    (hcomp : ∀ K ∈ B, OddDegDComp G D K)
    (hc : 3 ≤ c) (hcd : c ≤ D - 1) (hshort : (n.drop x).length ≤ Δ)
    (ht : b.length ≤ prefixMass B) (hfloor : b.length + prefixMass B ≤ Δ) :
    let R := layerW (shiftFam n m d S 0)
    let W := R (D + 1)
    Δ + W ≤ R c →
    (∀ h ∈ Icc c (D - 1), 0 < countGe (m.drop (d - x)) h ∧
      R h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1) →
    2 * W - 1 ≤ prefixCredit G D B → R D ≤ b.length + W - 1 → 2 * W ≤ e →
    Δ + e + 1 ≤ (∑ h ∈ (Icc c (D - 1)).filter (fun h => Δ < R h), (R h - Δ)) + R D + W →
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  intro R W hbig hcommon hcredit hterminal hfund hfail
  have val := isValidFam_shiftFam hn hm d S 0
  have htop := (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).2.2.2
  change countGe a D + countGe b 2 - 1 ≤ W at htop
  have ha : IsValidSeq a := (val _ hp).1
  have hb : IsValidSeq b := (val _ hp).2
  have hDpos := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have h2pos := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hW : 0 < W := by omega
  have hbpos := isValidSeq_length_pos hb
  obtain ⟨hqc, hrowc⟩ := hcommon c (mem_Icc.mpr ⟨le_rfl, hcd⟩)
  by_cases hfits : prefixMass B < (n.drop x).length
  · have lower := mixed_pure_extends_down hD hdeg hn hm hS hG hnu hp haD hb2 hx₀ hax hbx hx hpair
        hc (by omega : c ≤ D) (by omega : 2 * b.length ≤ Δ) hshort hqc (hbig.trans hrowc)
    have hmass : (B.map (fun K => (K.card - 1) / 2)).sum = prefixMass B :=
      congrArg List.sum (List.map_congr_left fun K hK => by
        have := oddDegDComp_card_eq (hcomp K hK)
        omega)
    apply mixed_pure_block_close hD hn hm hS hG hell ih hnd hdis hcomp hmass (by omega)
      hpair hfits
    · intro h hi
      have hh := mem_Icc.mp hi
      by_cases hle : h ≤ c
      · exact lower h (mem_Icc.mpr ⟨hh.1, hle⟩)
      · exact hcommon h (mem_Icc.mpr ⟨by omega, hh.2⟩)
    · change R D + W ≤ prefixMass B + prefixCredit G D B
      omega
  · have hnuX := mixed_pair_matching hD hn hm hS hnu hp haD hb2 hx₀ hx hax hbx hpair
    have hs := mixed_pure_CPW_sum hD hdeg (val _ hpair).1 (val _ hpair).2 (hG _ hpair)
      hnuX hc hcd (by omega : b.length + (n.drop x).length ≤ Δ)
      R (fun h hi => (hcommon h hi).2) (by omega)
    change b.length + (∑ h ∈ (Icc c (D - 1)).filter (fun h => Δ < R h), (R h - Δ)) ≤ (n.drop x).length at hs
    omega

end Erdos561
