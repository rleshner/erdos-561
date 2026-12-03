module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TBr2A
public import Erdos561.Gap3.Leaf3.Gap3Leaf3LayerSlack
import Erdos561.Gap3.Leaf3.Gap3MixedEndpoints
import all Erdos561.Gap3.Leaf3.Gap3SingletonLargeRedTransition

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

/-- The summed blue surplus and the next-to-last red count fit in one full shift.
The blue counts are bounded in sum and individually by the distance from the anchor. -/
theorem mixed_blue_sum_and_last_red {c D k Δ a : ℕ} (hc : 3 ≤ c)
    (row q : ℕ → ℕ)
    (hcost : k + ∑ h ∈ Icc c (D - 2), q h ≤ Δ)
    (hmax : ∀ h ∈ Icc c (D - 2), Δ < row h → row h - Δ ≤ q h ∧ row h - Δ ≤ k)
    (hred : (D - 3) * a ≤ Δ) (hD : 5 ≤ D) :
    (∑ h ∈ Icc c (D - 2), (row h - Δ)) + a ≤ Δ := by
  let I := Icc c (D - 2)
  have hterm (h) (hi : h ∈ I) : row h - Δ ≤ q h ∧ row h - Δ ≤ k := by
    by_cases hh : Δ < row h
    · exact hmax h hi hh
    · omega
  have hs := sum_le_sum (fun h hi => (hterm h hi).1)
  have hk := sum_le_sum (fun h hi => (hterm h hi).2)
  change (∑ h ∈ I, (row h - Δ)) ≤ ∑ h ∈ I, k at hk
  rw [sum_const, smul_eq_mul] at hk
  change k + ∑ h ∈ I, q h ≤ Δ at hcost
  change (∑ h ∈ I, (row h - Δ)) + a ≤ Δ
  -- Use the total blue bound if the shift covers the last red count. Otherwise
  -- every positive row contributes at most that red count.
  by_cases hka : a ≤ k
  · omega
  · have hcard : I.card + 1 ≤ D - 3 := by
      rw [show I.card = (D - 2) + 1 - c from Nat.card_Icc ..]
      omega
    have hprod := Nat.mul_le_mul hcard (show a ≤ a by rfl)
    have hprod' := Nat.mul_le_mul_left I.card (show k ≤ a by omega)
    rw [Nat.add_mul, one_mul] at hprod
    omega

/-- Full extraction closes when the only positive losses above the first trap
are paid by the unused mass on the last two rows. -/
theorem mixed_two_terminal_rows_close {N D c : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard) (hc : 3 ≤ c) (hcd : c ≤ D - 1) :
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F := shiftFam n m d S 0
    let R := layerW F
    let P := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
    0 < Δ → (∀ h ∈ Icc 1 (c - 1), R h ≤ Δ + layerW P h) →
    (∑ h ∈ Icc c (D - 2), (R h - Δ)) + R (D - 1) + R D + R (D + 1) ≤
      2 * Δ + prefixCredit G D Ks →
    targetLFam F ≤ G.edgeSet.ncard := by
  intro Δ F R P pos hlo hterm
  apply multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell ih hnd hd (fun _ h => h)
    hcomp heX pos
  change targetLFam F ≤ D * Δ + prefixCredit G D Ks + targetLFam P
  let I := Icc 1 (D - 2)
  let J := Icc c (D - 2)
  have per (h) (hi : h ∈ I) :
      R h ≤ Δ + layerW P h + (if h ∈ J then R h - Δ else 0) := by
    by_cases hh : h ∈ J
    · rw [if_pos hh]; omega
    · rw [if_neg hh, add_zero]
      apply hlo h
      have := mem_Icc.mp hi
      change h ∉ Icc c (D - 2) at hh
      simp only [mem_Icc] at hh
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hs := sum_le_sum per
  have hJ : J ⊆ I := by
    intro h hh
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hh
    exact mem_Icc.mpr ⟨by omega, hhi⟩
  have hfilter : I.filter (fun x => x ∈ J) = J := (filter_mem_eq_inter ..).trans (inter_eq_right.mpr hJ)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, hfilter] at hs
  have hcard : I.card = D - 2 := by dsimp only [I]; rw [Nat.card_Icc]; omega
  rw [hcard] at hs
  have hpost := sum_layerW_Icc_le_targetLFam_l3
    (isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) (D - 2)
  change (∑ h ∈ I, layerW P h) ≤ targetLFam P at hpost
  have hsum := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  have h₁ : Icc 1 (D + 1) = insert (D + 1) (insert D (insert (D - 1) I)) := by
    ext h; simp only [mem_Icc, mem_insert, I]; omega
  rw [h₁, sum_insert (by simp [I]; omega), sum_insert (by simp [I]; omega),
    sum_insert (by simp [I]; omega)] at hsum
  change targetLFam F = R (D + 1) + (R D + (R (D - 1) + ∑ h ∈ I, R h)) at hsum
  change (∑ h ∈ J, (R h - Δ)) + _ + _ + _ ≤ _ at hterm
  have htotal : D * Δ = (D - 2) * Δ + 2 * Δ := by
    rw [← Nat.add_mul, show D - 2 + 2 = D by omega]
  omega

private lemma mixed_tail_sum_le_excess {z : List ℕ} (hz : IsValidSeq z) {J : Finset ℕ} {D : ℕ}
    (hD : 2 ≤ D) (hJ : J ⊆ Icc 3 D) : countGe z 2 + ∑ h ∈ J, countGe z h ≤ excessSum z := by
  let M := max D z.sum
  have ht := sum_countGe_eq_excessSum_add_len hz (D := M) (fun i =>
    (List.le_sum_of_mem (List.getElem_mem (l := z) i.isLt)).trans (le_max_right ..))
  have hsub : insert 1 (insert 2 J) ⊆ Icc 1 M := by
    intro h hi
    have := le_max_left D z.sum
    change D ≤ M at this
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_Icc.mpr ⟨by omega, by omega⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_Icc.mpr ⟨by omega, by omega⟩
    have := mem_Icc.mp (hJ hi)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have h1 : 1 ∉ J := fun h => by have := (mem_Icc.mp (hJ h)).1; omega
  have h2 : 2 ∉ J := fun h => by have := (mem_Icc.mp (hJ h)).1; omega
  have hs := Finset.sum_le_sum_of_subset hsub (f := countGe z)
  rw [sum_insert (by simp [h1]), sum_insert h2, ns_countGe_one_eq_length hz, ht] at hs
  omega

/-- Positive upper rows have a common rightmost blue witness. Its matching bound
pays their total surplus from the two terminal rows of a full extraction. -/
theorem mixed_small_anchor_two_terminal_close {N D c : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    {a b : List ℕ} (hab : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard) (hc : 3 ≤ c) (hcd : c ≤ D - 2) :
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F := shiftFam n m d S 0
    let R := layerW F
    let P := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
    2 * b.length ≤ Δ → Δ + layerW P c < R c →
    (∀ h ∈ Icc 1 (c - 1), R h ≤ Δ + layerW P h) →
    (∀ h ∈ Icc c (D - 2), Δ < R h → ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧
      0 < countGe (m.drop (d - x)) h ∧ R h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1) →
    R (D - 1) + R D + R (D + 1) ≤ Δ + countGe a (D - 1) + prefixCredit G D Ks →
    targetLFam F ≤ G.edgeSet.ncard := by
  intro Δ F R P ht htrap hlo hblue hterm
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hab).1
  have hb : IsValidSeq b := (hf _ hab).2
  have hbpos := isValidSeq_length_pos hb
  have hnuAnchor := w1_matching_at_anchor hf
    (shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hab haD hb2).1 hnu
  apply mixed_two_terminal_rows_close hD hn hm hS hG hell ih hnd hd hcomp heX hc (by omega)
    (by change 0 < Δ; omega) hlo
  change (∑ h ∈ Icc c (D - 2), (R h - Δ)) + R (D - 1) + R D + R (D + 1) ≤ 2 * Δ + prefixCredit G D Ks
  -- Every positive blue cell persists to the rightmost valid shift. Its total
  -- width is constant because each gained blue star replaces one red star.
  let V := S.filter (fun x => (n.drop x, m.drop (d - x)) ∈ F)
  obtain ⟨y, hy, hyp, hqy, hyc⟩ := hblue c (mem_Icc.mpr ⟨le_rfl, hcd⟩) (by omega)
  have hyV : y ∈ V := mem_filter.mpr ⟨hy, hyp⟩
  let x := V.max' ⟨y, hyV⟩
  have hx := mem_filter.mp (V.max'_mem ⟨y, hyV⟩)
  have hxd := hS _ hx.1
  have hl := (hf _ hx.2).1
  have hz := (hf _ hx.2).2
  let p := (n.drop x).length
  let z := m.drop (d - x)
  have hp0 : 0 < p := isValidSeq_length_pos hl
  have hmax (j h : ℕ) (hj : j ∈ S) (hjp : (n.drop j, m.drop (d - j)) ∈ F)
      (hq : 0 < countGe (m.drop (d - j)) h) :
      0 < countGe z h ∧ (n.drop j).length + countGe (m.drop (d - j)) h = p + countGe z h := by
    have hjV : j ∈ V := mem_filter.mpr ⟨hj, hjp⟩
    have hjle : j ≤ x := le_max' _ j hjV
    have hjd := hS _ hj
    dsimp only [p, z] at hp0 ⊢
    rw [List.length_drop] at hp0
    rw [ns_countGe_drop_antitone hm.2.2] at hq
    simp only [List.length_drop, ns_countGe_drop_antitone hm.2.2]
    omega
  have hwitness := hmax y c hy hyp hqy
  have hg : R c ≤ p + countGe z c - 1 := by omega
  have hpΔ : p ≤ Δ := mixed_pure_trap_red_le hn hm hS hx.2 hnd hcomp (X := X)
    (by omega : 1 ≤ c) hwitness.1 hg htrap
  obtain ⟨_, x₀, hx₀, v₀, hv₀, hax, hbx⟩ := mem_shiftFam_iff.mp hab
  have hvzero : v₀ = 0 := by omega
  subst v₀
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hax
  rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hbx
  change a = n.drop x₀ at hax
  change b = m.drop (d - x₀) at hbx
  let k := x - x₀
  have hanchorZero (h) (hh : 3 ≤ h) : countGe b h = 0 := by
    by_contra! hpos
    have := (getElem_ge_iff_lt_countGe hb.2.2 hbpos h).mpr (show 0 < countGe b h by omega)
    omega
  have hcountLeShift (h) (hh : 3 ≤ h) : countGe z h ≤ k := by
    have h0 := hanchorZero h hh
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at h0
    dsimp only [z, k]
    rw [ns_countGe_drop_antitone hm.2.2]
    have := hS x₀ hx₀
    omega
  have hxc : x₀ < x := by
    have := hcountLeShift c hc
    dsimp only [k] at this
    omega
  have hb20 : 0 < countGe b 2 := (getElem_ge_iff_lt_countGe hb.2.2 hbpos 2).mp hb2.ge
  have hshiftLeTwos : k ≤ countGe z 2 := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at hb20
    dsimp only [k, z]
    rw [ns_countGe_drop_antitone hm.2.2]
    have := hS _ hx₀
    omega
  have hredLength : p + k = a.length := by
    dsimp only [p, k] at hp0 ⊢
    rw [hax, List.length_drop, List.length_drop]
    rw [List.length_drop] at hp0
    omega
  have hblueLength : z.length = b.length + k := by
    dsimp only [k, z]
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hbpos
    omega
  have hnuShift : matchingNum G ≤ z.length + (n.drop x).length - 2 := by
    change _ ≤ z.length + p - 2
    omega
  have hqex := two_three_le_excess z
  have hqle3 := ns_countGe_antitone z hc
  -- If the blue excess reached the red length here, the matching bound would
  -- force more blue stars than the anchor and the shift can supply.
  have hblueExcess : excessSum z < p := by
    by_contra! hlarge
    have hlong := w1_length_of_excess (by omega) hdeg hz hl (arrows_symm (hG _ hx.2)) hnuShift hlarge
    change 2 * excessSum z + 2 ≤ z.length at hlong
    omega
  have hJ : Icc c (D - 2) ⊆ Icc 3 D := fun j hj =>
    mem_Icc.mpr ⟨hc.trans (mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (Nat.sub_le ..)⟩
  have hblueTail := mixed_tail_sum_le_excess (z := z) hz (by omega : 2 ≤ D) hJ
  have hex := w1_excess_after_twos (by omega) hdeg ha hb (hG _ hab) hnuAnchor
  have htail := mixed_tail_sum_le_excess (z := a) ha (by omega : 2 ≤ D) (J := Icc 3 (D - 1)) (by
    intro i hi; exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.sub_le ..)⟩)
  -- The red count at D - 1 occurs at each of the heights from 3 through D - 1.
  have hred : (D - 3) * countGe a (D - 1) ≤ Δ := by
    have lo := Finset.sum_le_sum (s := Icc 3 (D - 1)) (f := fun _ => countGe a (D - 1))
      (fun h hi => ns_countGe_antitone a (mem_Icc.mp hi).2)
    simp only [sum_const, smul_eq_mul, Nat.card_Icc] at lo
    rw [show D - 1 + 1 - 3 = D - 3 by omega] at lo
    omega
  have htotalDebt := mixed_blue_sum_and_last_red (Δ := Δ) (D := D) (k := k) (a := countGe a (D - 1)) hc R (countGe z)
    (by omega) (fun h hi hh => by
      obtain ⟨j, hj, hjp, hjpos, hbound⟩ := hblue h hi hh
      have := hmax j h hj hjp hjpos
      have := hcountLeShift h (hc.trans (mem_Icc.mp hi).1)
      omega) hred hD
  omega

end Erdos561
