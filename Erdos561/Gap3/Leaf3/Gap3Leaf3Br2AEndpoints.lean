module

public import Erdos561.Gap3.Leaf3.Gap3SingletonLargeRedTransition
import all Erdos561.Gap3.Leaf3.Gap3SingletonLargeRedTransition

public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos561

/-- A row above the anchor-controlled height that exceeds both anchor endpoints
and the anchor blue length has a pure blue witness to the right of the anchor. -/
private theorem br2a_exception_blue_witness
    {N D d H h : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hH : 3 ≤ H) (hHh : H < h) (hhD : h ≤ D)
    (hanch : layerW (shiftFam n m d S 0) H ≤ countGe a H + b.length - 1)
    (hpos : b.length < layerW (shiftFam n m d S 0) h)
    (hexc : max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) <
      layerW (shiftFam n m d S 0) h) :
    ∃ x₀ x, a = n.drop x₀ ∧ b = m.drop (d - x₀) ∧ x₀ < x ∧ x ∈ S ∧
      (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧ 0 < countGe (m.drop (d - x)) h ∧
      layerW (shiftFam n m d S 0) h = (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hp).1
  have hb : IsValidSeq b := (hf _ hp).2
  have hab := w1_matching_at_anchor hf (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).1 hnu
  have e := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hab
  have ea := two_three_le_excess a
  obtain ⟨x₀, hx₀, hax, hbx, x, hx, u, v, hlt, hp', hu, hv, huv, hru, hbv, hw, hblue,
    hrlen, hcgu, hcap, hblen, hbcount⟩ :=
    chit_achiever_props hD hn hm hS hp haD hb2 (mem_Icc.mpr ⟨by omega, hhD⟩) hexc
  have hu2 : u ≤ 2 := by
    by_contra! hh
    have := ns_countGe_antitone a (show 3 ≤ u by omega)
    omega
  have hmpos := hbv.trans (ns_countGe_antitone (m.drop (d - x)) (show H ≤ v by omega))
  have ha' : IsValidSeq (n.drop x) := (hf _ hp').1
  have hb' : IsValidSeq (m.drop (d - x)) := (hf _ hp').2
  have hEndpoint := layerW_ge_countGe_add_of_mem hf hp' (h := H) (u := 1) (v := H) (by omega)
    (by rw [ns_countGe_one_eq_length ha']; exact isValidSeq_length_pos ha') hmpos
  rw [ns_countGe_one_eq_length ha'] at hEndpoint
  have hH3 := ns_countGe_antitone a hH
  have cb : 1 ≤ countGe b 2 :=
    (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hc : countGe a 2 < b.length := by
    by_contra! hbnd
    have hl := w1_length_of_excess hD hdeg ha hb (hG _ hp) hab (by omega)
    have hpair : matchingNum G ≤ (m.drop (d - x)).length + (n.drop x).length - 2 := by omega
    have he' : countGe (m.drop (d - x)) 2 ≤ excessSum (m.drop (d - x)) := by
      simpa using (mul_countGe_le_excessSum hb' (by decide : 2 ≤ 2))
    have hl' := w1_length_of_excess hD hdeg hb' ha' (arrows_symm (hG _ hp')) hpair (by omega)
    omega
  have hu1 : u = 1 := by
    by_contra! hnot
    have := ns_countGe_antitone a (show 2 ≤ u by omega)
    omega
  subst u
  have hvh : v = h := by omega
  subst v
  rw [ns_countGe_one_eq_length ha'] at hw
  have hlow := layerW_ge_countGe_add_of_mem hf hp' (h := h) (u := 1) (v := h) (by omega) hru hbv
  rw [ns_countGe_one_eq_length ha'] at hlow
  exact ⟨x₀, x, hax, hbx, hlt, hx, hp', hbv, le_antisymm hw hlow⟩

/-- For a shift to the right of a red anchor, a small red length forces
the blue endpoint at each height above three to lie below the anchor blue length. -/
private theorem br2a_short_blue_le_anchor {N D d Δ c h x₀ x : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hab : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    (hxd : x ≤ d) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀)) (hlt : x₀ < x)
    (hp : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hc : 3 ≤ c) (hbudget : Δ + 1 ≤ countGe a c + b.length - 1)
    (hsmall : 2 * (n.drop x).length ≤ Δ) (hh : 4 ≤ h) (hq : 0 < countGe (m.drop (d - x)) h) :
    (n.drop x).length + countGe (m.drop (d - x)) h ≤ b.length := by
  have val := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (val _ hab).1
  have hb : IsValidSeq b := (val _ hab).2
  have hl : IsValidSeq (n.drop x) := (val _ hp).1
  have hz : IsValidSeq (m.drop (d - x)) := (val _ hp).2
  have hnuA := w1_matching_at_anchor val (shiftFam_layerW_upper_k0 hD hn hm hS hab haD hb2).1 hnu
  have aT := w1_excess_after_twos hD hdeg ha hb (hG _ hab) hnuA
  have ea := two_three_le_excess a
  have ac3 := ns_countGe_antitone a hc
  have ac2 := ns_countGe_antitone a (show 2 ≤ c by omega)
  have hbpos := isValidSeq_length_pos hb
  have hlpos := isValidSeq_length_pos hl
  have hs : (n.drop x).length + (x - x₀) = a.length := by
    rw [hax, List.length_drop, List.length_drop]
    rw [List.length_drop] at hlpos
    omega
  have ht : (m.drop (d - x)).length = b.length + (x - x₀) := by
    rw [hbx, List.length_drop, List.length_drop]
    rw [hbx, List.length_drop] at hbpos
    omega
  have hnuB : matchingNum G ≤ (m.drop (d - x)).length + (n.drop x).length - 2 := by omega
  have b2pos : 1 ≤ countGe b 2 :=
    (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have zb2 : x - x₀ ≤ countGe (m.drop (d - x)) 2 := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at b2pos
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  have bh0 : countGe b h = 0 := by
    by_contra! hpos
    have := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) h).mpr (show 0 < countGe b h by omega)
    omega
  have hqδ : countGe (m.drop (d - x)) h ≤ x - x₀ := by
    rw [hbx, ns_countGe_drop_antitone hm.2.2] at bh0
    rw [ns_countGe_drop_antitone hm.2.2]
    omega
  have hzsum (z : List ℕ) : countGe z 2 + 2 * countGe z h ≤ excessSum z := by
    rw [countGe_eq_card_fin, countGe_eq_card_fin, excessSum]
    simp only [Finset.card_filter, two_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    split <;> split <;> omega
  have hblueCost := hzsum (m.drop (d - x))
  -- Apply the matching bound in both colors to rule out large red excess at the anchor.
  have hredExcess : excessSum a < b.length := by
    by_contra! hnlt
    have hlen := w1_length_of_excess hD hdeg ha hb (hG _ hab) hnuA hnlt
    have hlen' := w1_length_of_excess hD hdeg hz hl (arrows_symm (hG _ hp)) hnuB (by omega)
    omega
  by_cases es : (n.drop x).length ≤ excessSum (m.drop (d - x))
  · have hlen' := w1_length_of_excess hD hdeg hz hl (arrows_symm (hG _ hp)) hnuB es
    omega
  · omega

private lemma br2a_red_count_cost (a : List ℕ) :
    countGe a 2 + countGe a 3 + countGe a 4 ≤ excessSum a := by
  rw [countGe_eq_card_fin, countGe_eq_card_fin, countGe_eq_card_fin, excessSum]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split <;> split <;> split <;> omega

/-- A sublist of at most half the extraction mass preserves every row when the
first trapped row attains the red endpoint. Use opposite ends of the shift
interval for large rows, then compare the two anchor endpoints on lower-width rows. -/
theorem br2a_half_mass_preserves_rows {N D d H Δ mass : ℕ} {G : SimpleGraph (Fin N)}
    {n m a b : List ℕ} {S : Finset ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hH : 3 ≤ H) (ht : b.length ≤ Δ)
    (hanch : layerW (shiftFam n m d S 0) H ≤ countGe a H + b.length - 1)
    (hbig : Δ + countGe b 2 ≤ layerW (shiftFam n m d S 0) H)
    {P : List (Finset (Fin N))} (hnd : P.Nodup) (hodd : ∀ K ∈ P, Odd K.card)
    (hmass : (P.map (fun K => (K.card - 1) / 2)).sum = mass) (hhalf : 2 * mass ≤ Δ) :
    ∀ h ∈ Icc 1 D, layerW (shiftFam n m d S 0) h ≤ mass +
      layerW (shiftFam n m (d + mass) (finsetAdd S (achievableSet P ∅)) 0) h := by
  let F := shiftFam n m d S 0
  let F' := shiftFam n m (d + mass) (finsetAdd S (achievableSet P ∅)) 0
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hp).1
  have hb : IsValidSeq b := (hf _ hp).2
  have hab := w1_matching_at_anchor hf (shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2).1 hnu
  have hpaD : 0 < countGe a D :=
    (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hredExcess := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hab
  have hredCost := br2a_red_count_cost a
  have hblueTop : 0 < countGe b 2 :=
    (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hcH := ns_countGe_antitone a hH
  have hblueLen : mass < b.length := by omega
  have wt : (P.map (fun K => K.card / 2)).sum = mass := by
    convert hmass using 1
    congr 1
    exact List.map_congr_left fun K hK => by obtain ⟨k, hk⟩ := hodd K hK; omega
  have zeroA : 0 ∈ achievableSet P (∅ : Finset (Fin N)) :=
    mem_achievableSet_iff.mpr ⟨∅, empty_subset _, 0, by simp, by simp⟩
  have fullA : mass ∈ achievableSet P (∅ : Finset (Fin N)) :=
    mem_achievableSet_iff.mpr ⟨P.toFinset, Subset.rfl, 0, by simp, by rw [List.sum_toFinset _ hnd, wt]; omega⟩
  have transfer {r z : List ℕ} (hr : (r, z) ∈ F) {h u v k : ℕ} (hk : k ∈ achievableSet P (∅ : Finset (Fin N)))
      (hh : 1 ≤ h) (huv : h + 1 ≤ u + v) (hku : k < countGe r u) (hkv : mass - k < countGe z v) :
      countGe r u + countGe z v - 1 ≤ mass + layerW F' h := by
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hr hnd hodd hk hh huv hku
      (by simpa only [card_empty, Nat.add_zero, hmass] using hkv)
    simpa only [card_empty, Nat.add_zero, hmass, F'] using hdrop
  intro h hh
  change layerW F h ≤ mass + layerW F' h
  have hhI := mem_Icc.mp hh
  -- A row of width at least twice the extracted mass survives one of the two shifts.
  by_cases high : Δ ≤ layerW F h
  · by_cases hzero : layerW F h = 0
    · omega
    obtain ⟨z, _, u, v, hr, hu, hv, hs, hau, hbv, hw⟩ := layerW_achieved_pair_k0 hn hm hhI.1
      (by omega : 1 ≤ layerW F h)
    change layerW F h ≤ _ at hw
    by_cases hu' : mass < countGe (n.drop z) u
    · exact hw.trans (transfer hr fullA hhI.1 hs.ge hu' (by omega))
    · exact hw.trans (transfer hr zeroA hhI.1 hs.ge hau (by omega))
  have hgt : H < h := by
    by_contra! hle
    have := layerW_antitone_h F hle
    change Δ + countGe b 2 ≤ layerW F H at hbig
    omega
  have ha_h : 0 < countGe a h := hpaD.trans_le (ns_countGe_antitone _ hhI.2)
  have red := transfer hp zeroA hhI.1 (u := h) (v := 1) (by omega) ha_h
    (by rw [ns_countGe_one_eq_length hb]; omega)
  rw [ns_countGe_one_eq_length hb] at red
  by_contra! fail
  -- If the secondary anchor endpoint fails the full shift, its width is already covered
  -- by the primary endpoint, using the matching bound on red 3- and 4-stars.
  have secondary : countGe a (h - 1) + countGe b 2 - 1 < layerW F h := by
    by_cases hsec : mass < countGe a (h - 1)
    · have bound := transfer hp fullA hhI.1 (u := h - 1) (v := 2) (by omega) hsec (by omega)
      omega
    · by_cases heq : h - 1 = H
      · rw [heq] at hsec ⊢
        omega
      · have ha4 := ns_countGe_antitone a (show 4 ≤ h - 1 by omega)
        omega
  have exception : max (countGe a h + b.length - 1) (countGe a (h - 1) + countGe b 2 - 1) < layerW F h := by omega
  have hrow : b.length < layerW F h := by omega
  obtain ⟨x₀, x, hax, hbx, hlt, hx, hpx, hxb, hw⟩ := br2a_exception_blue_witness
    hD hdeg hn hm hS hG hnu hp haD hb2 hH hgt hhI.2 hanch hrow exception
  have haxv := (hf _ hpx).1
  by_cases hl : mass < (n.drop x).length
  · have hxpay := transfer hpx fullA hhI.1 (u := 1) (v := h) (by omega)
      (by rwa [ns_countGe_one_eq_length haxv]) (by omega)
    rw [ns_countGe_one_eq_length haxv] at hxpay
    change (n.drop x).length + countGe (m.drop (d - x)) h - 1 ≤ mass + layerW F' h at hxpay
    change layerW F h = _ at hw
    omega
  · have hlow := br2a_short_blue_le_anchor (Δ := Δ) hD hdeg hn hm hS hG hnu hp haD hb2
        (hS x hx) hax hbx hlt hpx hH (by omega) (by omega) (by omega : 4 ≤ h) hxb
    change layerW F h = _ at hw
    omega

end Erdos561
