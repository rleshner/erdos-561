module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitCommon
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3Common
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub2BridgeCore
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3bET

public section

open SimpleGraph Finset
open scoped Classical
namespace Erdos561

/-- If the red excess is at least the number of blue stars, the matching obstruction
requires at least twice the red excess plus two red stars. -/
private theorem w1_length_of_excess {N D : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (harr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    (he : b.length ≤ excessSum a) : 2 * excessSum a + 2 ≤ a.length := by
  obtain ⟨k, hk, hkt, h⟩ := cpw_of_arrows_lt_len hD G hdeg hb ha (arrows_symm harr)
    (by simpa only [Nat.add_comm b.length] using hnu)
  change 2 + excessSum a ≤ _ at h
  have hb := isValidSeq_length_pos hb
  have ha := isValidSeq_length_pos ha
  have hfloor : 2 + excessSum a ≤ k + (k + a.length - 1) / (k + 1) :=
    h.trans (Nat.add_le_add (Nat.sub_le ..) (min_le_left ..))
  have ek : k + (2 + excessSum a - k) = 2 + excessSum a := by omega
  have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mp
    (show 2 + excessSum a - k ≤ (k + a.length - 1) / (k + 1) by omega)
  have hl : k + a.length - 1 + 1 = k + a.length := by omega
  have ed : k + 1 + (excessSum a - k - 1) = excessSum a := by omega
  have kd : 1 + (k - 1) = k := by omega
  nlinarith only [ek, hmul, hl, ed, kd,
    Nat.zero_le ((k - 1) * (excessSum a - k - 1)),
    congrArg (· * (k + 1)) ek, congrArg (· * (k - 1)) ed, congrArg (· * (k + 1)) kd,
    congrArg (excessSum a * ·) kd]

private lemma evenCountL_le_countGe_two {a : List ℕ} (ha : IsValidSeq a) :
    evenCountL a ≤ countGe a 2 := by
  rw [evenCountL, countGe_eq_card_fin]
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
  have hp := isValidSeq_pos ha i
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

/-- The reverse matching obstruction bounds the red excess above size two by the blue length. -/
private theorem w1_excess_after_twos {N D : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (harr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2) :
    2 + excessSum a ≤ b.length + countGe a 2 := by
  obtain ⟨k, hk, hkt, h⟩ := cpw_of_arrows_lt_len hD G hdeg hb ha (arrows_symm harr)
    (by simpa only [Nat.add_comm b.length] using hnu)
  change 2 + excessSum a ≤ _ at h
  have heven := evenCountL_le_countGe_two ha
  have hmin := min_le_right ((k + a.length - 1) / (k + 1)) (1 + evenCountL a)
  have hp := isValidSeq_length_pos hb
  have hsub := Nat.sub_le k (k / D)
  omega

/-- In the large-red regime all the shifted red sequences are longer than the extraction.
The blue endpoint of every row therefore survives the full red shift. -/
private theorem w1_long_red_right_shift {N D d x₀ x Δ : ℕ} {n m a b : List ℕ} {G : SimpleGraph (Fin N)}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hx₀ : x₀ ≤ d) (hx : x ≤ d) (hlt : x₀ < x)
    (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (ha : IsValidSeq a) (hb : IsValidSeq b) (hb2 : b[0]'(isValidSeq_length_pos hb) = 2)
    (hcb : countGe b 2 = 1)
    (ha' : IsValidSeq (n.drop x)) (hb' : IsValidSeq (m.drop (d - x)))
    (harr : Arrows G (starForestL a) (starForestL b))
    (harr' : Arrows G (starForestL (n.drop x)) (starForestL (m.drop (d - x))))
    (hnu : matchingNum G ≤ a.length + b.length - 2) (ht : b.length ≤ Δ)
    (hc : Δ < countGe a 2) : excessSum a + 1 < (n.drop x).length := by
  obtain ⟨hcb', _, hs', ht'⟩ := shiftFam_gt_x0_antitone hn hm hx₀ hx hlt hax hbx hb hb2 hcb
    (isValidSeq_length_pos ha')
  have he : countGe a 2 ≤ excessSum a := by
    simpa using (mul_countGe_le_excessSum ha (by decide : 2 ≤ 2))
  have he' : countGe (m.drop (d - x)) 2 ≤ excessSum (m.drop (d - x)) := by
    simpa using (mul_countGe_le_excessSum hb' (by decide : 2 ≤ 2))
  have hl := w1_length_of_excess hD hdeg ha hb harr hnu (by omega)
  by_contra! hy
  have hpair : matchingNum G ≤ (m.drop (d - x)).length + (n.drop x).length - 2 := by omega
  have hl' := w1_length_of_excess hD hdeg hb' ha' (arrows_symm harr') hpair (by omega)
  omega

private lemma two_three_le_excess (a : List ℕ) :
    countGe a 2 + countGe a 3 ≤ excessSum a := by
  rw [countGe_eq_card_fin, countGe_eq_card_fin, excessSum]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split <;> split <;> omega

/-- Every achievable singleton split which leaves two positive endpoint counts
in the extracted family pays that endpoint out of the current peel. -/
private lemma w1_red_endpoint_from_split {N : ℕ} {G : SimpleGraph (Fin N)} {K X U : Finset (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b) (arr : Arrows G (starForestL a) (starForestL b))
    {h y : ℕ} (hh : 1 ≤ h) (hy : y ∈ achievableSet [K] X) (hya : y < countGe a h)
    (hyb : K.card / 2 + X.card - y < b.length)
    (hdeg : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) U).degree v ≤ h - 1) :
    countGe a h + b.length - 1 ≤ K.card / 2 + X.card + U.card := by
  rcases mem_achievableSet_iff.mp hy with ⟨KR, hKR, r, hr, rfl⟩
  obtain ⟨XR, hXR, hrfl⟩ := Finset.exists_subset_card_eq hr
  let ar := (∑ C ∈ KR, C.card / 2) + XR.card
  let br := (∑ C ∈ [K].toFinset \ KR, C.card / 2) + (X \ XR).card
  have hsum := Finset.sum_sdiff hKR (f := fun C : Finset (Fin N) => C.card / 2)
  have hab : ar + br = K.card / 2 + X.card := by
    change (∑ x ∈ [K].toFinset \ KR, x.card / 2) + (∑ x ∈ KR, x.card / 2) = K.card / 2 at hsum
    have hx := Finset.card_sdiff_add_card_eq_card hXR
    dsimp only [ar, br]; omega
  have hca : ar < countGe a h := by dsimp only [ar]; rwa [hrfl]
  have hla : ar < a.length := hca.trans_le (List.length_filter_le ..)
  have hlb : br < b.length := by rw [← hrfl] at hyb; change _ - ar < _ at hyb; omega
  have harr := arrows_of_comp_bipartition ha hb arr [K] (List.pairwise_singleton ..) X KR hKR XR hXR hla hlb
  change Arrows (deleteVertsEdges (delIntEdges G K) X) (starForestL (a.drop ar)) (starForestL (b.drop br)) at harr
  have hcg := ns_countGe_drop_antitone ha.2.2 ar h
  have hbound := layerW_u1_v_le_peel hh hdeg (isValidSeq_drop hb br hlb) (isValidSeq_drop ha ar hla)
    (arrows_symm harr) (show 1 ≤ countGe (a.drop ar) h by omega)
  rw [List.length_drop] at hbound
  omega


/-- The first two widths pay simultaneously for the excess red stars above the peel.
The sum uses every upper row, including those at which an endpoint already pays the width. -/
private theorem w1_low_rows_with_red_excess {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (haD : a[0]'(isValidSeq_length_pos ha) = D) (hb2 : b[0]'(isValidSeq_length_pos hb) = 2)
    (hG : Arrows G (starForestL a) (starForestL b))
    {K X : Finset (Fin N)} (hK : OddDegDComp G D K)
    (hc : K.card / 2 < countGe a 2) (hs : K.card / 2 + X.card < a.length) (U : ℕ → Finset (Fin N))
    (hU : ∀ h ∈ Icc 3 (D - 1), ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) (U h)).degree v ≤ h - 1) :
    let Δ := K.card / 2 + X.card
    let J := deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) (U 3)
    let E := ∑ h ∈ Icc 3 (D - 1), (countGe a h - 1 - X.card - (U h).card)
    a.length + b.length - 1 + a.length + E + (if 0 < E then 1 else tauAB J 1 1) ≤
      2 * Δ + 2 * (U 3).card + J.edgeSet.ncard := by
  intro Δ J E
  have hJ : ∀ v, J.degree v ≤ 2 := hU 3 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hsp : a.length - Δ + Δ = a.length := Nat.sub_add_cancel hs.le
  by_cases hpos : 0 < E
  · obtain ⟨hr, _, ht⟩ := sub3b_ET_RV1_RH_bounds hD hK hU ha hb hb2 hG hs (T := Icc 3 (D - 1)) (by rfl) hpos
    change 2 * (a.length - Δ) + 2 * b.length + E + 2 * (tauK J 1) ≤ 2 * (U 3).card + 2 * J.edgeSet.ncard + 1 at hr
    change 2 * (a.length - Δ) + E + 1 ≤ 2 * (U 3).card + 2 * (tauK J 1) at ht
    rw [if_pos hpos]
    have := isValidSeq_length_pos ha
    omega
  · have h1 := sub2_W1_le_Unu2 hD hJ ha hb haD hs hG
    have h2 := (sub2_W2p_le_Ut1 (K_star := K) (X := X) (U := U 3) ha hb (by rw [hb2]) (by omega) hG).1
    have h3 := matchingNum_add_tau10_add_tau11_le_edges J
    change _ ≤ Δ + (U 3).card + matchingNum J at h1
    change _ ≤ Δ + (U 3).card + tauAB J 1 0 at h2
    rw [if_neg hpos]
    omega

/-- Away from the mixed row, any endpoint that exceeds the peel forces the blue
length into the singleton gap. Its remaining cost is charged to the red excess. -/
private theorem w1_endpoint_budget {N : ℕ} {G : SimpleGraph (Fin N)} {K X U : Finset (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b) (arr : Arrows G (starForestL a) (starForestL b))
    {h W : ℕ} (hh : 1 ≤ h) (hp : 0 < countGe a h)
    (hd : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) U).degree v ≤ h - 1)
    (hcover : W ≤ K.card / 2 + X.card + U.card ∨ W ≤ countGe a h + b.length - 1) :
    W ≤ K.card / 2 + X.card + U.card + (countGe a h - 1 - X.card - U.card) := by
  by_cases hpaid : W ≤ K.card / 2 + X.card + U.card
  · omega
  have hred := hcover.resolve_left hpaid
  have htr := single_K_trapped_bounds (K_star := K) (X := X)
    (A := countGe a h) (B := b.length) hp (isValidSeq_length_pos hb) (by omega)
    (fun y hy hya hyb => by
      have hbound := w1_red_endpoint_from_split ha hb arr hh hy hya hyb hd
      omega)
  omega

/-- If the edge bound fails, the mixed row exceeds the combined savings from all the
other upper rows, the top layer and the degree-two residual graph. -/
private theorem w1_unfunded_transition {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hell : ellFam F 2 = D + 1)
    {a b : List ℕ} (hm : (a, b) ∈ F) (haD : a[0]'(isValidSeq_length_pos (hF _ hm).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (hF _ hm).2) = 2)
    (hcaD : countGe a D = 1) (hG : ArrowsFam G F)
    {K X : Finset (Fin N)} (hK : OddDegDComp G D K)
    (hG_lb : D * (K.card / 2 + X.card) + (D - bdryDef G D K) / 2 + (deleteVertsEdges (delIntEdges G K) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (htop : layerW F (D + 1) = 1)
    (hs : K.card / 2 + X.card < a.length) (hbig : K.card / 2 + X.card < countGe a 2)
    (hw1 : layerW F 1 = a.length + b.length - 1) (hw2 : layerW F 2 ≤ a.length)
    (U : ℕ → Finset (Fin N)) (hUd : U D = ∅)
    (hdeg : ∀ h ∈ Icc 3 D, ∀ v,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) (U h)).degree v ≤ h - 1)
    (he : 2 * (U 3).card + (∑ h ∈ Icc 3 (D - 1), (U h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) (U 3)).edgeSet.ncard ≤
        (deleteVertsEdges (delIntEdges G K) X).edgeSet.ncard)
    {g : ℕ} (hg : g ∈ Icc 3 D)
    (hothers : ∀ h ∈ Icc 3 D, h ≠ g →
      layerW F h ≤ K.card / 2 + X.card + (U h).card ∨ layerW F h ≤ countGe a h + b.length - 1)
    (hfail : ¬ targetLFam F ≤ G.edgeSet.ncard) :
    let Δ := K.card / 2 + X.card
    let J := deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) (U 3)
    let E := ∑ h ∈ Icc 3 (D - 1), (countGe a h - 1 - X.card - (U h).card)
    let budget := fun h => Δ + (U h).card + (countGe a h - 1 - X.card - (U h).card)
    budget g + ((D - bdryDef G D K) / 2 - 1) + (if 0 < E then 1 else tauAB J 1 1) +
      (∑ h ∈ (Icc 3 D).erase g, (budget h - layerW F h)) < layerW F g := by
  intro Δ J E budget
  let excess := fun h => countGe a h - 1 - X.card - (U h).card
  let credit := (D - bdryDef G D K) / 2 - 1 + (if 0 < E then 1 else tauAB J 1 1)
  have hlast : excess D = 0 := by simp [excess, hcaD]
  have hUs := w1_low_rows_with_red_excess (a := a) (b := b) hD (hF _ hm).1 (hF _ hm).2 haD hb2 (hG _ hm) hK
    (by omega) hs U (fun h hi => hdeg h (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
      by have := (mem_Icc.mp hi).2; omega⟩))
  change a.length + b.length - 1 + a.length + E + (if 0 < E then 1 else tauAB J 1 1) ≤
    2 * Δ + 2 * (U 3).card + J.edgeSet.ncard at hUs
  by_contra! hle
  have hother (h) (hi : h ∈ (Icc 3 D).erase g) : layerW F h ≤ budget h := by
    obtain ⟨hne, hh⟩ := mem_erase.mp hi
    have hlo := mem_Icc.mp hh
    have hp := ns_countGe_antitone a hlo.2
    exact w1_endpoint_budget (a := a) (b := b) (h := h) (hF _ hm).1 (hF _ hm).2 (hG _ hm)
      (by omega) (by omega) (hdeg h hh) (hothers h hh hne)
  have hbalances : (∑ h ∈ (Icc 3 D).erase g, layerW F h) +
      (∑ h ∈ (Icc 3 D).erase g, (budget h - layerW F h)) =
      ∑ h ∈ (Icc 3 D).erase g, budget h := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun h hi => Nat.add_sub_of_le (hother h hi))
  have hsum : (∑ h ∈ Icc 3 D, layerW F h) ≤ (∑ h ∈ Icc 3 D, budget h) + credit := by
    rw [← sum_erase_add _ _ hg, ← sum_erase_add _ _ hg]
    dsimp only [credit]
    omega
  change (∑ h ∈ Icc 3 D, layerW F h) ≤ (∑ h ∈ Icc 3 D, (Δ + (U h).card + excess h)) + credit at hsum
  rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul] at hsum
  have hi : Icc 3 D = insert D (Icc 3 (D - 1)) := by ext h; simp; omega
  have hn : D ∉ Icc 3 (D - 1) := by simp; omega
  have hq : (∑ h ∈ Icc 3 D, (U h).card) = ∑ h ∈ Icc 3 (D - 1), (U h).card := by rw [hi, sum_insert hn, hUd, card_empty, zero_add]
  have hex : (∑ h ∈ Icc 3 D, excess h) = E := by rw [hi, sum_insert hn, hlast, zero_add]
  rw [hq, hex] at hsum
  have harea : targetLFam F = layerW F 1 + layerW F 2 + (∑ h ∈ Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF hell, show Icc 1 (D + 1) = insert (D + 1) (Icc 1 D) by ext h; simp; omega,
      Finset.sum_insert (by simp), show Icc 1 D = insert 1 (insert 2 (Icc 3 D)) by ext h; simp; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ac_rfl
  have hmul : (D + 1 - 3) * Δ + 2 * Δ = D * Δ := by rw [← Nat.add_mul]; congr 1; omega
  have hb := hK.hb_le
  dsimp only [credit] at hsum
  change D * Δ + _ + _ ≤ _ at hG_lb
  change 2 * (U 3).card + _ + J.edgeSet.ncard ≤ _ at he
  omega

/-- Row `h` is attained at `(2, h - 1)`, where `h - 1` is the largest blue head
among the valid shifts to the right of the anchor. -/
def W1TransitionHeight (n m : List ℕ) (d : ℕ) (S : Finset ℕ) (x₀ h : ℕ) : Prop :=
  (∃ x ∈ S, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
    0 < countGe (m.drop (d - x)) (h - 1) ∧
    0 < countGe (n.drop x) 2 ∧
    layerW (shiftFam n m d S 0) h = countGe (n.drop x) 2 + countGe (m.drop (d - x)) (h - 1) - 1) ∧
  (∀ x ∈ S, x₀ < x → (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 →
    countGe (m.drop (d - x)) h = 0)

private theorem w1_bad_peel_transition {N D d x₀ : ℕ} {n m a b : List ℕ}
    {S : Finset ℕ} {G : SimpleGraph (Fin N)} {K X U : Finset (Fin N)}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hx₀ : x₀ ∈ S)
    (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (ha : IsValidSeq a) (hb : IsValidSeq b) (hb2 : b[0]'(isValidSeq_length_pos hb) = 2)
    (hcb : countGe b 2 = 1)
    (hmem : (a, b) ∈ shiftFam n m d S 0) (hg : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ a.length + b.length - 2) (ht : b.length ≤ K.card / 2 + X.card)
    (hc : K.card / 2 + X.card < countGe a 2) {h : ℕ} (hh : 3 ≤ h)
    (hdegU : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) U).degree v ≤ h - 1)
    (hChit : ∃ z ∈ Icc 3 D,
      max (countGe a z + b.length - 1) (countGe a (z - 1) + countGe b 2 - 1) <
        layerW (shiftFam n m d S 0) z) :
    let F := shiftFam n m d S 0
    let Δ := K.card / 2 + X.card
    Δ + U.card < layerW F h → countGe a h + b.length - 1 < layerW F h →
    4 ≤ h ∧ layerW F h ≤ countGe a 2 - 1 ∧ W1TransitionHeight n m d S x₀ h := by
  intro F Δ hbad hred
  change b.length ≤ Δ at ht
  change Δ < countGe a 2 at hc
  have hv := isValidFam_shiftFam hn hm d S 0
  have hE : countGe a 2 ≤ excessSum a := by simpa using mul_countGe_le_excessSum ha (by decide : 2 ≤ 2)
  have he2 := w1_excess_after_twos hD hdeg ha hb (hg _ hmem) hnu
  have he3 := two_three_le_excess a
  have hblue (x) (hx : x ∈ S) (hlt : x₀ < x) (hmx : (n.drop x, m.drop (d - x)) ∈ F)
      (hpos : 0 < countGe (m.drop (d - x)) h) :
      excessSum a + 1 < layerW F h ∧
      (n.drop x).length + countGe (m.drop (d - x)) h - 1 ≤ Δ + U.card := by
    have ha' : IsValidSeq (n.drop x) := (hv _ hmx).1
    have hb' : IsValidSeq (m.drop (d - x)) := (hv _ hmx).2
    have hlen := w1_long_red_right_shift hD hdeg hn hm (hS _ hx₀) (hS _ hx) hlt hax hbx ha hb hb2 hcb
      ha' hb' (hg _ hmem) (hg _ hmx) hnu ht hc
    have hone := ns_countGe_one_eq_length ha'
    have hrow := layerW_ge_countGe_add_of_mem hv hmx (h := h) (u := 1) (v := h) (by omega)
      (by rw [hone]; exact isValidSeq_length_pos ha') hpos
    rw [hone] at hrow
    change _ ≤ layerW F h at hrow
    refine ⟨by omega, ?_⟩
    have hy : 0 ∈ achievableSet [K] X := mem_achievableSet_iff.mpr ⟨∅, empty_subset _, 0, by omega, by simp⟩
    have hp := w1_red_endpoint_from_split hb' ha' (arrows_symm (hg _ hmx)) (by omega) hy hpos
      (by change Δ - 0 < _; omega) hdegU
    change _ ≤ Δ + U.card at hp
    omega
  have hmax3 : ∃ x ∈ S, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧ 0 < countGe (m.drop (d - x)) 3 := by
    obtain ⟨z, hz, hCh⟩ := hChit
    have hz3 := (mem_Icc.mp hz).1
    obtain h0 | hp | hi := shiftFam_layerW_h_cases hn hm hS hx₀ hax hbx hb hb2 hcb hz3
    · rw [hcb, Nat.add_sub_cancel] at hCh
      omega
    · obtain ⟨x, hx, hlt, hpair, hp,-⟩ := hp
      exact ⟨x, hx, hlt, hpair, hp.trans (ns_countGe_antitone _ hz3)⟩
    · obtain ⟨x, hx, u, v, hlt, hpair, hu, hv, heq, hp, hq,-⟩ := hi
      exact ⟨x, hx, hlt, hpair, hq.trans (ns_countGe_antitone _ hv)⟩
  have hpred := ns_countGe_antitone a (show 2 ≤ h - 1 by omega)
  obtain hh0 | hB | hI := shiftFam_layerW_h_cases hn hm hS hx₀ hax hbx hb hb2 hcb hh
  · change layerW F h ≤ _ at hh0
    have hdom : layerW F h ≤ countGe a (h - 1) := by omega
    by_cases h3 : h = 3
    · obtain ⟨x, hx, hlt, hpair, hp⟩ := hmax3
      have := (hblue x hx hlt hpair (h3 ▸ hp)).1
      omega
    · have := ns_countGe_antitone a (show 3 ≤ h - 1 by omega)
      omega
  · obtain ⟨x, hx, hlt, hmx, hp, hw⟩ := hB
    change layerW F h ≤ _ at hw
    have hd := (hblue x hx hlt hmx hp).2
    omega
  · obtain ⟨x, hx, u, v, hlt, hmx, hu, hv3, huv, hp, hq, hw⟩ := hI
    change layerW F h ≤ _ at hw
    have ha' : IsValidSeq (n.drop x) := (hv _ hmx).1
    have hprops := shiftFam_gt_x0_antitone hn hm (hS _ hx₀) (hS _ hx) hlt hax hbx hb hb2 hcb
      (isValidSeq_length_pos ha')
    have hqle := hprops.2.1 v hv3
    have hcu := ns_countGe_drop_antitone hn.2.2 x u
    have hca : countGe a u = countGe n u - x₀ := by rw [hax, ns_countGe_drop_antitone hn.2.2]
    have hwu : layerW F h < countGe a u := by omega
    have hu2 : u = 2 := by
      by_contra! hh'
      have hhlo := ns_countGe_antitone a (show 3 ≤ u by omega)
      omega
    have hvpred : v = h - 1 := by omega
    subst u; subst v
    have hl := layerW_ge_countGe_add_of_mem hv hmx (h := h) (u := 2) (v := h - 1) (by omega) hp hq
    have hnone (y) (hy : y ∈ S) (hlt' : x₀ < y) (hm' : (n.drop y, m.drop (d - y)) ∈ F) :
        countGe (m.drop (d - y)) h = 0 := by
      by_contra! hn'
      have hhigh := (hblue y hy hlt' hm' (by omega)).1
      omega
    refine ⟨by omega, by omega, ⟨⟨x, hx, hlt, hmx, hq, hp, le_antisymm hw hl⟩, hnone⟩⟩


private theorem W1TransitionHeight.unique {n m d S x₀ h h' } (hh : W1TransitionHeight n m d S x₀ h)
    (hh' : W1TransitionHeight n m d S x₀ h') : h = h' := by
  have le_of_trans {j k} (hk : W1TransitionHeight n m d S x₀ k) (hj : W1TransitionHeight n m d S x₀ j) : j ≤ k := by
    by_contra! hlt
    obtain ⟨x, hx, hh, hpair, hy,-⟩ := hj.1
    have hz := hk.2 x hx hh hpair
    have hc := ns_countGe_antitone (m.drop (d - x)) (show k ≤ j - 1 by omega)
    omega
  exact le_antisymm (le_of_trans hh' hh) (le_of_trans hh hh')

/-- The anchor with blue length less than its red 2-star count has at least three
times that count in its red sequence when a red star has size at least three. -/
private theorem w1_red_length_three_counts {N D : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (ha3 : 0 < countGe a 3) (ht : b.length < countGe a 2)
    (arr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2) :
    3 * countGe a 2 + 2 ≤ a.length := by
  obtain ⟨k, hk, hkt, h⟩ := cpw_of_arrows_lt_len hD G hdeg hb ha (arrows_symm arr)
    (by simpa only [Nat.add_comm b.length] using hnu)
  change 2 + excessSum a ≤ _ at h
  have he := two_three_le_excess a
  have heven := evenCountL_le_countGe_two ha
  have hek := h.trans (Nat.add_le_add (Nat.sub_le ..) (min_le_right ..))
  have hfloor := h.trans (Nat.add_le_add (Nat.sub_le ..) (min_le_left ..))
  have hbpos := isValidSeq_length_pos hb
  have hc : 2 ≤ k := by omega
  have hkE : k + 2 ≤ excessSum a := by omega
  have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mp
    (show 2 + excessSum a - k ≤ (k + a.length - 1) / (k + 1) by omega)
  have hk1 : k = 2 + (k - 2) := by omega
  have hE1 : excessSum a = k + 2 + (excessSum a - k - 2) := by omega
  have hdiff : 2 + excessSum a - k = 4 + (excessSum a - k - 2) := by omega
  have hlen : k + a.length - 1 + 1 = k + a.length := by omega
  rw [hdiff] at hmul
  have hge : 3 * excessSum a ≤ a.length + 1 := by
    nlinarith only [hmul, hlen, hE1, congrArg (· * (excessSum a - k - 2)) hk1,
      Nat.zero_le ((k - 2) * (excessSum a - k - 2))]
  omega

/-- Every shift to the right of the anchor which retains a red 2-star retains
more than twice the anchor count of red 2-stars in total length. -/
private theorem w1_mixed_red_prefix_length {n a : List ℕ} {x₀ x : ℕ}
    (hn : IsValidSeq n) (ha : a = n.drop x₀) (hx : x₀ ≤ x)
    (hp : 0 < countGe (n.drop x) 2) (hl : 3 * countGe a 2 ≤ a.length) :
    2 * countGe a 2 < (n.drop x).length := by
  subst a
  rw [ns_countGe_drop_antitone hn.2.2] at hp
  rw [ns_countGe_drop_antitone hn.2.2, List.length_drop] at hl ⊢
  have hlen : countGe n 2 ≤ n.length := List.length_filter_le ..
  omega

private theorem w1_matching_at_anchor {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F) {a b : List ℕ}
    (hW : layerW F 1 = a.length + b.length - 1) (hnu : matchingNum G ≤ lenFam F - 1) :
    matchingNum G ≤ a.length + b.length - 2 := by
  have hlen : lenFam F ≤ layerW F 1 := by
    refine Finset.sup_le fun ⟨a, b⟩ hab => ?_
    obtain ⟨ha, hb⟩ := hF_val _ hab
    simpa only [ns_countGe_one_eq_length ha, ns_countGe_one_eq_length hb] using
      (layerW_ge_countGe_add_of_mem hF_val hab (h := 1) (u := 1) (v := 1) le_rfl
        (by rw [ns_countGe_one_eq_length ha]; exact isValidSeq_length_pos ha)
        (by rw [ns_countGe_one_eq_length hb]; exact isValidSeq_length_pos hb))
  omega

/-- The shifted pair determines every row below the transition. The anchor determines
every row above it. The shifted red sequence is long enough for two component extractions. -/
theorem w1_transition_rows {N D g d x₀ Δ : ℕ} {G : SimpleGraph (Fin N)} {n m a b : List ℕ}
    {S : Finset ℕ} (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hx₀ : x₀ ∈ S) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) = 1)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnuF : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (ht : b.length ≤ Δ) (hc : Δ < countGe a 2) (hg : 4 ≤ g)
    (htrans : W1TransitionHeight n m d S x₀ g) :
    let F := shiftFam n m d S 0
    ∃ x ∈ S, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧
      2 * countGe a 2 < (n.drop x).length ∧
      0 < countGe (n.drop x) 2 ∧ 0 < countGe (m.drop (d - x)) (g - 1) ∧
      layerW F g = countGe (n.drop x) 2 + countGe (m.drop (d - x)) (g - 1) - 1 ∧
      (∀ h ∈ Icc 1 (g - 1), 0 < countGe (m.drop (d - x)) h ∧
        layerW F h = (n.drop x).length + countGe (m.drop (d - x)) h - 1) ∧
      (∀ h ∈ Icc (g + 1) D, 0 < countGe a h ∧ countGe a h ≤ b.length ∧
        layerW F h = countGe a h + b.length - 1) ∧ (g < D → layerW F D = b.length) := by
  intro F
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hp).1
  have hb : IsValidSeq b := (hf _ hp).2
  have hlayers := shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2
  have hpD := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hp2 := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hcaD : countGe a D = 1 := by omega
  have hcb : countGe b 2 = 1 := by omega
  have hnu := w1_matching_at_anchor hf hlayers.1 hnuF
  have he := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hnu
  have he3 := two_three_le_excess a
  have hE2 : countGe a 2 ≤ excessSum a := by simpa using mul_countGe_le_excessSum ha (by decide : 2 ≤ 2)
  have haLong := w1_length_of_excess hD hdeg ha hb (hG _ hp) hnu (by omega)
  obtain ⟨⟨x, hx, hlt, hpair, hq, hr, hwg⟩, hglobal⟩ := htrans
  have hlen := w1_long_red_right_shift hD hdeg hn hm (hS _ hx₀) (hS _ hx) hlt hax hbx ha hb hb2 hcb
    (hf _ hpair).1 (hf _ hpair).2 (hG _ hp) (hG _ hpair) hnu ht hc
  have hxprops := shiftFam_gt_x0_antitone hn hm (hS _ hx₀) (hS _ hx) hlt hax hbx hb hb2 hcb
    (isValidSeq_length_pos (hf _ hpair).1)
  have hLang := isValidSeq_length_pos (hf _ hpair).1
  change 0 < (n.drop x).length at hLang
  have hI (y u v : ℕ) (hy : y ∈ S) (hylt : x₀ < y)
      (hyp : (n.drop y, m.drop (d - y)) ∈ F) (hv : 3 ≤ v) (hpos : 0 < countGe (n.drop y) u) :
      countGe (n.drop y) u + countGe (m.drop (d - y)) v - 1 < countGe a u := by
    have H := shiftFam_gt_x0_antitone hn hm (hS _ hx₀) (hS _ hy) hylt hax hbx hb hb2 hcb
      (isValidSeq_length_pos (hf _ hyp).1)
    have hyv := H.2.1 v hv
    have hyu := ns_countGe_drop_antitone hn.2.2 y u
    have hau : countGe a u = countGe n u - x₀ := by rw [hax, ns_countGe_drop_antitone hn.2.2]
    omega
  have hsuf (h) (hi : h ∈ Icc (g + 1) D) : 0 < countGe a h ∧ countGe a h ≤ b.length ∧
      layerW F h = countGe a h + b.length - 1 := by
    have hh := mem_Icc.mp hi
    have hpa := ns_countGe_antitone a hh.2
    have h3 := ns_countGe_antitone a (show 3 ≤ h by omega)
    have hpre := ns_countGe_antitone a (show 3 ≤ h - 1 by omega)
    have hlow := layerW_ge_countGe_add_of_mem hf hp (h := h) (u := h) (v := 1) (by omega) (by omega)
      (by rw [ns_countGe_one_eq_length hb]; exact isValidSeq_length_pos hb)
    rw [ns_countGe_one_eq_length hb] at hlow
    change _ ≤ layerW F h at hlow
    refine ⟨by omega, by omega, le_antisymm ?_ hlow⟩
    obtain hA | hB | hI' := shiftFam_layerW_h_cases hn hm hS hx₀ hax hbx hb hb2 hcb (by omega : 3 ≤ h)
    · change layerW F h ≤ max _ _ at hA
      omega
    · obtain ⟨y, hy, hgt, hp', hpos, _⟩ := hB
      have hz := hglobal y hy hgt hp'
      have hle := ns_countGe_antitone (m.drop (d - y)) (show g ≤ h by omega)
      omega
    · obtain ⟨y, hy, u, v, hgt, hp', hu, hv, hs, hru, hbv, hw⟩ := hI'
      have hz := hglobal y hy hgt hp'
      have huv : 3 ≤ u := by
        by_contra! hno
        have := ns_countGe_antitone (m.drop (d - y)) (show g ≤ v by omega)
        omega
      have hbound := hI y u v hy hgt hp' hv hru
      have := ns_countGe_antitone a huv
      change layerW F h ≤ _ at hw
      omega
  have h3 := ns_countGe_antitone a (show 3 ≤ D by omega)
  have hanchorLength := w1_red_length_three_counts hD hdeg ha hb (by omega) (by omega) (hG _ hp) hnu
  have hlong := w1_mixed_red_prefix_length hn hax hlt.le hr (by omega)
  refine ⟨x, hx, hlt, hpair, hlong, hr, hq, hwg,?_, hsuf,?_⟩
  · intro h hi
    have hh := mem_Icc.mp hi
    have hqh := hq.trans_le (ns_countGe_antitone _ hh.2)
    refine ⟨hqh,?_⟩
    rcases hxprops with ⟨ht2, hv3, hlenx, hlenb⟩
    by_cases h1 : h = 1
    · subst h
      rw [ns_countGe_one_eq_length (hf _ hpair).2]
      rw [hlayers.1]
      change a.length + b.length - 1 = (n.drop x).length + (m.drop (d - x)).length - 1
      omega
    by_cases h2 : h = 2
    · subst h
      rw [hlayers.2.1, hcb, ht2]
      omega
    have hlarge := layerW_ge_countGe_add_of_mem hf hpair (h := h) (u := 1) (v := h) (by omega)
      (by rw [ns_countGe_one_eq_length (hf _ hpair).1]; exact hLang) hqh
    rw [ns_countGe_one_eq_length (hf _ hpair).1] at hlarge
    change (n.drop x).length + countGe (m.drop (d - x)) h - 1 ≤ layerW F h at hlarge
    refine le_antisymm ?_ hlarge
    obtain hA | hB | hI' := shiftFam_layerW_h_cases hn hm hS hx₀ hax hbx hb hb2 hcb (by omega : 3 ≤ h)
    · have hp3 := ns_countGe_antitone a (show 3 ≤ h by omega)
      have hpred := ns_countGe_antitone a (show 2 ≤ h - 1 by omega)
      change layerW F h ≤ max _ _ at hA
      omega
    · obtain ⟨y, hy, hgt, hp', hypos, hw⟩ := hB
      change layerW F h ≤ _ at hw
      have hlenY := isValidSeq_length_pos (hf _ hp').1
      change 0 < (n.drop y).length at hlenY
      have hdX := hS x hx
      have hdY := hS y hy
      rw [List.length_drop] at hw hlenY hLang ⊢
      rw [ns_countGe_drop_antitone hm.2.2] at hw hypos hqh ⊢
      omega
    · obtain ⟨y, hy, u, v, hgt, hp', hu, hv, hs, hru, hbv, hw⟩ := hI'
      have hbound := hI y u v hy hgt hp' hv hru
      have := ns_countGe_antitone a hu
      change layerW F h ≤ _ at hw
      omega
  · intro hh
    have H := (hsuf D (mem_Icc.mpr ⟨by omega, le_rfl⟩)).2.2
    omega

noncomputable def W1UnpaidRows {N D : ℕ} (F : Finset (List ℕ × List ℕ))
    (a b : List ℕ) (Δ : ℕ) (U : ℕ → Finset (Fin N)) : Finset ℕ :=
  (Icc 3 D).filter (fun h => Δ + (U h).card < layerW F h ∧ countGe a h + b.length - 1 < layerW F h)

/-- For any degree peel with its standard edge credit, positive-boundary large red
either closes outright or has exactly one unpaid row, immediately above the largest blue height.
The shifted pair attains this row at red height two, and its deficit exceeds the
combined savings from the other rows and the singleton extraction. -/
theorem w1_large_red_transition {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v, G.degree v ≤ D) {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hWtop1 : layerW (shiftFam n m d S 0) (D + 1) = 1)
    (hChit : ∃ z ∈ Icc 3 D, max (countGe a_top z + b_top.length - 1)
      (countGe a_top (z - 1) + countGe b_top 2 - 1) < layerW (shiftFam n m d S 0) z)
    (K X : Finset (Fin N)) (hK : OddDegDComp G D K)
    (hH : ∀ v, (deleteVertsEdges (delIntEdgesList G [K]) X).degree v ≤ D - 1)
    (heK : G.edgeSet.ncard = D * ((K.card - 1) / 2) + (D - bdryDef G D K) / 2 + (delIntEdgesList G [K]).edgeSet.ncard)
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G [K]) X).edgeSet.ncard ≤ (delIntEdgesList G [K]).edgeSet.ncard)
    (hbig : K.card / 2 + X.card < countGe a_top 2) :
    let F := shiftFam n m d S 0
    let Δ := K.card / 2 + X.card
    let H := deleteVertsEdges (delIntEdges G K) X
    ∀ U : ℕ → Finset (Fin N), U D = ∅ →
      (∀ h ∈ Icc 3 D, ∀ v, (deleteVertsEdges H (U h)).degree v ≤ h - 1) →
      2 * (U 3).card + (∑ h ∈ Icc 3 (D - 1), (U h).card) + (deleteVertsEdges H (U 3)).edgeSet.ncard ≤ H.edgeSet.ncard →
      targetLFam F ≤ G.edgeSet.ncard ∨
      ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) ∧ ∃ h ∈ Icc 4 D,
        W1UnpaidRows (D := D) F a_top b_top Δ U = {h} ∧
        (Δ + (U h).card + (countGe a_top h - 1 - X.card - (U h).card) + ((D - bdryDef G D K) / 2 - 1)+
          (if 0 < ∑ j ∈ Icc 3 (D - 1), (countGe a_top j - 1 - X.card - (U j).card)
           then 1 else tauAB (deleteVertsEdges H (U 3)) 1 1) +
          (∑ j ∈ (Icc 3 D).erase h, (Δ + (U j).card + (countGe a_top j - 1 - X.card - (U j).card) -
            layerW F j)) < layerW F h) ∧
        layerW F h ≤ countGe a_top 2 - 1 ∧ W1TransitionHeight n m d S x₀ h := by
  intro F Δ H U hUd hdegU heU
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hw : (K.card - 1) / 2 = K.card / 2 := by have := oddDegDComp_card_eq hK; omega
  have hG_lb : D * (K.card / 2 + X.card) + (D - bdryDef G D K) / 2 + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    rw [Nat.mul_add, ← hw, heK]
    change D * ((K.card - 1) / 2) + D * X.card + (D - bdryDef G D K) / 2 +
      (deleteVertsEdges (delIntEdgesList G [K]) X).edgeSet.ncard ≤ _
    omega
  have hx : ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) := by
    rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩
    have hc₀z : c₀ = 0 := by omega
    subst hc₀z
    rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
    rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
    exact ⟨x₀, hx₀S, ha_eq, hb_eq⟩
  obtain ⟨x₀, hx₀, hax, hbx⟩ := hx
  have hlayers := shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hmem haD hb2
  have hW1 : layerW F 1 = a_top.length + b_top.length - 1 := hlayers.1
  have hWtop_lb : countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := hlayers.2.2.2
  change layerW F (D + 1) = 1 at hWtop1
  have hap : 0 < countGe a_top D := (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) D).mp haD.ge
  have hbp : 0 < countGe b_top 2 := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp hb2.ge
  have hcaD : countGe a_top D = 1 := by omega
  have hcb : countGe b_top 2 = 1 := by omega
  have hW2 : layerW F 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length := by
    simpa only [hcb, Nat.add_sub_cancel] using le_of_eq hlayers.2.1
  have hnu_ab := w1_matching_at_anchor hF_val hW1 hnu
  have ht := sub2_t_le_Delta (G := G) (K_star := K) (X := X) hH ha_val hb_val haD (hG _ hmem)
  have hE : countGe a_top 2 ≤ excessSum a_top := by simpa using mul_countGe_le_excessSum ha_val (by decide : 2 ≤ 2)
  have hs := w1_length_of_excess (by omega) hdeg ha_val hb_val (hG _ hmem) hnu_ab (by omega)
  let T := W1UnpaidRows (D := D) F a_top b_top Δ U
  by_cases hgoal : targetLFam F ≤ G.edgeSet.ncard
  · exact Or.inl hgoal
  right
  have hs2 : layerW F 2 ≤ a_top.length := hW2.trans (max_le (by omega) le_rfl)
  have fund (g : ℕ) (hg : g ∈ Icc 3 D)
      (hother : ∀ k ∈ Icc 3 D, k ≠ g → k ∉ T) :=
    w1_unfunded_transition (by omega : 4 ≤ D) hF_val hell hmem haD hb2 hcaD hG hK hG_lb hWtop1
      (by omega) hbig hW1 hs2 U hUd hdegU heU hg (fun k hi hne => by
        by_contra! hbad
        exact hother k hi hne (mem_filter.mpr ⟨hi, hbad⟩)) hgoal
  by_cases hT : T.Nonempty
  ·
    have hloc (k) (hk : k ∈ T) : 4 ≤ k ∧ layerW F k ≤ countGe a_top 2 - 1 ∧ W1TransitionHeight n m d S x₀ k := by
      have hi := Finset.mem_filter.mp hk
      exact w1_bad_peel_transition (by omega) hdeg hn hm hS hx₀ hax hbx ha_val hb_val hb2 hcb hmem hG hnu_ab ht hbig
        (mem_Icc.mp hi.1).1 (hdegU k hi.1) hChit hi.2.1 hi.2.2
    obtain ⟨h, hh⟩ := hT
    have hc := hloc h hh
    have hunique (k) (hk : k ∈ T) : k = h := (hloc k hk).2.2.unique hc.2.2
    refine ⟨x₀, hx₀, hax, hbx, h, mem_Icc.mpr ⟨hc.1, (mem_Icc.mp (mem_filter.mp hh).1).2⟩,?_,
      fund h (mem_filter.mp hh).1 (fun k _ hne hk => hne (hunique k hk)), hc.2.1, hc.2.2⟩
    exact Finset.Subset.antisymm (fun k hk => mem_singleton.mpr (hunique k hk)) (singleton_subset_iff.mpr hh)
  · have hi : D ∈ Icc 3 D := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hbad := fund D hi (fun k _ _ hk => hT ⟨k, hk⟩)
    have hcover : layerW F D ≤ Δ + (U D).card ∨ layerW F D ≤ countGe a_top D + b_top.length - 1 := by
      by_contra! hno
      exact hT ⟨D, mem_filter.mpr ⟨hi, hno⟩⟩
    have hrow := w1_endpoint_budget (a := a_top) (b := b_top) (h := D) ha_val hb_val (hG _ hmem)
      (by omega) (by omega) (hdegU D hi) hcover
    change _ ≤ Δ + _ + _ at hrow
    dsimp only at hbad
    omega

end Erdos561
