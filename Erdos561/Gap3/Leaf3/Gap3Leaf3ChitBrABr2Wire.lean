module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrABr2Main

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma brA_gt_er_ca2_le_wmax {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hW2_val : layerW (shiftFam n m d S 0) 2 = countGe a_top 2 + b_top.length - 1)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hgt_t : ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card < b_top.length) :
    countGe a_top 2 ≤ K_max.card / 2 := by
  by_contra hgt_a; push Not at hgt_a
  have hb_v : IsValidSeq b_top := (isValidFam_shiftFam hn hm d S 0 _ hmem).2
  have hy_ach : K_max.card / 2 ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨{K_max}, Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hKm), 0, Nat.zero_le _, by simp⟩
  have hperm := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hperm
  have hKm_odd := oddDegDComp_card_eq (hcomp K_max hKm)
  have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd
    (fun K hK => (hcomp K hK).hodd) hy_ach (h := 2) (u := 2) (v := 1)
    (by omega) (by omega) hgt_a
    (by rw [ns_countGe_one_eq_length hb_v]; omega)
  rw [ns_countGe_one_eq_length hb_v, ← hW2_val] at hd
  omega

lemma brA_C_exact_balance {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} {d : ℕ} {S : Finset ℕ}
    {Ks : List (Finset (Fin N))} {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    {K_max : Finset (Fin N)}
    {C C_big : Finset ℕ}
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h)) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let C_sh := C_big.filter (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h)
    let C_br_pos := (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
      (fun h => Δ + (Us h).card < layerW F h)
    let δ_lo := ∑ h ∈ C \ C_big, (Δ - layerW F h)
    let un_big := ∑ h ∈ C_big, ((Δ + (Us h).card) - layerW F h)
    let err_sh := ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)
    let err_br := ∑ h ∈ C_br_pos, ((layerW F h - Δ) - (Us h).card)
    (∑ h ∈ C, layerW F h) + δ_lo + un_big =
      C.card * Δ + (∑ h ∈ C_big, (Us h).card) + err_sh + err_br := by
  intro F Δ C_sh C_br_pos δ_lo un_big err_sh err_br
  have hCbig_sub : C_big ⊆ C := hCbig_eq ▸ Finset.filter_subset _ C
  have hsplit_C : ∑ h ∈ C, layerW F h =
      (∑ h ∈ C \ C_big, layerW F h) + (∑ h ∈ C_big, layerW F h) :=
    (Finset.sum_sdiff hCbig_sub).symm
  have hcard_C : (C \ C_big).card + C_big.card = C.card := Finset.card_sdiff_add_card_eq_card hCbig_sub
  have hlo_id : (∑ h ∈ C \ C_big, layerW F h) + δ_lo = (C \ C_big).card * Δ := by
    dsimp only [δ_lo]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ h ∈ C \ C_big, layerW F h + (Δ - layerW F h) = Δ := fun h hh => by
      have hmem := Finset.mem_sdiff.mp hh
      have hnlt : ¬ Δ < layerW F h := fun hlt =>
        hmem.2 (hCbig_eq ▸ Finset.mem_filter.mpr ⟨hmem.1, hlt⟩)
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
  let C_br := C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)
  have hbig_id : (∑ h ∈ C_big, layerW F h) + un_big =
      C_big.card * Δ + (∑ h ∈ C_big, (Us h).card) +
        ∑ h ∈ C_big, ((layerW F h - Δ) - (Us h).card) := by
    dsimp only [un_big]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ h ∈ C_big, layerW F h + ((Δ + (Us h).card) - layerW F h) =
        (Δ + (Us h).card) + ((layerW F h - Δ) - (Us h).card) := fun h _ => by omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul]
  have hsplit_err : ∑ h ∈ C_big, ((layerW F h - Δ) - (Us h).card) =
      err_sh + ∑ h ∈ C_br, ((layerW F h - Δ) - (Us h).card) := by
    dsimp only [err_sh, C_sh, C_br]
    exact (Finset.sum_filter_add_sum_filter_not C_big
      (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h) _).symm
  have hbr_pos_eq : ∑ h ∈ C_br, ((layerW F h - Δ) - (Us h).card) = err_br := by
    dsimp only [err_br, C_br_pos, C_br]
    rw [← Finset.sum_filter_add_sum_filter_not
      (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h))
      (fun h => Δ + (Us h).card < layerW F h)]
    have hz : ∑ h ∈ (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
        (fun h => ¬ (Δ + (Us h).card < layerW F h)), ((layerW F h - Δ) - (Us h).card) = 0 :=
      Finset.sum_eq_zero fun h hh => by have := (Finset.mem_filter.mp hh).2; omega
    rw [hz, add_zero]
  have hmul_C : (C \ C_big).card * Δ + C_big.card * Δ = C.card * Δ := by
    rw [← add_mul, hcard_C]
  linarith only [hsplit_C, hlo_id, hbig_id, hsplit_err, hbr_pos_eq, hmul_C]

lemma brA_C_bound_or_deficit {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    {W : ℕ} (hW2 : 2 ≤ W)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {C C_big : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let Δ_er := ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let C_sh := C_big.filter (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h)
    let C_br_pos := (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
      (fun h => Δ + (Us h).card < layerW F h)
    let δ_lo := ∑ h ∈ C \ C_big, (Δ - layerW F h)
    let un_big := ∑ h ∈ C_big, ((Δ + (Us h).card) - layerW F h)
    let err_sh := ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)
    let err_br := ∑ h ∈ C_br_pos, ((layerW F h - Δ) - (Us h).card)
    (∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err) ∨
    (C_br_pos.Nonempty ∧
      (∀ y ∈ S, (n.drop y, m.drop (d - y)) ∈ F → Δ_er + 1 ≤ (n.drop y).length) ∧
      2 * W - 1 + err_sh ≤ e_const ∧
      e_const + δ_lo + un_big < 2 * W - 1 + err_sh + err_br ∧
      2 * err_br ≤ 2 * (K_max.card / 2) + D - 7 ∧
      (∑ h ∈ C, layerW F h) + δ_lo + un_big =
        C.card * Δ + (∑ h ∈ C_big, (Us h).card) + err_sh + err_br) := by
  intro F Δ Δ_er e_const C_sh C_br_pos δ_lo un_big err_sh err_br
  have hbal := brA_C_exact_balance (D := D) (G := G) (n := n) (m := m) (d := d) (S := S)
    (Ks := Ks) (X := X) (Us := Us) (K_max := K_max) hCbig_eq
  change (∑ h ∈ C, layerW F h) + δ_lo + un_big =
    C.card * Δ + (∑ h ∈ C_big, (Us h).card) + err_sh + err_br at hbal
  have hCsh_sub : C_sh ⊆ Finset.Icc 3 (D - 1) :=
    Finset.Subset.trans (Finset.filter_subset _ _) hCbig_sub
  have hCsh_big : ∀ h ∈ C_sh, ChitHu1BigAt D G n m d S Ks X Us K_max h :=
    fun h hh => (Finset.mem_filter.mp hh).2
  have hUdeg3 := hUdeg 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hEsh_ec : err_sh + (2 * W - 1) ≤ e_const :=
    brA_Csh_err_sum_le hD hdeg hn hm hS hG hnd hdisj hK2 hcomp hUdeg3 hKm hKmax hW2 hWtop_2e hCsh_sub hCsh_big
  by_cases hle : 2 * W - 1 + err_sh + err_br ≤ e_const + δ_lo + un_big
  · left
    exact ⟨(err_sh + err_br) - (δ_lo + un_big), by omega, by omega⟩
  · right; push Not at hle
    have hne : C_br_pos.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have herr0 : err_br = 0 := by dsimp only [err_br]; rw [hemp, Finset.sum_empty]
      omega
    have hCbr_sub_big : C_br_pos ⊆ C_big :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hCbr_nbig : ∀ h ∈ C_br_pos, ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h :=
      fun h hh => (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2
    obtain ⟨h₀, hh₀⟩ := hne
    have hh₀_gt : Δ + (Us h₀).card < layerW F h₀ := (Finset.mem_filter.mp hh₀).2
    obtain ⟨hforb, S_cb, hScb_sum, hScb_ub⟩ :=
      brA_Cbr_sum_div2_ub hD hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp hUdeg hKm hKmax
        hca2_Δ hC_sub hCbig_eq hCbig_sub hChit_cond hCbr_sub_big hCbr_nbig ⟨h₀, hh₀, hh₀_gt⟩
    have herr_le_Scb : err_br ≤ S_cb := by
      have h1 : err_br = ∑ h ∈ C_br_pos, (layerW F h - (Δ + (Us h).card)) :=
        Finset.sum_congr rfl fun h _ => by omega
      rw [h1]; exact hScb_sum
    exact ⟨⟨h₀, hh₀⟩, hforb, by omega, hle, by omega, hbal⟩

end Erdos561
