module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrABr2Close

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma brA_lt_k1_Cbig_false {N D : ℕ}
    {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)}
    {a_top b_top : List ℕ} (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_B : Finset (Fin N)} {K_red : Finset (Finset (Fin N))}
    (hKred_sub : K_red ⊆ Ks.toFinset)
    {C C_big : Finset ℕ}
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW F h))
    (hCbig_ne : C_big.Nonempty)
    (hC_le_s : ∀ h ∈ C, layerW F h ≤ a_top.length - 1)
    (hlt_t : (∑ K ∈ Ks.toFinset \ K_red, K.card / 2) + X.card + U_B.card +
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard <
      b_top.length) :
    False := by
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U_B
  set K_out := Ks.toFinset \ K_red
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ (∃ K ∈ K_red, x ∈ K ∧ y ∈ K)
      symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr_ab R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · have hR_cov : ∀ x y, R.Adj x y →
        (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
        x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨ (⊥ : SimpleGraph (Fin N)).Adj x y :=
      fun _ _ h => Or.inl h.2
    have hla := blue_starForest_le_starCover (Ks₂ := K_red) (X := ∅) (U₂ := ∅) (H₂ := ⊥) ha_v hR_cov cA
    simp only [Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hla
    have hle_all : ∑ K ∈ K_red, K.card / 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
      rw [← hw_eq, ← List.sum_toFinset _ hnd]
      exact Finset.sum_le_sum_of_subset hKred_sub
    obtain ⟨h₀, hh₀⟩ := hCbig_ne
    have hf := Finset.mem_filter.mp (hCbig_eq ▸ hh₀)
    have hs_ge := hC_le_s h₀ hf.1
    omega
  · have hB_cov : ∀ x y, (G \ R).Adj x y →
        (∃ K ∈ K_out, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U_B ∨ y ∈ U_B ∨ H₂.Adj x y := by
      intro x y ⟨hGxy, hnotR⟩
      by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
      · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
        by_cases hKr : K ∈ K_red
        · exact absurd ⟨hGxy, K, hKr, hxK, hyK⟩ hnotR
        · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, hKr⟩, hxK, hyK⟩
      · have hGrem : (delIntEdgesList G Ks).Adj x y :=
          (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
        by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
        by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
        by_cases hxU : x ∈ U_B; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
        by_cases hyU : y ∈ U_B; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩))))
    have hlb := blue_starForest_le_starCover (Ks₂ := K_out) (X := X) (U₂ := U_B) (H₂ := H₂) hb_v hB_cov cB
    have hlb' : b_top.length ≤ (∑ K ∈ Ks.toFinset \ K_red, K.card / 2) + X.card + U_B.card +
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard := hlb
    exact Nat.lt_irrefl _ (lt_of_le_of_lt hlb' hlt_t)

lemma brA_u1_witness_err_er_zero {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {Ks_er : List (Finset (Fin N))} (hnd_er : Ks_er.Nodup)
    (hcomp_er : ∀ K ∈ Ks_er, OddDegDComp G D K) {X : Finset (Fin N)}
    {x h : ℕ} (_hxS : x ∈ S) (hh1 : 1 ≤ h)
    (hpx : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hla : (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card + 1 ≤ (n.drop x).length)
    (hcv : 1 ≤ countGe (m.drop (d - x)) h)
    (hWh : layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1) :
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    layerW (shiftFam n m d S 0) h - (Δ_er + layerW F_er h) = 0 := by
  intro Δ_er F_er
  have hw_er : (Ks_er.map (fun K => K.card / 2)).sum = (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_er K hK); omega
  have hΔ_mem : Δ_er ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨Ks_er.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_er, hw_er]⟩
  have ha_v : IsValidSeq (n.drop x) := (isValidFam_shiftFam hn hm d S 0 _ hpx).1
  have hd := layerW_drop_of_achievable_k0 hn hm hS hpx hnd_er
    (fun K hK => (hcomp_er K hK).hodd) hΔ_mem (h := h) (u := 1) (v := h)
    hh1 (by omega) (by rw [ns_countGe_one_eq_length ha_v]; dsimp only [Δ_er]; omega) (by omega)
  rw [ns_countGe_one_eq_length ha_v] at hd
  change (n.drop x).length + countGe (m.drop (d - x)) h - 1 ≤ Δ_er + layerW F_er h at hd
  omega

lemma brA_C_small_err_er_props {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hforb : ∀ y ∈ S, (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + 1 ≤ (n.drop y).length)
    {h : ℕ} (hhI : h ∈ Finset.Icc 3 D)
    (hChit : max (countGe a_top h + b_top.length - 1)
      (countGe a_top (h - 1) + countGe b_top 2 - 1) < layerW (shiftFam n m d S 0) h)
    (hle_Δ : layerW (shiftFam n m d S 0) h ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (herr_pos : 0 < layerW (shiftFam n m d S 0) h -
      ((((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m
          (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h)) :
    let F := shiftFam n m d S 0
    let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    4 ≤ h ∧
    ∃ x ∈ S, ∃ u v : ℕ,
      2 ≤ u ∧ 3 ≤ v ∧ u + v = h + 1 ∧
      (n.drop x, m.drop (d - x)) ∈ F ∧
      1 ≤ countGe (n.drop x) u ∧ countGe (n.drop x) u ≤ Δ_er ∧
      2 ≤ countGe (m.drop (d - x)) v ∧
      layerW F h ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 ∧
      layerW F h ≤ countGe a_top u - 1 ∧
      (layerW F h - Δ_er) + (Δ - layerW F h) = K_max.card / 2 := by
  intro F Ks_er Δ_er Δ
  have hnd_er : Ks_er.Nodup := hnd.erase K_max
  have hcomp_er : ∀ K ∈ Ks_er, OddDegDComp G D K := fun K hK => hcomp K (List.mem_of_mem_erase hK)
  have hw_er : (Ks_er.map (fun K => K.card / 2)).sum = (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_er K hK); omega
  have hΔ_mem : Δ_er ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨Ks_er.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_er, hw_er]⟩
  have hsum_w := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hsum_w
  have hKm_odd := oddDegDComp_card_eq (hcomp K_max hKm)
  have hΔ_eq : Δ = Δ_er + K_max.card / 2 := by dsimp only [Δ, Δ_er, Ks_er]; omega
  obtain ⟨_, _, _, _, x, hxS, u, v, _, hpx, hu1, hv3, huv, hcu, hcv, hWh_le, _, _, _, hWh_ca, _, _⟩ :=
    chit_achiever_props (by omega) hn hm hS hmem haD hb2 hhI hChit
  have ha_v : IsValidSeq (n.drop x) := (isValidFam_shiftFam hn hm d S 0 _ hpx).1
  have hu2 : 2 ≤ u := by
    by_contra hlt2
    have hu_eq : u = 1 := by omega
    have hv_eq : v = h := by omega
    subst u v
    rw [ns_countGe_one_eq_length ha_v] at hWh_le
    have hz := brA_u1_witness_err_er_zero hn hm hS hnd_er hcomp_er hxS
      (by omega) hpx (hforb x hxS hpx) hcv hWh_le
    dsimp only [Ks_er] at hz; omega
  have hcu_le : countGe (n.drop x) u ≤ Δ_er := by
    by_contra hgt; push Not at hgt
    have hd := layerW_drop_of_achievable_k0 hn hm hS hpx hnd_er
      (fun K hK => (hcomp_er K hK).hodd) hΔ_mem (h := h) (u := u) (v := v)
      (by have := (Finset.mem_Icc.mp hhI).1; omega) (by omega) hgt (by omega)
    dsimp only [F, Ks_er, Δ_er] at hd herr_pos hWh_le; omega
  dsimp only [F, Δ] at hle_Δ ⊢
  exact ⟨by omega, x, hxS, u, v, hu2, hv3, huv, hpx, hcu, hcu_le, by omega, hWh_le, hWh_ca, by omega⟩

private lemma sum_Icc_antitone_diff {f : ℕ → ℕ} (hf : ∀ u v, u ≤ v → f v ≤ f u)
    (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (k : ℕ) :
    ∑ h ∈ Finset.Icc h₀ (h₀ + k), (f (h - 1) - f h) = f (h₀ - 1) - f (h₀ + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hI : Finset.Icc h₀ (h₀ + (k + 1)) = insert (h₀ + k + 1) (Finset.Icc h₀ (h₀ + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp), ih]
    have h1 : f (h₀ + k + 1) ≤ f (h₀ + k) := hf _ _ (by omega)
    have h2 : f (h₀ + k) ≤ f (h₀ - 1) := hf _ _ (by omega)
    rw [show h₀ + k + 1 - 1 = h₀ + k by omega, show h₀ + (k + 1) = h₀ + k + 1 by omega]
    omega

lemma brA_AB_err_sum_le_of_gt_er {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    {B C J_lt : Finset ℕ} (hJ_sub : J_lt ⊆ Finset.Icc 3 D)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C),
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW (shiftFam n m d S 0) h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hgt_t : ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card < b_top.length) :
    let F := shiftFam n m d S 0
    let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    ∑ h ∈ J_lt \ C, (layerW F h - (Δ_er + layerW F_er h)) ≤ countGe b_top 2 - 2 := by
  intro F Ks_er Δ_er F_er
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hnd_er : Ks_er.Nodup := hnd.erase K_max
  have hcomp_er : ∀ K ∈ Ks_er, OddDegDComp G D K := fun K hK => hcomp K (List.mem_of_mem_erase hK)
  have hw_er : (Ks_er.map (fun K => K.card / 2)).sum = (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_er K hK); omega
  have hΔ_mem : Δ_er ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨Ks_er.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_er, hw_er]⟩
  have hcb2_le_t : countGe b_top 2 ≤ b_top.length := List.length_filter_le ..
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hAB := brA_Jlt_AB_err_ub (X := X) hD hn hm hS hmem haD hb2 hnd hcomp hKm hWh_A hWh_B
  let err_er : ℕ → ℕ := fun h => layerW F h - (Δ_er + layerW F_er h)
  have hA_zero : ∀ h ∈ (J_lt \ C) \ B, err_er h = 0 := fun h hh => by
    rcases Finset.mem_sdiff.mp hh with ⟨hhJC, hhB⟩
    rcases Finset.mem_sdiff.mp hhJC with ⟨hhJ, hhC⟩
    have hhA : h ∈ Finset.Icc 3 D \ (B ∪ C) :=
      Finset.mem_sdiff.mpr ⟨hJ_sub hhJ, fun hbc => (Finset.mem_union.mp hbc).elim hhB hhC⟩
    exact Nat.sub_eq_zero_of_le ((hAB.1 h hhA).1 hgt_t)
  set JB := (J_lt \ C) ∩ B
  have hsplit_JB : ∑ h ∈ J_lt \ C, err_er h = ∑ h ∈ JB, err_er h := by
    have hdiff : (J_lt \ C) \ JB = (J_lt \ C) \ B := by
      ext x; simp only [JB, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hz : ∑ h ∈ (J_lt \ C) \ JB, err_er h = 0 := by
      rw [hdiff]; exact Finset.sum_eq_zero hA_zero
    have hadd := Finset.sum_sdiff (Finset.inter_subset_left : JB ⊆ J_lt \ C) (f := err_er)
    rw [← hadd, hz, zero_add]
  rw [hsplit_JB]
  set B_pos := JB.filter (fun h => 0 < err_er h)
  have hsum_pos : ∑ h ∈ JB, err_er h = ∑ h ∈ B_pos, err_er h := by
    rw [← Finset.sum_filter_ne_zero]; congr 1; ext h
    simp only [B_pos, Finset.mem_filter, Nat.pos_iff_ne_zero]
  rw [hsum_pos]
  by_cases hne : B_pos.Nonempty
  · set h₀ := B_pos.min' hne
    have hh₀_mem : h₀ ∈ B_pos := Finset.min'_mem B_pos hne
    have hBpos_sub : B_pos ⊆ Finset.Icc h₀ D := fun h hh => by
      have hhJB := (Finset.mem_filter.mp hh).1
      have hhJ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hhJB).1).1
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le B_pos h hh, (Finset.mem_Icc.mp (hJ_sub hhJ)).2⟩
    have hh₀_I3 : h₀ ∈ Finset.Icc 3 D :=
      hJ_sub (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hh₀_mem).1).1).1
    have hh₀_B : h₀ ∈ B := (Finset.mem_inter.mp (Finset.mem_filter.mp hh₀_mem).1).2
    have hcah0_le : countGe a_top (h₀ - 1) ≤ Δ_er := by
      by_contra hgt; push Not at hgt
      have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_er
        (fun K hK => (hcomp_er K hK).hodd) hΔ_mem (h := h₀) (u := h₀ - 1) (v := 2)
        (by have := (Finset.mem_Icc.mp hh₀_I3).1; omega)
        (by have := (Finset.mem_Icc.mp hh₀_I3).1; omega) hgt (by dsimp only [Δ_er]; omega)
      have hWh0 := hWh_B h₀ hh₀_B
      have hpos0 := (Finset.mem_filter.mp hh₀_mem).2
      dsimp only [err_er, F, Ks_er, Δ_er, F_er] at hpos0 hd hWh0; omega
    have hper : ∀ h ∈ B_pos,
        err_er h + (b_top.length - countGe b_top 2) ≤ countGe a_top (h - 1) - countGe a_top h := fun h hh => by
      have hhJB := (Finset.mem_filter.mp hh).1
      have hhpos := (Finset.mem_filter.mp hh).2
      have hhB : h ∈ B := (Finset.mem_inter.mp hhJB).2
      have hhI3 : h ∈ Finset.Icc 3 D := hJ_sub (Finset.mem_sdiff.mp (Finset.mem_inter.mp hhJB).1).1
      have hub := (hAB.2 h (Finset.mem_inter.mpr ⟨hhB, hhI3⟩)).2 hgt_t
      have hcah_pos : 1 ≤ countGe a_top h :=
        le_trans hcaD_pos (ns_countGe_antitone a_top (Finset.mem_Icc.mp hhI3).2)
      change err_er h ≤ (countGe a_top (h - 1) + countGe b_top 2 - 1) - (countGe a_top h + b_top.length - 1) at hub
      omega
    have hsum1 := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
    have htele : ∑ h ∈ B_pos, (countGe a_top (h - 1) - countGe a_top h) ≤
        countGe a_top (h₀ - 1) - countGe a_top D := by
      have h1 := Finset.sum_le_sum_of_subset (f := fun h => countGe a_top (h - 1) - countGe a_top h) hBpos_sub
      have hh₀_le_D := (Finset.mem_Icc.mp hh₀_I3).2
      have h2 := sum_Icc_antitone_diff (fun u v huv => ns_countGe_antitone a_top huv)
        h₀ (by have := (Finset.mem_Icc.mp hh₀_I3).1; omega) (D - h₀)
      rw [show h₀ + (D - h₀) = D by omega] at h2
      exact le_trans h1 (le_of_eq h2)
    have hcard_pos : 1 ≤ B_pos.card := Finset.card_pos.mpr hne
    have hmul_ge : b_top.length - countGe b_top 2 ≤ B_pos.card * (b_top.length - countGe b_top 2) :=
      Nat.le_mul_of_pos_left _ hcard_pos
    dsimp only [Ks_er, Δ_er] at hgt_t hcah0_le ⊢
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; omega

lemma brA_e_er_lb {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) :
    let Ks_er := Ks.erase K_max
    let e_er := (Ks_er.map (fun K => (D - bdryDef G D K) / 2)).sum
    D * (W - 1) ≤ 2 * e_er ∧
    e_er ≤ (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
  intro Ks_er e_er
  have hperm := ((List.perm_cons_erase hKm).map (fun K => (D - bdryDef G D K) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hperm
  have he_max : 2 * ((D - bdryDef G D K_max) / 2) ≤ D := by omega
  have hDW : D * (W - 1) + D = D * W := by zify [show 1 ≤ W by omega]; ring
  constructor
  · dsimp only [e_er, Ks_er] at *; omega
  · exact List.sum_le_sum fun K hK => by
      have hKc := hcomp K (List.mem_of_mem_erase hK)
      have := oddDegDComp_two_mul_w_ge_D hKc
      have := oddDegDComp_card_eq hKc
      omega

end Erdos561
