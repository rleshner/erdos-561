module

public import Erdos561.Gap3.Core.Gap3CaseII

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Step 3 (`F_low_all`): combines `greedy_peel_downwards` on `H`, `targetLFam_shiftFam_full_shift`,
and `hIH` to obtain `(∑ h ∈ Icc 1 (h_min - 1), layerW F h) + S ≤ (h_min - 1) * Δ + e(H)`. -/
lemma peel_low_layers_bound {N D h_min : ℕ} (hD : 4 ≤ D) (hmin3 : 3 ≤ h_min) (_hmin_le : h_min ≤ D - 1)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} (hΔ_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    {Us : ℕ → Finset (Fin N)}
    (hUe : (h_min - 1) * (Us h_min).card + (∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us h_min)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard) :
    (∑ h ∈ Finset.Icc 1 (h_min - 1), layerW (shiftFam n m d S 0) h) +
      (∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card) ≤
      (h_min - 1) * ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set S' := finsetAdd S (achievableSet Ks X)
  set F' := shiftFam n m (d + Δ) S' 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set U := Us h_min
  set F_low := shiftFam n m ((d + Δ) + U.card) (finsetAdd S' (Finset.range (U.card + 1))) 0
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  have hS' : ∀ z ∈ S', z ≤ d + Δ := by
    intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hx' := hS x hx
    have hy' := achievableSet_le_delta hnd hy
    omega
  have hH_arr : ArrowsFam H F' := by
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
    rwa [hw_eq] at h1
  have hFlow_arr : ArrowsFam (deleteVertsEdges H U) F_low := by
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS' hH_arr [] List.nodup_nil List.Pairwise.nil U
    have hach0 : achievableSet ([] : List (Finset (Fin N))) U = Finset.range (U.card + 1) := by
      ext z; simp only [mem_achievableSet_iff, List.toFinset_nil, Finset.subset_empty,
        exists_eq_left, Finset.sum_empty, zero_add, Finset.mem_range]
      exact ⟨fun ⟨r, hr, h⟩ => by omega, fun hz => ⟨z, by omega, rfl⟩⟩
    simpa only [delIntEdgesList, List.map_nil, List.sum_nil, zero_add, hach0] using h1
  have hS_low : ∀ z ∈ finsetAdd S' (Finset.range (U.card + 1)), z ≤ (d + Δ) + U.card := by
    intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, y, hy, rfl⟩
    have := hS' x hx; have := Finset.mem_range.mp hy; omega
  have hFlow_eq : targetLFam F_low = ∑ h ∈ Finset.Icc 1 (ellFam F' 2), (layerW F' h - U.card) :=
    targetLFam_shiftFam_full_shift hn hm (d + Δ) 0 hS' U.card
  have hFlow_le_F' : targetLFam F_low ≤ targetLFam F' := by
    rw [hFlow_eq, targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm (d + Δ) S' 0)]
    exact Finset.sum_le_sum (fun _ _ => Nat.sub_le ..)
  have hF'_lt_F : targetLFam F' < targetLFam F :=
    targetLFam_shiftFam_extract_lt (by omega) hn hm hS hell hnd hcomp hΔ_pos
  have hFlow_IH : targetLFam F_low ≤ (deleteVertsEdges H U).edgeSet.ncard :=
    hIH le_rfl hn hm hS_low hFlow_arr (lt_of_le_of_lt hFlow_le_F' hF'_lt_F)
  have hsum_sub_le : ∑ h ∈ Finset.Icc 1 (h_min - 1), (layerW F' h - U.card) ≤ targetLFam F_low := by
    rw [hFlow_eq]
    by_cases hle : h_min - 1 ≤ ellFam F' 2
    · exact Finset.sum_le_sum_of_subset (fun h hh =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hle⟩)
    · push Not at hle
      have hsplit : Finset.Icc 1 (h_min - 1) =
          Finset.Icc 1 (ellFam F' 2) ∪ Finset.Icc (ellFam F' 2 + 1) (h_min - 1) := by
        ext h; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj_s : Disjoint (Finset.Icc 1 (ellFam F' 2)) (Finset.Icc (ellFam F' 2 + 1) (h_min - 1)) :=
        Finset.disjoint_left.mpr (fun h h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)
      rw [hsplit, Finset.sum_union hdisj_s]
      have hzero : ∑ h ∈ Finset.Icc (ellFam F' 2 + 1) (h_min - 1), (layerW F' h - U.card) = 0 := by
        refine Finset.sum_eq_zero (fun h hh => ?_)
        have hhgt : ellFam F' 2 < h := (Finset.mem_Icc.mp hh).1
        have hW0 : layerW F' h = 0 := by
          unfold layerW
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r hr; have hr2 := (Finset.mem_Icc.mp hr).1
          have hanti : ellFam F' r ≤ ellFam F' 2 :=
            ellFam_antitone (isValidFam_shiftFam hn hm (d + Δ) S' 0) le_rfl hr2
          omega
        omega
      rw [hzero, add_zero]
  have hlo_sum : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h ≤
      (h_min - 1) * Δ + (h_min - 1) * U.card + ∑ h ∈ Finset.Icc 1 (h_min - 1), (layerW F' h - U.card) := by
    have h1 : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h ≤
        ∑ h ∈ Finset.Icc 1 (h_min - 1), (Δ + U.card + (layerW F' h - U.card)) :=
      Finset.sum_le_sum (fun h hh => by have := hlo_drop h hh; omega)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Nat.card_Icc, show h_min - 1 + 1 - 1 = h_min - 1 by omega, smul_eq_mul, smul_eq_mul] at h1
    exact h1
  linarith only [hlo_sum, hsum_sub_le, hFlow_IH, hUe]

/-- Step 2 (`hEr K_star`): whenever `W_{h_min} > Δ + (W - 1)` and `(K_star, Ks₁, Ks₂)` is a tight
gap partition at `h_min`, `hEr K_star` always fires and gives BOTH:
1. `b_top.length ≤ Δ' + W - 1`, and
2. `layerW F D ≤ Δ' + W - 1` (where `Δ' = Δ - w_star = W₁ + W₂ + X.card`). -/
lemma hEr_Kstar_bounds {N D h_min : ℕ} (hD : 4 ≤ D) (hmin3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    (hbr2A : countGe a_top (h_min - 1) + countGe b_top 2 - 1 ≤ countGe a_top h_min + b_top.length - 1)
    (hWhmin_gt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (layerW (shiftFam n m d S 0) (D + 1) - 1) < layerW (shiftFam n m d S 0) h_min)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hW1_lt : (∑ K ∈ Ks₁, K.card / 2) + X.card < countGe a_top h_min)
    (hW2_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length) :
    b_top.length ≤ (((Ks.erase K_star).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m d S 0) (D + 1) - 1 ∧
    layerW (shiftFam n m d S 0) D ≤
      (((Ks.erase K_star).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m d S 0) (D + 1) - 1 := by
  set F := shiftFam n m d S 0
  set W := layerW F (D + 1)
  set Ks_er := Ks.erase K_star
  set w_er := (Ks_er.map (fun K' => (K'.card - 1) / 2)).sum
  set Δ' := w_er + X.card
  set F_er := shiftFam n m (d + Δ') (finsetAdd S (achievableSet Ks_er X)) 0
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hnd_er : Ks_er.Nodup := hnd.erase K_star
  have hmem_er : ∀ K ∈ Ks_er, K ∈ Ks := fun K hK => List.mem_of_mem_erase hK
  have htoF_er : Ks_er.toFinset = Ks.toFinset.erase K_star := by
    ext K; simp only [List.mem_toFinset, Finset.mem_erase, Ks_er]
    exact ⟨fun h => ⟨fun hEq => (hnd.not_mem_erase) (hEq ▸ h), List.mem_of_mem_erase h⟩,
      fun ⟨hne, hm⟩ => (List.mem_erase_of_ne hne).mpr hm⟩
  have hw_er_eq : (Ks_er.map (fun K => K.card / 2)).sum = w_er := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hmem_er K hK)); omega)
  have hW1_W2 : (∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) = w_er := by
    rw [add_comm, Finset.sum_sdiff hKs₁_sub, ← htoF_er, List.sum_toFinset _ hnd_er, hw_er_eq]
  have hΔ'_le_Δ : Δ' ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card := by
    have hperm : Ks.Perm (K_star :: Ks_er) := List.perm_cons_erase hK_mem
    have hsum := (hperm.map (fun K => (K.card - 1) / 2)).sum_eq
    rw [List.map_cons, List.sum_cons] at hsum; dsimp only [Δ', w_er]; omega
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hup := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  have hcaD_le_W : countGe a_top D ≤ W := le_trans (Nat.le_sub_of_add_le (by linarith only [hcb2_pos])) hup.2.2.2
  have hcb2_le_W : countGe b_top 2 ≤ W := le_trans (Nat.le_sub_of_add_le (by linarith only [hcaD_pos])) hup.2.2.2
  have hW_pos : 1 ≤ W := le_trans hcaD_pos hcaD_le_W
  have hW_le_ecer : W ≤ (Ks_er.map (fun K' => (D - bdryDef G D K') / 2)).sum := by
    by_cases hW1 : W = 1
    · have hlen_er : 1 ≤ Ks_er.length := by rw [List.length_erase_of_mem hK_mem]; omega
      cases hL : Ks_er with
      | nil => simp [hL] at hlen_er
      | cons K' rest =>
        have hK' : K' ∈ Ks := hmem_er K' (by simp [hL])
        have hb' := (hcomp K' hK').hb_le
        simp only [List.map_cons, List.sum_cons]; omega
    · have hperm : Ks.Perm (K_star :: Ks_er) := List.perm_cons_erase hK_mem
      have hsum := (hperm.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
      rw [List.map_cons, List.sum_cons] at hsum
      have h4 : 4 * (W - 1) ≤ D * (W - 1) := Nat.mul_le_mul_right _ hD
      have hsplit : D * W = D * (W - 1) + D := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hW_pos]
      omega
  obtain ⟨h', hh'I, hh'_lt⟩ := hEr K_star hK_mem hW_le_ecer
  change Δ' + layerW F_er h' < layerW F h' at hh'_lt
  have hh'I' := Finset.mem_Icc.mp hh'I
  have hW1_A : (∑ K ∈ Ks₁, K.card / 2) ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨Ks₁, by rwa [htoF_er], 0, Nat.zero_le _, by simp⟩
  have h0_A : 0 ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
  have hΔ'_A : Δ' ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨Ks_er.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_er, hw_er_eq]⟩
  have hdrop_er : ∀ {u v y : ℕ}, 1 ≤ u → 1 ≤ v → h' + 1 ≤ u + v → y ∈ achievableSet Ks_er X →
      y < countGe a_top u → Δ' - y < countGe b_top v →
      countGe a_top u + countGe b_top v - 1 ≤ Δ' + layerW F_er h' := fun _ _ huv hyA hya hyb =>
    layerW_drop_of_achievable_k0 hn hm hS hmem hnd_er
      (fun K hK => (hcomp K (hmem_er K hK)).hodd) hyA (h := h') (u := _) (v := _) hh'I'.1 huv hya hyb
  have hcg_anti : ∀ {l : List ℕ} {x y : ℕ}, x ≤ y → countGe l y ≤ countGe l x := fun hle => by
    rw [countGe_eq_card_fin, countGe_eq_card_fin]
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_trans hle (Finset.mem_filter.mp hi).2⟩)
  have hcg_one : ∀ {l : List ℕ}, IsValidSeq l → countGe l 1 = l.length := fun {l} hl => by
    rw [countGe_eq_card_fin]
    have hEq : (Finset.univ : Finset (Fin l.length)).filter (fun i => 1 ≤ l[i]) = Finset.univ :=
      Finset.filter_true_of_mem (fun i _ => isValidSeq_pos hl i)
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  have hcg_le_len : ∀ (l : List ℕ) (x : ℕ), countGe l x ≤ l.length := fun _ _ => List.length_filter_le ..
  have hh'_gt : h_min < h' := by
    by_contra hle; push Not at hle
    have hWh'_ge : layerW F h_min ≤ layerW F h' := layerW_antitone_h F hle
    have hca_h' : countGe a_top h_min ≤ countGe a_top h' := hcg_anti hle
    have hca1 : countGe a_top 1 = a_top.length := hcg_one ha_v
    have hcb1 : countGe b_top 1 = b_top.length := hcg_one hb_v
    by_cases h1 : h' = 1
    · subst h1
      have h := hdrop_er (u := 1) (v := 1) (y := ∑ K ∈ Ks₁, K.card / 2) le_rfl le_rfl (by omega) hW1_A
        (by rw [hca1]; exact lt_of_lt_of_le (by omega) (hcg_le_len a_top h_min))
        (by rw [hcb1]; dsimp only [Δ']; omega)
      rw [hca1, hcb1] at h
      have h1eq : layerW F 1 = a_top.length + b_top.length - 1 := hup.1
      omega
    · by_cases h2 : h' = 2
      · subst h2
        have hup2 : layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) := hup.2.1
        by_cases hmax : countGe a_top 2 + b_top.length - 1 ≤ a_top.length + countGe b_top 2 - 1
        · rw [max_eq_right hmax] at hup2
          by_cases hΔlt : Δ' < a_top.length
          · have h := hdrop_er (u := 1) (v := 2) (y := Δ') le_rfl (by omega) (by omega) hΔ'_A
              (by rwa [hca1]) (by omega)
            rw [hca1] at h; omega
          · omega
        · rw [max_eq_left (by omega)] at hup2
          have h := hdrop_er (u := 2) (v := 1) (y := ∑ K ∈ Ks₁, K.card / 2) (by omega) le_rfl (by omega) hW1_A
            (by omega) (by rw [hcb1]; dsimp only [Δ']; omega)
          rw [hcb1] at h; omega
      · have h3 : h' ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by omega, hh'I'.2⟩
        have hup3 : layerW F h' ≤ max (countGe a_top h' + b_top.length - 1) (countGe a_top (h' - 1) + countGe b_top 2 - 1) :=
          hno_Chit h' h3
        by_cases hmax : countGe a_top h' + b_top.length - 1 ≤ countGe a_top (h' - 1) + countGe b_top 2 - 1
        · by_cases heq : h' = h_min
          · have h := hdrop_er (u := h_min) (v := 1) (y := ∑ K ∈ Ks₁, K.card / 2) (by omega) le_rfl (by omega) hW1_A
              (by omega) (by rw [hcb1]; dsimp only [Δ']; omega)
            rw [heq] at hup3 hh'_lt h
            rw [hcb1] at h; rw [max_eq_left hbr2A] at hup3; omega
          · rw [max_eq_right hmax] at hup3
            by_cases hΔlt : Δ' < countGe a_top (h' - 1)
            · have h := hdrop_er (u := h' - 1) (v := 2) (y := Δ') (by omega) (by omega) (by omega) hΔ'_A
                hΔlt (by omega)
              omega
            · omega
        · rw [max_eq_left (by omega)] at hup3
          have h := hdrop_er (u := h') (v := 1) (y := ∑ K ∈ Ks₁, K.card / 2) (by omega) le_rfl (by omega) hW1_A
            (by omega) (by rw [hcb1]; dsimp only [Δ']; omega)
          rw [hcb1] at h; omega
  have hcb1 : countGe b_top 1 = b_top.length := hcg_one hb_v
  have hca_h'_pos : 1 ≤ countGe a_top h' := le_trans hcaD_pos (hcg_anti hh'I'.2)
  have hup_h' := hno_Chit h' (Finset.mem_Icc.mpr ⟨by omega, hh'I'.2⟩)
  by_cases hmax : countGe a_top h' + b_top.length - 1 ≤ countGe a_top (h' - 1) + countGe b_top 2 - 1
  · rw [max_eq_right hmax] at hup_h'
    have hca_le : countGe a_top (h' - 1) ≤ Δ' := by
      by_contra hgt; push Not at hgt
      have h := hdrop_er (u := h' - 1) (v := 2) (y := Δ') (by omega) (by omega) (by omega) hΔ'_A hgt (by omega)
      omega
    have hWD_le : layerW F D ≤ layerW F h' := layerW_antitone_h F hh'I'.2
    constructor <;> omega
  · rw [max_eq_left (by omega)] at hup_h'
    have hb_le : b_top.length ≤ Δ' := by
      by_contra hgt; push Not at hgt
      have h := hdrop_er (u := h') (v := 1) (y := 0) (by omega) le_rfl (by omega) h0_A
        (by omega) (by rw [hcb1]; omega)
      rw [hcb1] at h; omega
    have hca_le : countGe a_top h' ≤ ∑ K ∈ Ks₁, K.card / 2 := by
      by_contra hgt; push Not at hgt
      have h := hdrop_er (u := h') (v := 1) (y := ∑ K ∈ Ks₁, K.card / 2) (by omega) le_rfl (by omega) hW1_A
        hgt (by rw [hcb1]; dsimp only [Δ']; omega)
      rw [hcb1] at h; omega
    have hWD_le : layerW F D ≤ Δ' + W - 1 := by
      by_cases hD_eq : h' = D
      · subst hD_eq; omega
      · have hD1 : countGe a_top (D - 1) ≤ countGe a_top h' := hcg_anti (by omega)
        have hupD := hno_Chit D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have hW1_le : ∑ K ∈ Ks₁, K.card / 2 ≤ Δ' := by dsimp only [Δ']; omega
        rcases le_total (countGe a_top D + b_top.length - 1) (countGe a_top (D - 1) + countGe b_top 2 - 1) with hle | hle
        · rw [max_eq_right hle] at hupD; omega
        · rw [max_eq_left hle] at hupD; omega
    exact ⟨by omega, hWD_le⟩

end Erdos561
