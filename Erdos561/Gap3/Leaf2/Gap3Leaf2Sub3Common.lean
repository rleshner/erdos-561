module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3cd
public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3Helpers

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Shared helper: `K_star.card / 2 + X.card ∈ achievableSet [K_star] X`. -/
lemma sub3_delta_mem_achievable {N : ℕ} (K_star X : Finset (Fin N)) :
    K_star.card / 2 + X.card ∈ achievableSet [K_star] X := by
  unfold achievableSet
  refine Finset.mem_biUnion.mpr ⟨K_star.card / 2, ?_,
    Finset.mem_image.mpr ⟨X.card, Finset.mem_range.mpr (by omega), rfl⟩⟩
  exact Finset.mem_image.mpr ⟨{K_star}, Finset.mem_powerset.mpr (fun K hK => by simpa using hK), by simp⟩

/-- Shared helper: achievable split drop bound on `layerW F' h`. -/
lemma sub3_layerW_drop_of_achievable {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    {K_star X : Finset (Fin N)}
    {h u v y : ℕ} (_hh : 1 ≤ h) (hu : 1 ≤ u) (_hv : 1 ≤ v) (huv : h + 1 ≤ u + v)
    (hyA : y ∈ achievableSet [K_star] X)
    (hy_lt_a : y < countGe a u) (hy_lt_b : (K_star.card / 2 + X.card) - y < countGe b v) :
    countGe a u + countGe b v - 1 ≤ (K_star.card / 2 + X.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
        (finsetAdd S (achievableSet [K_star] X)) 0) h := by
  set Δ := K_star.card / 2 + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  rcases mem_shiftFam_iff.mp hmem with ⟨_, x, hxS, c, hc, ha_eq, hb_eq⟩
  have hcz : c = 0 := by omega
  subst hcz
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
  rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
  dsimp only at ha_eq hb_eq
  have hx_le := hS x hxS
  have hy_le : y ≤ Δ := by
    have := achievableSet_le_delta (Ks := [K_star]) (List.nodup_singleton _) (X := X) hyA
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Δ] using this
  have hca_eq : countGe a u = countGe n u - x := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x u
  have hcb_eq : countGe b v = countGe m v - (d - x) := by rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x) v
  set a' := n.drop (x + y)
  set b' := m.drop (d + Δ - (x + y))
  have hca' : countGe a' u = countGe a u - y := by
    rw [ns_countGe_drop_antitone hn.2.2 (x + y) u]; omega
  have hcb' : countGe b' v = countGe b v - (Δ - y) := by
    rw [ns_countGe_drop_antitone hm.2.2 (d + Δ - (x + y)) v]; omega
  have ha'_len : 1 ≤ a'.length := by
    have hle : countGe a' u ≤ a'.length := List.length_filter_le ..; omega
  have hb'_len : 1 ≤ b'.length := by
    have hle : countGe b' v ≤ b'.length := List.length_filter_le ..; omega
  have hmem' : (a', b') ∈ F' := by
    refine mem_shiftFam_iff.mpr ⟨⟨List.ne_nil_of_length_pos ha'_len, List.ne_nil_of_length_pos hb'_len⟩,
      x + y, (mem_finsetAdd_iff ..).mpr ⟨x, hxS, y, hyA, rfl⟩, 0, le_rfl, ?_, ?_⟩
    · exact (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm
    · rw [Nat.sub_zero]
      exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm
  have ha'_val : IsValidSeq a' := (isValidFam_shiftFam hn hm (d + Δ) _ 0 _ hmem').1
  have hb'_val : IsValidSeq b' := (isValidFam_shiftFam hn hm (d + Δ) _ 0 _ hmem').2
  have hlen' : a'.length + b'.length - 1 ≤ lenFam F' :=
    Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hmem'
  have hsub : Finset.Icc 2 (countGe a' u + countGe b' v) ⊆
      (Finset.Icc 2 (lenFam F' + 1)).filter (fun k => h ≤ ellFam F' k) := by
    intro k hk; simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
    have hca'_le : countGe a' u ≤ a'.length := List.length_filter_le ..
    have hcb'_le : countGe b' v ≤ b'.length := List.length_filter_le ..
    refine ⟨⟨hk.1, by omega⟩, ?_⟩
    let iv := min (k - 2) (countGe a' u - 1)
    let jv := k - 2 - iv
    have hiv : iv < a'.length := by omega
    have hjv : jv < b'.length := by omega
    have hau : u ≤ a'[iv]'hiv := (getElem_ge_iff_lt_countGe ha'_val.2.2 hiv u).mpr (by omega)
    have hbv : v ≤ b'[jv]'hjv := (getElem_ge_iff_lt_countGe hb'_val.2.2 hjv v).mpr (by omega)
    have hpk : ((⟨iv, hiv⟩ : Fin a'.length), (⟨jv, hjv⟩ : Fin b'.length)) ∈
        (Finset.univ : Finset (Fin a'.length × Fin b'.length)).filter
          (fun q => q.1.val + 1 + (q.2.val + 1) = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    have hs1 := Finset.le_sup (f := fun q : Fin a'.length × Fin b'.length => a'[q.1] + b'[q.2] - 1) hpk
    have hs2 := Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 k) hmem'
    change a'[iv]'hiv + b'[jv]'hjv - 1 ≤ ellPair a' b' k at hs1
    change ellPair a' b' k ≤ ellFam F' k at hs2
    omega
  have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
  change countGe a' u + countGe b' v + 1 - 2 ≤ layerW F' h at hc
  omega

/-- Shared helper: 3-way classification of `layerW F h` for every `h ∈ Finset.Icc 3 D`. -/
lemma sub3_Wh_cases {D w : ℕ}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ x_star : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcb2 : countGe b_top 2 = 1)
    (hax_le : (n.drop x_star).length ≤ w)
    (hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ w → y ≤ x_star) :
    ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤ countGe a_top 2 ∨
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1 ∨
      layerW (shiftFam n m d S 0) h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 := by
  have hF_val : IsValidFam (shiftFam n m d S 0) := isValidFam_shiftFam hn hm d S 0
  have hb_val := (hF_val _ hmem).2
  intro h hh
  rcases shiftFam_layerW_h_cases hn hm hS hx₀S ha_eq hb_eq hb_val hb2 hcb2 (Finset.mem_Icc.mp hh).1 with h1 | h2 | h3
  · have hca_le : countGe a_top (h - 1) ≤ countGe a_top 2 :=
      ns_countGe_antitone a_top (by have := (Finset.mem_Icc.mp hh).1; omega)
    by_cases hcmp : countGe a_top h + b_top.length - 1 ≤ countGe a_top (h - 1)
    · left; exact le_trans h1 (le_trans (max_le hcmp le_rfl) hca_le)
    · right; left; exact le_trans h1 (max_le le_rfl (by omega))
  · rcases h2 with ⟨x, hxS, hlt, hmem_x', hcb_pos, hWle⟩
    have hEq := (u1_le_xstar_sum_eq hn hm hS hx_S hxS hmem_x hmem_x' hax_le hx_max' hlt hcb_pos).2.2
    right; right; omega
  · rcases h3 with ⟨x, hxS, u, v, hlt, hmem_x', hu2, hv3, _, _, _, hWle⟩
    have hant := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x hxS) hlt ha_eq hb_eq hb_val hb2 hcb2
      (isValidSeq_length_pos (hF_val _ hmem_x').1)
    have hcb_le := hant.2.1 v hv3
    have hca_x : countGe (n.drop x) u = countGe n u - x := ns_countGe_drop_antitone hn.2.2 x u
    have hca_t : countGe a_top u = countGe n u - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ u
    have hca_u2 : countGe a_top u ≤ countGe a_top 2 := ns_countGe_antitone a_top hu2
    left; omega

/-- Shared helper: `T_A`-independent `Sca = ∑_{3..D} c_a(h)` lower bounds. -/
lemma sub3_TA_sum_bounds {D w r t : ℕ} (hD : 4 ≤ D) (ht_le : t ≤ w)
    {a_top : List ℕ} {T_A : Finset ℕ} {W Us' : ℕ → ℕ}
    (hTA_sub : T_A ⊆ Finset.Icc 3 D)
    (hca_ge1 : ∀ h ∈ Finset.Icc 3 D, 1 ≤ countGe a_top h)
    (hTA_gt : ∀ h ∈ T_A, w + r + Us' h < W h)
    (hTA_ub : ∀ h ∈ T_A, W h ≤ countGe a_top h + t - 1) :
    let EA := ∑ h ∈ T_A, (W h - (w + r) - Us' h)
    let UA := ∑ h ∈ T_A, Us' h
    let Sca := ∑ h ∈ Finset.Icc 3 D, countGe a_top h
    (T_A = ∅ → EA = 0 ∧ UA = 0 ∧ countGe a_top 3 + (D - 2) ≤ Sca + 1) ∧
    (T_A.Nonempty → 1 ≤ EA ∧
      (3 ∈ T_A → EA + UA + (D - 2) + w + r ≤ t + Sca ∧ Us' 3 ≤ UA ∧ w + r + Us' 3 + 2 ≤ countGe a_top 3 + t) ∧
      (3 ∉ T_A → EA + UA + (D - 2) + countGe a_top 3 + w + r ≤ t + Sca + 1)) := by
  intro EA UA Sca
  constructor
  · intro hTAe
    refine ⟨by simp [EA, hTAe], by simp [UA, hTAe], ?_⟩
    have hsp3 : Finset.Icc 3 D = insert 3 (Finset.Icc 4 D) := by ext x; simp; omega
    have hsum : Sca = countGe a_top 3 + ∑ h ∈ Finset.Icc 4 D, countGe a_top h := by
      dsimp only [Sca]; rw [hsp3, Finset.sum_insert (by simp)]
    have hge : (Finset.Icc 4 D).card ≤ ∑ h ∈ Finset.Icc 4 D, countGe a_top h := by
      calc (Finset.Icc 4 D).card = ∑ _h ∈ Finset.Icc 4 D, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun h hh =>
          hca_ge1 h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))
    rw [Nat.card_Icc] at hge; omega
  · intro hne
    obtain ⟨hA0, hhA0⟩ := hne
    have hEA_pos : 1 ≤ EA := by
      have h1 := Finset.single_le_sum (f := fun h => W h - (w + r) - Us' h) (fun _ _ => Nat.zero_le _) hhA0
      have hgt := hTA_gt hA0 hhA0; omega
    have hpt_TA : ∀ h ∈ T_A, (W h - (w + r) - Us' h) + Us' h + (w + r - t) + 1 ≤ countGe a_top h := fun h hh => by
      have := hTA_gt h hh; have := hTA_ub h hh; omega
    have hsum_TA : EA + UA + T_A.card * (w + r - t + 1) ≤ ∑ h ∈ T_A, countGe a_top h := by
      have h1 := Finset.sum_le_sum hpt_TA
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
      have hmul_eq : T_A.card * (w + r - t + 1) = T_A.card * (w + r - t) + T_A.card := by rw [Nat.mul_add, mul_one]
      dsimp only [EA, UA]; omega
    have hpart_Sca : (∑ h ∈ T_A, countGe a_top h) + (∑ h ∈ Finset.Icc 3 D \ T_A, countGe a_top h) = Sca := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTA_sub]
    have hcard_Icc : (Finset.Icc 3 D).card = D - 2 := by rw [Nat.card_Icc]; omega
    have hcard_part := Finset.card_sdiff_add_card_eq_card hTA_sub
    have hTA_card_pos : 1 ≤ T_A.card := Finset.card_pos.mpr ⟨hA0, hhA0⟩
    have hmul : w + r - t + T_A.card ≤ T_A.card * (w + r - t + 1) := by
      have h1 : 1 * (w + r - t) ≤ T_A.card * (w + r - t) := Nat.mul_le_mul_right _ hTA_card_pos
      rw [Nat.mul_add, mul_one] at *; omega
    refine ⟨hEA_pos, ?_, ?_⟩
    · intro h3TA
      have hrest : (Finset.Icc 3 D \ T_A).card ≤ ∑ h ∈ Finset.Icc 3 D \ T_A, countGe a_top h := by
        calc (Finset.Icc 3 D \ T_A).card = ∑ _h ∈ Finset.Icc 3 D \ T_A, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun h hh => hca_ge1 h (Finset.mem_sdiff.mp hh).1)
      have hU_UA : Us' 3 ≤ UA := Finset.single_le_sum (f := Us') (fun _ _ => Nat.zero_le _) h3TA
      have h3_gt := hTA_gt 3 h3TA; have h3_ub := hTA_ub 3 h3TA
      exact ⟨by omega, hU_UA, by omega⟩
    · intro h3notTA
      have h3_in_sd : 3 ∈ Finset.Icc 3 D \ T_A :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h3notTA⟩
      have hadd3 := Finset.add_sum_erase (Finset.Icc 3 D \ T_A) (fun h => countGe a_top h) h3_in_sd
      have hrest : ((Finset.Icc 3 D \ T_A).erase 3).card ≤ ∑ h ∈ (Finset.Icc 3 D \ T_A).erase 3, countGe a_top h := by
        calc ((Finset.Icc 3 D \ T_A).erase 3).card = ∑ _h ∈ (Finset.Icc 3 D \ T_A).erase 3, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun h hh => hca_ge1 h (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hh)).1)
      have hcard_er := Finset.card_erase_of_mem h3_in_sd
      omega

/-- Shared helper: upper bounds on `∑_{3..D} W h` (both standard and with `W 3` separated). -/
lemma sub3_sum_3D_bounds {D Δ : ℕ} (hD : 4 ≤ D)
    {C_T T_A : Finset ℕ} {W Us' C_ub : ℕ → ℕ}
    (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hTA_sub : T_A ⊆ Finset.Icc 3 D)
    (hdisj : Disjoint C_T T_A)
    (hCT_ub : ∀ h ∈ C_T, W h ≤ C_ub h)
    (hout : ∀ h ∈ Finset.Icc 3 D, h ∉ C_T → h ∉ T_A → W h ≤ Δ + Us' h) :
    let EC := ∑ h ∈ C_T, (C_ub h - Δ - Us' h)
    let EA := ∑ h ∈ T_A, (W h - Δ - Us' h)
    (∑ h ∈ Finset.Icc 3 D, W h ≤ (D - 2) * Δ + (∑ h ∈ Finset.Icc 3 D, Us' h) + EC + EA) ∧
    (3 ∉ C_T → 3 ∉ T_A →
      ∑ h ∈ Finset.Icc 3 D, W h + Us' 3 ≤ (D - 3) * Δ + (∑ h ∈ Finset.Icc 3 D, Us' h) + W 3 + EC + EA) := by
  intro EC EA
  have hpt : ∀ h ∈ Finset.Icc 3 D,
      W h ≤ Δ + Us' h + (if h ∈ C_T then C_ub h - Δ - Us' h else 0) +
        (if h ∈ T_A then W h - Δ - Us' h else 0) := by
    intro h hh
    by_cases hC : h ∈ C_T
    · rw [if_pos hC, if_neg (Finset.disjoint_left.mp hdisj hC)]; have := hCT_ub h hC; omega
    · rw [if_neg hC]
      by_cases hA : h ∈ T_A
      · rw [if_pos hA]; omega
      · rw [if_neg hA]; have := hout h hh hC hA; omega
  constructor
  · have hs := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
    have hcard : (Finset.Icc 3 D).card = D - 2 := by rw [Nat.card_Icc]; omega
    have hS1 : ∑ h ∈ Finset.Icc 3 D, (if h ∈ C_T then C_ub h - Δ - Us' h else 0) = EC := by
      rw [← Finset.sum_filter, show (Finset.Icc 3 D).filter (fun h => h ∈ C_T) = C_T by
        ext h; simp only [Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨hCT_sub h', h'⟩⟩]
    have hS2 : ∑ h ∈ Finset.Icc 3 D, (if h ∈ T_A then W h - Δ - Us' h else 0) = EA := by
      rw [← Finset.sum_filter, show (Finset.Icc 3 D).filter (fun h => h ∈ T_A) = T_A by
        ext h; simp only [Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨hTA_sub h', h'⟩⟩]
    rw [hcard, hS1, hS2] at hs; exact hs
  · intro h3nC h3nA
    have hsp3 : Finset.Icc 3 D = insert 3 (Finset.Icc 4 D) := by ext x; simp; omega
    have hs := Finset.sum_le_sum (fun h (hh : h ∈ Finset.Icc 4 D) =>
      hpt h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
    have hcard : (Finset.Icc 4 D).card = D - 3 := by rw [Nat.card_Icc]; omega
    have hCT_sub4 : C_T ⊆ Finset.Icc 4 D := fun h hh => by
      have hm := Finset.mem_Icc.mp (hCT_sub hh)
      refine Finset.mem_Icc.mpr ⟨?_, hm.2⟩
      by_contra hlt; exact h3nC ((show h = 3 by omega) ▸ hh)
    have hTA_sub4 : T_A ⊆ Finset.Icc 4 D := fun h hh => by
      have hm := Finset.mem_Icc.mp (hTA_sub hh)
      refine Finset.mem_Icc.mpr ⟨?_, hm.2⟩
      by_contra hlt; exact h3nA ((show h = 3 by omega) ▸ hh)
    have hS1 : ∑ h ∈ Finset.Icc 4 D, (if h ∈ C_T then C_ub h - Δ - Us' h else 0) = EC := by
      rw [← Finset.sum_filter, show (Finset.Icc 4 D).filter (fun h => h ∈ C_T) = C_T by
        ext h; simp only [Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨hCT_sub4 h', h'⟩⟩]
    have hS2 : ∑ h ∈ Finset.Icc 4 D, (if h ∈ T_A then W h - Δ - Us' h else 0) = EA := by
      rw [← Finset.sum_filter, show (Finset.Icc 4 D).filter (fun h => h ∈ T_A) = T_A by
        ext h; simp only [Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨hTA_sub4 h', h'⟩⟩]
    have hUsp : ∑ h ∈ Finset.Icc 3 D, Us' h = Us' 3 + ∑ h ∈ Finset.Icc 4 D, Us' h := by
      rw [hsp3, Finset.sum_insert (by simp)]
    have hWsp : ∑ h ∈ Finset.Icc 3 D, W h = W 3 + ∑ h ∈ Finset.Icc 4 D, W h := by
      rw [hsp3, Finset.sum_insert (by simp)]
    rw [hcard, hS1, hS2] at hs; omega

/-- Shared helper: graph-parameter bounds for `H_2`, `H_out`, `b_2`, `slack`, and `a_top` dichotomy
(used when `U.card ≤ b_top.length - X.card - 1` in both Subgoal 3a and Subgoal 3b). -/
lemma sub3_graph_bounds
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {a_top b_top : List ℕ} (ha_val : IsValidSeq a_top) (hb_val : IsValidSeq b_top)
    (haD : a_top[0]'(isValidSeq_length_pos ha_val) = D) (hbt_ge2 : 2 ≤ b_top.length)
    (hG_ab : Arrows G (starForestL a_top) (starForestL b_top))
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    {K_star X U : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hH2_deg2 : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {W_Dp1 : ℕ} (hWtop : W_Dp1 ≤ (D - bdryDef G D K_star) / 2) (hW1' : W_Dp1 ≤ 1)
    (hsp_pos : K_star.card / 2 + X.card < a_top.length)
    (ht_lo : X.card < b_top.length) (hU_le_t' : U.card ≤ b_top.length - X.card - 1) :
    let w := K_star.card / 2; let r := X.card; let U_c := U.card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    let H_out := deleteVertsEdges H_2 K_star
    let e := H_2.edgeSet.ncard; let nu := matchingNum H_2; let tau1 := tauK H_2 1
    let nu_out := matchingNum H_out; let b2 := bdryEdgeCount H_2 K_star
    let bdef := bdryDef G D K_star; let Dm2 := D - 2; let slack := (D - bdef) / 2 - W_Dp1
    let sp := a_top.length - (w + r); let t := b_top.length
    let c2 := countGe a_top 2; let c3 := countGe a_top 3; let Sca := ∑ h ∈ Finset.Icc 3 D, countGe a_top h
    (tau1 ≤ nu ∧ nu + tau1 ≤ e ∧ e ≤ nu + 2 * tau1) ∧
    (nu_out ≤ nu ∧ nu ≤ nu_out + b2 ∧ nu_out + b2 ≤ e ∧ e ≤ b2 + nu_out + 2 * tau1) ∧
    (b2 ≤ bdef ∧ bdef ≤ Dm2 ∧ Dm2 ≤ 2 * slack + bdef ∧ nu_out + 2 ≤ r + sp + t) ∧
    ((c2 + Sca + sp + 2 * t ≤ w + r + 2 * U_c + e + 2 ∧
      c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U_c + 2 * e + 5 ∧
      2 * t ≤ 2 * r + 2 * U_c + e + 2 ∧ nu + t ≤ r + U_c + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
     (c2 + Sca + sp + t ≤ r + 2 * U_c + e + 1 ∧
      tau1 + t ≤ r + U_c + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1)) := by
  intro w r U_c H_2 H_out e nu tau1 nu_out b2 bdef Dm2 slack sp t c2 c3 Sca
  have hHout_e : H_out.edgeSet.ncard + b2 = e := Hout_edges_add_bdry
  have hHout_deg2 : ∀ v : Fin N, H_out.degree v ≤ 2 := fun v =>
    le_trans (degree_le_of_le (deleteVertsEdges_le H_2 K_star)) (hH2_deg2 v)
  have hHout_nu_le_e : nu_out ≤ H_out.edgeSet.ncard := by
    obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H_out
    have h1 := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
    linarith only [hMc, h1]
  have hHout_e_ub : H_out.edgeSet.ncard ≤ nu_out + 2 * tauK H_out 1 := deg_le_two_e_le_nu_add_two_tau1 hHout_deg2
  have hHout_tau : tauK H_out 1 ≤ tau1 := tauK_mono_subgraph (deleteVertsEdges_le H_2 K_star) 1
  have hbdef_Dm2 : bdef ≤ Dm2 := hK.hb_le
  have hslack : Dm2 ≤ 2 * slack + bdef := by
    have hpar := hK.hb_par
    have hdiv : 2 * ((D - bdef) / 2) = D - bdef := by
      have := Nat.div_add_mod (D - bdef) 2; linarith only [this, hpar]
    have hDm : Dm2 + 2 = D := Nat.sub_add_cancel (by linarith only [hD])
    have hDb : (D - bdef) + bdef = D := Nat.sub_add_cancel (by linarith only [hDm, hbdef_Dm2])
    have hsl : slack + W_Dp1 = (D - bdef) / 2 := Nat.sub_add_cancel hWtop
    linarith only [hdiv, hDb, hDm, hsl, hW1']
  have hsp_add : sp + w + r = a_top.length := by
    have : sp + (w + r) = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this]
  have hnuG : nu_out + 2 ≤ r + sp + t := by
    have h1 := wstar_add_matchingNum_Hout_le (G := G) (K_star := K_star) (X := X) (U := U) hnuK
    change w + nu_out ≤ matchingNum G at h1
    have h4 : (a_top.length + t - 2) + 2 = a_top.length + t := Nat.sub_add_cancel (by linarith only [hbt_ge2])
    linarith only [h1, hnu_ab, hsp_add, h4]
  have ha_top_leD : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    have h1 := isValidSeq_antitone ha_val (show (⟨0, isValidSeq_length_pos ha_val⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    change a_top[i] ≤ a_top[0]'(isValidSeq_length_pos ha_val) at h1; linarith only [h1, haD]
  have hex_ge : c2 + Sca ≤ excessSum a_top := by
    have hsum_ex := sum_countGe_eq_excessSum_add_len ha_val ha_top_leD
    have h1 : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by clear * - hD; ext x; simp; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ns_countGe_one_eq_length ha_val] at hsum_ex
    change a_top.length + (c2 + Sca) = excessSum a_top + a_top.length at hsum_ex; linarith only [hsum_ex]
  have ht_sub : (t - r - 1) + r + 1 = t := by clear * - ht_lo; omega
  have hatop_raw := leaf2_c2_inT_a_top_dichotomy (D := D) hK hnuK hH2_deg2 ha_val hb_val
    hG_ab hnu_ab hsp_pos ht_lo hU_le_t'
  refine ⟨⟨deg_le_two_tauK1_le_matchingNum hH2_deg2, matchingNum_add_tauK_one_le_edges H_2,
    deg_le_two_e_le_nu_add_two_tau1 hH2_deg2⟩,
    ⟨matchingNum_mono (deleteVertsEdges_le H_2 K_star), matchingNum_H2_le_Hout_add_bdry,
    by linarith only [hHout_nu_le_e, hHout_e], by linarith only [hHout_e, hHout_e_ub, hHout_tau]⟩,
    ⟨bdryEdgeCount_le_bdryDef_H2 hK, hbdef_Dm2, hslack, hnuG⟩, ?_⟩
  rcases hatop_raw with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
  · left
    change excessSum a_top + a_top.length + 2 * (t - r - 1) ≤ 2 * w + 2 * U_c + e at h1
    change excessSum a_top + 2 * a_top.length + 4 * (t - r - 1) ≤ 2 * w + 1 + 4 * U_c + 2 * e at h2
    change 2 * (t - r - 1) ≤ 2 * U_c + e at h3; change nu + (t - r - 1) ≤ U_c + e at h4; change c3 + Sca ≤ 2 * w + 1 at h5
    exact ⟨by linarith only [hex_ge, hsp_add, ht_sub, h1], by linarith only [hex_ge, hsp_add, ht_sub, h2],
      by linarith only [ht_sub, h3], by linarith only [ht_sub, h4], h5⟩
  · right
    change excessSum a_top + a_top.length + (t - r - 1) ≤ w + r + 2 * U_c + e at h1
    change tau1 + (t - r - 1) ≤ U_c + e at h2; change 2 * c2 + Sca ≤ 2 * w + 1 at h3
    exact ⟨by linarith only [hex_ge, hsp_add, ht_sub, h1], by linarith only [ht_sub, h2], h3⟩

end Erdos561
