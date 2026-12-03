module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiCaseACore

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

private lemma hbG_of_split (c : CaseIICtx) (htop : CaseIITopData c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    {Ks₁ : Finset (Finset (Fin c.N))} (hKs₁_sub : Ks₁ ⊆ c.Ks.toFinset.erase K_max)
    {U V : ℕ} (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) :
    let Ks₂ := (c.Ks.toFinset.erase K_max) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bdryDef c.G c.D K) / (U + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef c.G c.D K) / (V + 1)
    Q₁ ≤ ∑ K ∈ Ks₁, K.card / 2 ∧ Q₂ ≤ ∑ K ∈ Ks₂, K.card / 2 ∧
    (bdryDef c.G c.D K_max = 0 ∨
      bdryDef c.G c.D K_max ≤ 6 * (((∑ K ∈ Ks₁, K.card / 2) - Q₁) + ((∑ K ∈ Ks₂, K.card / 2) - Q₂)) + 1) := by
  intro Ks₂ Q₁ Q₂
  have hQ_le_w : ∀ K ∈ c.Ks, ∀ d : ℕ, 2 ≤ d → (K.card + bdryDef c.G c.D K) / (d + 1) ≤ K.card / 2 := by
    intro K hKm d hd
    have hKbm := c.hK_bounds hKm; have hodd := c.hodd K hKm
    have hlt := gap2Q_lt_w (w := K.card / 2) (bstar := bdryDef c.G c.D K) hKbm.2.2.1 (by omega) hd
    unfold gap2Q at hlt; rw [hodd]; omega
  have hQ₁_le : Q₁ ≤ ∑ K ∈ Ks₁, K.card / 2 := Finset.sum_le_sum (fun K hKm =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hKm))) U hU2)
  have hQ₂_le : Q₂ ≤ ∑ K ∈ Ks₂, K.card / 2 := Finset.sum_le_sum (fun K hKm =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hKm).1)) V hV2)
  refine ⟨hQ₁_le, hQ₂_le, ?_⟩
  by_cases hb0 : bdryDef c.G c.D K_max = 0
  · exact Or.inl hb0
  · right
    have hKb := c.hK_bounds hK_max
    have hKs2 : 2 ≤ c.Ks.length :=
      htop.hb_pos_Ks2 (le_trans (by omega : 1 ≤ bdryDef c.G c.D K_max) (List.le_sum_of_mem (List.mem_map_of_mem hK_max)))
    have herase_pos : 1 ≤ (c.Ks.toFinset.erase K_max).card := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hK_max), List.toFinset_card_of_nodup c.hnd]; omega
    obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (c.Ks.toFinset.erase K_max).card)
    have hK₂m : K₂ ∈ c.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
    have hodd2 := c.hodd K₂ hK₂m; have hKb2 := c.hK_bounds hK₂m
    have hwb := (w_sub_q2_of_b c.hD5 hKb.1 hKb2.2.2.2 hKb2.1).2
    by_cases hK₂1 : K₂ ∈ Ks₁
    · have he1 := Finset.add_sum_erase Ks₁ (fun K => K.card / 2) hK₂1
      have he2 := Finset.add_sum_erase Ks₁ (fun K => (K.card + bdryDef c.G c.D K) / (U + 1)) hK₂1
      have hrest := Finset.sum_le_sum (s := Ks₁.erase K₂)
        (f := fun K => (K.card + bdryDef c.G c.D K) / (U + 1)) (g := fun K => K.card / 2)
        (fun K hKm => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub (Finset.mem_of_mem_erase hKm)))) U hU2)
      have hdiv : (K₂.card + bdryDef c.G c.D K₂) / (U + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef c.G c.D K₂) / 3 := by
        rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
      dsimp only [Q₁]; omega
    · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
      have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
      have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef c.G c.D K) / (V + 1)) hK₂2
      have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
        (f := fun K => (K.card + bdryDef c.G c.D K) / (V + 1)) (g := fun K => K.card / 2)
        (fun K hKm => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hKm)).1)) V hV2)
      have hdiv : (K₂.card + bdryDef c.G c.D K₂) / (V + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef c.G c.D K₂) / 3 := by
        rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
      dsimp only [Q₂]; omega

lemma tauAB_ge_of_UV_F' (c : CaseIICtx) (hk0 : c.k = 0)
    {z U V : ℕ} (hzS' : z ∈ c.S') (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hAn : z < countGe c.n U) (hBm : c.d + c.Δ - z < countGe c.m V) :
    countGe c.n U + countGe c.m V - (c.d + c.Δ) - 1 ≤ tauAB c.H (U - 1) (V - 1) := by
  let a0 := c.n.drop z; let b0 := c.m.drop (c.d + c.Δ - z)
  have hca : countGe a0 U = countGe c.n U - z := ns_countGe_drop_antitone c.hn.2.2 z U
  have hcb : countGe b0 V = countGe c.m V - (c.d + c.Δ - z) := ns_countGe_drop_antitone c.hm.2.2 _ V
  have ha0_ne : a0 ≠ [] := fun ha => by rw [ha] at hca; rw [show countGe [] U = 0 from rfl] at hca; omega
  have hb0_ne : b0 ≠ [] := fun hb => by rw [hb] at hcb; rw [show countGe [] V = 0 from rfl] at hcb; omega
  have hmem : (a0, b0) ∈ c.F' := by
    rw [CaseIICtx.F', mem_shiftFam_iff]
    refine ⟨⟨ha0_ne, hb0_ne⟩, z, hzS', 0, Nat.zero_le _,
      (dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))).symm, ?_⟩
    rw [hk0]; exact (dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))).symm
  have hz_le : z ≤ c.d + c.Δ := c.hS' z hzS'
  have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (c.hH_arr _ hmem) hU1 hV1 (by rw [hca]; omega) (by rw [hcb]; omega)
  rw [hca, hcb] at htau; omega

/-- Two-component Red-reduced shift family `F_red2 K_max K₂` (`n₂ = exactRemQK (exactRemQK c.n w b 0) w₂ b₂ 0`):
proves `ArrowsFam c.H F_red2` and `targetLFam F_red2 < c.L_bound`. -/
theorem fred2_arrows_and_lt (c : CaseIICtx) (hk0 : c.k = 0)
    {K_max K₂ : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks) (hK₂ : K₂ ∈ c.Ks) (hne : K₂ ≠ K_max)
    (hn2_pos : 1 ≤ exactRemQKCount (exactRemQK c.n (K_max.card / 2) (bdryDef c.G c.D K_max) 0)
      (K₂.card / 2) (bdryDef c.G c.D K₂) 0 1) :
    let n₁ := exactRemQK c.n (K_max.card / 2) (bdryDef c.G c.D K_max) 0
    let n₂ := exactRemQK n₁ (K₂.card / 2) (bdryDef c.G c.D K₂) 0
    let Ks_rest2 := (c.Ks.erase K_max).erase K₂
    let Δ_rest2 := (Ks_rest2.map (fun K => K.card / 2)).sum + c.X.card
    let S_rest2 := finsetAdd c.S (achievableSet Ks_rest2 c.X)
    let F₂ := shiftFam n₂ c.m (c.d + Δ_rest2) S_rest2 0
    (∀ z ∈ S_rest2, z ≤ c.d + Δ_rest2) ∧
    Δ_rest2 + K_max.card / 2 + K₂.card / 2 = c.Δ ∧
    ArrowsFam c.H F₂ ∧ targetLFam F₂ < c.L_bound := by
  intro n₁ n₂ Ks_rest2 Δ_rest2 S_rest2 F₂
  have hnd1 : (c.Ks.erase K_max).Nodup := c.hnd.erase K_max
  have hnd2 : Ks_rest2.Nodup := hnd1.erase K₂
  have hS2_le : ∀ z ∈ S_rest2, z ≤ c.d + Δ_rest2 := fun z hz => by
    rcases (mem_finsetAdd_iff ..).mp hz with ⟨a, ha, b, hb, rfl⟩
    have := c.hS a ha; have := achievableSet_le_delta hnd2 hb; omega
  have hK₂_er : K₂ ∈ c.Ks.erase K_max := (c.hnd.mem_erase_iff).mpr ⟨hne, hK₂⟩
  have hΔ2_eq : Δ_rest2 + K_max.card / 2 + K₂.card / 2 = c.Δ := by
    have h1 := c.Δ_eq_Δ_rest_add hK_max
    have hperm2 := List.perm_cons_erase hK₂_er
    have hsum2 : ((c.Ks.erase K_max).map (fun K => K.card / 2)).sum =
        K₂.card / 2 + (Ks_rest2.map (fun K => K.card / 2)).sum := by
      rw [(hperm2.map _).sum_eq, List.map_cons, List.sum_cons]
    dsimp only [Δ_rest2, CaseIICtx.Δ_rest] at h1 ⊢; omega
  have hn1_pos : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) 0 1 := by
    have h1 := exactRemQKCount_le_countGe n₁ (K₂.card / 2) (bdryDef c.G c.D K₂) 0 1
    dsimp only [n₁] at h1
    rw [countGe_exactRemQK c.n _ _ 0 le_rfl] at h1; omega
  have hn1_val : IsValidSeq n₁ := isValidSeq_exactRemQK c.n _ _ 0 hn1_pos
  have hn2_val : IsValidSeq n₂ := isValidSeq_exactRemQK n₁ _ _ 0 hn2_pos
  set G₁ := delIntEdgesList c.G [K_max]
  have hb1 : ∑ x ∈ K_max, G₁.degree x ≤ bdryDef c.G c.D K_max :=
    sum_degree_delIntEdgesList_le_bdryDef (List.mem_singleton_self K_max) (c.hcomp K_max hK_max)
  have hG1_arr0 := arrowsFam_exactRemQK_shiftFam_red c.hn c.hm c.hS (k := 0) (by rw [← hk0]; exact c.hG)
    [K_max] (List.nodup_singleton K_max) (List.mem_singleton_self K_max) ∅ (c.hodd K_max hK_max) hb1
  have hG1_eq : deleteVertsEdges (delIntEdgesList c.G [K_max]) ∅ = G₁ := by
    ext p q; simp [G₁, deleteVertsEdges]
  have hS_er0 : finsetAdd c.S (achievableSet ([K_max].erase K_max) (∅ : Finset (Fin c.N))) = c.S := by
    ext x; simp only [List.erase_cons_head, mem_finsetAdd_iff, mem_achievableSet_iff, Finset.card_empty]
    constructor
    · rintro ⟨a, ha, _, ⟨Ks', hKs', r', hr', rfl⟩, rfl⟩
      have hKe : Ks' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun K hK => by simpa using hKs' hK)
      have hr0 : r' = 0 := Nat.eq_zero_of_le_zero hr'
      subst hKe; subst hr0; simpa using ha
    · intro hx; exact ⟨x, hx, 0, ⟨∅, Finset.empty_subset _, 0, le_rfl, by simp⟩, by simp⟩
  have hG1_arr : ArrowsFam G₁ (shiftFam n₁ c.m c.d c.S 0) := by
    dsimp only at hG1_arr0
    rw [hG1_eq, hS_er0] at hG1_arr0
    simpa only [List.erase_cons_head, List.map_nil, List.sum_nil, Finset.card_empty, add_zero] using hG1_arr0
  have hdel_eq : delIntEdgesList G₁ (c.Ks.erase K_max) = delIntEdgesList c.G c.Ks := by
    ext p q
    simp only [G₁, delIntEdgesList_adj_iff, List.mem_singleton]
    constructor
    · rintro ⟨⟨hG, hnot1⟩, hnot2⟩
      refine ⟨hG, fun K hKm => ?_⟩
      by_cases hKeq : K = K_max
      · subst hKeq; exact hnot1 K rfl
      · exact hnot2 K ((c.hnd.mem_erase_iff).mpr ⟨hKeq, hKm⟩)
    · rintro ⟨hG, hnot⟩
      exact ⟨⟨hG, fun K hKeq => hKeq ▸ hnot K_max hK_max⟩, fun K hKm => hnot K (List.mem_of_mem_erase hKm)⟩
  have hb2 : ∑ x ∈ K₂, (delIntEdgesList G₁ (c.Ks.erase K_max)).degree x ≤ bdryDef c.G c.D K₂ := by
    rw [hdel_eq]; exact sum_degree_delIntEdgesList_le_bdryDef hK₂ (c.hcomp K₂ hK₂)
  have hH_arr0 := arrowsFam_exactRemQK_shiftFam_red hn1_val c.hm c.hS hG1_arr
    (c.Ks.erase K_max) hnd1 hK₂_er c.X (c.hodd K₂ hK₂) hb2
  have hH_arr : ArrowsFam c.H F₂ := by
    dsimp only at hH_arr0; rw [hdel_eq] at hH_arr0; exact hH_arr0
  have hle_W : ∀ h, 1 ≤ h → layerW F₂ h ≤ layerW c.F h := by
    intro h hh1
    by_cases h0 : layerW F₂ h = 0
    · omega
    obtain ⟨z, hzS, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
      layerW_shiftFam_achieved_UV hn2_val c.hm hS2_le hh1 (by change 1 ≤ layerW F₂ h; omega)
    rcases (mem_finsetAdd_iff ..).mp hzS with ⟨x, hxS, b_sh, hb_sh, rfl⟩
    have hx_le := c.hS x hxS
    have hb_le := achievableSet_le_delta hnd2 hb_sh
    have hcn2 : countGe n₂ U ≤ countGe c.n U := by
      rw [countGe_exactRemQK n₁ _ _ 0 hU1]
      refine le_trans (exactRemQKCount_le_countGe n₁ _ _ 0 U) ?_
      rw [countGe_exactRemQK c.n _ _ 0 hU1]
      exact exactRemQKCount_le_countGe c.n _ _ 0 U
    have hgeF := layerW_shiftFam_ge_of_UV c.hn c.hm c.hS hxS hh1 hU1 hV1 (by omega : U + V = h + c.k + 1)
      (by omega) (by omega)
    change layerW F₂ h = _ at hEq
    change _ ≤ layerW c.F h at hgeF; omega
  have hlt : targetLFam F₂ < c.L_bound :=
    c.hFsub_lt F₂ (isValidFam_shiftFam hn2_val c.hm (c.d + Δ_rest2) S_rest2 0) hle_W hH_arr
  exact ⟨hS2_le, hΔ2_eq, hH_arr, hlt⟩

lemma le_headD_of_countGe_pos {s : List ℕ} (hs : IsValidSeq s) {u : ℕ} (h : 0 < countGe s u) :
    u ≤ s.headD 0 := by
  by_contra hgt; push Not at hgt
  cases hs_eq : s with
  | nil => exact hs.1 hs_eq
  | cons x xs =>
    rw [hs_eq, List.headD_cons] at hgt
    have h0 : countGe (x :: xs) u = 0 := by
      unfold countGe
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro y hy
      simp only [decide_eq_true_eq]
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · have hle : y ≤ x := by
          have ha := hs.2.2; rw [hs_eq, List.pairwise_cons] at ha; exact ha.1 y hy'
        omega
    rw [hs_eq] at h; omega

set_option maxHeartbeats 350000 in
/-- Blue-side multi-component pack surplus for any `(z₀, U, V)` with `z₀ ∈ c.S_rest K_max`, `2 ≤ U, 2 ≤ V`. -/
theorem s_rest_blue_pack_surp (c : CaseIICtx) (htop : CaseIITopData c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    {s U V z₀ : ℕ} (hz0_mem : z₀ ∈ c.S_rest K_max)
    (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (hUV0 : U + V = s + 1)
    (hAn : z₀ < countGe c.n U) (hBm : c.d + c.Δ - z₀ < countGe c.m V)
    (hE_le : layerW c.F s - c.Δ ≤ countGe c.n U + countGe c.m V - (c.d + c.Δ) - 1) :
    let w := K_max.card / 2
    let b := bdryDef c.G c.D K_max
    ∃ G : ℕ, (b = 0 ∨ b ≤ 6 * G + 1) ∧
      layerW c.F s + (w + G - gap2Q w b V) ≤ c.Δ + tauAB c.H (U - 1) (V - 1) ∧
      1 ≤ exactRemQKCount c.m w b 0 1 ∧
      layerW c.F s + (w - gap2Q w b V) ≤ c.Δ + layerW (c.F_blue K_max) s := by
  intro w b
  have hk0 : c.k = 0 := htop.hk0
  have hKb := c.hK_bounds hK_max
  have hKcard := c.hodd K_max hK_max
  have hΔ_add := c.Δ_eq_Δ_rest_add hK_max
  have hz0_le : z₀ ≤ c.d + c.Δ_rest K_max := c.hS_rest K_max z₀ hz0_mem
  have hz_le : z₀ ≤ c.d + c.Δ := by omega
  have hsum_all : ∑ K ∈ c.Ks.toFinset, K.card / 2 = (c.Ks.map (fun K => K.card / 2)).sum := List.sum_toFinset _ c.hnd
  have hΔ_def0 : c.Δ = (c.Ks.map (fun K => K.card / 2)).sum + c.X.card := rfl
  rcases (mem_finsetAdd_iff ..).mp hz0_mem with ⟨x', hx'S, w', hw'A, hz0_eq⟩
  rcases (mem_achievableSet_iff ..).mp hw'A with ⟨Ks₁', hKs₁'_er, r', hr'X, rfl⟩
  have hKs₁_sub : Ks₁' ⊆ c.Ks.toFinset.erase K_max := fun K hK => by
    have hm := List.mem_toFinset.mp (hKs₁'_er hK)
    have ⟨hne, hKm⟩ := (c.hnd.mem_erase_iff).mp hm
    exact Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hKm⟩
  have hx'd := c.hS x' hx'S
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq hr'X
  set Ks₂ := (c.Ks.toFinset.erase K_max) \ Ks₁'
  have hW₂_eq : (∑ K ∈ Ks₂, K.card / 2) + w + (∑ K ∈ Ks₁', K.card / 2) = (c.Ks.map (fun K => K.card / 2)).sum := by
    have h1 := Finset.sum_sdiff (f := fun K : Finset (Fin c.N) => K.card / 2) hKs₁_sub
    have h2 := Finset.add_sum_erase c.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_max)
    dsimp only [Ks₂, w]; omega
  set X_B := c.X \ X_R
  have hXB_card : X_B.card = c.X.card - r' := by rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
  set G₁ := deleteVertsEdges c.G X_R
  let a0 := c.n.drop x'; let b0 := c.m.drop (c.d - x')
  have hca0 : countGe a0 U = countGe c.n U - x' := ns_countGe_drop_antitone c.hn.2.2 x' U
  have hcb0 : countGe b0 V = countGe c.m V - (c.d - x') := ns_countGe_drop_antitone c.hm.2.2 (c.d - x') V
  have ha0_ne : a0 ≠ [] := fun ha => by rw [ha] at hca0; rw [show countGe [] U = 0 from rfl] at hca0; omega
  have hb0_ne : b0 ≠ [] := fun hb => by rw [hb] at hcb0; rw [show countGe [] V = 0 from rfl] at hcb0; omega
  have hmemF : (a0, b0) ∈ c.F := by
    rw [CaseIICtx.F, mem_shiftFam_iff]
    refine ⟨⟨ha0_ne, hb0_ne⟩, x', hx'S, 0, Nat.zero_le _,
      (dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))).symm, ?_⟩
    rw [hk0]; exact (dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))).symm
  have ha0_val := (c.hF_val _ hmemF).1; have hb0_val := (c.hF_val _ hmemF).2
  have hr'_lt : r' < a0.length := by
    have : countGe a0 U ≤ a0.length := by rw [← ns_countGe_one_eq_length ha0_val]; exact countGe_antitone_val a0 (by omega)
    omega
  have hG1_arr : Arrows G₁ (starForestL (a0.drop r')) (starForestL b0) := by
    have h := arrows_symm (arrows_deleteVertsEdges_right hb0_val ha0_val (arrows_symm (c.hG _ hmemF)) X_R (by rw [hXR_card]; exact hr'_lt))
    rwa [hXR_card] at h
  have ha1_val : IsValidSeq (a0.drop r') := isValidSeq_drop ha0_val r' hr'_lt
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ c.Ks) X_B = c.H := by
    ext p q
    simp only [CaseIICtx.H, G₁, X_B, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hG, hpR, hqR⟩, hnotK⟩, hpB, hqB⟩
      exact ⟨⟨hG, hnotK⟩, fun hpX => hpB ⟨hpX, hpR⟩, fun hqX => hqB ⟨hqX, hqR⟩⟩
    · rintro ⟨⟨hG, hnotK⟩, hpX, hqX⟩
      exact ⟨⟨⟨hG, fun h => hpX (hXR_sub h), fun h => hqX (hXR_sub h)⟩, hnotK⟩, fun h => hpX h.1, fun h => hqX h.1⟩
  have hbf1 : ∀ K ∈ c.Ks, ∑ x ∈ K, (delIntEdgesList G₁ c.Ks).degree x ≤ bdryDef c.G c.D K := by
    intro K hKm
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (sum_degree_delIntEdgesList_le_bdryDef hKm (c.hcomp K hKm))
    rw [← (delIntEdgesList G₁ c.Ks).card_neighborFinset_eq_degree, ← (delIntEdgesList c.G c.Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun x' hx' => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hx' ⊢
    exact ⟨(deleteVertsEdges_le c.G X_R) hx'.1, hx'.2⟩
  obtain ⟨hQ₁_le, hQ₂_le, hbG⟩ := hbG_of_split c htop hK_max hKs₁_sub hU2 hV2
  let Q₁ := ∑ K ∈ Ks₁', (K.card + bdryDef c.G c.D K) / (U + 1)
  let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef c.G c.D K) / (V + 1)
  set G := ((∑ K ∈ Ks₁', K.card / 2) - Q₁) + ((∑ K ∈ Ks₂, K.card / 2) - Q₂)
  have hca1 : countGe (a0.drop r') U = (countGe c.n U - z₀) + (∑ K ∈ Ks₁', K.card / 2) := by
    rw [ns_countGe_drop_antitone ha0_val.2.2, hca0]; omega
  have hcb1 : countGe (b0.drop X_B.card) V = (countGe c.m V - (c.d + c.Δ - z₀)) + (∑ K ∈ Ks₂, K.card / 2) + w := by
    rw [ns_countGe_drop_antitone hb0_val.2.2, hcb0]; omega
  have hcap_le : starPackCapGe (b0.drop X_B.card) V (K_max.card - 0 + (noTrigBCap (bdryDef c.G c.D K_max) U V - 0)) ≤ gap2Q w b V := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard]
    refine le_trans (starPackCapGe_le_div _ V _) ?_
    unfold gap2Q
    have hbc : noTrigBCap (bdryDef c.G c.D K_max) U V ≤ b := by unfold noTrigBCap; dsimp only [b]; split_ifs <;> omega
    exact Nat.div_le_div_right (by omega)
  have hq_lt := gap2Q_lt_w (w := w) (bstar := b) hKb.2.2.1 (by dsimp only [w, b]; omega) hV2
  have hobs := lemma43_multi_smart_symm (u := U) (v := V) (t := 0) ha1_val hb0_val hG1_arr c.hdisj hK_max hKs₁_sub
    (X := X_B) hbf1 (by omega) hV2 (Nat.zero_le _)
    (by change starPackCapGe (b0.drop X_B.card) V _ + Q₂ < countGe (b0.drop X_B.card) V; rw [hcb1]; dsimp only [Q₂, Ks₂] at hQ₂_le ⊢; omega)
    (by change Q₁ + 0 < countGe (a0.drop r') U; rw [hca1]; dsimp only [Q₁] at hQ₁_le ⊢; omega)
  dsimp only at hobs; rw [hH_eq] at hobs
  change countGe (a0.drop r') U + countGe (b0.drop X_B.card) V ≤
    starPackCapGe (b0.drop X_B.card) V _ + Q₁ + Q₂ + 0 + 1 + tauAB c.H (U - 1) (V - 1) at hobs
  rw [hca1, hcb1] at hobs
  have hobs_surp : layerW c.F s + (w + G - gap2Q w b V) ≤ c.Δ + tauAB c.H (U - 1) (V - 1) := by
    have hG_eq : G + Q₁ + Q₂ = (∑ K ∈ Ks₁', K.card / 2) + (∑ K ∈ Ks₂, K.card / 2) := by
      dsimp only [G, Q₁, Q₂, Ks₂] at hQ₁_le hQ₂_le ⊢; omega
    clear hbf1 hH_eq hG1_arr hmemF hbG hQ₁_le hQ₂_le hW₂_eq hz0_mem hca1 hcb1 ha0_ne hb0_ne hXR_sub
    omega
  have hV_hd : V ≤ c.m.headD 0 := le_headD_of_countGe_pos c.hm (by omega)
  have hrem_ge := exactRemQKCount_ge_sub c.m w b 0 (v := V) le_rfl hV_hd
  simp only [Nat.sub_zero] at hrem_ge
  rw [if_neg (by omega), Nat.min_eq_right (le_of_lt hq_lt)] at hrem_ge
  have hmt_pos : 1 ≤ exactRemQKCount c.m w b 0 1 := by
    have hanti := exactRemQKCount_antitone c.m w b 0 (by linarith only [hV2] : 1 ≤ V)
    clear hbf1 hH_eq hG1_arr hmemF hbG hQ₁_le hQ₂_le hW₂_eq hz0_mem hca1 hcb1 hobs hobs_surp hcap_le ha0_ne hb0_ne hXR_sub
    omega
  have hdom_blue : layerW c.F s + (w - gap2Q w b V) ≤ c.Δ + layerW (c.F_blue K_max) s := by
    have hB_pos : c.d + c.Δ_rest K_max - z₀ < exactRemQKCount c.m w b 0 V := by
      clear hbf1 hH_eq hG1_arr hmemF hbG hQ₁_le hQ₂_le hW₂_eq hz0_mem hca1 hcb1 hobs hobs_surp hcap_le ha0_ne hb0_ne hXR_sub
      omega
    have hdom := F_blue_dominates_UV c hK_max hz0_mem (U₀ := U) (V₀ := V)
      hAn (by rw [hk0]; exact hB_pos)
      (h := s) (U := U) (V := V) (by linarith only [hU2, hV2, hUV0]) (by linarith only [hU2])
      (by linarith only [hV2]) (by rw [hk0]; exact hUV0) le_rfl le_rfl
    rw [if_neg (by rw [hk0]; linarith only [hV2]), show V - c.k = V by rw [hk0]; exact Nat.sub_zero V] at hdom
    have hmin : min (K_max.card / 2) (gap2Q (K_max.card / 2) (bdryDef c.G c.D K_max) V) = gap2Q w b V :=
      Nat.min_eq_right (le_of_lt hq_lt)
    rw [hmin] at hdom
    change countGe c.n U + countGe c.m V + (w - gap2Q w b V) ≤ c.d + c.Δ + 1 + layerW (c.F_blue K_max) s at hdom
    have hW_le : layerW c.F s + (c.d + c.Δ + 1) ≤ c.Δ + (countGe c.n U + countGe c.m V) := by
      clear hdom hB_pos hrem_ge hmt_pos hobs hobs_surp hcap_le hcb1 hca1 hbG hQ₁_le hQ₂_le hW₂_eq hz0_mem hbf1 hH_eq hG1_arr hmemF ha0_ne hb0_ne hXR_sub
      omega
    linarith only [hW_le, hdom]
  exact ⟨G, hbG, hobs_surp, hmt_pos, hdom_blue⟩

set_option maxHeartbeats 350000 in
/-- Pack obstruction for ANY non-ZO untrapped layer `s ∉ c.T` (`h_trig < s`). -/
theorem untrapped_notT_pack_full (c : CaseIICtx) (htop : CaseIITopData c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    {h_trig s : ℕ} (w_trig : TrappedWitness c h_trig) (hhs : h_trig < s) (hsD : s ≤ c.D)
    (hnotT : s ∉ c.T) (hnotZO : ¬ IsZOCovered c s) :
    let w := K_max.card / 2
    let b := bdryDef c.G c.D K_max
    (∃ z U V G : ℕ, z ∈ c.S_rest K_max ∧ 2 ≤ U ∧ 2 ≤ V ∧ U + V = s + 1 ∧ ¬ (Even (U - 1) ∧ Even (V - 1)) ∧
      (U < w_trig.u ∨ V < w_trig.v) ∧ z < countGe c.n U ∧ c.d + c.Δ - z < countGe c.m V ∧
      layerW c.F s - c.Δ ≤ countGe c.n U + countGe c.m V - (c.d + c.Δ) - 1 ∧
      (b = 0 ∨ b ≤ 6 * G + 1) ∧
      layerW c.F s + (w + G - gap2Q w b V) ≤ c.Δ + tauAB c.H (U - 1) (V - 1) ∧
      1 ≤ exactRemQKCount c.m w b 0 1 ∧
      layerW c.F s + (w - gap2Q w b V) ≤ c.Δ + layerW (c.F_blue K_max) s) ∨
    (∃ z_r U V G : ℕ, z_r ∈ c.S_rest K_max ∧ 2 ≤ U ∧ 2 ≤ V ∧ U + V = s + 1 ∧ ¬ (Even (U - 1) ∧ Even (V - 1)) ∧
      (U < w_trig.u ∨ V < w_trig.v) ∧ z_r + w < countGe c.n U ∧ c.d + c.Δ_rest K_max - z_r < countGe c.m V ∧
      layerW c.F s - c.Δ ≤ countGe c.n U + countGe c.m V - (c.d + c.Δ) - 1 ∧
      (b = 0 ∨ b ≤ 6 * G + 1) ∧
      layerW c.F s + (w + G - gap2Q w b U) ≤ c.Δ + tauAB c.H (U - 1) (V - 1) ∧
      layerW c.F s + (w - gap2Q w b U) ≤ c.Δ + layerW (c.F_red K_max) s ∧
      (5 ≤ V →
        (∃ K₂ ∈ c.Ks, K₂ ≠ K_max ∧ K₂.card / 2 ≤ z_r ∧
          z_r - K₂.card / 2 ∈ finsetAdd c.S (achievableSet ((c.Ks.erase K_max).erase K₂) c.X)) ∨
        (b = 0 ∨ b ≤ 2 * G))) := by
  intro w b
  have hk0 : c.k = 0 := htop.hk0
  have hKb := c.hK_bounds hK_max
  have hKcard := c.hodd K_max hK_max
  have hΔ_add := c.Δ_eq_Δ_rest_add hK_max
  have hs2 : 2 ≤ s := by have := w_trig.hh_bounds; omega
  have hs_mem : s ∈ Finset.Icc 2 c.D := Finset.mem_Icc.mpr ⟨hs2, hsD⟩
  have hWs_le : layerW c.F s ≤ c.Δ + layerW c.F' s := by
    by_contra hgt; push Not at hgt; exact hnotT (mem_trappedLayers_iff.mpr ⟨hs_mem, hgt⟩)
  have hWs_pos : 1 ≤ layerW c.F' s := by
    by_contra h0; push Not at h0
    exact hnotZO ⟨s - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩
  obtain ⟨z, hzS', U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV c.hn c.hm c.hS' (by omega) hWs_pos
  have hz_le : z ≤ c.d + c.Δ := c.hS' z hzS'
  change layerW c.F' s = _ at hEq
  have hE_le : layerW c.F s - c.Δ ≤ countGe c.n U + countGe c.m V - (c.d + c.Δ) - 1 := by omega
  have hUV0 : U + V = s + 1 := by omega
  have htau_base := tauAB_ge_of_UV_F' c hk0 hzS' hU1 hV1 hAn hBm
  have hU2 : 2 ≤ U := by
    by_contra hlt; push Not at hlt
    exact hnotZO ⟨0, s - 1, by omega, Or.inl rfl, by
      have : U - 1 = 0 := by omega
      have : V - 1 = s - 1 := by omega
      rw [this, ‹U - 1 = 0›] at htau_base; omega⟩
  have hV2 : 2 ≤ V := by
    by_contra hlt; push Not at hlt
    exact hnotZO ⟨s - 1, 0, by omega, Or.inr (Or.inl rfl), by
      have : U - 1 = s - 1 := by omega
      have : V - 1 = 0 := by omega
      rw [this, ‹U - 1 = s - 1›] at htau_base; omega⟩
  have hnotEE : ¬ (Even (U - 1) ∧ Even (V - 1)) := fun hEE =>
    hnotZO ⟨U - 1, V - 1, by omega, Or.inr (Or.inr hEE), by omega⟩
  have hlt_uv : U < w_trig.u ∨ V < w_trig.v := by
    by_contra hno; push Not at hno
    exact not_both_ge_of_trapped hk0 w_trig hzS'
      (lt_of_lt_of_le hAn (countGe_antitone_val c.n hno.1))
      (lt_of_lt_of_le hBm (countGe_antitone_val c.m hno.2))
  have hsum_all : ∑ K ∈ c.Ks.toFinset, K.card / 2 = (c.Ks.map (fun K => K.card / 2)).sum := List.sum_toFinset _ c.hnd
  have hΔ_def0 : c.Δ = (c.Ks.map (fun K => K.card / 2)).sum + c.X.card := rfl
  rcases (mem_finsetAdd_iff ..).mp hzS' with ⟨x', hx'S, w', hw'A, rfl⟩
  have hw'le := achievableSet_le_delta c.hnd hw'A
  rcases (mem_achievableSet_iff ..).mp hw'A with ⟨Ks₁', hKs₁', r', hr'X, rfl⟩
  have hx'd := c.hS x' hx'S
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq hr'X
  set X_B := c.X \ X_R
  have hXB_card : X_B.card = c.X.card - r' := by rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
  set G₁ := deleteVertsEdges c.G X_R
  let a0 := c.n.drop x'; let b0 := c.m.drop (c.d - x')
  have hca0 : countGe a0 U = countGe c.n U - x' := ns_countGe_drop_antitone c.hn.2.2 x' U
  have hcb0 : countGe b0 V = countGe c.m V - (c.d - x') := ns_countGe_drop_antitone c.hm.2.2 (c.d - x') V
  have ha0_ne : a0 ≠ [] := fun ha => by rw [ha] at hca0; rw [show countGe [] U = 0 from rfl] at hca0; omega
  have hb0_ne : b0 ≠ [] := fun hb => by rw [hb] at hcb0; rw [show countGe [] V = 0 from rfl] at hcb0; omega
  have hmemF : (a0, b0) ∈ c.F := by
    rw [CaseIICtx.F, mem_shiftFam_iff]
    refine ⟨⟨ha0_ne, hb0_ne⟩, x', hx'S, 0, Nat.zero_le _,
      (dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))).symm, ?_⟩
    rw [hk0]; exact (dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))).symm
  have ha0_val := (c.hF_val _ hmemF).1; have hb0_val := (c.hF_val _ hmemF).2
  have hr'_lt : r' < a0.length := by
    have : countGe a0 U ≤ a0.length := by rw [← ns_countGe_one_eq_length ha0_val]; exact countGe_antitone_val a0 (by omega)
    omega
  have hG1_arr : Arrows G₁ (starForestL (a0.drop r')) (starForestL b0) := by
    have h := arrows_symm (arrows_deleteVertsEdges_right hb0_val ha0_val (arrows_symm (c.hG _ hmemF)) X_R (by rw [hXR_card]; exact hr'_lt))
    rwa [hXR_card] at h
  have ha1_val : IsValidSeq (a0.drop r') := isValidSeq_drop ha0_val r' hr'_lt
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ c.Ks) X_B = c.H := by
    ext p q
    simp only [CaseIICtx.H, G₁, X_B, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hG, hpR, hqR⟩, hnotK⟩, hpB, hqB⟩
      exact ⟨⟨hG, hnotK⟩, fun hpX => hpB ⟨hpX, hpR⟩, fun hqX => hqB ⟨hqX, hqR⟩⟩
    · rintro ⟨⟨hG, hnotK⟩, hpX, hqX⟩
      exact ⟨⟨⟨hG, fun h => hpX (hXR_sub h), fun h => hqX (hXR_sub h)⟩, hnotK⟩, fun h => hpX h.1, fun h => hqX h.1⟩
  have hbf1 : ∀ K ∈ c.Ks, ∑ x ∈ K, (delIntEdgesList G₁ c.Ks).degree x ≤ bdryDef c.G c.D K := by
    intro K hKm
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (sum_degree_delIntEdgesList_le_bdryDef hKm (c.hcomp K hKm))
    rw [← (delIntEdgesList G₁ c.Ks).card_neighborFinset_eq_degree, ← (delIntEdgesList c.G c.Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun x' hx' => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hx' ⊢
    exact ⟨(deleteVertsEdges_le c.G X_R) hx'.1, hx'.2⟩
  by_cases hKm_in : K_max ∈ Ks₁'
  · right
    set Ks₁ := Ks₁'.erase K_max
    have hKs₁_sub : Ks₁ ⊆ c.Ks.toFinset.erase K_max := fun K hK => by
      have ⟨hne, hm⟩ := Finset.mem_erase.mp hK; exact Finset.mem_erase.mpr ⟨hne, hKs₁' hm⟩
    have hW1_split : ∑ K ∈ Ks₁', K.card / 2 = w + ∑ K ∈ Ks₁, K.card / 2 := by
      simpa only [Ks₁, w] using (Finset.add_sum_erase Ks₁' (fun K => K.card / 2) hKm_in).symm
    set z_r := x' + ((∑ K ∈ Ks₁, K.card / 2) + r')
    have hz_eq : x' + ((∑ K ∈ Ks₁', K.card / 2) + r') = z_r + w := by dsimp only [z_r]; omega
    have hz_r_mem : z_r ∈ c.S_rest K_max := by
      unfold CaseIICtx.S_rest; rw [mem_finsetAdd_iff]
      refine ⟨x', hx'S, (∑ K ∈ Ks₁, K.card / 2) + r', ?_, rfl⟩
      rw [mem_achievableSet_iff]
      refine ⟨Ks₁, fun K hK => ?_, r', hr'X, rfl⟩
      have ⟨hne, hm⟩ := Finset.mem_erase.mp (hKs₁_sub hK)
      exact List.mem_toFinset.mpr ((c.hnd.mem_erase_iff).mpr ⟨hne, List.mem_toFinset.mp hm⟩)
    set Ks₂ := (c.Ks.toFinset.erase K_max) \ Ks₁
    have hW₂_eq : (∑ K ∈ Ks₂, K.card / 2) + w + (∑ K ∈ Ks₁, K.card / 2) = (c.Ks.map (fun K => K.card / 2)).sum := by
      have h1 := Finset.sum_sdiff (f := fun K : Finset (Fin c.N) => K.card / 2) hKs₁_sub
      have h2 := Finset.add_sum_erase c.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_max)
      dsimp only [Ks₂, w]; omega
    obtain ⟨hQ₁_le, hQ₂_le, hbG⟩ := hbG_of_split c htop hK_max hKs₁_sub hU2 hV2
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bdryDef c.G c.D K) / (U + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef c.G c.D K) / (V + 1)
    set G := ((∑ K ∈ Ks₁, K.card / 2) - Q₁) + ((∑ K ∈ Ks₂, K.card / 2) - Q₂)
    have hca1 : countGe (a0.drop r') U = (countGe c.n U - (z_r + w)) + (∑ K ∈ Ks₁, K.card / 2) + w := by
      rw [ns_countGe_drop_antitone ha0_val.2.2, hca0]; dsimp only [z_r]; omega
    have hcb1 : countGe b0 V = (countGe c.m V - (c.d + c.Δ - (z_r + w))) + (∑ K ∈ Ks₂, K.card / 2) + X_B.card := by
      rw [hcb0]; dsimp only [z_r]; omega
    have hcap_le : starPackCapGe (a0.drop r') U (K_max.card - 0 + (noTrigBCap (bdryDef c.G c.D K_max) U V - 0)) ≤ gap2Q w b U := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      refine le_trans (starPackCapGe_le_div _ U _) ?_
      unfold gap2Q
      have hbc : noTrigBCap (bdryDef c.G c.D K_max) U V ≤ b := by unfold noTrigBCap; dsimp only [b]; split_ifs <;> omega
      exact Nat.div_le_div_right (by omega)
    have hq_lt := gap2Q_lt_w (w := w) (bstar := b) hKb.2.2.1 (by dsimp only [w, b]; omega) hU2
    have hobs := lemma43_multi_smart (u := U) (v := V) (t := 0) ha1_val hb0_val hG1_arr c.hdisj hK_max hKs₁_sub
      (X := X_B) hbf1 hU2 (by omega) (Nat.zero_le _)
      (by change starPackCapGe (a0.drop r') U _ + Q₁ < countGe (a0.drop r') U; rw [hca1]; dsimp only [Q₁] at hQ₁_le ⊢; omega)
      (by change Q₂ + X_B.card + 0 < countGe b0 V; rw [hcb1]; dsimp only [Q₂, Ks₂] at hQ₂_le ⊢; omega)
    dsimp only at hobs; rw [hH_eq] at hobs
    change countGe (a0.drop r') U + countGe b0 V ≤
      starPackCapGe (a0.drop r') U _ + Q₁ + Q₂ + X_B.card + 0 + 1 + tauAB c.H (U - 1) (V - 1) at hobs
    rw [hca1, hcb1] at hobs
    have hobs_surp : layerW c.F s + (w + G - gap2Q w b U) ≤ c.Δ + tauAB c.H (U - 1) (V - 1) := by
      have hG_eq : G + Q₁ + Q₂ = (∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ Ks₂, K.card / 2) := by
        dsimp only [G, Q₁, Q₂, Ks₂] at hQ₁_le hQ₂_le ⊢; omega
      have hAn' : z_r + w < countGe c.n U := by rw [← hz_eq]; exact hAn
      have hBm' : c.d + c.Δ - (z_r + w) < countGe c.m V := by rw [← hz_eq]; exact hBm
      have hzw_le : z_r + w ≤ c.d + c.Δ := by rw [← hz_eq]; exact hz_le
      clear hbf1 hH_eq hG1_arr hmemF htau_base hlt_uv hnotEE hbG hQ₁_le hQ₂_le hW₂_eq hz_r_mem hz_eq hW1_split hca1 hcb1
      omega
    have hdom_red : layerW c.F s + (w - gap2Q w b U) ≤ c.Δ + layerW (c.F_red K_max) s := by
      have hU_hd : U ≤ c.n.headD 0 := le_headD_of_countGe_pos c.hn (by omega)
      have hrem_ge := exactRemQKCount_ge_sub c.n w b 0 (v := U) le_rfl hU_hd
      simp only [Nat.sub_zero] at hrem_ge
      rw [if_neg (by omega), Nat.min_eq_right (le_of_lt hq_lt)] at hrem_ge
      have hdom := F_red_dominates_UV c hK_max hz_r_mem (U₀ := U) (V₀ := V)
        (by rw [hk0]; change z_r < exactRemQKCount c.n w b 0 U; omega) (by omega)
        (h := s) (U := U) (V := V) (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl
      rw [if_neg (by omega), show U - c.k = U by omega] at hdom
      have hmin : min (K_max.card / 2) (gap2Q (K_max.card / 2) (bdryDef c.G c.D K_max) U) = gap2Q w b U :=
        Nat.min_eq_right (le_of_lt hq_lt)
      rw [hmin] at hdom
      change countGe c.n U + countGe c.m V + (w - gap2Q w b U) ≤ c.d + c.Δ + 1 + layerW (c.F_red K_max) s at hdom
      have hW_le : layerW c.F s + (c.d + c.Δ + 1) ≤ c.Δ + (countGe c.n U + countGe c.m V) := by
        have hsum_gt : c.d + c.Δ + 1 ≤ countGe c.n U + countGe c.m V := by
          clear hdom hrem_ge hobs hcap_le hcb1 hca1 hbG hQ₁_le hQ₂_le hW₂_eq hz_r_mem hz_eq hW1_split hbf1 hH_eq hG1_arr hmemF htau_base hlt_uv hnotEE
          omega
        clear hdom hrem_ge hobs hcap_le hcb1 hca1 hbG hQ₁_le hQ₂_le hW₂_eq hz_r_mem hz_eq hW1_split hbf1 hH_eq hG1_arr hmemF htau_base hlt_uv hnotEE
        omega
      linarith only [hW_le, hdom]
    have hK₂_case : 5 ≤ V →
        (∃ K₂ ∈ c.Ks, K₂ ≠ K_max ∧ K₂.card / 2 ≤ z_r ∧
          z_r - K₂.card / 2 ∈ finsetAdd c.S (achievableSet ((c.Ks.erase K_max).erase K₂) c.X)) ∨
        (b = 0 ∨ b ≤ 2 * G) := by
      intro hV5
      by_cases hKs1_ne : Ks₁.Nonempty
      · left; obtain ⟨K₂, hK₂1⟩ := hKs1_ne
        have ⟨hne, hK₂m_fin⟩ := Finset.mem_erase.mp (hKs₁_sub hK₂1)
        have hK₂m : K₂ ∈ c.Ks := List.mem_toFinset.mp hK₂m_fin
        have he1 := Finset.add_sum_erase Ks₁ (fun K => K.card / 2) hK₂1
        refine ⟨K₂, hK₂m, hne, by dsimp only [z_r]; omega, ?_⟩
        rw [mem_finsetAdd_iff]
        refine ⟨x', hx'S, (∑ K ∈ Ks₁.erase K₂, K.card / 2) + r', ?_, by dsimp only [z_r]; omega⟩
        rw [mem_achievableSet_iff]
        refine ⟨Ks₁.erase K₂, fun K hK => ?_, r', hr'X, rfl⟩
        have ⟨hne2, hm2⟩ := Finset.mem_erase.mp hK
        have ⟨hne1, hm1⟩ := Finset.mem_erase.mp (hKs₁_sub hm2)
        have hnd1 := c.hnd.erase K_max
        exact List.mem_toFinset.mpr ((hnd1.mem_erase_iff).mpr ⟨hne2, (c.hnd.mem_erase_iff).mpr ⟨hne1, List.mem_toFinset.mp hm1⟩⟩)
      · right; rw [Finset.not_nonempty_iff_eq_empty] at hKs1_ne
        by_cases hb0 : b = 0
        · exact Or.inl hb0
        · right
          have hKs2 : 2 ≤ c.Ks.length :=
            htop.hb_pos_Ks2 (le_trans (by omega : 1 ≤ b) (List.le_sum_of_mem (List.mem_map_of_mem hK_max)))
          have herase_pos : 1 ≤ (c.Ks.toFinset.erase K_max).card := by
            rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hK_max), List.toFinset_card_of_nodup c.hnd]; omega
          obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (c.Ks.toFinset.erase K_max).card)
          have hK₂m : K₂ ∈ c.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
          have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, by simp [hKs1_ne]⟩
          have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
          have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef c.G c.D K) / (V + 1)) hK₂2
          have hQ_le_w : ∀ K ∈ c.Ks, (K.card + bdryDef c.G c.D K) / (V + 1) ≤ K.card / 2 := fun K hKm => by
            have hKbm := c.hK_bounds hKm; have hodd := c.hodd K hKm
            have hlt := gap2Q_lt_w (w := K.card / 2) (bstar := bdryDef c.G c.D K) hKbm.2.2.1 (by omega) hV2
            unfold gap2Q at hlt; rw [hodd]; omega
          have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
            (f := fun K => (K.card + bdryDef c.G c.D K) / (V + 1)) (g := fun K => K.card / 2)
            (fun K hKm => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hKm)).1)))
          have hbd2 := bdry_le_two_mul_w_sub_q4 c hK_max hK₂m
          have hdiv : (K₂.card + bdryDef c.G c.D K₂) / (V + 1) ≤ (K₂.card + bdryDef c.G c.D K₂) / 4 :=
            Nat.div_le_div_left (by omega) (by norm_num)
          have hG_ge : K₂.card / 2 - (K₂.card + bdryDef c.G c.D K₂) / (V + 1) ≤ G := by
            have hQ2_ge : (∑ K ∈ Ks₂, K.card / 2) - Q₂ ≥ K₂.card / 2 - (K₂.card + bdryDef c.G c.D K₂) / (V + 1) := by
              dsimp only [Q₂]; rw [← he1, ← he2]; omega
            exact le_trans hQ2_ge (Nat.le_add_left _ _)
          have hbd2' : b ≤ 2 * (K₂.card / 2 - (K₂.card + bdryDef c.G c.D K₂) / 4) := hbd2
          have hsub_le : K₂.card / 2 - (K₂.card + bdryDef c.G c.D K₂) / 4 ≤
              K₂.card / 2 - (K₂.card + bdryDef c.G c.D K₂) / (V + 1) := Nat.sub_le_sub_left hdiv _
          linarith only [hbd2', hsub_le, hG_ge]
    refine ⟨z_r, U, V, G, hz_r_mem, hU2, hV2, hUV0, hnotEE, hlt_uv, by rw [← hz_eq]; exact hAn,
      by rw [hz_eq] at hBm; omega,
      hE_le, hbG, hobs_surp, hdom_red, hK₂_case⟩
  · left
    set z₀ := x' + ((∑ K ∈ Ks₁', K.card / 2) + r')
    have hz0_mem : z₀ ∈ c.S_rest K_max := by
      unfold CaseIICtx.S_rest; rw [mem_finsetAdd_iff]
      refine ⟨x', hx'S, (∑ K ∈ Ks₁', K.card / 2) + r', ?_, rfl⟩
      rw [mem_achievableSet_iff]
      refine ⟨Ks₁', fun K hK => ?_, r', hr'X, rfl⟩
      exact List.mem_toFinset.mpr ((c.hnd.mem_erase_iff).mpr ⟨fun heq => hKm_in (heq ▸ hK), List.mem_toFinset.mp (hKs₁' hK)⟩)
    obtain ⟨G, hbG, hobs_surp, hmt_pos, hdom_blue⟩ :=
      s_rest_blue_pack_surp c htop hK_max hz0_mem hU2 hV2 hUV0 hAn hBm hE_le
    exact ⟨z₀, U, V, G, hz0_mem, hU2, hV2, hUV0, hnotEE, hlt_uv, hAn, hBm, hE_le, hbG, hobs_surp, hmt_pos, hdom_blue⟩

/-- Generic `degree_peel_sum_topTau_skip_alpha1` closure on ANY shift family `F₂ = shiftFam n₂ c.m d₂ S₂ c.k`
supporting per-layer surpluses `surpLow`, `surpMid`, and `surpHi`. -/
theorem shiftFam_close_topTau_skip_alpha1_surp (c : CaseIICtx)
    {n₂ : List ℕ} {d₂ : ℕ} {S₂ : Finset ℕ}
    (hn₂ : IsValidSeq n₂) (hS₂ : ∀ z ∈ S₂, z ≤ d₂)
    (hArr₂ : ArrowsFam c.H (shiftFam n₂ c.m d₂ S₂ c.k))
    (hlt₂ : targetLFam (shiftFam n₂ c.m d₂ S₂ c.k) < c.L_bound)
    {M s α₀ β₀ : ℕ} (hM3 : 3 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ c.D)
    (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    (surpLow surpMid surpHi : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW c.F h + surpLow h ≤ c.Δ + layerW (shiftFam n₂ c.m d₂ S₂ c.k) h)
    (hmid : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
      ∃ α β, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW c.F h + surpMid h ≤ c.Δ + tauAB c.H α β)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) c.D,
      ∃ α β, α + β = h - 1 ∧ layerW c.F h + surpHi h ≤ c.Δ + tauAB c.H α β)
    (hpay : layerW c.F (M + 1) + layerW c.F s + (if M = 3 then 1 else M / 2 + 1) ≤
      2 * c.Δ + (∑ h ∈ Finset.Icc 1 M, surpLow h) + tauAB c.H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), surpMid h) + (∑ h ∈ Finset.Icc (s + 1) c.D, surpHi h) + c.Bonus) :
    c.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hmid h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) c.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hmid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) c.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_alpha1 (D := c.D) hM3 hs hsum0 hone
    hn₂ c.hm hS₂ hArr₂ c.hIH hlt₂ αf βf
    (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      exact ⟨(hmid h hh).choose_spec.choose_spec.1, (hmid h hh).choose_spec.choose_spec.2.1⟩)
    (fun h hh => by
      have hnot : h ∉ Finset.Icc (M + 2) (s - 1) := by
        simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hnot, dif_pos hh]
      exact (hhi h hh).choose_spec.choose_spec.1)
  have hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW c.F h) + (∑ h ∈ Finset.Icc 1 M, surpLow h) ≤
      M * c.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n₂ c.m d₂ S₂ c.k) h := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc 1 M, (layerW c.F h + surpLow h)
        ≤ ∑ h ∈ Finset.Icc 1 M, (c.Δ + layerW (shiftFam n₂ c.m d₂ S₂ c.k) h) := Finset.sum_le_sum hlow
      _ = M * c.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n₂ c.m d₂ S₂ c.k) h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmid_sum : (∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW c.F h) + (∑ h ∈ Finset.Icc (M + 2) (s - 1), surpMid h) ≤
      (s - 1 - (M + 1)) * c.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB c.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (M + 2) (s - 1), (layerW c.F h + surpMid h)
        ≤ ∑ h ∈ Finset.Icc (M + 2) (s - 1), (c.Δ + tauAB c.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            simp only [αf, βf, dif_pos hh]; exact (hmid h hh).choose_spec.choose_spec.2.2)
      _ = (s - 1 - (M + 1)) * c.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB c.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 2) = s - 1 - (M + 1) := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) c.D, layerW c.F h) + (∑ h ∈ Finset.Icc (s + 1) c.D, surpHi h) ≤
      (c.D - s) * c.Δ + ∑ h ∈ Finset.Icc (s + 1) c.D, tauAB c.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) c.D, (layerW c.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) c.D, (c.Δ + tauAB c.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hnot : h ∉ Finset.Icc (M + 2) (s - 1) := by
              simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hnot, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (c.D - s) * c.Δ + ∑ h ∈ Finset.Icc (s + 1) c.D, tauAB c.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : c.D + 1 - (s + 1) = c.D - s := by omega
          rw [this]
  have hsplit := sum_Icc_split_skip (fun h => layerW c.F h) (M := M + 1) (s := s) (by omega) hs hsD
  have hIccM1 : ∑ h ∈ Finset.Icc 1 (M + 1), layerW c.F h =
      (∑ h ∈ Finset.Icc 1 M, layerW c.F h) + layerW c.F (M + 1) := by
    have h1 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  have hD_mul : M * c.Δ + (s - 1 - (M + 1)) * c.Δ + (c.D - s) * c.Δ + 2 * c.Δ = c.D * c.Δ := by
    have : M + (s - 1 - (M + 1)) + (c.D - s) + 2 = c.D := by omega
    calc M * c.Δ + (s - 1 - (M + 1)) * c.Δ + (c.D - s) * c.Δ + 2 * c.Δ
        = (M + (s - 1 - (M + 1)) + (c.D - s) + 2) * c.Δ := by ring
      _ = c.D * c.Δ := by rw [this]
  have he_tot : c.D * c.Δ + c.E_const + c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have hbon : c.need + c.Bonus = c.E_const := by
    have := c.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 c.D, layerW c.F h) + c.need ≤ c.G.edgeSet.ncard
  linarith

end

end Erdos561
