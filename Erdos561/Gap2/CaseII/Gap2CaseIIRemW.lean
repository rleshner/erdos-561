module

public import Erdos561.Gap2.CaseII.Gap2CaseIIClassify

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Exact `(U, V)` Characterization & Antitonicity of `layerW (shiftFam ...)` -/

lemma countGe_antitone_val (l : List ℕ) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    countGe l u₂ ≤ countGe l u₁ := by
  rw [countGe_eq_card_fin, countGe_eq_card_fin]
  exact Finset.card_le_card (fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans h (Finset.mem_filter.mp hi).2⟩)

lemma layerW_shiftFam_ge_of_UV {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k h x U V : ℕ} {S : Finset ℕ} (hS : ∀ y ∈ S, y ≤ d) (hx : x ∈ S)
    (hh : 1 ≤ h) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hUV : U + V = h + k + 1)
    (hAn : x < countGe n U) (hBm : d - x < countGe m V) :
    countGe n U + countGe m V - d - 1 ≤ layerW (shiftFam n m d S k) h := by
  rw [layerW_shiftFam_k_eq hn hm hh]
  have hF0 := isValidFam_shiftFam hn hm d S 0
  have hdrop_n : countGe (n.drop x) U = countGe n U - x := ns_countGe_drop_antitone hn.2.2 x U
  have hdrop_m : countGe (m.drop (d - x)) V = countGe m V - (d - x) :=
    ns_countGe_drop_antitone hm.2.2 (d - x) V
  have hna_ne : n.drop x ≠ [] := by
    intro hnil; have h0 : countGe (n.drop x) U = 0 := by rw [hnil]; simp [countGe]
    omega
  have hmb_ne : m.drop (d - x) ≠ [] := by
    intro hnil; have h0 : countGe (m.drop (d - x)) V = 0 := by rw [hnil]; simp [countGe]
    omega
  have hmem0 : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 := by
    rw [mem_shiftFam_iff]
    exact ⟨⟨hna_ne, hmb_ne⟩, x, hx, 0, le_rfl,
      (dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))).symm,
      (dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))).symm⟩
  rw [layerW_eq_sup_singleton hF0 (h + k) (by omega)]
  refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (h + k)) hmem0)
  have hge := layerW_singleton_ge_of_countGe (hF0 _ hmem0).1 (hF0 _ hmem0).2
    (show 1 ≤ countGe (n.drop x) U by omega) (show 1 ≤ countGe (m.drop (d - x)) V by omega)
  dsimp only at hge
  have hsum : U + V - 1 = h + k := by omega
  rw [hsum] at hge
  have hx_le := hS x hx
  omega

lemma layerW_shiftFam_achieved_UV {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k h : ℕ} {S : Finset ℕ} (hS : ∀ y ∈ S, y ≤ d)
    (hh : 1 ≤ h) (hpos : 1 ≤ layerW (shiftFam n m d S k) h) :
    ∃ x ∈ S, ∃ U V : ℕ, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + k + 1 ∧
      x < countGe n U ∧ d - x < countGe m V ∧
      layerW (shiftFam n m d S k) h = countGe n U + countGe m V - d - 1 := by
  rw [layerW_shiftFam_k_eq hn hm hh] at hpos ⊢
  have hF0 := isValidFam_shiftFam hn hm d S 0
  have hne : (shiftFam n m d S 0).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : layerW (shiftFam n m d S 0) (h + k) = 0 := by rw [hemp]; unfold layerW; simp [lenFam]
    omega
  obtain ⟨⟨a0, b0⟩, hmem0, hpmax⟩ := Finset.exists_mem_eq_sup (shiftFam n m d S 0) hne
    (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (h + k))
  have hWh : layerW (shiftFam n m d S 0) (h + k) =
      layerW ({(a0, b0)} : Finset (List ℕ × List ℕ)) (h + k) := by
    rw [layerW_eq_sup_singleton hF0 (h + k) (by omega), hpmax]
  have hWh_pos : 1 ≤ layerW ({(a0, b0)} : Finset (List ℕ × List ℕ)) (h + k) := by omega
  obtain ⟨U, V, hU1, hV1, hUV, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved (hF0 _ hmem0).1 (hF0 _ hmem0).2 (h := h + k) (by omega) hWh_pos
  dsimp only at hAu hBv hWeq
  obtain ⟨_, x, hxS, c0, hc0, ha0_eq, hb0_eq⟩ := mem_shiftFam_iff.mp hmem0
  dsimp only at ha0_eq hb0_eq
  have hc0_0 : c0 = 0 := by omega
  subst hc0_0
  rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at ha0_eq
  rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hb0_eq
  rw [ha0_eq, ns_countGe_drop_antitone hn.2.2 x U] at hAu hWeq
  rw [hb0_eq, ns_countGe_drop_antitone hm.2.2 (d - x) V] at hBv hWeq
  have hx_le := hS x hxS
  rw [hWh, ha0_eq, hb0_eq, hWeq]
  exact ⟨x, hxS, U, V, hU1, hV1, by omega, by omega, by omega, by omega⟩

lemma layerW_shiftFam_antitone {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k h₁ h₂ : ℕ} {S : Finset ℕ} (hS : ∀ y ∈ S, y ≤ d) (hh₁ : 1 ≤ h₁) (hle : h₁ ≤ h₂) :
    layerW (shiftFam n m d S k) h₂ ≤ layerW (shiftFam n m d S k) h₁ := by
  by_cases h0 : layerW (shiftFam n m d S k) h₂ = 0
  · omega
  have hh₂ : 1 ≤ h₂ := le_trans hh₁ hle
  have hpos₂ : 1 ≤ layerW (shiftFam n m d S k) h₂ := Nat.pos_of_ne_zero h0
  obtain ⟨x, hxS, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV hn hm hS hh₂ hpos₂
  let δ := h₂ - h₁
  let dU := min (U - 1) δ
  let U' := U - dU
  let V' := V - (δ - dU)
  have hU'1 : 1 ≤ U' := by dsimp only [U', dU]; omega
  have hV'1 : 1 ≤ V' := by dsimp only [V', dU, δ]; omega
  have hUV' : U' + V' = h₁ + k + 1 := by dsimp only [U', V', dU, δ]; omega
  have hAn' : countGe n U ≤ countGe n U' := countGe_antitone_val n (by dsimp only [U']; omega)
  have hBm' : countGe m V ≤ countGe m V' := countGe_antitone_val m (by dsimp only [V']; omega)
  have hge := layerW_shiftFam_ge_of_UV hn hm hS hxS hh₁ hU'1 hV'1 hUV' (by omega) (by omega)
  omega

/-! ### 2. `CaseIICtx` Wrappers for `F_blue(K*)` and `F_red(K*)` -/

namespace CaseIICtx

noncomputable def Δ_rest (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) : ℕ :=
  ((ctx.Ks.erase K_star).map (fun K => K.card / 2)).sum + ctx.X.card

noncomputable def S_rest (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) : Finset ℕ :=
  finsetAdd ctx.S (achievableSet (ctx.Ks.erase K_star) ctx.X)

noncomputable def F_blue (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) : Finset (List ℕ × List ℕ) :=
  shiftFam ctx.n (exactRemQK ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k)
    (ctx.d + ctx.Δ_rest K_star) (ctx.S_rest K_star) ctx.k

noncomputable def F_red (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) : Finset (List ℕ × List ℕ) :=
  shiftFam (exactRemQK ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k) ctx.m
    (ctx.d + ctx.Δ_rest K_star) (ctx.S_rest K_star) ctx.k

lemma Δ_eq_Δ_rest_add (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) :
    ctx.Δ = ctx.Δ_rest K_star + K_star.card / 2 := by
  unfold Δ Δ_rest
  have hperm := List.perm_cons_erase hK
  have hsum := (hperm.map (fun K : Finset (Fin ctx.N) => K.card / 2)).sum_eq
  simp only [List.map_cons, List.sum_cons] at hsum
  omega

lemma hS_rest (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) :
    ∀ z ∈ ctx.S_rest K_star, z ≤ ctx.d + ctx.Δ_rest K_star := by
  intro z hz
  rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
  have := ctx.hS x hx
  have := achievableSet_le_delta (ctx.hnd.erase K_star) hw
  unfold Δ_rest; omega

lemma mem_S'_iff_S_rest (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (z : ℕ) :
    z ∈ ctx.S' ↔ z ∈ ctx.S_rest K_star ∨ ∃ y ∈ ctx.S_rest K_star, z = y + K_star.card / 2 := by
  unfold S' S_rest
  simp only [mem_finsetAdd_iff, mem_achievableSet_iff]
  constructor
  · rintro ⟨x, hxS, w, ⟨Ks₁, hKs₁, r', hr', rfl⟩, rfl⟩
    by_cases hmem : K_star ∈ Ks₁
    · right
      refine ⟨x + ((∑ K ∈ Ks₁.erase K_star, K.card / 2) + r'), ⟨x, hxS, _, ⟨Ks₁.erase K_star, ?_, r', hr', rfl⟩, rfl⟩, ?_⟩
      · intro K hKe
        have hne := (Finset.mem_erase.mp hKe).1
        have hK1 := hKs₁ (Finset.mem_erase.mp hKe).2
        rw [List.mem_toFinset] at hK1 ⊢
        exact (ctx.hnd.mem_erase_iff).mpr ⟨hne, hK1⟩
      · have hs := Finset.add_sum_erase Ks₁ (fun K => K.card / 2) hmem; omega
    · left
      refine ⟨x, hxS, _, ⟨Ks₁, ?_, r', hr', rfl⟩, rfl⟩
      intro K hK1
      have hne : K ≠ K_star := fun h => hmem (h ▸ hK1)
      have hKm := List.mem_toFinset.mp (hKs₁ hK1)
      exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hne, hKm⟩)
  · rintro (⟨x, hxS, w, ⟨Ks₁, hKs₁, r', hr', rfl⟩, rfl⟩ | ⟨_, ⟨x, hxS, w, ⟨Ks₁, hKs₁, r', hr', rfl⟩, rfl⟩, rfl⟩)
    · refine ⟨x, hxS, _, ⟨Ks₁, ?_, r', hr', rfl⟩, rfl⟩
      intro K hK1
      exact List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp (hKs₁ hK1)))
    · have hnot : K_star ∉ Ks₁ := fun h =>
        (ctx.hnd.mem_erase_iff.mp (List.mem_toFinset.mp (hKs₁ h))).1 rfl
      refine ⟨x, hxS, (∑ K ∈ insert K_star Ks₁, K.card / 2) + r', ⟨insert K_star Ks₁, ?_, r', hr', rfl⟩, ?_⟩
      · intro K hK1
        rcases Finset.mem_insert.mp hK1 with rfl | hK2
        · exact List.mem_toFinset.mpr hK
        · exact List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp (hKs₁ hK2)))
      · rw [Finset.sum_insert hnot]; ring

lemma arrows_F_blue (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) :
    ArrowsFam ctx.H (ctx.F_blue K_star) :=
  arrowsFam_exactRemQK_shiftFam_blue ctx.hn ctx.hm ctx.hS ctx.hG ctx.Ks ctx.hnd hK ctx.X
    (ctx.hodd K_star hK) (sum_degree_delIntEdgesList_le_bdryDef hK (ctx.hcomp K_star hK))

lemma arrows_F_red (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) :
    ArrowsFam ctx.H (ctx.F_red K_star) :=
  arrowsFam_exactRemQK_shiftFam_red ctx.hn ctx.hm ctx.hS ctx.hG ctx.Ks ctx.hnd hK ctx.X
    (ctx.hodd K_star hK) (sum_degree_delIntEdgesList_le_bdryDef hK (ctx.hcomp K_star hK))

lemma targetLFam_F_blue_lt (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hmt : 1 ≤ exactRemQKCount ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1) :
    targetLFam (ctx.F_blue K_star) < ctx.L_bound := by
  have hS_ex : ∀ z ∈ ctx.S_rest K_star, ∃ x ∈ ctx.S, x ≤ z ∧ z - x ≤ ctx.Δ_rest K_star := by
    intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := achievableSet_le_delta (ctx.hnd.erase K_star) hw
    exact ⟨x, hx, by omega, by unfold Δ_rest; omega⟩
  exact ctx.hFsub_lt _ (isValidFam_shiftFam ctx.hn (isValidSeq_exactRemQK _ _ _ _ hmt) _ _ _)
    (fun h hh => layerW_exactRemQK_blue_le ctx.hn ctx.hm ctx.hS hS_ex hmt hh)
    (ctx.arrows_F_blue hK)

lemma targetLFam_F_red_lt (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1) :
    targetLFam (ctx.F_red K_star) < ctx.L_bound := by
  have hle_W : ∀ h, 1 ≤ h → layerW (ctx.F_red K_star) h ≤ layerW ctx.F h := by
    intro h hh
    have hS_sw : ∀ x ∈ ctx.S.image (fun y => ctx.d - y), x ≤ ctx.d := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
    have hS_rest_ex : ∀ z ∈ (ctx.S_rest K_star).image (fun y => ctx.d + ctx.Δ_rest K_star - y),
        ∃ x ∈ ctx.S.image (fun y => ctx.d - y), x ≤ z ∧ z - x ≤ ctx.Δ_rest K_star := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨_, hmem, rfl⟩
      rcases mem_finsetAdd_iff.mp hmem with ⟨x, hx, w, hw, rfl⟩
      have := ctx.hS x hx; have := achievableSet_le_delta (ctx.hnd.erase K_star) hw
      exact ⟨ctx.d - x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        by unfold Δ_rest; omega, by unfold Δ_rest; omega⟩
    have h1 := layerW_exactRemQK_blue_le ctx.hm ctx.hn hS_sw hS_rest_ex hnt hh
    rw [shiftFam_swap (ctx.hS_rest K_star), layerW_image_swap] at h1
    rw [shiftFam_swap ctx.hS, layerW_image_swap] at h1
    exact h1
  exact ctx.hFsub_lt _ (isValidFam_shiftFam (isValidSeq_exactRemQK _ _ _ _ hnt) ctx.hm _ _ _)
    hle_W (ctx.arrows_F_red hK)

lemma close_by_remBlue_ctx (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hmt : 1 ≤ exactRemQKCount ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + ∑ h ∈ Finset.Icc 1 ctx.D, layerW (ctx.F_blue K_star) h) :
    ctx.Goal :=
  close_by_remBlue ctx.hn ctx.hm ctx.hS ctx.hG ctx.hIH ctx.hnd ctx.hcomp hK ctx.X ctx.he_tot
    ctx.hFsub_lt hmt hgoal

lemma close_by_remRed_ctx (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + ∑ h ∈ Finset.Icc 1 ctx.D, layerW (ctx.F_red K_star) h) :
    ctx.Goal :=
  close_by_remRed ctx.hn ctx.hm ctx.hS ctx.hG ctx.hIH ctx.hnd ctx.hcomp hK ctx.X ctx.he_tot
    ctx.hFsub_lt hnt hgoal

lemma close_by_dpZ_remBlue_ctx (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hmt : 1 ≤ exactRemQKCount ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    {M : ℕ} (hM1 : 1 ≤ M) (hMD : M ≤ ctx.D) (αf βf : ℕ → ℕ)
    (hspec : ∀ h ∈ Finset.Icc (M + 1) ctx.D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_blue K_star) h) +
        ∑ h ∈ Finset.Icc (M + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) :
    ctx.Goal := by
  have hdp := degree_peel_sum_zeroOffset hM1 hMD ctx.hn (isValidSeq_exactRemQK _ _ _ _ hmt)
    (ctx.hS_rest K_star) (ctx.arrows_F_blue hK) ctx.hIH (ctx.targetLFam_F_blue_lt hK hmt) αf βf hspec
  have he := ctx.he_tot; unfold Goal Δ E_const H F_blue at *; omega

lemma close_by_dpZ_remRed_ctx (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    {M : ℕ} (hM1 : 1 ≤ M) (hMD : M ≤ ctx.D) (αf βf : ℕ → ℕ)
    (hspec : ∀ h ∈ Finset.Icc (M + 1) ctx.D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_star) h) +
        ∑ h ∈ Finset.Icc (M + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) :
    ctx.Goal := by
  have hdp := degree_peel_sum_zeroOffset hM1 hMD (isValidSeq_exactRemQK _ _ _ _ hnt) ctx.hm
    (ctx.hS_rest K_star) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt) αf βf hspec
  have he := ctx.he_tot; unfold Goal Δ E_const H F_red at *; omega

lemma close_by_dpAB_remBlue_ctx (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hmt : 1 ≤ exactRemQKCount ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    {M : ℕ} (hM1 : 1 ≤ M) (hMD : M + 1 ≤ ctx.D) (αf βf : ℕ → ℕ)
    (hsum : ∀ h ∈ Finset.Icc (M + 2) ctx.D, αf h + βf h = h - 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_blue K_star) h) +
        ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) :
    ctx.Goal := by
  have hdp := degree_peel_sum_tauAB ctx.hn (isValidSeq_exactRemQK _ _ _ _ hmt)
    (ctx.hS_rest K_star) (ctx.arrows_F_blue hK) ctx.hIH (ctx.targetLFam_F_blue_lt hK hmt)
    hM1 hMD αf βf hsum
  have he := ctx.he_tot; unfold Goal Δ E_const H F_blue at *; omega

lemma close_by_dpAB_remRed_ctx (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    {M : ℕ} (hM1 : 1 ≤ M) (hMD : M + 1 ≤ ctx.D) (αf βf : ℕ → ℕ)
    (hsum : ∀ h ∈ Finset.Icc (M + 2) ctx.D, αf h + βf h = h - 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_star) h) +
        ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) :
    ctx.Goal := by
  have hdp := degree_peel_sum_tauAB (isValidSeq_exactRemQK _ _ _ _ hnt) ctx.hm
    (ctx.hS_rest K_star) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt)
    hM1 hMD αf βf hsum
  have he := ctx.he_tot; unfold Goal Δ E_const H F_red at *; omega

end CaseIICtx

end Erdos561
