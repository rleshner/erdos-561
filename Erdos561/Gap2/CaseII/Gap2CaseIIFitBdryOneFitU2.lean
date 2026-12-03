module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryPeelM
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdrySymm
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryPack
public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigS1Low
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Shift & Unconditional `(EB1)` Helpers for `oneFit` (`k = 0`) -/

/-- Unconditional `(EB1)` bound when `w.b'` does not fit in `w.K_star`: applying `eb1_or_both_fit`
in the swapped vertex-deleted orientation gives
`(excessSum w.a' + w.a'.length) + (excessSum w.b' + w.b'.length) ≤ 2 * w.w_star + 1 + e(ctx.H)`
without requiring `w.b'.length ≤ w.w_star`. -/
lemma fitBdry_oneFit_eb1 {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b') :
    (excessSum w.a' + w.a'.length) + (excessSum w.b' + w.b'.length) ≤
      2 * w.w_star + 1 + ctx.H.edgeSet.ncard := by
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
  have hX_lt : ctx.X.card < w.b.length := by
    dsimp only [TrappedWitness.b'] at ht_pos; rw [List.length_drop] at ht_pos; omega
  set G_X := deleteVertsEdges ctx.G ctx.X
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  have hKs₂ : Ks₂ ⊆ ctx.Ks.toFinset.erase w.K_star := Finset.sdiff_subset
  have hKs_back : (ctx.Ks.toFinset.erase w.K_star) \ Ks₂ = w.Ks₁ :=
    Finset.sdiff_sdiff_eq_self w.hKs₁
  have hArr_sw : Arrows G_X (starForestL (w.b.drop ctx.X.card)) (starForestL w.a) :=
    arrows_symm (arrows_deleteVertsEdges_right w.ha w.hb w.hArr ctx.X hX_lt)
  have hH_sw : deleteVertsEdges (delIntEdgesList G_X ctx.Ks) ∅ = ctx.H := by
    ext x y; simp only [CaseIICtx.H, G_X, deleteVertsEdges, delIntEdgesList_adj_iff,
      Finset.notMem_empty, not_false_eq_true, and_true]; tauto
  have hb_X_val : IsValidSeq (w.b.drop ctx.X.card) := isValidSeq_drop w.hb ctx.X.card hX_lt
  have hd1 : (w.b.drop ctx.X.card).drop (∑ K ∈ Ks₂, K.card / 2) = w.b' := by
    change (w.b.drop ctx.X.card).drop w.W₂ = w.b.drop (w.W₂ + ctx.X.card)
    rw [List.drop_drop, Nat.add_comm]
  have hd2 : w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₂, K.card / 2) +
      (∅ : Finset (Fin ctx.N)).card) = w.a' := by
    rw [hKs_back, Finset.card_empty, add_zero]; rfl
  have heb := eb1_or_both_fit hb_X_val w.ha hArr_sw w.hK hKs₂ (X := ∅)
    (by rw [hd2]; exact hs_pos)
  dsimp only at heb
  rw [hd1, hd2, hH_sw] at heb
  by_cases he_a : excessSum w.a' + w.a'.length - 1 ≤ ctx.H.edgeSet.ncard
  · have h2 := heb.2 he_a
    dsimp only [TrappedWitness.w_star]; omega
  · exfalso
    have hfitB := heb.1 (by omega)
    omega

/-- Shift extraction for `(w.a, w.b) ∈ ctx.F` when `ctx.k = 0`: gives `x₀ ∈ ctx.S` with
`w.a = ctx.n.drop x₀` and `w.b = ctx.m.drop (ctx.d - x₀)`. -/
lemma fitBdry_k0_witness_shift {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0) :
    ∃ x₀ ∈ ctx.S, w.a = ctx.n.drop x₀ ∧ w.b = ctx.m.drop (ctx.d - x₀) := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  refine ⟨x₀, hx₀S, ?_, ?_⟩
  · rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  · rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))

/-- For any `x₀ ∈ ctx.S`, `x₀ + w.W₁ ∈ ctx.S_rest w.K_star`. -/
lemma fitBdry_shift_mem_S_rest {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {x₀ : ℕ} (hx₀ : x₀ ∈ ctx.S) :
    x₀ + w.W₁ ∈ ctx.S_rest w.K_star := by
  unfold CaseIICtx.S_rest
  rw [mem_finsetAdd_iff]
  refine ⟨x₀, hx₀, w.W₁, ?_, rfl⟩
  rw [mem_achievableSet_iff]
  refine ⟨w.Ks₁, ?_, 0, Nat.zero_le _, by dsimp only [TrappedWitness.W₁]; omega⟩
  intro K hK1
  have hKe := Finset.mem_erase.mp (w.hKs₁ hK1)
  exact List.mem_toFinset.mpr (ctx.hnd.mem_erase_iff.mpr ⟨hKe.1, List.mem_toFinset.mp hKe.2⟩)

/-- For any `x₀ ∈ ctx.S`, `x₀ + w.W₁ ∈ ctx.S'`. -/
lemma fitBdry_shift_mem_S' {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {x₀ : ℕ} (hx₀ : x₀ ∈ ctx.S) :
    x₀ + w.W₁ ∈ ctx.S' :=
  (ctx.mem_S'_iff_S_rest w.hK _).mpr (Or.inl (fitBdry_shift_mem_S_rest w hx₀))

/-- Lower bound on `exactRemQKCount ctx.m w.w_star w.b_star 0 v` via `w.b'`:
for any `1 ≤ v ≤ j`, if `1 ≤ countGe w.b' j`, then
`(ctx.d + ctx.Δ_rest w.K_star - (x₀ + w.W₁)) + (countGe w.b' j -
  (if j = 1 then w.w_star else min w.w_star (gap2Q w.w_star w.b_star j))) ≤
  exactRemQKCount ctx.m w.w_star w.b_star 0 v`. -/
lemma fitBdry_exactRemQK_ge_of_b' {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {x₀ : ℕ} (hx₀ : x₀ ∈ ctx.S)
    (hb_eq : w.b = ctx.m.drop (ctx.d - x₀))
    {v j : ℕ} (_hv1 : 1 ≤ v) (hvj : v ≤ j)
    (hyj : (if j = 1 then w.w_star else min w.w_star (gap2Q w.w_star w.b_star j)) + 1 ≤
      countGe w.b' j) :
    (ctx.d + ctx.Δ_rest w.K_star - (x₀ + w.W₁)) +
      (countGe w.b' j - (if j = 1 then w.w_star else min w.w_star (gap2Q w.w_star w.b_star j))) ≤
      exactRemQKCount ctx.m w.w_star w.b_star 0 v := by
  have hx₀d := ctx.hS x₀ hx₀
  have hpos : 1 ≤ countGe w.b' j := by omega
  have hΔ_rest : ctx.Δ_rest w.K_star = w.W₁ + w.W₂ + ctx.X.card := by
    have h1 := ctx.Δ_eq_Δ_rest_add w.hK
    have h2 := w.hsumΔ
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h2 ⊢
    omega
  have hb'_cg : countGe w.b' j = countGe ctx.m j - (ctx.d - x₀ + (w.W₂ + ctx.X.card)) := by
    dsimp only [TrappedWitness.b']
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2]
  have hm_pos : 1 ≤ countGe ctx.m j := by omega
  have hj_head : j ≤ ctx.m.headD 0 := by
    rcases ctx.hm with ⟨hne, _, hanti⟩
    cases hm_c : ctx.m with
    | nil => exact absurd hm_c hne
    | cons m0 ms =>
      simp only [List.headD_cons]
      rw [hm_c] at hm_pos hanti
      rw [countGe_eq_card_fin] at hm_pos
      obtain ⟨idx, hidx⟩ := Finset.card_pos.mp hm_pos
      have hge := (Finset.mem_filter.mp hidx).2
      by_cases hi0 : idx.val = 0
      · change j ≤ (m0 :: ms)[idx.val] at hge
        simp only [hi0, List.getElem_cons_zero] at hge
        exact hge
      · have hle0 := List.pairwise_iff_getElem.mp hanti 0 idx.val (by simp) idx.isLt (by omega)
        exact le_trans hge hle0
  by_cases hj1 : j = 1
  · subst hj1
    have hv_eq : v = 1 := by omega
    subst hv_eq
    simp only [↓reduceIte] at hyj ⊢
    have hdrop := exactRemQKCount_ge_drop ctx.m ctx.hm w.w_star w.b_star 0 (v := 1)
    rw [ns_countGe_drop_antitone ctx.hm.2.2 w.w_star 1] at hdrop
    omega
  · simp only [hj1, ↓reduceIte] at hyj ⊢
    have hsub := exactRemQKCount_ge_sub ctx.m w.w_star w.b_star 0 hvj hj_head
    have hj_not0 : ¬ j ≤ 0 := by omega
    simp only [hj_not0, ↓reduceIte, Nat.sub_zero] at hsub
    omega

/-- At shift `x₀ + w.W₁ ∈ ctx.S_rest w.K_star`, whenever `1 ≤ countGe w.a' U` and
`1 ≤ countGe w.b' j - q_j` for some `j ≥ V`, `layerW (ctx.F_blue w.K_star) h` is at least
`countGe w.a' U + (countGe w.b' j - q_j) - 1`. -/
lemma fitBdry_F_blue_ge_uv {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0) {x₀ : ℕ} (hx₀ : x₀ ∈ ctx.S)
    (ha_eq : w.a = ctx.n.drop x₀) (hb_eq : w.b = ctx.m.drop (ctx.d - x₀))
    (hmt : 1 ≤ exactRemQKCount ctx.m w.w_star w.b_star 0 1)
    {h U V j : ℕ} (hh : 1 ≤ h) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hUV : U + V = h + 1) (hvj : V ≤ j)
    (hxU : 1 ≤ countGe w.a' U)
    (hyj : (if j = 1 then w.w_star else min w.w_star (gap2Q w.w_star w.b_star j)) + 1 ≤
      countGe w.b' j) :
    countGe w.a' U +
      (countGe w.b' j - (if j = 1 then w.w_star else min w.w_star (gap2Q w.w_star w.b_star j))) - 1 ≤
      layerW (ctx.F_blue w.K_star) h := by
  have hx₀d := ctx.hS x₀ hx₀
  have hΔ_rest : ctx.Δ_rest w.K_star = w.W₁ + w.W₂ + ctx.X.card := by
    have h1 := ctx.Δ_eq_Δ_rest_add w.hK; have h2 := w.hsumΔ
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h2 ⊢
    omega
  have ha'_cg : countGe w.a' U = countGe ctx.n U - (x₀ + w.W₁) := by
    dsimp only [TrappedWitness.a']
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2]
  have hm_rem_val : IsValidSeq (exactRemQK ctx.m w.w_star w.b_star ctx.k) := by
    rw [hk0]; exact isValidSeq_exactRemQK ctx.m w.w_star w.b_star 0 hmt
  have hcg_rem : countGe (exactRemQK ctx.m w.w_star w.b_star ctx.k) V =
      exactRemQKCount ctx.m w.w_star w.b_star 0 V := by
    rw [hk0]; exact countGe_exactRemQK ctx.m w.w_star w.b_star 0 hV1
  have hrem_lb := fitBdry_exactRemQK_ge_of_b' w hx₀ hb_eq hV1 hvj hyj
  have hz_mem := fitBdry_shift_mem_S_rest w hx₀
  have hge := layerW_shiftFam_ge_of_UV (k := ctx.k) ctx.hn hm_rem_val (ctx.hS_rest w.K_star) hz_mem
    hh hU1 hV1 (by omega) (by omega) (by rw [hcg_rem]; omega)
  change countGe ctx.n U + countGe (exactRemQK ctx.m w.w_star w.b_star ctx.k) V -
      (ctx.d + ctx.Δ_rest w.K_star) - 1 ≤ layerW (ctx.F_blue w.K_star) h at hge
  rw [hcg_rem] at hge
  omega

/-! ### 2. Multi-Slice `(U ≥ 2, V ≥ 2)` Obstruction & `(U ≥ 3, V ≥ 3)` Elimination -/

/-- Boundary bound `w.b_star + 1 ≤ w.w_star`. -/
lemma fitBdry_bstar_lt_wstar {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    w.b_star + 1 ≤ w.w_star := by
  have hD5 := ctx.hD5
  have hc := ctx.hcomp w.K_star w.hK
  have hb3 := htop.hbdry3 w.K_star w.hK
  have hb7 := htop.hbdry7 w.K_star w.hK
  have hcard := w.hK_card
  have hge := hc.hge
  dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at *
  by_cases h7 : ctx.D ≤ 7
  · have := hb7 h7; omega
  · omega

/-- Multi-slice obstruction consequences for `(U, V)` with `2 ≤ U, 2 ≤ V, U + V = h + 1`:
1. If `1 ≤ countGe w.a' U` and `gap2Q w.w_star w.b_star V < countGe w.b' V`, then
   `layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (U - 1) (V - 1)`.
2. If `1 ≤ countGe w.a' U`, `excessSum w.a' ≤ w.w_star - 2`, and `3 ≤ U ∧ 3 ≤ V`, then
   `layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (U - 1) (V - 1)` unconditionally! -/
lemma fitBdry_oneFit_multi_tau_ge {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hEa_le : excessSum w.a' ≤ w.w_star - 2)
    {h U V : ℕ} (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (_hUV : U + V = h + 1)
    (hle : layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1))
    (hxU : 1 ≤ countGe w.a' U) :
    (gap2Q w.w_star w.b_star V < countGe w.b' V →
      layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (U - 1) (V - 1)) ∧
    (3 ≤ U → 3 ≤ V →
      layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (U - 1) (V - 1)) := by
  have hKcard := w.hK_card
  have hb_lt : w.b_star + 1 ≤ w.w_star := fitBdry_bstar_lt_wstar htop w
  have hb_deg : ∑ x ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ w.b_star := w.hbstar_deg
  have hbcap_le : noTrigBCap w.b_star U V ≤ w.b_star := by
    unfold noTrigBCap; split_ifs <;> omega
  constructor
  · intro hy_gt
    set Cap0 := starPackCapGe w.b' V (w.K_star.card - 0 + (noTrigBCap w.b_star U V - 0))
    have hCap0_div : Cap0 ≤ (w.K_star.card + noTrigBCap w.b_star U V) / (V + 1) := by
      simpa [Cap0] using starPackCapGe_le_div w.b' V (w.K_star.card + noTrigBCap w.b_star U V)
    have hCap0_q : Cap0 ≤ gap2Q w.w_star w.b_star V := by
      unfold gap2Q
      exact le_trans hCap0_div (Nat.div_le_div_right (by omega))
    have hq_le_w : gap2Q w.w_star w.b_star V ≤ w.w_star := by
      unfold gap2Q
      have h3 : (2 * w.w_star + 1 + w.b_star) / (V + 1) ≤ (2 * w.w_star + 1 + w.b_star) / 3 :=
        Nat.div_le_div_left (by omega) (by decide)
      omega
    have hl43 := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) hb_deg (by omega) hV2 (Nat.zero_le _) (lt_of_le_of_lt hCap0_q hy_gt)
      (by change 0 < countGe w.a' U; omega)
    dsimp only at hl43
    change countGe w.a' U + countGe w.b' V ≤ Cap0 + 0 + 1 + tauAB ctx.H (U - 1) (V - 1) at hl43
    omega
  · intro hU3 hV3
    have hmul := mul_countGe_le_excessSum w.ha' hU2
    have h2xU : 2 * countGe w.a' U ≤ w.w_star - 2 := by
      have : 2 * countGe w.a' U ≤ (U - 1) * countGe w.a' U := Nat.mul_le_mul_right _ (by omega)
      omega
    set t₀ := countGe w.a' U - 1
    have ht₀_le : t₀ ≤ w.K_star.card := by omega
    set Cap := starPackCapGe w.b' V (w.K_star.card - t₀ + (noTrigBCap w.b_star U V - t₀))
    have hCap_div : Cap ≤ (w.K_star.card - t₀ + (noTrigBCap w.b_star U V - t₀)) / (V + 1) :=
      starPackCapGe_le_div w.b' V _
    have hCap_4 : Cap ≤ (2 * w.w_star + 1 - t₀ + (w.b_star - t₀)) / 4 := by
      refine le_trans hCap_div (le_trans (Nat.div_le_div_left (by omega : 4 ≤ V + 1) (by decide : 0 < 4)) ?_)
      exact Nat.div_le_div_right (by omega)
    have hCap_sum : Cap + t₀ + 1 ≤ w.w_star := by
      dsimp only [t₀] at hCap_4 ⊢; omega
    by_cases hgt : Cap < countGe w.b' V
    · have hl43 := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
        (X := ctx.X) hb_deg (by omega) hV2 ht₀_le hgt
        (by change t₀ < countGe w.a' U; omega)
      dsimp only at hl43
      change countGe w.a' U + countGe w.b' V ≤ Cap + t₀ + 1 + tauAB ctx.H (U - 1) (V - 1) at hl43
      omega
    · omega

/-- Also for `3 ≤ U` and `V = 2`, whenever `ctx.D + 1 ≤ w.w_star`, `1 ≤ countGe w.a' U`,
and `excessSum w.a' ≤ w.w_star - 2`, we have `layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (U - 1) 1`. -/
lemma fitBdry_oneFit_U_ge3_V2_tau_ge {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hw_gt_D : ctx.D + 1 ≤ w.w_star)
    (hEa_le : excessSum w.a' ≤ w.w_star - 2)
    {h U : ℕ} (hU3 : 3 ≤ U) (_hUV : U + 2 = h + 1)
    (hle : layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' 2 - 1))
    (hxU : 1 ≤ countGe w.a' U) :
    layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (U - 1) 1 := by
  have hKcard := w.hK_card
  have hb3 := htop.hbdry3 w.K_star w.hK
  have hb_deg : ∑ x ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ w.b_star := w.hbstar_deg
  have hbcap_le : noTrigBCap w.b_star U 2 ≤ w.b_star := by
    unfold noTrigBCap; split_ifs <;> omega
  have hmul := mul_countGe_le_excessSum w.ha' (by omega : 2 ≤ U)
  have h2xU : 2 * countGe w.a' U ≤ w.w_star - 2 := by
    have : 2 * countGe w.a' U ≤ (U - 1) * countGe w.a' U := Nat.mul_le_mul_right _ (by omega)
    omega
  set t₀ := countGe w.a' U - 1
  have ht₀_le : t₀ ≤ w.K_star.card := by omega
  set Cap := starPackCapGe w.b' 2 (w.K_star.card - t₀ + (noTrigBCap w.b_star U 2 - t₀))
  have hCap_div : Cap ≤ (2 * w.w_star + 1 - t₀ + (w.b_star - t₀)) / 3 := by
    refine le_trans (starPackCapGe_le_div w.b' 2 _) ?_
    exact Nat.div_le_div_right (by omega)
  have hCap_sum : Cap + t₀ + 1 ≤ w.w_star := by
    dsimp only [TrappedWitness.b_star] at hCap_div ⊢
    dsimp only [t₀] at hCap_div ⊢
    omega
  by_cases hgt : Cap < countGe w.b' 2
  · have hl43 := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) hb_deg (by omega) (by decide : 2 ≤ 2) ht₀_le hgt
      (by change t₀ < countGe w.a' U; omega)
    dsimp only at hl43
    change countGe w.a' U + countGe w.b' 2 ≤ Cap + t₀ + 1 + tauAB ctx.H (U - 1) 1 at hl43
    omega
  · omega

/-- Pure-`ℕ` closure for `r = 2, ℓ₀ = 2, y₂ ≤ gap2Q w bstar 2` (`t ≤ w`, `w ≥ D + 1`),
combining `peelDrop_M1_blue_tight`, `fitBdry_oneFit_eb1`, `fitBdry_S_bdry_bound`, and
`degree_peel_sum_M1_plus_tau11` in subtraction-free additive form. -/
lemma fitBdry_r2_l02_yle_arith
    {D w bstar Bonus s t y2 Eb Ea x2 x3 S_x4 cap s1 s2 eH : ℕ}
    (_hD5 : 5 ≤ D) (hw : D + 1 ≤ w) (hb3 : 3 * bstar + 1 ≤ D)
    (hBonus1 : 1 ≤ Bonus)
    (_hs2 : 2 ≤ s) (_hs_le : s ≤ w) (ht_le : t ≤ w) (hy2_t : y2 ≤ t)
    (hy2_q : 3 * y2 ≤ 2 * w + 1 + bstar)
    (hcap_le : 1 ≤ x2 → x2 ≤ bstar → 3 * cap + 2 * x2 ≤ 2 * w + 3 + bstar)
    (hcap_ge : 1 ≤ x2 → x2 ≤ bstar → 2 * w + 3 + bstar ≤ 3 * cap + 2 * x2 + 2)
    (hcap_le0 : 1 ≤ x2 → bstar + 1 ≤ x2 → 3 * cap + x2 ≤ 2 * w + 2)
    (hcap_ge0 : 1 ≤ x2 → bstar + 1 ≤ x2 → 2 * w + 2 ≤ 3 * cap + x2 + 2)
    (hs1_le : 3 * s1 + 1 ≤ s)
    (hs2_le : 3 * s2 + s ≤ 2 * w + 2)
    (_hnotfit : 2 * w + 2 ≤ 2 * t + Eb) (hy2_Eb : y2 ≤ Eb)
    (hEa_le : s + Ea ≤ w) (hD_Ea : 3 * bstar ≤ Ea + 1) (hx_sum : x2 + x3 + S_x4 ≤ Ea)
    (hx2_s : x2 ≤ s) (hx3_2 : x3 ≤ x2)
    {f1 f2 f3 S_f4 S_tau4 tau0_2 tau0_3 tau11 : ℕ}
    (hf1 : f1 = 0 ∨ f1 + w + 1 ≤ s + t)
    (hf2 : f2 = 0 ∨ f2 + w + 1 ≤ s + y2)
    (hf3 : (f3 ≤ tau0_3 ∧ f3 ≤ x2) ∨ f3 = 0 ∨ f3 + w + 1 ≤ x2 + y2)
    (hf3_pos_of_hi : x3 + y2 ≤ w + 1 → 1 ≤ f3 ∧ f3 + w + 1 ≤ x2 + y2)
    (hSf4_tau : x3 + y2 ≤ w + 1 → S_f4 ≤ S_tau4 ∧ S_f4 ≤ S_x4)
    (hSf4_sum : w + 2 ≤ x3 + y2 → S_f4 + w + 1 ≤ x3 + y2 + S_x4)
    (htau0 : y2 + Ea + 2 * s ≤ 2 * w + 2 + tau0_2)
    (htau0_S : bstar + 1 ≤ s → y2 ≤ s1 + s2 + tau0_2)
    (hpeel : 2 * t + Eb + 2 * s + tau0_2 + tau0_3 + S_tau4 ≤ 2 * w + 3 + 2 * eH)
    (heb1 : s + Ea + t + Eb ≤ 2 * w + 1 + eH)
    (htau11 : 1 ≤ x2 → cap + 1 ≤ y2 → y2 ≤ cap + tau11) :
    f1 + f2 + f3 + S_f4 ≤ eH + Bonus ∨
    (x3 + y2 ≤ w + 1 ∧ f2 + f3 + 1 ≤ tau0_2 + tau11 + Bonus) := by
  by_cases hgoal : f1 + f2 + f3 + S_f4 ≤ eH + Bonus
  · exact Or.inl hgoal
  have hbw : 3 * bstar + 2 ≤ w := by omega
  have h_peel_c : 2 * t + Eb + 2 * s + tau0_2 + tau0_3 + S_tau4 + 2 * Bonus + 1 ≤
      2 * (f1 + f2 + f3 + S_f4) + 2 * w + 3 := by omega
  have h_eb1_c : s + Ea + t + Eb + Bonus + 1 ≤ f1 + f2 + f3 + S_f4 + 2 * w + 1 := by omega
  clear _hD5 hw hb3 hgoal hpeel heb1 _hs_le _hs2 _hnotfit
  by_cases hx3_hi : x3 + y2 ≤ w + 1
  · obtain ⟨hS_tau, hS_x4⟩ := hSf4_tau hx3_hi
    obtain ⟨hf3_ge1, hf3_pos⟩ := hf3_pos_of_hi hx3_hi
    clear hSf4_tau hSf4_sum hf3_pos_of_hi hf3 hf3_ge1
    have hx2_pos : 1 ≤ x2 := by omega
    have hf2' : f2 + w + 1 ≤ s + y2 := by rcases hf2 with rfl | h <;> omega
    have hf1' : f1 + w + 1 ≤ s + t := by rcases hf1 with rfl | h <;> omega
    clear hf1 hf2
    have h_peel_f23 : y2 + tau0_2 + 2 * Bonus ≤ 2 * (f2 + f3) + S_f4 := by omega
    clear hf1' h_peel_c h_eb1_c hy2_Eb hy2_t ht_le hS_tau
    have hx2_Ea : x2 + S_f4 ≤ Ea := by omega
    clear hx_sum hx3_2 hx3_hi hS_x4
    right; refine ⟨by omega, ?_⟩
    by_cases hbx2 : x2 ≤ bstar
    · have hcl := hcap_le hx2_pos hbx2; have hcg := hcap_ge hx2_pos hbx2
      clear hcap_le hcap_ge hcap_le0 hcap_ge0
      by_cases hbs : bstar + 1 ≤ s
      · have hts := htau0_S hbs; clear htau0_S
        by_cases hc : cap + 1 ≤ y2
        · have ht11 := htau11 hx2_pos hc; clear htau11; omega
        · exfalso; clear htau11; omega
      · clear htau0_S hs1_le hs2_le
        by_cases hc : cap + 1 ≤ y2
        · have ht11 := htau11 hx2_pos hc; clear htau11; omega
        · exfalso; clear htau11; omega
    · have hcl := hcap_le0 hx2_pos (by omega); have hcg := hcap_ge0 hx2_pos (by omega)
      have hts := htau0_S (by omega)
      clear hcap_le hcap_ge hcap_le0 hcap_ge0 htau0_S
      by_cases hc : cap + 1 ≤ y2
      · have ht11 := htau11 hx2_pos hc; clear htau11; omega
      · exfalso; clear htau11; omega
  · exfalso
    have h1 : f1 + w + 1 ≤ s + t := by rcases hf1 with rfl | h <;> omega
    have h2 : f2 + w + 1 ≤ s + y2 := by rcases hf2 with rfl | h <;> omega
    have h4 : S_f4 + w + 1 ≤ x3 + y2 + S_x4 := hSf4_sum (by omega)
    rcases hf3 with ⟨hf3_t, hf3_x⟩ | hf3_rest
    · have h_comb1 : tau0_2 + 2 * Bonus + 4 * w + 4 ≤
          2 * s + x2 + 2 * x3 + 2 * S_x4 + 3 * y2 := by omega
      clear hf1 hf2 hf3_t hf3_x hf3_pos_of_hi h1 h2 h4 h_peel_c h_eb1_c hSf4_tau hSf4_sum
        htau11 hcap_le hcap_ge hcap_le0 hcap_ge0 hy2_Eb hy2_t ht_le
        htau0_S hs1_le hs2_le
      omega
    · have h3 : f3 + w + 1 ≤ x2 + y2 := by rcases hf3_rest with rfl | h <;> omega
      have h_comb : tau0_2 + 2 * Bonus + 6 * w + 6 ≤
          2 * s + 2 * x2 + 2 * x3 + 2 * S_x4 + 5 * y2 := by omega
      clear hf1 hf2 hf3_rest hf3_pos_of_hi h1 h2 h3 h4 h_peel_c h_eb1_c hSf4_tau hSf4_sum
        htau11 hcap_le hcap_ge hcap_le0 hcap_ge0 hy2_Eb hy2_t ht_le
      by_cases hbs : bstar + 1 ≤ s
      · have hts := htau0_S hbs; clear htau0_S; omega
      · clear htau0_S hs1_le hs2_le; omega

/-- Companion pure-`ℕ` closure for `r = 2, ℓ₀ = 2, y₂ ≤ gap2Q w bstar 2` when
`countGe w.a' (D - 1) = 0` (`3 * bstar > Ea + 1`, so `1 ≤ bstar`, `2 ≤ Bonus`, and
`fk D + 1 ≤ t`): `zero_bstar_mega_bound` at `r = 2` + `fitBdry_U_bound` closes directly! -/
lemma fitBdry_r2_l02_Ea_small_arith
    {D w bstar Bonus s t y2 Ea eH fk1 fk2 S_fk3D1 fkD : ℕ}
    (hb3 : 3 * bstar + 1 ≤ D) (_hw : D + 1 ≤ w)
    (hBonus2 : 2 ≤ Bonus)
    (_hs2 : 2 ≤ s) (hs_le : s ≤ w) (ht_le : t ≤ w)
    (hEa_small : Ea + 2 ≤ 3 * bstar)
    (hfk1 : fk1 + 1 ≤ s + t)
    (hfk2 : fk2 + 1 ≤ s + y2)
    (hS_mid : S_fk3D1 + (D - 3) ≤ Ea + (D - 3) * t)
    (hfkD : fkD + 1 ≤ t)
    (hmega2 : 2 * (t + y2) + Ea ≤ 2 * eH + 4 * (w - s) + 5) :
    fk1 + fk2 + S_fk3D1 + fkD ≤ D * w + eH + Bonus := by
  by_contra hnot
  have h1 : 2 * (D * w + eH + Bonus) + 2 ≤ 2 * (fk1 + fk2 + S_fk3D1 + fkD) := by omega
  have h_sub_mid : S_fk3D1 + (D - 3) + 3 * w ≤ Ea + D * w := by
    have ht_mul : (D - 3) * t ≤ (D - 3) * w := Nat.mul_le_mul_left _ ht_le
    have : (D - 3) * w + 3 * w = D * w := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  clear hS_mid hnot _hs2 _hw
  omega

/-! ### 3. Subset Antitone Sum, Abel Decomposition, & Telescoping Helpers -/

lemma sum_antitone_subset_le_Icc_u2 {S : Finset ℕ} {r : ℕ} {g : ℕ → ℕ}
    (hS1 : ∀ h ∈ S, 1 ≤ h) (hcard : S.card ≤ r)
    (hant : ∀ i j, 1 ≤ i → i ≤ j → g j ≤ g i) :
    ∑ h ∈ S, g h ≤ ∑ j ∈ Finset.Icc 1 r, g j := by
  have hS_eq : ∑ h ∈ S, g h = ∑ i : Fin S.card, g ((S.orderEmbOfFin rfl) i) := by
    rw [← Finset.sum_coe_sort S g]
    exact (Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv (fun x => g x.1)).symm
  have hIcc_eq : ∑ j ∈ Finset.Icc 1 S.card, g j = ∑ i : Fin S.card, g (i.val + 1) := by
    refine Finset.sum_bij (fun j hj => ⟨j - 1, by
        have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j1 hj1 j2 hj2 heq => by
        have h1 := (Finset.mem_Icc.mp hj1).1; have h2 := (Finset.mem_Icc.mp hj2).1
        have := congrArg Fin.val heq; dsimp only at this; omega)
      (fun i _ => ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Fin.ext (Nat.add_sub_cancel i.val 1)⟩)
      (fun j hj => by
        have h1 := (Finset.mem_Icc.mp hj).1
        exact congrArg g (by dsimp only; omega))
  have hpos_emb : ∀ (m : ℕ) (hm : m < S.card), m + 1 ≤ (S.orderEmbOfFin rfl) ⟨m, hm⟩ := fun m => by
    induction m with
    | zero => intro hm; exact hS1 _ (Finset.orderEmbOfFin_mem S rfl _)
    | succ m' ih =>
      intro hm
      have hlt : (⟨m', by omega⟩ : Fin S.card) < ⟨m' + 1, hm⟩ := Fin.mk_lt_mk.mpr (by omega)
      have h1 := (S.orderEmbOfFin rfl).strictMono hlt
      have h2 := ih (by omega)
      omega
  rw [hS_eq]
  calc ∑ i : Fin S.card, g ((S.orderEmbOfFin rfl) i)
      ≤ ∑ i : Fin S.card, g (i.val + 1) := Finset.sum_le_sum (fun i _ =>
          hant _ _ (by omega) (hpos_emb i.val i.isLt))
    _ = ∑ j ∈ Finset.Icc 1 S.card, g j := hIcc_eq.symm
    _ ≤ ∑ j ∈ Finset.Icc 1 r, g j :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hcard)

lemma abel_on_subset_u2 {D : ℕ} (hD1 : 1 ≤ D) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 D)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ J, 1 ≤ u h ∧ u h ≤ D ∧ 1 ≤ v h ∧ v h ≤ D ∧ u h + v h = h + 1)
    (x y : ℕ → ℕ)
    (hx_ant : ∀ k, 1 ≤ k → k ≤ D → x (k + 1) ≤ x k) (hx0 : x 0 = 0) (hx_gt : ∀ j, D < j → x j = 0)
    (hy_ant : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ D → y (ℓ + 1) ≤ y ℓ) (hy0 : y 0 = 0) (hy_gt : ∀ j, D < j → y j = 0) :
    let Pa : ℕ → ℕ := fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
    let Pb : ℕ → ℕ := fun ℓ => (J.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
    let Ma := (Finset.Icc 1 D).sup (fun k => Pa k - k)
    let Mb := (Finset.Icc 1 D).sup (fun ℓ => Pb ℓ - ℓ)
    let Abad := ∑ k ∈ (Finset.Icc 1 D).filter (fun k => Pa k - k < Ma), (x k - x (k + 1))
    Ma + Mb ≤ J.card - 1 ∧
    (∑ h ∈ J, (x (u h) + y (v h))) + Abad ≤
      Ma * x 1 + Mb * y 1 + (∑ k ∈ Finset.Icc 1 D, x k) + (∑ ℓ ∈ Finset.Icc 1 D, y ℓ) := by
  intro Pa Pb Ma Mb Abad
  have hMsum : Ma + Mb ≤ J.card - 1 := by
    obtain ⟨k0, hk0, hMa_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 D)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD1⟩⟩ (fun k => Pa k - k)
    obtain ⟨ℓ0, hℓ0, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 D)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD1⟩⟩ (fun ℓ => Pb ℓ - ℓ)
    change Ma = Pa k0 - k0 at hMa_eq
    change Mb = Pb ℓ0 - ℓ0 at hMb_eq
    have hpref := gap2_prefix_sum_le (D := D) (a1 := D) (b1 := D) (δ := 0) J hJ u v
      (fun h hh => Or.inr (Or.inr (by have := (huv h hh).2.2.2.2; omega)))
      (Finset.mem_Icc.mp hk0).2 (Finset.mem_Icc.mp hℓ0).2
    change Pa k0 + Pb ℓ0 ≤ J.card + (k0 + ℓ0 - 1 - 0) at hpref
    have hPaJ : Pa k0 ≤ J.card := Finset.card_filter_le ..
    have hPbJ : Pb ℓ0 ≤ J.card := Finset.card_filter_le ..
    have hk01 := (Finset.mem_Icc.mp hk0).1; have hℓ01 := (Finset.mem_Icc.mp hℓ0).1
    omega
  have hsum_a : (∑ h ∈ J, x (u h)) + Abad ≤ Ma * x 1 + ∑ k ∈ Finset.Icc 1 D, x k := by
    rw [gap2_sum_x_at_u_eq J u hx_ant hx0 hx_gt]
    change (∑ k ∈ Finset.Icc 1 D, Pa k * (x k - x (k + 1))) + Abad ≤
      Ma * x 1 + ∑ k ∈ Finset.Icc 1 D, x k
    have h1 := gap2_sum_P_le_excess_add_S Pa hx_ant (hx_gt (D + 1) (by omega))
    have h2 := gap2_sum_excess_add_bad_le (a1 := D) (M := Ma) (x := x) (P := Pa)
      (fun k hk => Finset.le_sup (f := fun j => Pa j - j) hk) hx_ant (hx_gt (D + 1) (by omega))
    change (∑ k ∈ Finset.Icc 1 D, (Pa k - k) * (x k - x (k + 1))) + Abad ≤ Ma * x 1 at h2
    omega
  have hsum_b : ∑ h ∈ J, y (v h) ≤ Mb * y 1 + ∑ ℓ ∈ Finset.Icc 1 D, y ℓ := by
    rw [gap2_sum_x_at_u_eq J v hy_ant hy0 hy_gt]
    change ∑ ℓ ∈ Finset.Icc 1 D, Pb ℓ * (y ℓ - y (ℓ + 1)) ≤
      Mb * y 1 + ∑ ℓ ∈ Finset.Icc 1 D, y ℓ
    have h1 := gap2_sum_P_le_excess_add_S Pb hy_ant (hy_gt (D + 1) (by omega))
    have h2 := gap2_sum_excess_add_bad_le (a1 := D) (M := Mb) (x := y) (P := Pb)
      (fun ℓ hℓ => Finset.le_sup (f := fun j => Pb j - j) hℓ) hy_ant (hy_gt (D + 1) (by omega))
    omega
  rw [Finset.sum_add_distrib]
  exact ⟨hMsum, by omega⟩

lemma goal_of_sum_fk_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hsum : ∑ h ∈ Finset.Icc 1 ctx.D, (layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card)) ≤
      ctx.D * w.w_star + ctx.H.edgeSet.ncard + ctx.Bonus) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  set Δ' := w.W₁ + w.W₂ + ctx.X.card
  have hsumΔ : Δ' + w.w_star = ctx.Δ := by
    have h1 := w.hsumΔ
    dsimp only [Δ', TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h1 ⊢
    omega
  have hper : ∀ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ Δ' + (layerW ctx.F h - Δ') :=
    fun _ _ => by omega
  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
      ctx.D * Δ' + ∑ h ∈ Finset.Icc 1 ctx.D, (layerW ctx.F h - Δ') := by
    calc ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 ctx.D, (Δ' + (layerW ctx.F h - Δ')) := Finset.sum_le_sum hper
      _ = ctx.D * Δ' + ∑ h ∈ Finset.Icc 1 ctx.D, (layerW ctx.F h - Δ') := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hD_mul : ctx.D * Δ' + ctx.D * w.w_star = ctx.D * ctx.Δ := by
    rw [← Nat.mul_add, hsumΔ]
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  omega

lemma sum_f4_telescoping_le {D w y2 : ℕ} (hD5 : 5 ≤ D) (hy2_w : y2 ≤ w)
    (f x : ℕ → ℕ) (v : ℕ → ℕ)
    (hx_ant : ∀ i j, 3 ≤ i → i ≤ j → x j ≤ x i)
    (hx3_big : w + 2 ≤ x 3 + y2)
    (hv_12 : ∀ h ∈ Finset.Icc 4 D, v h = 1 ∨ v h = 2)
    (hf_v1 : ∀ h ∈ Finset.Icc 4 D, v h = 1 → f h ≤ x h)
    (hf_v2 : ∀ h ∈ Finset.Icc 4 D, v h = 2 → f h = 0 ∨ f h + w + 1 ≤ x (h - 1) + y2) :
    (∑ h ∈ Finset.Icc 4 D, f h) + w + 1 ≤ x 3 + y2 + ∑ k ∈ Finset.Icc 4 D, x k := by
  suffices hmain : ∀ m, 3 ≤ m → m ≤ D →
      ((∀ h ∈ Finset.Icc 4 m, v h = 1) ∧ ∑ h ∈ Finset.Icc 4 m, f h ≤ ∑ k ∈ Finset.Icc 4 m, x k) ∨
      ((∃ h ∈ Finset.Icc 4 m, v h = 2) ∧
        (∑ h ∈ Finset.Icc 4 m, f h) + (w + 1 - y2) ≤ x 3 + ∑ k ∈ Finset.Icc 4 (m - 1), x k) by
    rcases hmain D (by omega) le_rfl with ⟨_, h1⟩ | ⟨_, h2⟩
    · omega
    · have hsub : ∑ k ∈ Finset.Icc 4 (D - 1), x k ≤ ∑ k ∈ Finset.Icc 4 D, x k :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
      omega
  intro m hm3
  induction m, hm3 using Nat.le_induction with
  | base =>
    intro _
    left
    have hemp : Finset.Icc 4 3 = ∅ := by decide
    rw [hemp]; simp
  | succ m hm3 ih =>
    intro hm1D
    have hmD : m ≤ D := by omega
    have hnot_in_m : m + 1 ∉ Finset.Icc 4 m := by simp
    have hsplit_f : ∑ h ∈ Finset.Icc 4 (m + 1), f h = (∑ h ∈ Finset.Icc 4 m, f h) + f (m + 1) := by
      have : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert hnot_in_m, add_comm]
    have hsplit_x : ∑ k ∈ Finset.Icc 4 (m + 1), x k = (∑ k ∈ Finset.Icc 4 m, x k) + x (m + 1) := by
      have : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert hnot_in_m, add_comm]
    have hm1_in : m + 1 ∈ Finset.Icc 4 D := Finset.mem_Icc.mpr ⟨by omega, hm1D⟩
    rcases ih hmD with ⟨hall1, hsum1⟩ | ⟨hex2, hsum2⟩
    · rcases hv_12 (m + 1) hm1_in with hv1 | hv2
      · left
        refine ⟨fun h hh => ?_, ?_⟩
        · by_cases heq : h = m + 1
          · exact heq ▸ hv1
          · have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
            exact hall1 h (Finset.mem_Icc.mpr ⟨hh1, by omega⟩)
        · have hfm1 := hf_v1 (m + 1) hm1_in hv1
          rw [hsplit_f, hsplit_x]; omega
      · right
        refine ⟨⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hv2⟩, ?_⟩
        rw [Nat.add_sub_cancel, hsplit_f]
        rcases hf_v2 (m + 1) hm1_in hv2 with hf0 | hfb
        · omega
        · by_cases hm_eq3 : m = 3
          · subst hm_eq3
            have hemp : Finset.Icc 4 3 = ∅ := by decide
            rw [hemp, Finset.sum_empty, zero_add]
            have hx3_eq : 3 + 1 - 1 = 3 := by decide
            rw [hx3_eq] at hfb
            omega
          · have hm4 : 4 ≤ m := by omega
            have hnot_m : m ∉ Finset.Icc 4 (m - 1) := by simp; omega
            have hsplit_m_f : ∑ h ∈ Finset.Icc 4 m, f h = (∑ h ∈ Finset.Icc 4 (m - 1), f h) + f m := by
              have : Finset.Icc 4 m = insert m (Finset.Icc 4 (m - 1)) := by
                ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [this, Finset.sum_insert hnot_m, add_comm]
            have hsplit_m_x : ∑ k ∈ Finset.Icc 4 m, x k = (∑ k ∈ Finset.Icc 4 (m - 1), x k) + x m := by
              have : Finset.Icc 4 m = insert m (Finset.Icc 4 (m - 1)) := by
                ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [this, Finset.sum_insert hnot_m, add_comm]
            have hpref_le : ∑ h ∈ Finset.Icc 4 (m - 1), f h ≤ ∑ k ∈ Finset.Icc 4 (m - 1), x k :=
              Finset.sum_le_sum (fun h hh => by
                have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
                have hh4m : h ∈ Finset.Icc 4 m := Finset.mem_Icc.mpr ⟨hh1, by omega⟩
                exact hf_v1 h (Finset.mem_Icc.mpr ⟨hh1, by omega⟩) (hall1 h hh4m))
            have hfm_le : f m ≤ x 3 :=
              le_trans (hf_v1 m (Finset.mem_Icc.mpr ⟨hm4, hmD⟩) (hall1 m (Finset.mem_Icc.mpr ⟨hm4, le_rfl⟩)))
                (hx_ant 3 m le_rfl (by omega))
            have hxm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
            rw [hxm1] at hfb
            rw [hsplit_m_f, hsplit_m_x]
            omega
    · right
      rcases hex2 with ⟨h₂, hh₂, hv₂⟩
      have hh₂_1 := (Finset.mem_Icc.mp hh₂).1; have hh₂_2 := (Finset.mem_Icc.mp hh₂).2
      refine ⟨⟨h₂, Finset.mem_Icc.mpr ⟨hh₂_1, by omega⟩, hv₂⟩, ?_⟩
      have hm4 : 4 ≤ m := by omega
      have hnot_m : m ∉ Finset.Icc 4 (m - 1) := by simp; omega
      have hsplit_xm : ∑ k ∈ Finset.Icc 4 m, x k = (∑ k ∈ Finset.Icc 4 (m - 1), x k) + x m := by
        have : Finset.Icc 4 m = insert m (Finset.Icc 4 (m - 1)) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [this, Finset.sum_insert hnot_m, add_comm]
      rw [Nat.add_sub_cancel, hsplit_f, hsplit_xm]
      rcases hv_12 (m + 1) hm1_in with hv1 | hv2
      · have hfm1 : f (m + 1) ≤ x m :=
          le_trans (hf_v1 (m + 1) hm1_in hv1) (hx_ant m (m + 1) (by omega) (by omega))
        omega
      · rcases hf_v2 (m + 1) hm1_in hv2 with hf0 | hfb
        · omega
        · rw [Nat.add_sub_cancel] at hfb; omega

end Erdos561
