module

public import Erdos561.Gap2.CaseII.Gap2CaseIIGoldenPeel

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

private lemma le_headD_of_countGe_pos_mc {l : List ℕ} (hl : IsValidSeq l) {u : ℕ}
    (hpos : 1 ≤ countGe l u) : u ≤ l.headD 0 := by
  by_contra hgt; push Not at hgt
  have h0 : countGe l u = 0 := by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hi0 : l[i] ≤ l[0]'(isValidSeq_length_pos hl) :=
      isValidSeq_antitone hl
        (show (⟨0, isValidSeq_length_pos hl⟩ : Fin l.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hhd : l.headD 0 = l[0]'(isValidSeq_length_pos hl) := by
      cases l with
      | nil => exact absurd rfl hl.1
      | cons _ _ => rfl
    omega
  omega

private lemma exactRemQKCount_ge_sub_k0 {l : List ℕ} (hl : IsValidSeq l) {w b u : ℕ}
    (hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (hu1 : 1 ≤ u) (hu_hd : u ≤ l.headD 0) :
    countGe l u - (if u = 1 then w else gap2Q w b u) ≤ exactRemQKCount l w b 0 u := by
  by_cases hu : u = 1
  · rw [if_pos hu, hu]
    have h2 := exactRemQKCount_ge_drop l hl w b 0 (v := 1)
    rwa [ns_countGe_drop_antitone hl.2.2] at h2
  · rw [if_neg hu]
    have h1 := exactRemQKCount_ge_sub l w b 0 (v := u) le_rfl hu_hd
    have hq : gap2Q w b u ≤ w := le_of_lt (gap2Q_lt_w (w := w) (bstar := b) hw3 h3b (by omega))
    simp only [Nat.sub_zero] at h1
    rwa [if_neg (by omega), Nat.min_eq_right hq] at h1

private lemma witness_yt_mem_S_rest (ctx : CaseIICtx) {K_max : Finset (Fin ctx.N)}
    {h : ℕ} (w : TrappedWitness ctx h) (hK_eq : w.K_star = K_max)
    {x : ℕ} (hxS : x ∈ ctx.S) : x + w.W₁ ∈ ctx.S_rest K_max := by
  unfold CaseIICtx.S_rest; rw [mem_finsetAdd_iff]
  refine ⟨x, hxS, w.W₁, ?_, rfl⟩
  rw [mem_achievableSet_iff]
  refine ⟨w.Ks₁, ?_, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
  intro K hKm
  have hKe := w.hKs₁ hKm
  rw [hK_eq, Finset.mem_erase, List.mem_toFinset] at hKe
  exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr hKe)

/-- Nuclear `F_red K_max` below-`h_trig` surplus lemma (`w_trig.u ≤ h ≤ h_trig`). -/
lemma fred_layerW_ge_of_u_le (ctx : CaseIICtx) (hk0 : ctx.k = 0)
    {K_max : Finset (Fin ctx.N)} (hK_max : K_max ∈ ctx.Ks)
    {h_trig : ℕ} (w_trig : TrappedWitness ctx h_trig) (hK_eq : w_trig.K_star = K_max)
    (hu2 : 2 ≤ w_trig.u)
    (htrig_red : gap2Q w_trig.w_star w_trig.b_star w_trig.u < w_trig.x_u)
    {h : ℕ} (hhu : w_trig.u ≤ h) (hhh : h ≤ h_trig) :
    layerW ctx.F h_trig + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) ≤
      ctx.Δ + layerW (ctx.F_red K_max) h := by
  obtain ⟨x_t, hx_tS, c_t, hc_t, _, _, _, _, hnt_eq, hmt_eq⟩ := trappedWitness_to_UV w_trig
  have hc_t0 : c_t = 0 := by omega
  subst hc_t0
  simp only [hk0, add_zero, Nat.sub_zero] at hnt_eq hmt_eq
  set y_t := x_t + w_trig.W₁
  have hy_t : y_t ∈ ctx.S_rest K_max := witness_yt_mem_S_rest ctx w_trig hK_eq hx_tS
  have hxt_le : x_t ≤ ctx.d := ctx.hS x_t hx_tS
  have hsumΔt : w_trig.W₁ + K_max.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ := by
    have h0 := w_trig.hsumΔ
    change w_trig.W₁ + w_trig.K_star.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ at h0
    rwa [hK_eq] at h0
  have hΔ_add := ctx.Δ_eq_Δ_rest_add hK_max
  have hw_eq : w_trig.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK_eq]
  have hb_eq : w_trig.b_star = bdryDef ctx.G ctx.D K_max := by simp [TrappedWitness.b_star, hK_eq]
  have hxu_lo : 2 ≤ w_trig.x_u := by
    have := w_trig.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv_lo : 2 ≤ w_trig.y_v := w_trig.hyv_lo
  have hxu_hi : w_trig.x_u ≤ K_max.card / 2 := by
    have := w_trig.hxu_hi; rw [← hK_eq]; exact this
  have hu_hd : w_trig.u ≤ ctx.n.headD 0 :=
    le_headD_of_countGe_pos_mc ctx.hn (by omega : 1 ≤ countGe ctx.n w_trig.u)
  have hrem_ge := exactRemQKCount_ge_sub ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k le_rfl hu_hd
  have hred_pos : y_t < exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k w_trig.u := by
    rw [← hw_eq, ← hb_eq] at hrem_ge ⊢
    simp only [hk0, Nat.sub_zero] at hrem_ge ⊢
    split_ifs at hrem_ge <;> omega
  set V' := h + 1 - w_trig.u
  have huv := w_trig.huv
  have hV'1 : 1 ≤ V' := by omega
  have hV'le : V' ≤ w_trig.v := by omega
  have hm_ge : countGe ctx.m w_trig.v ≤ countGe ctx.m V' := countGe_antitone_val ctx.m hV'le
  have hblue_pos : ctx.d + ctx.Δ_rest K_max - y_t < countGe ctx.m V' := by omega
  have hdom := F_red_dominates_UV ctx hK_max hy_t hred_pos hblue_pos
    (by omega : 1 ≤ h) (by omega : 1 ≤ w_trig.u) hV'1
    (by omega : w_trig.u + V' = h + ctx.k + 1) le_rfl le_rfl
  rw [← hw_eq, ← hb_eq] at hdom
  have ⟨hWh_sub, _⟩ := w_trig.hWh_sub_Δ
  split_ifs at hdom
  · omega
  · have hsub_z : w_trig.u - ctx.k = w_trig.u := by omega
    rw [hsub_z, Nat.min_eq_right (by omega)] at hdom
    omega

/-- Companion when `w_trig.v + 1 ≤ h < w_trig.u`: setting `U' := h + 1 - w_trig.v ≥ 2`,
either `w_trig.x_u ≤ gap2Q w* b* U'` or `layerW F h_trig + (w* - gap2Q w* b* U') ≤ Δ + layerW (F_red K_max) h`. -/
lemma fred_layerW_ge_of_v_lt (ctx : CaseIICtx) (hk0 : ctx.k = 0)
    {K_max : Finset (Fin ctx.N)} (hK_max : K_max ∈ ctx.Ks)
    {h_trig : ℕ} (w_trig : TrappedWitness ctx h_trig) (hK_eq : w_trig.K_star = K_max)
    {h : ℕ} (hhv : w_trig.v + 1 ≤ h) (hhu : h < w_trig.u) :
    let U' := h + 1 - w_trig.v
    w_trig.x_u ≤ gap2Q w_trig.w_star w_trig.b_star U' ∨
      layerW ctx.F h_trig + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star U') ≤
        ctx.Δ + layerW (ctx.F_red K_max) h := by
  intro U'
  by_cases hle : w_trig.x_u ≤ gap2Q w_trig.w_star w_trig.b_star U'
  · exact Or.inl hle
  · right; push Not at hle
    obtain ⟨x_t, hx_tS, c_t, hc_t, _, _, _, _, hnt_eq, hmt_eq⟩ := trappedWitness_to_UV w_trig
    have hc_t0 : c_t = 0 := by omega
    subst hc_t0
    simp only [hk0, add_zero, Nat.sub_zero] at hnt_eq hmt_eq
    set y_t := x_t + w_trig.W₁
    have hy_t : y_t ∈ ctx.S_rest K_max := witness_yt_mem_S_rest ctx w_trig hK_eq hx_tS
    have hxt_le : x_t ≤ ctx.d := ctx.hS x_t hx_tS
    have hsumΔt : w_trig.W₁ + K_max.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ := by
      have h0 := w_trig.hsumΔ
      change w_trig.W₁ + w_trig.K_star.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ at h0
      rwa [hK_eq] at h0
    have hΔ_add := ctx.Δ_eq_Δ_rest_add hK_max
    have hw_eq : w_trig.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK_eq]
    have hb_eq : w_trig.b_star = bdryDef ctx.G ctx.D K_max := by simp [TrappedWitness.b_star, hK_eq]
    have hU'2 : 2 ≤ U' := by omega
    have hU'le : U' ≤ w_trig.u := by have := w_trig.hv1; omega
    have hn_ge : countGe ctx.n w_trig.u ≤ countGe ctx.n U' := countGe_antitone_val ctx.n hU'le
    have hxu_lo : 2 ≤ w_trig.x_u := by
      have := w_trig.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
    have hyv_lo : 2 ≤ w_trig.y_v := w_trig.hyv_lo
    have hxu_hi : w_trig.x_u ≤ K_max.card / 2 := by
      have := w_trig.hxu_hi; rw [← hK_eq]; exact this
    have hU'_hd : U' ≤ ctx.n.headD 0 :=
      le_headD_of_countGe_pos_mc ctx.hn (by omega : 1 ≤ countGe ctx.n U')
    have hrem_ge := exactRemQKCount_ge_sub ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k le_rfl hU'_hd
    have hred_pos : y_t < exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k U' := by
      rw [← hw_eq, ← hb_eq] at hrem_ge ⊢
      simp only [hk0, Nat.sub_zero] at hrem_ge ⊢
      split_ifs at hrem_ge <;> omega
    have hblue_pos : ctx.d + ctx.Δ_rest K_max - y_t < countGe ctx.m w_trig.v := by omega
    have hdom := F_red_dominates_UV ctx hK_max hy_t hred_pos hblue_pos
      (by omega : 1 ≤ h) (by omega : 1 ≤ U') w_trig.hv1 (by omega : U' + w_trig.v = h + ctx.k + 1) le_rfl le_rfl
    rw [← hw_eq, ← hb_eq] at hdom
    have ⟨hWh_sub, _⟩ := w_trig.hWh_sub_Δ
    split_ifs at hdom
    · omega
    · rw [show U' - ctx.k = U' by omega, Nat.min_eq_right (by omega)] at hdom; omega

/-- Any `h ∈ Icc 2 D \ T` trapped in `ctx.F_red K_max` lies on the `+0` shift `z₀ ∈ S_rest K_max`
with `countGe ctx.n U - z₀ ≤ (if U = 1 then w* else q_U)` and is untrapped in `ctx.F_blue K_max`. -/
lemma fred_trapped_notT_blue_dom (ctx : CaseIICtx) (hk0 : ctx.k = 0)
    {K_max : Finset (Fin ctx.N)} (hK_max : K_max ∈ ctx.Ks)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) (hnotT : h ∉ ctx.T)
    (hh_lt : ctx.Δ + layerW (ctx.F_red K_max) h < layerW ctx.F h) :
    let w := K_max.card / 2
    let b := bdryDef ctx.G ctx.D K_max
    ∃ z₀ U V : ℕ, z₀ ∈ ctx.S_rest K_max ∧ 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 ∧
      z₀ < countGe ctx.n U ∧ ctx.d + ctx.Δ - z₀ < countGe ctx.m V ∧
      layerW ctx.F h - ctx.Δ ≤ countGe ctx.n U + countGe ctx.m V - (ctx.d + ctx.Δ) - 1 ∧
      countGe ctx.n U - z₀ ≤ (if U = 1 then w else gap2Q w b U) ∧
      1 ≤ exactRemQKCount ctx.m w b ctx.k 1 ∧
      layerW ctx.F h + (if V = 1 then 0 else w - gap2Q w b V) ≤ ctx.Δ + layerW (ctx.F_blue K_max) h := by
  intro w b
  have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
  have hWh_le : layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := by
    by_contra hgt; push Not at hgt; exact hnotT (mem_trappedLayers_iff.mpr ⟨hh, hgt⟩)
  have hpos : 1 ≤ layerW ctx.F' h := by omega
  obtain ⟨z, hzS', U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS' (by omega) hpos
  change layerW ctx.F' h = countGe ctx.n U + countGe ctx.m V - (ctx.d + ctx.Δ) - 1 at hEq
  have hΔ_add := ctx.Δ_eq_Δ_rest_add hK_max
  have hz_split : z ∈ ctx.S_rest K_max ∨ ∃ z₀ ∈ ctx.S_rest K_max, z = z₀ + w := by
    unfold CaseIICtx.S' at hzS'
    rcases mem_finsetAdd_iff.mp hzS' with ⟨a, haS, t, ht_ach, rfl⟩
    rcases mem_achievableSet_iff.mp ht_ach with ⟨Ks_R, hKs_sub, r₁, hr₁, rfl⟩
    by_cases hKm : K_max ∈ Ks_R
    · right
      refine ⟨a + ((Ks_R.erase K_max).sum (fun K => K.card / 2) + r₁), ?_, ?_⟩
      · unfold CaseIICtx.S_rest; rw [mem_finsetAdd_iff]
        refine ⟨a, haS, _, ?_, rfl⟩
        rw [mem_achievableSet_iff]
        refine ⟨Ks_R.erase K_max, ?_, r₁, hr₁, rfl⟩
        intro K hK
        have hKe := Finset.mem_erase.mp hK
        exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hKe.1, List.mem_toFinset.mp (hKs_sub hKe.2)⟩)
      · have hsum := Finset.add_sum_erase Ks_R (fun K => K.card / 2) hKm
        dsimp only [w]; omega
    · left
      unfold CaseIICtx.S_rest; rw [mem_finsetAdd_iff]
      refine ⟨a, haS, _, ?_, rfl⟩
      rw [mem_achievableSet_iff]
      refine ⟨Ks_R, ?_, r₁, hr₁, rfl⟩
      intro K hK
      have hne : K ≠ K_max := fun heq => hKm (heq ▸ hK)
      exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hne, List.mem_toFinset.mp (hKs_sub hK)⟩)
  have hU_hd : U ≤ ctx.n.headD 0 := le_headD_of_countGe_pos_mc ctx.hn (by omega)
  have hV_hd : V ≤ ctx.m.headD 0 := le_headD_of_countGe_pos_mc ctx.hm (by omega)
  have hKb := ctx.hK_bounds hK_max
  have hrem_n : countGe ctx.n U - (if U = 1 then w else gap2Q w b U) ≤
      exactRemQKCount ctx.n w b ctx.k U := by
    rw [hk0]; exact exactRemQKCount_ge_sub_k0 ctx.hn hKb.2.2.1 (by dsimp only [w, b]; omega) hU1 hU_hd
  have hrem_m : countGe ctx.m V - (if V = 1 then w else gap2Q w b V) ≤
      exactRemQKCount ctx.m w b ctx.k V := by
    rw [hk0]; exact exactRemQKCount_ge_sub_k0 ctx.hm hKb.2.2.1 (by dsimp only [w, b]; omega) hV1 hV_hd
  have hq_le_w : ∀ d, 2 ≤ d → gap2Q w b d ≤ w := fun d hd =>
    le_of_lt (gap2Q_lt_w (w := w) (bstar := b) hKb.2.2.1 (by dsimp only [w, b]; omega) hd)
  rcases hz_split with hz0 | ⟨z₀, hz0, rfl⟩
  · have hA_le : countGe ctx.n U - z ≤ if U = 1 then w else gap2Q w b U := by
      by_contra hgt; push Not at hgt
      have hred_pos : z < exactRemQKCount ctx.n w b ctx.k U := by
        split_ifs at hrem_n hgt <;> omega
      have hblue_pos : ctx.d + ctx.Δ_rest K_max - z < countGe ctx.m V := by
        have := ctx.hS_rest K_max z hz0; omega
      have hdom := F_red_dominates_UV ctx hK_max hz0 hred_pos hblue_pos
        (by omega : 1 ≤ h) hU1 hV1 (by omega : U + V = h + ctx.k + 1) le_rfl le_rfl
      split_ifs at hdom
      · omega
      · have hq := hq_le_w U (by omega); rw [show U - ctx.k = U by omega, Nat.min_eq_right (by omega)] at hdom; omega
    have hz_le := ctx.hS_rest K_max z hz0
    have hblue_pos : ctx.d + ctx.Δ_rest K_max - z < exactRemQKCount ctx.m w b ctx.k V := by
      split_ifs at hrem_m <;> first | omega | (have hq := hq_le_w V (by omega); omega)
    have hmt : 1 ≤ exactRemQKCount ctx.m w b ctx.k 1 :=
      le_trans (by omega : 1 ≤ exactRemQKCount ctx.m w b ctx.k V)
        (exactRemQKCount_antitone ctx.m w b ctx.k hV1)
    have hblue_dom : layerW ctx.F h + (if V = 1 then 0 else w - gap2Q w b V) ≤
        ctx.Δ + layerW (ctx.F_blue K_max) h := by
      have hm_val := isValidSeq_exactRemQK ctx.m w b ctx.k hmt
      have hBm_rem : ctx.d + ctx.Δ_rest K_max - z < countGe (exactRemQK ctx.m w b ctx.k) V := by
        rwa [countGe_exactRemQK ctx.m w b ctx.k hV1]
      have hge := layerW_shiftFam_ge_of_UV ctx.hn hm_val (ctx.hS_rest K_max) hz0
        (by omega : 1 ≤ h) hU1 hV1 (by omega : U + V = h + ctx.k + 1) hAn hBm_rem
      change _ ≤ layerW (ctx.F_blue K_max) h at hge
      rw [countGe_exactRemQK ctx.m w b ctx.k hV1] at hge
      rw [hk0] at hrem_m hge
      split_ifs at hrem_m ⊢ <;> first | omega | (have hq := hq_le_w V (by omega); omega)
    exact ⟨z, U, V, hz0, hU1, hV1, by omega, hAn, hBm, by omega, hA_le, hmt, hblue_dom⟩
  · exfalso
    have hz0_le := ctx.hS_rest K_max z₀ hz0
    have hred_pos : z₀ < exactRemQKCount ctx.n w b ctx.k U := by
      split_ifs at hrem_n <;> first | omega | (have hq := hq_le_w U (by omega); omega)
    have hblue_pos : ctx.d + ctx.Δ_rest K_max - z₀ < countGe ctx.m V := by omega
    have hdom := F_red_dominates_UV ctx hK_max hz0 hred_pos hblue_pos
      (by omega : 1 ≤ h) hU1 hV1 (by omega : U + V = h + ctx.k + 1) le_rfl le_rfl
    split_ifs at hdom
    · omega
    · have hq := hq_le_w U (by omega); rw [show U - ctx.k = U by omega, Nat.min_eq_right (by omega)] at hdom; omega

/-- `M = 1` + `tau_{1,1}` zero-skip closure wrapper on `ctx.F'` (`slack = 1`). -/
theorem trig_close_M1_tau11_zero (ctx : CaseIICtx)
    (hzo2 : IsZOCovered ctx 2)
    (hzo4 : ∀ h ∈ Finset.Icc 4 ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F 3 + 1 ≤ ctx.Δ + tauAB ctx.H 1 1 + ctx.Bonus) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  rcases hzo2 with ⟨α₂, β₂, hsum2, _, hW2⟩
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hzo4 h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hzo4 h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_M1_plus_tau11 (D := ctx.D) (by omega) hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo4 h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
  change layerW ctx.F' 1 + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
    (∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 1 at hpeel
  have hW1 : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have hhi_sum : ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h ≤
      (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 4 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo4 h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - 4 = ctx.D - 3 := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 + ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h := by
    have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
  have hΔ_sum : 3 * ctx.Δ + (ctx.D - 3) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : 3 + (ctx.D - 3) = ctx.D := by omega
    calc 3 * ctx.Δ + (ctx.D - 3) * ctx.Δ = (3 + (ctx.D - 3)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hW1, hW2, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]

/-- `M = 1` + `tau_{1,1}` 1-skip closure wrapper on `ctx.F'` (`s ∈ Icc 4 D`, `slack = 1`),
carrying `surpHi` surpluses on `Icc (s + 1) D`. -/
theorem trig_close_M1_tau11_skip (ctx : CaseIICtx) {s : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D)
    (hzo2 : IsZOCovered ctx 2)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 3 + layerW ctx.F s + 1 ≤
      2 * ctx.Δ + tauAB ctx.H 1 1 + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  rcases hzo2 with ⟨α₂, β₂, hsum2, _, hW2⟩
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 4 (s - 1) then (hzo_mid h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 4 (s - 1) then (hzo_mid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_M1_plus_tau11_skip (D := ctx.D) hs4 hsD hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo_mid h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc 4 (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  change layerW ctx.F' 1 + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
    (∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 1 at hpeel
  have hW1 : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have hmid_sum : ∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h ≤
      (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 4 (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo_mid h hh).choose_spec.choose_spec.2.2)
      _ = (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - 4 = s - 4 := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hni : h ∉ Finset.Icc 4 (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 +
      (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + layerW ctx.F s +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) := by
    have h1 := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := 3) (s := s) (by omega) hs4 hsD
    have h2 : Finset.Icc 1 3 = insert 1 (insert 2 {3}) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    change _ = layerW ctx.F 1 + (layerW ctx.F 2 + layerW ctx.F 3) +
      (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + layerW ctx.F s + _ at h1
    omega
  have hΔ_sum : 4 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : 4 + (s - 4) + (ctx.D - s) = ctx.D := by omega
    calc 4 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ = (4 + (s - 4) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hW1, hW2, hmid_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]

/-- General `surpLo + surpMid + surpHi` wrapper around `degree_peel_sum_skip_one` on `ctx.F_red K_max`
(with ZERO slack). -/
theorem remRed_close_skip_one_surp (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M s : ℕ} (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ ctx.D)
    (surpLo surpHi : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h + surpLo h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (αf βf : ℕ → ℕ)
    (hmid : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) ∧
      layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      αf h + βf h = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h))
    (hpay : layerW ctx.F s ≤ ctx.Δ + (∑ h ∈ Finset.Icc 1 M, surpLo h) +
      (∑ h ∈ Finset.Icc (M + 1) (s - 1), surpHi h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  have hpeel := degree_peel_sum_skip_one (D := ctx.D) hM1 hMs hsD
    hn_val ctx.hm (ctx.hS_rest K_max) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt)
    αf βf (fun h hh => ⟨(hmid h hh).1, (hmid h hh).2.1⟩) (fun h hh => (hhi h hh).1)
  change (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h) +
    (∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard at hpeel
  have hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + (∑ h ∈ Finset.Icc 1 M, surpLo h) ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc 1 M, (layerW ctx.F h + surpLo h)
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW (ctx.F_red K_max) h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmid_sum : (∑ h ∈ Finset.Icc (M + 1) (s - 1), layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (M + 1) (s - 1), surpHi h) ≤
      (s - 1 - M) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (M + 1) (s - 1), (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (M + 1) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => (hmid h hh).2.2)
      _ = (s - 1 - M) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 1) = s - 1 - M := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => (hhi h hh).2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) hM1 hMs hsD
  have hΔ_sum : M * ctx.Δ + (s - 1 - M) * ctx.Δ + ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : M + (s - 1 - M) + 1 + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + (s - 1 - M) * ctx.Δ + ctx.Δ + (ctx.D - s) * ctx.Δ
        = (M + (s - 1 - M) + 1 + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hlow_sum, hmid_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]

end

end Erdos561
