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

end

end Erdos561
