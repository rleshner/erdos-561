module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigMultiArithA
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiStage1Core

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

/-- Pure-vertex Golden Peel wrapper skipping the single layer `h_star - 1` on `ctx.F_red K_max`
(`A = Icc 1 (h_star - 2)`, `α' + β' = h_star - 1`, ZERO slack, NO ZO requirement on `Icc (h_star + 1) D`). -/
theorem remRed_close_golden_skip_prev (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {h_star α' β' : ℕ} (hh3 : 3 ≤ h_star) (hhD : h_star ≤ ctx.D)
    (hαβ : α' + β' = h_star - 1)
    (surpLo : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 (h_star - 2), layerW ctx.F h + surpLo h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (h_star + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (h_star - 1) + layerW ctx.F h_star ≤
      2 * ctx.Δ + (∑ h ∈ Finset.Icc 1 (h_star - 2), surpLo h) + tauAB ctx.H α' β' +
        (∑ h ∈ Finset.Icc (h_star + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (h_star + 1) ctx.D then (hhi h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (h_star + 1) ctx.D then (hhi h hh).choose_spec.choose else 0
  set A := Finset.Icc 1 (h_star - 2)
  have hA_sub : A ⊆ Finset.Icc 1 ctx.D := by
    intro x hx; simp only [A, Finset.mem_Icc] at hx ⊢; omega
  have hA_card : A.card = h_star - 2 := by
    dsimp only [A]; rw [Nat.card_Icc]; omega
  have hpeel := golden_peel_tauAB_tail (D := ctx.D) hn_val ctx.hm (ctx.hS_rest K_max)
    (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt) A hA_sub
    (by omega : 2 ≤ h_star) (by omega) hαβ αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  have hcoef : h_star - 1 - A.card = 1 := by omega
  rw [hcoef, one_mul] at hpeel
  change (∑ h ∈ A, layerW (ctx.F_red K_max) h) + tauAB ctx.H α' β' +
    (∑ h ∈ Finset.Icc (h_star + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard at hpeel
  have hlow_sum : (∑ h ∈ A, layerW ctx.F h) + (∑ h ∈ A, surpLo h) ≤
      (h_star - 2) * ctx.Δ + ∑ h ∈ A, layerW (ctx.F_red K_max) h := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ A, (layerW ctx.F h + surpLo h)
        ≤ ∑ h ∈ A, (ctx.Δ + layerW (ctx.F_red K_max) h) := Finset.sum_le_sum hlow
      _ = (h_star - 2) * ctx.Δ + ∑ h ∈ A, layerW (ctx.F_red K_max) h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hA_card]
  have hhi_sum : (∑ h ∈ Finset.Icc (h_star + 1) ctx.D, layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (h_star + 1) ctx.D, surpHi h) ≤
      (ctx.D - h_star) * ctx.Δ + ∑ h ∈ Finset.Icc (h_star + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (h_star + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (h_star + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - h_star) * ctx.Δ + ∑ h ∈ Finset.Icc (h_star + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (h_star + 1) = ctx.D - h_star := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ A, layerW ctx.F h) + layerW ctx.F (h_star - 1) + layerW ctx.F h_star +
      (∑ h ∈ Finset.Icc (h_star + 1) ctx.D, layerW ctx.F h) := by
    have h1 : Finset.Icc 1 ctx.D = Finset.Icc 1 h_star ∪ Finset.Icc (h_star + 1) ctx.D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have h2 : Disjoint (Finset.Icc 1 h_star) (Finset.Icc (h_star + 1) ctx.D) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have h3 : Finset.Icc 1 h_star = insert h_star (insert (h_star - 1) A) := by
      ext x; simp only [A, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_union h2, h3, Finset.sum_insert (by simp [A]; omega),
        Finset.sum_insert (by simp [A]; omega)]
    ring
  have hΔ_sum : (h_star - 2) * ctx.Δ + 2 * ctx.Δ + (ctx.D - h_star) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : (h_star - 2) + 2 + (ctx.D - h_star) = ctx.D := by omega
    calc (h_star - 2) * ctx.Δ + 2 * ctx.Δ + (ctx.D - h_star) * ctx.Δ
        = ((h_star - 2) + 2 + (ctx.D - h_star)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hlow_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]

/-- Variant of `remRed_close_topTau_skip_allM_exp` carrying middle surpluses `surpMid` on
`Icc (M + 2) (s - 1)` (used for `tauAB_le_tauAB_of_add_lt` surplus inheritance). -/
theorem remRed_close_topTau_skip_allM_exp_mid (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M s α₀ β₀ : ℕ} (hM2 : 2 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (surpLo : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h + surpLo h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (surpMid : ℕ → ℕ)
    (hmid : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
      ∃ α β, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW ctx.F h + surpMid h ≤ ctx.Δ + tauAB ctx.H α β)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s +
        (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      2 * ctx.Δ + (∑ h ∈ Finset.Icc 1 M, surpLo h) + tauAB ctx.H α₀ β₀ +
        (∑ h ∈ Finset.Icc (M + 2) (s - 1), surpMid h) +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hmid h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hmid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_allM_exp (D := ctx.D)
    hM2 hs hα1 hβ1 hsum0 hn_val ctx.hm (ctx.hS_rest K_max)
    (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt) αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hmid h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  change (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
    ctx.H.edgeSet.ncard + (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) at hpeel
  have hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + (∑ h ∈ Finset.Icc 1 M, surpLo h) ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc 1 M, (layerW ctx.F h + surpLo h)
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW (ctx.F_red K_max) h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmid_sum : (∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), surpMid h) ≤
      (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (M + 2) (s - 1), (layerW ctx.F h + surpMid h)
        ≤ ∑ h ∈ Finset.Icc (M + 2) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hmid h hh).choose_spec.choose_spec.2.2)
      _ = (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 2) = s - (M + 2) := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + layerW ctx.F (M + 1) +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h) + layerW ctx.F s +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) := by
    have h1 := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := M + 1) (s := s) (by omega) hs hsD
    have h2 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h2, Finset.sum_insert (by simp), add_comm (layerW ctx.F (M + 1))] at h1
    exact h1
  have hΔ_sum : M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : M + 2 + (s - (M + 2)) + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ
        = (M + 2 + (s - (M + 2)) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hlow_sum, hmid_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]

/-- Blue-specific pack obstruction for any non-ZO untrapped layer `h ∈ Icc 2 D \ T` that is
trapped in `ctx.F_red K_max`: gives `U, V ≥ 2, U + V = h + 1`, non-EE, `U ≤ 2*w + b`, and
`layerW ctx.F h + (w + G - gap2Q w b V) ≤ ctx.Δ + tauAB ctx.H (U - 1) (V - 1)` where
`b = 0 ∨ b ≤ 6 * G + 1`! -/
theorem fred_trapped_notT_blue_pack (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) (hnotT : h ∉ ctx.T) (hnotZO : ¬ IsZOCovered ctx h)
    (hh_lt : ctx.Δ + layerW (ctx.F_red K_max) h < layerW ctx.F h) :
    let w := K_max.card / 2
    let b := bdryDef ctx.G ctx.D K_max
    ∃ U V G : ℕ, 2 ≤ U ∧ 2 ≤ V ∧ U + V = h + 1 ∧ ¬ (Even (U - 1) ∧ Even (V - 1)) ∧
      U ≤ 2 * w + b ∧ (b = 0 ∨ b ≤ 6 * G + 1) ∧
      layerW ctx.F h + (w + G - gap2Q w b V) ≤ ctx.Δ + tauAB ctx.H (U - 1) (V - 1) := by
  intro w b
  have hk0 : ctx.k = 0 := htop.hk0
  obtain ⟨z₀, U, V, hz0, hU1, hV1, hUV, hAn, hBm, hE_le, hA_le, _, _⟩ :=
    fred_trapped_notT_blue_dom ctx hk0 hK hh hnotT hh_lt
  have hz0_S' : z₀ ∈ ctx.S' := s_rest_mem_S' hz0
  have hz0_le : z₀ ≤ ctx.d + ctx.Δ := ctx.hS' z₀ hz0_S'
  have hU2 : 2 ≤ U := by
    by_contra hlt; push Not at hlt
    have hUeq : U = 1 := by omega
    have hVeq : V = h := by omega
    rw [hUeq] at hAn hE_le; rw [hVeq] at hBm hE_le
    let a0 := ctx.n.drop z₀
    let b0 := ctx.m.drop (ctx.d + ctx.Δ - z₀)
    have hca : countGe a0 1 = countGe ctx.n 1 - z₀ := ns_countGe_drop_antitone ctx.hn.2.2 z₀ 1
    have hcb : countGe b0 h = countGe ctx.m h - (ctx.d + ctx.Δ - z₀) := ns_countGe_drop_antitone ctx.hm.2.2 _ h
    have ha0_ne : a0 ≠ [] := fun ha => by rw [ha] at hca; rw [show countGe [] 1 = 0 from rfl] at hca; omega
    have hb0_ne : b0 ≠ [] := fun hb => by rw [hb] at hcb; rw [show countGe [] h = 0 from rfl] at hcb; omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]
      refine ⟨⟨ha0_ne, hb0_ne⟩, z₀, hz0_S', 0, Nat.zero_le _,
        (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm, ?_⟩
      rw [hk0]; exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := 1) (v := h)
      le_rfl (by omega) (by rw [hca]; omega) (by rw [hcb]; omega)
    rw [hca, hcb] at htau
    exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by
      change layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (1 - 1) (h - 1); omega⟩
  have hV2 : 2 ≤ V := by
    by_contra hlt; push Not at hlt
    have hVeq : V = 1 := by omega
    have hUeq : U = h := by omega
    rw [hUeq] at hAn hE_le; rw [hVeq] at hBm hE_le
    let a0 := ctx.n.drop z₀
    let b0 := ctx.m.drop (ctx.d + ctx.Δ - z₀)
    have hca : countGe a0 h = countGe ctx.n h - z₀ := ns_countGe_drop_antitone ctx.hn.2.2 z₀ h
    have hcb : countGe b0 1 = countGe ctx.m 1 - (ctx.d + ctx.Δ - z₀) := ns_countGe_drop_antitone ctx.hm.2.2 _ 1
    have ha0_ne : a0 ≠ [] := fun ha => by rw [ha] at hca; rw [show countGe [] h = 0 from rfl] at hca; omega
    have hb0_ne : b0 ≠ [] := fun hb => by rw [hb] at hcb; rw [show countGe [] 1 = 0 from rfl] at hcb; omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]
      refine ⟨⟨ha0_ne, hb0_ne⟩, z₀, hz0_S', 0, Nat.zero_le _,
        (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm, ?_⟩
      rw [hk0]; exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := h) (v := 1)
      (by omega) le_rfl (by rw [hca]; omega) (by rw [hcb]; omega)
    rw [hca, hcb] at htau
    exact hnotZO ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), by
      change layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (h - 1) (1 - 1); omega⟩
  have hnotEE : ¬ (Even (U - 1) ∧ Even (V - 1)) := by
    intro hEE
    let a0 := ctx.n.drop z₀
    let b0 := ctx.m.drop (ctx.d + ctx.Δ - z₀)
    have hca : countGe a0 U = countGe ctx.n U - z₀ := ns_countGe_drop_antitone ctx.hn.2.2 z₀ U
    have hcb : countGe b0 V = countGe ctx.m V - (ctx.d + ctx.Δ - z₀) := ns_countGe_drop_antitone ctx.hm.2.2 _ V
    have ha0_ne : a0 ≠ [] := fun ha => by rw [ha] at hca; rw [show countGe [] U = 0 from rfl] at hca; omega
    have hb0_ne : b0 ≠ [] := fun hb => by rw [hb] at hcb; rw [show countGe [] V = 0 from rfl] at hcb; omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]
      refine ⟨⟨ha0_ne, hb0_ne⟩, z₀, hz0_S', 0, Nat.zero_le _,
        (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm, ?_⟩
      rw [hk0]; exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := U) (v := V)
      (by omega) (by omega) (by rw [hca]; omega) (by rw [hcb]; omega)
    rw [hca, hcb] at htau
    exact hnotZO ⟨U - 1, V - 1, by omega, Or.inr (Or.inr hEE), by omega⟩
  have hU_hi : U ≤ 2 * w + b := by
    rw [if_neg (by omega)] at hA_le
    unfold gap2Q at hA_le
    dsimp only [w, b] at hA_le ⊢
    have hpos : 1 ≤ (2 * (K_max.card / 2) + 1 + bdryDef ctx.G ctx.D K_max) / (U + 1) := by omega
    have hmul : (U + 1) * 1 ≤ (U + 1) * ((2 * (K_max.card / 2) + 1 + bdryDef ctx.G ctx.D K_max) / (U + 1)) :=
      Nat.mul_le_mul_left _ hpos
    have hdiv : (U + 1) * ((2 * (K_max.card / 2) + 1 + bdryDef ctx.G ctx.D K_max) / (U + 1)) ≤
        2 * (K_max.card / 2) + 1 + bdryDef ctx.G ctx.D K_max := Nat.mul_div_le _ _
    omega
  -- Unpack `z₀ ∈ ctx.S_rest K_max` to pack `K_max` on Blue (`V`)!
  unfold CaseIICtx.S_rest at hz0
  rcases mem_finsetAdd_iff.mp hz0 with ⟨x', hx'S, w', hw'A, rfl⟩
  rcases mem_achievableSet_iff.mp hw'A with ⟨Ks₁', hKs₁', r', hr'X, rfl⟩
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq hr'X
  set X_B := ctx.X \ X_R
  have hXB_card : X_B.card = ctx.X.card - r' := by
    rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
  set G₁ := deleteVertsEdges ctx.G X_R
  let a0 := ctx.n.drop x'
  let b0 := ctx.m.drop (ctx.d - x')
  have hx'd := ctx.hS x' hx'S
  have hKs₁_sub : Ks₁' ⊆ ctx.Ks.toFinset.erase K_max := by
    intro K hKm
    have h1 := List.mem_toFinset.mp (hKs₁' hKm)
    rw [ctx.hnd.mem_erase_iff] at h1
    exact Finset.mem_erase.mpr ⟨h1.1, List.mem_toFinset.mpr h1.2⟩
  have hsum_all : ∑ K ∈ ctx.Ks.toFinset, K.card / 2 = (ctx.Ks.map (fun K => K.card / 2)).sum :=
    List.sum_toFinset _ ctx.hnd
  set Ks₂ := (ctx.Ks.toFinset.erase K_max) \ Ks₁'
  have hW₂_eq : (∑ K ∈ Ks₂, K.card / 2) + w + (∑ K ∈ Ks₁', K.card / 2) =
      (ctx.Ks.map (fun K => K.card / 2)).sum := by
    have h1 := Finset.sum_sdiff (f := fun K : Finset (Fin ctx.N) => K.card / 2) hKs₁_sub
    have h2 := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
    dsimp only [Ks₂, w]; omega
  have hΔ_def0 : ctx.Δ = (ctx.Ks.map (fun K => K.card / 2)).sum + ctx.X.card := rfl
  have hca0 : countGe a0 U = countGe ctx.n U - x' := ns_countGe_drop_antitone ctx.hn.2.2 x' U
  have hcb0 : countGe b0 V = countGe ctx.m V - (ctx.d - x') := ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x') V
  have ha0_ne : a0 ≠ [] := fun ha => by rw [ha] at hca0; rw [show countGe [] U = 0 from rfl] at hca0; omega
  have hb0_ne : b0 ≠ [] := fun hb => by rw [hb] at hcb0; rw [show countGe [] V = 0 from rfl] at hcb0; omega
  have hmemF : (a0, b0) ∈ ctx.F := by
    rw [CaseIICtx.F, mem_shiftFam_iff]
    refine ⟨⟨ha0_ne, hb0_ne⟩, x', hx'S, 0, Nat.zero_le _,
      (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm, ?_⟩
    rw [hk0]; exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
  have ha0_val : IsValidSeq a0 := (ctx.hF_val _ hmemF).1
  have hb0_val : IsValidSeq b0 := (ctx.hF_val _ hmemF).2
  have hr'_lt : r' < a0.length := by
    have h1 : countGe a0 U ≤ a0.length := by
      rw [← ns_countGe_one_eq_length ha0_val]; exact countGe_antitone_val a0 (by omega)
    omega
  have hG1_arr : Arrows G₁ (starForestL (a0.drop r')) (starForestL b0) := by
    have h := arrows_symm (arrows_deleteVertsEdges_right hb0_val ha0_val (arrows_symm (ctx.hG _ hmemF)) X_R (by omega))
    rwa [hXR_card] at h
  have ha1_val : IsValidSeq (a0.drop r') := isValidSeq_drop ha0_val r' hr'_lt
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ ctx.Ks) X_B = ctx.H := by
    ext p q
    simp only [CaseIICtx.H, G₁, X_B, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hG, hpR, hqR⟩, hnotK⟩, hpB, hqB⟩
      refine ⟨⟨hG, hnotK⟩, fun hpX => hpB ⟨hpX, hpR⟩, fun hqX => hqB ⟨hqX, hqR⟩⟩
    · rintro ⟨⟨hG, hnotK⟩, hpX, hqX⟩
      refine ⟨⟨⟨hG, fun h => hpX (hXR_sub h), fun h => hqX (hXR_sub h)⟩, hnotK⟩,
        fun h => hpX h.1, fun h => hqX h.1⟩
  have hbf1 : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList G₁ ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K := by
    intro K hKm
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm))
    rw [← (delIntEdgesList G₁ ctx.Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun x' hx' => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hx' ⊢
    exact ⟨(deleteVertsEdges_le ctx.G X_R) hx'.1, hx'.2⟩
  have hKcard := ctx.hodd K_max hK
  have hKb := ctx.hK_bounds hK
  have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d : ℕ, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
    intro K hKm d hd
    have hKbm := ctx.hK_bounds hKm
    have hodd := ctx.hodd K hKm
    have hlt := gap2Q_lt_w (w := K.card / 2) (bstar := bdryDef ctx.G ctx.D K) hKbm.2.2.1 (by omega) hd
    unfold gap2Q at hlt; rw [hodd]; omega
  let Q₁ := ∑ K ∈ Ks₁', (K.card + bdryDef ctx.G ctx.D K) / (U + 1)
  let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (V + 1)
  have hQ₁_le : Q₁ ≤ ∑ K ∈ Ks₁', K.card / 2 := Finset.sum_le_sum (fun K hKm =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hKm))) U hU2)
  have hQ₂_le : Q₂ ≤ ∑ K ∈ Ks₂, K.card / 2 := Finset.sum_le_sum (fun K hKm =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hKm).1)) V hV2)
  set G := ((∑ K ∈ Ks₁', K.card / 2) - Q₁) + ((∑ K ∈ Ks₂, K.card / 2) - Q₂)
  have hbG : b = 0 ∨ b ≤ 6 * G + 1 := by
    by_cases hb0 : b = 0
    · exact Or.inl hb0
    · right
      have hKs2 : 2 ≤ ctx.Ks.length :=
        htop.hb_pos_Ks2 (le_trans (by omega : 1 ≤ b) (List.le_sum_of_mem (List.mem_map_of_mem hK)))
      have herase_pos : 1 ≤ (ctx.Ks.toFinset.erase K_max).card := by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hK), List.toFinset_card_of_nodup ctx.hnd]; omega
      obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (ctx.Ks.toFinset.erase K_max).card)
      have hK₂_mem : K₂ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
      have hodd2 := ctx.hodd K₂ hK₂_mem
      have hKb2 := ctx.hK_bounds hK₂_mem
      have hwb := (w_sub_q2_of_b ctx.hD5 hKb.1 hKb2.2.2.2 hKb2.1).2
      by_cases hK₂1 : K₂ ∈ Ks₁'
      · have he1 := Finset.add_sum_erase Ks₁' (fun K => K.card / 2) hK₂1
        have he2 := Finset.add_sum_erase Ks₁' (fun K => (K.card + bdryDef ctx.G ctx.D K) / (U + 1)) hK₂1
        have hrest := Finset.sum_le_sum (s := Ks₁'.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (U + 1)) (g := fun K => K.card / 2)
          (fun K hKm => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub (Finset.mem_of_mem_erase hKm)))) U hU2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (U + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G, Q₁, b]; omega
      · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
        have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
        have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (V + 1)) hK₂2
        have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (V + 1)) (g := fun K => K.card / 2)
          (fun K hKm => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hKm)).1)) V hV2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (V + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G, Q₂, b]; omega
  have hca1 : countGe (a0.drop r') U = (countGe ctx.n U - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r'))) +
      (∑ K ∈ Ks₁', K.card / 2) := by
    rw [ns_countGe_drop_antitone ha0_val.2.2, hca0]; omega
  have hcb1 : countGe (b0.drop X_B.card) V = (countGe ctx.m V - (ctx.d + ctx.Δ - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r')))) +
      (∑ K ∈ Ks₂, K.card / 2) + w := by
    rw [ns_countGe_drop_antitone hb0_val.2.2, hcb0]; omega
  have hcap_le : starPackCapGe (b0.drop X_B.card) V (K_max.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D K_max) U V - 0)) ≤ gap2Q w b V := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard]
    refine le_trans (starPackCapGe_le_div _ V _) ?_
    unfold gap2Q
    have hbc : noTrigBCap (bdryDef ctx.G ctx.D K_max) U V ≤ b := by unfold noTrigBCap; dsimp only [b]; split_ifs <;> omega
    exact Nat.div_le_div_right (by omega)
  have hq_lt := gap2Q_lt_w (w := w) (bstar := b) hKb.2.2.1 (by dsimp only [w, b]; omega) hV2
  have hobs := lemma43_multi_smart_symm (u := U) (v := V) (t := 0) ha1_val hb0_val hG1_arr ctx.hdisj hK hKs₁_sub
    (X := X_B) hbf1 (by omega) hV2 (Nat.zero_le _)
    (by
      change starPackCapGe (b0.drop X_B.card) V (K_max.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D K_max) U V - 0)) + Q₂ < countGe (b0.drop X_B.card) V
      rw [hcb1]; omega)
    (by
      change Q₁ + 0 < countGe (a0.drop r') U
      rw [hca1]; omega)
  dsimp only at hobs
  rw [hH_eq] at hobs
  change countGe (a0.drop r') U + countGe (b0.drop X_B.card) V ≤
    starPackCapGe (b0.drop X_B.card) V (K_max.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D K_max) U V - 0)) + Q₁ + Q₂ + 0 + 1 + tauAB ctx.H (U - 1) (V - 1) at hobs
  rw [hca1, hcb1] at hobs
  have hsum_eq : countGe ctx.n U - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r')) +
      (countGe ctx.m V - (ctx.d + ctx.Δ - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r')))) =
      countGe ctx.n U + countGe ctx.m V - (ctx.d + ctx.Δ) := by omega
  refine ⟨U, V, G, hU2, hV2, hUV, hnotEE, hU_hi, hbG, ?_⟩
  dsimp only [G]
  omega

/-- Case A1 (`4 ≤ h_trig < h_rem`, `s₁ = h_rem ∈ c.T`, `s₂ ∈ Icc (h_rem + 1) c.D`):
closes unconditionally (for BOTH `s₂ ∈ c.T` and `s₂ ∉ c.T`!) via `noTrig_ge5_surp_ge_E` +
`trig_A1a_Mge4_arith` + `remRed_close_topTau_skip_allM_exp`. -/
theorem caseA_close_A1 (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    {h_trig h_rem s₂ : ℕ} (hht4 : 4 ≤ h_trig) (hh_lt : h_trig < h_rem) (hs₂_lo : h_rem + 1 ≤ s₂) (hs₂_hi : s₂ ≤ c.D)
    (w_trig : TrappedWitness c h_trig) (hK_eq : w_trig.K_star = K_max)
    (hu2 : 2 ≤ w_trig.u)
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (hrem_surp : layerW c.F h_trig + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) ≤
      c.Δ + layerW (c.F_red K_max) h_trig)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hskipA : c.Δ + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) + c.Bonus < layerW c.F h_rem)
    (hnotZO_rem : ¬ IsZOCovered c h_rem)
    (w₁ : TrappedWitness c h_rem) (hK₁_eq : w₁.K_star = K_max) (hNT₁ : IsNoTrigBounded w₁)
    (hzo_mid2 : ∀ h ∈ Finset.Icc (h_rem + 1) (s₂ - 1), IsZOCovered c h) :
    c.Goal := by
  have hKb := c.hK_bounds hK_max
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hw_eq : w_trig.w_star = w := by simp [TrappedWitness.w_star, hK_eq, w]
  have hb_eq : w_trig.b_star = b := by simp [TrappedWitness.b_star, hK_eq, b]
  have hw1_eq : w₁.w_star = w := by simp [TrappedWitness.w_star, hK₁_eq, w]
  have hb1_eq : w₁.b_star = b := by simp [TrappedWitness.b_star, hK₁_eq, b]
  have h3b : 3 * b < 2 * w := by dsimp only [w, b]; omega
  have hu1 := hNT₁.1; have hv1 := hNT₁.2.1; have huv1 := w₁.huv
  have hnotEE₁ : ¬ (Even (w₁.u - 1) ∧ Even (w₁.v - 1)) := fun hEE =>
    hnotZO_rem ⟨w₁.u - 1, w₁.v - 1, by omega, Or.inr (Or.inr hEE),
      noTrig_layerW_le_add_tauAB c w₁.hhT w₁ hu1 hv1⟩
  have hself := noTrig_ge5_surp_ge_E htop (by omega : 5 ≤ h_rem) w₁ hNT₁
  have hanti : layerW c.F s₂ ≤ layerW c.F h_rem :=
    layerW_shiftFam_antitone c.hn c.hm c.hS (by omega) (by omega)
  have ⟨hW1_sub, _⟩ := w₁.hWh_sub_Δ
  have hbon1 : 1 ≤ c.Bonus := le_trans (List.length_pos_of_mem hK_max) c.hBonus_ge
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb1 => bonus_ge2_of_bdry_pos c htop hK_max hb1
  have hE1_ub : layerW c.F h_rem - c.Δ ≤ (2 * w + 1 + b) / (w₁.u + 1) + (2 * w + 1 + b) / (w₁.v + 1) - 1 - w := by
    have hx := hNT₁.2.2.1; have hy := hNT₁.2.2.2
    rw [hw1_eq] at hW1_sub; rw [hw1_eq, hb1_eq] at hx hy; omega
  have hE_gt : (w - (2 * w + 1 + b) / (w_trig.u + 1)) + c.Bonus <
      (2 * w + 1 + b) / (w₁.u + 1) + (2 * w + 1 + b) / (w₁.v + 1) - 1 - w := by
    rw [hw_eq, hb_eq] at hskipA; unfold gap2Q at hskipA; omega
  have hsl := trig_A1a_Mge4_arith hKb.2.2.1 h3b hu2 hu1 hv1 (by omega) hnotEE₁ hbon1 hbon2 hE_gt
  have hM_eq : w₁.u + w₁.v - 2 = h_rem - 1 := by omega
  rw [hM_eq] at hsl
  have hM1_eq : (h_rem - 1) + 1 = h_rem := by omega
  have hM2_eq : (h_rem - 1) + 2 = h_rem + 1 := by omega
  set S_rem := w - (2 * w + 1 + b) / (w_trig.u + 1)
  have htau_hi : ∀ h ∈ Finset.Icc (s₂ + 1) c.D, HasTauBound c h := fun h hh =>
    trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  refine remRed_close_topTau_skip_allM_exp c hK_max hnt (M := h_rem - 1) (s := s₂)
    (α₀ := w₁.u - 1) (β₀ := w₁.v - 1) (by omega) (by omega) hs₂_hi (by omega) (by omega) (by omega)
    (fun h => if h = h_trig then S_rem else 0)
    (fun h hh => by
      by_cases h1 : h = h_trig
      · subst h1; simp only [↓reduceIte]
        rw [hw_eq, hb_eq] at hrem_surp; unfold gap2Q at hrem_surp; exact hrem_surp
      · simp only [h1, ↓reduceIte, add_zero]; exact hlow_rem h hh)
    (by rwa [hM2_eq])
    (fun _ => 0)
    (fun h hh => by rcases htau_hi h hh with ⟨α, β, hs, hle⟩; exact ⟨α, β, hs, by simpa only [add_zero] using hle⟩) ?_
  have hht_mem : h_trig ∈ Finset.Icc 1 (h_rem - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hM1_eq]
  simp only [Finset.sum_ite_eq', hht_mem, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have hif_eq : (if 3 ≤ h_rem - 1 ∧ (w₁.u - 1 = 1 ∨ w₁.v - 1 = 1) then 0 else 1) =
      (if w₁.u = 2 ∨ w₁.v = 2 then 0 else 1) := by
    by_cases h2 : w₁.u = 2 ∨ w₁.v = 2
    · rw [if_pos ⟨by omega, by omega⟩, if_pos h2]
    · rw [if_neg (by omega), if_neg h2]
  rw [hif_eq]
  have h1 : layerW c.F h_rem + layerW c.F s₂ ≤ 2 * c.Δ + tauAB c.H (w₁.u - 1) (w₁.v - 1) := by
    linarith only [hself, hanti, (le_tsub_add (a := c.Δ) (b := layerW c.F h_rem)).trans_eq (add_comm _ _)]
  linarith only [h1, hsl]

/-- Case A2 (`Bad₂ = ∅`, `s₁ = h_rem ∉ c.T`, `V ≤ 2 * w + b`, `¬ (w = 4 ∧ b = 0)`):
closes via `remRed_close_topTau_zero_allM_exp` + `trig_A2_bad2_empty_arith`. -/
theorem caseA_close_A2_bad2_empty (c : CaseIICtx) (htop : CaseIITopData c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    {h_trig h_rem U V G : ℕ} (hht4 : 4 ≤ h_trig) (hh_lt : h_trig < h_rem) (hhrem_hi : h_rem ≤ c.D)
    (w_trig : TrappedWitness c h_trig) (hK_eq : w_trig.K_star = K_max)
    (hu2 : 2 ≤ w_trig.u) (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (hUV : U + V = h_rem + 1)
    (hU_hi : U ≤ 2 * (K_max.card / 2) + bdryDef c.G c.D K_max)
    (hV_hi : V ≤ 2 * (K_max.card / 2) + bdryDef c.G c.D K_max)
    (hbG : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * G + 1)
    (hS_hr : layerW c.F h_rem + (K_max.card / 2 + G - gap2Q (K_max.card / 2) (bdryDef c.G c.D K_max) V) ≤
      c.Δ + tauAB c.H (U - 1) (V - 1))
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (hrem_surp : layerW c.F h_trig + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) ≤
      c.Δ + layerW (c.F_red K_max) h_trig)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hskipA : c.Δ + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) + c.Bonus < layerW c.F h_rem)
    (hzo_hi : ∀ h ∈ Finset.Icc (h_rem + 1) c.D, IsZOCovered c h)
    (hne40 : ¬ (K_max.card / 2 = 4 ∧ bdryDef c.G c.D K_max = 0)) :
    c.Goal := by
  have hKb := c.hK_bounds hK_max
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hw_eq : w_trig.w_star = w := by simp [TrappedWitness.w_star, hK_eq, w]
  have hb_eq : w_trig.b_star = b := by simp [TrappedWitness.b_star, hK_eq, b]
  have h3b : 3 * b < 2 * w := by dsimp only [w, b]; omega
  have hbon1 : 1 ≤ c.Bonus := le_trans (List.length_pos_of_mem hK_max) c.hBonus_ge
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb1 => bonus_ge2_of_bdry_pos c htop hK_max hb1
  have hEhr_le : layerW c.F h_rem - c.Δ ≤ w - 1 := by
    have hanti : layerW c.F h_rem ≤ layerW c.F h_trig :=
      layerW_shiftFam_antitone c.hn c.hm c.hS (by omega : 1 ≤ h_trig) (by omega : h_trig ≤ h_rem)
    have ⟨hWt, _⟩ := w_trig.hWh_sub_Δ
    have ⟨hx, hy⟩ := trappedWitness_xy_le_wstar htop.hk0 w_trig
    rw [hw_eq] at hWt hx hy; omega
  have hq_ut : c.Bonus + 2 ≤ (2 * w + 1 + b) / (w_trig.u + 1) := by
    rw [hw_eq, hb_eq] at hskipA; unfold gap2Q at hskipA; omega
  have har := (trig_A2_bad2_empty_arith hKb.2.2.1 h3b hu2 hU2 hV2 (by omega) hU_hi hV_hi
    hbon1 hbon2 hq_ut hbG).resolve_left hne40
  have hM_eq : U + V - 2 = h_rem - 1 := by omega
  rw [hM_eq] at har
  have hM1_eq : (h_rem - 1) + 1 = h_rem := by omega
  have hM2_eq : (h_rem - 1) + 2 = h_rem + 1 := by omega
  set S_rem := w - (2 * w + 1 + b) / (w_trig.u + 1)
  refine remRed_close_topTau_zero_allM_exp c hK_max hnt (M := h_rem - 1) (α₀ := U - 1) (β₀ := V - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun h => if h = h_trig then S_rem else 0)
    (fun h hh => by
      by_cases h1 : h = h_trig
      · subst h1; simp only [↓reduceIte]
        rw [hw_eq, hb_eq] at hrem_surp; unfold gap2Q at hrem_surp; exact hrem_surp
      · simp only [h1, ↓reduceIte, add_zero]; exact hlow_rem h hh)
    (by rwa [hM2_eq]) ?_
  have hht_mem : h_trig ∈ Finset.Icc 1 (h_rem - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hM1_eq]
  simp only [Finset.sum_ite_eq', hht_mem, ↓reduceIte]
  unfold gap2Q at hS_hr
  linarith only [hS_hr, har]

/-- Case A2 (`s₁ = h_rem ∉ c.T`, `Bad₂.Nonempty`, `s₂ ∈ c.T`):
closes all cases (including the `(2, 5)` `h_trig = 4, h_rem = 5, s₂ = 6` fix when `y_t ≤ q_3`)! -/
theorem caseA_close_A2_s2_inT (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    {h_trig h_rem s₂ U V G : ℕ} (hht4 : 4 ≤ h_trig) (hh_lt : h_trig < h_rem)
    (hs₂_lo : h_rem + 1 ≤ s₂) (hs₂_hi : s₂ ≤ c.D)
    (w_trig : TrappedWitness c h_trig) (hK_eq : w_trig.K_star = K_max)
    (hu2 : 2 ≤ w_trig.u) (hv2 : 2 ≤ w_trig.v)
    (htrig_red : gap2Q w_trig.w_star w_trig.b_star w_trig.u < w_trig.x_u)
    (hsingle : 3 ≤ w_trig.u ∨ w_trig.y_v ≤ gap2Q w_trig.w_star w_trig.b_star w_trig.v)
    (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (hUV : U + V = h_rem + 1)
    (hbG : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * G + 1)
    (hS_hr : layerW c.F h_rem + (K_max.card / 2 + G - gap2Q (K_max.card / 2) (bdryDef c.G c.D K_max) V) ≤
      c.Δ + tauAB c.H (U - 1) (V - 1))
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (hrem_surp : layerW c.F h_trig + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) ≤
      c.Δ + layerW (c.F_red K_max) h_trig)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hzo_mid2 : ∀ h ∈ Finset.Icc (h_rem + 1) (s₂ - 1), IsZOCovered c h)
    (hnotZO_s₂ : ¬ IsZOCovered c s₂)
    (w₂ : TrappedWitness c s₂) (hK₂_eq : w₂.K_star = K_max) (hNT₂ : IsNoTrigBounded w₂) :
    c.Goal := by
  have hKb := c.hK_bounds hK_max
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hw_eq : w_trig.w_star = w := by simp [TrappedWitness.w_star, hK_eq, w]
  have hb_eq : w_trig.b_star = b := by simp [TrappedWitness.b_star, hK_eq, b]
  have hw2_eq : w₂.w_star = w := by simp [TrappedWitness.w_star, hK₂_eq, w]
  have hb2_eq : w₂.b_star = b := by simp [TrappedWitness.b_star, hK₂_eq, b]
  have h3b : 3 * b < 2 * w := by dsimp only [w, b]; omega
  have hu₂ := hNT₂.1; have hv₂ := hNT₂.2.1; have huv₂ := w₂.huv
  have hnotEE₂ : ¬ (Even (w₂.u - 1) ∧ Even (w₂.v - 1)) := fun hEE =>
    hnotZO_s₂ ⟨w₂.u - 1, w₂.v - 1, by omega, Or.inr (Or.inr hEE),
      noTrig_layerW_le_add_tauAB c w₂.hhT w₂ hu₂ hv₂⟩
  have ⟨hW2_sub, hW2_pos⟩ := w₂.hWh_sub_Δ
  have hE2_ub : layerW c.F s₂ - c.Δ ≤ (2 * w + 1 + b) / (w₂.u + 1) + (2 * w + 1 + b) / (w₂.v + 1) - 1 - w := by
    have hx := hNT₂.2.2.1; have hy := hNT₂.2.2.2
    rw [hw2_eq] at hW2_sub; rw [hw2_eq, hb2_eq] at hx hy; omega
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    have h0' := stage1_noTrig_ge6_E_le_halfb (by omega : 6 ≤ s₂) w₂ hK₂_eq hNT₂
    have := h0'.2 (by dsimp only [b] at hb0; exact hb0); omega
  have hbon2 : 2 ≤ c.Bonus := bonus_ge2_of_bdry_pos c htop hK_max hb1
  have hG : b ≤ 6 * G + 1 := hbG.resolve_left (by omega)
  have hE2_pos : 1 ≤ (2 * w + 1 + b) / (w₂.u + 1) + (2 * w + 1 + b) / (w₂.v + 1) - 1 - w := by omega
  set S_rem := w - (2 * w + 1 + b) / (w_trig.u + 1)
  have htau_hi : ∀ h ∈ Finset.Icc (s₂ + 1) c.D, HasTauBound c h := fun h hh =>
    trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  -- First try direct `remRed_close_topTau_skip_allM_exp` at `M = h_rem - 1, topTau = h_rem, skip s₂`:
  set sl := Nat.log 2 (h_rem - 1) + 1 + if 3 ≤ h_rem - 1 ∧ (U - 1 = 1 ∨ V - 1 = 1) then 0 else 1
  by_cases hdir : (layerW c.F s₂ - c.Δ) + sl ≤ S_rem + (w + G - (2 * w + 1 + b) / (V + 1)) + c.Bonus
  · have hM1_eq : (h_rem - 1) + 1 = h_rem := by omega
    have hM2_eq : (h_rem - 1) + 2 = h_rem + 1 := by omega
    refine remRed_close_topTau_skip_allM_exp c hK_max hnt (M := h_rem - 1) (s := s₂)
      (α₀ := U - 1) (β₀ := V - 1) (by omega) (by omega) hs₂_hi (by omega) (by omega) (by omega)
      (fun h => if h = h_trig then S_rem else 0)
      (fun h hh => by
        by_cases h1 : h = h_trig
        · subst h1; simp only [↓reduceIte]
          rw [hw_eq, hb_eq] at hrem_surp; unfold gap2Q at hrem_surp; exact hrem_surp
        · simp only [h1, ↓reduceIte, add_zero]; exact hlow_rem h hh)
      (by rwa [hM2_eq]) (fun _ => 0)
      (fun h hh => by rcases htau_hi h hh with ⟨α, β, hs, hle⟩; exact ⟨α, β, hs, by simpa only [add_zero] using hle⟩) ?_
    have hht_mem : h_trig ∈ Finset.Icc 1 (h_rem - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hM1_eq]
    simp only [Finset.sum_ite_eq', hht_mem, ↓reduceIte, Finset.sum_const_zero, add_zero]
    unfold gap2Q at hS_hr
    dsimp only [sl, S_rem] at hdir
    omega
  · push Not at hdir
    have har := trig_A2_s2_inT_arith hKb.2.2.1 h3b hb1 hu2 hU2 hV2 (by omega : 4 ≤ h_rem - 1)
      hu₂ hv₂ (by omega) hnotEE₂ (by omega) hE2_pos hG
    have hex : w_trig.u = 2 ∧ V = 2 ∧ w₂.u + w₂.v = 7 ∧ (w₂.u = 2 ∨ w₂.v = 2) ∧ h_rem - 1 = 4 := by
      rcases har with hex | hok
      · exact hex
      · exfalso; dsimp only [sl, S_rem] at hdir; omega
    rcases hex with ⟨hut_eq, hV_eq, hs2_7, h2_w2, hM4⟩
    have hhrem5 : h_rem = 5 := by omega
    have hht4_eq : h_trig = 4 := by omega
    have hs₂6 : s₂ = 6 := by omega
    have hvt3 : w_trig.v = 3 := by have := w_trig.huv; omega
    have hyt_le : w_trig.y_v ≤ (2 * w + 1 + b) / 4 := by
      have h1 := hsingle.resolve_left (by omega)
      rw [hw_eq, hb_eq, hvt3] at h1; exact h1
    have hE4_ub : layerW c.F 4 - c.Δ ≤ (2 * w + 1 + b) / 4 - 1 := by
      have ⟨hWt, _⟩ := w_trig.hWh_sub_Δ
      have ⟨hx, _⟩ := trappedWitness_xy_le_wstar htop.hk0 w_trig
      have hW4_eq : layerW c.F 4 = layerW c.F h_trig := by rw [hht4_eq]
      rw [hw_eq] at hWt hx; omega
    have hE5_le_E4 : layerW c.F 5 ≤ layerW c.F 4 :=
      layerW_shiftFam_antitone c.hn c.hm c.hS (by omega) (by omega)
    -- Get `S_4 ≥ w + G_4 - q_2` on `w_trig` (Red `t = 0`), and `S_6` via `trig_A2_s2_25_fix_arith`!
    obtain ⟨G4R, G4B, b4R, b4B, hb4RB, hb4G, _, h4Red, _⟩ := witness_multi_smart_bRB_full htop w_trig hu2 hv2
    rw [hb_eq] at hb4RB hb4G; rw [hw_eq] at h4Red
    have hG4 : b ≤ 6 * (G4R + G4B) + 1 := hb4G.resolve_left (by omega)
    set Gmin := min G (G4R + G4B)
    have hGmin : b ≤ 6 * Gmin + 1 := by dsimp only [Gmin]; omega
    have hq4_le : (2 * w + 1 + b4R) / 3 ≤ (2 * w + 1 + b) / 3 := Nat.div_le_div_right (by omega)
    have hx_gt : (2 * w + 1 + b) / 3 < w_trig.x_u := by
      rw [hw_eq, hb_eq, hut_eq] at htrig_red; unfold gap2Q at htrig_red; exact htrig_red
    have h4_surp : layerW c.F 4 + (w + Gmin - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 2 := by
      have hy4_lo : 2 ≤ w_trig.y_v := w_trig.hyv_lo
      have h0 := h4Red 0 (by omega) (by omega)
        (by rw [hut_eq]; simp only [Nat.sub_zero]; change (2 * w + 1 + b4R) / 3 < w_trig.x_u + G4R; omega)
      rw [hut_eq, hvt3] at h0; simp only [Nat.sub_zero] at h0
      have hW4_eq : layerW c.F 4 = layerW c.F h_trig := by rw [hht4_eq]
      have hmin_le : Gmin ≤ G4R + G4B := Nat.min_le_right _ _
      change layerW c.F h_trig + (w + G4R + G4B - (2 * w + 1 + b4R) / 3) ≤ c.Δ + tauAB c.H 1 2 at h0
      omega
    have hsl3 : sl = 3 := by
      dsimp only [sl]; rw [hM4, hV_eq, if_pos ⟨by omega, Or.inr (by omega)⟩]
      have : Nat.log 2 4 = 2 := by decide
      rw [this]
    have hE6_lo : (w - (2 * w + 1 + b) / 3) + (w + Gmin - (2 * w + 1 + b) / 3) ≤ w₂.x_u + w₂.y_v - 1 - w := by
      have hmin_le : Gmin ≤ G := Nat.min_le_left _ _
      dsimp only [S_rem] at hdir
      rw [hut_eq, hV_eq, hsl3] at hdir
      rw [hw2_eq] at hW2_sub; omega
    obtain ⟨G2R, G2B, b2R, b2B, hb2RB, hb2G, _, h2Red, h2Blue⟩ := witness_multi_smart_bRB_full htop w₂ hu₂ hv₂
    rw [hb2_eq] at hb2RB hb2G; rw [hw2_eq] at h2Red h2Blue
    have hG2 : b ≤ 6 * (G2R + G2B) + 1 := hb2G.resolve_left (by omega)
    set tgt := (2 * w + 1 + b) / 4 - (w + Gmin - (2 * w + 1 + b) / 3) - 2
    have h6_surp : layerW c.F 6 + tgt ≤ c.Δ + tauAB c.H (w₂.u - 1) (w₂.v - 1) := by
      rw [← hs₂6]
      have hx2_lo : 2 ≤ w₂.x_u := by have := w₂.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
      have hy2_lo : 2 ≤ w₂.y_v := w₂.hyv_lo
      have hx2_hi := hNT₂.2.2.1; have hy2_hi := hNT₂.2.2.2
      rw [hw2_eq, hb2_eq] at hx2_hi hy2_hi
      rcases h2_w2 with hu2_eq | hv2_eq
      · have hv5_eq : w₂.v = 5 := by omega
        rw [hu2_eq] at hx2_hi; rw [hv5_eq] at hy2_hi
        have har2 := trig_A2_s2_25_fix_arith hKb.2.2.1 h3b hb1 hb2RB hG2 hGmin hx2_lo hy2_lo hx2_hi hy2_hi hE6_lo
        rcases har2 with ht0 | hch
        · rw [show tgt = 0 from ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₂.hhT w₂ hu₂ hv₂
        · refine apply_bRB_choice w₂ (by rw [hw2_eq]; exact h2Red) (by rw [hw2_eq]; exact h2Blue) ?_
          rw [hw2_eq, hu2_eq, hv5_eq]; exact hch
      · have hu5_eq : w₂.u = 5 := by omega
        rw [hu5_eq] at hx2_hi; rw [hv2_eq] at hy2_hi
        have hE6_lo' : (w - (2 * w + 1 + b) / 3) + (w + Gmin - (2 * w + 1 + b) / 3) ≤ w₂.y_v + w₂.x_u - 1 - w := by omega
        have har2 := trig_A2_s2_25_fix_arith hKb.2.2.1 h3b hb1 (by omega : b2B + b2R ≤ b)
          (by omega : b ≤ 6 * (G2B + G2R) + 1) hGmin hy2_lo hx2_lo hy2_hi hx2_hi hE6_lo'
        rcases har2 with ht0 | hch
        · rw [show tgt = 0 from ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₂.hhT w₂ hu₂ hv₂
        · refine apply_bRB_choice_symm w₂ (by rw [hw2_eq]; exact h2Red) (by rw [hw2_eq]; exact h2Blue) ?_
          rw [hw2_eq, hu5_eq, hv2_eq]; exact hch
    refine remRed_close_topTau_skip_alpha1 c hK_max hnt (M := 3) (s := 5) (α₀ := 1) (β₀ := 2) (h_t := 1) (S_rem := 0)
      (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) le_rfl (by omega)
      (fun h hh => hlow_rem h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      (by simpa only [add_zero] using hlow_rem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      (fun h hh => by simp only [Finset.mem_Icc] at hh; omega)
      (fun h => if h = 6 then tgt else 0)
      (fun h hh => by
        by_cases h6 : h = 6
        · subst h6; simp only [↓reduceIte]; exact ⟨w₂.u - 1, w₂.v - 1, by omega, h6_surp⟩
        · simp only [h6, ↓reduceIte, add_zero]
          exact trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)) ?_
    have h6_mem : 6 ∈ Finset.Icc 6 c.D := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    change layerW c.F 4 + layerW c.F 5 + (if (3 : ℕ) = 3 then 1 else 3 / 2 + 1) ≤
      2 * c.Δ + 0 + tauAB c.H 1 2 + (∑ h ∈ Finset.Icc 6 c.D, if h = 6 then tgt else 0) + c.Bonus
    simp only [↓reduceIte, Finset.sum_ite_eq', h6_mem, add_zero]
    dsimp only [tgt]
    omega


end

end Erdos561
