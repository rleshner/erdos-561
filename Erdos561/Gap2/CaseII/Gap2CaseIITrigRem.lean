module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigRem

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma le_headD_of_countGe_pos' {l : List ℕ} (hl : IsValidSeq l) {u : ℕ}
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

/-! ### 1. Nuclear Obstruction Lemmas on `ctx.F_red K_max` -/

/-- Any trapped layer `h ∈ ctx.T` that is ALSO trapped in `ctx.F_red K_max` cannot have a witness
`w_h` on `K_max` that is Red-triggered (`gap2Q w b w_h.u < w_h.x_u`). -/
lemma fred_trapped_witness_not_red_trig (ctx : CaseIICtx) (hk0 : ctx.k = 0)
    {K_max : Finset (Fin ctx.N)} (hK_max : K_max ∈ ctx.Ks)
    {h : ℕ} (hh_lt : ctx.Δ + layerW (ctx.F_red K_max) h < layerW ctx.F h)
    (w_h : TrappedWitness ctx h) (hK_eq : w_h.K_star = K_max) (hu2 : 2 ≤ w_h.u) :
    w_h.x_u ≤ gap2Q w_h.w_star w_h.b_star w_h.u := by
  by_contra htrig; push Not at htrig
  obtain ⟨x₀, hx₀S, c₀, hc₀, _, _, _, _, hn_eq, hm_eq⟩ := trappedWitness_to_UV w_h
  have hc₀_0 : c₀ = 0 := by omega
  subst hc₀_0
  simp only [hk0, add_zero, Nat.sub_zero] at hn_eq hm_eq
  set y₀ := x₀ + w_h.W₁
  have hy₀ : y₀ ∈ ctx.S_rest K_max := by
    unfold CaseIICtx.S_rest; rw [mem_finsetAdd_iff]
    refine ⟨x₀, hx₀S, w_h.W₁, ?_, rfl⟩
    rw [mem_achievableSet_iff]
    refine ⟨w_h.Ks₁, ?_, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
    intro K hKm
    have hKe := w_h.hKs₁ hKm
    rw [hK_eq, Finset.mem_erase, List.mem_toFinset] at hKe
    exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr hKe)
  have hx₀_le : x₀ ≤ ctx.d := ctx.hS x₀ hx₀S
  have hsumΔ : w_h.W₁ + K_max.card / 2 + w_h.W₂ + ctx.X.card = ctx.Δ := by
    have h := w_h.hsumΔ
    change w_h.W₁ + w_h.K_star.card / 2 + w_h.W₂ + ctx.X.card = ctx.Δ at h
    rwa [hK_eq] at h
  have hΔ_add := ctx.Δ_eq_Δ_rest_add hK_max
  have hw_eq : w_h.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK_eq]
  have hb_eq : w_h.b_star = bdryDef ctx.G ctx.D K_max := by simp [TrappedWitness.b_star, hK_eq]
  have hxu_lo : 2 ≤ w_h.x_u := by
    have := w_h.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv_lo : 2 ≤ w_h.y_v := w_h.hyv_lo
  have hxu_hi : w_h.x_u ≤ K_max.card / 2 := by
    have := w_h.hxu_hi; rw [← hK_eq]; exact this
  have hu_hd : w_h.u ≤ ctx.n.headD 0 :=
    le_headD_of_countGe_pos' ctx.hn (by omega : 1 ≤ countGe ctx.n w_h.u)
  have hrem_ge := exactRemQKCount_ge_sub ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k le_rfl hu_hd
  have hred_pos : y₀ < exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k w_h.u := by
    rw [← hw_eq, ← hb_eq] at hrem_ge ⊢
    simp only [hk0, Nat.sub_zero] at hrem_ge ⊢
    split_ifs at hrem_ge <;> omega
  have hblue_pos : ctx.d + ctx.Δ_rest K_max - y₀ < countGe ctx.m w_h.v := by omega
  have ⟨hh2, _⟩ := w_h.hh_bounds
  have huv := w_h.huv
  have ⟨hWh_sub, _⟩ := w_h.hWh_sub_Δ
  have hdom := F_red_dominates_UV ctx hK_max hy₀ hred_pos hblue_pos
    (by omega : 1 ≤ h) (by omega : 1 ≤ w_h.u) w_h.hv1
    (by omega : w_h.u + w_h.v = h + ctx.k + 1) le_rfl le_rfl
  rw [← hw_eq, ← hb_eq] at hdom
  split_ifs at hdom
  · omega
  · have hsub_z : w_h.u - ctx.k = w_h.u := by omega
    rw [hsub_z, Nat.min_eq_right (by omega)] at hdom
    omega

/-- Nuclear lemma: if `w_trig` (`w_trig.K_star = K_max`) is Red-triggered (`gap2Q < x_u`),
then NO layer `h` trapped in `ctx.F_red K_max` can have a witness `w_h` on `K_max` with
`w_h.u = w_trig.u` (nor `w_h.u ≤ w_trig.u ∧ w_h.v ≤ w_trig.v`). -/
lemma fred_trapped_witness_u_ne (ctx : CaseIICtx) (hk0 : ctx.k = 0)
    {K_max : Finset (Fin ctx.N)} (hK_max : K_max ∈ ctx.Ks)
    {h_trig : ℕ} (w_trig : TrappedWitness ctx h_trig) (hK_eq : w_trig.K_star = K_max)
    (hu2 : 2 ≤ w_trig.u) (_hv2 : 2 ≤ w_trig.v)
    (htrig_red : gap2Q w_trig.w_star w_trig.b_star w_trig.u < w_trig.x_u)
    {h : ℕ} (hh_lt : ctx.Δ + layerW (ctx.F_red K_max) h < layerW ctx.F h)
    (w_h : TrappedWitness ctx h) (hKh_eq : w_h.K_star = K_max) :
    w_h.u ≠ w_trig.u ∧ ¬ (w_h.u ≤ w_trig.u ∧ w_h.v ≤ w_trig.v) := by
  obtain ⟨x_t, hx_tS, c_t, hc_t, _, _, _, _, hnt_eq, hmt_eq⟩ := trappedWitness_to_UV w_trig
  have hc_t0 : c_t = 0 := by omega
  subst hc_t0
  simp only [hk0, add_zero, Nat.sub_zero] at hnt_eq hmt_eq
  set y_t := x_t + w_trig.W₁
  have hy_t : y_t ∈ ctx.S_rest K_max := by
    unfold CaseIICtx.S_rest; rw [mem_finsetAdd_iff]
    refine ⟨x_t, hx_tS, w_trig.W₁, ?_, rfl⟩
    rw [mem_achievableSet_iff]
    refine ⟨w_trig.Ks₁, ?_, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
    intro K hKm
    have hKe := w_trig.hKs₁ hKm
    rw [hK_eq, Finset.mem_erase, List.mem_toFinset] at hKe
    exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr hKe)
  have hxt_le : x_t ≤ ctx.d := ctx.hS x_t hx_tS
  have hsumΔt : w_trig.W₁ + K_max.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ := by
    have h := w_trig.hsumΔ
    change w_trig.W₁ + w_trig.K_star.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ at h
    rwa [hK_eq] at h
  have hΔ_add := ctx.Δ_eq_Δ_rest_add hK_max
  have hw_eq : w_trig.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK_eq]
  have hb_eq : w_trig.b_star = bdryDef ctx.G ctx.D K_max := by simp [TrappedWitness.b_star, hK_eq]
  have hxu_hi : w_trig.x_u ≤ K_max.card / 2 := by
    have := w_trig.hxu_hi; rw [← hK_eq]; exact this
  have hxu_lo : 2 ≤ w_trig.x_u := by
    have := w_trig.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv_lo : 2 ≤ w_trig.y_v := w_trig.hyv_lo
  have hu_hd : w_trig.u ≤ ctx.n.headD 0 :=
    le_headD_of_countGe_pos' ctx.hn (by omega : 1 ≤ countGe ctx.n w_trig.u)
  have hrem_ge := exactRemQKCount_ge_sub ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k le_rfl hu_hd
  have hred_pos : y_t < exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k w_trig.u := by
    rw [← hw_eq, ← hb_eq] at hrem_ge ⊢
    simp only [hk0, Nat.sub_zero] at hrem_ge ⊢
    split_ifs at hrem_ge <;> omega
  have hblue_t : ctx.d + ctx.Δ_rest K_max - y_t < countGe ctx.m w_trig.v := by omega
  obtain ⟨x_h, hx_hS, c_h, hc_h, _, _, _, _, hnh_eq, hmh_eq⟩ := trappedWitness_to_UV w_h
  have hc_h0 : c_h = 0 := by omega
  subst hc_h0
  simp only [hk0, add_zero, Nat.sub_zero] at hnh_eq hmh_eq
  have hxh_le : x_h ≤ ctx.d := ctx.hS x_h hx_hS
  have hsumΔh : w_h.W₁ + K_max.card / 2 + w_h.W₂ + ctx.X.card = ctx.Δ := by
    have h := w_h.hsumΔ
    change w_h.W₁ + w_h.K_star.card / 2 + w_h.W₂ + ctx.X.card = ctx.Δ at h
    rwa [hKh_eq] at h
  have ⟨hh2, _⟩ := w_h.hh_bounds
  have huvh := w_h.huv
  have ⟨hWh_sub, _⟩ := w_h.hWh_sub_Δ
  have hwh_eq : w_h.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hKh_eq]
  constructor
  · intro heq
    rw [heq] at hnh_eq
    have hblue_h : ctx.d + ctx.Δ_rest K_max - y_t < countGe ctx.m w_h.v := by omega
    have hdom := F_red_dominates_UV ctx hK_max hy_t hred_pos hblue_h
      (by omega : 1 ≤ h) w_h.hu1 w_h.hv1 (by omega : w_h.u + w_h.v = h + ctx.k + 1)
      (le_of_eq heq) le_rfl
    rw [heq] at hdom
    omega
  · rintro ⟨hu_le, hv_le⟩
    have hdom := F_red_dominates_UV ctx hK_max hy_t hred_pos hblue_t
      (by omega : 1 ≤ h) w_h.hu1 w_h.hv1 (by omega : w_h.u + w_h.v = h + ctx.k + 1)
      hu_le hv_le
    omega

/-! ### 2. `ctx.F_red K_max` Peeling Wrappers -/

/-- `degree_peel_sum_skip_one` wrapper on `ctx.F_red K_max`, allowing a single extra surplus `S_rem`
at some `h_t ∈ Icc 1 M` inside `ctx.F_red K_max`. -/
theorem remRed_close_skip_one (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M s h_t S_rem : ℕ} (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ ctx.D)
    (hht_lo : 1 ≤ h_t) (hht_hi : h_t ≤ M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hrem_surp : layerW ctx.F h_t + S_rem ≤ ctx.Δ + layerW (ctx.F_red K_max) h_t)
    (αf βf surp : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) ∧
      layerW ctx.F h + surp h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      αf h + βf h = h - 1 ∧ layerW ctx.F h + surp h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h))
    (hpay : layerW ctx.F s ≤ ctx.Δ + S_rem + (∑ h ∈ Finset.Icc (M + 1) (s - 1), surp h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surp h) + ctx.Bonus) : ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  have hpeel := degree_peel_sum_skip_one (D := ctx.D) hM1 hMs hsD hn_val ctx.hm (ctx.hS_rest K_max)
    (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt) αf βf
    (fun h hh => ⟨(hzo h hh).1, (hzo h hh).2.1⟩) (fun h hh => (hhi h hh).1)
  change (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h) +
    (∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard at hpeel
  have hht_mem : h_t ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hht_lo, hht_hi⟩
  have hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + S_rem ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h := by
    have h1 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW ctx.F h) hht_mem
    have h2 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW (ctx.F_red K_max) h) hht_mem
    have hrest : ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h ≤
        (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
      calc ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h
          ≤ ∑ h ∈ (Finset.Icc 1 M).erase h_t, (ctx.Δ + layerW (ctx.F_red K_max) h) :=
            Finset.sum_le_sum (fun h hh => hlow h (Finset.mem_of_mem_erase hh))
        _ = (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                Finset.card_erase_of_mem hht_mem, Nat.card_Icc]
            have : M + 1 - 1 - 1 = M - 1 := by omega
            rw [this]
    have hΔM : ctx.Δ + (M - 1) * ctx.Δ = M * ctx.Δ := by
      have : 1 + (M - 1) = M := by omega
      calc ctx.Δ + (M - 1) * ctx.Δ = (1 + (M - 1)) * ctx.Δ := by ring
        _ = M * ctx.Δ := by rw [this]
    omega
  have hmid_sum : (∑ h ∈ Finset.Icc (M + 1) (s - 1), layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (M + 1) (s - 1), surp h) ≤
      (s - 1 - M) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (M + 1) (s - 1), (layerW ctx.F h + surp h)
        ≤ ∑ h ∈ Finset.Icc (M + 1) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => (hzo h hh).2.2)
      _ = (s - 1 - M) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 1) = s - 1 - M := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surp h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surp h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => (hhi h hh).2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) hM1 hMs hsD
  have hD_mul : M * ctx.Δ + (s - 1 - M) * ctx.Δ + ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + (s - 1 - M) + 1 + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + (s - 1 - M) * ctx.Δ + ctx.Δ + (ctx.D - s) * ctx.Δ
        = (M + (s - 1 - M) + 1 + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he_tot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith

/-- `degree_peel_sum_topTau_zero_alpha1` wrapper on `ctx.F_red K_max` with surplus `S_rem` at `h_t ∈ Icc 1 M`. -/
theorem remRed_close_topTau_zero_alpha1 (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M α₀ β₀ h_t S_rem : ℕ} (hM3 : 3 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    (hht_lo : 1 ≤ h_t) (hht_hi : h_t ≤ M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hrem_surp : layerW ctx.F h_t + S_rem ≤ ctx.Δ + layerW (ctx.F_red K_max) h_t)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (if M = 3 then 1 else M / 2 + 1) ≤
      ctx.Δ + S_rem + tauAB ctx.H α₀ β₀ + ctx.Bonus) : ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_zero_alpha1 (D := ctx.D) hM3 hsum0 hone
    hn_val ctx.hm (ctx.hS_rest K_max) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt)
    αf βf (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      exact ⟨(hzo h hh).choose_spec.choose_spec.1, (hzo h hh).choose_spec.choose_spec.2.1⟩)
  change (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
    ctx.H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) at hpeel
  have hht_mem : h_t ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hht_lo, hht_hi⟩
  have hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + S_rem ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h := by
    have h1 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW ctx.F h) hht_mem
    have h2 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW (ctx.F_red K_max) h) hht_mem
    have hrest : ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h ≤
        (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
      calc ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h
          ≤ ∑ h ∈ (Finset.Icc 1 M).erase h_t, (ctx.Δ + layerW (ctx.F_red K_max) h) :=
            Finset.sum_le_sum (fun h hh => hlow h (Finset.mem_of_mem_erase hh))
        _ = (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                Finset.card_erase_of_mem hht_mem, Nat.card_Icc]
            have : M + 1 - 1 - 1 = M - 1 := by omega
            rw [this]
    have hΔM : ctx.Δ + (M - 1) * ctx.Δ = M * ctx.Δ := by
      have : 1 + (M - 1) = M := by omega
      calc ctx.Δ + (M - 1) * ctx.Δ = (1 + (M - 1)) * ctx.Δ := by ring
        _ = M * ctx.Δ := by rw [this]
    omega
  have hhi_sum : ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h ≤
      (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (M + 2) = ctx.D - (M + 1) := by omega
          rw [this]
  have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := M) (s := M + 1) (by omega) le_rfl hMD
  have hemp : Finset.Icc (M + 1) (M + 1 - 1) = ∅ := by
    ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hemp, Finset.sum_empty, add_zero] at hsplit
  have hD_mul : M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 1 + (ctx.D - (M + 1)) = ctx.D := by omega
    calc M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ
        = (M + 1 + (ctx.D - (M + 1))) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he_tot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith

/-- `degree_peel_sum_topTau_skip_alpha1` wrapper on `ctx.F_red K_max` with surplus `S_rem` at `h_t ∈ Icc 1 M`. -/
theorem remRed_close_topTau_skip_alpha1 (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M s α₀ β₀ h_t S_rem : ℕ} (hM3 : 3 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    (hht_lo : 1 ≤ h_t) (hht_hi : h_t ≤ M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hrem_surp : layerW ctx.F h_t + S_rem ≤ ctx.Δ + layerW (ctx.F_red K_max) h_t)
    (hzo_mid : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s + (if M = 3 then 1 else M / 2 + 1) ≤
      2 * ctx.Δ + S_rem + tauAB ctx.H α₀ β₀ + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo_mid h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo_mid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_alpha1 (D := ctx.D) hM3 hs hsum0 hone
    hn_val ctx.hm (ctx.hS_rest K_max) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt)
    αf βf
    (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      exact ⟨(hzo_mid h hh).choose_spec.choose_spec.1, (hzo_mid h hh).choose_spec.choose_spec.2.1⟩)
    (fun h hh => by
      have hnot : h ∉ Finset.Icc (M + 2) (s - 1) := by
        simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hnot, dif_pos hh]
      exact (hhi h hh).choose_spec.choose_spec.1)
  change (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
    ctx.H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) at hpeel
  have hht_mem : h_t ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hht_lo, hht_hi⟩
  have hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + S_rem ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h := by
    have h1 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW ctx.F h) hht_mem
    have h2 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW (ctx.F_red K_max) h) hht_mem
    have hrest : ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h ≤
        (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
      calc ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h
          ≤ ∑ h ∈ (Finset.Icc 1 M).erase h_t, (ctx.Δ + layerW (ctx.F_red K_max) h) :=
            Finset.sum_le_sum (fun h hh => hlow h (Finset.mem_of_mem_erase hh))
        _ = (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                Finset.card_erase_of_mem hht_mem, Nat.card_Icc]
            have : M + 1 - 1 - 1 = M - 1 := by omega
            rw [this]
    have hΔM : ctx.Δ + (M - 1) * ctx.Δ = M * ctx.Δ := by
      have : 1 + (M - 1) = M := by omega
      calc ctx.Δ + (M - 1) * ctx.Δ = (1 + (M - 1)) * ctx.Δ := by ring
        _ = M * ctx.Δ := by rw [this]
    omega
  have hmid_sum : ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h ≤
      (s - 1 - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo_mid h hh).choose_spec.choose_spec.2.2)
      _ = (s - 1 - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 2) = s - 1 - (M + 1) := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hnot : h ∉ Finset.Icc (M + 2) (s - 1) := by
              simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hnot, dif_pos hh]
            exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := M + 1) (s := s) (by omega) hs hsD
  have hIccM1 : ∑ h ∈ Finset.Icc 1 (M + 1), layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + layerW ctx.F (M + 1) := by
    have h1 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  have hD_mul : M * ctx.Δ + 2 * ctx.Δ + (s - 1 - (M + 1)) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 2 + (s - 1 - (M + 1)) + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + 2 * ctx.Δ + (s - 1 - (M + 1)) * ctx.Δ + (ctx.D - s) * ctx.Δ
        = (M + 2 + (s - 1 - (M + 1)) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he_tot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith

/-- `degree_peel_sum_topTau_zero_alpha_ge3` wrapper on `ctx.F_red K_max` (`M ∈ {5, 6, 7}`, slack `4`). -/
theorem remRed_close_topTau_zero_alpha_ge3 (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M α₀ β₀ h_t S_rem : ℕ} (hM5 : 5 ≤ M) (hM7 : M ≤ 7) (hMD : M + 1 ≤ ctx.D)
    (hα2 : 2 ≤ α₀) (hβ2 : 2 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (hht_lo : 1 ≤ h_t) (hht_hi : h_t ≤ M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hrem_surp : layerW ctx.F h_t + S_rem ≤ ctx.Δ + layerW (ctx.F_red K_max) h_t)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + 4 ≤ ctx.Δ + S_rem + tauAB ctx.H α₀ β₀ + ctx.Bonus) : ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_zero_alpha_ge3 (D := ctx.D) hM5 hM7 hα2 hβ2 hsum0
    hn_val ctx.hm (ctx.hS_rest K_max) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt)
    αf βf (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      exact ⟨(hzo h hh).choose_spec.choose_spec.1, (hzo h hh).choose_spec.choose_spec.2.1⟩)
  change (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 4 at hpeel
  have hht_mem : h_t ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hht_lo, hht_hi⟩
  have hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + S_rem ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h := by
    have h1 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW ctx.F h) hht_mem
    have h2 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW (ctx.F_red K_max) h) hht_mem
    have hrest : ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h ≤
        (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
      calc ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h
          ≤ ∑ h ∈ (Finset.Icc 1 M).erase h_t, (ctx.Δ + layerW (ctx.F_red K_max) h) :=
            Finset.sum_le_sum (fun h hh => hlow h (Finset.mem_of_mem_erase hh))
        _ = (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                Finset.card_erase_of_mem hht_mem, Nat.card_Icc]
            have : M + 1 - 1 - 1 = M - 1 := by omega
            rw [this]
    have hΔM : ctx.Δ + (M - 1) * ctx.Δ = M * ctx.Δ := by
      have : 1 + (M - 1) = M := by omega
      calc ctx.Δ + (M - 1) * ctx.Δ = (1 + (M - 1)) * ctx.Δ := by ring
        _ = M * ctx.Δ := by rw [this]
    omega
  have hhi_sum : ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h ≤
      (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (M + 2) = ctx.D - (M + 1) := by omega
          rw [this]
  have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := M) (s := M + 1) (by omega) le_rfl hMD
  have hemp : Finset.Icc (M + 1) (M + 1 - 1) = ∅ := by
    ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hemp, Finset.sum_empty, add_zero] at hsplit
  have hD_mul : M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 1 + (ctx.D - (M + 1)) = ctx.D := by omega
    calc M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ
        = (M + 1 + (ctx.D - (M + 1))) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he_tot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith

/-- `degree_peel_sum_double_tau_M2_zero` wrapper on `ctx.F_red K_max`. -/
theorem remRed_close_double_tau_M2_zero (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {α₂ β₂ : ℕ} (hsum2 : α₂ + β₂ = 3)
    (hlow : ∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hzo5 : ∀ h ∈ Finset.Icc 5 ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F 3 + layerW ctx.F 4 ≤ 2 * ctx.Δ + 2 * tauAB ctx.H α₂ β₂ + ctx.Bonus) :
    ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 5 ctx.D then (hzo5 h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 5 ctx.D then (hzo5 h hh).choose_spec.choose else 0
  have hD5 := ctx.hD5
  have hpeel := degree_peel_sum_double_tau_M2_zero (D := ctx.D) (by omega) hsum2
    hn_val ctx.hm (ctx.hS_rest K_max) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt)
    αf βf (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      exact ⟨(hzo5 h hh).choose_spec.choose_spec.1, (hzo5 h hh).choose_spec.choose_spec.2.1⟩)
  change (∑ h ∈ Finset.Icc 1 2, layerW (ctx.F_red K_max) h) + 2 * tauAB ctx.H α₂ β₂ +
    (∑ h ∈ Finset.Icc 5 ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤
      2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW (ctx.F_red K_max) h := by
    calc ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 2, (ctx.Δ + layerW (ctx.F_red K_max) h) := Finset.sum_le_sum hlow
      _ = 2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW (ctx.F_red K_max) h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
  have hhi_sum : ∑ h ∈ Finset.Icc 5 ctx.D, layerW ctx.F h ≤
      (ctx.D - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 5 ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 5 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 5 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo5 h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 5 ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - 5 = ctx.D - 4 := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 2, layerW ctx.F h) + layerW ctx.F 3 + layerW ctx.F 4 +
      ∑ h ∈ Finset.Icc 5 ctx.D, layerW ctx.F h := by
    have h1 := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := 3) (s := 4) (D := ctx.D) (by omega) (by omega) (by omega)
    have hemp : Finset.Icc 4 3 = ∅ := by decide
    have hIcc3 : ∑ h ∈ Finset.Icc 1 3, layerW ctx.F h =
        (∑ h ∈ Finset.Icc 1 2, layerW ctx.F h) + layerW ctx.F 3 := by
      have hu : Finset.Icc 1 3 = insert 3 (Finset.Icc 1 2) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp), add_comm]
    change ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 3, layerW ctx.F h) + (∑ h ∈ Finset.Icc 4 3, layerW ctx.F h) +
      layerW ctx.F 4 + ∑ h ∈ Finset.Icc 5 ctx.D, layerW ctx.F h at h1
    rw [hemp, Finset.sum_empty, add_zero, hIcc3] at h1; exact h1
  have hD_mul : 2 * ctx.Δ + 2 * ctx.Δ + (ctx.D - 4) * ctx.Δ = ctx.D * ctx.Δ := by
    have : 2 + 2 + (ctx.D - 4) = ctx.D := by omega
    calc 2 * ctx.Δ + 2 * ctx.Δ + (ctx.D - 4) * ctx.Δ = (2 + 2 + (ctx.D - 4)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he_tot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith

/-- `degree_peel_sum_double_tau_M2_skip` wrapper on `ctx.F_red K_max`. -/
theorem remRed_close_double_tau_M2_skip (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {s₃ α₂ β₂ : ℕ} (hs5 : 5 ≤ s₃) (hsD : s₃ ≤ ctx.D) (hsum2 : α₂ + β₂ = 3)
    (hlow : ∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hzo_mid : ∀ h ∈ Finset.Icc 5 (s₃ - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s₃ + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 3 + layerW ctx.F 4 + layerW ctx.F s₃ ≤
      3 * ctx.Δ + 2 * tauAB ctx.H α₂ β₂ + (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 5 (s₃ - 1) then (hzo_mid h h1).choose
    else if h2 : h ∈ Finset.Icc (s₃ + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 5 (s₃ - 1) then (hzo_mid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s₃ + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_double_tau_M2_skip (D := ctx.D) hs5 hsD hsum2
    hn_val ctx.hm (ctx.hS_rest K_max) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt)
    αf βf
    (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      exact ⟨(hzo_mid h hh).choose_spec.choose_spec.1, (hzo_mid h hh).choose_spec.choose_spec.2.1⟩)
    (fun h hh => by
      have hnot : h ∉ Finset.Icc 5 (s₃ - 1) := by
        simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hnot, dif_pos hh]
      exact (hhi h hh).choose_spec.choose_spec.1)
  change (∑ h ∈ Finset.Icc 1 2, layerW (ctx.F_red K_max) h) + 2 * tauAB ctx.H α₂ β₂ +
    (∑ h ∈ Finset.Icc 5 (s₃ - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤
      2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW (ctx.F_red K_max) h := by
    calc ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 2, (ctx.Δ + layerW (ctx.F_red K_max) h) := Finset.sum_le_sum hlow
      _ = 2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW (ctx.F_red K_max) h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
  have hmid_sum : ∑ h ∈ Finset.Icc 5 (s₃ - 1), layerW ctx.F h ≤
      (s₃ - 5) * ctx.Δ + ∑ h ∈ Finset.Icc 5 (s₃ - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 5 (s₃ - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 5 (s₃ - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo_mid h hh).choose_spec.choose_spec.2.2)
      _ = (s₃ - 5) * ctx.Δ + ∑ h ∈ Finset.Icc 5 (s₃ - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s₃ - 1 + 1 - 5 = s₃ - 5 := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, surpHi h) ≤
      (ctx.D - s₃) * ctx.Δ + ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hnot : h ∉ Finset.Icc 5 (s₃ - 1) := by
              simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hnot, dif_pos hh]
            exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s₃) * ctx.Δ + ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s₃ + 1) = ctx.D - s₃ := by omega
          rw [this]
  have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := 4) (s := s₃) (by omega) hs5 hsD
  change ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
    (∑ h ∈ Finset.Icc 1 4, layerW ctx.F h) + (∑ h ∈ Finset.Icc 5 (s₃ - 1), layerW ctx.F h) +
    layerW ctx.F s₃ + ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, layerW ctx.F h at hsplit
  have hIcc4 : ∑ h ∈ Finset.Icc 1 4, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 2, layerW ctx.F h) + layerW ctx.F 3 + layerW ctx.F 4 := by
    have h1 : Finset.Icc 1 4 = insert 4 (insert 3 (Finset.Icc 1 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hD_mul : 2 * ctx.Δ + 3 * ctx.Δ + (s₃ - 5) * ctx.Δ + (ctx.D - s₃) * ctx.Δ = ctx.D * ctx.Δ := by
    have : 2 + 3 + (s₃ - 5) + (ctx.D - s₃) = ctx.D := by omega
    calc 2 * ctx.Δ + 3 * ctx.Δ + (s₃ - 5) * ctx.Δ + (ctx.D - s₃) * ctx.Δ
        = (2 + 3 + (s₃ - 5) + (ctx.D - s₃)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he_tot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith

/-! ### `k = 0` `F_red` / `F_blue` Dominance & `close_or_isolate_F_rem` Engine -/

/-- When `ctx.k = 0` and `w_trig` (`w_trig.K_star = K_max`, `2 ≤ u, v`) is Red-triggered,
`ctx.F_red K_max` is valid/nontrivial, untraps `Icc 1 (min u v)`, and untraps `h_trig` with `w* - q_u` surplus. -/
lemma triggered_k0_Fred_bounds (ctx : CaseIICtx) (hk0 : ctx.k = 0)
    {K_max : Finset (Fin ctx.N)} (hK_max : K_max ∈ ctx.Ks) {h_trig : ℕ}
    (w_trig : TrappedWitness ctx h_trig) (hK_eq : w_trig.K_star = K_max)
    (hu2 : 2 ≤ w_trig.u) (hv2 : 2 ≤ w_trig.v)
    (htrig_red : gap2Q w_trig.w_star w_trig.b_star w_trig.u < w_trig.x_u) :
    1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1 ∧
    (∀ h ∈ Finset.Icc 1 (min w_trig.u w_trig.v),
      layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_red K_max) h) ∧
    layerW ctx.F h_trig + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) ≤
      ctx.Δ + layerW (ctx.F_red K_max) h_trig := by
  obtain ⟨x₀, hx₀S, c₀, hc₀, _, _, _, _, hn_eq, hm_eq⟩ := trappedWitness_to_UV w_trig
  have hc₀_0 : c₀ = 0 := by omega
  subst hc₀_0
  simp only [hk0, add_zero, Nat.sub_zero] at hn_eq hm_eq
  set y₀ := x₀ + w_trig.W₁
  have hy₀ : y₀ ∈ ctx.S_rest K_max := by
    unfold CaseIICtx.S_rest
    rw [mem_finsetAdd_iff]
    refine ⟨x₀, hx₀S, w_trig.W₁, ?_, rfl⟩
    rw [mem_achievableSet_iff]
    refine ⟨w_trig.Ks₁, ?_, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
    intro K hKm
    have hKe := w_trig.hKs₁ hKm
    rw [hK_eq, Finset.mem_erase, List.mem_toFinset] at hKe
    exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr hKe)
  have hx₀_le : x₀ ≤ ctx.d := ctx.hS x₀ hx₀S
  have hsumΔ : w_trig.W₁ + K_max.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ := by
    have h := w_trig.hsumΔ
    change w_trig.W₁ + w_trig.K_star.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ at h
    rwa [hK_eq] at h
  have hΔ_add := ctx.Δ_eq_Δ_rest_add hK_max
  have hw_eq : w_trig.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK_eq]
  have hb_eq : w_trig.b_star = bdryDef ctx.G ctx.D K_max := by simp [TrappedWitness.b_star, hK_eq]
  have hΔ_rest_eq : ctx.Δ_rest K_max = w_trig.W₁ + w_trig.W₂ + ctx.X.card := by omega
  have hxu_lo : 2 ≤ w_trig.x_u := by
    have := w_trig.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv_lo : 2 ≤ w_trig.y_v := w_trig.hyv_lo
  have hxu_hi : w_trig.x_u ≤ K_max.card / 2 := by
    have := w_trig.hxu_hi; rw [← hK_eq]; exact this
  have hu_hd : w_trig.u ≤ ctx.n.headD 0 :=
    le_headD_of_countGe_pos' ctx.hn (by omega : 1 ≤ countGe ctx.n w_trig.u)
  have hrem_ge := exactRemQKCount_ge_sub ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k le_rfl hu_hd
  have hred_pos : y₀ < exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k w_trig.u := by
    rw [← hw_eq, ← hb_eq] at hrem_ge ⊢
    simp only [hk0, Nat.sub_zero] at hrem_ge ⊢
    split_ifs at hrem_ge <;> omega
  have hblue_pos : ctx.d + ctx.Δ_rest K_max - y₀ < countGe ctx.m w_trig.v := by omega
  have hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1 :=
    lt_of_le_of_lt (Nat.zero_le y₀)
      (lt_of_lt_of_le hred_pos (exactRemQKCount_antitone ctx.n _ _ _ (by omega : 1 ≤ w_trig.u)))
  refine ⟨hnt, ?_, ?_⟩
  · intro h hh
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hh_le⟩
    by_cases hW_pos : 1 ≤ layerW ctx.F h
    · obtain ⟨x, hxS, U, V, hU1, hV1, hUV, _, _, hWeq⟩ :=
        layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS hh1 hW_pos
      change layerW ctx.F h = countGe ctx.n U + countGe ctx.m V - ctx.d - 1 at hWeq
      have hU_le : U ≤ w_trig.u := by have := le_min_iff.mp hh_le; omega
      have hV_le : V ≤ w_trig.v := by have := le_min_iff.mp hh_le; omega
      have hdom := F_red_dominates_UV ctx hK_max hy₀ hred_pos hblue_pos hh1 hU1 hV1 hUV hU_le hV_le
      omega
    · omega
  · have ⟨hh2, _⟩ := w_trig.hh_bounds
    have huv := w_trig.huv
    have ⟨hWh_sub, _⟩ := w_trig.hWh_sub_Δ
    have hWh_ge : ctx.Δ < layerW ctx.F h_trig := (mem_trappedLayers_iff.mp w_trig.hhT).2 |> lt_of_le_of_lt (Nat.le_add_right _ _)
    have hdom := F_red_dominates_UV ctx hK_max hy₀ hred_pos hblue_pos
      (by omega : 1 ≤ h_trig) (by omega : 1 ≤ w_trig.u) (by omega : 1 ≤ w_trig.v)
      (by omega : w_trig.u + w_trig.v = h_trig + ctx.k + 1) le_rfl le_rfl
    rw [← hw_eq, ← hb_eq] at hdom
    split_ifs at hdom
    · omega
    · have hsub_z : w_trig.u - ctx.k = w_trig.u := by omega
      rw [hsub_z, Nat.min_eq_right (by omega)] at hdom
      omega

/-- Symmetric Blue-triggered version of `triggered_k0_Fred_bounds` (`ctx.F_blue K_max`). -/
lemma triggered_k0_Fblue_bounds (ctx : CaseIICtx) (hk0 : ctx.k = 0)
    {K_max : Finset (Fin ctx.N)} (hK_max : K_max ∈ ctx.Ks) {h_trig : ℕ}
    (w_trig : TrappedWitness ctx h_trig) (hK_eq : w_trig.K_star = K_max)
    (hu2 : 2 ≤ w_trig.u) (hv2 : 2 ≤ w_trig.v)
    (htrig_blue : gap2Q w_trig.w_star w_trig.b_star w_trig.v < w_trig.y_v) :
    1 ≤ exactRemQKCount ctx.m (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1 ∧
    (∀ h ∈ Finset.Icc 1 (min w_trig.u w_trig.v),
      layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_blue K_max) h) ∧
    layerW ctx.F h_trig + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.v) ≤
      ctx.Δ + layerW (ctx.F_blue K_max) h_trig := by
  obtain ⟨x₀, hx₀S, c₀, hc₀, _, _, _, _, hn_eq, hm_eq⟩ := trappedWitness_to_UV w_trig
  have hc₀_0 : c₀ = 0 := by omega
  subst hc₀_0
  simp only [hk0, add_zero, Nat.sub_zero] at hn_eq hm_eq
  set y₀ := x₀ + w_trig.W₁
  have hy₀ : y₀ ∈ ctx.S_rest K_max := by
    unfold CaseIICtx.S_rest
    rw [mem_finsetAdd_iff]
    refine ⟨x₀, hx₀S, w_trig.W₁, ?_, rfl⟩
    rw [mem_achievableSet_iff]
    refine ⟨w_trig.Ks₁, ?_, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
    intro K hKm
    have hKe := w_trig.hKs₁ hKm
    rw [hK_eq, Finset.mem_erase, List.mem_toFinset] at hKe
    exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr hKe)
  have hx₀_le : x₀ ≤ ctx.d := ctx.hS x₀ hx₀S
  have hsumΔ : w_trig.W₁ + K_max.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ := by
    have h := w_trig.hsumΔ
    change w_trig.W₁ + w_trig.K_star.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ at h
    rwa [hK_eq] at h
  have hΔ_add := ctx.Δ_eq_Δ_rest_add hK_max
  have hw_eq : w_trig.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK_eq]
  have hb_eq : w_trig.b_star = bdryDef ctx.G ctx.D K_max := by simp [TrappedWitness.b_star, hK_eq]
  have hΔ_rest_eq : ctx.Δ_rest K_max = w_trig.W₁ + w_trig.W₂ + ctx.X.card := by omega
  have hxu_lo : 2 ≤ w_trig.x_u := by
    have := w_trig.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv_lo : 2 ≤ w_trig.y_v := w_trig.hyv_lo
  have hyv_hi : w_trig.y_v ≤ K_max.card / 2 := by
    have := w_trig.hyv_hi; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at this ⊢
    rw [← hK_eq]; omega
  have hv_hd : w_trig.v ≤ ctx.m.headD 0 :=
    le_headD_of_countGe_pos' ctx.hm (by omega : 1 ≤ countGe ctx.m w_trig.v)
  have hrem_ge := exactRemQKCount_ge_sub ctx.m (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k le_rfl hv_hd
  have hred_pos : y₀ < countGe ctx.n w_trig.u := by omega
  have hblue_pos : ctx.d + ctx.Δ_rest K_max - y₀ <
      exactRemQKCount ctx.m (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k w_trig.v := by
    rw [← hw_eq, ← hb_eq] at hrem_ge ⊢
    simp only [hk0, Nat.sub_zero] at hrem_ge ⊢
    split_ifs at hrem_ge <;> omega
  have hmt : 1 ≤ exactRemQKCount ctx.m (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1 :=
    lt_of_le_of_lt (Nat.zero_le _)
      (lt_of_lt_of_le hblue_pos (exactRemQKCount_antitone ctx.m _ _ _ (by omega : 1 ≤ w_trig.v)))
  refine ⟨hmt, ?_, ?_⟩
  · intro h hh
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hh_le⟩
    by_cases hW_pos : 1 ≤ layerW ctx.F h
    · obtain ⟨x, hxS, U, V, hU1, hV1, hUV, _, _, hWeq⟩ :=
        layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS hh1 hW_pos
      change layerW ctx.F h = countGe ctx.n U + countGe ctx.m V - ctx.d - 1 at hWeq
      have hU_le : U ≤ w_trig.u := by have := le_min_iff.mp hh_le; omega
      have hV_le : V ≤ w_trig.v := by have := le_min_iff.mp hh_le; omega
      have hdom := F_blue_dominates_UV ctx hK_max hy₀ hred_pos hblue_pos hh1 hU1 hV1 hUV hU_le hV_le
      omega
    · omega
  · have ⟨hh2, _⟩ := w_trig.hh_bounds
    have huv := w_trig.huv
    have ⟨hWh_sub, _⟩ := w_trig.hWh_sub_Δ
    have hWh_ge : ctx.Δ < layerW ctx.F h_trig := (mem_trappedLayers_iff.mp w_trig.hhT).2 |> lt_of_le_of_lt (Nat.le_add_right _ _)
    have hdom := F_blue_dominates_UV ctx hK_max hy₀ hred_pos hblue_pos
      (by omega : 1 ≤ h_trig) (by omega : 1 ≤ w_trig.u) (by omega : 1 ≤ w_trig.v)
      (by omega : w_trig.u + w_trig.v = h_trig + ctx.k + 1) le_rfl le_rfl
    rw [← hw_eq, ← hb_eq] at hdom
    split_ifs at hdom
    · omega
    · have hsub_z : w_trig.v - ctx.k = w_trig.v := by omega
      rw [hsub_z, Nat.min_eq_right (by omega)] at hdom
      omega

/-- Unified `F_rem` closure engine: given `F_rem` (`F_red K_max` or `F_blue K_max`) that untraps
`1 .. min u v` and `h_trig` and supports `rem` / `dpZ` / `dpAB` closures, automatically closes
`T_rem = ∅`, `Bad_rem = ∅`, single-skip on `ctx.F'`, and single-skip on `F_rem`, returning
only the genuine multi-bad residual case (`min u v + 1 ≤ h_rem`, `h_rem ≠ h_trig`, `Bad_rem ≠ ∅`). -/
lemma close_or_isolate_F_rem (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx)
    (hnotC1 : ¬ ∀ h ∈ Finset.Icc (ctx.T.min' ctx.hT_ne) ctx.D, IsZOCovered ctx h)
    {h_trig S_trig : ℕ} (w_trig : TrappedWitness ctx h_trig)
    (hu2 : 2 ≤ w_trig.u) (hv2 : 2 ≤ w_trig.v)
    (htrig_tau : (layerW ctx.F h_trig - ctx.Δ) + S_trig ≤ tauAB ctx.H (w_trig.u - 1) (w_trig.v - 1))
    {F_rem : Finset (List ℕ × List ℕ)}
    (hlow_uv : ∀ h ∈ Finset.Icc 1 (min w_trig.u w_trig.v), layerW ctx.F h ≤ ctx.Δ + layerW F_rem h)
    (htrig_untrap : layerW ctx.F h_trig ≤ ctx.Δ + layerW F_rem h_trig)
    (hclose_rem :
      ((∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
        ctx.D * ctx.Δ + ctx.E_const + ∑ h ∈ Finset.Icc 1 ctx.D, layerW F_rem h) → ctx.Goal)
    (hclose_dpZ : ∀ {M : ℕ}, 1 ≤ M → M ≤ ctx.D → ∀ (αf βf : ℕ → ℕ),
      (∀ h ∈ Finset.Icc (M + 1) ctx.D,
        αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) →
      ((∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
        ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW F_rem h) +
          ∑ h ∈ Finset.Icc (M + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) → ctx.Goal)
    (hclose_dpAB : ∀ {M : ℕ}, 1 ≤ M → M + 1 ≤ ctx.D → ∀ (αf βf : ℕ → ℕ),
      (∀ h ∈ Finset.Icc (M + 2) ctx.D, αf h + βf h = h - 1) →
      ((∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
        ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW F_rem h) +
          ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) → ctx.Goal)
    (hres : ∀ (h_rem : ℕ), min w_trig.u w_trig.v + 1 ≤ h_rem → h_rem ≤ ctx.D → h_rem ≠ h_trig →
      ctx.Δ + layerW F_rem h_rem < layerW ctx.F h_rem →
      (∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW ctx.F h ≤ ctx.Δ + layerW F_rem h) →
      (∃ h_bad ∈ Finset.Icc h_rem ctx.D, ¬ IsZOCovered ctx h_bad) →
      (h_rem < h_trig → ctx.Δ + S_trig + ctx.Bonus < layerW ctx.F h_rem) →
      ctx.Goal) :
    ctx.Goal := by
  set h_min0 := ctx.T.min' ctx.hT_ne
  have hh_min0_T : h_min0 ∈ ctx.T := Finset.min'_mem ctx.T ctx.hT_ne
  have ⟨hmin0_ge2, hmin0_leD⟩ := (ctx.witness_of_mem_T hh_min0_T).hh_bounds
  set M₀ := h_min0 - 1
  have hlow0 : ∀ h ∈ Finset.Icc 1 M₀, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h :=
    untrapped_low_le ctx (fun h hh ht => by
      have := Finset.min'_le ctx.T h ht
      have := (Finset.mem_Icc.mp hh).2; omega)
  set Bad₀ := (Finset.Icc (M₀ + 1) ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
  have hBad0_ne : Bad₀.Nonempty := by
    push Not at hnotC1
    rcases hnotC1 with ⟨h, hhI, hnotZ⟩
    exact ⟨h, Finset.mem_filter.mpr ⟨by simpa [M₀, Nat.sub_add_cancel (by omega : 1 ≤ h_min0)] using hhI, hnotZ⟩⟩
  set s₁ := Bad₀.min' hBad0_ne
  have hs₁_mem : s₁ ∈ Bad₀ := Finset.min'_mem Bad₀ hBad0_ne
  have ⟨hs₁_I, hs₁_notZ⟩ := Finset.mem_filter.mp hs₁_mem
  have ⟨hs₁_lo, hs₁_hi⟩ := Finset.mem_Icc.mp hs₁_I
  by_cases hskip_F' : s₁ < h_trig ∧ layerW ctx.F s₁ ≤ ctx.Δ + S_trig + ctx.Bonus
  · rcases hskip_F' with ⟨hs₁_lt, hs₁_pay⟩
    have hzo_mid : ∀ h ∈ Finset.Icc (M₀ + 1) (s₁ - 1), IsZOCovered ctx h := fun h hh => by
      by_contra hnz
      have ⟨hh1, hh2⟩ := Finset.mem_Icc.mp hh
      have hm : h ∈ Bad₀ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh1, by omega⟩, hnz⟩
      have := Finset.min'_le Bad₀ h hm; omega
    have htau_hi : ∀ h ∈ Finset.Icc (s₁ + 1) ctx.D, HasTauBound ctx h := fun h hh => by
      have ⟨hh1, hh2⟩ := Finset.mem_Icc.mp hh
      exact trig_all_hasTauBound ctx hnoFB (Finset.mem_Icc.mpr ⟨by omega, hh2⟩)
    let αf : ℕ → ℕ := fun h =>
      if h = h_trig then w_trig.u - 1
      else if h1 : h ∈ Finset.Icc (M₀ + 1) (s₁ - 1) then (hzo_mid h h1).choose
      else if h2 : h ∈ Finset.Icc (s₁ + 1) ctx.D then (htau_hi h h2).choose else 0
    let βf : ℕ → ℕ := fun h =>
      if h = h_trig then w_trig.v - 1
      else if h1 : h ∈ Finset.Icc (M₀ + 1) (s₁ - 1) then (hzo_mid h h1).choose_spec.choose
      else if h2 : h ∈ Finset.Icc (s₁ + 1) ctx.D then (htau_hi h h2).choose_spec.choose else 0
    let surp : ℕ → ℕ := fun h => if h = h_trig then S_trig else 0
    have ⟨_, htrig_leD⟩ := w_trig.hh_bounds
    have hWh_trig_gt : ctx.Δ < layerW ctx.F h_trig :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (mem_trappedLayers_iff.mp w_trig.hhT).2
    refine trig_close_skip_one ctx (M := M₀) (s := s₁) (by omega) hs₁_lo hs₁_hi hlow0 αf βf surp ?_ ?_ ?_
    · intro h hh
      have hne : h ≠ h_trig := by have := (Finset.mem_Icc.mp hh).2; omega
      simp only [αf, βf, surp, if_neg hne, dif_pos hh, add_zero]
      exact (hzo_mid h hh).choose_spec.choose_spec
    · intro h hh
      by_cases heq : h = h_trig
      · subst heq
        simp only [αf, βf, surp, ↓reduceIte]
        exact ⟨by have := w_trig.huv; omega, by omega⟩
      · have hni : h ∉ Finset.Icc (M₀ + 1) (s₁ - 1) := by
          simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
        simp only [αf, βf, surp, if_neg heq, dif_neg hni, dif_pos hh, add_zero]
        exact (htau_hi h hh).choose_spec.choose_spec
    · have hmem_hi : h_trig ∈ Finset.Icc (s₁ + 1) ctx.D := Finset.mem_Icc.mpr ⟨by omega, htrig_leD⟩
      have hge : S_trig ≤ ∑ h ∈ Finset.Icc (s₁ + 1) ctx.D, surp h := by
        have := Finset.single_le_sum (f := surp) (fun _ _ => Nat.zero_le _) hmem_hi
        simpa [surp] using this
      omega
  · set T_rem := (Finset.Icc 1 ctx.D).filter (fun h => ctx.Δ + layerW F_rem h < layerW ctx.F h)
    by_cases hTrem_ne : T_rem.Nonempty
    · set h_rem := T_rem.min' hTrem_ne
      have hhrem_mem : h_rem ∈ T_rem := Finset.min'_mem T_rem hTrem_ne
      have ⟨hhrem_I, hhrem_lt⟩ := Finset.mem_filter.mp hhrem_mem
      have ⟨hhrem_1, hhrem_D⟩ := Finset.mem_Icc.mp hhrem_I
      have hhrem_gt_uv : min w_trig.u w_trig.v + 1 ≤ h_rem := by
        by_contra hle; push Not at hle
        have := hlow_uv h_rem (Finset.mem_Icc.mpr ⟨hhrem_1, by omega⟩); omega
      have hhrem_ne_trig : h_rem ≠ h_trig := by
        intro heq; rw [heq] at hhrem_lt; omega
      set M_rem := h_rem - 1
      have hMrem_ge2 : 2 ≤ M_rem := by have := le_min hu2 hv2; omega
      have hlow_rem : ∀ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h ≤ ctx.Δ + layerW F_rem h := fun h hh => by
        by_contra hgt; push Not at hgt
        have hm : h ∈ T_rem := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩, hgt⟩
        have := Finset.min'_le T_rem h hm; have := (Finset.mem_Icc.mp hh).2; omega
      by_cases hall_ZO_rem : ∀ h ∈ Finset.Icc h_rem ctx.D, IsZOCovered ctx h
      · have hEq_Icc : Finset.Icc (M_rem + 1) ctx.D = Finset.Icc h_rem ctx.D := by
          have : M_rem + 1 = h_rem := by omega
          rw [this]
        let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc h_rem ctx.D then (hall_ZO_rem h hh).choose else 0
        let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc h_rem ctx.D then (hall_ZO_rem h hh).choose_spec.choose else 0
        refine hclose_dpZ (M := M_rem) (by omega) (by omega) αf βf ?_ ?_
        · intro h hh; rw [hEq_Icc] at hh; simp only [αf, βf, dif_pos hh]
          have hs := (hall_ZO_rem h hh).choose_spec.choose_spec
          exact ⟨hs.1, hs.2.1⟩
        · have hlow_sum : ∑ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h ≤
              M_rem * ctx.Δ + ∑ h ∈ Finset.Icc 1 M_rem, layerW F_rem h := by
            calc ∑ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h
                ≤ ∑ h ∈ Finset.Icc 1 M_rem, (ctx.Δ + layerW F_rem h) := Finset.sum_le_sum hlow_rem
              _ = M_rem * ctx.Δ + ∑ h ∈ Finset.Icc 1 M_rem, layerW F_rem h := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
          have hhi_sum : ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, layerW ctx.F h ≤
              (ctx.D - M_rem) * ctx.Δ + ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
            calc ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, layerW ctx.F h
                ≤ ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
                  Finset.sum_le_sum (fun h hh => by
                    rw [hEq_Icc] at hh; simp only [αf, βf, dif_pos hh]
                    exact (hall_ZO_rem h hh).choose_spec.choose_spec.2.2)
              _ = (ctx.D - M_rem) * ctx.Δ + ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
                  have : ctx.D + 1 - (M_rem + 1) = ctx.D - M_rem := by omega
                  rw [this]
          have hpart : Finset.Icc 1 ctx.D = Finset.Icc 1 M_rem ∪ Finset.Icc (M_rem + 1) ctx.D := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hd : Disjoint (Finset.Icc 1 M_rem) (Finset.Icc (M_rem + 1) ctx.D) := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          have hW_tot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
              (∑ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h) + ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, layerW ctx.F h := by
            rw [hpart, Finset.sum_union hd]
          have hΔ_tot : M_rem * ctx.Δ + (ctx.D - M_rem) * ctx.Δ = ctx.D * ctx.Δ := by
            have : M_rem + (ctx.D - M_rem) = ctx.D := by omega
            calc M_rem * ctx.Δ + (ctx.D - M_rem) * ctx.Δ = (M_rem + (ctx.D - M_rem)) * ctx.Δ := by ring
              _ = ctx.D * ctx.Δ := by rw [this]
          have hneed := ctx.hneed
          omega
      · by_cases hskip_rem : h_rem < h_trig ∧ layerW ctx.F h_rem ≤ ctx.Δ + S_trig + ctx.Bonus
        · rcases hskip_rem with ⟨hhrem_lt_trig, hhrem_pay⟩
          have ⟨_, htrig_leD⟩ := w_trig.hh_bounds
          have hWh_trig_gt : ctx.Δ < layerW ctx.F h_trig :=
            lt_of_le_of_lt (Nat.le_add_right _ _) (mem_trappedLayers_iff.mp w_trig.hhT).2
          have hEq_hi : Finset.Icc (M_rem + 2) ctx.D = Finset.Icc (h_rem + 1) ctx.D := by
            have : M_rem + 2 = h_rem + 1 := by omega
            rw [this]
          have htau_hi : ∀ h ∈ Finset.Icc (h_rem + 1) ctx.D, HasTauBound ctx h := fun h hh => by
            have ⟨hh1, hh2⟩ := Finset.mem_Icc.mp hh
            exact trig_all_hasTauBound ctx hnoFB (Finset.mem_Icc.mpr ⟨by omega, hh2⟩)
          let αf : ℕ → ℕ := fun h =>
            if h = h_trig then w_trig.u - 1
            else if hh : h ∈ Finset.Icc (h_rem + 1) ctx.D then (htau_hi h hh).choose else 0
          let βf : ℕ → ℕ := fun h =>
            if h = h_trig then w_trig.v - 1
            else if hh : h ∈ Finset.Icc (h_rem + 1) ctx.D then (htau_hi h hh).choose_spec.choose else 0
          let surp : ℕ → ℕ := fun h => if h = h_trig then S_trig else 0
          refine hclose_dpAB (M := M_rem) (by omega) (by omega) αf βf ?_ ?_
          · intro h hh; rw [hEq_hi] at hh
            by_cases heq : h = h_trig
            · subst heq; simp only [αf, βf, ↓reduceIte]; have := w_trig.huv; omega
            · simp only [αf, βf, if_neg heq, dif_pos hh]; exact (htau_hi h hh).choose_spec.choose_spec.1
          · have hlow_sum : ∑ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h ≤
                M_rem * ctx.Δ + ∑ h ∈ Finset.Icc 1 M_rem, layerW F_rem h := by
              calc ∑ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h
                  ≤ ∑ h ∈ Finset.Icc 1 M_rem, (ctx.Δ + layerW F_rem h) := Finset.sum_le_sum hlow_rem
                _ = M_rem * ctx.Δ + ∑ h ∈ Finset.Icc 1 M_rem, layerW F_rem h := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
            have hhi_sum : (∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, layerW ctx.F h) +
                (∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, surp h) ≤
                (ctx.D - h_rem) * ctx.Δ + ∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
              rw [← Finset.sum_add_distrib]
              calc ∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, (layerW ctx.F h + surp h)
                  ≤ ∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
                    Finset.sum_le_sum (fun h hh => by
                      rw [hEq_hi] at hh
                      by_cases heq : h = h_trig
                      · subst heq; simp only [αf, βf, surp, ↓reduceIte]; omega
                      · simp only [αf, βf, surp, if_neg heq, dif_pos hh, add_zero]
                        exact (htau_hi h hh).choose_spec.choose_spec.2)
                _ = (ctx.D - h_rem) * ctx.Δ + ∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
                    have : ctx.D + 1 - (M_rem + 2) = ctx.D - h_rem := by omega
                    rw [this]
            have hmem_hi : h_trig ∈ Finset.Icc (M_rem + 2) ctx.D := Finset.mem_Icc.mpr ⟨by omega, htrig_leD⟩
            have hS_le : S_trig ≤ ∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, surp h := by
              have := Finset.single_le_sum (f := surp) (fun _ _ => Nat.zero_le _) hmem_hi
              simpa [surp] using this
            have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := M_rem) (s := h_rem)
              (by omega) (by omega) hhrem_D
            have hemp : Finset.Icc (M_rem + 1) (h_rem - 1) = ∅ := by
              ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hemp, Finset.sum_empty, add_zero, ← hEq_hi] at hsplit
            have hΔ_tot : M_rem * ctx.Δ + ctx.Δ + (ctx.D - h_rem) * ctx.Δ = ctx.D * ctx.Δ := by
              have : M_rem + 1 + (ctx.D - h_rem) = ctx.D := by omega
              calc M_rem * ctx.Δ + ctx.Δ + (ctx.D - h_rem) * ctx.Δ
                  = (M_rem + 1 + (ctx.D - h_rem)) * ctx.Δ := by ring
                _ = ctx.D * ctx.Δ := by rw [this]
            have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
              have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
            omega
        · push Not at hall_ZO_rem
          exact hres h_rem hhrem_gt_uv hhrem_D hhrem_ne_trig hhrem_lt hlow_rem hall_ZO_rem
            (fun hlt => by push Not at hskip_rem; exact hskip_rem hlt)
    · refine hclose_rem ?_
      have hall_le : ∀ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.Δ + layerW F_rem h := fun h hh => by
        by_contra hgt; push Not at hgt
        exact hTrem_ne ⟨h, Finset.mem_filter.mpr ⟨hh, hgt⟩⟩
      have hsum_le : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
          ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, layerW F_rem h := by
        calc ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h
            ≤ ∑ h ∈ Finset.Icc 1 ctx.D, (ctx.Δ + layerW F_rem h) := Finset.sum_le_sum hall_le
          _ = ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, layerW F_rem h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      have hneed := ctx.hneed
      omega

end Erdos561
