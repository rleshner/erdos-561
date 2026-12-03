module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigMultiArithS1
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiHelpers

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

/-- `M = 1` + `tau_{1,1}` 1-skip wrapper carrying surpluses on layer `2`, `Icc 4 (s - 1)`, and `Icc (s + 1) D`. -/
theorem trig_close_M1_tau11_skip_all (ctx : CaseIICtx) {s α₂ β₂ S₂ : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D)
    (hsum2 : α₂ + β₂ = 1) (hW2 : layerW ctx.F 2 + S₂ ≤ ctx.Δ + tauAB ctx.H α₂ β₂)
    (surpMid surpHi : ℕ → ℕ)
    (hmid : ∀ h ∈ Finset.Icc 4 (s - 1),
      ∃ α β, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW ctx.F h + surpMid h ≤ ctx.Δ + tauAB ctx.H α β)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 3 + layerW ctx.F s + 1 ≤
      2 * ctx.Δ + S₂ + tauAB ctx.H 1 1 +
        (∑ h ∈ Finset.Icc 4 (s - 1), surpMid h) +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 4 (s - 1) then (hmid h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 4 (s - 1) then (hmid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_M1_plus_tau11_skip (D := ctx.D) hs4 hsD hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hmid h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc 4 (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  change layerW ctx.F' 1 + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
    (∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 1 at hpeel
  have hW1 : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have hmid_sum : (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + (∑ h ∈ Finset.Icc 4 (s - 1), surpMid h) ≤
      (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc 4 (s - 1), (layerW ctx.F h + surpMid h)
        ≤ ∑ h ∈ Finset.Icc 4 (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hmid h hh).choose_spec.choose_spec.2.2)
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

/-- Zero-skip `allM_exp` wrapper on `ctx.F'` allowing a deficit `defLo h` on `Icc 1 M`. -/
theorem trig_close_topTau_zero_allM_exp_def (ctx : CaseIICtx) {M α₀ β₀ : ℕ}
    (hM2 : 2 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (defLo : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h + defLo h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (∑ h ∈ Finset.Icc 1 M, defLo h) +
        (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      ctx.Δ + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_allM_exp (D := ctx.D) (s := ctx.D + 1)
    hM2 (by omega) hα1 hβ1 hsum0 ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by
      have hh' : h ∈ Finset.Icc (M + 2) ctx.D := by simpa only [Nat.add_sub_cancel] using hh
      simp only [αf, βf, dif_pos hh']
      have r := (hzo h hh').choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by simp only [Finset.mem_Icc] at hh; omega)
  have hhi_emp : Finset.Icc (ctx.D + 1 + 1) ctx.D = ∅ := Finset.Icc_eq_empty (by omega)
  rw [Nat.add_sub_cancel, hhi_emp, Finset.sum_empty, add_zero] at hpeel
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ _ at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤
      M * ctx.Δ + (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + ∑ h ∈ Finset.Icc 1 M, defLo h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h + defLo h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + ∑ h ∈ Finset.Icc 1 M, defLo h := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hhi_sum : ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h ≤
      (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (M + 2) = ctx.D - (M + 1) := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + layerW ctx.F (M + 1) +
      ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h := by
    have h1 : Finset.Icc 1 ctx.D = Finset.Icc 1 (M + 1) ∪ Finset.Icc (M + 2) ctx.D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (M + 1)) (Finset.Icc (M + 2) ctx.D) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have h2 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_union hdisj, h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
  have hΔ_sum : M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : M + 1 + (ctx.D - (M + 1)) = ctx.D := by omega
    calc M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = (M + 1 + (ctx.D - (M + 1))) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hlow_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]

/-- Any `z₀ ∈ ctx.S_rest K_max` belongs to `ctx.S'`. -/
lemma s_rest_mem_S' {ctx : CaseIICtx} {K_max : Finset (Fin ctx.N)} {z₀ : ℕ}
    (hz0 : z₀ ∈ ctx.S_rest K_max) : z₀ ∈ ctx.S' := by
  unfold CaseIICtx.S_rest at hz0
  unfold CaseIICtx.S'
  rcases mem_finsetAdd_iff.mp hz0 with ⟨a, ha, t, ht, rfl⟩
  rcases mem_achievableSet_iff.mp ht with ⟨Ks_r, hsub, r₁, hr₁, rfl⟩
  refine mem_finsetAdd_iff.mpr ⟨a, ha, _, mem_achievableSet_iff.mpr ⟨Ks_r, ?_, r₁, hr₁, rfl⟩, rfl⟩
  intro K hK; exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff.mp (List.mem_toFinset.mp (hsub hK))).2)

/-- Fundamental trapped-shift obstruction: for ANY trapped witness `w_t` at `h_t ∈ ctx.T` (`k = 0`),
NO shift `z ∈ ctx.S'` can simultaneously satisfy `z < countGe ctx.n w_t.u` and `ctx.d + ctx.Δ - z < countGe ctx.m w_t.v`. -/
lemma not_both_ge_of_trapped {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h_t : ℕ}
    (w_t : TrappedWitness ctx h_t) {z : ℕ} (hzS' : z ∈ ctx.S')
    (hAn : z < countGe ctx.n w_t.u) (hBm : ctx.d + ctx.Δ - z < countGe ctx.m w_t.v) : False := by
  obtain ⟨x,hx,j,hj,ha,hb,_,_,_,_⟩ := trappedWitness_to_UV w_t
  exact untrapped_no_dom w_t hx hj ha hb hzS' hAn hBm ⟨by omega,by omega⟩

/-- Corollary for `h_trig = 3, w_trig = (2, 2)`: EVERY bad layer `s ∈ Icc 4 ctx.D` (`¬ IsZOCovered ctx s`)
MUST belong to `ctx.T`! -/
lemma stage1_bad_mem_T {ctx : CaseIICtx} (hk0 : ctx.k = 0)
    (w_trig : TrappedWitness ctx 3) (hu2 : w_trig.u = 2) (hv2 : w_trig.v = 2)
    {s : ℕ} (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D) (hnotZO : ¬ IsZOCovered ctx s) :
    s ∈ ctx.T := by
  exact u_le2_v_le2_all_bad_trapped hk0 w_trig hu2.le hv2.le (mem_Icc.mpr ⟨by omega,hsD⟩) hnotZO

/-- Symmetric `w.v = 1` version of `bdry_y_gt_q_zo_surp`. -/
lemma bdry_x_gt_q_zo_surp {ctx : CaseIICtx} {h : ℕ}
    (w : TrappedWitness ctx h) (hv1 : w.v = 1)
    (hx_gt : (2 * w.w_star + 1 + w.b_star) / (h + 1) < w.x_u) :
    layerW ctx.F h + (w.w_star - (2 * w.w_star + 1 + w.b_star) / (h + 1)) ≤
      ctx.Δ + tauAB ctx.H (h - 1) 0 := by
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hu_eq : w.u = h := by have := w.huv; omega
  have hcap_eq : noTrigBCap w.b_star w.u w.v = w.b_star := by
    unfold noTrigBCap; rw [if_neg (by omega)]
  have hy_pos : 0 < countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v := by
    have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at *; omega
  have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + w.b_star) / (h + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard, hcap_eq, hu_eq]
    exact starPackCapGe_le_div w.a' h (2 * w.w_star + 1 + w.b_star)
  have hobs := lemma43_split_pack_obstruction_smart w.ha w.hb w.hArr w.hK w.hKs₁
    w.hbstar_deg (by omega : 2 ≤ w.u) (by omega : 1 ≤ w.v) (Nat.zero_le _)
    (lt_of_le_of_lt hcap_le (by simpa [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] using hx_gt))
    hy_pos
  change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) +
    0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
  have hKb := ctx.hK_bounds w.hK
  have hq_le : (2 * w.w_star + 1 + w.b_star) / (h + 1) ≤ w.w_star := by
    have hlt := gap2Q_lt_w (w := w.w_star) (bstar := w.b_star) hKb.2.2.1
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) hh2
    unfold gap2Q at hlt; omega
  have htau_eq : tauAB ctx.H (w.u - 1) (w.v - 1) = tauAB ctx.H (h - 1) 0 := by rw [hu_eq, hv1]
  rw [htau_eq] at hobs
  omega

/-- For `h ∈ Icc 4 ctx.D \ ctx.T` achieved at `(z₀, U = 1, V = h)` with `z₀ ∈ S_rest K_max`,
packing `K_max` on the Blue side yields `layerW ctx.F h + (w - q_{h+1}) ≤ ctx.Δ + tauAB ctx.H 0 (h - 1)`! -/
lemma fred_notT_U1_zo_surp {ctx : CaseIICtx} (hk0 : ctx.k = 0)
    {K_max : Finset (Fin ctx.N)} (hK_max : K_max ∈ ctx.Ks)
    {h z₀ : ℕ} (hh4 : 4 ≤ h) (hz0 : z₀ ∈ ctx.S_rest K_max)
    (hAn : z₀ < countGe ctx.n 1) (hBm : ctx.d + ctx.Δ - z₀ < countGe ctx.m h)
    (hWh_le : layerW ctx.F h - ctx.Δ ≤ countGe ctx.n 1 + countGe ctx.m h - (ctx.d + ctx.Δ) - 1) :
    layerW ctx.F h + (K_max.card / 2 - (2 * (K_max.card / 2) + 1 + bdryDef ctx.G ctx.D K_max) / (h + 1)) ≤
      ctx.Δ + tauAB ctx.H 0 (h - 1) := by
  have hKcard := ctx.hodd K_max hK_max
  have hKb := ctx.hK_bounds hK_max
  rcases mem_finsetAdd_iff.mp hz0 with ⟨x', hx'S, w', hw'A, rfl⟩
  rcases mem_achievableSet_iff.mp hw'A with ⟨Ks₁, hKs₁_er, r', hr'X, rfl⟩
  have hKs₁_sub : Ks₁ ⊆ ctx.Ks.toFinset.erase K_max := by
    intro K hKm
    have hm := List.mem_toFinset.mp (hKs₁_er hKm)
    have ⟨hne, hmem⟩ := (ctx.hnd.mem_erase_iff).mp hm
    exact Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hmem⟩
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq hr'X
  set X_B := ctx.X \ X_R
  have hXB_card : X_B.card = ctx.X.card - r' := by
    rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
  set G₁ := deleteVertsEdges ctx.G X_R
  let a0 := ctx.n.drop x'
  let b0 := ctx.m.drop (ctx.d - x')
  have hx'd := ctx.hS x' hx'S
  have hsum_all : ∑ K ∈ ctx.Ks.toFinset, K.card / 2 = (ctx.Ks.map (fun K => K.card / 2)).sum :=
    List.sum_toFinset _ ctx.hnd
  have hΔ_def : ctx.Δ = (ctx.Ks.map (fun K => K.card / 2)).sum + ctx.X.card := rfl
  set Ks₂ := (ctx.Ks.toFinset.erase K_max) \ Ks₁
  have hW_sum : (∑ K ∈ Ks₁, K.card / 2) + K_max.card / 2 + (∑ K ∈ Ks₂, K.card / 2) =
      (ctx.Ks.map (fun K => K.card / 2)).sum := by
    have h1 := Finset.sum_sdiff (f := fun K : Finset (Fin ctx.N) => K.card / 2) hKs₁_sub
    have h2 := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_max)
    dsimp only [Ks₂]; omega
  have hca0 : countGe a0 1 = countGe ctx.n 1 - x' := ns_countGe_drop_antitone ctx.hn.2.2 x' 1
  have hcb0 : countGe b0 h = countGe ctx.m h - (ctx.d - x') := ns_countGe_drop_antitone ctx.hm.2.2 _ h
  have ha0_ne : a0 ≠ [] := fun ha0 => by
    rw [ha0] at hca0; rw [show countGe [] 1 = 0 from rfl] at hca0; omega
  have hb0_ne : b0 ≠ [] := fun hb0 => by
    rw [hb0] at hcb0; rw [show countGe [] h = 0 from rfl] at hcb0; omega
  have hmemF : (a0, b0) ∈ ctx.F := by
    rw [CaseIICtx.F, mem_shiftFam_iff]
    refine ⟨⟨ha0_ne, hb0_ne⟩, x', hx'S, 0, Nat.zero_le _, ?_, ?_⟩
    · exact (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm
    · rw [hk0]; exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
  have ha0_val := (ctx.hF_val _ hmemF).1
  have hb0_val := (ctx.hF_val _ hmemF).2
  have hxr'_lt : x' + r' < countGe ctx.n 1 := by omega
  have hr'_lt : r' < a0.length := by
    have hlen : countGe a0 1 = a0.length := ns_countGe_one_eq_length ha0_val
    omega
  have hG1_arr : Arrows G₁ (starForestL (a0.drop r')) (starForestL b0) := by
    have h := arrows_symm (arrows_deleteVertsEdges_right hb0_val ha0_val (arrows_symm (ctx.hG _ hmemF)) X_R (by rw [hXR_card]; exact hr'_lt))
    rwa [hXR_card] at h
  have ha1_val : IsValidSeq (a0.drop r') := isValidSeq_drop ha0_val r' hr'_lt
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ ctx.Ks) X_B = ctx.H := by
    ext p q
    simp only [CaseIICtx.H, G₁, X_B, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hG, hpR, hqR⟩, hnotK⟩, hpB, hqB⟩
      exact ⟨⟨hG, hnotK⟩, fun hpX => hpB ⟨hpX, hpR⟩, fun hqX => hqB ⟨hqX, hqR⟩⟩
    · rintro ⟨⟨hG, hnotK⟩, hpX, hqX⟩
      exact ⟨⟨⟨hG, fun h => hpX (hXR_sub h), fun h => hqX (hXR_sub h)⟩, hnotK⟩,
        fun h => hpX h.1, fun h => hqX h.1⟩
  have hbf1 : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList G₁ ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K := by
    intro K hKm
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm))
    rw [← (delIntEdgesList G₁ ctx.Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
    exact ⟨(deleteVertsEdges_le ctx.G X_R) hw.1, hw.2⟩
  have hca1 : countGe ((a0.drop r').drop (∑ K ∈ Ks₁, K.card / 2)) 1 =
      countGe ctx.n 1 - (x' + ((∑ K ∈ Ks₁, K.card / 2) + r')) := by
    rw [ns_countGe_drop_antitone ha1_val.2.2, ns_countGe_drop_antitone ha0_val.2.2, hca0]; omega
  have hcb1 : countGe (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h =
      (countGe ctx.m h - (ctx.d + ctx.Δ - (x' + ((∑ K ∈ Ks₁, K.card / 2) + r')))) + K_max.card / 2 := by
    rw [ns_countGe_drop_antitone hb0_val.2.2, hcb0]; omega
  have hcap_eq : noTrigBCap (bdryDef ctx.G ctx.D K_max) 1 h = bdryDef ctx.G ctx.D K_max := by
    unfold noTrigBCap; rw [if_neg (by omega)]
  have hq_lt : (2 * (K_max.card / 2) + 1 + bdryDef ctx.G ctx.D K_max) / (h + 1) < K_max.card / 2 := by
    have h3b := (hK_bounds_3b_add2_le ctx hK_max).1
    have hlt := gap2Q_lt_w (w := K_max.card / 2) (bstar := bdryDef ctx.G ctx.D K_max) (u := h) hKb.2.2.1
      (by omega) (by omega)
    unfold gap2Q at hlt; omega
  have hcap := starPackCapGe_le_div (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h
    (2 * (K_max.card / 2) + 1 + bdryDef ctx.G ctx.D K_max)
  have hobs := lemma43_split_pack_obstruction_smart_symm (t := 0) ha1_val hb0_val hG1_arr
    hK_max hKs₁_sub (X := X_B) (hbf1 K_max hK_max) le_rfl (by omega : 2 ≤ h) (Nat.zero_le _)
    (by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard, hcap_eq]
      change starPackCapGe (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h _ <
        countGe (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h
      omega)
    (by rw [hca1]; omega)
  change countGe ((a0.drop r').drop (∑ K ∈ Ks₁, K.card / 2)) 1 +
      countGe (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h ≤
    starPackCapGe (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h
      (K_max.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D K_max) 1 h - 0)) + 0 + 1 +
      tauAB (deleteVertsEdges (delIntEdgesList G₁ ctx.Ks) X_B) (1 - 1) (h - 1) at hobs
  rw [hH_eq, Nat.sub_zero, Nat.sub_zero, Nat.sub_self, hKcard, hcap_eq, hca1, hcb1] at hobs
  have hsum_add : countGe ctx.n 1 - (x' + ((∑ K ∈ Ks₁, K.card / 2) + r')) +
      (countGe ctx.m h - (ctx.d + ctx.Δ - (x' + ((∑ K ∈ Ks₁, K.card / 2) + r')))) =
      countGe ctx.n 1 + countGe ctx.m h - (ctx.d + ctx.Δ) := by omega
  omega

/-- Unpack `bRB` choice on `w` (Red/Blue orientation matching `w.u, w.v`). -/
lemma apply_bRB_choice {ctx : CaseIICtx} {h G_R G_B b_R b_B tgt : ℕ}
    (w : TrappedWitness ctx h)
    (hRed : ∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
      (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R →
      layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t) ≤
        ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1))
    (hBlue : ∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
      (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B →
      layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t) ≤
        ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1))
    (hch : (∃ t, t ≤ 2 * w.w_star + 1 ∧ t < w.y_v + G_B ∧
        (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R ∧
        tgt ≤ w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t) ∨
      (∃ t, t ≤ 2 * w.w_star + 1 ∧ t < w.x_u + G_R ∧
        (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B ∧
        tgt ≤ w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t)) :
    layerW ctx.F h + tgt ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) := by
  rcases hch with ⟨t, h1, h2, h3, h4⟩ | ⟨t, h1, h2, h3, h4⟩
  · have := hRed t h1 h2 h3; omega
  · have := hBlue t h1 h2 h3; omega

/-- Symmetric unpack `bRB` choice on `w` (swapped Red/Blue roles). -/
lemma apply_bRB_choice_symm {ctx : CaseIICtx} {h G_R G_B b_R b_B tgt : ℕ}
    (w : TrappedWitness ctx h)
    (hRed : ∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
      (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R →
      layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t) ≤
        ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1))
    (hBlue : ∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
      (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B →
      layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t) ≤
        ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1))
    (hch : (∃ t, t ≤ 2 * w.w_star + 1 ∧ t < w.x_u + G_R ∧
        (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B ∧
        tgt ≤ w.w_star + G_B + G_R - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t) ∨
      (∃ t, t ≤ 2 * w.w_star + 1 ∧ t < w.y_v + G_B ∧
        (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R ∧
        tgt ≤ w.w_star + G_B + G_R - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t)) :
    layerW ctx.F h + tgt ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) := by
  rcases hch with ⟨t, h1, h2, h3, h4⟩ | ⟨t, h1, h2, h3, h4⟩
  · have := hBlue t h1 h2 h3; omega
  · have := hRed t h1 h2 h3; omega

/-- Given `s₀ ≥ 5` (`w₀.K_star = K_max`, `IsNoTrigBounded w₀`) and `S₃ + bonus < E_{s₀} + 1`, we have `u = 2 ∨ v = 2`. -/
lemma stage1_s0_has_two {w b Gt u v x y bonus : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs5 : 6 ≤ u + v) (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hE_gt : (w + Gt - (2 * w + 1 + b) / 3) + bonus < (x + y - 1 - w) + 1) :
    u = 2 ∨ v = 2 := by
  by_contra hno; push Not at hno
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h4 : 4 ≤ u ∨ 4 ≤ v := by
    by_contra hlt; push Not at hlt
    exact hnotEE ⟨by rw [show u = 3 by omega]; decide, by rw [show v = 3 by omega]; decide⟩
  have hxy : 20 * (x + y) ≤ 9 * (2 * w + 1 + b) := by
    rcases h4 with hu4 | hv4
    · have h1 := le_trans hx (Nat.div_le_div_left (by omega : 5 ≤ u + 1) (by omega))
      have h2 := le_trans hy (Nat.div_le_div_left (by omega : 4 ≤ v + 1) (by omega)); omega
    · have h1 := le_trans hx (Nat.div_le_div_left (by omega : 4 ≤ u + 1) (by omega))
      have h2 := le_trans hy (Nat.div_le_div_left (by omega : 5 ≤ v + 1) (by omega)); omega
  rcases hbGt with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hbon2 (by omega); omega

/-- For any bad layer `s₁ ≥ 6` (`w₁.K_star = K_max`, `IsNoTrigBounded w₁`, `¬ IsZOCovered c s₁`, `1 ≤ b`),
`w₁` ALWAYS achieves surplus `w + (b + 4)/6 - q_3`! -/
lemma stage1_s1_ge6_surp {c : CaseIICtx} (htop : CaseIITopData c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks) (hb1 : 1 ≤ bdryDef c.G c.D K_max)
    {s₁ : ℕ} (hs₁6 : 6 ≤ s₁) (_hs₁D : s₁ ≤ c.D)
    (w₁ : TrappedWitness c s₁) (hK₁ : w₁.K_star = K_max) (hNT₁ : IsNoTrigBounded w₁)
    (hnotZO₁ : ¬ IsZOCovered c s₁) :
    layerW c.F s₁ + (K_max.card / 2 + (bdryDef c.G c.D K_max + 4) / 6 -
        (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + tauAB c.H (w₁.u - 1) (w₁.v - 1) := by
  have hKb := c.hK_bounds hK_max
  have h3b2 := (hK_bounds_3b_add2_le c hK_max).1
  have hw₁_eq : w₁.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK₁]
  have hb₁_eq : w₁.b_star = bdryDef c.G c.D K_max := by simp [TrappedWitness.b_star, hK₁]
  have ⟨hW1_sub, _⟩ := w₁.hWh_sub_Δ
  have hx₁_lo : 2 ≤ w₁.x_u := by
    have := w₁.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hy₁_lo : 2 ≤ w₁.y_v := w₁.hyv_lo
  have hW1_pos : 1 ≤ layerW c.F s₁ - c.Δ := by
    by_contra h0; push Not at h0
    exact hnotZO₁ ⟨0, s₁ - 1, by omega, Or.inl rfl, by omega⟩
  obtain ⟨G1R, G1B, b1R, b1B, hb1RB, hb1G, _, h1Red, h1Blue⟩ :=
    witness_multi_smart_bRB_full htop w₁ hNT₁.1 hNT₁.2.1
  rw [hb₁_eq] at hb1RB hb1G
  exact apply_bRB_choice w₁ h1Red h1Blue (by
    simpa only [hw₁_eq] using trig_s1_s1_ge6_surp_arith hKb.2.2.1 h3b2 hb1 hb1RB
      (dR := w₁.u + 1) (dB := w₁.v + 1) (by have := hNT₁.1; omega) (by have := hNT₁.2.1; omega)
      (by have := w₁.huv; omega) (hb1G.resolve_left (by omega)) hx₁_lo hy₁_lo
      (by simpa [hw₁_eq, hb₁_eq] using hNT₁.2.2.1) (by simpa [hw₁_eq, hb₁_eq] using hNT₁.2.2.2) (by omega))

/-- Extract `b_max = 0 ∨ b_max ≤ 6 * (GR + GB) + 1` from `hK2gap` of `witness_multi_smart_bRB_full` for any `w'`. -/
lemma stage1_gap_Kmax_of_witness {c : CaseIICtx} (htop : CaseIITopData c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks) {h' G'R G'B : ℕ}
    (w' : TrappedWitness c h')
    (hK2gap : ∀ K₃ ∈ c.Ks, K₃ ≠ w'.K_star →
      K₃.card / 2 - (2 * (K₃.card / 2) + 1 + bdryDef c.G c.D K₃) / 3 ≤ G'R + G'B) :
    bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * (G'R + G'B) + 1 := by
  have hKb := c.hK_bounds hK_max
  by_cases hKs2 : 2 ≤ c.Ks.length
  · right
    have hcard_er : 1 ≤ (c.Ks.toFinset.erase w'.K_star).card := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr w'.hK), List.toFinset_card_of_nodup c.hnd]; omega
    obtain ⟨K₃, hK₃e⟩ := Finset.card_pos.mp (by omega : 0 < (c.Ks.toFinset.erase w'.K_star).card)
    have hK₃m := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₃e)
    have hne := (Finset.mem_erase.mp hK₃e).1
    have hKb3 := c.hK_bounds hK₃m
    have hwb := (w_sub_q2_of_b c.hD5 hKb.1 hKb3.2.2.2 hKb3.1).2
    have hgap := hK2gap K₃ hK₃m hne
    omega
  · left
    by_contra hne
    have h1 : 1 ≤ (c.Ks.map (bdryDef c.G c.D)).sum :=
      le_trans (by omega : 1 ≤ bdryDef c.G c.D K_max) (List.le_sum_of_mem (List.mem_map_of_mem hK_max))
    exact hKs2 (htop.hb_pos_Ks2 h1)

/-- Given `s₀ ≥ 5` with `h' ∈ Icc 4 (s₀ - 1)`, closes `c.Goal` when `E_4 ≤ (7*w + 3)/12 - 1` or `E_{h'} ≤ (8*w + 3)/12 - 1`. -/
lemma stage1_close_skip_small_h' (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    {s₀ h' Gt : ℕ} (hh'4 : 4 ≤ h') (hh'lt : h' < s₀) (hs₀D : s₀ ≤ c.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hbGt : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * Gt + 1)
    (hS3 : layerW c.F 3 + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + tauAB c.H 1 1)
    (w₀ : TrappedWitness c s₀) (hK₀ : w₀.K_star = K_max) (hNT₀ : IsNoTrigBounded w₀)
    (hnotZO₀ : ¬ IsZOCovered c s₀)
    (hE₀_gt : c.Δ + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) + c.Bonus <
      layerW c.F s₀ + 1)
    (hEh'_le : (h' = 4 ∧ layerW c.F 4 - c.Δ + 1 ≤ (7 * (K_max.card / 2) + 3) / 12) ∨
               (5 ≤ h' ∧ layerW c.F h' - c.Δ + 1 ≤ (8 * (K_max.card / 2) + 3) / 12)) :
    c.Goal := by
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hw_eq : w₀.w_star = w := by simp [TrappedWitness.w_star, hK₀, w]
  have hb_eq : w₀.b_star = b := by simp [TrappedWitness.b_star, hK₀, b]
  have hKb := c.hK_bounds hK_max
  have h3b2 := (hK_bounds_3b_add2_le c hK_max).1
  have hu₀ := hNT₀.1; have hv₀ := hNT₀.2.1; have huv₀ := w₀.huv
  have ⟨hW0_sub, _⟩ := w₀.hWh_sub_Δ
  have hnotEE₀ : ¬ (Even (w₀.u - 1) ∧ Even (w₀.v - 1)) := fun hEE =>
    hnotZO₀ ⟨w₀.u - 1, w₀.v - 1, by omega, Or.inr (Or.inr hEE), noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀⟩
  have hbon1 := c.hBonus_pos
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb => bonus_ge2_of_bdry_pos c htop hK_max hb
  have hx₀_lo : 2 ≤ w₀.x_u := by have := w₀.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hy₀_lo : 2 ≤ w₀.y_v := w₀.hyv_lo
  have hx₀_hi : w₀.x_u ≤ (2 * w + 1 + b) / (w₀.u + 1) := by simpa only [hw_eq, hb_eq] using hNT₀.2.2.1
  have hy₀_hi : w₀.y_v ≤ (2 * w + 1 + b) / (w₀.v + 1) := by simpa only [hw_eq, hb_eq] using hNT₀.2.2.2
  have hE₀_gt' : (w + Gt - (2 * w + 1 + b) / 3) + c.Bonus < (w₀.x_u + w₀.y_v - 1 - w) + 1 := by omega
  obtain ⟨GR, GB, bR, bB, hbRB, hbG, _, hRed, hBlue⟩ := witness_multi_smart_bRB_full htop w₀ hu₀ hv₀
  rw [hb_eq] at hbRB hbG
  have htau_hi : ∀ h ∈ Finset.Icc (h' + 1) c.D, HasTauBound c h := fun h hh =>
    trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  have hzo2 := isZOCovered_two_of_noFB c hnoFB
  rcases hEh'_le with ⟨rfl, hE4_le⟩ | ⟨hh'5, hEh'_le⟩
  · set tgt := (7 * w + 3) / 12 - (w + Gt - (2 * w + 1 + b) / 3) - c.Bonus
    have h2 : w₀.u = 2 ∨ w₀.v = 2 :=
      stage1_s0_has_two h3b2 hbGt hbon1 hbon2 hu₀ hv₀ (by omega) hnotEE₀ hx₀_hi hy₀_hi hE₀_gt'
    have hS0 : layerW c.F s₀ + tgt ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1) := by
      rcases h2 with hu2eq | hv2eq
      · have har := trig_s1_E_le_7w12_arith hKb.2.2.1 h3b2 hbRB (dB := w₀.v + 1) (by omega)
          hbGt hbG hbon1 hbon2 hx₀_lo hy₀_lo (by simpa [hu2eq] using hx₀_hi) hy₀_hi hE₀_gt'
        rcases har with ht0 | hch
        · dsimp only [tgt]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
        · exact apply_bRB_choice w₀ hRed hBlue (by dsimp only [tgt]; simpa only [hw_eq, hu2eq] using hch)
      · have har := trig_s1_E_le_7w12_arith hKb.2.2.1 h3b2 (bR := bB) (bB := bR) (by omega)
          (dB := w₀.u + 1) (by omega) hbGt (GR := GB) (GB := GR) (by rcases hbG with h | h; exact Or.inl h; exact Or.inr (by omega))
          hbon1 hbon2 hy₀_lo hx₀_lo (by simpa [hv2eq] using hy₀_hi) hx₀_hi (by omega)
        rcases har with ht0 | hch
        · dsimp only [tgt]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
        · exact apply_bRB_choice_symm w₀ hRed hBlue (by dsimp only [tgt]; simpa only [hw_eq, hv2eq] using hch)
    refine trig_close_M1_tau11_skip c (s := 4) le_rfl (by omega) hzo2
      (fun h hh => by simp only [Finset.mem_Icc] at hh; omega)
      (fun h => if h = s₀ then tgt else 0)
      (fun h hh => by
        by_cases hs : h = s₀
        · subst hs; simp only [↓reduceIte]; exact ⟨w₀.u - 1, w₀.v - 1, by omega, hS0⟩
        · simp only [hs, ↓reduceIte, add_zero]; exact htau_hi h hh) ?_
    have hs₀_mem : s₀ ∈ Finset.Icc (4 + 1) c.D := Finset.mem_Icc.mpr ⟨by omega, hs₀D⟩
    simp only [Finset.sum_ite_eq', hs₀_mem, ↓reduceIte]
    omega
  · set tgt := (8 * w + 3) / 12 - (w + Gt - (2 * w + 1 + b) / 3) - c.Bonus
    have har := trig_s1_E_le_8w12_arith hKb.2.2.1 h3b2 hbRB (dR := w₀.u + 1) (dB := w₀.v + 1)
      (by omega) (by omega) (by omega) hbGt hbG hbon1 hbon2 hx₀_lo hy₀_lo hx₀_hi hy₀_hi hE₀_gt'
    have hS0 : layerW c.F s₀ + tgt ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1) := by
      rcases har with ht0 | hch
      · dsimp only [tgt]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
      · exact apply_bRB_choice w₀ hRed hBlue (by dsimp only [tgt]; simpa only [hw_eq] using hch)
    refine trig_close_M1_tau11_skip c (s := h') hh'4 (by omega) hzo2
      (fun h hh => hzo_mid h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      (fun h => if h = s₀ then tgt else 0)
      (fun h hh => by
        by_cases hs : h = s₀
        · subst hs; simp only [↓reduceIte]; exact ⟨w₀.u - 1, w₀.v - 1, by omega, hS0⟩
        · simp only [hs, ↓reduceIte, add_zero]; exact htau_hi h hh) ?_
    have hs₀_mem : s₀ ∈ Finset.Icc (h' + 1) c.D := Finset.mem_Icc.mpr ⟨by omega, hs₀D⟩
    simp only [Finset.sum_ite_eq', hs₀_mem, ↓reduceIte]
    have hS3' : layerW c.F 3 + (w + Gt - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 1 := hS3
    have hEh' : layerW c.F h' - c.Δ + 1 ≤ (8 * w + 3) / 12 := hEh'_le
    clear hS3 hEh'_le hE₀_gt hKb h3b2 hbon1 hbon2 hRed hBlue har hS0 htau_hi hzo2 hzo_mid hbGt hNT₀ hnotZO₀
    omega

/-- Closes `s₀ ≥ 5` via `M = 1, tau_{1,1}` skipping `s₀` when some ZO layer `h' ∈ Icc 4 (s₀ - 1)`
contributes a ZO surplus `Sh'` with `E_{s₀} + 1 ≤ S_3 + Sh' + bonus`. -/
lemma stage1_close_skip_s0_with_mid (c : CaseIICtx) (hnoFB : ¬ HasFitBdry c)
    {s₀ h' S₃ Sh' : ℕ} (hs₀5 : 5 ≤ s₀) (hs₀D : s₀ ≤ c.D)
    (hh'4 : 4 ≤ h') (hh'lt : h' < s₀)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hS3 : layerW c.F 3 + S₃ ≤ c.Δ + tauAB c.H 1 1)
    (hSh' : ∃ α β, α + β = h' - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
      layerW c.F h' + Sh' ≤ c.Δ + tauAB c.H α β)
    (hpay : layerW c.F s₀ + 1 ≤ c.Δ + S₃ + Sh' + c.Bonus) : c.Goal := by
  have htau_hi : ∀ h ∈ Finset.Icc (s₀ + 1) c.D, HasTauBound c h := fun h hh =>
    trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  refine trig_close_M1_tau11_skip_mid c (s := s₀) (by omega) hs₀D (isZOCovered_two_of_noFB c hnoFB)
    (fun h => if h = h' then Sh' else 0) (fun _ => 0)
    (fun h hh => by
      by_cases heq : h = h'
      · subst heq; simp only [↓reduceIte]; exact hSh'
      · simp only [heq, ↓reduceIte, add_zero]; exact hzo_mid h hh)
    (fun h hh => by simp only [add_zero]; exact htau_hi h hh) ?_
  have hh'_mem : h' ∈ Finset.Icc 4 (s₀ - 1) := Finset.mem_Icc.mpr ⟨hh'4, by omega⟩
  simp only [Finset.sum_ite_eq', hh'_mem, ↓reduceIte, Finset.sum_const_zero, add_zero]
  omega

end

end Erdos561
