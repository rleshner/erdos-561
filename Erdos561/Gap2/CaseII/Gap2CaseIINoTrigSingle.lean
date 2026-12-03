module

public import Erdos561.Gap2.Arith.Gap2CaseIINoTrigCloseArith
public import Erdos561.Gap2.CaseII.Gap2CaseIIM1Peel
public import Erdos561.Gap2.CaseII.Gap2CaseIIPeelComps
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigC4NoTrigBase

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Clean `CaseIICtx` Wrappers Around `Gap2CaseIIPeelComps` -/

lemma sum_Icc_split_M_M1 (f : ℕ → ℕ) {M D : ℕ} (hM1 : 1 ≤ M) (hMD : M + 1 ≤ D) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      (∑ h ∈ Finset.Icc 1 M, f h) + f (M + 1) + ∑ h ∈ Finset.Icc (M + 2) D, f h := by
  have h1 : Finset.Icc 1 D = Finset.Icc 1 M ∪ insert (M + 1) (Finset.Icc (M + 2) D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hd : Disjoint (Finset.Icc 1 M) (insert (M + 1) (Finset.Icc (M + 2) D)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_insert] at hx1 hx2; omega
  have hnot : M + 1 ∉ Finset.Icc (M + 2) D := by simp
  rw [h1, Finset.sum_union hd, Finset.sum_insert hnot]; ring

lemma sum_Icc_split_M_M1_skip (f : ℕ → ℕ) {M s D : ℕ} (hM1 : 1 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ D) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      (∑ h ∈ Finset.Icc 1 M, f h) + f (M + 1) +
        (∑ h ∈ Finset.Icc (M + 2) (s - 1), f h) + f s + ∑ h ∈ Finset.Icc (s + 1) D, f h := by
  have h1 : Finset.Icc 1 D =
      Finset.Icc 1 M ∪ insert (M + 1) (insert s (Finset.Icc (M + 2) (s - 1) ∪ Finset.Icc (s + 1) D)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hd1 : Disjoint (Finset.Icc 1 M)
      (insert (M + 1) (insert s (Finset.Icc (M + 2) (s - 1) ∪ Finset.Icc (s + 1) D))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union] at hx1 hx2; omega
  have hd2 : Disjoint (Finset.Icc (M + 2) (s - 1)) (Finset.Icc (s + 1) D) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hnot1 : M + 1 ∉ insert s (Finset.Icc (M + 2) (s - 1) ∪ Finset.Icc (s + 1) D) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
  have hnot2 : s ∉ Finset.Icc (M + 2) (s - 1) ∪ Finset.Icc (s + 1) D := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [h1, Finset.sum_union hd1, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_union hd2]; ring

theorem trig_close_topTau_zero_alpha1 (ctx : CaseIICtx) {M α₀ β₀ : ℕ}
    (hM3 : 3 ≤ M) (hMD : M + 1 ≤ ctx.D) (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (if M = 3 then 1 else M / 2 + 1) ≤
      ctx.Δ + tauAB ctx.H α₀ β₀ + ctx.Bonus) : ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_zero_alpha1 (D := ctx.D) hM3 hsum0 hone
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      have hs := (hzo h hh).choose_spec.choose_spec; exact ⟨hs.1, hs.2.1⟩)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
    ctx.H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hhi_sum : ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h ≤
      (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (M + 2) = ctx.D - (M + 1) := by omega
          rw [this]
  have hWsum := sum_Icc_split_M_M1 (fun h => layerW ctx.F h) (by omega) hMD
  have hΔsum : M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 1 + (ctx.D - (M + 1)) = ctx.D := by omega
    calc M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = (M + 1 + (ctx.D - (M + 1))) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

theorem trig_close_topTau_zero_alpha_ge3 (ctx : CaseIICtx) {M α₀ β₀ : ℕ}
    (hM5 : 5 ≤ M) (hM7 : M ≤ 7) (hMD : M + 1 ≤ ctx.D)
    (hα2 : 2 ≤ α₀) (hβ2 : 2 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + 4 ≤ ctx.Δ + tauAB ctx.H α₀ β₀ + ctx.Bonus) : ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_zero_alpha_ge3 (D := ctx.D) hM5 hM7 hα2 hβ2 hsum0
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      have hs := (hzo h hh).choose_spec.choose_spec; exact ⟨hs.1, hs.2.1⟩)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 4 at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hhi_sum : ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h ≤
      (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (M + 2) = ctx.D - (M + 1) := by omega
          rw [this]
  have hWsum := sum_Icc_split_M_M1 (fun h => layerW ctx.F h) (by omega) hMD
  have hΔsum : M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 1 + (ctx.D - (M + 1)) = ctx.D := by omega
    calc M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = (M + 1 + (ctx.D - (M + 1))) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

theorem trig_close_topTau_skip_alpha1 (ctx : CaseIICtx) {M s α₀ β₀ : ℕ}
    (hM3 : 3 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D) (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s + (if M = 3 then 1 else M / 2 + 1) ≤
      2 * ctx.Δ + tauAB ctx.H α₀ β₀ + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_alpha1 (D := ctx.D) hM3 hs hsum0 hone
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
    ctx.H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmid_sum : ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h ≤
      (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 2) = s - (M + 2) := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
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
  have hWsum := sum_Icc_split_M_M1_skip (fun h => layerW ctx.F h) (by omega) hs hsD
  have hΔsum : M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 2 + (s - (M + 2)) + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ =
        (M + 2 + (s - (M + 2)) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

theorem trig_close_topTau_skip_alpha_ge3 (ctx : CaseIICtx) {M s α₀ β₀ : ℕ}
    (hM5 : 5 ≤ M) (hM7 : M ≤ 7) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hα2 : 2 ≤ α₀) (hβ2 : 2 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s + 4 ≤
      2 * ctx.Δ + tauAB ctx.H α₀ β₀ + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_alpha_ge3 (D := ctx.D) hM5 hM7 hs hα2 hβ2 hsum0
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 4 at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmid_sum : ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h ≤
      (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 2) = s - (M + 2) := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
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
  have hWsum := sum_Icc_split_M_M1_skip (fun h => layerW ctx.F h) (by omega) hs hsD
  have hΔsum : M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 2 + (s - (M + 2)) + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ =
        (M + 2 + (s - (M + 2)) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

/-! ### 2. Closure for Single Bad Layer at `M + 1` (`Bad = {M + 1}`) -/

theorem noTrig_close_single_M1 (ctx : CaseIICtx) (htop : CaseIITopData ctx) {M : ℕ}
    (hM2 : 2 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (w : TrappedWitness ctx (M + 1)) (hNT : IsNoTrigBounded w)
    (hnotZO : ¬ IsZOCovered ctx (M + 1)) : ctx.Goal := by
  have hD5 := ctx.hD5
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w.b_star → 2 ≤ ctx.Bonus := fun hb1 =>
    le_trans (htop.hb_pos_Ks2 (le_trans hb1 (List.le_sum_of_mem (List.mem_map_of_mem w.hK)))) ctx.hBonus_ge
  have hKb := ctx.hK_bounds w.hK
  have ⟨hWh_sub, hWh_pos⟩ := w.hWh_sub_Δ
  have hsum_xy : w.w_star + 2 ≤ w.x_u + w.y_v := by omega
  have hu2_ge : 2 ≤ w.u := hNT.1
  have hv2_ge : 2 ≤ w.v := hNT.2.1
  have huv_eq : w.u + w.v = M + 2 := w.huv
  have hnotEE : ¬ (Even (w.u - 1) ∧ Even (w.v - 1)) := fun hEE =>
    hnotZO ⟨w.u - 1, w.v - 1, by omega, Or.inr (Or.inr hEE),
      noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1⟩
  by_cases hM2eq : M = 2
  · subst hM2eq
    have hu2 : w.u = 2 := by omega
    have hv2 : w.v = 2 := by omega
    have htau3 : layerW ctx.F 3 ≤ ctx.Δ + tauAB ctx.H 1 1 := by
      have h1 := noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1
      rwa [hu2, hv2] at h1
    have htau2 : ∃ α₂ β₂, α₂ + β₂ = 1 ∧ layerW ctx.F 2 ≤ ctx.Δ + tauAB ctx.H α₂ β₂ := by
      by_cases hp : 1 ≤ layerW ctx.F' 2
      · obtain ⟨α₂, β₂, hs, hle⟩ := layerW_le_tauAB_of_arrowsFam ctx.hF'_val ctx.hH_arr le_rfl hp
        exact ⟨α₂, β₂, hs, le_trans (hlow 2 (by simp)) (by omega)⟩
      · exact ⟨0, 1, rfl, le_trans (hlow 2 (by simp)) (by omega)⟩
    obtain ⟨α₂, β₂, hsum2, hW2⟩ := htau2
    let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hzo h hh).choose else 0
    let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hzo h hh).choose_spec.choose else 0
    have hpeel := degree_peel_sum_M1_plus_tau11 (D := ctx.D) (by omega) hsum2
      ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf
      (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    change layerW ctx.F' 1 + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
      (∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 1 at hpeel
    have hW1 := hlow 1 (by simp)
    have hhi_sum : ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h ≤
        (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
      calc ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 4 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
            Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
        _ = (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
            have : ctx.D + 1 - 4 = ctx.D - 3 := by omega
            rw [this]
    have hsplit : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hWsum : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 + ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h := by
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
    have hΔsum : 3 * ctx.Δ + (ctx.D - 3) * ctx.Δ = ctx.D * ctx.Δ := by
      have : 3 + (ctx.D - 3) = ctx.D := by omega
      calc 3 * ctx.Δ + (ctx.D - 3) * ctx.Δ = (3 + (ctx.D - 3)) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by rw [this]
    have he := ctx.he_tot
    have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
    unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega
  by_cases hM3eq : M = 3
  · subst hM3eq
    have htau := noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1
    refine trig_close_topTau_zero_alpha1 ctx (α₀ := w.u - 1) (β₀ := w.v - 1) le_rfl hMD (by omega)
      (by omega) hlow hzo ?_
    simp only [↓reduceIte]; omega
  -- `4 ≤ M`: `M + 1 ≤ 23` by `noTrig_h_le_23`.
  have hM4 : 4 ≤ M := by omega
  have hM22 : M ≤ 22 := by
    have h23 := noTrig_h_le_23 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v) (h := M + 1)
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
      hNT.1 hNT.2.1 w.huv hNT.2.2.1 hNT.2.2.2 hsum_xy
    omega
  -- If `layerW ctx.F (M + 1) ≤ ctx.Δ + ctx.Bonus`, skip `M + 1` via `trig_close_skip_one`!
  by_cases hE_le_bon : layerW ctx.F (M + 1) ≤ ctx.Δ + ctx.Bonus
  · refine trig_close_skip_one ctx (by omega) le_rfl hMD hlow
      (fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0)
      (fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0)
      (fun _ => 0)
      (fun h hh => by simp at hh)
      (fun h hh => by
        simp only [dif_pos hh, add_zero]
        have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.2⟩) ?_
    simp only [Finset.sum_const_zero, add_zero]; exact hE_le_bon
  have hE_gt : ctx.Bonus < w.x_u + w.y_v - 1 - w.w_star := by omega
  have htau_base := noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1
  obtain ⟨bR, bB, hbRB, hRed, hBlue, _, _⟩ := witness_smart_bRB w hNT.1 hNT.2.1
  by_cases hu2 : w.u = 2 ∨ w.v = 2
  · refine trig_close_topTau_zero_alpha1 ctx (α₀ := w.u - 1) (β₀ := w.v - 1) (by omega) hMD (by omega)
      (by rcases hu2 with h | h <;> omega) hlow hzo ?_
    rw [if_neg (by omega : M ≠ 3)]
    rcases hu2 with hu2eq | hv2eq
    · have hvM : w.v = M := by omega
      have hx3 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hu2eq] using hNT.2.2.1
      have hyM : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / (M + 1) := by simpa [hvM] using hNT.2.2.2
      have har := noTrig_singleBad_surp_u2 (w := w.w_star) (b := w.b_star) (M := M) (x := w.x_u) (y := w.y_v)
        (bonus := ctx.Bonus) hKb.2.2.1 (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hM4 hM22 hbon1 hbon2 hx3 hyM hE_gt hbRB
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hRed t ht1 ht2 (by rw [hu2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) = (2 * w.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
        rw [hd] at hs; omega
      · have hs := hBlue t ht1 ht2 (by rw [hvM]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) = (2 * w.w_star + 1 - t + (bB - t)) / (M + 1) := by rw [hvM]
        rw [hd] at hs; omega
    · have huM : w.u = M := by omega
      have hy3 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hv2eq] using hNT.2.2.2
      have hxM : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / (M + 1) := by simpa [huM] using hNT.2.2.1
      have har := noTrig_singleBad_surp_u2 (w := w.w_star) (b := w.b_star) (M := M) (x := w.y_v) (y := w.x_u)
        (bonus := ctx.Bonus) hKb.2.2.1 (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hM4 hM22 hbon1 hbon2 hy3 hxM (by omega) (by omega : bB + bR ≤ w.b_star)
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hBlue t ht1 ht2 (by rw [hv2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) = (2 * w.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
        rw [hd] at hs; omega
      · have hs := hRed t ht1 ht2 (by rw [huM]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) = (2 * w.w_star + 1 - t + (bR - t)) / (M + 1) := by rw [huM]
        rw [hd] at hs; omega
  · have hu3 : 3 ≤ w.u := by omega
    have hv3 : 3 ≤ w.v := by omega
    have hpairs := noTrig_ge3_ge3_pairs (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
      hu3 hv3 hnotEE hNT.2.2.1 hNT.2.2.2 hsum_xy
    have hM5 : 5 ≤ M := by omega
    have hM7 : M ≤ 7 := by
      rcases hpairs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    refine trig_close_topTau_zero_alpha_ge3 ctx (α₀ := w.u - 1) (β₀ := w.v - 1) hM5 hM7 hMD (by omega) (by omega) (by omega) hlow hzo ?_
    rcases hpairs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have har := noTrig_singleBad_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
        (x := w.x_u) (y := w.y_v) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        (Or.inl ⟨h1, h2⟩) hbon1 hbon2 hNT.2.2.1 hNT.2.2.2 hE_gt hbRB
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hRed t ht1 ht2 ht3; omega
      · have hs := hBlue t ht1 ht2 ht3; omega
    · have har := noTrig_singleBad_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.v) (v := w.u)
        (x := w.y_v) (y := w.x_u) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        (Or.inl ⟨h2, h1⟩) hbon1 hbon2 hNT.2.2.2 hNT.2.2.1 (by omega) (by omega : bB + bR ≤ w.b_star)
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hBlue t ht1 ht2 ht3; omega
      · have hs := hRed t ht1 ht2 ht3; omega
    · have har := noTrig_singleBad_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
        (x := w.x_u) (y := w.y_v) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        (Or.inr (Or.inl ⟨h1, h2⟩)) hbon1 hbon2 hNT.2.2.1 hNT.2.2.2 hE_gt hbRB
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hRed t ht1 ht2 ht3; omega
      · have hs := hBlue t ht1 ht2 ht3; omega
    · have har := noTrig_singleBad_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
        (x := w.x_u) (y := w.y_v) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        (Or.inr (Or.inr ⟨h1, h2⟩)) hbon1 hbon2 hNT.2.2.1 hNT.2.2.2 hE_gt hbRB
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hRed t ht1 ht2 ht3; omega
      · have hs := hBlue t ht1 ht2 ht3; omega
    · have har := noTrig_singleBad_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.v) (v := w.u)
        (x := w.y_v) (y := w.x_u) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        (Or.inr (Or.inr ⟨h2, h1⟩)) hbon1 hbon2 hNT.2.2.2 hNT.2.2.1 (by omega) (by omega : bB + bR ≤ w.b_star)
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hBlue t ht1 ht2 ht3; omega
      · have hs := hRed t ht1 ht2 ht3; omega

/-! ### 3. Universal Closure for `s₁ = M + 1 ≥ 6` (Any Number of Bad Layers!) -/

/-- A first uncovered layer also certifies the covered interval that precedes it. -/
lemma first_not_isZOCovered {ctx : CaseIICtx} {lo hi : ℕ}
    (hlo_pos : 1 ≤ lo) (hex : ¬ ∀ h ∈ Finset.Icc lo hi, IsZOCovered ctx h) :
    ∃ s ∈ Finset.Icc lo hi, ¬ IsZOCovered ctx s ∧
      ∀ h ∈ Finset.Icc lo (s - 1), IsZOCovered ctx h := by
  push Not at hex
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex, hs.1, hs.2, ?_⟩
  intro h hh
  by_contra hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hh
  have hspos : 0 < Nat.find hex := lt_of_lt_of_le hlo_pos (Finset.mem_Icc.mp hs.1).1
  have hmem : h ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr ⟨hlo, by have := (Finset.mem_Icc.mp hs.1).2; omega⟩
  have := Nat.find_min' hex ⟨hmem, hn⟩
  omega

/-- A bounded witness above height five pays for two layers and the top hitting-number peel. -/
lemma bounded_skip_payment_ge6 {ctx : CaseIICtx} (htop : CaseIITopData ctx) {M : ℕ}
    (hM5 : 5 ≤ M) (w : TrappedWitness ctx (M + 1)) (hNT : IsNoTrigBounded w)
    (hnotEE : ¬ (Even (w.u - 1) ∧ Even (w.v - 1))) :
    ((w.u = 2 ∨ w.v = 2) ∧ 2 * layerW ctx.F (M + 1) + (M / 2 + 1) ≤
      2 * ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) + ctx.Bonus) ∨
    (3 ≤ w.u ∧ 3 ≤ w.v ∧ M ≤ 7 ∧ 2 * layerW ctx.F (M + 1) + 4 ≤
      2 * ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) + ctx.Bonus) := by
  have hKb := ctx.hK_bounds w.hK
  have ⟨hWh_sub, hWh_pos⟩ := w.hWh_sub_Δ
  have hsum_xy : w.w_star + 2 ≤ w.x_u + w.y_v := by omega
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w.b_star → 2 ≤ ctx.Bonus := fun hb1 =>
    le_trans (htop.hb_pos_Ks2 (le_trans hb1 (List.le_sum_of_mem (List.mem_map_of_mem w.hK)))) ctx.hBonus_ge
  have hu2_ge : 2 ≤ w.u := hNT.1
  have hv2_ge : 2 ≤ w.v := hNT.2.1
  have huv_eq : w.u + w.v = M + 2 := w.huv
  have hM22 : M ≤ 22 := by
    have h23 := noTrig_h_le_23 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v) (h := M + 1)
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
      hNT.1 hNT.2.1 w.huv hNT.2.2.1 hNT.2.2.2 hsum_xy
    omega
  obtain ⟨bR, bB, hbRB, hRed, hBlue, _, _⟩ := witness_smart_bRB w hNT.1 hNT.2.1
  by_cases hu2 : w.u = 2 ∨ w.v = 2
  · refine Or.inl ⟨hu2, ?_⟩
    have htau_base := noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1
    by_cases hu2eq : w.u = 2
    · have hvM : w.v = M := by omega
      have hx3 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hu2eq] using hNT.2.2.1
      have hyM : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / (M + 1) := by simpa [hvM] using hNT.2.2.2
      have har := noTrig_ge6_skip_surp_u2 (w := w.w_star) (b := w.b_star) (M := M)
        (x := w.x_u) (y := w.y_v) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hM5 hM22 hbon1 hbon2 hx3 hyM hsum_xy hbRB
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hRed t ht1 ht2 (by rw [hu2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) = (2 * w.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
        rw [hd] at hs; omega
      · have hs := hBlue t ht1 ht2 (by rw [hvM]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) = (2 * w.w_star + 1 - t + (bB - t)) / (M + 1) := by rw [hvM]
        rw [hd] at hs; omega
    · have hv2eq : w.v = 2 := by rcases hu2 with h | h; exact absurd h hu2eq; exact h
      have huM : w.u = M := by omega
      have hy3 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hv2eq] using hNT.2.2.2
      have hxM : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / (M + 1) := by simpa [huM] using hNT.2.2.1
      have har := noTrig_ge6_skip_surp_u2 (w := w.w_star) (b := w.b_star) (M := M)
        (x := w.y_v) (y := w.x_u) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hM5 hM22 hbon1 hbon2 hy3 hxM (by omega) (by omega : bB + bR ≤ w.b_star)
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hBlue t ht1 ht2 (by rw [hv2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) = (2 * w.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
        rw [hd] at hs; omega
      · have hs := hRed t ht1 ht2 (by rw [huM]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) = (2 * w.w_star + 1 - t + (bR - t)) / (M + 1) := by rw [huM]
        rw [hd] at hs; omega
  · have hu3 : 3 ≤ w.u := by omega
    have hv3 : 3 ≤ w.v := by omega
    have hpairs := noTrig_ge3_ge3_pairs (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
      hu3 hv3 hnotEE hNT.2.2.1 hNT.2.2.2 hsum_xy
    have hM7 : M ≤ 7 := by
      rcases hpairs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    refine Or.inr ⟨hu3, hv3, hM7, ?_⟩
    have htau_base := noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1
    have har := noTrig_ge6_skip_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
      (x := w.x_u) (y := w.y_v) (bonus := ctx.Bonus) hKb.2.2.1
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
      hpairs hbon1 hbon2 hNT.2.2.1 hNT.2.2.2 hsum_xy hbRB
    rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
    · omega
    · have hs := hRed t ht1 ht2 ht3; omega
    · have hs := hBlue t ht1 ht2 ht3; omega


/-- `noTrig_close_ge6_at_M1` for `M ≥ 5` (`h_min ≥ 6`) with a known non-ZO layer `s₂ ≥ M + 2`,
taking `¬ (Even (w.u - 1) ∧ Even (w.v - 1))` directly. -/
lemma noTrig_close_ge6_at_M1_noEE (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx) {M s₂ : ℕ}
    (hM5 : 5 ≤ M) (hs₂_lo : M + 2 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo_mid : ∀ h ∈ Finset.Icc (M + 2) (s₂ - 1), IsZOCovered ctx h)
    (w : TrappedWitness ctx (M + 1)) (hNT : IsNoTrigBounded w)
    (hnotEE : ¬ (Even (w.u - 1) ∧ Even (w.v - 1))) : ctx.Goal := by
  have hhi_tau : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := by
    intro h hh
    obtain ⟨α, β, hs, hle⟩ := trig_all_hasTauBound ctx hnoFB
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    exact ⟨α, β, hs, by omega⟩
  have hWs₂_le : layerW ctx.F s₂ ≤ layerW ctx.F (M + 1) :=
    layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
  have hu := hNT.1
  have hv := hNT.2.1
  have huv := w.huv
  rcases bounded_skip_payment_ge6 htop hM5 w hNT hnotEE with ⟨hu2, hp⟩ | ⟨hu3, hv3, hM7, hp⟩
  · refine trig_close_topTau_skip_alpha1 ctx (α₀ := w.u - 1) (β₀ := w.v - 1) (by omega) hs₂_lo hs₂_D (by omega)
      (by rcases hu2 with h | h <;> omega) hlow hzo_mid (fun _ => 0) hhi_tau ?_
    simp only [Finset.sum_const_zero, add_zero]
    rw [if_neg (by omega : M ≠ 3)]
    omega
  · refine trig_close_topTau_skip_alpha_ge3 ctx (α₀ := w.u - 1) (β₀ := w.v - 1) hM5 hM7 hs₂_lo hs₂_D (by omega) (by omega)
      (by omega) hlow hzo_mid (fun _ => 0) hhi_tau ?_
    simp only [Finset.sum_const_zero, add_zero]
    omega
theorem noTrig_close_ge6_at_M1 (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx) {M : ℕ}
    (hM5 : 5 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w : TrappedWitness ctx (M + 1)) (hNT : IsNoTrigBounded w)
    (hnotZO : ¬ IsZOCovered ctx (M + 1)) : ctx.Goal := by
  by_cases hall : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h
  · exact noTrig_close_single_M1 ctx htop (by omega) hMD hlow hall w hNT hnotZO
  obtain ⟨s, hs, _, hmid⟩ := first_not_isZOCovered (by omega) hall
  refine noTrig_close_ge6_at_M1_noEE ctx htop hnoFB hM5 (Finset.mem_Icc.mp hs).1
    (Finset.mem_Icc.mp hs).2 hlow hmid w hNT ?_
  intro hEE
  exact hnotZO ⟨_, _, by have := w.huv; have := hNT.1; have := hNT.2.1; omega,
    Or.inr (Or.inr hEE), noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1⟩

end Erdos561
