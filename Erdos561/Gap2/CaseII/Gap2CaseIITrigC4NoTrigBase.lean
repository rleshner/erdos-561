module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigC4NoTrigArith
public import Erdos561.Gap2.CaseII.Gap2CaseIIMultiSmart
public import Erdos561.Gap2.CaseII.Gap2CaseIISmartBRB
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigC4Helpers

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. `IsNoTrigBounded` Predicate & Clean Closure Wrappers -/

/-- An interior trapped witness `(2 ≤ u, 2 ≤ v)` whose counts lie below the `gap2Q` ceilings. -/
def IsNoTrigBounded {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : Prop :=
  2 ≤ w.u ∧ 2 ≤ w.v ∧
  w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / (w.u + 1) ∧
  w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / (w.v + 1)


/-- Clean wrapper around `trig_close_C4_dpAB` taking a per-layer surplus on `Icc (M + 2) D`. -/
theorem trig_close_skip_M1_surp (ctx : CaseIICtx) {M : ℕ}
    (hM1 : 1 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (surpHi : ℕ → ℕ)
    (hhi_surp : ∀ h ∈ Finset.Icc (M + 2) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) ≤ ctx.Δ +
      (∑ h ∈ Finset.Icc (M + 2) ctx.D, surpHi h) + ctx.Bonus) : ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hhi_surp h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hhi_surp h hh).choose_spec.choose else 0
  refine trig_close_skip_one ctx hM1 le_rfl hMD hlow αf βf surpHi
    (fun h hh => by simp at hh)
    (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hhi_surp h hh).choose_spec.choose_spec) ?_
  have hemp : Finset.Icc (M + 1) (M + 1 - 1) = ∅ := by ext x; simp
  rw [hemp, Finset.sum_empty, add_zero]; exact hpay

/-- Clean `M = 2` double-tau closure when `Icc 5 D` is all zero-offset (`Bad ⊆ {3, 4}`). -/
theorem trig_close_double_tau_M2_zero_clean (ctx : CaseIICtx) {α₂ β₂ : ℕ}
    (hsum2 : α₂ + β₂ = 3)
    (hlow : ∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo5 : ∀ h ∈ Finset.Icc 5 ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F 3 + layerW ctx.F 4 ≤ 2 * ctx.Δ + 2 * tauAB ctx.H α₂ β₂ + ctx.Bonus) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 5 ctx.D then (hzo5 h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 5 ctx.D then (hzo5 h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_double_tau_M2_zero (by omega : 4 ≤ ctx.D) hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      have hs := (hzo5 h hh).choose_spec.choose_spec
      exact ⟨hs.1, hs.2.1⟩)
  change (∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h) + 2 * tauAB ctx.H α₂ β₂ +
    (∑ h ∈ Finset.Icc 5 ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ 2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 2, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = 2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
  have h5_sum : ∑ h ∈ Finset.Icc 5 ctx.D, layerW ctx.F h ≤
      (ctx.D - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 5 ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 5 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 5 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo5 h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 5 ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - 5 = ctx.D - 4 := by omega
          rw [this]
  have hsplit : Finset.Icc 1 ctx.D = Finset.Icc 1 2 ∪ insert 3 (insert 4 (Finset.Icc 5 ctx.D)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hd : Disjoint (Finset.Icc 1 2) (insert 3 (insert 4 (Finset.Icc 5 ctx.D))) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega
  have hWsum : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 2, layerW ctx.F h) + layerW ctx.F 3 + layerW ctx.F 4 +
        ∑ h ∈ Finset.Icc 5 ctx.D, layerW ctx.F h := by
    rw [hsplit, Finset.sum_union hd, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hΔsum : 2 * ctx.Δ + 2 * ctx.Δ + (ctx.D - 4) * ctx.Δ = ctx.D * ctx.Δ := by
    have : 2 + 2 + (ctx.D - 4) = ctx.D := by omega
    calc 2 * ctx.Δ + 2 * ctx.Δ + (ctx.D - 4) * ctx.Δ = (2 + 2 + (ctx.D - 4)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

/-- Clean `M = 2` double-tau closure skipping `s₃ ∈ Icc 5 D` (with `Icc 5 (s₃ - 1)` all ZO and
per-layer surplus `surpHi` on `Icc (s₃ + 1) D`). -/
theorem trig_close_double_tau_M2_skip_clean (ctx : CaseIICtx) {s₃ α₂ β₂ : ℕ}
    (hs5 : 5 ≤ s₃) (hsD : s₃ ≤ ctx.D) (hsum2 : α₂ + β₂ = 3)
    (hlow : ∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo_mid : ∀ h ∈ Finset.Icc 5 (s₃ - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi_surp : ∀ h ∈ Finset.Icc (s₃ + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 3 + layerW ctx.F 4 + layerW ctx.F s₃ ≤
      3 * ctx.Δ + 2 * tauAB ctx.H α₂ β₂ + (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 5 (s₃ - 1) then (hzo_mid h h1).choose
    else if h2 : h ∈ Finset.Icc (s₃ + 1) ctx.D then (hhi_surp h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 5 (s₃ - 1) then (hzo_mid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s₃ + 1) ctx.D then (hhi_surp h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_double_tau_M2_skip hs5 hsD hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have hs := (hzo_mid h hh).choose_spec.choose_spec; exact ⟨hs.1, hs.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc 5 (s₃ - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi_surp h hh).choose_spec.choose_spec.1)
  change (∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h) + 2 * tauAB ctx.H α₂ β₂ +
    (∑ h ∈ Finset.Icc 5 (s₃ - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ 2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 2, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = 2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h := by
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
  have hhi_sum : (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, layerW ctx.F h) + (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, surpHi h) ≤
      (ctx.D - s₃) * ctx.Δ + ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hni : h ∉ Finset.Icc 5 (s₃ - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi_surp h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s₃) * ctx.Δ + ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s₃ + 1) = ctx.D - s₃ := by omega
          rw [this]
  have hsplit : Finset.Icc 1 ctx.D = Finset.Icc 1 2 ∪ insert 3 (insert 4 (insert s₃ (Finset.Icc 5 (s₃ - 1) ∪ Finset.Icc (s₃ + 1) ctx.D))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hd1 : Disjoint (Finset.Icc 1 2) (insert 3 (insert 4 (insert s₃ (Finset.Icc 5 (s₃ - 1) ∪ Finset.Icc (s₃ + 1) ctx.D)))) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union] at h1 h2; omega
  have hd2 : Disjoint (Finset.Icc 5 (s₃ - 1)) (Finset.Icc (s₃ + 1) ctx.D) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hWsum : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 2, layerW ctx.F h) + layerW ctx.F 3 + layerW ctx.F 4 + layerW ctx.F s₃ +
        (∑ h ∈ Finset.Icc 5 (s₃ - 1), layerW ctx.F h) + ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, layerW ctx.F h := by
    rw [hsplit, Finset.sum_union hd1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_union hd2]; ring
  have hΔsum : 2 * ctx.Δ + 3 * ctx.Δ + (s₃ - 5) * ctx.Δ + (ctx.D - s₃) * ctx.Δ = ctx.D * ctx.Δ := by
    have : 2 + 3 + (s₃ - 5) + (ctx.D - s₃) = ctx.D := by omega
    calc 2 * ctx.Δ + 3 * ctx.Δ + (s₃ - 5) * ctx.Δ + (ctx.D - s₃) * ctx.Δ =
        (2 + 3 + (s₃ - 5) + (ctx.D - s₃)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

/-! ### 2. Smart-`bRB`, Half-`b` (`u = v`), and Multi-Smart (`|Ks| ≥ 2`) Surplus Bridges -/

/-- Unpacks `lemma43_smart_bRB` on any interior `TrappedWitness w` into `(bR, bB)` (`bR + bB ≤ w.b_star`)
with ready-to-use single-tier and two-tier Red/Blue surplus bounds. -/
lemma witness_smart_bRB {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h)
    (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    ∃ bR bB : ℕ, bR + bB ≤ w.b_star ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v → (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) < w.x_u →
        layerW ctx.F h + (w.w_star - (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u → (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) < w.y_v →
        layerW ctx.F h + (w.w_star - (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t v', w.u ≤ v' → t ≤ 2 * w.w_star + 1 → t < w.y_v →
        2 * w.w_star + 1 - t + (bR - t) + (v' - w.u) * (w.x_u - countGe w.a' v') < (v' + 1) * w.x_u →
        layerW ctx.F h +
            (w.w_star - (2 * w.w_star + 1 - t + (bR - t) + (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t v', w.v ≤ v' → t ≤ 2 * w.w_star + 1 → t < w.x_u →
        2 * w.w_star + 1 - t + (bB - t) + (v' - w.v) * (w.y_v - countGe w.b' v') < (v' + 1) * w.y_v →
        layerW ctx.F h +
            (w.w_star - (2 * w.w_star + 1 - t + (bB - t) + (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  obtain ⟨bR, bB, hbRB, hRed, hBlue⟩ :=
    lemma43_smart_bRB w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X) w.hbstar_deg w.hu1 w.hv1
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hbase := noTrig_layerW_le_add_tauAB ctx w.hhT w hu2 hv2
  refine ⟨bR, bB, hbRB, ?_, ?_, ?_, ?_⟩
  · intro t ht hty hlt
    have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - t + (bR - t)) ≤
        (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) := by
      rw [hKcard]; exact starPackCapGe_le_div w.a' w.u _
    have hobs := hRed t hu2 (by omega) (lt_of_le_of_lt hcap_le hlt) hty
    change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u (w.K_star.card - t + (bR - t)) + t + 1 +
      tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  · intro t ht htx hlt
    have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - t + (bB - t)) ≤
        (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) := by
      rw [hKcard]; exact starPackCapGe_le_div w.b' w.v _
    have hobs := hBlue t hv2 (by omega) (lt_of_le_of_lt hcap_le hlt) htx
    change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v (w.K_star.card - t + (bB - t)) + t + 1 +
      tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  · intro t v' huv' ht hty hlt
    have htier := starPackCapGe_two_tier w.a' huv' (w.K_star.card - t + (bR - t))
    have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - t + (bR - t)) ≤
        (2 * w.w_star + 1 - t + (bR - t) + (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
    have hcap_lt : starPackCapGe w.a' w.u (w.K_star.card - t + (bR - t)) < w.x_u := by
      refine lt_of_le_of_lt hcap_le ?_
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
    have hobs := hRed t hu2 (by omega) hcap_lt hty
    change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u (w.K_star.card - t + (bR - t)) + t + 1 +
      tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  · intro t v' hvv' ht htx hlt
    have htier := starPackCapGe_two_tier w.b' hvv' (w.K_star.card - t + (bB - t))
    have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - t + (bB - t)) ≤
        (2 * w.w_star + 1 - t + (bB - t) + (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
    have hcap_lt : starPackCapGe w.b' w.v (w.K_star.card - t + (bB - t)) < w.y_v := by
      refine lt_of_le_of_lt hcap_le ?_
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
    have hobs := hBlue t hv2 (by omega) hcap_lt htx
    change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v (w.K_star.card - t + (bB - t)) + t + 1 +
      tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega

end Erdos561
