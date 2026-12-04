module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigCore
public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrig
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigPeel

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. `HasFitBdry` Predicate & Basic Properties -/

/-- Branch A trigger: some non-zero-offset-covered trapped layer `h ∈ ctx.T` has a witness with
`u = 1` or `v = 1` whose singleton side fits inside `K_star`. -/
def HasFitBdry (ctx : CaseIICtx) : Prop :=
  ∃ h ∈ ctx.T, ¬ IsZOCovered ctx h ∧ ∃ w : TrappedWitness ctx h,
    (w.u = 1 ∧ excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card) ∨
    (w.v = 1 ∧ excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)

/-- When `¬ HasFitBdry ctx` and `¬ IsZOCovered ctx h`, no witness can have `u = 1`. -/
lemma u1_witness_isZOCovered (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hu1 : w.u = 1) :
    IsZOCovered ctx h := by
  by_contra hnotZO
  have hnotfit : ¬ (excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card) := fun hfit =>
    hnoFB ⟨h, w.hhT, hnotZO, w, Or.inl ⟨hu1, hfit⟩⟩
  push Not at hnotfit
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hv_eq : w.v = h := by have := w.huv; omega
  have hx_len : w.x_u = w.a'.length := by
    dsimp only [TrappedWitness.x_u]; rw [hu1, countGe_eq_card_fin]
    have hall : Finset.univ.filter (fun i : Fin w.a'.length => 1 ≤ w.a'[i]) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => w.ha'.2.1 _ (List.getElem_mem _))
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hy_eq : countGe w.b' h = w.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
  have hy_pos : 1 ≤ countGe w.b' h := by
    rw [hy_eq]; have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hu43 := caseII_u43_m_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hy_pos hnotfit
  change w.a'.length + countGe w.b' h ≤ starPackCap w.a' w.K_star.card + 1 + tauAB ctx.H 0 (h - 1) at hu43
  rw [hKcard] at hu43
  have hcap : starPackCap w.a' (2 * w.w_star + 1) ≤ w.w_star := starPackCap_le_half w.ha' w.w_star
  exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩

/-- Symmetric `v = 1` version of `u1_witness_isZOCovered`. -/
lemma v1_witness_isZOCovered (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hv1 : w.v = 1) :
    IsZOCovered ctx h := by
  by_contra hnotZO
  have hnotfit : ¬ (excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) := fun hfit =>
    hnoFB ⟨h, w.hhT, hnotZO, w, Or.inr ⟨hv1, hfit⟩⟩
  push Not at hnotfit
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hu_eq : w.u = h := by have := w.huv; omega
  have hy_len : w.y_v = w.b'.length := by
    dsimp only [TrappedWitness.y_v]; rw [hv1, countGe_eq_card_fin]
    have hall : Finset.univ.filter (fun i : Fin w.b'.length => 1 ≤ w.b'[i]) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => w.hb'.2.1 _ (List.getElem_mem _))
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hx_eq : countGe w.a' h = w.x_u := by dsimp only [TrappedWitness.x_u]; rw [hu_eq]
  have hx_pos : 1 ≤ countGe w.a' h := by
    rw [hx_eq]; have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hx_pos hnotfit
  change countGe w.a' h + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H (h - 1) 0 at hu43
  rw [hKcard] at hu43
  have hcap : starPackCap w.b' (2 * w.w_star + 1) ≤ w.w_star := starPackCap_le_half w.hb' w.w_star
  exact hnotZO ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩

/-- When `¬ HasFitBdry ctx`, EVERY `h ∈ Icc 2 ctx.D` has `HasTauBound ctx h`. -/
lemma trig_all_hasTauBound (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) {h : ℕ}
    (hh : h ∈ Finset.Icc 2 ctx.D) : HasTauBound ctx h := by
  by_cases hhT : h ∈ ctx.T
  · by_cases hzo : IsZOCovered ctx h
    · rcases hzo with ⟨α, β, hsum, _, hle⟩; exact ⟨α, β, hsum, hle⟩
    · match hcl : classify_trapped ctx hhT with
      | .fitBdryBlue w hu1 hfit => exact absurd ⟨h, hhT, hzo, w, Or.inl ⟨hu1, hfit⟩⟩ hnoFB
      | .fitBdryRed w hv1 hfit => exact absurd ⟨h, hhT, hzo, w, Or.inr ⟨hv1, hfit⟩⟩ hnoFB
      | .zeroOffset α β hsum _ hle _ => exact ⟨α, β, hsum, hle⟩
      | .packTrig w hu2 hv2 htau =>
        have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
        exact ⟨w.u - 1, w.v - 1, by have := w.huv; omega, by rcases htau with h1 | h1 <;> omega⟩
      | .noTrig w hu2 hv2 _ _ =>
        exact ⟨w.u - 1, w.v - 1, by have := w.huv; omega, noTrig_layerW_le_add_tauAB ctx hhT w hu2 hv2⟩
  · exact untrapped_hasTauBound ctx hh hhT

/-! ### 2. `TrappedWitness` `(U, V)` Representation & `c`-Shifting -/

lemma dropSeqIter_pairwise_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (c : ℕ) :
    (dropSeqIter l c).Pairwise (· ≥ ·) :=
  dropSeqIter_pairwise hl c

/-- Exact `(x, c)` and `(U, V)` decomposition of any `TrappedWitness`. -/
lemma trappedWitness_to_UV {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    ∃ x ∈ ctx.S, ∃ c ≤ ctx.k,
      w.a = dropSeqIter (ctx.n.drop x) c ∧
      w.b = dropSeqIter (ctx.m.drop (ctx.d - x)) (ctx.k - c) ∧
      w.x_u = countGe ctx.n (w.u + c) - (x + w.W₁) ∧
      w.y_v = countGe ctx.m (w.v + (ctx.k - c)) - (ctx.d - x + w.W₂ + ctx.X.card) ∧
      x + w.W₁ + w.x_u = countGe ctx.n (w.u + c) ∧
      ctx.d - x + w.W₂ + ctx.X.card + w.y_v = countGe ctx.m (w.v + (ctx.k - c)) := by
  obtain ⟨_, x, hxS, c, hc, ha_eq, hb_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha_eq hb_eq
  have hx_u : w.x_u = countGe ctx.n (w.u + c) - (x + w.W₁) := by
    dsimp only [TrappedWitness.x_u, TrappedWitness.a']
    rw [ha_eq, ns_countGe_drop_antitone (by rw [← ha_eq]; exact w.ha.2.2),
      caseII_countGe_dropSeqIter _ c w.u w.hu1, ns_countGe_drop_antitone ctx.hn.2.2]
    omega
  have hy_v : w.y_v = countGe ctx.m (w.v + (ctx.k - c)) - (ctx.d - x + w.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.y_v, TrappedWitness.b']
    rw [hb_eq, ns_countGe_drop_antitone (by rw [← hb_eq]; exact w.hb.2.2),
      caseII_countGe_dropSeqIter _ (ctx.k - c) w.v w.hv1, ns_countGe_drop_antitone ctx.hm.2.2]
    omega
  have hxu_pos : 1 ≤ w.x_u := by have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv_pos : 1 ≤ w.y_v := by have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  exact ⟨x, hxS, c, hc, ha_eq, hb_eq, hx_u, hy_v, by omega, by omega⟩

/-! ### 3. Closing after skipping one layer -/

/-- Sum split helper for `Icc 1 D` around `M` and a skipped index `s ∈ Icc (M + 1) D`. -/
lemma sum_Icc_split_skip (f : ℕ → ℕ) {M s D : ℕ} (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ D) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      (∑ h ∈ Finset.Icc 1 M, f h) + (∑ h ∈ Finset.Icc (M + 1) (s - 1), f h) +
      f s + (∑ h ∈ Finset.Icc (s + 1) D, f h) := by
  have h1 : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
    rw [Finset.disjoint_left]; intro h h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have h2 : Finset.Icc (M + 1) D = Finset.Icc (M + 1) (s - 1) ∪ insert s (Finset.Icc (s + 1) D) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hd2 : Disjoint (Finset.Icc (M + 1) (s - 1)) (insert s (Finset.Icc (s + 1) D)) := by
    rw [Finset.disjoint_left]; intro h h1 h2
    simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega
  have hd3 : s ∉ Finset.Icc (s + 1) D := by simp only [Finset.mem_Icc]; omega
  rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2, Finset.sum_insert hd3]; ring

/-- 1-call closure via `degree_peel_sum_skip_one` with explicit per-layer surplus function `surp`. -/
theorem trig_close_skip_one (ctx : CaseIICtx) {M s : ℕ}
    (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (αf βf : ℕ → ℕ) (surp : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) ∧
      layerW ctx.F h + surp h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      αf h + βf h = h - 1 ∧
      layerW ctx.F h + surp h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h))
    (hpay : layerW ctx.F s ≤ ctx.Δ +
      (∑ h ∈ Finset.Icc (M + 1) (s - 1), surp h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surp h) + ctx.Bonus) : ctx.Goal := by
  have hpeel := degree_peel_sum_skip_one hM1 hMs hsD ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH
    ctx.hF'_lt αf βf (fun h hh => ⟨(hzo h hh).1, (hzo h hh).2.1⟩) (fun h hh => (hhi h hh).1)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + _ + _ ≤ ctx.H.edgeSet.ncard at hpeel
  have hsum_low : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hsum_zo : (∑ h ∈ Finset.Icc (M + 1) (s - 1), layerW ctx.F h) +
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
  have hsum_hi : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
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
  have hΔ_sum : M * ctx.Δ + (s - 1 - M) * ctx.Δ + ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + (s - 1 - M) + 1 + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + (s - 1 - M) * ctx.Δ + ctx.Δ + (ctx.D - s) * ctx.Δ
        = (M + (s - 1 - M) + 1 + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal
  omega


end Erdos561
