module

public import Erdos561.Gap2.CaseII.Gap2CaseIIABPeelLift
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigCore

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

/-- Lifted even-`M ≥ 6`, general `(α₀, β₀)` degree-peeling bound with 1 skip at `s ≥ M + 2`
(taking `s = D + 1` gives zero skips). -/
theorem degree_peel_sum_topTau_skip_evenM_ab {N D M s α₀ β₀ L_bound : ℕ}
    (hM6 : 6 ≤ M) (hM_even : Even M) (hs : M + 2 ≤ s)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + (M / 2 + 2) := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) → targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB G α₀ β₀ +
        (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G (αf h) (βf h)) +
        (∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h)) ≤ G.edgeSet.ncard + (M / 2 + 2) by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH hLlt
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG hL
    by_cases hdeg : ∀ v : Fin N, G.degree v ≤ M
    · have hmid0 : ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have h1 := hzo h hh; have hhM : M + 2 ≤ h := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun v => by have := hdeg v; omega) h1.2))
      have hhi0 : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have h1 := hhi h hh; have hhs : s + 1 ≤ h := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_of_deg_lt_add (fun v => by have := hdeg v; omega)))
      rw [hmid0, hhi0, add_zero, add_zero]
      exact peel_to_M_base_evenM_ab hM6 hM_even hα1 hβ1 hsum0 hdeg hn hm hS₀ hG hIH hL
    · push Not at hdeg
      obtain ⟨v₁, hv₁⟩ := hdeg
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) ⟨v₁, Finset.mem_univ v₁⟩
      set dv := G.degree v
      have hdv_gt : M + 1 ≤ dv := by have := hv_max v₁ (Finset.mem_univ v₁); omega
      have hG_deg : ∀ u : Fin N, G.degree u ≤ dv := fun u => hv_max u (Finset.mem_univ u)
      set G' := deleteVertexEdges G v
      have he_eq : G'.edgeSet.ncard + dv = G.edgeSet.ncard := by
        have h1 := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v; dsimp only [G', dv]; omega
      have hG'_arr : ArrowsFam G' (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) := by
        have h1 := arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hG {v}
        have hGe : deleteVertsEdges G {v} = G' := by ext x y; simp [G', deleteVertsEdges, deleteVertexEdges]
        simpa only [Finset.card_singleton, hGe] using h1
      have hS₁ : ∀ x ∈ finsetAdd S₀ (Finset.range 2), x ≤ d₀ + 1 := fun x hx => by
        rcases (mem_finsetAdd_iff ..).mp hx with ⟨a, ha, b, hb, rfl⟩
        have := hS₀ a ha; have := Finset.mem_range.mp hb; omega
      have hL₁ : targetLFam (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) < L_bound :=
        lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS₀ 1) hL
      have hih := ih G'.edgeSet.ncard (by omega) G' rfl (d₀ + 1) _ hS₁ hG'_arr hL₁
      have hdrop_low : ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h ≤
          M + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h := by
        calc ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h
            ≤ ∑ h ∈ Finset.Icc 1 M, (1 + layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h) :=
              Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop1_le hn hm hS₀ h (Finset.mem_Icc.mp hh).1)
          _ = M + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
      have hdrop_tau0 : tauAB G α₀ β₀ ≤ tauAB G' α₀ β₀ + 1 := tauAB_le_deleteVertexEdges_succ G v α₀ β₀
      have hdrop_mid : ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G (αf h) (βf h) ≤
          (min dv (s - 1) - (M + 1)) + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G' (αf h) (βf h) := by
        have hstep : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
            tauAB G (αf h) (βf h) ≤ tauAB G' (αf h) (βf h) + if h ≤ dv then 1 else 0 := fun h hh => by
          by_cases hle : h ≤ dv
          · rw [if_pos hle]; exact tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
          · rw [if_neg hle, add_zero]
            have h1 := hzo h hh
            have h0 : tauAB G (αf h) (βf h) = 0 := tauAB_eq_zero_of_hasABColoring
              (hasABColoring_zeroOffset (fun u => by have := hG_deg u; omega) h1.2)
            omega
        have hsum1 := Finset.sum_le_sum hstep
        rw [Finset.sum_add_distrib] at hsum1
        have hcnt : ∑ h ∈ Finset.Icc (M + 2) (s - 1), (if h ≤ dv then (1 : ℕ) else 0) ≤
            min dv (s - 1) - (M + 1) := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : (Finset.Icc (M + 2) (s - 1)).filter (fun h => h ≤ dv) ⊆ Finset.Icc (M + 2) (min dv (s - 1)) := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega
          have hle := Finset.card_le_card hsub; rw [Nat.card_Icc] at hle; omega
        omega
      have hdrop_hi : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) ≤
          (dv - (s - 1)) + ∑ h ∈ Finset.Icc (s + 1) D, tauAB G' (αf h) (βf h) := by
        have hstep : ∀ h ∈ Finset.Icc (s + 1) D,
            tauAB G (αf h) (βf h) ≤ tauAB G' (αf h) (βf h) + if h ≤ dv + 1 then 1 else 0 := fun h hh => by
          by_cases hle : h ≤ dv + 1
          · rw [if_pos hle]; exact tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
          · rw [if_neg hle, add_zero]
            have h1 := hhi h hh
            have h0 : tauAB G (αf h) (βf h) = 0 := tauAB_eq_zero_of_hasABColoring
              (hasABColoring_of_deg_lt_add (fun u => by have := hG_deg u; omega))
            omega
        have hsum1 := Finset.sum_le_sum hstep
        rw [Finset.sum_add_distrib] at hsum1
        have hcnt : ∑ h ∈ Finset.Icc (s + 1) D, (if h ≤ dv + 1 then (1 : ℕ) else 0) ≤ dv - (s - 1) := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : (Finset.Icc (s + 1) D).filter (fun h => h ≤ dv + 1) ⊆ Finset.Icc (s + 1) (dv + 1) := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega
          have hle := Finset.card_le_card hsub; rw [Nat.card_Icc] at hle; omega
        omega
      have htail_le : (min dv (s - 1) - (M + 1)) + (dv - (s - 1)) ≤ dv - (M + 1) := by omega
      omega

/-- Zero-skip `CaseIICtx` closure wrapper around `degree_peel_sum_topTau_skip_evenM_ab`
(using `s = ctx.D + 1`) for even `M ≥ 6` and arbitrary `1 ≤ α₀, 1 ≤ β₀, α₀ + β₀ = M`. -/
lemma trig_close_topTau_zero_evenM_ab (ctx : CaseIICtx) {M α₀ β₀ : ℕ}
    (hM6 : 6 ≤ M) (hM_even : Even M) (hMD : M + 1 ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (M / 2 + 2) ≤ ctx.Δ + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_evenM_ab (D := ctx.D) (s := ctx.D + 1)
    hM6 hM_even (by omega) hα1 hβ1 hsum0 ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by
      have hh' : h ∈ Finset.Icc (M + 2) ctx.D := by simpa only [Nat.add_sub_cancel] using hh
      simp only [αf, βf, dif_pos hh']
      have r := (hzo h hh').choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by simp only [Finset.mem_Icc] at hh; omega)
  have hhi_emp : Finset.Icc (ctx.D + 1 + 1) ctx.D = ∅ := Finset.Icc_eq_empty (by omega)
  rw [Nat.add_sub_cancel, hhi_emp, Finset.sum_empty, add_zero] at hpeel
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
    ctx.H.edgeSet.ncard + (M / 2 + 2) at hpeel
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
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + layerW ctx.F (M + 1) +
      (∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h) := by
    have h1 : Finset.Icc 1 ctx.D = Finset.Icc 1 (M + 1) ∪ Finset.Icc (M + 2) ctx.D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have h2 : Disjoint (Finset.Icc 1 (M + 1)) (Finset.Icc (M + 2) ctx.D) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have h3 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_union h2, h3, Finset.sum_insert (by simp), add_comm (layerW ctx.F (M + 1))]
  have hΔ_sum : M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : M + 1 + (ctx.D - (M + 1)) = ctx.D := by omega
    calc M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ
        = (M + 1 + (ctx.D - (M + 1))) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

/-- 1-skip `CaseIICtx` closure wrapper around `degree_peel_sum_topTau_skip_evenM_ab`
for even `M ≥ 6`, `M + 2 ≤ s ≤ ctx.D`, and arbitrary `1 ≤ α₀, 1 ≤ β₀, α₀ + β₀ = M`. -/
lemma trig_close_topTau_skip_evenM_ab (ctx : CaseIICtx) {M s α₀ β₀ : ℕ}
    (hM6 : 6 ≤ M) (hM_even : Even M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s + (M / 2 + 2) ≤
      2 * ctx.Δ + tauAB ctx.H α₀ β₀ + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_evenM_ab (D := ctx.D) hM6 hM_even hs hα1 hβ1 hsum0
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
    ctx.H.edgeSet.ncard + (M / 2 + 2) at hpeel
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
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + layerW ctx.F (M + 1) +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h) + layerW ctx.F s +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) := by
    have h1 : Finset.Icc 1 ctx.D = Finset.Icc 1 s ∪ Finset.Icc (s + 1) ctx.D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have h2 : Disjoint (Finset.Icc 1 s) (Finset.Icc (s + 1) ctx.D) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have h3 : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h4 : Finset.Icc 1 (s - 1) = Finset.Icc 1 (M + 1) ∪ Finset.Icc (M + 2) (s - 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have h5 : Disjoint (Finset.Icc 1 (M + 1)) (Finset.Icc (M + 2) (s - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have h6 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_union h2, h3, Finset.sum_insert (by simp; omega),
      h4, Finset.sum_union h5, h6, Finset.sum_insert (by simp)]; ring
  have hΔ_sum : M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : M + 2 + (s - (M + 2)) + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ
        = (M + 2 + (s - (M + 2)) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

end

end Erdos561
