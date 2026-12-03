module

public import Erdos561.Gap2.CaseII.Gap2CaseIIABPeelClose
public import Erdos561.Gap2.CaseII.Gap2CaseIIExpPeel
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigRem

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

/-- Pure-vertex Golden Peel with arbitrary general tail `Icc (h_star + 1) D`:
for any `A ⊆ Icc 1 D` with `A.card ≤ h_star - 1`, `α' + β' = h_star - 1`, and
`∀ h ∈ Icc (h_star + 1) D, αf h + βf h = h - 1`,
`(∑ h ∈ A, layerW F₀ h) + (h_star - 1 - A.card) * tauAB H α' β' + ∑_{h_star + 1}^D tauAB H (αf h) (βf h) ≤ e(H)`. -/
theorem golden_peel_tauAB_tail {N D L_bound : ℕ} {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 D)
    {h_star α' β' : ℕ} (hh2 : 2 ≤ h_star) (hA_card : A.card ≤ h_star - 1)
    (hαβ : α' + β' = h_star - 1)
    (αf βf : ℕ → ℕ) (hhi : ∀ h ∈ Finset.Icc (h_star + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ A, layerW (shiftFam n m d' S' k) h) +
      (h_star - 1 - A.card) * tauAB H α' β' +
      (∑ h ∈ Finset.Icc (h_star + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) → targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ A, layerW (shiftFam n m d₀ S₀ k) h) +
        (h_star - 1 - A.card) * tauAB G α' β' +
        (∑ h ∈ Finset.Icc (h_star + 1) D, tauAB G (αf h) (βf h)) ≤ G.edgeSet.ncard by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH hLlt
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG hL
    by_cases hdeg : ∀ v : Fin N, G.degree v ≤ h_star - 1
    · have hhi0 : ∑ h ∈ Finset.Icc (h_star + 1) D, tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have h1 := hhi h hh; have hlo := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_of_deg_lt_add (fun v => by have := hdeg v; omega)))
      rw [hhi0, add_zero]
      exact golden_peel_tauAB hn hm hS₀ hG hIH hL A hA_sub hh2 hA_card hαβ
    · push Not at hdeg
      obtain ⟨v₁, hv₁⟩ := hdeg
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) ⟨v₁, Finset.mem_univ v₁⟩
      set dv := G.degree v
      have hdv_ge : h_star ≤ dv := by have := hv_max v₁ (Finset.mem_univ v₁); omega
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
      have hdrop_A : ∑ h ∈ A, layerW (shiftFam n m d₀ S₀ k) h ≤
          A.card + ∑ h ∈ A, layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h := by
        calc ∑ h ∈ A, layerW (shiftFam n m d₀ S₀ k) h
            ≤ ∑ h ∈ A, (1 + layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h) :=
              Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop1_le hn hm hS₀ h (Finset.mem_Icc.mp (hA_sub hh)).1)
          _ = A.card + ∑ h ∈ A, layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hdrop_tau : (h_star - 1 - A.card) * tauAB G α' β' ≤
          (h_star - 1 - A.card) * tauAB G' α' β' + (h_star - 1 - A.card) := by
        have h1 := tauAB_le_deleteVertexEdges_succ G v α' β'
        have h2 := Nat.mul_le_mul_left (h_star - 1 - A.card) h1
        rw [Nat.mul_add, mul_one] at h2; exact h2
      have hdrop_hi : ∑ h ∈ Finset.Icc (h_star + 1) D, tauAB G (αf h) (βf h) ≤
          (dv + 1 - h_star) + ∑ h ∈ Finset.Icc (h_star + 1) D, tauAB G' (αf h) (βf h) := by
        have hstep : ∀ h ∈ Finset.Icc (h_star + 1) D,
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
        have hcnt : ∑ h ∈ Finset.Icc (h_star + 1) D, (if h ≤ dv + 1 then (1 : ℕ) else 0) ≤ dv + 1 - h_star := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : (Finset.Icc (h_star + 1) D).filter (fun h => h ≤ dv + 1) ⊆ Finset.Icc (h_star + 1) (dv + 1) := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega
          have hle := Finset.card_le_card hsub; rw [Nat.card_Icc] at hle; omega
        omega
      omega

private lemma peel_prefix_of_rows {ctx : CaseIICtx} {F₀ : Finset (List ℕ × List ℕ)} {M : ℕ}
    {surpLo : ℕ → ℕ} (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h + surpLo h ≤ ctx.Δ + layerW F₀ h) :
    (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + (∑ h ∈ Finset.Icc 1 M, surpLo h) ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW F₀ h := by
  rw [← Finset.sum_add_distrib]
  calc ∑ h ∈ Finset.Icc 1 M, (layerW ctx.F h + surpLo h)
      ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW F₀ h) := Finset.sum_le_sum hlow
    _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW F₀ h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp

/-- Core helper converting any `topTau`-zero peel inequality on an arbitrary `F₀` into `ctx.Goal`. -/
private lemma close_of_topTau_zero_peel (ctx : CaseIICtx) {F₀ : Finset (List ℕ × List ℕ)}
    {M α₀ β₀ slack : ℕ} (hMD : M + 1 ≤ ctx.D)
    {credit : ℕ}
    (hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + credit ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW F₀ h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpeel : (∑ h ∈ Finset.Icc 1 M, layerW F₀ h) + tauAB ctx.H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) ctx.D,
        tauAB ctx.H
          (if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0)
          (if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0)) ≤
      ctx.H.edgeSet.ncard + slack)
    (hpay : layerW ctx.F (M + 1) + slack ≤
      ctx.Δ + credit + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  change (∑ h ∈ Finset.Icc 1 M, layerW F₀ h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + slack at hpeel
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
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hlow_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]

/-- Core helper converting any `topTau`-skip peel inequality on an arbitrary `F₀` into `ctx.Goal`. -/
private lemma close_of_topTau_skip_peel (ctx : CaseIICtx) {F₀ : Finset (List ℕ × List ℕ)}
    {M s α₀ β₀ slack : ℕ} (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    {credit : ℕ}
    (hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + credit ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW F₀ h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpeel : (∑ h ∈ Finset.Icc 1 M, layerW F₀ h) + tauAB ctx.H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1),
        tauAB ctx.H
          (if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
           else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0)
          (if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
           else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0)) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D,
        tauAB ctx.H
          (if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
           else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0)
          (if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
           else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0)) ≤
      ctx.H.edgeSet.ncard + slack)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s + slack ≤
      2 * ctx.Δ + credit + tauAB ctx.H α₀ β₀ +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  change (∑ h ∈ Finset.Icc 1 M, layerW F₀ h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + slack at hpeel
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

/-- Lifted even-`M ≥ 6` zero-skip ABPeel wrapper on `ctx.F_red K_max`. -/
theorem remRed_close_topTau_zero_evenM_ab (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M α₀ β₀ : ℕ} (hM6 : 6 ≤ M) (hM_even : Even M) (hMD : M + 1 ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (surpLo : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h + surpLo h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (M / 2 + 2) ≤
      ctx.Δ + (∑ h ∈ Finset.Icc 1 M, surpLo h) + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_evenM_ab (D := ctx.D) (s := ctx.D + 1)
    hM6 hM_even (by omega) hα1 hβ1 hsum0 hn_val ctx.hm (ctx.hS_rest K_max)
    (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt) αf βf
    (fun h hh => by
      have hh' : h ∈ Finset.Icc (M + 2) ctx.D := by simpa only [Nat.add_sub_cancel] using hh
      simp only [αf, βf, dif_pos hh']
      have r := (hzo h hh').choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by simp only [Finset.mem_Icc] at hh; omega)
  have hhi_emp : Finset.Icc (ctx.D + 1 + 1) ctx.D = ∅ := Finset.Icc_eq_empty (by omega)
  rw [Nat.add_sub_cancel, hhi_emp, Finset.sum_empty, add_zero] at hpeel
  exact close_of_topTau_zero_peel ctx hMD (peel_prefix_of_rows hlow) hzo hpeel hpay

/-- Lifted even-`M ≥ 6` 1-skip ABPeel wrapper on `ctx.F_red K_max`. -/
theorem remRed_close_topTau_skip_evenM_ab (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M s α₀ β₀ : ℕ} (hM6 : 6 ≤ M) (hM_even : Even M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (surpLo : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h + surpLo h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s + (M / 2 + 2) ≤
      2 * ctx.Δ + (∑ h ∈ Finset.Icc 1 M, surpLo h) + tauAB ctx.H α₀ β₀ +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_evenM_ab (D := ctx.D)
    hM6 hM_even hs hα1 hβ1 hsum0 hn_val ctx.hm (ctx.hS_rest K_max)
    (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt) αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  exact close_of_topTau_skip_peel ctx hs hsD (peel_prefix_of_rows hlow) hzo surpHi hhi hpeel hpay

/-- Use one smaller arrowed family to pay the prefix in aggregate before a zero-offset tail. -/
theorem prefix_topTau_zero (ctx : CaseIICtx) {n m : List ℕ} {d k : ℕ} {S : Finset ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d) (hk : k ≤ ctx.k)
    (arr : ArrowsFam ctx.H (shiftFam n m d S k)) (smaller : targetLFam (shiftFam n m d S k) < ctx.L_bound)
    {M α₀ β₀ : ℕ} (hM2 : 2 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {credit : ℕ}
    (hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + credit ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d S k) h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      ctx.Δ + credit + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_allM_exp (D := ctx.D) (s := ctx.D + 1)
    hM2 (by omega) hα1 hβ1 hsum0 hn hm hS arr (fun h => ctx.hIH (h.trans hk)) smaller αf βf
    (fun h hh => by
      have hh' : h ∈ Finset.Icc (M + 2) ctx.D := by simpa only [Nat.add_sub_cancel] using hh
      simp only [αf, βf, dif_pos hh']
      have r := (hzo h hh').choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by simp only [Finset.mem_Icc] at hh; omega)
  have hhi_emp : Finset.Icc (ctx.D + 1 + 1) ctx.D = ∅ := Finset.Icc_eq_empty (by omega)
  rw [Nat.add_sub_cancel, hhi_emp, Finset.sum_empty, add_zero] at hpeel
  exact close_of_topTau_zero_peel ctx hMD hlow_sum hzo hpeel hpay

/-- Use one smaller arrowed family to pay the prefix in aggregate before a skipped layer. -/
theorem prefix_topTau_skip (ctx : CaseIICtx) {n m : List ℕ} {d k : ℕ} {S : Finset ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d) (hk : k ≤ ctx.k)
    (arr : ArrowsFam ctx.H (shiftFam n m d S k)) (smaller : targetLFam (shiftFam n m d S k) < ctx.L_bound)
    {M s α₀ β₀ : ℕ} (hM2 : 2 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {credit : ℕ}
    (hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + credit ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d S k) h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s +
        (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      2 * ctx.Δ + credit + tauAB ctx.H α₀ β₀ +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_allM_exp (D := ctx.D)
    hM2 hs hα1 hβ1 hsum0 hn hm hS arr (fun h => ctx.hIH (h.trans hk)) smaller αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  exact close_of_topTau_skip_peel ctx hs hsD hlow_sum hzo surpHi hhi hpeel hpay

/-- Universal all-`M ≥ 2` zero-skip exponential-slack peel wrapper on `ctx.F'`. -/
theorem trig_close_topTau_zero_allM_exp (ctx : CaseIICtx) {M α₀ β₀ : ℕ}
    (hM2 : 2 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      ctx.Δ + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  have low := peel_prefix_of_rows (ctx := ctx) (F₀ := ctx.F') (M := M) (surpLo := fun _ => 0)
    (fun h hh => by simpa only [add_zero] using hlow h hh)
  exact prefix_topTau_zero ctx ctx.hn ctx.hm ctx.hS' le_rfl ctx.hH_arr ctx.hF'_lt
    hM2 hMD hα1 hβ1 hsum0 (credit := 0) (by simpa [CaseIICtx.F'] using low) hzo (by simpa using hpay)

/-- Universal all-`M ≥ 2` 1-skip exponential-slack peel wrapper on `ctx.F'`. -/
theorem trig_close_topTau_skip_allM_exp (ctx : CaseIICtx) {M s α₀ β₀ : ℕ}
    (hM2 : 2 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s +
        (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      2 * ctx.Δ + tauAB ctx.H α₀ β₀ + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  have low := peel_prefix_of_rows (ctx := ctx) (F₀ := ctx.F') (M := M) (surpLo := fun _ => 0)
    (fun h hh => by simpa only [add_zero] using hlow h hh)
  exact prefix_topTau_skip ctx ctx.hn ctx.hm ctx.hS' le_rfl ctx.hH_arr ctx.hF'_lt
    hM2 hs hsD hα1 hβ1 hsum0 (credit := 0) (by simpa [CaseIICtx.F'] using low) hzo surpHi hhi (by simpa using hpay)

/-- Universal all-`M ≥ 2` zero-skip exponential-slack peel wrapper on `ctx.F_red K_max`. -/
theorem remRed_close_topTau_zero_allM_exp (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M α₀ β₀ : ℕ} (hM2 : 2 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (surpLo : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h + surpLo h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      ctx.Δ + (∑ h ∈ Finset.Icc 1 M, surpLo h) + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  have valid := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  exact prefix_topTau_zero ctx valid ctx.hm (ctx.hS_rest K_max) le_rfl
    (ctx.arrows_F_red hK) (ctx.targetLFam_F_red_lt hK hnt) hM2 hMD hα1 hβ1 hsum0
    (peel_prefix_of_rows hlow) hzo hpay

/-- Universal all-`M ≥ 2` 1-skip exponential-slack peel wrapper on `ctx.F_red K_max`. -/
theorem remRed_close_topTau_skip_allM_exp (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M s α₀ β₀ : ℕ} (hM2 : 2 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (surpLo : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h + surpLo h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s +
        (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      2 * ctx.Δ + (∑ h ∈ Finset.Icc 1 M, surpLo h) + tauAB ctx.H α₀ β₀ +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  have valid := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  exact prefix_topTau_skip ctx valid ctx.hm (ctx.hS_rest K_max) le_rfl
    (ctx.arrows_F_red hK) (ctx.targetLFam_F_red_lt hK hnt) hM2 hs hsD hα1 hβ1 hsum0
    (peel_prefix_of_rows hlow) hzo surpHi hhi hpay

end

end Erdos561
