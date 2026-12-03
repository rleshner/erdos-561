module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiCore
public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigB2
public import Erdos561.Gap2.CaseII.Gap2CaseIISwapRem

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

/-- From `ctx.hK_bounds`: for every `K ∈ ctx.Ks`, `3 * b + 2 ≤ 2 * w`, and if `b` is odd then `3 * b + 3 ≤ 2 * w`. -/
lemma hK_bounds_3b_add2_le (ctx : CaseIICtx) {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) :
    3 * bdryDef ctx.G ctx.D K + 2 ≤ 2 * (K.card / 2) ∧
    (bdryDef ctx.G ctx.D K % 2 = 1 → 3 * bdryDef ctx.G ctx.D K + 3 ≤ 2 * (K.card / 2)) := by
  have ⟨h3b, hpar, _, hD2w⟩ := ctx.hK_bounds hK
  exact ⟨by omega, fun hodd => by omega⟩

/-- For `K_max, K₂ ∈ ctx.Ks`, `bdryDef K_max ≤ 2 * (K₂.card / 2 - (K₂.card + bdryDef K₂) / 4)`. -/
lemma bdry_le_two_mul_w_sub_q4 (ctx : CaseIICtx) {K₁ K₂ : Finset (Fin ctx.N)}
    (hK₁ : K₁ ∈ ctx.Ks) (hK₂ : K₂ ∈ ctx.Ks) :
    bdryDef ctx.G ctx.D K₁ ≤ 2 * (K₂.card / 2 - (K₂.card + bdryDef ctx.G ctx.D K₂) / 4) := by
  have ⟨h3b₁, _, _, _⟩ := ctx.hK_bounds hK₁
  have ⟨h3b₂, _, _, hD2w₂⟩ := ctx.hK_bounds hK₂
  have hodd₂ := ctx.hodd K₂ hK₂
  have h4q : 4 * ((K₂.card + bdryDef ctx.G ctx.D K₂) / 4) ≤ K₂.card + bdryDef ctx.G ctx.D K₂ :=
    Nat.mul_div_le _ 4
  omega

/-- Under `¬ HasFitBdry ctx`, layer `2` is always `IsZOCovered ctx 2`. -/
lemma isZOCovered_two_of_noFB (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) :
    IsZOCovered ctx 2 :=
  isZOCovered_at_two_of_hasTauBound ctx
    (trig_all_hasTauBound ctx hnoFB (Finset.mem_Icc.mpr ⟨le_rfl, by have := ctx.hD5; omega⟩))

/-- Every non-fitting `w.u = 1` trapped witness satisfies `1 ≤ w.w_star - starPackCap w.a' (2 * w.w_star + 1)`. -/
lemma bdry_nonfit_sred_pos {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h : ℕ} (w : TrappedWitness ctx h)
    (hu1 : w.u = 1) (hnotfit : w.K_star.card < excessSum w.a' + 2 * w.a'.length) :
    1 ≤ w.w_star - starPackCap w.a' (2 * w.w_star + 1) := by
  have ha'_le : w.a'.length ≤ w.w_star := bdry_a'_len_le_wstar hk0 w hu1
  have hKcard := w.hK_card
  have hlt : starPackCap w.a' (2 * w.w_star + 1) < w.a'.length :=
    starPackCap_lt_of_not_fit w.ha' (by omega)
  omega

/-- `M = 1` + `tau_{1,1}` 1-skip closure wrapper on `ctx.F'` (`s ∈ Icc 4 D`, `slack = 1`),
carrying both `surpMid` surpluses on `Icc 4 (s - 1)` (ZO) and `surpHi` surpluses on `Icc (s + 1) D`. -/
theorem trig_close_M1_tau11_skip_mid (ctx : CaseIICtx) {s : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D)
    (hzo2 : IsZOCovered ctx 2)
    (surpMid surpHi : ℕ → ℕ)
    (hmid : ∀ h ∈ Finset.Icc 4 (s - 1),
      ∃ α β, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW ctx.F h + surpMid h ≤ ctx.Δ + tauAB ctx.H α β)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 3 + layerW ctx.F s + 1 ≤
      2 * ctx.Δ + tauAB ctx.H 1 1 +
        (∑ h ∈ Finset.Icc 4 (s - 1), surpMid h) +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  rcases hzo2 with ⟨α₂, β₂, hsum2, _, hW2⟩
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

/-- Multi-component `|Ks| ≥ 3` upgrade for `witness_multi_smart_bRB_full`:
when `3 ≤ ctx.Ks.length`, `w.b_star ≤ 3 * (G_R + G_B) + 1` and `3 ≤ ctx.Bonus`. -/
lemma witness_multi_smart_bRB_Ks3 {ctx : CaseIICtx} {h : ℕ}
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) (hKs3 : 3 ≤ ctx.Ks.length) :
    ∃ G_R G_B b_R b_B : ℕ, b_R + b_B ≤ w.b_star ∧
      w.b_star ≤ 3 * (G_R + G_B) + 1 ∧ 3 ≤ ctx.Bonus ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
        (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R →
        layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
        (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B →
        layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  have hbon3 : 3 ≤ ctx.Bonus := le_trans hKs3 ctx.hBonus_ge
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let Q₁ := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)
  let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)
  have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
    intro K hKm d hd
    have hKb := ctx.hK_bounds hKm; have hodd := ctx.hodd K hKm
    have h1 : (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
      rw [← hodd]; exact Nat.div_le_div_left (by omega) (by omega)
    have h3 := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3; omega
  -- Extract two distinct components K₂, K₃ in Ks.toFinset.erase w.K_star
  have hcard_er : 2 ≤ (ctx.Ks.toFinset.erase w.K_star).card := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr w.hK), List.toFinset_card_of_nodup ctx.hnd]; omega
  obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (ctx.Ks.toFinset.erase w.K_star).card)
  have hcard_er2 : 1 ≤ ((ctx.Ks.toFinset.erase w.K_star).erase K₂).card := by
    rw [Finset.card_erase_of_mem hK₂e]; omega
  obtain ⟨K₃, hK₃e⟩ := Finset.card_pos.mp (by omega : 0 < ((ctx.Ks.toFinset.erase w.K_star).erase K₂).card)
  have hK₃ne : K₃ ≠ K₂ := (Finset.mem_erase.mp hK₃e).1
  have hK₃e' : K₃ ∈ ctx.Ks.toFinset.erase w.K_star := (Finset.mem_erase.mp hK₃e).2
  have hK₂m : K₂ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
  have hK₃m : K₃ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₃e')
  have hKb1 := ctx.hK_bounds w.hK
  have hKb2 := ctx.hK_bounds hK₂m
  have hKb3 := ctx.hK_bounds hK₃m
  have hwb2 := (w_sub_q2_of_b ctx.hD5 hKb1.1 hKb2.2.2.2 hKb2.1).2
  have hwb3 := (w_sub_q2_of_b ctx.hD5 hKb1.1 hKb3.2.2.2 hKb3.1).2
  -- Use `hRed, hBlue` with the actual G_R = W₁ - Q₁, G_B = W₂ - Q₂ via direct construction:
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
  have hca : countGe w.a w.u = w.W₁ + w.x_u := by
    have h1 := ns_countGe_drop_antitone w.ha.2.2 w.W₁ w.u
    have h2 : 2 ≤ w.x_u := by have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
    change w.x_u = countGe w.a w.u - w.W₁ at h1; omega
  have hcb : countGe w.b w.v = w.W₂ + ctx.X.card + w.y_v := by
    have h1 := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) w.v
    have h2 : 2 ≤ w.y_v := w.hyv_lo
    change w.y_v = countGe w.b w.v - (w.W₂ + ctx.X.card) at h1; omega
  have hcbX : countGe (w.b.drop ctx.X.card) w.v = w.W₂ + w.y_v := by
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card w.v, hcb]; omega
  obtain ⟨bR', bB', hbRB', hRed', hBlue'⟩ :=
    lemma43_multi_smart_bRB (u := w.u) (v := w.v) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
      (by omega) (by omega)
  have hQ₁_le : Q₁ ≤ w.W₁ := Finset.sum_le_sum (fun K hK =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))) w.u hu2)
  have hQ₂_le : Q₂ ≤ w.W₂ := Finset.sum_le_sum (fun K hK =>
    hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)) w.v hv2)
  let gR := w.W₁ - Q₁
  let gB := w.W₂ - Q₂
  have hpair_gap : (K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3) +
      (K₃.card / 2 - (2 * (K₃.card / 2) + 1 + bdryDef ctx.G ctx.D K₃) / 3) ≤ gR + gB := by
    have hsum_er : w.W₁ + w.W₂ = ∑ K ∈ ctx.Ks.toFinset.erase w.K_star, K.card / 2 := by
      have hunion : w.Ks₁ ∪ Ks₂ = ctx.Ks.toFinset.erase w.K_star := Finset.union_sdiff_of_subset w.hKs₁
      have hdis : Disjoint w.Ks₁ Ks₂ := disjoint_sdiff_self_right
      dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, Ks₂]
      rw [← Finset.sum_union hdis, hunion]
    have hQ_er : Q₁ + Q₂ ≤ ∑ K ∈ ctx.Ks.toFinset.erase w.K_star,
        (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
      have hunion : w.Ks₁ ∪ Ks₂ = ctx.Ks.toFinset.erase w.K_star := Finset.union_sdiff_of_subset w.hKs₁
      have hdis : Disjoint w.Ks₁ Ks₂ := disjoint_sdiff_self_right
      have h1 : Q₁ ≤ ∑ K ∈ w.Ks₁, (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 :=
        Finset.sum_le_sum (fun K hK => by
          have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))
          rw [← ctx.hodd K hKm]
          exact Nat.div_le_div_left (by omega : 3 ≤ w.u + 1) (by norm_num))
      have h2 : Q₂ ≤ ∑ K ∈ Ks₂, (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 :=
        Finset.sum_le_sum (fun K hK => by
          have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)
          rw [← ctx.hodd K hKm]
          exact Nat.div_le_div_left (by omega : 3 ≤ w.v + 1) (by norm_num))
      rw [← hunion, Finset.sum_union hdis]; omega
    have hsub2 : ({K₂, K₃} : Finset _) ⊆ ctx.Ks.toFinset.erase w.K_star := by
      intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl <;> assumption
    have hsum_diff : ∑ K ∈ ({K₂, K₃} : Finset _), (K.card / 2 - (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3) ≤
        ∑ K ∈ ctx.Ks.toFinset.erase w.K_star, (K.card / 2 - (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3) :=
      Finset.sum_le_sum_of_subset hsub2
    have hsum_tot : (∑ K ∈ ctx.Ks.toFinset.erase w.K_star, (K.card / 2 - (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3)) +
        (∑ K ∈ ctx.Ks.toFinset.erase w.K_star, (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3) =
        ∑ K ∈ ctx.Ks.toFinset.erase w.K_star, K.card / 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun K hK => ?_)
      have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK)
      have hle := hQ_le_w K hKm 2 le_rfl; have hodd := ctx.hodd K hKm
      rw [show K.card = 2 * (K.card / 2) + 1 by omega] at hle; omega
    rw [Finset.sum_pair hK₃ne.symm] at hsum_diff
    dsimp only [gR, gB]; omega
  have hb3G : w.b_star ≤ 3 * (gR + gB) + 1 := by
    dsimp only [TrappedWitness.b_star] at *; omega
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hbase := noTrig_layerW_le_add_tauAB ctx w.hhT w hu2 hv2
  refine ⟨gR, gB, bR', bB', hbRB', hb3G, hbon3, ?_, ?_⟩
  · intro t ht hty hlt
    have hcap_le : starPackCapGe w.a w.u (w.K_star.card - t + (bR' - t)) ≤
        (2 * w.w_star + 1 - t + (bR' - t)) / (w.u + 1) := by
      rw [hKcard]; exact starPackCapGe_le_div w.a w.u _
    have hobs := hRed' t hu2 (by omega)
      (by change starPackCapGe w.a w.u _ + Q₁ < countGe w.a w.u; dsimp only [gR] at hlt; omega)
      (by change Q₂ + ctx.X.card + t < countGe w.b w.v; dsimp only [gB] at hty; omega)
    change countGe w.a w.u + countGe w.b w.v ≤
      starPackCapGe w.a w.u _ + Q₁ + Q₂ + ctx.X.card + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    dsimp only [gR, gB] at *; omega
  · intro t ht htx hlt
    have hcap_le : starPackCapGe (w.b.drop ctx.X.card) w.v (w.K_star.card - t + (bB' - t)) ≤
        (2 * w.w_star + 1 - t + (bB' - t)) / (w.v + 1) := by
      rw [hKcard]; exact starPackCapGe_le_div (w.b.drop ctx.X.card) w.v _
    have hobs := hBlue' t hv2 (by omega)
      (by change starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₂ < countGe (w.b.drop ctx.X.card) w.v; dsimp only [gB] at hlt; omega)
      (by change Q₁ + t < countGe w.a w.u; dsimp only [gR] at htx; omega)
    change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
      starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₁ + Q₂ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    dsimp only [gR, gB] at *; omega

/-- Multi-component `|Ks| = 2, w.Ks₁ = ∅` upgrade of `bdry_y_gt_q_zo_surp`:
when `w.u = 1`, `w.Ks₁ = ∅`, and `K₂ ∈ ctx.Ks.toFinset.erase w.K_star`,
`y_v > q_{h+1}` gives an EXTRA `w₂ - (K₂.card + b₂)/(h + 1) ≥ b*/2` surplus on the ZO layer `h`! -/
lemma bdry_y_gt_q_zo_surp_Ks2_empty {ctx : CaseIICtx} {h : ℕ}
    (w : TrappedWitness ctx h) (hu1 : w.u = 1) (hKs1_empty : w.Ks₁ = ∅)
    {K₂ : Finset (Fin ctx.N)} (hK₂ : K₂ ∈ ctx.Ks) (hne : K₂ ≠ w.K_star)
    (hy_gt : (2 * w.w_star + 1 + w.b_star) / (h + 1) < w.y_v) :
    layerW ctx.F h + ((w.w_star - (2 * w.w_star + 1 + w.b_star) / (h + 1)) +
        (K₂.card / 2 - (K₂.card + bdryDef ctx.G ctx.D K₂) / (h + 1))) ≤
      ctx.Δ + tauAB ctx.H 0 (h - 1) := by
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hv_eq : w.v = h := by have := w.huv; omega
  have hcap_eq : noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v = w.b_star := by
    unfold noTrigBCap; dsimp only [TrappedWitness.b_star]; rw [if_neg (by omega)]
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  have hK₂_mem : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hK₂⟩, by simp [hKs1_empty]⟩
  have hQ_le_w : ∀ K ∈ ctx.Ks, (K.card + bdryDef ctx.G ctx.D K) / (h + 1) ≤ K.card / 2 := fun K hKm => by
    have hKb := ctx.hK_bounds hKm; have hodd := ctx.hodd K hKm
    have h1 : (K.card + bdryDef ctx.G ctx.D K) / (h + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
      rw [← hodd]; exact Nat.div_le_div_left (by omega) (by omega)
    have h3 := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3; omega
  have hQ₂_gap : (∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (h + 1)) +
      (K₂.card / 2 - (K₂.card + bdryDef ctx.G ctx.D K₂) / (h + 1)) ≤ w.W₂ := by
    have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂_mem
    have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (h + 1)) hK₂_mem
    have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
      (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (h + 1)) (g := fun K => K.card / 2)
      (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hK)).1)))
    have hle₂ := hQ_le_w K₂ hK₂
    dsimp only [TrappedWitness.W₂, Ks₂] at he1 he2 hrest ⊢; omega
  have hca : countGe w.a w.u = w.x_u := by
    have hW10 : w.W₁ = 0 := by simp [TrappedWitness.W₁, hKs1_empty]
    have h1 := ns_countGe_drop_antitone w.ha.2.2 0 w.u
    dsimp only [TrappedWitness.x_u, TrappedWitness.a']; rw [hW10, List.drop_zero]
  have hcbX : countGe (w.b.drop ctx.X.card) w.v = w.W₂ + w.y_v := by
    have h1 := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) w.v
    have h2 : 2 ≤ w.y_v := w.hyv_lo
    change w.y_v = countGe w.b w.v - (w.W₂ + ctx.X.card) at h1
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card w.v]; omega
  have hcap := starPackCapGe_le_div (w.b.drop ctx.X.card) w.v (2 * w.w_star + 1 + w.b_star)
  have hobs := lemma43_multi_smart_symm (u := w.u) (v := w.v) (t := 0) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁
    (X := ctx.X) hbf (by omega) (by omega) (Nat.zero_le _)
    (by
      rw [hcbX, Nat.sub_zero, Nat.sub_zero, hKcard, hcap_eq, hv_eq]
      change starPackCapGe (w.b.drop ctx.X.card) h (2 * w.w_star + 1 + w.b_star) +
        (∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (h + 1)) < w.W₂ + w.y_v
      rw [hv_eq] at hcap; omega)
    (by
      rw [hKs1_empty, Finset.sum_empty, add_zero, hca]
      have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at *; omega)
  change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
    starPackCapGe (w.b.drop ctx.X.card) w.v (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) +
    (∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)) +
    (∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)) + 0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
  dsimp only [TrappedWitness.b_star] at hobs
  rw [hKs1_empty, Finset.sum_empty, hca, hcbX, Nat.sub_zero, Nat.sub_zero, hKcard, hcap_eq, hu1, hv_eq, Nat.sub_self] at hobs
  rw [hv_eq] at hcap
  have hKb := ctx.hK_bounds w.hK
  have hq_le : (2 * w.w_star + 1 + w.b_star) / (h + 1) ≤ w.w_star := by
    have hlt := gap2Q_lt_w (w := w.w_star) (bstar := w.b_star) hKb.2.2.1
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) hh2
    unfold gap2Q at hlt; omega
  have hle₂ := hQ_le_w K₂ hK₂
  dsimp only [TrappedWitness.b_star] at hobs hcap hq_le ⊢
  omega

end

end Erdos561
