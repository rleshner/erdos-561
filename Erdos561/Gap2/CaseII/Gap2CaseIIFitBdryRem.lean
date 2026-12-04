module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryMbZero
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryPeelM

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Parameterized `b'` / `b` Helpers for `fitBdry_k0_bothFit_Ma_rem_close` -/

lemma fitBdry_U_bound_b'_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    (hfitA : excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length ≤ w.K_star.card)
    {h : ℕ} (hh2 : 2 ≤ h) :
    countGe (b.drop (w.W₂ + ctx.X.card)) h ≤
      (2 * (w.w_star + 1 - (a.drop w.W₁).length) - excessSum (a.drop w.W₁)) +
      tauAB ctx.H 0 (h - 1) := by
  have hKcard := w.hK_card
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  have hiso := iso_tau_bound ha_val hb_val hArr w.hK w.hKs₁ (X := ctx.X) hh2 hs_pos hfitA
  change countGe (b.drop (w.W₂ + ctx.X.card)) h ≤
    (w.K_star.card + 1 - (excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length)) +
    tauAB ctx.H 0 (h - 1) at hiso
  omega

/-! ### 2. `fitBdry_k0_bothFit_Ma_yD_zero_ab` & `fitBdry_k0_bothFit_Ma_rem_close_pub` -/

/-- When `w.W₁ < a₁.length ≤ w.W₁ + ctx.X.card`, putting `E(w.Ks₁)` and `X_R ⊆ ctx.X` of size
`a₁.length - 1 - w.W₁` in Red forces `a₁.length + countGe b₁ ctx.D - 1 ≤ w.W₁ + cap* + capK2 + ctx.X.card`! -/
lemma fitBdry_k0_bothFit_Ma_WD_small_cap_X {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a₁ b₁ : List ℕ} (hmem₁ : (a₁, b₁) ∈ ctx.F)
    (ha₁_gt : w.W₁ < a₁.length) (ha₁_le : a₁.length ≤ w.W₁ + ctx.X.card) :
    a₁.length + countGe b₁ ctx.D - 1 ≤
      w.W₁ + (w.K_star.card + w.b_star) / (ctx.D + 1) +
        (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
        ctx.X.card := by
  have hD5 := ctx.hD5
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set cap_s := (w.K_star.card + w.b_star) / (ctx.D + 1)
  set capK2 := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)
  set r_X := a₁.length - 1 - w.W₁
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq (s := ctx.X) (n := r_X) (by omega)
  let R := componentCoverEdges ctx.G w.Ks₁ X_R
  have hs1_pos : 1 ≤ (a₁.drop w.W₁).length := by rw [List.length_drop]; omega
  obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem₁ hs1_pos (R := R) (fun _ _ h => h.1)
    (by rw [List.length_drop, hXR_card]; omega) (fun _ _ ⟨_, h⟩ => h)
  let BigB := Finset.univ.filter (fun i : Fin b₁.length => ctx.D ≤ b₁[i])
  let J_X := BigB.filter (fun i => ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R)
  let J_K := fun K : Finset (Fin ctx.N) => BigB.filter (fun i => cB ⟨i, 0⟩ ∈ K)
  have hJX : J_X.card ≤ ctx.X.card - r_X := by
    have h1 := card_stars_hitting_set_le_fb hNpos cB J_X (ctx.X \ X_R) (fun _ hi => (Finset.mem_filter.mp hi).2)
    rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card] at h1; exact h1
  have hJK_cap : ∀ K ∈ ctx.Ks, (J_K K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
    (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [mul_comm]
      exact card_D_stars_centered_in_K_le_mb sdiff_le cB hK (J_K K)
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
        (fun i hi => (Finset.mem_filter.mp hi).2))
  have hBig_sub : BigB ⊆ J_X ∪ (J_K w.K_star ∪ Ks₂.biUnion J_K) := by
    intro i hi
    by_cases hhitX : ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hhitX⟩)
    · refine Finset.mem_union_right _ ?_
      obtain ⟨K, hKm, h0K, _⟩ := blue_D_star_center_mem (Ks_R := w.Ks₁) (U_R := X_R) (R := R)
        (fun K hK _ _ hG hu hv => ⟨hG, Or.inl ⟨K, hK, hu, hv⟩⟩)
        (fun _ _ hG hU => ⟨hG, Or.inr hU⟩) cB i (Finset.mem_filter.mp hi).2 hhitX
      rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotK1⟩
      by_cases hKs : K = w.K_star
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hKs ▸ h0K⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKs, hK_all⟩, hnotK1⟩,
           Finset.mem_filter.mpr ⟨hi, h0K⟩⟩)
  have hKs2_le : (Ks₂.biUnion J_K).card ≤ capK2 :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K hK =>
      hJK_cap K (List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK).1).2)))
  have hKs_le : (J_K w.K_star).card ≤ cap_s := hJK_cap w.K_star w.hK
  have hBigB : countGe b₁ ctx.D = BigB.card := countGe_eq_card_filter_fin_mb b₁ ctx.D
  have h1 := Finset.card_le_card hBig_sub
  have h2 := Finset.card_union_le J_X (J_K w.K_star ∪ Ks₂.biUnion J_K)
  have h3 := Finset.card_union_le (J_K w.K_star) (Ks₂.biUnion J_K)
  have ha1_eq : a₁.length - 1 = w.W₁ + r_X := by omega
  omega

set_option maxHeartbeats 800000 in
/-- Closes `ctx.Goal` for any `(a, b) ∈ ctx.F` with `ctx.X.card + 1 ≤ a'.length`, `a'` fitting in
`w.K_star`, `countGe b' ctx.D = 0`, `1 ≤ countGe b ctx.D`, `hMa` on `Icc 2 (ctx.D - 1)`, and
`layerW ctx.F ctx.D + (w.W₂ + ctx.X.card + (w.w_star + 1 - a'.length)) ≤ ctx.Δ + countGe b ctx.D`. -/
theorem fitBdry_k0_bothFit_Ma_yD_zero_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hX_s : ctx.X.card + 1 ≤ (a.drop w.W₁).length)
    (hfitA : excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length ≤ w.K_star.card)
    (hMa : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - (a.drop w.W₁).length) ≤
        ctx.Δ + countGe (b.drop (w.W₂ + ctx.X.card)) h)
    (hMa_D : layerW ctx.F ctx.D +
      (w.W₂ + ctx.X.card + (w.w_star + 1 - (a.drop w.W₁).length)) ≤ ctx.Δ + countGe b ctx.D)
    (hyD0 : countGe (b.drop (w.W₂ + ctx.X.card)) ctx.D = 0)
    (hybD1 : 1 ≤ countGe b ctx.D) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hKb := ctx.hK_bounds w.hK
  have hDb_par := (ctx.hcomp w.K_star w.hK).hb_par
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  set a' := a.drop w.W₁
  set b' := b.drop (w.W₂ + ctx.X.card)
  set s := a'.length
  set c := w.w_star + 1 - s
  set m := ctx.D / 2
  have hs_pos : 1 ≤ s := by omega
  have hs_le : s ≤ w.w_star := by omega
  have hybD_le : countGe b ctx.D ≤ w.W₂ + ctx.X.card := by
    have h1 : countGe b' ctx.D = countGe b ctx.D - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone hb_val.2.2 (w.W₂ + ctx.X.card) ctx.D
    omega
  set dD := w.W₂ + ctx.X.card - countGe b ctx.D
  have hWD_dD : layerW ctx.F ctx.D + c + dD ≤ ctx.Δ := by omega
  obtain ⟨Z, z, hH₀_deg, _, _, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) ≤ z h := fun h hh =>
    htau_all h hh 0 (h - 1) (by omega) (Or.inl rfl)
  have hW1_top := fitBdry_W1_le_add_Z_eH0 ctx Z
  by_cases hhi0 : countGe b' (m + 1) = 0
  · have hlo_sum : ∑ h ∈ Finset.Icc 2 m, layerW ctx.F h ≤
        (m - 1) * ctx.Δ + (m - 1) * c + ∑ h ∈ Finset.Icc 2 m, z h := by
      have hper : ∀ h ∈ Finset.Icc 2 m, layerW ctx.F h ≤ ctx.Δ + c + z h := fun h hh => by
        have hh_Icc : h ∈ Finset.Icc 2 (ctx.D - 1) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩
        have h1' := hMa h hh_Icc
        have h2 := fitBdry_U_bound_b'_ab w hmem hs_pos hfitA (Finset.mem_Icc.mp hh).1
        have h3 := htau h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
        change countGe b' h ≤ (2 * c - excessSum a') + tauAB ctx.H 0 (h - 1) at h2
        omega
      have hs := Finset.sum_le_sum hper
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
      have hcard : m + 1 - 2 = m - 1 := by omega
      rw [hcard] at hs; exact hs
    have hhi_sum : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h + (ctx.D - 1 - m) * c ≤
        (ctx.D - 1 - m) * ctx.Δ := by
      have hper : ∀ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h + c ≤ ctx.Δ := fun h hh => by
        have h1 := hMa h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        have h0 : countGe b' h = 0 := by have := countGe_antitone_val b' (Finset.mem_Icc.mp hh).1; omega
        omega
      have hs := Finset.sum_le_sum hper
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
      have hcard : ctx.D - 1 + 1 - (m + 1) = ctx.D - 1 - m := by omega
      rw [hcard] at hs; exact hs
    have hmc : (m - 1) * c ≤ (ctx.D - 1 - m) * c := Nat.mul_le_mul_right c (by omega)
    have hsum_z_le : ∑ h ∈ Finset.Icc 2 m, z h ≤ ∑ h ∈ Finset.Icc 2 ctx.D, z h :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
    have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        layerW ctx.F 1 + (∑ h ∈ Finset.Icc 2 m, layerW ctx.F h) +
        (∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h) + layerW ctx.F ctx.D := by
      have hu1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hu2 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hu3 : Finset.Icc 2 (ctx.D - 1) = Finset.Icc 2 m ∪ Finset.Icc (m + 1) (ctx.D - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd3 : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) (ctx.D - 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hu1, Finset.sum_insert (by simp), hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          hu3, Finset.sum_union hd3]; omega
    have hDmul : ctx.Δ + (m - 1) * ctx.Δ + (ctx.D - 1 - m) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
      calc ctx.Δ + (m - 1) * ctx.Δ + (ctx.D - 1 - m) * ctx.Δ + ctx.Δ
          = (1 + (m - 1) + (ctx.D - 1 - m) + 1) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by congr 1; omega
    have hneed := ctx.hneed
    have he_tot := ctx.he_tot
    change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
    omega
  · set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
    set W2 := w.W₂
    set nK2 := Ks₂.card
    set B2 := ∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K
    set capK2 := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)
    have hKs₂_mem : ∀ K ∈ Ks₂, K ∈ ctx.Ks := fun K hK =>
      List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK).1).2
    obtain ⟨_, hdeg4_s, hdef_s, _⟩ := fitBdry_K_deg_props ctx w.hK
    obtain ⟨U_star, hUstar_sub, hUstar_dom, hUstar_card⟩ :=
      exists_dom_set_deg5 ctx.G w.K_star w.b_star hdeg4_s hdef_s
    have hU_K2_ex : ∀ K ∈ Ks₂, ∃ U ⊆ K, (∀ x ∈ K, x ∈ U ∨ ∃ v ∈ U, ctx.G.Adj v x) ∧
        1000000 * U.card ≤ 417649 * K.card + 50421 * bdryDef ctx.G ctx.D K := fun K hK => by
      obtain ⟨_, hdeg4, hdef, _⟩ := fitBdry_K_deg_props ctx (hKs₂_mem K hK)
      exact exists_dom_set_deg5 ctx.G K (bdryDef ctx.G ctx.D K) hdeg4 hdef
    choose U_K2 hUK2_sub hUK2_dom hUK2_card using hU_K2_ex
    set UK2 := ∑ K ∈ Ks₂.attach, (U_K2 K.1 K.2).card
    have hsum_Kcard : ∑ K ∈ Ks₂, K.card = 2 * W2 + nK2 := by
      have hper : ∀ K ∈ Ks₂, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
        rcases (ctx.hcomp K (hKs₂_mem K hK)).hodd with ⟨_, hm⟩; omega
      calc ∑ K ∈ Ks₂, K.card = ∑ K ∈ Ks₂, (2 * (K.card / 2) + 1) := Finset.sum_congr rfl hper
        _ = 2 * (∑ K ∈ Ks₂, K.card / 2) + Ks₂.card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    have hDnK2 : ctx.D * nK2 ≤ 2 * W2 := by
      calc ctx.D * nK2 = ∑ _ ∈ Ks₂, ctx.D := by simp [nK2, mul_comm]
        _ ≤ ∑ K ∈ Ks₂, 2 * (K.card / 2) := Finset.sum_le_sum (fun K hK => by
            have hb := ctx.hK_bounds (hKs₂_mem K hK); omega)
        _ = 2 * W2 := (Finset.mul_sum ..).symm
    have hB2 : B2 ≤ ((ctx.D - 1) / 3) * nK2 := by
      calc B2 = ∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K := rfl
        _ ≤ ∑ _ ∈ Ks₂, ((ctx.D - 1) / 3) := Finset.sum_le_sum (fun K hK => by
            have hb := (ctx.hK_bounds (hKs₂_mem K hK)).1; omega)
        _ = ((ctx.D - 1) / 3) * nK2 := by simp [nK2, mul_comm]
    have hB2_6 : ctx.D = 6 → B2 = 0 := fun hD6 => by
      dsimp only [B2]; rw [Finset.sum_eq_zero]; intro K hK
      have hb := (ctx.hK_bounds (hKs₂_mem K hK)).1
      have hp := (ctx.hcomp K (hKs₂_mem K hK)).hb_par; omega
    have hnB : nK2 + B2 ≤ W2 := by
      calc nK2 + B2 = ∑ K ∈ Ks₂, (1 + bdryDef ctx.G ctx.D K) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ K ∈ Ks₂, K.card / 2 := Finset.sum_le_sum (fun K hK => by
              have hb := ctx.hK_bounds (hKs₂_mem K hK); omega)
    have hBonus : 1 + nK2 ≤ ctx.Bonus := by
      have hsub : insert w.K_star Ks₂ ⊆ ctx.Ks.toFinset := by
        intro K hK; rcases Finset.mem_insert.mp hK with rfl | hK2
        · exact List.mem_toFinset.mpr w.hK
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK2).1).2
      have hnot : w.K_star ∉ Ks₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, List.toFinset_card_of_nodup ctx.hnd] at hc
      have := ctx.hBonus_ge; omega
    have hcapK2_le : capK2 ≤ W2 := Finset.sum_le_sum (fun K hK => by
      have hb := ctx.hK_bounds (hKs₂_mem K hK)
      rcases (ctx.hcomp K (hKs₂_mem K hK)).hodd with ⟨_, hm⟩
      exact Nat.div_le_of_le_mul (by
        have : 6 * (K.card / 2) ≤ (ctx.D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega); omega))
    have hcapK2_D : (ctx.D + 1) * capK2 ≤ 2 * W2 + nK2 + B2 := by
      calc (ctx.D + 1) * capK2
          = ∑ K ∈ Ks₂, (ctx.D + 1) * ((K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) := Finset.mul_sum ..
        _ ≤ ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) :=
            Finset.sum_le_sum (fun K _ => Nat.mul_div_le ..)
        _ = (∑ K ∈ Ks₂, K.card) + B2 := Finset.sum_add_distrib
        _ = 2 * W2 + nK2 + B2 := by rw [hsum_Kcard]
    have hUK2_all : 1000000 * UK2 ≤ 417649 * (2 * W2 + nK2) + 50421 * B2 := by
      calc 1000000 * UK2
          = ∑ K ∈ Ks₂.attach, 1000000 * (U_K2 K.1 K.2).card := Finset.mul_sum ..
        _ ≤ ∑ K ∈ Ks₂.attach, (417649 * K.1.card + 50421 * bdryDef ctx.G ctx.D K.1) :=
            Finset.sum_le_sum (fun K _ => hUK2_card K.1 K.2)
        _ = ∑ K ∈ Ks₂, (417649 * K.card + 50421 * bdryDef ctx.G ctx.D K) :=
            Finset.sum_attach Ks₂ (fun K => 417649 * K.card + 50421 * bdryDef ctx.G ctx.D K)
        _ = 417649 * (∑ K ∈ Ks₂, K.card) + 50421 * B2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 417649 * (2 * W2 + nK2) + 50421 * B2 := by rw [hsum_Kcard]
    have hUK2_5 : ctx.D = 5 → 61 * UK2 ≤ 10 * (4 * W2 + nK2 + 2 * (W2 - capK2)) := fun hD5eq => by
      have hper : ∀ K : {x // x ∈ Ks₂},
          61 * (U_K2 K.1 K.2).card ≤ 10 * (4 * (K.1.card / 2) + 1 +
            2 * (K.1.card / 2 - (K.1.card + bdryDef ctx.G ctx.D K.1) / 6)) := fun K => by
        have hb := ctx.hK_bounds (hKs₂_mem K.1 K.2)
        rcases (ctx.hcomp K.1 (hKs₂_mem K.1 K.2)).hodd with ⟨_, hm⟩
        have hcardK : K.1.card = 2 * (K.1.card / 2) + 1 := by omega
        have h1 := hUK2_card K.1 K.2; rw [hcardK] at h1
        have hres := fitBdry_K2_per_comp_D5 (by omega) (by omega) h1
        rwa [← hcardK] at hres
      have hsum1 := Finset.sum_le_sum (fun K (_ : K ∈ Ks₂.attach) => hper K)
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum1
      have hrhs : ∑ K ∈ Ks₂.attach, (4 * (K.1.card / 2) + 1 +
          2 * (K.1.card / 2 - (K.1.card + bdryDef ctx.G ctx.D K.1) / 6)) =
          4 * W2 + nK2 + 2 * (W2 - capK2) := by
        rw [Finset.sum_attach Ks₂ (fun K => 4 * (K.card / 2) + 1 +
          2 * (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6))]
        have hle_sub : ∀ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / 6 ≤ K.card / 2 := fun K hK => by
          have hb := ctx.hK_bounds (hKs₂_mem K hK)
          rcases (ctx.hcomp K (hKs₂_mem K hK)).hodd with ⟨_, hm⟩; omega
        have hsub_sum : ∑ K ∈ Ks₂, (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6) = W2 - capK2 := by
          have hadd : (∑ K ∈ Ks₂, (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6)) +
              ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / 6 = W2 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun K hK => Nat.sub_add_cancel (hle_sub K hK))
          have hcap5 : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / 6 = capK2 := by
            dsimp only [capK2]; rw [hD5eq]
          omega
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, smul_eq_mul, mul_one, hsub_sum]
        rfl
      rw [hrhs] at hsum1; exact hsum1
    have hdom_fail : s ≤ U_star.card + UK2 + ctx.X.card := by
      by_contra hlt; push Not at hlt
      let U_all : Finset (Fin ctx.N) := U_star ∪ (Ks₂.attach.biUnion (fun K => U_K2 K.1 K.2)) ∪ ctx.X
      have hUall_card : U_all.card ≤ s - 1 :=
        le_trans (le_trans (Finset.card_union_le ..) (Nat.add_le_add_right
          (le_trans (Finset.card_union_le ..) (Nat.add_le_add_left Finset.card_biUnion_le _)) _))
          (by clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega)
      let R := componentCoverEdges ctx.G w.Ks₁ U_all
      obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1) hUall_card
        (fun _ _ ⟨_, h⟩ => h)
      have hBig : 0 < (Finset.univ.filter (fun i : Fin b.length => ctx.D ≤ b[i])).card := by
        rw [← countGe_eq_card_filter_fin_mb b ctx.D]; clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hBig
      have hDi : ctx.D ≤ b[i] := (Finset.mem_filter.mp hi).2
      have hnoX : ¬ ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ U_all := fun ⟨j, hj⟩ =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hj).1)
      obtain ⟨K, hKm, _, hnotdom⟩ := blue_D_star_center_mem (Ks_R := w.Ks₁) (U_R := U_all) (R := R)
        (fun K hK _ _ hG hu hv => ⟨hG, Or.inl ⟨K, hK, hu, hv⟩⟩)
        (fun _ _ hG hU => ⟨hG, Or.inr hU⟩) cB i hDi hnoX
      rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotK1⟩
      by_cases hKe : K = w.K_star
      · subst hKe; apply hnotdom; intro x hx
        rcases hUstar_dom x hx with h1 | ⟨v, hv, hadj⟩
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        · exact Or.inr ⟨v, Finset.mem_union_left _ (Finset.mem_union_left _ hv), hadj⟩
      · have hK2 : K ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, hK_all⟩, hnotK1⟩
        apply hnotdom; intro x hx
        rcases hUK2_dom K hK2 x hx with h1 | ⟨v, hv, hadj⟩
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨K, hK2⟩, Finset.mem_attach .., h1⟩)))
        · exact Or.inr ⟨v, Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨K, hK2⟩, Finset.mem_attach .., hv⟩)), hadj⟩
    have hdD_cap : s ≤ U_star.card ∨
        W2 + ctx.X.card ≤ dD + (ctx.X.card - min ctx.X.card (s - 1 - U_star.card)) + capK2 := by
      by_cases hUge : s ≤ U_star.card
      · exact Or.inl hUge
      · right; push Not at hUge
        have hNpos : 0 < ctx.N := by
          have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
          clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
        set rX := min ctx.X.card (s - 1 - U_star.card)
        obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq (s := ctx.X) (n := rX) (min_le_left ..)
        let U_R := U_star ∪ X_R
        have hUR_card : U_R.card ≤ s - 1 := le_trans (Finset.card_union_le ..)
          (by clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega)
        let R := componentCoverEdges ctx.G w.Ks₁ U_R
        obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1) hUR_card
          (fun _ _ ⟨_, h⟩ => h)
        let BigB := Finset.univ.filter (fun i : Fin b.length => ctx.D ≤ b[i])
        let J_X := BigB.filter (fun i => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R)
        let J_K2 := fun K : Finset (Fin ctx.N) => BigB.filter (fun i => cB ⟨i, 0⟩ ∈ K)
        have hJX : J_X.card ≤ ctx.X.card - rX := by
          have h1 := card_stars_hitting_set_le_fb hNpos cB J_X (ctx.X \ X_R) (fun i hi => (Finset.mem_filter.mp hi).2)
          rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card] at h1; exact h1
        have hJK2 : ∀ K ∈ Ks₂, (J_K2 K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
          (Nat.le_div_iff_mul_le (by clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega)).mpr (by
            rw [mul_comm]
            exact card_D_stars_centered_in_K_le_mb sdiff_le cB (hKs₂_mem K hK) (J_K2 K)
              (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
              (fun i hi => (Finset.mem_filter.mp hi).2))
        have hBig_sub : BigB ⊆ J_X ∪ Ks₂.biUnion J_K2 := by
          intro i hi
          by_cases hhitX : ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hhitX⟩)
          · refine Finset.mem_union_right _ ?_
            have hnoX : ¬ ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ U_R := fun ⟨j, hj⟩ =>
              hhitX ⟨j, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
                fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ h)⟩⟩
            obtain ⟨K, hKm, h0K, hnotdom⟩ := blue_D_star_center_mem (Ks_R := w.Ks₁) (U_R := U_R) (R := R)
              (fun K hK _ _ hG hu hv => ⟨hG, Or.inl ⟨K, hK, hu, hv⟩⟩)
              (fun _ _ hG hU => ⟨hG, Or.inr hU⟩) cB i (Finset.mem_filter.mp hi).2 hnoX
            rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotK1⟩
            have hKe : K ≠ w.K_star := fun heq => by
              subst heq; apply hnotdom; intro x hx
              rcases hUstar_dom x hx with h1 | ⟨v, hv, hadj⟩
              · exact Or.inl (Finset.mem_union_left _ h1)
              · exact Or.inr ⟨v, Finset.mem_union_left _ hv, hadj⟩
            exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, hK_all⟩, hnotK1⟩,
              Finset.mem_filter.mpr ⟨hi, h0K⟩⟩
        have hBig_card : countGe b ctx.D ≤ (ctx.X.card - rX) + capK2 := by
          rw [countGe_eq_card_filter_fin_mb]
          calc BigB.card ≤ (J_X ∪ Ks₂.biUnion J_K2).card := Finset.card_le_card hBig_sub
            _ ≤ J_X.card + (Ks₂.biUnion J_K2).card := Finset.card_union_le ..
            _ ≤ J_X.card + ∑ K ∈ Ks₂, (J_K2 K).card := Nat.add_le_add_left Finset.card_biUnion_le _
            _ ≤ (ctx.X.card - rX) + capK2 := Nat.add_le_add hJX (Finset.sum_le_sum hJK2)
        dsimp only [dD, rX]; clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
    obtain ⟨Y_in, Y_H, hsplit, hYHz, hY_anti, hpack3⟩ :=
      fitBdry_deg2_pack_b_uncond_ab w hmem hX_s hs_le Z z hH₀_deg hhit_le_z
    change 3 * Y_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h ≤
      (∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K)) + (w.w_star + 1 + c + ctx.X.card + w.b_star) at hpack3
    let S_pos := (Finset.Icc (m + 1) (ctx.D - 1)).filter (fun h => 1 ≤ countGe b' h)
    have hSpos_ne : S_pos.Nonempty := ⟨m + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
    set M := S_pos.max' hSpos_ne
    have hM_mem : M ∈ S_pos := Finset.max'_mem S_pos hSpos_ne
    have hM_lo : m + 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).1
    have hM_hi : M ≤ ctx.D - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
    have hb'M_pos : 1 ≤ countGe b' M := (Finset.mem_filter.mp hM_mem).2
    have hb'_zero_gt : ∀ h ∈ Finset.Icc (M + 1) (ctx.D - 1), countGe b' h = 0 := fun h hh => by
      by_contra hne
      have hle := Finset.le_max' S_pos h (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩, by omega⟩)
      have := (Finset.mem_Icc.mp hh).1; omega
    have hMa_b_2M : ∀ h ∈ Finset.Icc 2 M, layerW ctx.F h + (W2 + ctx.X.card + c) ≤ ctx.Δ + countGe b h := fun h hh => by
      have hh_Icc : h ∈ Finset.Icc 2 (ctx.D - 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hM_hi⟩
      have h1 := hMa h hh_Icc
      have hpos_h : 1 ≤ countGe b' h := le_trans hb'M_pos (countGe_antitone_val b' (Finset.mem_Icc.mp hh).2)
      have hdrop : countGe b' h = countGe b h - (W2 + ctx.X.card) :=
        ns_countGe_drop_antitone hb_val.2.2 (W2 + ctx.X.card) h
      clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
    obtain ⟨B_hi, hBhi, hmax_M⟩ := fitBdry_maxcut_b'_M_sum_ab w hmem hs_pos hs_le hM_lo hM_hi z htau
    change ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤
      (M - m) * c + B_hi + ∑ h ∈ Finset.Icc (m + 1) M, z h at hmax_M
    have hUstar_w : 1000000 * U_star.card ≤ 417649 * (2 * w.w_star + 1) + 50421 * w.b_star := by
      rw [← hKcard]; exact hUstar_card
    by_cases hM_eq : M = ctx.D - 1
    · have hMa_b_all : ∀ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (W2 + ctx.X.card + c) ≤ ctx.Δ + countGe b h := fun h hh => by
        by_cases hD : h = ctx.D
        · subst hD; exact hMa_D
        · exact hMa_b_2M h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
            by have := (Finset.mem_Icc.mp hh).2; omega⟩)
      rw [hM_eq] at hmax_M
      set S_lo_in := ∑ h ∈ Finset.Icc 2 m, Y_in h
      set S_hi_in := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_in h
      set S_lo_H := ∑ h ∈ Finset.Icc 2 m, Y_H h
      set S_hi_H := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_H h
      set Z_lo := (∑ h ∈ Finset.Icc 2 m, z h) + z ctx.D
      set Z_hi := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), z h
      set SumY := ∑ h ∈ Finset.Icc 2 ctx.D, countGe b h
      have hsplit_2D : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 ctx.D, f h =
          (∑ h ∈ Finset.Icc 2 m, f h) + (∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), f h) + f ctx.D := by
        intro f
        have hu1 : Finset.Icc 2 ctx.D = Finset.Icc 2 m ∪ Finset.Icc (m + 1) ctx.D := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd1 : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) ctx.D) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hu2 : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hu1, Finset.sum_union hd1, hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
      have hZ_sum : Z_lo + Z_hi = ∑ h ∈ Finset.Icc 2 ctx.D, z h := by rw [hsplit_2D z]; dsimp only [Z_lo, Z_hi]; omega
      have hSumY_eq : SumY = (S_lo_in + S_hi_in + Y_in ctx.D) + (S_lo_H + S_hi_H + Y_H ctx.D) := by
        have h1 : SumY = (∑ h ∈ Finset.Icc 2 ctx.D, Y_in h) + ∑ h ∈ Finset.Icc 2 ctx.D, Y_H h := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit
        rw [h1, hsplit_2D Y_in, hsplit_2D Y_H]
      have hpack_w : (m + 1) * S_lo_in + (m - 1) * (S_hi_in + Y_in ctx.D) ≤
          (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) := by
        have hanti := antitone_pack_weight_le hD5 Y_in hY_anti
        have hm1D : ∑ h ∈ Finset.Icc (m + 1) ctx.D, Y_in h = S_hi_in + Y_in ctx.D := by
          have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
        rw [hm1D] at hanti
        have hK2_sum : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) = 2 * W2 + nK2 + B2 := by
          rw [Finset.sum_add_distrib, hsum_Kcard]
        rw [hK2_sum] at hpack3
        exact le_trans hanti (Nat.mul_le_mul_left _ (by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega))
      have hShi_b : S_hi_in + S_hi_H ≤ (ctx.D - 1 - m) * (W2 + ctx.X.card) +
          ((ctx.D - 1 - m) * c + B_hi + Z_hi) := by
        have h1 : S_hi_in + S_hi_H = ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b h := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun h hh => (hsplit h (Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩)).symm)
        have h2 : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b h ≤
            (ctx.D - 1 - m) * (W2 + ctx.X.card) + ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b' h := by
          have hper : ∀ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b h ≤ (W2 + ctx.X.card) + countGe b' h := fun h _ => by
            have := ns_countGe_drop_antitone hb_val.2.2 (W2 + ctx.X.card) h
            change countGe b' h = countGe b h - (W2 + ctx.X.card) at this
            clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
          have hs := Finset.sum_le_sum hper
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : ctx.D - 1 + 1 - (m + 1) = ctx.D - 1 - m := by omega
          rw [hcard] at hs; exact hs
        rw [h1]; exact le_trans h2 (Nat.add_le_add_left hmax_M _)
      have hSlo_H_le : S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h :=
        Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      have hShi_H_le : S_hi_H ≤ Z_hi :=
        Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      have hYHD_le : Y_H ctx.D ≤ z ctx.D := hYHz ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hyD_split : Y_in ctx.D + Y_H ctx.D = W2 + ctx.X.card - dD := by
        have := (hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm
        dsimp only [dD]; clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
      have hSumY_bound : (m + 1) * SumY ≤
          (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) +
          2 * (ctx.D - m) * (W2 + ctx.X.card) +
          2 * ((ctx.D - 1 - m) * c + B_hi) - 2 * dD +
          (m + 1) * (Z_lo + Z_hi) := by
        have hstep1 : (m + 1) * (S_lo_in + S_hi_in + Y_in ctx.D) =
            ((m + 1) * S_lo_in + (m - 1) * (S_hi_in + Y_in ctx.D)) + 2 * S_hi_in + 2 * Y_in ctx.D := by
          zify [show 1 ≤ m by omega]; ring
        have hstep2 : 2 * S_hi_in + (m + 1) * S_hi_H ≤
            2 * ((ctx.D - 1 - m) * (W2 + ctx.X.card)) + 2 * ((ctx.D - 1 - m) * c + B_hi) + (m + 1) * Z_hi := by
          have hA : 2 * S_hi_in + (m + 1) * S_hi_H = 2 * (S_hi_in + S_hi_H) + (m - 1) * S_hi_H := by
            zify [show 1 ≤ m by omega]; ring
          have hB := Nat.mul_le_mul_left 2 hShi_b
          have hC : (m - 1) * S_hi_H ≤ (m - 1) * Z_hi := Nat.mul_le_mul_left _ hShi_H_le
          have hD : 2 * Z_hi + (m - 1) * Z_hi = (m + 1) * Z_hi := by zify [show 1 ≤ m by omega]; ring
          linarith
        have hstep3 : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D ≤
            2 * (W2 + ctx.X.card) - 2 * dD + (m + 1) * z ctx.D := by
          have hA : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D = 2 * (Y_in ctx.D + Y_H ctx.D) + (m - 1) * Y_H ctx.D := by
            zify [show 1 ≤ m by omega]; ring
          have hB : (m - 1) * Y_H ctx.D ≤ (m + 1) * z ctx.D :=
            le_trans (Nat.mul_le_mul_left _ hYHD_le) (Nat.mul_le_mul_right _ (by omega))
          clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
        have hstep4 : (m + 1) * S_lo_H ≤ (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) :=
          Nat.mul_le_mul_left _ hSlo_H_le
        have hDm : 2 * ((ctx.D - 1 - m) * (W2 + ctx.X.card)) + 2 * (W2 + ctx.X.card) =
            2 * (ctx.D - m) * (W2 + ctx.X.card) := by
          zify [show m ≤ ctx.D - 1 by omega, show 1 ≤ ctx.D by omega, show m ≤ ctx.D by omega]; ring
        have hZlo : (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) + (m + 1) * z ctx.D + (m + 1) * Z_hi =
            (m + 1) * (Z_lo + Z_hi) := by dsimp only [Z_lo]; ring
        have hdist : (m + 1) * SumY = (m + 1) * (S_lo_in + S_hi_in + Y_in ctx.D) +
            (m + 1) * S_lo_H + (m + 1) * S_hi_H + (m + 1) * Y_H ctx.D := by rw [hSumY_eq]; ring
        clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
      have harith := fitBdry_k0_bothFit_yD_zero_arith hD5 (by omega) hKb.1 hDb_par (by omega)
        hs_pos hs_le hDnK2 hB2 hB2_6 hnB hBonus hUstar_w hUK2_5 (fun _ => hUK2_all)
        hcapK2_le hcapK2_D hdom_fail
        (by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega : dD ≤ W2 + ctx.X.card)
        hdD_cap hSumY_bound hBhi
      clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card hSumY_bound hpack_w hShi_b
      have hsum_2D : ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (ctx.D - 1) * (W2 + ctx.X.card + c) ≤
          (ctx.D - 1) * ctx.Δ + SumY := by
        have h1 := Finset.sum_le_sum hMa_b_all
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h1
        have hcard : ctx.D + 1 - 2 = ctx.D - 1 := by omega
        rw [hcard, ← Nat.mul_add, ← Nat.mul_add] at h1; exact h1
      have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
          layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
        have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hu, Finset.sum_insert (by simp)]
      have hDmul : ctx.Δ + (ctx.D - 1) * ctx.Δ = ctx.D * ctx.Δ := by
        calc ctx.Δ + (ctx.D - 1) * ctx.Δ = (1 + (ctx.D - 1)) * ctx.Δ := by ring
          _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
      have hneed := ctx.hneed
      have he_tot := ctx.he_tot
      change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
      change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
      dsimp only [CaseIICtx.Bonus] at hBonus harith
      dsimp only [TrappedWitness.b_star, c] at harith hsum_2D
      omega
    · have hM_le_D2 : M ≤ ctx.D - 2 := by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
      have hdisj := fitBdry_k0_bothFit_yD_zero_M_or_U_arith hD5 (by omega) hKb.1 hDb_par (by omega)
        hs_pos hs_le hM_lo hM_le_D2 hDnK2 hB2 hB2_6 hnB hBonus hUstar_w hUK2_all
        hcapK2_le hcapK2_D hdom_fail
        (by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega : dD ≤ W2 + ctx.X.card)
        hdD_cap hBhi
      clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card
      have hhi_zero_W : ∑ h ∈ Finset.Icc (M + 1) (ctx.D - 1), layerW ctx.F h + (ctx.D - 1 - M) * c ≤
          (ctx.D - 1 - M) * ctx.Δ := by
        have hper : ∀ h ∈ Finset.Icc (M + 1) (ctx.D - 1), layerW ctx.F h + c ≤ ctx.Δ := fun h hh => by
          have h1 := hMa h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
          rw [hb'_zero_gt h hh] at h1; omega
        have hs := Finset.sum_le_sum hper
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
        have hcard : ctx.D - 1 + 1 - (M + 1) = ctx.D - 1 - M := by omega
        rw [hcard] at hs; exact hs
      have hsplit_2D_M : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 ctx.D, f h =
          (∑ h ∈ Finset.Icc 2 M, f h) + (∑ h ∈ Finset.Icc (M + 1) (ctx.D - 1), f h) + f ctx.D := by
        intro f
        have hu1 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hu2 : Finset.Icc 2 (ctx.D - 1) = Finset.Icc 2 M ∪ Finset.Icc (M + 1) (ctx.D - 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd2 : Disjoint (Finset.Icc 2 M) (Finset.Icc (M + 1) (ctx.D - 1)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hu1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hu2, Finset.sum_union hd2]; omega
      have hsplit_2M : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 M, f h =
          (∑ h ∈ Finset.Icc 2 m, f h) + ∑ h ∈ Finset.Icc (m + 1) M, f h := by
        intro f
        have hu : Finset.Icc 2 M = Finset.Icc 2 m ∪ Finset.Icc (m + 1) M := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) M) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hu, Finset.sum_union hd]
      rcases hdisj with h_oku | h_okb
      · have hlo_b' : ∑ h ∈ Finset.Icc 2 m, countGe b' h ≤
            2 * (m - 1) * c + ∑ h ∈ Finset.Icc 2 m, z h := by
          have hper : ∀ h ∈ Finset.Icc 2 m, countGe b' h ≤ 2 * c + z h := fun h hh => by
            have h1 := fitBdry_U_bound_b'_ab w hmem hs_pos hfitA (Finset.mem_Icc.mp hh).1
            have h2 := htau h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            change countGe b' h ≤ (2 * c - excessSum a') + tauAB ctx.H 0 (h - 1) at h1; omega
          have hs := Finset.sum_le_sum hper
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : m + 1 - 2 = m - 1 := by omega
          rw [hcard] at hs; linarith
        have hmid_U : ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤
            2 * (M - m) * c + ∑ h ∈ Finset.Icc (m + 1) M, z h := by
          have hper : ∀ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤ 2 * c + z h := fun h hh => by
            have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
            have h1 := fitBdry_U_bound_b'_ab w hmem hs_pos hfitA hh2
            have h2 := htau h (Finset.mem_Icc.mpr ⟨hh2, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            change countGe b' h ≤ (2 * c - excessSum a') + tauAB ctx.H 0 (h - 1) at h1; omega
          have hs := Finset.sum_le_sum hper
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - (m + 1) = M - m := by omega
          rw [hcard] at hs; linarith
        have hmid_min : ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤
            min (2 * (M - m) * c) ((M - m) * c + B_hi) + ∑ h ∈ Finset.Icc (m + 1) M, z h := by
          by_cases hle : 2 * (M - m) * c ≤ (M - m) * c + B_hi
          · rw [Nat.min_eq_left hle]; exact hmid_U
          · rw [Nat.min_eq_right (by omega)]; exact hmax_M
        have hsum_2M_W : ∑ h ∈ Finset.Icc 2 M, layerW ctx.F h + (M - 1) * c ≤
            (M - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 M, countGe b' h := by
          have hs := Finset.sum_le_sum (fun h hh => hMa h (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hM_hi⟩))
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - 2 = M - 1 := by omega
          rw [hcard] at hs; exact hs
        have h2M_b' := hsplit_2M (countGe b')
        have h2M_z : (∑ h ∈ Finset.Icc 2 m, z h) + ∑ h ∈ Finset.Icc (m + 1) M, z h ≤
            ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
          rw [← hsplit_2M z]
          exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
        have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
            layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
          have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp)]
        have h2D_W := hsplit_2D_M (layerW ctx.F)
        have hDmul : ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
          calc ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ
              = (1 + (M - 1) + (ctx.D - 1 - M) + 1) * ctx.Δ := by ring
            _ = ctx.D * ctx.Δ := by congr 1; omega
        have hc_add : (M - 1) * c + (ctx.D - 1 - M) * c + c = (ctx.D - 1) * c := by
          calc (M - 1) * c + (ctx.D - 1 - M) * c + c = ((M - 1) + (ctx.D - 1 - M) + 1) * c := by ring
            _ = (ctx.D - 1) * c := by congr 1; omega
        have hneed := ctx.hneed
        have he_tot := ctx.he_tot
        change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
        change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
        dsimp only [CaseIICtx.Bonus] at hBonus
        change 2 * (m - 1) * c + min (2 * (M - m) * c) ((M - m) * c + B_hi) ≤
          (ctx.D - 1) * c + dD + ctx.Bonus at h_oku
        dsimp only [CaseIICtx.Bonus] at h_oku
        omega
      · set S_lo_in := ∑ h ∈ Finset.Icc 2 m, Y_in h
        set S_mid_in := ∑ h ∈ Finset.Icc (m + 1) M, Y_in h
        set S_lo_H := ∑ h ∈ Finset.Icc 2 m, Y_H h
        set S_mid_H := ∑ h ∈ Finset.Icc (m + 1) M, Y_H h
        set Z_lo := (∑ h ∈ Finset.Icc 2 m, z h) + z ctx.D
        set Z_mid := ∑ h ∈ Finset.Icc (m + 1) M, z h
        set SumY_M := (∑ h ∈ Finset.Icc 2 M, countGe b h) + countGe b ctx.D
        have hSumYM_eq : SumY_M = (S_lo_in + S_mid_in + Y_in ctx.D) + (S_lo_H + S_mid_H + Y_H ctx.D) := by
          have h1 : ∑ h ∈ Finset.Icc 2 M, countGe b h =
              (∑ h ∈ Finset.Icc 2 M, Y_in h) + ∑ h ∈ Finset.Icc 2 M, Y_H h := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun h hh => hsplit h (Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
          have h2 := hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          rw [hsplit_2M Y_in, hsplit_2M Y_H] at h1
          dsimp only [SumY_M]; omega
        have hpack_w : (m + 1) * S_lo_in + (m - 1) * (S_mid_in + Y_in ctx.D) ≤
            (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) := by
          have hanti := antitone_pack_weight_le hD5 Y_in hY_anti
          have hsub_mid : S_mid_in + Y_in ctx.D ≤ ∑ h ∈ Finset.Icc (m + 1) ctx.D, Y_in h := by
            have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            have hle1 : S_mid_in ≤ ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_in h :=
              Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hM_hi)
            omega
          have hK2_sum : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) = 2 * W2 + nK2 + B2 := by
            rw [Finset.sum_add_distrib, hsum_Kcard]
          rw [hK2_sum] at hpack3
          exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsub_mid) _)
            (le_trans hanti (Nat.mul_le_mul_left _ (by omega)))
        have hSmid_b : S_mid_in + S_mid_H ≤ (M - m) * (W2 + ctx.X.card) + ((M - m) * c + B_hi + Z_mid) := by
          have h1 : S_mid_in + S_mid_H = ∑ h ∈ Finset.Icc (m + 1) M, countGe b h := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun h hh => (hsplit h (Finset.mem_Icc.mpr
              ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩)).symm)
          have h2 : ∑ h ∈ Finset.Icc (m + 1) M, countGe b h ≤
              (M - m) * (W2 + ctx.X.card) + ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h := by
            have hper : ∀ h ∈ Finset.Icc (m + 1) M, countGe b h ≤ (W2 + ctx.X.card) + countGe b' h := fun h _ => by
              have := ns_countGe_drop_antitone hb_val.2.2 (W2 + ctx.X.card) h
              change countGe b' h = countGe b h - (W2 + ctx.X.card) at this; omega
            have hs := Finset.sum_le_sum hper
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
            have hcard : M + 1 - (m + 1) = M - m := by omega
            rw [hcard] at hs; exact hs
          rw [h1]; exact le_trans h2 (Nat.add_le_add_left hmax_M _)
        have hSlo_H_le : S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h :=
          Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        have hSmid_H_le : S_mid_H ≤ Z_mid :=
          Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        have hYHD_le : Y_H ctx.D ≤ z ctx.D := hYHz ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have hyD_split : Y_in ctx.D + Y_H ctx.D = W2 + ctx.X.card - dD := by
          have := (hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm; dsimp only [dD]; omega
        have hSumYM_bound : (m + 1) * SumY_M + 2 * dD ≤
            (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) +
            2 * (M - m + 1) * (W2 + ctx.X.card) +
            2 * ((M - m) * c + B_hi) +
            (m + 1) * (Z_lo + Z_mid) := by
          have hstep1 : (m + 1) * (S_lo_in + S_mid_in + Y_in ctx.D) =
              ((m + 1) * S_lo_in + (m - 1) * (S_mid_in + Y_in ctx.D)) + 2 * S_mid_in + 2 * Y_in ctx.D := by
            zify [show 1 ≤ m by omega]; ring
          have hstep2 : 2 * S_mid_in + (m + 1) * S_mid_H ≤
              2 * ((M - m) * (W2 + ctx.X.card)) + 2 * ((M - m) * c + B_hi) + (m + 1) * Z_mid := by
            have hA : 2 * S_mid_in + (m + 1) * S_mid_H = 2 * (S_mid_in + S_mid_H) + (m - 1) * S_mid_H := by
              zify [show 1 ≤ m by omega]; ring
            have hB := Nat.mul_le_mul_left 2 hSmid_b
            have hC : (m - 1) * S_mid_H ≤ (m - 1) * Z_mid := Nat.mul_le_mul_left _ hSmid_H_le
            have hD : 2 * Z_mid + (m - 1) * Z_mid = (m + 1) * Z_mid := by zify [show 1 ≤ m by omega]; ring
            linarith
          have hstep3 : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D + 2 * dD ≤
              2 * (W2 + ctx.X.card) + (m + 1) * z ctx.D := by
            have hA : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D = 2 * (Y_in ctx.D + Y_H ctx.D) + (m - 1) * Y_H ctx.D := by
              zify [show 1 ≤ m by omega]; ring
            have hB : (m - 1) * Y_H ctx.D ≤ (m + 1) * z ctx.D :=
              le_trans (Nat.mul_le_mul_left _ hYHD_le) (Nat.mul_le_mul_right _ (by omega))
            omega
          have hstep4 : (m + 1) * S_lo_H ≤ (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) :=
            Nat.mul_le_mul_left _ hSlo_H_le
          have hMm : 2 * ((M - m) * (W2 + ctx.X.card)) + 2 * (W2 + ctx.X.card) =
              2 * (M - m + 1) * (W2 + ctx.X.card) := by
            zify [show m ≤ M by omega]; ring
          have hZlo : (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) + (m + 1) * z ctx.D + (m + 1) * Z_mid =
              (m + 1) * (Z_lo + Z_mid) := by dsimp only [Z_lo]; ring
          have hdist : (m + 1) * SumY_M = (m + 1) * (S_lo_in + S_mid_in + Y_in ctx.D) +
              (m + 1) * S_lo_H + (m + 1) * S_mid_H + (m + 1) * Y_H ctx.D := by rw [hSumYM_eq]; ring
          omega
        have hSumYM_div : SumY_M ≤ M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid := by
          change (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) +
              2 * (M - m + 1) * (W2 + ctx.X.card) + 2 * ((M - m) * c + B_hi) ≤
              (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus) + 2 * dD + m at h_okb
          have hmul : (m + 1) * SumY_M ≤
              (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) + m := by
            have hr : (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus) + (m + 1) * (Z_lo + Z_mid) =
                (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) := by ring
            linarith
          have hdiv : SumY_M ≤
              ((m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) + m) / (m + 1) :=
            (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hmul)
          rw [Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero] at hdiv
          exact hdiv
        have hZ_le : Z_lo + Z_mid ≤ ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
          rw [hsplit_2D_M z, hsplit_2M z]; dsimp only [Z_lo, Z_mid]; omega
        have hsum_2M_W : ∑ h ∈ Finset.Icc 2 M, layerW ctx.F h + (M - 1) * (W2 + ctx.X.card + c) ≤
            (M - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 M, countGe b h := by
          have hs := Finset.sum_le_sum hMa_b_2M
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - 2 = M - 1 := by omega
          rw [hcard] at hs; linarith
        have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
            layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
          have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp)]
        have h2D_W := hsplit_2D_M (layerW ctx.F)
        have hDmul : ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
          calc ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ
              = (1 + (M - 1) + (ctx.D - 1 - M) + 1) * ctx.Δ := by ring
            _ = ctx.D * ctx.Δ := by congr 1; omega
        have hWc_add : (M - 1) * (W2 + ctx.X.card + c) + (ctx.D - 1 - M) * c + (W2 + ctx.X.card + c) =
            M * (W2 + ctx.X.card) + (ctx.D - 1) * c := by
          have h1 : (M - 1) * (W2 + ctx.X.card + c) + (W2 + ctx.X.card + c) = M * (W2 + ctx.X.card) + M * c := by
            calc (M - 1) * (W2 + ctx.X.card + c) + (W2 + ctx.X.card + c)
                = ((M - 1) + 1) * (W2 + ctx.X.card + c) := by ring
              _ = M * (W2 + ctx.X.card + c) := by rw [Nat.sub_add_cancel (by omega)]
              _ = M * (W2 + ctx.X.card) + M * c := by ring
          have h2 : M * c + (ctx.D - 1 - M) * c = (ctx.D - 1) * c := by
            calc M * c + (ctx.D - 1 - M) * c = (M + (ctx.D - 1 - M)) * c := by ring
              _ = (ctx.D - 1) * c := by rw [Nat.add_sub_of_le (by omega)]
          omega
        have hneed := ctx.hneed
        have he_tot := ctx.he_tot
        change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
        change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
        dsimp only [SumY_M, CaseIICtx.Bonus] at hSumYM_div hBonus
        omega

/-- **Piece 1 (`Ma = D - 1`, `y_D = 0, 1 ≤ countGe w.b D`)**: closes `ctx.Goal` for `k = 0, bothFit`
whenever `countGe w.b' ctx.D = 0`, `1 ≤ countGe w.b ctx.D`, and for every `h ∈ Icc 2 D`
`layerW ctx.F h + (w.W₂ + ctx.X.card + c) ≤ ctx.Δ + countGe w.b h`. -/
theorem fitBdry_k0_bothFit_Ma_yD_zero {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hMa_b : ∀ h ∈ Finset.Icc 2 ctx.D,
      layerW ctx.F h + (w.W₂ + ctx.X.card + (w.w_star + 1 - w.a'.length)) ≤ ctx.Δ + countGe w.b h)
    (hyD0 : countGe w.b' ctx.D = 0) (hybD1 : 1 ≤ countGe w.b ctx.D) :
    ctx.Goal := by
  have length_bound : ctx.X.card + 1 ≤ w.a'.length :=
    (Nat.le_of_lt w.hxu_lo).trans (show countGe w.a' w.u ≤ w.a'.length from List.length_filter_le ..)
  have hD := ctx.hD5
  refine fitBdry_k0_bothFit_Ma_yD_zero_ab w w.hmem length_bound hfitA ?_
    (hMa_b ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hyD0 hybD1
  intro h hh
  have ⟨lo, hi⟩ := Finset.mem_Icc.mp hh
  have raw := hMa_b h (Finset.mem_Icc.mpr ⟨lo, by omega⟩)
  change layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe (w.b.drop (w.W₂ + ctx.X.card)) h
  rw [ns_countGe_drop_antitone w.hb.2.2]
  omega

set_option maxHeartbeats 1200000 in
/-- Complete closure of `fitBdry_k0_bothFit_Ma_rem_close`! -/
theorem fitBdry_k0_bothFit_Ma_rem_close_pub (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hWD1 : 1 ≤ layerW ctx.F ctx.D) (hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ)
    (hMa : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h)
    (hnot_yD_pos : ¬ (1 ≤ countGe w.b' ctx.D ∧
      layerW ctx.F ctx.D + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' ctx.D)) :
    ctx.Goal := by
  have hk0 : ctx.k = 0 := htop.hk0
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hsumΔ := w.hsumΔ
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have ht_le : w.b'.length ≤ w.w_star := by omega
  by_cases hWD_out : layerW ctx.F ctx.D + w.w_star ≤ ctx.Δ
  · exact fitBdry_k0_bothFit_lp_close w hk0 hfitA hfitB (Or.inl hWD_out)
  · obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
    dsimp only at ha₀_eq hb₀_eq
    have hc₀0 : c₀ = 0 := by omega
    subst hc₀0
    have ha_eq : w.a = ctx.n.drop x₀ := by
      rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
    have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
      rw [hb₀_eq, hk0, Nat.sub_zero]
      exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
    obtain ⟨x₁, hx₁S, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
      layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS (by omega : 1 ≤ ctx.D) hWD1
    have hx₀d := ctx.hS x₀ hx₀S
    have hx₁d := ctx.hS x₁ hx₁S
    have hcancel := fitBdry_k0_shift_cancel hx₀d hx₁d hAn hBm
    have ha'U : countGe w.a' U = countGe ctx.n U - x₀ - w.W₁ := by
      dsimp only [TrappedWitness.a']
      rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]; omega
    have hb'V : countGe w.b' V = countGe ctx.m V - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := by
      dsimp only [TrappedWitness.b']
      rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) V]
      omega
    change layerW ctx.F ctx.D = countGe ctx.n U + countGe ctx.m V - ctx.d - 1 at hEq
    -- Branch on `(U, V)` at `h = ctx.D`: `2 ≤ U ∧ 2 ≤ V`, `V = 1, U = D`, or `U = 1, V = D`:
    by_cases hUV_mid : 2 ≤ U ∧ 2 ≤ V
    · -- `2 ≤ U ∧ 2 ≤ V`: `fitBdry_k0_bothFit_on_subset` closes directly!
      have hWD_UV : layerW ctx.F ctx.D + w.w_star + 1 ≤
          ctx.Δ + countGe w.a' U + countGe w.b' V := by
        dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hWD_out hKcard ⊢
        omega
      let J_low := (Finset.Icc 1 (ctx.D - 1)).filter (fun h =>
        ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
          1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
          layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0)
      let J := insert ctx.D J_low
      have hJ_sub : J ⊆ Finset.Icc 1 ctx.D := fun h hh => by
        rcases Finset.mem_insert.mp hh with rfl | hlow
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hlow).1
          exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
      have hJ_spec : ∀ h ∈ J, ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
          1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
          layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 ∧
          (h = ctx.D → 2 ≤ u0 ∧ 2 ≤ v0) := fun h hh => by
        by_cases hD : h = ctx.D
        · subst hD; exact ⟨U, V, hU1, hV1, by omega, by omega, hWD_UV, fun _ => hUV_mid⟩
        · obtain ⟨u0, v0, h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.mp ((Finset.mem_insert.mp hh).resolve_left hD)).2
          exact ⟨u0, v0, h1, h2, h3, h4, h5, fun heq => absurd heq hD⟩
      have hcore := fitBdry_k0_bothFit_on_subset w hfitA hfitB J hJ_sub hJ_spec
      have hout : ∀ h ∈ Finset.Icc 1 ctx.D \ J, layerW ctx.F h + w.w_star ≤ ctx.Δ := fun h hh => by
        rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotJ⟩
        have hneD : h ≠ ctx.D := fun heq => hnotJ (heq ▸ Finset.mem_insert_self ..)
        have hh_low : h ∈ Finset.Icc 1 (ctx.D - 1) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, by have := (Finset.mem_Icc.mp hhI).2; omega⟩
        have hnot_low : h ∉ J_low := fun hm => hnotJ (Finset.mem_insert_of_mem hm)
        by_cases hpos : 1 ≤ layerW ctx.F h
        · obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hh_low).1 hpos
          by_cases hsum0 : countGe w.a' u0 + countGe w.b' v0 = 0
          · omega
          · exact False.elim (hnot_low (Finset.mem_filter.mpr ⟨hh_low, u0, v0, hu1, hv1, huv, by omega, by omega⟩))
        · omega
      have hsum_out : (∑ h ∈ Finset.Icc 1 ctx.D \ J, layerW ctx.F h) +
          (Finset.Icc 1 ctx.D \ J).card * w.w_star ≤
          (Finset.Icc 1 ctx.D \ J).card * ctx.Δ := by
        have h1 := Finset.sum_le_sum hout
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1; exact h1
      have hsplit := Finset.sum_sdiff (f := fun h => layerW ctx.F h) hJ_sub
      have hcard := Finset.card_sdiff_add_card_eq_card hJ_sub
      rw [Nat.card_Icc] at hcard
      have hcard' : (Finset.Icc 1 ctx.D \ J).card + J.card = ctx.D := by omega
      have hΔ_eq : (Finset.Icc 1 ctx.D \ J).card * ctx.Δ + J.card * ctx.Δ = ctx.D * ctx.Δ := by
        rw [← Nat.add_mul, hcard']
      have hw_eq : (Finset.Icc 1 ctx.D \ J).card * w.w_star + J.card * w.w_star = ctx.D * w.w_star := by
        rw [← Nat.add_mul, hcard']
      have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
        by_cases hle2 : J.card ≤ 2
        · rw [if_pos hle2] at hcore
          have : 4 * w.w_star ≤ ctx.D * w.w_star := Nat.mul_le_mul_right _ (by omega)
          omega
        · rw [if_neg hle2] at hcore; omega
      have hneed := ctx.hneed
      have he_tot := ctx.he_tot
      change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
      change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
      omega
    · by_cases hV_eq1 : V = 1
      · -- `V = 1, U = ctx.D`: either `¬ hMb` -> `lp_close`, or `hMb` -> `Mb` (`V = 1, U = D`) tree!
        have hU_eqD : U = ctx.D := by omega
        subst hV_eq1; subst hU_eqD
        rw [ns_countGe_one_eq_length w.hb'] at hb'V
        by_cases hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
            layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h
        · exact fitBdry_k0_bothFit_Mb_top_source ctx htop w hfitA hfitB hWD_le hx₁S hU1 hV1
            hUV hAn hBm hEq (by omega) hMb
        · refine fitBdry_k0_bothFit_lp_close w hk0 hfitA hfitB
            (Or.inr (Or.inr (Or.inr ⟨hMb, ctx.D, 1, by omega, le_rfl, by omega, ?_⟩)))
          rw [ns_countGe_one_eq_length w.hb']
          dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hWD_out hKcard ⊢
          omega
      · -- `U = 1, V = ctx.D`: main `Ma` top-layer closure!
        have hU_eq1 : U = 1 := by omega
        have hV_eqD : V = ctx.D := by omega
        subst hU_eq1; subst hV_eqD
        rw [ns_countGe_one_eq_length w.ha'] at ha'U
        by_cases hyD_pos : 1 ≤ countGe w.b' ctx.D
        · exfalso
          apply hnot_yD_pos
          refine ⟨hyD_pos, ?_⟩
          dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hKcard hs_le ⊢
          omega
        · have hyD0 : countGe w.b' ctx.D = 0 := by omega
          set a₁ := ctx.n.drop x₁
          set b₁ := ctx.m.drop (ctx.d - x₁)
          have ha₁_ne : a₁ ≠ [] := by
            intro hnil; have hlen : a₁.length = 0 := by rw [hnil]; simp
            have hcg : countGe ctx.n 1 ≤ ctx.n.length := by rw [ns_countGe_one_eq_length ctx.hn]
            rw [List.length_drop] at hlen; omega
          have hb₁_ne : b₁ ≠ [] := by
            intro hnil; have hlen : b₁.length = 0 := by rw [hnil]; simp
            have hcg : countGe ctx.m ctx.D ≤ ctx.m.length := by
              rw [← ns_countGe_one_eq_length ctx.hm]; exact countGe_antitone_val ctx.m (by omega)
            rw [List.length_drop] at hlen; omega
          have hmem₁ : (a₁, b₁) ∈ ctx.F := by
            rw [CaseIICtx.F, mem_shiftFam_iff]
            refine ⟨⟨ha₁_ne, hb₁_ne⟩, x₁, hx₁S, 0, Nat.zero_le _, ?_, ?_⟩
            · exact (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm
            · rw [hk0, Nat.sub_zero]
              exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
          have ha₁_val : IsValidSeq a₁ := (ctx.hF_val (a₁, b₁) hmem₁).1
          have hb₁_val : IsValidSeq b₁ := (ctx.hF_val (a₁, b₁) hmem₁).2
          have ha₁_len : a₁.length = countGe ctx.n 1 - x₁ := by
            rw [List.length_drop, ns_countGe_one_eq_length ctx.hn]
          have hb₁_cgD : countGe b₁ ctx.D = countGe ctx.m ctx.D - (ctx.d - x₁) :=
            ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₁) ctx.D
          have hWD_ab1 : layerW ctx.F ctx.D = a₁.length + countGe b₁ ctx.D - 1 := by omega
          by_cases ha₁_small : a₁.length ≤ w.W₁
          · have hcap := fitBdry_k0_bothFit_WD_small_cap w hmem₁ ha₁_val hb₁_val ha₁_small
            exact fitBdry_k0_bothFit_Ma_WD_small w hfitA hMa hyD0 (by omega)
          · by_cases ha₁_smallX : a₁.length ≤ w.W₁ + ctx.X.card
            · have hcap := fitBdry_k0_bothFit_Ma_WD_small_cap_X w hmem₁ (by omega) ha₁_smallX
              exact fitBdry_k0_bothFit_Ma_WD_small w hfitA hMa hyD0 (by omega)
            · have hwa_len : w.a.length = countGe ctx.n 1 - x₀ := by
                rw [ha_eq, List.length_drop, ns_countGe_one_eq_length ctx.hn]
              have hwb_cgD : countGe w.b ctx.D = countGe ctx.m ctx.D - (ctx.d - x₀) := by
                rw [hb_eq]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀) ctx.D
              have hwa'_len : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
              have hwb'_len : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
              by_cases hybD1 : 1 ≤ countGe w.b ctx.D
              · by_cases hwa_smallX : w.a.length ≤ w.W₁ + ctx.X.card
                · have hWD_w : layerW ctx.F ctx.D = w.a.length + countGe w.b ctx.D - 1 := by omega
                  have hcap := fitBdry_k0_bothFit_Ma_WD_small_cap_X w w.hmem (by omega) hwa_smallX
                  exact fitBdry_k0_bothFit_Ma_WD_small w hfitA hMa hyD0 (by omega)
                · have hX_s_w : ctx.X.card + 1 ≤ w.a'.length := by omega
                  have hMa_D_w : layerW ctx.F ctx.D +
                      (w.W₂ + ctx.X.card + (w.w_star + 1 - w.a'.length)) ≤ ctx.Δ + countGe w.b ctx.D := by
                    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hwa'_len hKcard hs_le ⊢
                    omega
                  exact fitBdry_k0_bothFit_Ma_yD_zero_ab w w.hmem hX_s_w hfitA hMa hMa_D_w hyD0 hybD1
              · -- `countGe w.b ctx.D = 0`, `w.W₁ + ctx.X.card < a₁.length`, `1 ≤ countGe b₁ ctx.D`:
                have hx₀_lt_x₁ : x₀ < x₁ := by omega
                set δ := x₁ - x₀
                set a₁' := a₁.drop w.W₁
                set b₁' := b₁.drop (w.W₂ + ctx.X.card)
                have hwa_pos : 1 ≤ w.a.length := isValidSeq_length_pos w.ha
                have hwb_pos : 1 ≤ w.b.length := isValidSeq_length_pos w.hb
                have hwb_len : w.b.length = ctx.m.length - (ctx.d - x₀) := by rw [hb_eq, List.length_drop]
                have hb₁_len : b₁.length = ctx.m.length - (ctx.d - x₁) := List.length_drop ..
                have ha₁'_len : a₁'.length = a₁.length - w.W₁ := List.length_drop ..
                have hb₁'_len : b₁'.length = b₁.length - (w.W₂ + ctx.X.card) := List.length_drop ..
                have hX_s1 : ctx.X.card + 1 ≤ a₁'.length := by omega
                have ha₁'_pos : 1 ≤ a₁'.length := by omega
                have hb₁'_pos : 1 ≤ b₁'.length := by omega
                have ha₁'_val : IsValidSeq a₁' := isValidSeq_drop ha₁_val w.W₁ (by omega)
                have hb₁'_val : IsValidSeq b₁' := isValidSeq_drop hb₁_val (w.W₂ + ctx.X.card) (by omega)
                have hst_w : w.w_star + 2 ≤ w.a'.length + w.b'.length := by
                  have ⟨hsub, _⟩ := w.hWh_sub_Δ
                  have hx_le : w.x_u ≤ w.a'.length := by
                    dsimp only [TrappedWitness.x_u]
                    rw [← ns_countGe_one_eq_length w.ha']; exact countGe_antitone_val w.a' w.hu1
                  have hy_le : w.y_v ≤ w.b'.length := by
                    dsimp only [TrappedWitness.y_v]
                    rw [← ns_countGe_one_eq_length w.hb']; exact countGe_antitone_val w.b' w.hv1
                  omega
                have hst₁ : w.w_star + 2 ≤ a₁'.length + b₁'.length := by
                  have hn1 := ns_countGe_one_eq_length ctx.hn
                  have hm1 := ns_countGe_one_eq_length ctx.hm
                  omega
                have ha₁'_drop : a₁' = w.a'.drop δ := by
                  dsimp only [TrappedWitness.a', a₁', a₁]
                  rw [ha_eq, List.drop_drop, List.drop_drop, List.drop_drop]
                  have hidx : x₁ + w.W₁ = x₀ + (w.W₁ + δ) := by omega
                  rw [hidx]
                have hwb'_drop : w.b' = b₁'.drop δ := by
                  dsimp only [TrappedWitness.b', b₁', b₁]
                  rw [hb_eq, List.drop_drop, List.drop_drop, List.drop_drop]
                  have hidx : ctx.d - x₀ + (w.W₂ + ctx.X.card) = ctx.d - x₁ + (w.W₂ + ctx.X.card + δ) := by omega
                  rw [hidx]
                have hex_b' : excessSum w.b' ≤ excessSum b₁' := by
                  have hle_w : ∀ y ∈ w.b', y ≤ ctx.D := fun y hy =>
                    (caseII_seq_le_D ctx w.hmem).2 y (List.mem_of_mem_drop hy)
                  have hle_1 : ∀ y ∈ b₁', y ≤ ctx.D := fun y hy =>
                    (caseII_seq_le_D ctx hmem₁).2 y (List.mem_of_mem_drop hy)
                  rw [excessSum_eq_sum_countGe_Icc w.hb' (by omega) hle_w,
                      excessSum_eq_sum_countGe_Icc hb₁'_val (by omega) hle_1]
                  refine Finset.sum_le_sum (fun h _ => ?_)
                  rw [hwb'_drop, ns_countGe_drop_antitone hb₁'_val.2.2 δ h]; omega
                have hfitA₁ : excessSum a₁' + 2 * a₁'.length ≤ w.K_star.card := by
                  have hle_w : ∀ x ∈ w.a', x ≤ ctx.D := fun x hx =>
                    (caseII_seq_le_D ctx w.hmem).1 x (List.mem_of_mem_drop hx)
                  have hle_1 : ∀ x ∈ a₁', x ≤ ctx.D := fun x hx =>
                    (caseII_seq_le_D ctx hmem₁).1 x (List.mem_of_mem_drop hx)
                  have hex_le : excessSum a₁' ≤ excessSum w.a' := by
                    rw [excessSum_eq_sum_countGe_Icc ha₁'_val (by omega) hle_1,
                        excessSum_eq_sum_countGe_Icc w.ha' (by omega) hle_w]
                    refine Finset.sum_le_sum (fun h _ => ?_)
                    rw [ha₁'_drop, ns_countGe_drop_antitone w.ha'.2.2 δ h]; omega
                  have hlen_le : a₁'.length ≤ w.a'.length := by rw [ha₁'_drop, List.length_drop]; omega
                  omega
                by_cases hfitB₁ : excessSum b₁' + 2 * b₁'.length ≤ w.K_star.card
                · have hb₁'_cgD : countGe b₁' ctx.D = countGe b₁ ctx.D - (w.W₂ + ctx.X.card) :=
                    ns_countGe_drop_antitone hb₁_val.2.2 (w.W₂ + ctx.X.card) ctx.D
                  have ha₁'_cg1 : countGe a₁' 1 = a₁'.length := ns_countGe_one_eq_length ha₁'_val
                  have hU1D : layerW ctx.F ctx.D + w.w_star + 1 ≤
                      ctx.Δ + countGe a₁' 1 + countGe b₁' ctx.D := by
                    rw [ha₁'_cg1]
                    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hb₁'_cgD ha₁'_len ⊢
                    omega
                  by_cases hMa₁ : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
                      layerW ctx.F h + (w.w_star + 1 - a₁'.length) ≤ ctx.Δ + countGe b₁' h
                  · by_cases hyD1_pos : 1 ≤ countGe b₁' ctx.D
                    · have hMa₁_full : ∀ h ∈ Finset.Icc 2 ctx.D,
                          layerW ctx.F h + (w.w_star + 1 - a₁'.length) ≤ ctx.Δ + countGe b₁' h := fun h hh => by
                        by_cases hD : h = ctx.D
                        · subst hD
                          have : a₁'.length ≤ w.w_star := by omega
                          omega
                        · exact hMa₁ h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
                            by have := (Finset.mem_Icc.mp hh).2; omega⟩)
                      exact fitBdry_k0_bothFit_Ma_yD_pos_ab w hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hMa₁_full hyD1_pos
                    · have hMa_D₁ : layerW ctx.F ctx.D +
                          (w.W₂ + ctx.X.card + (w.w_star + 1 - a₁'.length)) ≤ ctx.Δ + countGe b₁ ctx.D := by
                        have : a₁'.length ≤ w.w_star := by omega
                        dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ ha₁'_len ⊢
                        omega
                      exact fitBdry_k0_bothFit_Ma_yD_zero_ab w hmem₁ hX_s1 hfitA₁ hMa₁ hMa_D₁
                        (by change countGe b₁' ctx.D = 0; omega) (by omega)
                  · exact fitBdry_k0_bothFit_lp_close_ab w hk0 hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hst₁
                      (uD := 1) (vD := ctx.D) le_rfl (by omega) (by omega) hU1D
                      (Or.inl ⟨by omega, hMa₁⟩)
                · have hArr₁ := ctx.hG (a₁, b₁) hmem₁
                  have hpeel := peelDrop_M1_blue_tight (D := ctx.D) ha₁_val hb₁_val hArr₁ w.hK w.hKs₁
                    (X := ctx.X) (by dsimp only [TrappedWitness.W₁] at ha₁_small; omega)
                    (by change w.K_star.card < 2 * b₁'.length + excessSum b₁'; omega)
                  dsimp only at hpeel
                  change 2 * b₁'.length + excessSum b₁' + 2 * (a₁'.length - 1) +
                    (∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1)) ≤
                    w.K_star.card + 2 * ctx.H.edgeSet.ncard at hpeel
                  have hlen_sum_eq : a₁'.length + b₁'.length = w.a'.length + w.b'.length := by
                    have hn1 := ns_countGe_one_eq_length ctx.hn
                    have hm1 := ns_countGe_one_eq_length ctx.hm
                    omega
                  have hW1_w := fitBdry_k0_W1_le w hk0
                  have hmid_2W : 2 * (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) ≤
                      2 * (ctx.D - 2) * ctx.Δ + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.b' h) +
                      ∑ h ∈ Finset.Icc 2 (ctx.D - 1), tauAB ctx.H 0 (h - 1) := by
                    have hper : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
                        2 * layerW ctx.F h ≤ 2 * ctx.Δ + countGe w.b' h + tauAB ctx.H 0 (h - 1) := fun h hh => by
                      have h1 := hMa h hh
                      have h2 := fitBdry_U_bound w hfitA (Finset.mem_Icc.mp hh).1
                      omega
                    have hs := Finset.sum_le_sum hper
                    rw [← Finset.mul_sum] at hs
                    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
                    have hcard : ctx.D - 1 + 1 - 2 = ctx.D - 2 := by omega
                    rw [hcard] at hs; linarith
                  have hcg_sum_eq : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.b' h = excessSum w.b' := by
                    have hle_w : ∀ y ∈ w.b', y ≤ ctx.D := fun y hy =>
                      (caseII_seq_le_D ctx w.hmem).2 y (List.mem_of_mem_drop hy)
                    rw [excessSum_eq_sum_countGe_Icc w.hb' (by omega) hle_w]
                    have hu : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hyD0, zero_add]
                  have htau_le : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), tauAB ctx.H 0 (h - 1) ≤
                      ∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) :=
                    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
                  have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
                      layerW ctx.F 1 + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) + layerW ctx.F ctx.D := by
                    have hu1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    have hu2 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hu1, Finset.sum_insert (by simp), hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
                  have hDmul : 2 * ctx.Δ + 2 * (ctx.D - 2) * ctx.Δ + 2 * ctx.Δ = 2 * (ctx.D * ctx.Δ) := by
                    calc 2 * ctx.Δ + 2 * (ctx.D - 2) * ctx.Δ + 2 * ctx.Δ
                        = 2 * ((2 + (ctx.D - 2)) * ctx.Δ) := by ring
                      _ = 2 * (ctx.D * ctx.Δ) := by rw [Nat.add_sub_of_le (by omega)]
                  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
                      ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by omega
                  have hneed := ctx.hneed
                  have he_tot := ctx.he_tot
                  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
                  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
                  omega

/-! ### `bothFit` LP-Dual Closure at `D - 1` & Master `k = 0` `bothFit` Dispatcher -/

/-- When `ctx.k = 0`, both `w.a'` and `w.b'` fit in `w.K_star`, `layerW ctx.F ctx.D ≤ ctx.Δ`,
and neither `(1, h)` nor `(h, 1)` dominates every `h ∈ Icc 2 (ctx.D - 1)`, `gap2_thm33_tight_Dsub1`
bounds `∑ h ∈ Icc 1 (ctx.D - 1), layerW ctx.F h ≤ (ctx.D - 1) * ctx.Δ + e(H)`, closing `ctx.Goal`. -/
theorem fitBdry_k0_bothFit_below_top_Dsub1 {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ)
    (hnot_Ma : ¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h)
    (hnot_Mb : ¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hw_le_Δ : w.w_star ≤ ctx.Δ := by
    have := w.hsumΔ; dsimp only [TrappedWitness.w_star]; omega
  set s := w.a'.length
  set t := w.b'.length
  set Sa := w.a'.sum
  set Sb := w.b'.sum
  have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ t := isValidSeq_length_pos w.hb'
  have hSa_eq : Sa + s = excessSum w.a' + 2 * s := by have := list_sum_eq_len_add_excessSum w.ha'; omega
  have hSb_eq : Sb + t = excessSum w.b' + 2 * t := by have := list_sum_eq_len_add_excessSum w.hb'; omega
  have hs_le : s ≤ w.w_star := by omega
  have ht_le : t ≤ w.w_star := by omega
  have hSa_e : Sa + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_left w hfitA; rw [hKcard] at this; omega
  have hSb_e : Sb + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_right w hfitB; rw [hKcard] at this; omega
  have hst : w.w_star + 2 ≤ s + t := by
    have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
    have hx_le : w.x_u ≤ s := by
      dsimp only [TrappedWitness.x_u, s]
      rw [← ns_countGe_one_eq_length w.ha']; exact countGe_antitone_val w.a' w.hu1
    have hy_le : w.y_v ≤ t := by
      dsimp only [TrappedWitness.y_v, t]
      rw [← ns_countGe_one_eq_length w.hb']; exact countGe_antitone_val w.b' w.hv1
    omega
  push Not at hnot_Ma hnot_Mb
  obtain ⟨hA_bad, hhA_Icc, hhA_gt⟩ := hnot_Ma
  obtain ⟨hB_bad, hhB_Icc, hhB_gt⟩ := hnot_Mb
  let J := (Finset.Icc 1 (ctx.D - 1)).filter (fun h =>
    ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
      1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0)
  have hJ_sub1 : J ⊆ Finset.Icc 1 (ctx.D - 1) := Finset.filter_subset ..
  have hJ_sub : J ⊆ Finset.Icc 1 ctx.D :=
    Finset.Subset.trans hJ_sub1 (Finset.Icc_subset_Icc_right (by omega))
  have hJ_card_le : J.card ≤ ctx.D - 1 := by
    have hc := Finset.card_le_card hJ_sub1; rw [Nat.card_Icc] at hc; omega
  have hhA_in_J : hA_bad ∈ J := by
    have hhA_1 : hA_bad ∈ Finset.Icc 1 (ctx.D - 1) :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhA_Icc).1; omega, (Finset.mem_Icc.mp hhA_Icc).2⟩
    have hpos : 1 ≤ layerW ctx.F hA_bad := by dsimp only [s] at *; omega
    obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hhA_1).1 hpos
    refine Finset.mem_filter.mpr ⟨hhA_1, u0, v0, hu1, hv1, huv, ?_, ?_⟩ <;>
      (dsimp only [s] at *; omega)
  have hhB_in_J : hB_bad ∈ J := by
    have hhB_1 : hB_bad ∈ Finset.Icc 1 (ctx.D - 1) :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhB_Icc).1; omega, (Finset.mem_Icc.mp hhB_Icc).2⟩
    have hpos : 1 ≤ layerW ctx.F hB_bad := by dsimp only [t] at *; omega
    obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hhB_1).1 hpos
    refine Finset.mem_filter.mpr ⟨hhB_1, u0, v0, hu1, hv1, huv, ?_, ?_⟩ <;>
      (dsimp only [t] at *; omega)
  let u : ℕ → ℕ := fun h => if hh : h ∈ J then (Finset.mem_filter.mp hh).2.choose else 0
  let v : ℕ → ℕ := fun h => if hh : h ∈ J then (Finset.mem_filter.mp hh).2.choose_spec.choose else 0
  have huv_J : ∀ h ∈ J, 1 ≤ u h ∧ 1 ≤ v h ∧ u h + v h = h + 1 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' (u h) + countGe w.b' (v h) := fun h hh => by
    have hsp := (Finset.mem_filter.mp hh).2.choose_spec.choose_spec
    have hu_eq : u h = (Finset.mem_filter.mp hh).2.choose := dif_pos hh
    have hv_eq : v h = (Finset.mem_filter.mp hh).2.choose_spec.choose := dif_pos hh
    rw [hu_eq, hv_eq]; exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2⟩
  let a1 : ℕ := max 1 (w.a'[0]'(by omega))
  let b1 : ℕ := max 1 (w.b'[0]'(by omega))
  have ha'_le : ∀ x ∈ w.a', x ≤ a1 := fun x hx => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0; exact le_max_right ..
    · exact le_trans (List.pairwise_iff_getElem.mp w.ha'.2.2 0 idx (by omega) hidx (by omega)) (le_max_right ..)
  have hb'_le : ∀ x ∈ w.b', x ≤ b1 := fun x hx => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0; exact le_max_right ..
    · exact le_trans (List.pairwise_iff_getElem.mp w.hb'.2.2 0 idx (by omega) hidx (by omega)) (le_max_right ..)
  have hcountA_gt : ∀ j, a1 < j → countGe w.a' j = 0 := fun j hj => by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro idx hm; have h1 := (Finset.mem_filter.mp hm).2
    have h2 := ha'_le w.a'[idx] (List.getElem_mem idx.isLt); omega
  have hcountB_gt : ∀ j, b1 < j → countGe w.b' j = 0 := fun j hj => by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro idx hm; have h1 := (Finset.mem_filter.mp hm).2
    have h2 := hb'_le w.b'[idx] (List.getElem_mem idx.isLt); omega
  let P : ℕ → ℕ := fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
  let Q : ℕ → ℕ := fun ℓ => (J.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
  let Ma : ℕ := (Finset.Icc 1 a1).sup (fun k => P k - k)
  let Mb : ℕ := (Finset.Icc 1 b1).sup (fun ℓ => Q ℓ - ℓ)
  have hMsum_J : Ma + Mb ≤ J.card - 1 := by
    have ha1_ne : (Finset.Icc 1 a1).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩
    have hb1_ne : (Finset.Icc 1 b1).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩
    obtain ⟨k, hk, hMa_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 a1) ha1_ne (fun k => P k - k)
    obtain ⟨ℓ, hℓ, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b1) hb1_ne (fun ℓ => Q ℓ - ℓ)
    have hpref := gap2_prefix_sum_le (D := ctx.D) (a1 := a1) (b1 := b1) (δ := 0) J hJ_sub u v
      (fun h hh => Or.inr (Or.inr (by have := (huv_J h hh).2.2.1; omega)))
      (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hℓ).2
    change P k + Q ℓ ≤ J.card + (k + ℓ - 1 - 0) at hpref
    have hP_le : P k ≤ J.card := Finset.card_filter_le ..
    have hQ_le : Q ℓ ≤ J.card := Finset.card_filter_le ..
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hℓ1 := (Finset.mem_Icc.mp hℓ).1
    dsimp only [Ma, Mb]; rw [hMa_eq, hMb_eq]; omega
  have hMa_le : Ma ≤ ctx.D - 3 := by
    refine Finset.sup_le (fun k hk => ?_)
    have hk1 := (Finset.mem_Icc.mp hk).1
    by_cases hk1eq : k = 1
    · subst hk1eq
      have hsub : J.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) ⊆ J.erase hA_bad := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hu1⟩
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, hhJ⟩
        subst heq
        have hsp := huv_J h hhJ
        have hu_eq1 : u h = 1 := by omega
        have hv_eq : v h = h := by omega
        rw [hu_eq1, hv_eq, ns_countGe_one_eq_length w.ha'] at hsp
        dsimp only [s] at *; omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hhA_in_J] at hc
      change P 1 ≤ J.card - 1 at hc; omega
    · have hP_le : P k ≤ J.card := Finset.card_filter_le ..
      omega
  have hMb_le : Mb ≤ ctx.D - 3 := by
    refine Finset.sup_le (fun ℓ hℓ => ?_)
    have hℓ1 := (Finset.mem_Icc.mp hℓ).1
    by_cases hℓ1eq : ℓ = 1
    · subst hℓ1eq
      have hsub : J.filter (fun h => 1 ≤ v h ∧ v h ≤ 1) ⊆ J.erase hB_bad := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hv1⟩
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, hhJ⟩
        subst heq
        have hsp := huv_J h hhJ
        have hv_eq1 : v h = 1 := by omega
        have hu_eq : u h = h := by omega
        rw [hv_eq1, hu_eq, ns_countGe_one_eq_length w.hb'] at hsp
        dsimp only [t] at *; omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hhB_in_J] at hc
      change Q 1 ≤ J.card - 1 at hc; omega
    · have hQ_le : Q ℓ ≤ J.card := Finset.card_filter_le ..
      omega
  let xA : ℕ → ℕ := fun j => if j = 0 then 0 else countGe w.a' j
  let xB : ℕ → ℕ := fun j => if j = 0 then 0 else countGe w.b' j
  have hsumA_le : ∑ h ∈ J, countGe w.a' (u h) ≤ Ma * s + Sa := by
    have heq1 : ∑ h ∈ J, countGe w.a' (u h) = ∑ h ∈ J, xA (u h) :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [xA]; rw [if_neg (by have := (huv_J h hh).1; omega)])
    rw [heq1, gap2_sum_x_at_u_eq (a1 := a1) J u
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by simp [xA]) (fun j hj => by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt j hj)]
    have hstep1 := gap2_sum_P_le_excess_add_S (a1 := a1) (x := xA) P
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt (a1 + 1) (by omega))
    have hstep2 := gap2_sum_excess_add_bad_le (a1 := a1) (M := Ma) (x := xA) (P := P)
      (fun k hk => Finset.le_sup (f := fun k => P k - k) hk)
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt (a1 + 1) (by omega))
    have hxA1 : xA 1 = s := by dsimp only [xA, s]; rw [if_neg (by omega), ns_countGe_one_eq_length w.ha']
    have hSA_eq : ∑ j ∈ Finset.Icc 1 a1, xA j = Sa :=
      (Finset.sum_congr rfl (fun j hj => by dsimp only [xA]; rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)])).trans
        (sum_Icc_countGe_eq_sum w.ha' (le_max_left ..) ha'_le)
    rw [hxA1] at hstep2; rw [hSA_eq] at hstep1
    change ∑ k ∈ Finset.Icc 1 a1, P k * (xA k - xA (k + 1)) ≤ Ma * s + Sa
    omega
  have hsumB_le : ∑ h ∈ J, countGe w.b' (v h) ≤ Mb * t + Sb := by
    have heq1 : ∑ h ∈ J, countGe w.b' (v h) = ∑ h ∈ J, xB (v h) :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [xB]; rw [if_neg (by have := (huv_J h hh).2.1; omega)])
    rw [heq1, gap2_sum_x_at_u_eq (a1 := b1) J v
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by simp [xB]) (fun j hj => by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt j hj)]
    have hstep1 := gap2_sum_P_le_excess_add_S (a1 := b1) (x := xB) Q
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt (b1 + 1) (by omega))
    have hstep2 := gap2_sum_excess_add_bad_le (a1 := b1) (M := Mb) (x := xB) (P := Q)
      (fun k hk => Finset.le_sup (f := fun k => Q k - k) hk)
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt (b1 + 1) (by omega))
    have hxB1 : xB 1 = t := by dsimp only [xB, t]; rw [if_neg (by omega), ns_countGe_one_eq_length w.hb']
    have hSB_eq : ∑ j ∈ Finset.Icc 1 b1, xB j = Sb :=
      (Finset.sum_congr rfl (fun j hj => by dsimp only [xB]; rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)])).trans
        (sum_Icc_countGe_eq_sum w.hb' (le_max_left ..) hb'_le)
    rw [hxB1] at hstep2; rw [hSB_eq] at hstep1
    change ∑ k ∈ Finset.Icc 1 b1, Q k * (xB k - xB (k + 1)) ≤ Mb * t + Sb
    omega
  have hsum_J : (∑ h ∈ J, layerW ctx.F h) + J.card * w.w_star + J.card ≤
      J.card * ctx.Δ + (∑ h ∈ J, countGe w.a' (u h)) + ∑ h ∈ J, countGe w.b' (v h) := by
    have h1 := Finset.sum_le_sum (fun h hh => (huv_J h hh).2.2.2)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hout : ∀ h ∈ Finset.Icc 1 (ctx.D - 1) \ J, layerW ctx.F h + w.w_star ≤ ctx.Δ := fun h hh => by
    have hhI := (Finset.mem_sdiff.mp hh).1
    have hnotJ := (Finset.mem_sdiff.mp hh).2
    by_cases hpos : 1 ≤ layerW ctx.F h
    · obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hhI).1 hpos
      by_cases hsum0 : countGe w.a' u0 + countGe w.b' v0 = 0
      · omega
      · exact False.elim (hnotJ (Finset.mem_filter.mpr ⟨hhI, u0, v0, hu1, hv1, huv, by omega, by omega⟩))
    · omega
  have hsum_out : (∑ h ∈ Finset.Icc 1 (ctx.D - 1) \ J, layerW ctx.F h) +
      (Finset.Icc 1 (ctx.D - 1) \ J).card * w.w_star ≤
      (Finset.Icc 1 (ctx.D - 1) \ J).card * ctx.Δ := by
    have h1 := Finset.sum_le_sum hout
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1; exact h1
  have hsplit := Finset.sum_sdiff (f := fun h => layerW ctx.F h) hJ_sub1
  have hcard := Finset.card_sdiff_add_card_eq_card hJ_sub1
  rw [Nat.card_Icc] at hcard
  have hcard' : (Finset.Icc 1 (ctx.D - 1) \ J).card + J.card = ctx.D - 1 := by omega
  have hΔ_eq : (Finset.Icc 1 (ctx.D - 1) \ J).card * ctx.Δ + J.card * ctx.Δ = (ctx.D - 1) * ctx.Δ := by
    rw [← Nat.add_mul, hcard']
  have hw_eq : (Finset.Icc 1 (ctx.D - 1) \ J).card * w.w_star + J.card * w.w_star = (ctx.D - 1) * w.w_star := by
    rw [← Nat.add_mul, hcard']
  have hbelow_le : ∑ h ∈ Finset.Icc 1 (ctx.D - 1), layerW ctx.F h ≤
      (ctx.D - 1) * ctx.Δ + ctx.H.edgeSet.ncard := by
    by_cases hle2 : J.card ≤ 2
    · have hM1 : Ma + Mb ≤ 1 := by omega
      have hMt : Ma * s + Mb * t ≤ w.w_star := by
        calc Ma * s + Mb * t ≤ Ma * w.w_star + Mb * w.w_star :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hs_le) (Nat.mul_le_mul_left _ ht_le)
          _ = (Ma + Mb) * w.w_star := (Nat.add_mul ..).symm
          _ ≤ 1 * w.w_star := Nat.mul_le_mul_right _ hM1
          _ = w.w_star := one_mul _
      have h4w : 4 * w.w_star ≤ (ctx.D - 1) * w.w_star := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hMsum : Ma + Mb ≤ ctx.D - 2 := by omega
      have hthm := gap2_thm33_tight_Dsub1 hD5 hs_le ht_le hst (by omega) (by omega)
        hSa_e hSb_e hMa_le hMb_le hMsum
      omega
  have hsplit_D : Finset.Icc 1 ctx.D = insert ctx.D (Finset.Icc 1 (ctx.D - 1)) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hD_Δ : ctx.Δ + (ctx.D - 1) * ctx.Δ = ctx.D * ctx.Δ := by
    calc ctx.Δ + (ctx.D - 1) * ctx.Δ = (1 + (ctx.D - 1)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
    rw [hsplit_D, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
  have hneed := ctx.hneed
  have he_tot := ctx.he_tot
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
  omega

/-- `k = 0` `bothFit` dispatcher (both `w.a'` and `w.b'` fit in `w.K_star`). -/
theorem caseII_close_of_fitting_lists (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) :
    ctx.Goal := by
  have hk0 : ctx.k = 0 := htop.hk0
  have hD5 := ctx.hD5
  by_cases hD_ne_mid : layerW ctx.F ctx.D = 0 ∨ ctx.Δ < layerW ctx.F ctx.D
  · have hsum := fitBdry_k0_bothFit_sum_le_of_D_ne_mid w hk0 hfitA hfitB hD_ne_mid
    have hneed := ctx.hneed
    have he_tot := ctx.he_tot
    change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
    omega
  · push Not at hD_ne_mid
    have hWD1 : 1 ≤ layerW ctx.F ctx.D := by omega
    have hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ := hD_ne_mid.2
    by_cases hMa : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
        layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h
    · by_cases hyD_pos_case : 1 ≤ countGe w.b' ctx.D ∧
          layerW ctx.F ctx.D + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' ctx.D
      · have hMa_full : ∀ h ∈ Finset.Icc 2 ctx.D,
            layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h := fun h hh => by
          by_cases hD : h = ctx.D
          · subst hD; exact hyD_pos_case.2
          · exact hMa h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
        exact fitBdry_k0_bothFit_Ma_yD_pos w hfitA hfitB hMa_full hyD_pos_case.1
      · exact fitBdry_k0_bothFit_Ma_rem_close_pub ctx htop w hfitA hfitB hWD1 hWD_le hMa hyD_pos_case
    · by_cases hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
          layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h
      · exact fitBdry_k0_bothFit_Mb_close_pub ctx htop w hfitA hfitB hWD1 hWD_le hMa hMb
      · exact fitBdry_k0_bothFit_below_top_Dsub1 w hk0 hfitA hfitB hWD_le hMa hMb

/-- Boundary form of the fitting-list edge bound. -/
theorem caseII_fitBdry_k0_bothFit_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (_hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (_hnotZO₀ : ¬ IsZOCovered ctx h₀) :
    ctx.Goal :=
  caseII_close_of_fitting_lists ctx htop w hfitA hfitB

end Erdos561
