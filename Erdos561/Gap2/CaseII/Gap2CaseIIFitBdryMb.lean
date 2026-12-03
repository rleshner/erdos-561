module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryBothMa

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. General `k = 0, bothFit` LP-Dual Closure (`Ma ≤ D - 2 ∧ Mb ≤ D - 2`) -/

/-- General `k = 0, bothFit` LP-dual closure on `Icc 1 ctx.D`: closes `ctx.Goal` whenever
either `layerW ctx.F ctx.D + w.w_star ≤ ctx.Δ`, or `(u_D, v_D)` at `ctx.D` can be chosen
simultaneously keeping `P 1 ≤ ctx.D - 1` and `Q 1 ≤ ctx.D - 1`. -/
theorem fitBdry_k0_bothFit_lp_close {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (h_lp : (layerW ctx.F ctx.D + w.w_star ≤ ctx.Δ) ∨
      ((¬ ∀ h ∈ Finset.Icc 2 ctx.D,
          layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h) ∧
       (¬ ∀ h ∈ Finset.Icc 2 ctx.D,
          layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h)) ∨
      ((¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
          layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h) ∧
       (∃ uD vD : ℕ, 1 ≤ uD ∧ 2 ≤ vD ∧ uD + vD = ctx.D + 1 ∧
          layerW ctx.F ctx.D + w.w_star + 1 ≤ ctx.Δ + countGe w.a' uD + countGe w.b' vD)) ∨
      ((¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
          layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h) ∧
       (∃ uD vD : ℕ, 2 ≤ uD ∧ 1 ≤ vD ∧ uD + vD = ctx.D + 1 ∧
          layerW ctx.F ctx.D + w.w_star + 1 ≤ ctx.Δ + countGe w.a' uD + countGe w.b' vD))) :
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
  suffices htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard by
    have hneed := ctx.hneed
    have he_tot := ctx.he_tot
    change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
    omega
  by_cases hWD_out : layerW ctx.F ctx.D + w.w_star ≤ ctx.Δ
  · let J := (Finset.Icc 1 (ctx.D - 1)).filter (fun h =>
      ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
        1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
        layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0)
    have hJ_sub1 : J ⊆ Finset.Icc 1 (ctx.D - 1) := Finset.filter_subset ..
    have hJ_sub : J ⊆ Finset.Icc 1 ctx.D :=
      Finset.Subset.trans hJ_sub1 (Finset.Icc_subset_Icc_right (by omega))
    have hJ_spec : ∀ h ∈ J, ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
        1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
        layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 ∧
        (h = ctx.D → 2 ≤ u0 ∧ 2 ≤ v0) := fun h hh => by
      have hlt : h ≤ ctx.D - 1 := (Finset.mem_Icc.mp (hJ_sub1 hh)).2
      obtain ⟨u0, v0, h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.mp hh).2
      exact ⟨u0, v0, h1, h2, h3, h4, h5, fun heq => by omega⟩
    have hcore := fitBdry_k0_bothFit_on_subset w hfitA hfitB J hJ_sub hJ_spec
    have hout : ∀ h ∈ Finset.Icc 1 ctx.D \ J, layerW ctx.F h + w.w_star ≤ ctx.Δ := fun h hh => by
      rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotJ⟩
      by_cases hD : h = ctx.D
      · subst hD; exact hWD_out
      · have hhI1 : h ∈ Finset.Icc 1 (ctx.D - 1) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, by have := (Finset.mem_Icc.mp hhI).2; omega⟩
        by_cases hpos : 1 ≤ layerW ctx.F h
        · obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hhI1).1 hpos
          by_cases hsum0 : countGe w.a' u0 + countGe w.b' v0 = 0
          · omega
          · exact False.elim (hnotJ (Finset.mem_filter.mpr ⟨hhI1, u0, v0, hu1, hv1, huv, by omega, by omega⟩))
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
    split_ifs at hcore with hle2
    · have h4w : 4 * w.w_star ≤ ctx.D * w.w_star := Nat.mul_le_mul_right _ (by omega)
      omega
    · omega
  · have hWD1 : 1 ≤ layerW ctx.F ctx.D := by omega
    obtain ⟨uD_def, vD_def, huD_def1, hvD_def1, huvD_def, hleD_def⟩ :=
      fitBdry_k0_UV_le w hk0 (by omega : 1 ≤ ctx.D) hWD1
    -- Extract the witness pair `(uD, vD)` at `ctx.D` together with `P 1` / `Q 1` certificates:
    have hexD : ∃ uD vD : ℕ, 1 ≤ uD ∧ 1 ≤ vD ∧ uD + vD = ctx.D + 1 ∧
        1 ≤ countGe w.a' uD + countGe w.b' vD ∧
        layerW ctx.F ctx.D + w.w_star + 1 ≤ ctx.Δ + countGe w.a' uD + countGe w.b' vD ∧
        (2 ≤ uD ∨ ∃ hA ∈ Finset.Icc 2 ctx.D,
          ctx.Δ + countGe w.b' hA < layerW ctx.F hA + (w.w_star + 1 - s)) ∧
        (2 ≤ vD ∨ ∃ hB ∈ Finset.Icc 2 ctx.D,
          ctx.Δ + countGe w.a' hB < layerW ctx.F hB + (w.w_star + 1 - t)) := by
      rcases h_lp with h1 | ⟨hA, hB⟩ | ⟨hA, uD, vD, hu1, hv2, huv, hle⟩ | ⟨hB, uD, vD, hu2, hv1, huv, hle⟩
      · exact absurd h1 hWD_out
      · push Not at hA hB
        rcases hA with ⟨hA_bad, hhA, hgtA⟩
        rcases hB with ⟨hB_bad, hhB, hgtB⟩
        exact ⟨uD_def, vD_def, huD_def1, hvD_def1, huvD_def, by omega, by omega,
          Or.inr ⟨hA_bad, hhA, by dsimp only [s]; omega⟩,
          Or.inr ⟨hB_bad, hhB, by dsimp only [t]; omega⟩⟩
      · push Not at hA
        rcases hA with ⟨hA_bad, hhA, hgtA⟩
        exact ⟨uD, vD, hu1, by omega, huv, by omega, hle,
          Or.inr ⟨hA_bad, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhA).1,
            by have := (Finset.mem_Icc.mp hhA).2; omega⟩, by dsimp only [s]; omega⟩,
          Or.inl hv2⟩
      · push Not at hB
        rcases hB with ⟨hB_bad, hhB, hgtB⟩
        exact ⟨uD, vD, by omega, hv1, huv, by omega, hle, Or.inl hu2,
          Or.inr ⟨hB_bad, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhB).1,
            by have := (Finset.mem_Icc.mp hhB).2; omega⟩, by dsimp only [t]; omega⟩⟩
    obtain ⟨uD, vD, huD1, hvD1, huvD, hposD, hleD, hP1_cert, hQ1_cert⟩ := hexD
    let J1 := (Finset.Icc 1 (ctx.D - 1)).filter (fun h =>
      ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
        1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
        layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0)
    let J := insert ctx.D J1
    have hD_not_J1 : ctx.D ∉ J1 := by
      intro hm; have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2; omega
    have hJ_sub : J ⊆ Finset.Icc 1 ctx.D := by
      intro h hh; rcases Finset.mem_insert.mp hh with rfl | hh1
      · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      · have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hh1).1
        exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
    let u : ℕ → ℕ := fun h =>
      if h = ctx.D then uD else if hh : h ∈ J1 then (Finset.mem_filter.mp hh).2.choose else 0
    let v : ℕ → ℕ := fun h =>
      if h = ctx.D then vD else if hh : h ∈ J1 then (Finset.mem_filter.mp hh).2.choose_spec.choose else 0
    have huv_J : ∀ h ∈ J, 1 ≤ u h ∧ 1 ≤ v h ∧ u h + v h = h + 1 ∧
        layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' (u h) + countGe w.b' (v h) := fun h hh => by
      by_cases hDeq : h = ctx.D
      · subst hDeq; simp only [u, v, ↓reduceIte]; exact ⟨huD1, hvD1, huvD, hleD⟩
      · have hh1 : h ∈ J1 := (Finset.mem_insert.mp hh).resolve_left hDeq
        have hsp := (Finset.mem_filter.mp hh1).2.choose_spec.choose_spec
        simp only [u, v, if_neg hDeq, dif_pos hh1]
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2⟩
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
    have hJ_card_le : J.card ≤ ctx.D := by
      have := Finset.card_le_card hJ_sub; rw [Nat.card_Icc] at this; omega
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
    have hMa_le : Ma ≤ ctx.D - 2 := by
      refine Finset.sup_le (fun k hk => ?_)
      have hk1 := (Finset.mem_Icc.mp hk).1
      by_cases hk1eq : k = 1
      · subst hk1eq
        rcases hP1_cert with huD2 | ⟨hA_bad, hhA_Icc, hhA_gt⟩
        · have hsub : J.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) ⊆ Finset.Icc 1 (ctx.D - 1) := fun h hh => by
            rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hu1⟩
            have hhI := Finset.mem_Icc.mp (hJ_sub hhJ)
            refine Finset.mem_Icc.mpr ⟨hhI.1, ?_⟩
            by_contra hgt; have heq : h = ctx.D := by omega
            subst heq; simp only [u, ↓reduceIte] at hu1; omega
          have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; change P 1 ≤ _ at hc; omega
        · have hhA_1D : hA_bad ∈ Finset.Icc 1 ctx.D :=
            Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhA_Icc).1; omega, (Finset.mem_Icc.mp hhA_Icc).2⟩
          have hsub : J.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) ⊆ (Finset.Icc 1 ctx.D).erase hA_bad := fun h hh => by
            rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hu1⟩
            refine Finset.mem_erase.mpr ⟨fun heq => ?_, hJ_sub hhJ⟩
            subst heq
            have hsp := huv_J h hhJ
            have hu_eq1 : u h = 1 := by omega
            have hv_eq : v h = h := by omega
            rw [hu_eq1, hv_eq, ns_countGe_one_eq_length w.ha'] at hsp
            dsimp only [s] at *; omega
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hhA_1D, Nat.card_Icc] at hc
          change P 1 ≤ _ at hc; omega
      · have hP_le : P k ≤ J.card := Finset.card_filter_le ..
        omega
    have hMb_le : Mb ≤ ctx.D - 2 := by
      refine Finset.sup_le (fun ℓ hℓ => ?_)
      have hℓ1 := (Finset.mem_Icc.mp hℓ).1
      by_cases hℓ1eq : ℓ = 1
      · subst hℓ1eq
        rcases hQ1_cert with hvD2 | ⟨hB_bad, hhB_Icc, hhB_gt⟩
        · have hsub : J.filter (fun h => 1 ≤ v h ∧ v h ≤ 1) ⊆ Finset.Icc 1 (ctx.D - 1) := fun h hh => by
            rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hv1⟩
            have hhI := Finset.mem_Icc.mp (hJ_sub hhJ)
            refine Finset.mem_Icc.mpr ⟨hhI.1, ?_⟩
            by_contra hgt; have heq : h = ctx.D := by omega
            subst heq; simp only [v, ↓reduceIte] at hv1; omega
          have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; change Q 1 ≤ _ at hc; omega
        · have hhB_1D : hB_bad ∈ Finset.Icc 1 ctx.D :=
            Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhB_Icc).1; omega, (Finset.mem_Icc.mp hhB_Icc).2⟩
          have hsub : J.filter (fun h => 1 ≤ v h ∧ v h ≤ 1) ⊆ (Finset.Icc 1 ctx.D).erase hB_bad := fun h hh => by
            rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hv1⟩
            refine Finset.mem_erase.mpr ⟨fun heq => ?_, hJ_sub hhJ⟩
            subst heq
            have hsp := huv_J h hhJ
            have hv_eq1 : v h = 1 := by omega
            have hu_eq : u h = h := by omega
            rw [hv_eq1, hu_eq, ns_countGe_one_eq_length w.hb'] at hsp
            dsimp only [t] at *; omega
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hhB_1D, Nat.card_Icc] at hc
          change Q 1 ≤ _ at hc; omega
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
    have hout : ∀ h ∈ Finset.Icc 1 ctx.D \ J, layerW ctx.F h + w.w_star ≤ ctx.Δ := fun h hh => by
      rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotJ⟩
      have hneD : h ≠ ctx.D := fun heq => hnotJ (heq ▸ Finset.mem_insert_self ..)
      have hhI1 : h ∈ Finset.Icc 1 (ctx.D - 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, by have := (Finset.mem_Icc.mp hhI).2; omega⟩
      have hnotJ1 : h ∉ J1 := fun hm => hnotJ (Finset.mem_insert_of_mem hm)
      by_cases hpos : 1 ≤ layerW ctx.F h
      · obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hhI1).1 hpos
        by_cases hsum0 : countGe w.a' u0 + countGe w.b' v0 = 0
        · omega
        · exact False.elim (hnotJ1 (Finset.mem_filter.mpr ⟨hhI1, u0, v0, hu1, hv1, huv, by omega, by omega⟩))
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
    by_cases hle2 : J.card ≤ 2
    · have hM1 : Ma + Mb ≤ 1 := by omega
      have hMt : Ma * s + Mb * t ≤ w.w_star := by
        calc Ma * s + Mb * t ≤ Ma * w.w_star + Mb * w.w_star :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hs_le) (Nat.mul_le_mul_left _ ht_le)
          _ = (Ma + Mb) * w.w_star := (Nat.add_mul ..).symm
          _ ≤ 1 * w.w_star := Nat.mul_le_mul_right _ hM1
          _ = w.w_star := one_mul _
      have h4w : 4 * w.w_star ≤ ctx.D * w.w_star := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hMsum : Ma + Mb ≤ ctx.D - 1 := by omega
      have hthm := gap2_thm33_tight hD5 hs_le ht_le hst (by omega) (by omega) hSa_e hSb_e hMa_le hMb_le hMsum
      omega

/-! ### 2. Symmetric `a'` Max-Cut & Degree-`≥ 2` Packing (Absorbing `X`-Boundary in Blue) -/

lemma countGe_eq_card_filter_fin_mb (l : List ℕ) (h : ℕ) :
    countGe l h = (Finset.univ.filter (fun i : Fin l.length => h ≤ l[i])).card := by
  induction l with
  | nil => simp [countGe]
  | cons x xs ih =>
    unfold countGe at ih ⊢
    rw [List.filter_cons]
    have hsplit : (Finset.univ.filter (fun i : Fin (x :: xs).length => h ≤ (x :: xs)[i])).card =
        (if h ≤ x then 1 else 0) + (Finset.univ.filter (fun i : Fin xs.length => h ≤ xs[i])).card := by
      have hcard := Fin.sum_univ_succ (f := fun i : Fin (x :: xs).length => if h ≤ (x :: xs)[i] then (1 : ℕ) else 0)
      simp only [Finset.card_filter] at hcard ⊢
      exact hcard
    rw [hsplit, ← ih]
    by_cases hx : h ≤ x
    · simp only [decide_eq_true hx, ↓reduceIte, if_pos hx, List.length_cons]; omega
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, if_neg hx]; omega

private lemma cut_score_symm_mb {N : ℕ} (G : SimpleGraph (Fin N)) (K A : Finset (Fin N)) :
    ∑ u ∈ K \ A, (A.filter (fun v => G.Adj u v)).card =
      ∑ u ∈ A, ((K \ A).filter (fun v => G.Adj u v)).card := by
  calc ∑ u ∈ K \ A, (A.filter (fun v => G.Adj u v)).card
      = ∑ u ∈ K \ A, ∑ v ∈ A, if G.Adj u v then 1 else 0 :=
        Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_boole, Nat.cast_id])
    _ = ∑ v ∈ A, ∑ u ∈ K \ A, if G.Adj v u then 1 else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => by
          by_cases h : G.Adj u v
          · simp [h, h.symm]
          · have h' : ¬ G.Adj v u := fun h2 => h h2.symm
            simp [h, h']))
    _ = ∑ v ∈ A, ((K \ A).filter (fun u => G.Adj v u)).card :=
        Finset.sum_congr rfl (fun v _ => by rw [Finset.sum_boole, Nat.cast_id])

private lemma maxcut_same_le_half_mb {N : ℕ} (G : SimpleGraph (Fin N)) (K A : Finset (Fin N))
    (hAK : A ⊆ K)
    (hmax : ∀ B ⊆ K, ∑ u ∈ B, ((K \ B).filter (fun w => G.Adj u w)).card ≤
      ∑ u ∈ A, ((K \ A).filter (fun w => G.Adj u w)).card)
    {v : Fin N} (hvA : v ∈ A) :
    2 * (A.filter (fun u => G.Adj v u)).card ≤ (K.filter (fun u => G.Adj v u)).card := by
  have hvK : v ∈ K := hAK hvA
  let A' := A.erase v
  have hA'K : A' ⊆ K := Finset.Subset.trans (Finset.erase_subset ..) hAK
  have hle := hmax A' hA'K
  have hKA'_eq : K \ A' = insert v (K \ A) := by
    ext x; simp only [A', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxK, hnot⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨hxK, fun hxA => hnot ⟨hxv, hxA⟩⟩
    · rintro (rfl | ⟨hxK, hxA⟩)
      · exact ⟨hvK, fun h => h.1 rfl⟩
      · exact ⟨hxK, fun h => hxA h.2⟩
  have hv_notKA : v ∉ K \ A := fun h => (Finset.mem_sdiff.mp h).2 hvA
  have hsum_A : ∑ u ∈ A, ((K \ A).filter (fun w => G.Adj u w)).card =
      ((K \ A).filter (fun w => G.Adj v w)).card +
      ∑ u ∈ A', ((K \ A).filter (fun w => G.Adj u w)).card := (Finset.add_sum_erase A _ hvA).symm
  have hsum_A' : ∑ u ∈ A', ((K \ A').filter (fun w => G.Adj u w)).card =
      (A.filter (fun u => G.Adj v u)).card +
      ∑ u ∈ A', ((K \ A).filter (fun w => G.Adj u w)).card := by
    have hper : ∀ u ∈ A', ((K \ A').filter (fun w => G.Adj u w)).card =
        (if G.Adj v u then 1 else 0) + ((K \ A).filter (fun w => G.Adj u w)).card := fun u _ => by
      rw [hKA'_eq, Finset.filter_insert]
      by_cases hvu : G.Adj v u
      · rw [if_pos hvu.symm, if_pos hvu,
            Finset.card_insert_of_notMem (fun hm => hv_notKA (Finset.mem_filter.mp hm).1)]; omega
      · rw [if_neg (fun h => hvu h.symm), if_neg hvu]; omega
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    congr 1
    have hfilt : A'.filter (fun u => G.Adj v u) = A.filter (fun u => G.Adj v u) := by
      ext u; simp only [Finset.mem_filter, A', Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hA⟩, hadj⟩ => ⟨hA, hadj⟩,
        fun ⟨hA, hadj⟩ => ⟨⟨fun heq => G.loopless.irrefl v (heq ▸ hadj), hA⟩, hadj⟩⟩
    rw [hfilt]
  have hsplit : (A.filter (fun u => G.Adj v u)).card + ((K \ A).filter (fun u => G.Adj v u)).card =
      (K.filter (fun u => G.Adj v u)).card := by
    rw [← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)]
    congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨by rintro (⟨hA, h⟩ | ⟨⟨hK, _⟩, h⟩); exact ⟨hAK hA, h⟩; exact ⟨hK, h⟩,
      fun ⟨hK, h⟩ => by by_cases hA : u ∈ A; exact Or.inl ⟨hA, h⟩; exact Or.inr ⟨⟨hK, hA⟩, h⟩⟩
  omega

lemma disjoint_h_stars_in_H_le_tau_red {N h : ℕ} (hN : 0 < N) (hh : 2 ≤ h)
    {H G' : SimpleGraph (Fin N)} {a : List ℕ} (cR : (starForestL a).Copy G')
    (J : Finset (Fin a.length)) (hge : ∀ i ∈ J, h ≤ a[i])
    (hinH : ∀ i ∈ J, ∀ j : Fin a[i], H.Adj (cR ⟨i, 0⟩) (cR ⟨i, j.succ⟩)) :
    J.card ≤ tauAB H (h - 1) 0 := by
  obtain ⟨U, ⟨R₀, hR₀_le, hR₀deg, hB₀deg⟩, hUcard⟩ := exists_min_tauAB H (h - 1) 0
  have hhit : ∀ i ∈ J, ∃ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∈ U := fun i hi => by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin a[i])).image (fun j => cR ⟨i, j.succ⟩) ⊆
        R₀.neighborFinset (cR ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [mem_neighborFinset]
      have hadj_del : (deleteVertsEdges H U).Adj (cR ⟨i, 0⟩) (cR ⟨i, j.succ⟩) :=
        ⟨hinH i hi j, hall 0, hall j.succ⟩
      by_contra hnotR
      have hdeg0 := hB₀deg (cR ⟨i, 0⟩)
      have hpos : 0 < (deleteVertsEdges H U \ R₀).degree (cR ⟨i, 0⟩) := by
        rw [← (deleteVertsEdges H U \ R₀).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset ..).mpr ⟨hadj_del, hnotR⟩⟩
      omega
    have hc := Finset.card_le_card hsub
    have hinj_l : Function.Injective (fun j : Fin a[i] => cR ⟨i, j.succ⟩) := fun j₁ j₂ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cR.injective heq)).2)
    rw [Finset.card_image_of_injective _ hinj_l,
      Finset.card_univ, Fintype.card_fin, R₀.card_neighborFinset_eq_degree] at hc
    have hdegR := hR₀deg (cR ⟨i, 0⟩); have hai := hge i hi; omega
  exact le_trans (card_stars_hitting_set_le_fb hN cR J U hhit) (le_of_eq hUcard)

/-- Core Blue-avoidance lemma: putting `E(Ks₂)`, all `delIntEdgesList G Ks` edges incident to `ctx.X`,
and any subgraph `B₀` covered by vertex set `U_B` (`U_B.card ≤ t - 1`) into Blue `B` prevents `b` from
embedding in `B` and yields a Red copy `cR` of `a` in `ctx.G \ B`. -/
lemma fitBdry_blue_vc_gives_red {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    {B : SimpleGraph (Fin ctx.N)}
    {U_B : Finset (Fin ctx.N)} (hUB_le : U_B.card ≤ (b.drop (w.W₂ + ctx.X.card)).length - 1)
    (hB_cov : ∀ u v, B.Adj u v →
      (∃ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, u ∈ K ∧ v ∈ K) ∨
      (u ∈ ctx.X ∨ v ∈ ctx.X) ∨
      (u ∈ U_B ∨ v ∈ U_B)) :
    Nonempty ((starForestL a).Copy (ctx.G \ B)) := by
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  rcases hArr (ctx.G \ B) sdiff_le with hR | hB_cont
  · exact hR
  · exfalso
    obtain ⟨cB⟩ := hB_cont
    set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
    have hBB : ∀ u v, (ctx.G \ (ctx.G \ B)).Adj u v → B.Adj u v := fun u v h => by
      by_contra hnot; exact h.2 ⟨h.1, hnot⟩
    have hcB_pos : ∀ i : Fin b.length, 0 < b[i] := fun i => isValidSeq_pos hb_val i
    let J_K2 := Finset.univ.filter (fun i : Fin b.length =>
      ∃ K ∈ Ks₂, ∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
    let J_X := Finset.univ.filter (fun i : Fin b.length => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
    let J_U := Finset.univ.filter (fun i : Fin b.length => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ U_B)
    have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le_fb cB Ks₂
    have hJX : J_X.card ≤ ctx.X.card :=
      card_stars_hitting_set_le_fb hNpos cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hJU : J_U.card ≤ U_B.card :=
      card_stars_hitting_set_le_fb hNpos cB J_U U_B (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hcov : (Finset.univ : Finset (Fin b.length)) ⊆ J_K2 ∪ (J_X ∪ J_U) := fun i _ => by
      let l0 : Fin b[i] := ⟨0, hcB_pos i⟩
      have hadj0 : (ctx.G \ (ctx.G \ B)).Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have hadj := hBB _ _ hadj0
      rcases hB_cov _ _ hadj with ⟨K, hK, h0, hl⟩ | hX | hU
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
        rcases hX with h0 | hl; exact ⟨0, h0⟩; exact ⟨l0.succ, hl⟩
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
        rcases hU with h0 | hl; exact ⟨0, h0⟩; exact ⟨l0.succ, hl⟩
    have hc := le_trans (Finset.card_le_card hcov)
      (le_trans (Finset.card_union_le ..) (Nat.add_le_add_left (Finset.card_union_le ..) _))
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hlen : (b.drop (w.W₂ + ctx.X.card)).length = b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
    omega

/-- Symmetric max-cut sum bound on `a' = a.drop w.W₁` over `Icc (ctx.D / 2 + 1) (ctx.D - 1)`. -/
lemma fitBdry_maxcut_a'_hi_sum_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (ht_le : (b.drop (w.W₂ + ctx.X.card)).length ≤ w.w_star)
    (z : ℕ → ℕ) (htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0 ≤ z h) :
    ∃ B_hi : ℕ, 2 * B_hi ≤ (w.b_star + 1) * w.b_star ∧
      ∑ h ∈ Finset.Icc (ctx.D / 2 + 1) (ctx.D - 1), countGe (a.drop w.W₁) h ≤
        (ctx.D - 1 - ctx.D / 2) * (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) + B_hi +
          ∑ h ∈ Finset.Icc (ctx.D / 2 + 1) (ctx.D - 1), z h := by
  have hD5 := ctx.hD5
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  set t := (b.drop (w.W₂ + ctx.X.card)).length
  set c := w.w_star + 1 - t
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let cutScore : Finset (Fin ctx.N) → ℕ := fun B =>
    ∑ u ∈ B, ((w.K_star \ B).filter (fun v => ctx.G.Adj u v)).card
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := Finset.exists_max_image w.K_star.powerset cutScore
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hA₀_sub : A₀ ⊆ w.K_star := Finset.mem_powerset.mp hA₀_mem
  let A : Finset (Fin ctx.N) := if A₀.card ≤ w.w_star then A₀ else w.K_star \ A₀
  have hA_sub : A ⊆ w.K_star := by dsimp only [A]; split_ifs; exact hA₀_sub; exact Finset.sdiff_subset
  have hA_card : A.card ≤ w.w_star := by
    have := w.hK_card; have := Finset.card_sdiff_add_card_eq_card hA₀_sub
    dsimp only [A]; split_ifs <;> omega
  have hA_max : ∀ B ⊆ w.K_star, cutScore B ≤ cutScore A := fun B hB => by
    have hle := hA₀_max B (Finset.mem_powerset.mpr hB)
    dsimp only [A]; split_ifs
    · exact hle
    · change cutScore B ≤ cutScore (w.K_star \ A₀)
      have hs := cut_score_symm_mb ctx.G w.K_star A₀
      have hss : w.K_star \ (w.K_star \ A₀) = A₀ := Finset.sdiff_sdiff_eq_self hA₀_sub
      dsimp only [cutScore]; rw [hss, hs]; exact hle
  have hdeg_same : ∀ v ∈ w.K_star,
      2 * ((if v ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj v u)).card ≤
      (w.K_star.filter (fun u => ctx.G.Adj v u)).card := fun v hv => by
    by_cases hvA : v ∈ A
    · simp only [hvA, ↓reduceIte]; exact maxcut_same_le_half_mb ctx.G w.K_star A hA_sub hA_max hvA
    · simp only [hvA, ↓reduceIte]
      exact maxcut_same_le_half_mb ctx.G w.K_star (w.K_star \ A) Finset.sdiff_subset (fun B hB => by
        have hs := cut_score_symm_mb ctx.G w.K_star A
        have hss : w.K_star \ (w.K_star \ A) = A := Finset.sdiff_sdiff_eq_self hA_sub
        rw [hss, hs]; exact hA_max B hB) (Finset.mem_sdiff.mpr ⟨hv, hvA⟩)
  obtain ⟨S, hSA, hS_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left A.card (t - 1))
  let T₀ := A \ S
  have hT₀_card : T₀.card ≤ c := by
    have := Finset.card_sdiff_add_card_eq_card hSA
    dsimp only [c, T₀]; omega
  let B : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ (
      (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨
      ((delIntEdgesList ctx.G ctx.Ks).Adj u v ∧ (u ∈ ctx.X ∨ v ∈ ctx.X)) ∨
      (u ∈ S ∧ v ∈ w.K_star \ A) ∨ (v ∈ S ∧ u ∈ w.K_star \ A))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hd, hX⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl ⟨hd.symm, hX.symm⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h1', h2'⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1', h2'⟩))⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  obtain ⟨cR⟩ := fitBdry_blue_vc_gives_red w hmem ht_pos (B := B)
    (U_B := S) (by rw [hS_card]; exact Nat.min_le_right ..)
    (fun u v ⟨_, h⟩ => by
      rcases h with h1 | ⟨_, hX⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl hX)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1)))
  let J_K1 := Finset.univ.filter (fun i : Fin a.length =>
    ∃ K ∈ w.Ks₁, ∃ j : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
  have hJK1 : J_K1.card ≤ w.W₁ := card_stars_using_Ks_le_fb cR w.Ks₁
  let B_verts := w.K_star.filter (fun v => 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree v)
  have hBv_card : B_verts.card ≤ w.b_star := by
    calc B_verts.card = ∑ _v ∈ B_verts, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ B_verts, (delIntEdgesList ctx.G ctx.Ks).degree v :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
      _ ≤ ∑ v ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree v :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ ≤ w.b_star := w.hbstar_deg
  obtain ⟨hdeg_eq_K, _, _, _⟩ := fitBdry_K_deg_props ctx w.hK
  set I_hi := Finset.Icc (ctx.D / 2 + 1) (ctx.D - 1)
  set I_bad := I_hi.filter (fun h => 2 * h ≤ ctx.D + w.b_star)
  have hper : ∀ h ∈ I_hi,
      countGe (a.drop w.W₁) h ≤ c + (if 2 * h ≤ ctx.D + w.b_star then w.b_star else 0) + z h := by
    intro h hh
    have hh_Icc : h ∈ Finset.Icc 2 ctx.D := Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩
    have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh_Icc).1
    have h2h : ctx.D < 2 * h := by have := (Finset.mem_Icc.mp hh).1; omega
    have htz := htau h hh_Icc
    let J_all := Finset.univ.filter (fun i : Fin a.length => h ≤ a[i])
    let J_good := J_all \ J_K1
    have hJg_ge : countGe (a.drop w.W₁) h ≤ J_good.card := by
      have h1 := Finset.card_sdiff_add_card_inter J_all J_K1
      have h2 : (J_all ∩ J_K1).card ≤ J_K1.card := Finset.card_le_card Finset.inter_subset_right
      have hall : J_all.card = countGe a h := (countGe_eq_card_fin a h).symm
      have hdrop : countGe (a.drop w.W₁) h = countGe a h - w.W₁ :=
        ns_countGe_drop_antitone ha_val.2.2 w.W₁ h
      dsimp only [J_good]; omega
    let HitSet : Finset (Fin ctx.N) := if 2 * h ≤ ctx.D + w.b_star then T₀ ∪ B_verts else T₀
    let J_T := J_good.filter (fun i => ∃ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∈ HitSet)
    let J_H := J_good \ J_T
    have hJT_card : J_T.card ≤ c + (if 2 * h ≤ ctx.D + w.b_star then w.b_star else 0) := by
      have h1 := card_stars_hitting_set_le_fb hNpos cR J_T HitSet (fun _ hi => (Finset.mem_filter.mp hi).2)
      dsimp only [HitSet] at h1
      split_ifs at h1 ⊢
      · have hu := Finset.card_union_le T₀ B_verts; omega
      · omega
    have hJH_out : ∀ i ∈ J_H, cR ⟨i, 0⟩ ∉ w.K_star := by
      intro i hi h0K
      have hig := (Finset.mem_sdiff.mp hi).1
      have hai_ge : h ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hig).1).2
      have hnotHit : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ HitSet := fun j hj =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hig, j, hj⟩)
      have hnotT : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ T₀ := fun j hj => by
        apply hnotHit j; dsimp only [HitSet]; split_ifs
        · exact Finset.mem_union_left _ hj
        · exact hj
      let x := cR ⟨i, 0⟩
      let L := (Finset.univ : Finset (Fin a[i])).image (fun j : Fin a[i] => cR ⟨i, j.succ⟩)
      have hL_card : h ≤ L.card := by
        have hinj : Function.Injective (fun j : Fin a[i] => cR ⟨i, j.succ⟩) := fun j₁ j₂ heq =>
          Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cR.injective heq)).2)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        exact hai_ge
      have hsame_mem : ∀ j : Fin a[i], cR ⟨i, j.succ⟩ ∈ w.K_star →
          cR ⟨i, j.succ⟩ ∈ (if x ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj x u) := by
        intro j hyK
        have hRadj : (ctx.G \ B).Adj x (cR ⟨i, j.succ⟩) :=
          cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        refine Finset.mem_filter.mpr ⟨?_, hRadj.1⟩
        by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]
          have hxS : x ∈ S := by by_contra hnot; exact hnotT 0 (Finset.mem_sdiff.mpr ⟨hxA, hnot⟩)
          by_contra hyA
          exact hRadj.2 ⟨hRadj.1, Or.inr (Or.inr (Or.inl ⟨hxS, Finset.mem_sdiff.mpr ⟨hyK, hyA⟩⟩))⟩
        · simp only [hxA, ↓reduceIte]
          have hxB : x ∈ w.K_star \ A := Finset.mem_sdiff.mpr ⟨h0K, hxA⟩
          refine Finset.mem_sdiff.mpr ⟨hyK, fun hyA => ?_⟩
          have hyS : cR ⟨i, j.succ⟩ ∈ S := by
            by_contra hnot; exact hnotT j.succ (Finset.mem_sdiff.mpr ⟨hyA, hnot⟩)
          exact hRadj.2 ⟨hRadj.1, Or.inr (Or.inr (Or.inr ⟨hyS, hxB⟩))⟩
      have hout_mem : ∀ j : Fin a[i], cR ⟨i, j.succ⟩ ∉ w.K_star →
          cR ⟨i, j.succ⟩ ∈ (delIntEdgesList ctx.G ctx.Ks).neighborFinset x := by
        intro j hnotK
        have hRadj : (ctx.G \ B).Adj x (cR ⟨i, j.succ⟩) :=
          cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hRadj.1, fun K hKm hboth => ?_⟩)
        by_cases hKe : K = w.K_star
        · exact hnotK (hKe ▸ hboth.2)
        · exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm w.hK hKe) hboth.1 h0K
      have hL_sub : L ⊆ ((if x ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj x u)) ∪
          (delIntEdgesList ctx.G ctx.Ks).neighborFinset x := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        by_cases hyK : cR ⟨i, j.succ⟩ ∈ w.K_star
        · exact Finset.mem_union_left _ (hsame_mem j hyK)
        · exact Finset.mem_union_right _ (hout_mem j hyK)
      have hL_le := le_trans (Finset.card_le_card hL_sub) (Finset.card_union_le ..)
      rw [(delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree] at hL_le
      have hdin := hdeg_eq_K x h0K
      have hds := hdeg_same x h0K
      change degIn ctx.G w.K_star x + (delIntEdgesList ctx.G ctx.Ks).degree x = ctx.D at hdin
      have hdin_eq : (w.K_star.filter (fun u => ctx.G.Adj x u)).card = degIn ctx.G w.K_star x := rfl
      rw [hdin_eq] at hds
      by_cases hbad : 2 * h ≤ ctx.D + w.b_star
      · have hx_bd0 : (delIntEdgesList ctx.G ctx.Ks).degree x = 0 := by
          by_contra hne
          have hpos : 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree x := by omega
          have hm : x ∈ HitSet := by
            dsimp only [HitSet]; rw [if_pos hbad]
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h0K, hpos⟩)
          exact hnotHit 0 hm
        omega
      · have hdb_le : (delIntEdgesList ctx.G ctx.Ks).degree x ≤ w.b_star :=
          le_trans (Finset.single_le_sum (f := fun v => (delIntEdgesList ctx.G ctx.Ks).degree v)
            (fun _ _ => Nat.zero_le _) h0K) w.hbstar_deg
        omega
    have hJH_H : ∀ i ∈ J_H, ∀ j : Fin a[i], ctx.H.Adj (cR ⟨i, 0⟩) (cR ⟨i, j.succ⟩) := by
      intro i hi j
      have hig := (Finset.mem_sdiff.mp hi).1
      have hnoK1 : ¬ ∃ K ∈ w.Ks₁, ∃ l : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K :=
        (Finset.mem_sdiff.mp hig).2 ∘ (fun hex => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
      have hRadj : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, j.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj (cR ⟨i, 0⟩) (cR ⟨i, j.succ⟩) := by
        refine (delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hRadj.1, fun K hKm hboth => ?_⟩
        by_cases hKe : K = w.K_star
        · exact hJH_out i hi (hKe ▸ hboth.1)
        · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
            Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
          by_cases h1 : K ∈ w.Ks₁
          · exact hnoK1 ⟨K, h1, j, hboth.1, hboth.2⟩
          · exact hRadj.2 ⟨hRadj.1, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, hboth.1, hboth.2⟩⟩
      exact ⟨hdel,
        fun h0X => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl ⟨hdel, Or.inl h0X⟩)⟩,
        fun hjX => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl ⟨hdel, Or.inr hjX⟩)⟩⟩
    have hJH_tau : J_H.card ≤ tauAB ctx.H (h - 1) 0 :=
      disjoint_h_stars_in_H_le_tau_red hNpos hh2 cR J_H
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).2) hJH_H
    have hsp : J_H.card + J_T.card = J_good.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J_good)
    omega
  have hbad_card : 2 * I_bad.card ≤ w.b_star + 1 := by
    have hsub : I_bad ⊆ Finset.Icc (ctx.D / 2 + 1) ((ctx.D + w.b_star) / 2) := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hh1, hh2⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh1).1, by omega⟩
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
  refine ⟨I_bad.card * w.b_star, ?_, ?_⟩
  · calc 2 * (I_bad.card * w.b_star) = (2 * I_bad.card) * w.b_star := by ring
      _ ≤ (w.b_star + 1) * w.b_star := Nat.mul_le_mul_right _ hbad_card
  · have hsum := Finset.sum_le_sum hper
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hIhi_card : I_hi.card = ctx.D - 1 - ctx.D / 2 := by
      dsimp only [I_hi]; rw [Nat.card_Icc]; omega
    have hite : ∑ h ∈ I_hi, (if 2 * h ≤ ctx.D + w.b_star then w.b_star else 0) = I_bad.card * w.b_star := by
      rw [← Finset.sum_filter]; simp [I_bad]
    rw [hIhi_card, hite] at hsum; exact hsum

/-! ### 3. Unified `a'` Packing, `1 ≤ countGe a' D` Closure, and `b₁.length ≤ W₂ + X` Closure -/

set_option maxHeartbeats 400000 in
/-- Unified `a' = a.drop w.W₁` packing + max-cut bundle for both `Z.card ≤ t - 1` and `t ≤ Z.card`. -/
lemma fitBdry_pack_a'_combined_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (ht_le : (b.drop (w.W₂ + ctx.X.card)).length ≤ w.w_star)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hz2 : z 2 = Z.card)
    (htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0 ≤ z h)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin ctx.N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ l0 : Fin l[i], ctx.H.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩)) →
      (∀ i ∈ J, ∃ l0 : Fin (l[i] + 1), c ⟨i, l0⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ l[i])).card ≤ z h) :
    ∃ (S_lo_in S_hi_in z2_eff Z_hi_eff S_H_extra B_hi : ℕ),
      (∑ h ∈ Finset.Icc 2 ctx.D, countGe (a.drop w.W₁) h) =
        S_lo_in + S_hi_in + countGe (a.drop w.W₁) ctx.D + S_H_extra ∧
      z2_eff + Z_hi_eff + S_H_extra ≤ ∑ h ∈ Finset.Icc 2 ctx.D, z h ∧
      (ctx.D / 2 + 1) * S_lo_in + (ctx.D / 2 - 1) * (S_hi_in + countGe (a.drop w.W₁) ctx.D) ≤
        (ctx.D / 2 - 1) * (w.w_star + 1 + (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) + w.b_star + z2_eff) ∧
      S_hi_in ≤ (ctx.D - 1 - ctx.D / 2) * (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) + B_hi + Z_hi_eff ∧
      2 * B_hi ≤ (w.b_star + 1) * w.b_star := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hNpos : 0 < ctx.N := by
    have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  set a' := a.drop w.W₁
  set t := (b.drop (w.W₂ + ctx.X.card)).length
  set m := ctx.D / 2
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  obtain ⟨B_hi, hBhi, hmax⟩ := fitBdry_maxcut_a'_hi_sum_ab w hmem ht_pos ht_le z htau
  obtain ⟨Z_used, hZu_sub, hZu_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left Z.card (t - 1))
  obtain ⟨U_K, hUK_sub, hUK_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := t - 1 - Z_used.card) (by omega)
  let U_B := Z_used ∪ U_K
  have hUB_le : U_B.card ≤ t - 1 := le_trans (Finset.card_union_le ..) (by omega)
  let B : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ (
      (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨
      ((delIntEdgesList ctx.G ctx.Ks).Adj u v ∧ (u ∈ ctx.X ∨ v ∈ ctx.X)) ∨
      (u ∈ U_B ∨ v ∈ U_B))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hd, hX⟩ | hU
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl ⟨hd.symm, hX.symm⟩)
      · exact Or.inr (Or.inr hU.symm)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  obtain ⟨cR⟩ := fitBdry_blue_vc_gives_red w hmem ht_pos (B := B) hUB_le
    (fun _ _ ⟨_, h⟩ => by
      rcases h with h1 | ⟨_, hX⟩ | hU
      · exact Or.inl h1
      · exact Or.inr (Or.inl hX)
      · exact Or.inr (Or.inr hU))
  let J_K1 := Finset.univ.filter (fun i : Fin a.length =>
    ∃ K ∈ w.Ks₁, ∃ j : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
  have hJK1 : J_K1.card ≤ w.W₁ := card_stars_using_Ks_le_fb cR w.Ks₁
  let J_rem := Finset.univ \ J_K1
  have hJrem_card : a.length - w.W₁ ≤ J_rem.card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K1)
    rw [Finset.card_univ, Fintype.card_fin] at hs; dsimp only [J_rem]; omega
  let J_K := J_rem.filter (fun i => 2 ≤ a[i] ∧ ∃ j : Fin a[i], cR ⟨i, 0⟩ ∈ w.K_star ∧ cR ⟨i, j.succ⟩ ∈ w.K_star)
  let J_ZH := J_rem.filter (fun i => 2 ≤ a[i] ∧ ¬ (∃ j : Fin a[i], cR ⟨i, 0⟩ ∈ w.K_star ∧ cR ⟨i, j.succ⟩ ∈ w.K_star))
  have hRadj_notU : ∀ i : Fin a.length, ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ U_B := fun i j hj => by
    by_cases hj0 : j.val = 0
    · have h0 : j = 0 := Fin.ext hj0; rw [h0] at hj
      let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha_val i⟩
      have hR : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      exact hR.2 ⟨hR.1, Or.inr (Or.inr (Or.inl hj))⟩
    · let l' : Fin a[i] := ⟨j.val - 1, by omega⟩
      have hl' : j = l'.succ := Fin.ext (by dsimp [l']; omega)
      rw [hl'] at hj
      have hR : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l'.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      exact hR.2 ⟨hR.1, Or.inr (Or.inr (Or.inr hj))⟩
  -- Wait: `J_K` could also fail to catch a `≥ 2` star centered in `w.K_star` all of whose leaves exit `w.K_star`!
  -- Let's define `J_K` instead as `cR ⟨i, 0⟩ ∈ w.K_star ∨ ∃ j, cR ⟨i, j.succ⟩ ∈ w.K_star`?
  -- Wait: in `Gap2CaseIIFitBdryBothMa.lean` L236, why did `∃ j, cB ⟨i, 0⟩ ∈ K_star ∧ cB ⟨i, j.succ⟩ ∈ K_star` work?!
  -- Because if `¬ (∃ j, cR ⟨i, 0⟩ ∈ K_star ∧ cR ⟨i, j.succ⟩ ∈ K_star)`, EVERY edge `(cR ⟨i, 0⟩, cR ⟨i, j.succ⟩)` has AT MOST ONE endpoint in `K_star`, so it IS in `delIntEdgesList G Ks` AND hence in `ctx.H`!!
  have hJZH_adj : ∀ i ∈ J_ZH, ∀ l : Fin a[i], ctx.H.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
    intro i hi l
    rcases Finset.mem_filter.mp hi with ⟨hi_rem, _, hnoK⟩
    have hnoK1 : ¬ ∃ K ∈ w.Ks₁, ∃ j : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K := fun hex =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
    have hR : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) :=
      cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
      refine (delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hR.1, fun K hKm hboth => ?_⟩
      by_cases hKe : K = w.K_star
      · exact hnoK ⟨l, hKe ▸ hboth.1, hKe ▸ hboth.2⟩
      · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
          Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hnoK1 ⟨K, h1, l, hboth.1, hboth.2⟩
        · exact hR.2 ⟨hR.1, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, hboth.1, hboth.2⟩⟩
    exact ⟨hdel,
      fun h0X => hR.2 ⟨hR.1, Or.inr (Or.inl ⟨hdel, Or.inl h0X⟩)⟩,
      fun hlX => hR.2 ⟨hR.1, Or.inr (Or.inl ⟨hdel, Or.inr hlX⟩)⟩⟩
  have hJZH_hit : ∀ i ∈ J_ZH, ∃ l : Fin (a[i] + 1), cR ⟨i, l⟩ ∈ Z \ Z_used := by
    intro i hi
    have hdeg2 : 2 ≤ a[i] := (Finset.mem_filter.mp hi).2.1
    by_contra hno; push Not at hno
    have hnoZ : ∀ l : Fin (a[i] + 1), cR ⟨i, l⟩ ∉ Z := fun l hl =>
      hno l (Finset.mem_sdiff.mpr ⟨hl, fun hzu => hRadj_notU i l (Finset.mem_union_left _ hzu)⟩)
    have hdegH0 : 2 ≤ (deleteVertsEdges ctx.H Z).degree (cR ⟨i, 0⟩) := by
      rw [← (deleteVertsEdges ctx.H Z).card_neighborFinset_eq_degree]
      have hinj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
      calc 2 ≤ a[i] := hdeg2
        _ = ((Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩)).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ ((deleteVertsEdges ctx.H Z).neighborFinset (cR ⟨i, 0⟩)).card :=
            Finset.card_le_card (fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
              exact (mem_neighborFinset ..).mpr ⟨hJZH_adj i hi l, hnoZ 0, hnoZ l.succ⟩)
    have := hH₀_deg (cR ⟨i, 0⟩); omega
  have hJZH_hitZ : ∀ i ∈ J_ZH, ∃ l : Fin (a[i] + 1), cR ⟨i, l⟩ ∈ Z := fun i hi => by
    obtain ⟨l, hl⟩ := hJZH_hit i hi; exact ⟨l, (Finset.mem_sdiff.mp hl).1⟩
  have hJZH_card : J_ZH.card ≤ Z.card - Z_used.card := by
    have h1 := card_stars_hitting_set_le_fb hNpos cR J_ZH (Z \ Z_used) hJZH_hit
    rw [Finset.card_sdiff_of_subset hZu_sub] at h1; exact h1
  have hJZH_D : (J_ZH.filter (fun i => ctx.D ≤ a[i])).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiZH, hDai⟩
    have hdeg_ci : a[i] ≤ ctx.H.degree (cR ⟨i, 0⟩) := by
      rw [← ctx.H.card_neighborFinset_eq_degree]
      have hinj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
      calc a[i] = ((Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩)).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (ctx.H.neighborFinset (cR ⟨i, 0⟩)).card := Finset.card_le_card (fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
              exact (mem_neighborFinset ..).mpr (hJZH_adj i hiZH l))
    have hdeg_H : ctx.H.degree (cR ⟨i, 0⟩) ≤ ctx.D - 1 := ctx.hdegH (cR ⟨i, 0⟩)
    omega
  have hJK_pack : ∑ i ∈ J_K, (a[i] + 1) ≤ (w.K_star.card - U_K.card) + w.b_star := by
    let V_in : Fin a.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => cR ⟨i, j⟩)).filter (· ∈ w.K_star \ U_K)
    let L_out : Fin a.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩)).filter (· ∉ w.K_star)
    have hper : ∀ i ∈ J_K, a[i] + 1 ≤ (V_in i).card + (L_out i).card := fun i hi => by
      have hc0K : cR ⟨i, 0⟩ ∈ w.K_star := by obtain ⟨_, h0, _⟩ := (Finset.mem_filter.mp hi).2.2; exact h0
      have hinj_all : Function.Injective (fun j : Fin (a[i] + 1) => cR ⟨i, j⟩) :=
        fun _ _ heq => eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
      let S_all := (Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => cR ⟨i, j⟩)
      have hcard_all : S_all.card = a[i] + 1 := by
        rw [Finset.card_image_of_injective _ hinj_all, Finset.card_univ, Fintype.card_fin]
      have hsub : S_all ⊆ V_in i ∪ L_out i := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        by_cases hxK : cR ⟨i, j⟩ ∈ w.K_star
        · have hxnotUK : cR ⟨i, j⟩ ∉ U_K := fun huk => hRadj_notU i j (Finset.mem_union_right _ huk)
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, Finset.mem_sdiff.mpr ⟨hxK, hxnotUK⟩⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hxK⟩)
          have hj0 : j.val ≠ 0 := fun h0 => by
            have hj_eq0 : j = 0 := Fin.ext h0; rw [hj_eq0] at hxK; exact hxK hc0K
          let l : Fin a[i] := ⟨j.val - 1, by omega⟩
          have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
          exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hj_eq]⟩
      rw [← hcard_all]
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    have hV_disj : (J_K : Set (Fin a.length)).PairwiseDisjoint V_in := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cR.injective heq)).1.symm
    have hsum_V : ∑ i ∈ J_K, (V_in i).card ≤ w.K_star.card - U_K.card := by
      rw [← Finset.card_sdiff_of_subset hUK_sub, ← Finset.card_biUnion hV_disj]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact (Finset.mem_filter.mp hxi).2)
    have hL_le_deg : ∀ i ∈ J_K, (L_out i).card ≤ (delIntEdgesList ctx.G ctx.Ks).degree (cR ⟨i, 0⟩) := fun i hi => by
      have hc0K : cR ⟨i, 0⟩ ∈ w.K_star := by obtain ⟨_, h0, _⟩ := (Finset.mem_filter.mp hi).2.2; exact h0
      rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun y hy => ?_)
      rcases Finset.mem_filter.mp hy with ⟨hyim, hnotK⟩
      rcases Finset.mem_image.mp hyim with ⟨l, _, rfl⟩
      have hR : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hR.1, fun K hKm hboth => ?_⟩)
      by_cases hKe : K = w.K_star
      · exact hnotK (hKe ▸ hboth.2)
      · exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm w.hK hKe) hboth.1 hc0K
    have hinj_c : Set.InjOn (fun i : Fin a.length => cR ⟨i, 0⟩) (J_K : Set (Fin a.length)) :=
      fun _ _ _ _ h => congrArg Sigma.fst (cR.injective h)
    have him_sub : J_K.image (fun i => cR ⟨i, 0⟩) ⊆ w.K_star := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      obtain ⟨_, h0, _⟩ := (Finset.mem_filter.mp hi).2.2; exact h0
    have hsum_L : ∑ i ∈ J_K, (L_out i).card ≤ w.b_star := by
      calc ∑ i ∈ J_K, (L_out i).card
          ≤ ∑ i ∈ J_K, (delIntEdgesList ctx.G ctx.Ks).degree (cR ⟨i, 0⟩) := Finset.sum_le_sum hL_le_deg
        _ = ∑ x ∈ J_K.image (fun i => cR ⟨i, 0⟩), (delIntEdgesList ctx.G ctx.Ks).degree x :=
            (Finset.sum_image (f := fun x => (delIntEdgesList ctx.G ctx.Ks).degree x) hinj_c).symm
        _ ≤ ∑ x ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree x := Finset.sum_le_sum_of_subset him_sub
        _ ≤ w.b_star := w.hbstar_deg
    calc ∑ i ∈ J_K, (a[i] + 1)
        ≤ ∑ i ∈ J_K, ((V_in i).card + (L_out i).card) := Finset.sum_le_sum hper
      _ = (∑ i ∈ J_K, (V_in i).card) + ∑ i ∈ J_K, (L_out i).card := Finset.sum_add_distrib
      _ ≤ (w.K_star.card - U_K.card) + w.b_star := Nat.add_le_add hsum_V hsum_L
  set f_in : ℕ → ℕ := fun h => (J_K.filter (fun i => h ≤ a[i])).card
  set f_H : ℕ → ℕ := fun h => (J_ZH.filter (fun i => h ≤ a[i])).card
  have hf_in_anti : ∀ h₁ h₂, h₁ ≤ h₂ → f_in h₂ ≤ f_in h₁ := fun h₁ h₂ hle =>
    Finset.card_le_card (fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨h1, h2⟩; exact Finset.mem_filter.mpr ⟨h1, le_trans hle h2⟩)
  have hcov_a' : ∀ h, 2 ≤ h → countGe a' h ≤ f_in h + f_H h := fun h hh2 => by
    have h1 : countGe a' h ≤ (J_rem.filter (fun i => h ≤ a[i])).card :=
      countGe_drop_le_filter_card w.W₁ h J_rem hJrem_card ha_val.2.2
    have hsub : J_rem.filter (fun i => h ≤ a[i]) ⊆
        J_K.filter (fun i => h ≤ a[i]) ∪ J_ZH.filter (fun i => h ≤ a[i]) := by
      intro i hi; rcases Finset.mem_filter.mp hi with ⟨hi_rem, hai⟩
      by_cases hK : ∃ j : Fin a[i], cR ⟨i, 0⟩ ∈ w.K_star ∧ cR ⟨i, j.succ⟩ ∈ w.K_star
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi_rem, by omega, hK⟩, hai⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi_rem, by omega, hK⟩, hai⟩)
    exact le_trans h1 (le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..))
  have hf_in_pack : 3 * f_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, f_in h ≤
      w.w_star + 1 + (w.w_star + 1 - t) + w.b_star + Z_used.card := by
    have hf2 : f_in 2 = J_K.card := by
      dsimp only [f_in]; congr 1
      exact Finset.filter_eq_self.mpr (fun i hi => (Finset.mem_filter.mp hi).2.1)
    have hsum3 : ∑ h ∈ Finset.Icc 3 ctx.D, f_in h ≤ ∑ i ∈ J_K, (a[i] - 2) := by
      have hcomm : ∑ h ∈ Finset.Icc 3 ctx.D, (J_K.filter (fun i => h ≤ a[i])).card =
          ∑ i ∈ J_K, ((Finset.Icc 3 ctx.D).filter (fun h => h ≤ a[i])).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hsub : (Finset.Icc 3 ctx.D).filter (fun h => h ≤ a[i]) ⊆ Finset.Icc 3 a[i] := fun h hh =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
    have h3 : 3 * J_K.card + ∑ i ∈ J_K, (a[i] - 2) = ∑ i ∈ J_K, (a[i] + 1) := by
      have h1 : 3 * J_K.card = ∑ _ ∈ J_K, 3 := by simp [mul_comm]
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by have := (Finset.mem_filter.mp hi).2.1; omega)
    rw [hf2]; omega
  set X_in : ℕ → ℕ := fun h => min (countGe a' h) (f_in h)
  set X_H : ℕ → ℕ := fun h => countGe a' h - X_in h
  have hsplit : ∀ h ∈ Finset.Icc 2 ctx.D, countGe a' h = X_in h + X_H h := fun h _ => by
    dsimp only [X_in, X_H]; omega
  have hX_anti : ∀ h₁ h₂, 2 ≤ h₁ → h₁ ≤ h₂ → X_in h₂ ≤ X_in h₁ := fun h₁ h₂ _ h12 =>
    min_le_min (countGe_antitone_val a' h12) (hf_in_anti h₁ h₂ h12)
  have hXH2 : X_H 2 ≤ Z.card - Z_used.card := by
    have h2 := hcov_a' 2 le_rfl
    have hfH2 : f_H 2 ≤ J_ZH.card := Finset.card_le_card (Finset.filter_subset ..)
    dsimp only [X_in, X_H]; omega
  have hXHz : ∀ h ∈ Finset.Icc 2 ctx.D, X_H h ≤ z h := fun h hh => by
    have hc := hcov_a' h (Finset.mem_Icc.mp hh).1
    have hfz := hhit_le_z a _ cR J_ZH hJZH_adj hJZH_hitZ h hh
    dsimp only [X_in, X_H, f_H] at *; omega
  have hXHD : X_H ctx.D = 0 := by
    have hc := hcov_a' ctx.D (by omega)
    dsimp only [X_in, X_H, f_H] at *; omega
  have hpack3 : 3 * X_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, X_in h ≤
      w.w_star + 1 + (w.w_star + 1 - t) + w.b_star + Z_used.card := by
    have hXle : ∀ h, X_in h ≤ f_in h := fun _ => min_le_right ..
    have hsum_le : ∑ h ∈ Finset.Icc 3 ctx.D, X_in h ≤ ∑ h ∈ Finset.Icc 3 ctx.D, f_in h :=
      Finset.sum_le_sum (fun h _ => hXle h)
    have h2_le := hXle 2
    omega
  have hsplit_2D : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 ctx.D, f h =
      (∑ h ∈ Finset.Icc 2 m, f h) + (∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), f h) + f ctx.D := by
    intro f
    have hu1 : Finset.Icc 2 ctx.D = Finset.Icc 2 m ∪ Finset.Icc (m + 1) ctx.D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) ctx.D) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hu2 : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : ctx.D ∉ Finset.Icc (m + 1) (ctx.D - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hu1, Finset.sum_union hd1, hu2, Finset.sum_insert hnot]; omega
  have hsplit_m1D : ∑ h ∈ Finset.Icc (m + 1) ctx.D, X_in h =
      (∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), X_in h) + X_in ctx.D := by
    have hu2 : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : ctx.D ∉ Finset.Icc (m + 1) (ctx.D - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hu2, Finset.sum_insert hnot]; omega
  have hanti := antitone_pack_weight_le hD5 X_in hX_anti
  rw [hsplit_m1D] at hanti
  have hXinD : X_in ctx.D = countGe a' ctx.D := by
    have := hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩); omega
  rw [hXinD] at hanti
  set S_lo_in := ∑ h ∈ Finset.Icc 2 m, X_in h
  set S_hi_in := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), X_in h
  set S_lo_H := ∑ h ∈ Finset.Icc 2 m, X_H h
  set S_hi_H := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), X_H h
  set Z_hi := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), z h
  have hShi_H_le : S_hi_H ≤ Z_hi := Finset.sum_le_sum (fun h hh =>
    hXHz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega,
      by have := (Finset.mem_Icc.mp hh).2; omega⟩))
  have hShi_eq : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe a' h = S_hi_in + S_hi_H := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h hh => hsplit h (Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
  have hSlo_eq : ∑ h ∈ Finset.Icc 2 m, countGe a' h = S_lo_in + S_lo_H := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h hh => hsplit h (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
  have hSlo_H_le : Z_used.card + S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h := by
    have hu : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : 2 ∉ Finset.Icc 3 m := by simp only [Finset.mem_Icc]; omega
    have h3m : ∑ h ∈ Finset.Icc 3 m, X_H h ≤ ∑ h ∈ Finset.Icc 3 m, z h :=
      Finset.sum_le_sum (fun h hh => hXHz h (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
    have hZu_le_Z : Z_used.card ≤ Z.card := Finset.card_le_card hZu_sub
    dsimp only [S_lo_H]
    rw [hu, Finset.sum_insert hnot2, Finset.sum_insert hnot2]; omega
  refine ⟨S_lo_in, S_hi_in, Z_used.card, Z_hi - S_hi_H, S_lo_H + S_hi_H, B_hi, ?_, ?_, ?_, ?_, hBhi⟩
  · rw [hsplit_2D, hSlo_eq, hShi_eq]; omega
  · rw [hsplit_2D z]; omega
  · exact le_trans hanti (Nat.mul_le_mul_left _ hpack3)
  · rw [hShi_eq] at hmax; dsimp only [m, a', t] at hmax ⊢; omega

/-- Closes `ctx.Goal` for `Mb` when `1 ≤ countGe w.a' ctx.D` and `hMb_full` holds. -/
theorem fitBdry_k0_bothFit_Mb_xD_pos {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hMb : ∀ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h)
    (hxD1 : 1 ≤ countGe w.a' ctx.D) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hKb := ctx.hK_bounds w.hK
  have hDb_par := (ctx.hcomp w.K_star w.hK).hb_par
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
  have ht_le : w.b'.length ≤ w.w_star := by omega
  have h6xD : 6 * countGe w.a' ctx.D ≤ 2 * w.w_star + 1 := by
    rw [← hKcard]
    have hsum : w.a'.sum = w.a'.length + excessSum w.a' := list_sum_eq_len_add_excessSum w.ha'
    have hge : ctx.D * countGe w.a' ctx.D ≤ w.a'.sum := by
      have h1 : ∀ l : List ℕ, ctx.D * countGe l ctx.D ≤ l.sum := by
        intro l; induction l with
        | nil => simp [countGe]
        | cons x xs ih =>
          unfold countGe at ih ⊢; rw [List.filter_cons, List.sum_cons]
          by_cases hx : ctx.D ≤ x
          · simp only [decide_eq_true hx, ↓reduceIte, List.length_cons, Nat.mul_add, mul_one]; omega
          · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]; omega
      exact h1 w.a'
    have hlen : countGe w.a' ctx.D ≤ w.a'.length := by unfold countGe; exact List.length_filter_le ..
    have h5 : 5 * countGe w.a' ctx.D ≤ ctx.D * countGe w.a' ctx.D := Nat.mul_le_mul_right _ hD5
    omega
  obtain ⟨_, hdeg4, hdef, hsum_deg⟩ := fitBdry_K_deg_props ctx w.hK
  obtain ⟨U_dom, hUdom_sub, hUdom_dom, hUdom_card⟩ :=
    exists_dom_set_deg5 ctx.G w.K_star w.b_star hdeg4 hdef
  have ht_le_Udom : w.b'.length ≤ U_dom.card := by
    by_contra hlt; push Not at hlt
    have h0 := dominating_kills_top_star_symm (by omega) ctx.hdegG w.ha w.hb w.hArr
      w.hK w.hKs₁ ctx.hdegH hUdom_sub hUdom_dom hlt
    change countGe w.a' ctx.D = 0 at h0; omega
  have hdom : 1000000 * w.b'.length ≤ 417649 * (2 * w.w_star + 1) + 50421 * w.b_star := by
    rw [← hKcard]; exact le_trans (Nat.mul_le_mul_left _ ht_le_Udom) hUdom_card
  obtain ⟨U_pdom, hUp_sub, hUp_unc, hUp_card⟩ :=
    exists_partial_dom_set_deg5 ctx.G w.K_star w.b_star hsum_deg hxD1 (by rw [hKcard]; exact h6xD)
  have ht_le_Up : w.b'.length ≤ U_pdom.card := by
    by_contra hlt; push Not at hlt
    exact partial_dom_kills_top_star_red (by omega) ctx.hdegG w.ha w.hb w.hArr
      w.hKs₁ ctx.hdegH hUp_sub hlt hUp_unc
  have hpdom : 360 * w.b'.length + 360 * countGe w.a' ctx.D ≤
      149 * (2 * w.w_star + 1) + 48 * w.b_star + 360 := by
    rw [← hKcard]; have := Nat.mul_le_mul_left 360 ht_le_Up; omega
  obtain ⟨Z, z, hH₀_deg, _, hz2, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0 ≤ z h := fun h hh =>
    htau_all h hh (h - 1) 0 (by omega) (Or.inr (Or.inl rfl))
  obtain ⟨S_lo_in, S_hi_in, z2_eff, Z_hi_eff, S_H_extra, B_hi,
      hsum_a', hz_sum, hpack, hmax, hBhi⟩ :=
    fitBdry_pack_a'_combined_ab w w.hmem ht_pos ht_le Z z hH₀_deg hz2 htau hhit_le_z
  change (∑ h ∈ Finset.Icc 2 ctx.D, countGe w.a' h) =
    S_lo_in + S_hi_in + countGe w.a' ctx.D + S_H_extra at hsum_a'
  change (ctx.D / 2 + 1) * S_lo_in + (ctx.D / 2 - 1) * (S_hi_in + countGe w.a' ctx.D) ≤
    (ctx.D / 2 - 1) * (w.w_star + 1 + (w.w_star + 1 - w.b'.length) + w.b_star + z2_eff) at hpack
  change S_hi_in ≤ (ctx.D - 1 - ctx.D / 2) * (w.w_star + 1 - w.b'.length) + B_hi + Z_hi_eff at hmax
  have harith := fitBdry_k0_bothFit_yD_pos_arith hD5 (by omega) hKb.1 hDb_par (by omega)
    ht_pos ht_le hxD1 h6xD hdom hpdom hpack hmax hBhi
  have hsum_2D : ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h ≤
      (ctx.D - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
    have h1 := Finset.sum_le_sum hMb
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h1
    have hcard : ctx.D + 1 - 2 = ctx.D - 1 := by omega
    rw [hcard] at h1; omega
  have hW1 := fitBdry_W1_le_add_Z_eH0 ctx Z
  have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
    have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu, Finset.sum_insert (by simp)]
  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
    have hDmul : ctx.Δ + (ctx.D - 1) * ctx.Δ = ctx.D * ctx.Δ := by
      calc ctx.Δ + (ctx.D - 1) * ctx.Δ = (1 + (ctx.D - 1)) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
    rw [hsplit1D]; omega
  have hneed := ctx.hneed
  have he_tot := ctx.he_tot
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
  omega

end Erdos561
