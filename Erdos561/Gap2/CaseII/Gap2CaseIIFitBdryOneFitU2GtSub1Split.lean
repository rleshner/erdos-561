module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtSub1Wire

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma sub1_layer2_dichotomy (S : Sub1Ctx) (z : ℕ → ℕ)
    (htau_le_z : ∀ h ∈ Finset.Icc 2 S.ctx.D, ∀ α β, α + β = h - 1 →
      (α = 0 ∨ β = 0 ∨ Even α ∧ Even β) → tauAB S.ctx.H α β ≤ z h) :
    (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2 ∨
    (IsZOCovered S.ctx 2 ∧ layerW S.ctx.F 2 - S.ctx.Δ ≤ z 2 ∧
      (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.b'.length + countGe S.w.a' 2 ∧
      S.w.w_star + 2 ≤ S.w.a'.length + countGe S.w.b' 3) := by
  have hD5 := S.ctx.hD5
  by_cases hf2 : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2
  · exact Or.inl hf2
  · right
    have h2_ZO : IsZOCovered S.ctx 2 := by
      by_contra hnot2
      have hpos2 : S.ctx.Δ < layerW S.ctx.F 2 := by
        by_contra hle; exact hnot2 ⟨0, 1, rfl, Or.inl rfl, by omega⟩
      obtain ⟨U2, V2, hU2, hV2, hUV2, hle2⟩ :=
        fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot2
      have hU1 : U2 = 1 := by omega
      have hV2' : V2 = 2 := by omega
      rw [hU1, hV2', countGe_one_eq_length S.w.ha'] at hle2
      have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
      omega
    have hf2z : layerW S.ctx.F 2 - S.ctx.Δ ≤ z 2 := by
      rcases h2_ZO with ⟨α, β, hsum, hzo, hle⟩
      have := htau_le_z 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) α β hsum hzo; omega
    have hf2_21 : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.b'.length + countGe S.w.a' 2 := by
      by_cases hpos2 : S.ctx.Δ < layerW S.ctx.F 2
      · obtain ⟨U2, V2, hU2, hV2, hUV2, hle2⟩ :=
          fitBdry_k0_UV_le S.w S.htop.hk0 (by decide : 1 ≤ 2) (by omega)
        have hcases : (U2 = 1 ∧ V2 = 2) ∨ (U2 = 2 ∧ V2 = 1) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [countGe_one_eq_length S.w.ha'] at hle2
          have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
          omega
        · rw [countGe_one_eq_length S.w.hb'] at hle2; omega
      · have := S.ht_gt; omega
    have hh₀3 : 3 ≤ S.h₀ := by
      have := S.w.hh_bounds.1; by_contra hlt; exact S.hnotZO₀ ((by omega : S.h₀ = 2) ▸ h2_ZO)
    have hWh₀ := S.w.hWh_sub_Δ.1
    have hWh₀_gt : S.ctx.Δ < layerW S.ctx.F S.h₀ := by
      by_contra hle; exact S.hnotZO₀ ⟨0, S.h₀ - 1, by omega, Or.inl rfl, by omega⟩
    have hv_eq : S.w.v = S.h₀ := by have := S.w.huv; have := S.hu1; omega
    have hx_len : S.w.x_u = S.w.a'.length := by
      dsimp only [TrappedWitness.x_u]; rw [S.hu1, countGe_one_eq_length S.w.ha']
    have hy_ant : S.w.y_v ≤ countGe S.w.b' 3 := by
      dsimp only [TrappedWitness.y_v]; rw [hv_eq]; exact countGe_antitone_nat S.w.b' hh₀3
    exact ⟨h2_ZO, hf2z, hf2_21, by omega⟩

lemma sub1_layer3_trichotomy (S : Sub1Ctx) (z : ℕ → ℕ)
    (htau_le_z : ∀ h ∈ Finset.Icc 2 S.ctx.D, ∀ α β, α + β = h - 1 →
      (α = 0 ∨ β = 0 ∨ Even α ∧ Even β) → tauAB S.ctx.H α β ≤ z h) :
    (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 2 ∨
    (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 3 ∨
    (IsZOCovered S.ctx 3 ∧ layerW S.ctx.F 3 - S.ctx.Δ ≤ z 3 ∧
      (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + S.w.b'.length ∧
      ((layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2 ∨
        (S.w.w_star + 2 ≤ S.w.a'.length + countGe S.w.b' 4 ∧ S.h₀ ∈ Finset.Icc 4 S.ctx.D))) := by
  have hD5 := S.ctx.hD5
  by_cases hZO3 : IsZOCovered S.ctx 3
  · have hZO3' := hZO3
    rcases hZO3 with ⟨α, β, hsum, hzo, hle⟩
    have hf3z : layerW S.ctx.F 3 - S.ctx.Δ ≤ z 3 := by
      have := htau_le_z 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) α β hsum hzo; omega
    have hsy4_or : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2 ∨
        (S.w.w_star + 2 ≤ S.w.a'.length + countGe S.w.b' 4 ∧ S.h₀ ∈ Finset.Icc 4 S.ctx.D) := by
      rcases sub1_layer2_dichotomy S z htau_le_z with hf2 | ⟨h2_ZO, _, _, _⟩
      · exact Or.inl hf2
      · right
        have hh₀4 : 4 ≤ S.h₀ := by
          have := S.w.hh_bounds.1
          by_contra hlt
          have h23 : S.h₀ = 2 ∨ S.h₀ = 3 := by omega
          rcases h23 with heq | heq
          · exact S.hnotZO₀ (heq ▸ h2_ZO)
          · exact S.hnotZO₀ (heq ▸ ⟨α, β, hsum, hzo, hle⟩)
        have hWh₀ := S.w.hWh_sub_Δ.1
        have hWh₀_gt : S.ctx.Δ < layerW S.ctx.F S.h₀ := by
          by_contra hle0; exact S.hnotZO₀ ⟨0, S.h₀ - 1, by omega, Or.inl rfl, by omega⟩
        have hv_eq : S.w.v = S.h₀ := by have := S.w.huv; have := S.hu1; omega
        have hx_len : S.w.x_u = S.w.a'.length := by
          dsimp only [TrappedWitness.x_u]; rw [S.hu1, countGe_one_eq_length S.w.ha']
        have hy_ant : S.w.y_v ≤ countGe S.w.b' 4 := by
          dsimp only [TrappedWitness.y_v]; rw [hv_eq]; exact countGe_antitone_nat S.w.b' hh₀4
        exact ⟨by omega, Finset.mem_Icc.mpr ⟨hh₀4, S.w.hh_bounds.2⟩⟩
    by_cases hpos3 : S.ctx.Δ < layerW S.ctx.F 3
    · obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
        fitBdry_k0_UV_le S.w S.htop.hk0 (by decide : 1 ≤ 3) (by omega)
      have hcases : (U3 = 1 ∧ V3 = 3) ∨ (U3 = 2 ∧ V3 = 2) ∨ (U3 = 3 ∧ V3 = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [countGe_one_eq_length S.w.ha'] at hle3
        have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
        exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
      · rw [countGe_one_eq_length S.w.hb'] at hle3
        exact Or.inr (Or.inr ⟨hZO3', hf3z, by omega, hsy4_or⟩)
    · have := S.ht_gt
      exact Or.inr (Or.inr ⟨hZO3', hf3z, by omega, hsy4_or⟩)
  · have hpos3 : S.ctx.Δ < layerW S.ctx.F 3 := by
      by_contra hle; exact hZO3 ⟨0, 2, rfl, Or.inl rfl, by omega⟩
    obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
      fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) hZO3
    by_cases hU1 : U3 = 1
    · have hV3' : V3 = 3 := by omega
      rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3
      have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
      exact Or.inr (Or.inl (by omega))
    · have hU2 : U3 = 2 := by omega
      have hV2 : V3 = 2 := by omega
      rw [hU2, hV2] at hle3
      exact Or.inl (by omega)

lemma sub1_layer_sum_ineqs (S : Sub1Ctx) (Z : Finset (Fin S.ctx.N)) (z : ℕ → ℕ)
    (T₄ M₄ : Finset ℕ) (hT4_sub : T₄ ⊆ Finset.Icc 4 S.ctx.D) (hM4_sub : M₄ ⊆ Finset.Icc 4 S.ctx.D)
    (hdisj_TM : Disjoint T₄ M₄)
    (hT4_ss : ∀ h ∈ T₄, layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1))
    (hZO_outside : ∀ h ∈ Finset.Icc 4 S.ctx.D, h ∉ T₄ → h ∉ M₄ → IsZOCovered S.ctx h)
    (hz2_eq : z 2 = Z.card)
    (he_peel : (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card +
      (∑ h ∈ Finset.Icc 2 S.ctx.D, z h) = S.ctx.H.edgeSet.ncard)
    (htau_le_z : ∀ h ∈ Finset.Icc 2 S.ctx.D, ∀ α β, α + β = h - 1 →
      (α = 0 ∨ β = 0 ∨ Even α ∧ Even β) → tauAB S.ctx.H α β ≤ z h)
    (hE_gt : S.ctx.D * S.ctx.Δ + S.ctx.Bonus + S.ctx.H.edgeSet.ncard <
      ∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h) :
    Z.card + z 3 + (∑ h ∈ T₄, z h) + S.ctx.Bonus + T₄.card * (S.w.w_star + 1 - S.w.a'.length) <
      (layerW S.ctx.F 2 - S.ctx.Δ) + (layerW S.ctx.F 3 - S.ctx.Δ) +
        (∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ)) + (∑ h ∈ T₄, countGe S.w.b' h) ∧
    (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 + (∑ h ∈ T₄, z h) + S.ctx.Bonus +
      S.w.w_star + 1 + T₄.card * (S.w.w_star + 1 - S.w.a'.length) <
      S.w.a'.length + S.w.b'.length + (layerW S.ctx.F 2 - S.ctx.Δ) +
        (layerW S.ctx.F 3 - S.ctx.Δ) + (∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ)) +
        (∑ h ∈ T₄, countGe S.w.b' h) := by
  have hD5 := S.ctx.hD5
  have hsEa := S.hsEa
  have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
  have hs_le : S.w.a'.length ≤ S.w.w_star := by omega
  set U₄ := Finset.Icc 4 S.ctx.D \ (T₄ ∪ M₄) with hU4_def
  have hTM_sub : T₄ ∪ M₄ ⊆ Finset.Icc 4 S.ctx.D := Finset.union_subset hT4_sub hM4_sub
  have hsum_T4 : (∑ h ∈ T₄, layerW S.ctx.F h) + T₄.card * (S.w.w_star + 1 - S.w.a'.length) ≤
      T₄.card * S.ctx.Δ + ∑ h ∈ T₄, countGe S.w.b' h := by
    have hper : ∀ h ∈ T₄, layerW S.ctx.F h + (S.w.w_star + 1 - S.w.a'.length) ≤
        S.ctx.Δ + countGe S.w.b' h := fun h hh => by
      have h1 := hT4_ss h hh
      omega
    calc (∑ h ∈ T₄, layerW S.ctx.F h) + T₄.card * (S.w.w_star + 1 - S.w.a'.length)
        = ∑ h ∈ T₄, (layerW S.ctx.F h + (S.w.w_star + 1 - S.w.a'.length)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ h ∈ T₄, (S.ctx.Δ + countGe S.w.b' h) := Finset.sum_le_sum hper
      _ = T₄.card * S.ctx.Δ + ∑ h ∈ T₄, countGe S.w.b' h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsum_U4 : ∑ h ∈ U₄, layerW S.ctx.F h ≤ U₄.card * S.ctx.Δ + ∑ h ∈ U₄, z h := by
    have hper : ∀ h ∈ U₄, layerW S.ctx.F h ≤ S.ctx.Δ + z h := fun h hh => by
      rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotTM⟩
      have hZO := hZO_outside h hhI (fun hT => hnotTM (Finset.mem_union_left _ hT))
        (fun hM => hnotTM (Finset.mem_union_right _ hM))
      rcases hZO with ⟨α, β, hsum, hzo, hle⟩
      have hh2 : h ∈ Finset.Icc 2 S.ctx.D :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhI).1; omega, (Finset.mem_Icc.mp hhI).2⟩
      exact le_trans hle (Nat.add_le_add_left (htau_le_z h hh2 α β hsum hzo) _)
    calc ∑ h ∈ U₄, layerW S.ctx.F h
        ≤ ∑ h ∈ U₄, (S.ctx.Δ + z h) := Finset.sum_le_sum hper
      _ = U₄.card * S.ctx.Δ + ∑ h ∈ U₄, z h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsum_M4 : ∑ h ∈ M₄, layerW S.ctx.F h ≤
      M₄.card * S.ctx.Δ + ∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ) := by
    calc ∑ h ∈ M₄, layerW S.ctx.F h
        ≤ ∑ h ∈ M₄, (S.ctx.Δ + (layerW S.ctx.F h - S.ctx.Δ)) :=
            Finset.sum_le_sum (fun _ _ => by omega)
      _ = M₄.card * S.ctx.Δ + ∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsplit_4 : ∑ h ∈ Finset.Icc 4 S.ctx.D, layerW S.ctx.F h =
      (∑ h ∈ T₄, layerW S.ctx.F h) + (∑ h ∈ M₄, layerW S.ctx.F h) + ∑ h ∈ U₄, layerW S.ctx.F h := by
    have h1 := Finset.sum_sdiff (f := fun h => layerW S.ctx.F h) hTM_sub
    rw [← hU4_def, Finset.sum_union hdisj_TM] at h1; omega
  have hcard_4 : T₄.card + M₄.card + U₄.card = S.ctx.D - 3 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hTM_sub
    rw [← hU4_def, Finset.card_union_of_disjoint hdisj_TM, Nat.card_Icc] at h1; omega
  have hsplit_1 : ∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h =
      layerW S.ctx.F 1 + layerW S.ctx.F 2 + layerW S.ctx.F 3 +
        ∑ h ∈ Finset.Icc 4 S.ctx.D, layerW S.ctx.F h := by
    have h1 : Finset.Icc 1 S.ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 S.ctx.D))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
  have hpeel_split : (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 +
      (∑ h ∈ T₄, z h) + ∑ h ∈ U₄, z h ≤ S.ctx.H.edgeSet.ncard := by
    have h2 : ∑ h ∈ Finset.Icc 2 S.ctx.D, z h = z 2 + z 3 + ∑ h ∈ Finset.Icc 4 S.ctx.D, z h := by
      have hI : Finset.Icc 2 S.ctx.D = insert 2 (insert 3 (Finset.Icc 4 S.ctx.D)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have h4 := Finset.sum_sdiff (f := z) hTM_sub
    rw [← hU4_def, Finset.sum_union hdisj_TM] at h4
    have hM0 : 0 ≤ ∑ h ∈ M₄, z h := Nat.zero_le _
    linarith only [he_peel, hz2_eq, h2, h4, hM0]
  have hD_mul : S.ctx.D * S.ctx.Δ = 3 * S.ctx.Δ + (T₄.card * S.ctx.Δ + M₄.card * S.ctx.Δ + U₄.card * S.ctx.Δ) := by
    have : S.ctx.D = 3 + (T₄.card + M₄.card + U₄.card) := by omega
    rw [this]; ring
  have hf2_le : layerW S.ctx.F 2 ≤ S.ctx.Δ + (layerW S.ctx.F 2 - S.ctx.Δ) := by omega
  have hf3_le : layerW S.ctx.F 3 ≤ S.ctx.Δ + (layerW S.ctx.F 3 - S.ctx.Δ) := by omega
  have hW1 := fitBdry_k0_W1_le S.w S.htop.hk0
  have hf1_H0 : layerW S.ctx.F 1 ≤ S.ctx.Δ + (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card := by
    have := fitBdry_f1_le_Z_H0 S.ctx Z; omega
  have hW1' : layerW S.ctx.F 1 + S.w.w_star + 1 ≤ S.ctx.Δ + S.w.a'.length + S.w.b'.length := by omega
  exact ⟨by linarith only [hE_gt, hD_mul, hsplit_1, hsplit_4, hf1_H0, hf2_le, hf3_le,
      hsum_T4, hsum_M4, hsum_U4, hpeel_split],
    by linarith only [hE_gt, hD_mul, hsplit_1, hsplit_4, hW1', hf2_le, hf3_le,
      hsum_T4, hsum_M4, hsum_U4, hpeel_split]⟩

end Erdos561
