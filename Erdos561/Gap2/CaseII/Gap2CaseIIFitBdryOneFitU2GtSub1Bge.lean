module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtSub1Wire

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma nat_zt2_split {t w_star x2 y2 z2 b_star : ℕ}
    (ht : w_star + 1 ≤ t) (hx : 1 ≤ x2) (hb : 2 * x2 ≤ b_star + 2)
    (h : 2 * (t - w_star + x2 - 1) + (y2 - z2) ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1))) :
    2 * t + 4 * x2 + y2 ≤ 2 * w_star + 5 + b_star + 3 * z2 ∧
    2 * t + 4 * x2 ≤ 2 * w_star + 5 + b_star + 2 * z2 := by omega

private lemma nat_s11_bstar_ge {w_star b_star x2 y2 tau11 : ℕ}
    (hx : x2 ≤ 2 * w_star + 1) (hb : x2 ≤ b_star + 1)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11))) :
    x2 ≤ tau11 + 1 ∨ 3 * y2 + 2 * x2 ≤ 2 * w_star + b_star + 3 + 2 * tau11 := by
  by_cases h1 : x2 ≤ tau11 + 1
  · exact Or.inl h1
  · rcases hS11 with hle | hy
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

private lemma tauAB_le_of_le {N : ℕ} (H : SimpleGraph (Fin N)) {α₁ α₂ β₁ β₂ : ℕ}
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) : tauAB H α₂ β₂ ≤ tauAB H α₁ β₁ := by
  obtain ⟨S, ⟨R, hR, hRdeg, hBdeg⟩, hcard⟩ := exists_min_tauAB H α₁ β₁
  rw [← hcard]
  exact Nat.sInf_le ⟨S, rfl, ⟨R, hR, fun v => le_trans (hRdeg v) hα, fun v => le_trans (hBdeg v) hβ⟩⟩

private lemma sub1_bstar_ge_2s_arith
    (w_star b_star s t x2 x3 y2 B e0 z2 z3 tau11 f3 fM : ℕ)
    (h3b : 3 * b_star + 1 ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hx3_le_x2 : x3 ≤ x2) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t) (hb_ge : 2 * s ≤ b_star + 2)
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (_hx2_le_z2 : x2 ≤ z2) (_hs_ZH0 : s ≤ z2 + e0 + 1)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + e0)
    (hZt2 : 2 * (t - w_star + x2 - 1) + (y2 - z2) ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1)))
    (hcopy : (z2 + 2 ≤ s ∧ 2 * s + 2 * t + y2 ≤ 2 * w_star + 3 + b_star + 2 * e0 + 2 * z2) ∨
      (s ≤ z2 + 1 ∧ 3 * s + 2 * t + y2 ≤ 2 * w_star + 4 + b_star + 2 * e0 + 3 * z2))
    (hf3_or : f3 + w_star + 1 ≤ x2 + y2 ∨ (f3 ≤ z3 ∧ f3 + w_star + 1 ≤ x3 + t))
    (hfM_cases : (fM + w_star + 1 ≤ x3 + y2) ∨
      (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ x3 ∧ s + x2 + x3 + x4 + x5 ≤ w_star ∧
        w_star + 2 ≤ x5 + y2 ∧ fM + 2 * w_star + 2 ≤ x3 + x5 + 2 * y2) ∨
      (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ x3 ∧ s + x2 + x3 + x4 + x5 ≤ w_star ∧
        w_star + 2 ≤ x5 + y2 ∧ fM + 2 * w_star + 3 + s + x2 ≤ 3 * y2 ∧ fM + 3 * w_star + 3 ≤ 3 * x3 + 3 * y2) ∨
      (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ x3 ∧ s + x2 + x3 + x4 + x5 ≤ w_star ∧
        w_star + 2 ≤ x5 + y2 ∧ fM + 3 * w_star + 4 + s + x2 ≤ 4 * y2))
    (hB0_gap : t + 2 * y2 + B + 2 * w_star + 2 < 2 * s + t + y2 + f3 + fM + 2 * w_star + 1)
    (hfe' : z2 + z3 + B + w_star + 1 < s + y2 + f3 + fM)
    (hfs' : e0 + 2 * z2 + z3 + B + 2 * w_star + 2 < 2 * s + t + y2 + f3 + fM) :
    False := by
  obtain ⟨hZt2a, hZt2b⟩ := nat_zt2_split ht_gt hx2_pos (by linarith only [hx2_le_s, hb_ge]) hZt2
  have hS11' := nat_s11_bstar_ge (by linarith only [hsEa]) (by linarith only [hx2_le_s, hb_ge]) hS11
  rcases hf3_or with hf3_22 | ⟨hf3_z3, hf3_31⟩
  · rcases hfM_cases with hM1 | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM2⟩ | ⟨_, _, _, _, _, _, hM3, _⟩ | ⟨_, _, _, _, _, _, hM4⟩
    · rcases hS11' with hle_tau | hy2_1
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_ge, hy2_q2,
          hle_tau, h2tau, hZt2a, hZt2b, hf3_22, hM1, hB0_gap, hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_ge, hy2_q2,
          hy2_1, h2tau, hZt2a, hZt2b, hf3_22, hM1, hB0_gap, hfs']
    · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, hb_ge, hy2_q2, hw5, hf3_22, hM2, hB0_gap]
    · linarith only [h3b, hB2, hx2_le_s, hsEa, hb_ge, hy2_q2, hf3_22, hM3, hB0_gap]
    · linarith only [h3b, hB2, hx2_le_s, hsEa, hb_ge, hy2_q2, hf3_22, hM4, hB0_gap]
  · rcases hcopy with ⟨_, hc1⟩ | ⟨_, hc2⟩
    · rcases hfM_cases with hM1 | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM2⟩ | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM3a, hM3b⟩ | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM4⟩
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_ge, hy2_q2,
          hZt2a, hZt2b, hc1, hf3_z3, hf3_31, hM1, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc1, hf3_z3, hf3_31, hM2, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc1, hf3_z3, hf3_31, hM3a, hM3b, hB0_gap, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc1, hf3_z3, hf3_31, hM4, hB0_gap, hfe', hfs']
    · rcases hfM_cases with hM1 | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM2⟩ | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM3a, hM3b⟩ | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM4⟩
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_ge, hy2_q2,
          hZt2a, hZt2b, hc2, hf3_z3, hf3_31, hM1, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc2, hf3_z3, hf3_31, hM2, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc2, hf3_z3, hf3_31, hM3a, hM3b, hB0_gap, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc2, hf3_z3, hf3_31, hM4, hB0_gap, hfe', hfs']

private lemma Sub1Ctx.hsx5_of_ge6 (S : Sub1Ctx) {h : ℕ} (hh6 : 6 ≤ h) (hhD : h ≤ S.ctx.D)
    (hgt : S.ctx.Δ < layerW S.ctx.F h)
    (hle : layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' (h - 1) + countGe S.w.b' 2 - 1)) :
    S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 + countGe S.w.a' 4 + countGe S.w.a' 5 ≤ S.w.w_star ∧
    S.w.w_star + 2 ≤ countGe S.w.a' 5 + countGe S.w.b' 2 := by
  have hsub5 : ({1, 2, 3, 4, 5} : Finset ℕ) ⊆ Finset.Icc 1 S.ctx.D := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle5 := Finset.sum_le_sum_of_subset hsub5 (f := fun k => countGe S.w.a' k)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, countGe_one_eq_length S.w.ha'] at hle5
  have hSa := S.sum_a'_Icc
  have hsEa := S.hsEa
  have hant : countGe S.w.a' (h - 1) ≤ countGe S.w.a' 5 := countGe_antitone_nat S.w.a' (by omega)
  exact ⟨by omega, by omega⟩

private lemma Sub1Ctx.m24_cases (S : Sub1Ctx) (M : Finset ℕ) (hM_sub : M ⊆ Finset.Icc 4 S.ctx.D)
    (hM_ne : M.Nonempty) (hM_ne45 : M ≠ {4, 5})
    (hM_gt : ∀ h ∈ M, S.ctx.Δ < layerW S.ctx.F h)
    (hM_le : ∀ h ∈ M, layerW S.ctx.F h + S.w.w_star ≤
      S.ctx.Δ + (countGe S.w.a' (h - 1) + countGe S.w.b' 2 - 1)) :
    ((∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + countGe S.w.b' 2) ∨
    (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ countGe S.w.a' 3 ∧
      S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 + x4 + x5 ≤ S.w.w_star ∧
      S.w.w_star + 2 ≤ x5 + countGe S.w.b' 2 ∧
      (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + 2 * S.w.w_star + 2 ≤
        countGe S.w.a' 3 + x5 + 2 * countGe S.w.b' 2) ∨
    (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ countGe S.w.a' 3 ∧
      S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 + x4 + x5 ≤ S.w.w_star ∧
      S.w.w_star + 2 ≤ x5 + countGe S.w.b' 2 ∧
      (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + 2 * S.w.w_star + 3 + S.w.a'.length + countGe S.w.a' 2 ≤
        3 * countGe S.w.b' 2 ∧
      (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + 3 * S.w.w_star + 3 ≤
        3 * countGe S.w.a' 3 + 3 * countGe S.w.b' 2) ∨
    (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ countGe S.w.a' 3 ∧
      S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 + x4 + x5 ≤ S.w.w_star ∧
      S.w.w_star + 2 ≤ x5 + countGe S.w.b' 2 ∧
      (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + 3 * S.w.w_star + 4 + S.w.a'.length + countGe S.w.a' 2 ≤
        4 * countGe S.w.b' 2) := by
  have hD5 := S.ctx.hD5
  have h3b := S.h3b
  have hb4 := S.hb4
  have hy2 := S.hy_q (by decide : 2 ≤ 2) (by omega)
  have hy2_le : countGe S.w.b' 2 ≤ S.w.w_star + 1 := by omega
  obtain ⟨hM_ea, hM_c3⟩ := S.sum_M24_card_le M hM_sub hM_gt hM_le
  by_cases hc1 : M.card = 1
  · rw [hc1, one_mul, one_mul] at hM_c3; exact Or.inl hM_c3
  · have hge2 : 2 ≤ M.card := by have := Finset.card_pos.mpr hM_ne; omega
    have hex6 : ∃ h ∈ M, 6 ≤ h := by
      by_contra hno; push Not at hno
      have hsub45 : M ⊆ {4, 5} := fun x hx => by
        have h4 := (Finset.mem_Icc.mp (hM_sub hx)).1
        have hlt := hno x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hcard45 : ({4, 5} : Finset ℕ).card = 2 := by decide
      exact hM_ne45 (Finset.eq_of_subset_of_card_le hsub45 (by omega))
    obtain ⟨h6, hh6M, hh6⟩ := hex6
    obtain ⟨hsum5, hw5⟩ := S.hsx5_of_ge6 hh6 (Finset.mem_Icc.mp (hM_sub hh6M)).2 (hM_gt h6 hh6M) (hM_le h6 hh6M)
    by_cases hc2 : M.card = 2
    · obtain ⟨a, b, hab, hMab⟩ := Finset.card_eq_two.mp hc2
      have haM : a ∈ M := by rw [hMab]; exact Finset.mem_insert_self a {b}
      have hbM : b ∈ M := by rw [hMab]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have ha4 := (Finset.mem_Icc.mp (hM_sub haM)).1
      have hb4' := (Finset.mem_Icc.mp (hM_sub hbM)).1
      have hfa := hM_le a haM
      have hfb := hM_le b hbM
      have hgta := hM_gt a haM
      have hgtb := hM_gt b hbM
      have hsum_ab : ∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ) =
          (layerW S.ctx.F a - S.ctx.Δ) + (layerW S.ctx.F b - S.ctx.Δ) := by rw [hMab, Finset.sum_pair hab]
      refine Or.inr (Or.inl ⟨countGe S.w.a' 4, countGe S.w.a' 5,
        countGe_antitone_nat S.w.a' (by decide), countGe_antitone_nat S.w.a' (by decide), hsum5, hw5, ?_⟩)
      rw [hsum_ab]
      have h6ab : 6 ≤ a ∨ 6 ≤ b := by
        rw [hMab] at hh6M; rcases Finset.mem_insert.mp hh6M with rfl | hb'
        · exact Or.inl hh6
        · rw [Finset.mem_singleton.mp hb'] at hh6; exact Or.inr hh6
      rcases h6ab with ha6 | hb6
      · have := countGe_antitone_nat S.w.a' (by omega : 5 ≤ a - 1)
        have := countGe_antitone_nat S.w.a' (by omega : 3 ≤ b - 1); omega
      · have := countGe_antitone_nat S.w.a' (by omega : 3 ≤ a - 1)
        have := countGe_antitone_nat S.w.a' (by omega : 5 ≤ b - 1); omega
    · by_cases hc3 : M.card = 3
      · rw [hc3] at hM_ea hM_c3
        refine Or.inr (Or.inr (Or.inl ⟨countGe S.w.a' 4, countGe S.w.a' 5,
          countGe_antitone_nat S.w.a' (by decide), countGe_antitone_nat S.w.a' (by decide), hsum5, hw5,
          by omega, by omega⟩))
      · have hc4 : 4 ≤ M.card := by omega
        have h4d : 4 * (S.w.w_star + 1 - countGe S.w.b' 2) ≤
            M.card * (S.w.w_star + 1 - countGe S.w.b' 2) := Nat.mul_le_mul_right _ hc4
        exact Or.inr (Or.inr (Or.inr ⟨countGe S.w.a' 4, countGe S.w.a' 5,
          countGe_antitone_nat S.w.a' (by decide), countGe_antitone_nat S.w.a' (by decide), hsum5, hw5, by omega⟩))

lemma Sub1Ctx.bstar_ge_2s_close (S : Sub1Ctx)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 2 S.ctx.D) (hnotZO₁ : ¬ IsZOCovered S.ctx h₁)
    (hgt₁ : S.ctx.Δ + (countGe S.w.b' h₁ - (S.w.w_star + 1 - S.w.a'.length)) < layerW S.ctx.F h₁)
    (hb_ge : 2 * (S.w.a'.length - 1) ≤ S.w.b_star) :
    S.ctx.Goal := by
  have hD5 := S.ctx.hD5
  have h3b := S.h3b
  have hb4 := S.hb4
  have h3b' : 3 * S.w.b_star + 1 ≤ 2 * S.w.w_star := by omega
  have hb_ge' : 2 * S.w.a'.length ≤ S.w.b_star + 2 := by omega
  have hB2 := S.hB2
  have hy2 := S.hy_q (by decide : 2 ≤ 2) (by omega)
  have hy3 := S.hy_q (by decide : 2 ≤ 3) (by omega)
  have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
  have hsy3_le : S.w.a'.length + countGe S.w.b' 3 ≤ S.w.w_star + 1 := by omega
  have hf2_ss : layerW S.ctx.F 2 + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' 2 - 1) := by
    by_contra hnot
    have h2_ZO : IsZOCovered S.ctx 2 := by
      by_contra hnot2
      obtain ⟨U2, V2, hU2, hV2, hUV2, hle2⟩ :=
        fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot2
      have hU1 : U2 = 1 := by omega
      have hV2' : V2 = 2 := by omega
      rw [hU1, hV2', countGe_one_eq_length S.w.ha'] at hle2; exact hnot hle2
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
    omega
  let M₂₄ := (Finset.Icc 4 S.ctx.D).filter (fun h => ¬ IsZOCovered S.ctx h)
  have hM_sub : M₂₄ ⊆ Finset.Icc 4 S.ctx.D := Finset.filter_subset ..
  by_cases hM_empty : M₂₄ = ∅
  · have h4_ss : ∀ h ∈ Finset.Icc 4 S.ctx.D, ¬ IsZOCovered S.ctx h →
        layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1) := fun h hh hnot => by
      have hmem : h ∈ M₂₄ := Finset.mem_filter.mpr ⟨hh, hnot⟩
      rw [hM_empty] at hmem; exact absurd hmem (Finset.notMem_empty h)
    have hh₁3 : h₁ = 3 := by
      have := (Finset.mem_Icc.mp hh₁).1
      by_contra hne
      by_cases h2 : h₁ = 2
      · subst h2; omega
      · have := h4_ss h₁ (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh₁).2⟩) hnotZO₁; omega
    subst hh₁3
    have hf3_le : layerW S.ctx.F 3 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 2 + countGe S.w.b' 2 - 1) := by
      obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
        fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) hnotZO₁
      by_cases hU1 : U3 = 1
      · have hV3' : V3 = 3 := by omega
        rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3; omega
      · have hU2 : U3 = 2 := by omega
        have hV2 : V3 = 2 := by omega
        rw [hU2, hV2] at hle3; exact hle3
    exact fitBdry_sub1_Mbad3_close S.ctx S.htop S.w S.hfitA S.hb_notfit S.ht_gt S.hb4
      S.hnoRedFB S.hy_le_q hf2_ss hf3_le hgt₁ h4_ss
  · have hM_ne : M₂₄.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM_empty
    have hM_gt : ∀ h ∈ M₂₄, S.ctx.Δ < layerW S.ctx.F h := fun h hh => by
      have hnot := (Finset.mem_filter.mp hh).2
      have h4 := (Finset.mem_Icc.mp (hM_sub hh)).1
      by_contra hle; exact hnot ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
    have hM_spec : ∀ h ∈ M₂₄,
        layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' (h - 1) + countGe S.w.b' 2 - 1) ∧
        S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2 := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hhI, hnot⟩
      have h4 := (Finset.mem_Icc.mp hhI).1
      have hy_ant : countGe S.w.b' h ≤ countGe S.w.b' 3 := countGe_antitone_nat S.w.b' (by omega)
      have hviol : ¬ (layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1)) := by
        intro hle; exact hnot ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
      rcases S.viol_classify hhI hnot hviol with ⟨rfl, hle4, _⟩ | ⟨rfl, hle5, _⟩ | hres
      · have := S.hx2_le_s; exfalso; exact hnot ⟨0, 3, rfl, Or.inl rfl, by omega⟩
      · have := S.hx2_le_s
        have : countGe S.w.b' 4 ≤ countGe S.w.b' 3 := countGe_antitone_nat S.w.b' (by decide)
        exfalso; exact hnot ⟨0, 4, rfl, Or.inl rfl, by omega⟩
      · exact hres
    obtain ⟨h0M, hh0M⟩ := hM_ne
    have hw_x3y2 : S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2 := (hM_spec h0M hh0M).2
    have hx32 : countGe S.w.a' 3 ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by decide)
    have hx2_pos : 1 ≤ countGe S.w.a' 2 := by omega
    by_contra hnotGoal
    change ¬ ((∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h) + S.ctx.need ≤ S.ctx.G.edgeSet.ncard) at hnotGoal
    push Not at hnotGoal
    obtain ⟨Z, Z₃, z, E_tri, _, _, hH₀_deg, hZ_ge2, hz2_eq, he_peel, h2tau,
      hEtri_sub, _, htau_le_z, hhit_le_z⟩ :=
      peel_deg_gt_1_layers_z2_tri (by omega : 3 ≤ S.ctx.D) S.ctx.H S.ctx.hdegH
    have hx2_le_z2 : countGe S.w.a' 2 ≤ Z.card := fitBdry_x2_le_Z_card S.w S.hb_notfit Z hH₀_deg
    have hS11 := fitBdry_tau11_S11_red S.w hx2_pos (by have := S.w.hK_card; have := S.hfitA; have := S.hx2_le_s; omega)
    have hZt2 := fitBdry_Z_card_tight_unified S.w S.ht_gt hx2_pos Z z hH₀_deg hZ_ge2 hhit_le_z
      {2} (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [Finset.sum_singleton, hz2_eq] at hZt2
    have hcopy := fitBdry_copy_bstar_ge_2s S.w S.hb_notfit Z hH₀_deg
    obtain ⟨zB, htau_zB, hB0_raw⟩ := fitBdry_t_2y2_sum_y4_le S.w hx2_pos ∅ (Finset.empty_subset _)
    simp only [Finset.sum_empty, Finset.sdiff_empty, add_zero] at hB0_raw
    have hEtri_le_e0 : E_tri.card ≤ (deleteVertsEdges S.ctx.H Z).edgeSet.ncard := by
      have h1 := Finset.card_le_card hEtri_sub
      have h2 : (deleteVertsEdges S.ctx.H Z).edgeFinset.card = (deleteVertsEdges S.ctx.H Z).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      omega
    have hf1_H0 := fitBdry_f1_le_Z_H0 S.ctx Z
    have hW1 := fitBdry_k0_W1_le S.w S.htop.hk0
    have hs_ZH0 : S.w.a'.length ≤ Z.card + (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 1 := by
      have := fitBdry_notfit_implies_s_le_ZH₀ S.w S.hb_notfit Z; omega
    have hf3_or : (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 2 ∨
        ((layerW S.ctx.F 3 - S.ctx.Δ) ≤ z 3 ∧
          (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + S.w.b'.length) := by
      by_cases hZO3 : IsZOCovered S.ctx 3
      · rcases hZO3 with ⟨α, β, hsum, hzo, hle⟩
        have hf3z : layerW S.ctx.F 3 - S.ctx.Δ ≤ z 3 := by
          have := htau_le_z 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) α β hsum hzo; omega
        by_cases hpos3 : S.ctx.Δ < layerW S.ctx.F 3
        · obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
            fitBdry_k0_UV_le S.w S.htop.hk0 (by decide : 1 ≤ 3) (by omega)
          have hcases : (U3 = 1 ∧ V3 = 3) ∨ (U3 = 2 ∧ V3 = 2) ∨ (U3 = 3 ∧ V3 = 1) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [countGe_one_eq_length S.w.ha'] at hle3; omega
          · exact Or.inl (by omega)
          · rw [countGe_one_eq_length S.w.hb'] at hle3; exact Or.inr ⟨hf3z, by omega⟩
        · exact Or.inl (by omega)
      · obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
          fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) hZO3
        by_cases hU1 : U3 = 1
        · have hV3' : V3 = 3 := by omega
          rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3
          exfalso; exact hZO3 ⟨0, 2, rfl, Or.inl rfl, by omega⟩
        · have hU2 : U3 = 2 := by omega
          have hV2 : V3 = 2 := by omega
          rw [hU2, hV2] at hle3; exact Or.inl (by omega)
    have hsum_U4_z : ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h ≤
        (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ + ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, z h := by
      have hper : ∀ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h ≤ S.ctx.Δ + z h := fun h hh => by
        rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotM⟩
        have hZO : IsZOCovered S.ctx h := by by_contra hnot; exact hnotM (Finset.mem_filter.mpr ⟨hhI, hnot⟩)
        rcases hZO with ⟨α, β, hsum, hzo, hle⟩
        have hh2 : h ∈ Finset.Icc 2 S.ctx.D := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhI).1; omega, (Finset.mem_Icc.mp hhI).2⟩
        exact le_trans hle (Nat.add_le_add_left (htau_le_z h hh2 α β hsum hzo) _)
      calc ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h
          ≤ ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, (S.ctx.Δ + z h) := Finset.sum_le_sum hper
        _ = (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ + ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, z h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsum_U4_zB : ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h ≤
        (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ + ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, zB h := by
      have hper : ∀ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h ≤ S.ctx.Δ + zB h := fun h hh => by
        rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotM⟩
        have hZO : IsZOCovered S.ctx h := by by_contra hnot; exact hnotM (Finset.mem_filter.mpr ⟨hhI, hnot⟩)
        rcases hZO with ⟨α, β, hsum, hzo, hle⟩
        exact le_trans hle (Nat.add_le_add_left (htau_zB h hhI α β hsum hzo) _)
      calc ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h
          ≤ ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, (S.ctx.Δ + zB h) := Finset.sum_le_sum hper
        _ = (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ + ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, zB h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsplit_1 : ∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h =
        layerW S.ctx.F 1 + layerW S.ctx.F 2 + layerW S.ctx.F 3 +
        (∑ h ∈ M₂₄, layerW S.ctx.F h) + ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h := by
      have h1 : Finset.Icc 1 S.ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 S.ctx.D))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 := Finset.sum_sdiff (f := fun h => layerW S.ctx.F h) hM_sub
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have hcard_4 : M₂₄.card + (Finset.Icc 4 S.ctx.D \ M₂₄).card = S.ctx.D - 3 := by
      have := Finset.card_sdiff_add_card_eq_card hM_sub; rw [Nat.card_Icc] at this; omega
    have hD_mul : S.ctx.Δ + S.ctx.Δ + S.ctx.Δ + M₂₄.card * S.ctx.Δ + (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ =
        S.ctx.D * S.ctx.Δ := by
      have h3 : 3 + M₂₄.card + (Finset.Icc 4 S.ctx.D \ M₂₄).card = S.ctx.D := by omega
      calc S.ctx.Δ + S.ctx.Δ + S.ctx.Δ + M₂₄.card * S.ctx.Δ + (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ
          = (3 + M₂₄.card + (Finset.Icc 4 S.ctx.D \ M₂₄).card) * S.ctx.Δ := by ring
        _ = S.ctx.D * S.ctx.Δ := by rw [h3]
    have hpeel_split : (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 +
        (∑ h ∈ M₂₄, z h) + (∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, z h) = S.ctx.H.edgeSet.ncard := by
      have h1 : Finset.Icc 2 S.ctx.D = insert 2 (insert 3 (Finset.Icc 4 S.ctx.D)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : ∑ h ∈ Finset.Icc 2 S.ctx.D, z h = z 2 + z 3 + ∑ h ∈ Finset.Icc 4 S.ctx.D, z h := by
        rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
      have h3 := Finset.sum_sdiff (f := z) hM_sub; omega
    have hzB_split : (∑ h ∈ M₂₄, zB h) + (∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, zB h) =
        ∑ h ∈ Finset.Icc 4 S.ctx.D, zB h := by
      have := Finset.sum_sdiff (f := zB) hM_sub; omega
    have hBonus : S.ctx.need + S.ctx.Bonus = S.ctx.E_const := by
      have := S.ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
    have he : S.ctx.D * S.ctx.Δ + S.ctx.E_const + S.ctx.H.edgeSet.ncard ≤ S.ctx.G.edgeSet.ncard := S.ctx.he_tot
    have hsum_M_W : ∑ h ∈ M₂₄, layerW S.ctx.F h ≤
        M₂₄.card * S.ctx.Δ + ∑ h ∈ M₂₄, (layerW S.ctx.F h - S.ctx.Δ) := by
      calc ∑ h ∈ M₂₄, layerW S.ctx.F h
          ≤ ∑ h ∈ M₂₄, (S.ctx.Δ + (layerW S.ctx.F h - S.ctx.Δ)) := Finset.sum_le_sum (fun _ _ => by omega)
        _ = M₂₄.card * S.ctx.Δ + ∑ h ∈ M₂₄, (layerW S.ctx.F h - S.ctx.Δ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hf3_w : layerW S.ctx.F 3 ≤ S.ctx.Δ + (layerW S.ctx.F 3 - S.ctx.Δ) := le_add_tsub
    have hW1' : layerW S.ctx.F 1 + S.w.w_star + 1 ≤ S.ctx.Δ + S.w.a'.length + S.w.b'.length := by
      have h1 : 1 ≤ S.ctx.Δ + S.w.a'.length + S.w.b'.length := by linarith only [hs_pos]
      linarith only [hW1, Nat.sub_add_cancel h1]
    have hf2_ss' : layerW S.ctx.F 2 + S.w.w_star + 1 ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' 2) := by
      have h1 : 1 ≤ S.w.a'.length + countGe S.w.b' 2 := by linarith only [hs_pos]
      linarith only [hf2_ss, Nat.sub_add_cancel h1]
    have h2tau' : 2 * tauAB S.ctx.H 1 1 ≤ Z.card + z 3 + (deleteVertsEdges S.ctx.H Z).edgeSet.ncard := by
      linarith only [h2tau, hEtri_le_e0]
    by_cases hM45 : M₂₄ = {4, 5}
    · have h5M : 5 ∈ M₂₄ := by rw [hM45]; simp
      have h4M : 4 ∈ M₂₄ := by rw [hM45]; simp
      have h4_le := (hM_spec 4 h4M).1
      have h5_le := (hM_spec 5 h5M).1
      have h5gt := hM_gt 5 h5M
      have hyl : countGe S.w.b' 2 ≤ S.w.w_star := by linarith only [hy2, h3b', hb4]
      have hx4_pos : 1 ≤ countGe S.w.a' 4 := by
        by_contra h0; push Not at h0
        have h0' : countGe S.w.a' 4 = 0 := Nat.lt_one_iff.mp h0
        change layerW S.ctx.F 5 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 4 + countGe S.w.b' 2 - 1) at h5_le
        rw [h0', zero_add] at h5_le
        have hsub : countGe S.w.b' 2 - 1 ≤ countGe S.w.b' 2 := Nat.sub_le ..
        linarith only [h5_le, h5gt, hyl, hsub]
      have h5_tau : layerW S.ctx.F 5 - S.ctx.Δ ≤ tauAB S.ctx.H 3 1 := by
        have ht := fitBdry_tau_uv_dominates_ge5 S.htop S.w S.hsEa (by decide : 2 ≤ 4) (by decide : 2 ≤ 2)
          (by decide : 5 ≤ 4 + 2) hx4_pos
        change countGe S.w.a' 4 + countGe S.w.b' 2 - 1 - S.w.w_star ≤ tauAB S.ctx.H 3 1 at ht
        change layerW S.ctx.F 5 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 4 + countGe S.w.b' 2 - 1) at h5_le
        have hle_sub : layerW S.ctx.F 5 - S.ctx.Δ ≤ countGe S.w.a' 4 + countGe S.w.b' 2 - 1 - S.w.w_star :=
          Nat.sub_le_of_le_add (by linarith only [h5_le, Nat.le_add_of_sub_le (le_rfl : countGe S.w.a' 4 + countGe S.w.b' 2 - 1 - S.w.w_star ≤ _)])
        exact le_trans hle_sub ht
      have h5_tau0 : tauAB S.ctx.H 3 1 ≤ tauAB S.ctx.H 3 0 := tauAB_le_of_le S.ctx.H le_rfl (Nat.zero_le 1)
      have h5_z4 : layerW S.ctx.F 5 - S.ctx.Δ ≤ z 4 :=
        le_trans h5_tau (le_trans h5_tau0 (htau_le_z 4 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) 3 0 rfl (Or.inr (Or.inl rfl))))
      have h5_zB4 : layerW S.ctx.F 5 - S.ctx.Δ ≤ zB 4 :=
        le_trans h5_tau (le_trans h5_tau0 (htau_zB 4 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) 3 0 rfl (Or.inr (Or.inl rfl))))
      have hsum_M45 : ∑ h ∈ M₂₄, (layerW S.ctx.F h - S.ctx.Δ) =
          (layerW S.ctx.F 4 - S.ctx.Δ) + (layerW S.ctx.F 5 - S.ctx.Δ) := by rw [hM45, Finset.sum_pair (by decide)]
      have hz_M45 : z 4 ≤ ∑ h ∈ M₂₄, z h := by rw [hM45, Finset.sum_pair (by decide)]; exact Nat.le_add_right ..
      have hzB_M45 : zB 4 ≤ ∑ h ∈ M₂₄, zB h := by rw [hM45, Finset.sum_pair (by decide)]; exact Nat.le_add_right ..
      have h4_f : (layerW S.ctx.F 4 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + countGe S.w.b' 2 := by
        have h4gt := hM_gt 4 h4M
        have h1 : 1 ≤ countGe S.w.a' 3 + countGe S.w.b' 2 := by linarith only [hw_x3y2]
        change layerW S.ctx.F 4 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 3 + countGe S.w.b' 2 - 1) at h4_le
        linarith only [h4_le, h4gt, Nat.sub_add_cancel (le_of_lt h4gt), Nat.sub_add_cancel h1]
      exact sub1_bstar_ge_2s_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
        (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2) S.ctx.Bonus
        (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) (tauAB S.ctx.H 1 1)
        (layerW S.ctx.F 3 - S.ctx.Δ) (layerW S.ctx.F 4 - S.ctx.Δ)
        h3b' hB2 hx2_pos S.hx2_le_s hx32 S.hsx2x3 S.ht_gt hb_ge' hy2 hx2_le_z2 hs_ZH0
        hS11 h2tau' hZt2 hcopy hf3_or (Or.inl h4_f)
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_zB,
            hW1', hf2_ss', hf3_w, hB0_raw, hzB_split, hsum_M45, h5_zB4, hzB_M45])
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_z,
            hf1_H0, hf2_ss', hf3_w, hpeel_split, hsum_M45, h5_z4, hz_M45])
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_z,
            hW1', hf2_ss', hf3_w, hpeel_split, hsum_M45, h5_z4, hz_M45])
    · have hfM_cases := S.m24_cases M₂₄ hM_sub ⟨h0M, hh0M⟩ hM45 hM_gt (fun h hh => (hM_spec h hh).1)
      exact sub1_bstar_ge_2s_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
        (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2) S.ctx.Bonus
        (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) (tauAB S.ctx.H 1 1)
        (layerW S.ctx.F 3 - S.ctx.Δ) (∑ h ∈ M₂₄, (layerW S.ctx.F h - S.ctx.Δ))
        h3b' hB2 hx2_pos S.hx2_le_s hx32 S.hsx2x3 S.ht_gt hb_ge' hy2 hx2_le_z2 hs_ZH0
        hS11 h2tau' hZt2 hcopy hf3_or hfM_cases
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_zB,
            hW1', hf2_ss', hf3_w, hB0_raw, hzB_split, Nat.zero_le (∑ h ∈ M₂₄, zB h)])
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_z,
            hf1_H0, hf2_ss', hf3_w, hpeel_split, Nat.zero_le (∑ h ∈ M₂₄, z h)])
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_z,
            hW1', hf2_ss', hf3_w, hpeel_split, Nat.zero_le (∑ h ∈ M₂₄, z h)])

end Erdos561
