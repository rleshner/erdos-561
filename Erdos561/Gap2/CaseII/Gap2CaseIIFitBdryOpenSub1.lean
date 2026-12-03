module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtSub1Wire
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenFacts
public import Erdos561.Gap2.Arith.Gap2CaseIIFitBdryOpenArith
public import Erdos561.Gap2.CaseII.Gap2CaseIIGoldenPeel

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- TINY-A product bound: `(h - 2) * x_{h-1} + s' ≤ w*` for `3 ≤ h ≤ D + 1`. -/
lemma Sub1Ctx.open_Ea_prod (S : Sub1Ctx) {h : ℕ} (h3 : 3 ≤ h) (hhD : h ≤ S.ctx.D + 1) :
    (h - 2) * countGe S.w.a' (h - 1) + S.w.a'.length ≤ S.w.w_star := by
  have hsEa := S.hsEa
  have hsum := S.sum_a'_Icc
  have hD5 := S.ctx.hD5
  have hsplit : ∑ k ∈ Finset.Icc 1 S.ctx.D, countGe S.w.a' k =
      countGe S.w.a' 1 + ∑ k ∈ Finset.Icc 2 S.ctx.D, countGe S.w.a' k := by
    have hI : Finset.Icc 1 S.ctx.D = insert 1 (Finset.Icc 2 S.ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
  rw [hsplit, countGe_one_eq_length S.w.ha'] at hsum
  have hsub : ∑ k ∈ Finset.Icc 2 (h - 1), countGe S.w.a' k ≤
      ∑ k ∈ Finset.Icc 2 S.ctx.D, countGe S.w.a' k :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl (by omega))
  have hlow : ∑ _k ∈ Finset.Icc 2 (h - 1), countGe S.w.a' (h - 1) ≤
      ∑ k ∈ Finset.Icc 2 (h - 1), countGe S.w.a' k :=
    Finset.sum_le_sum (fun k hk => countGe_antitone_nat S.w.a' (Finset.mem_Icc.mp hk).2)
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hlow
  have hcard : h - 1 + 1 - 2 = h - 2 := by omega
  rw [hcard] at hlow
  omega

/-- A layer `2 ≤ h ≤ hs - 1` dominated by the `(h, 1)` slice of the witness is untrapped. -/
private lemma Sub1Ctx.open_low_untrapped (S : Sub1Ctx) {h : ℕ} (hh2 : 2 ≤ h)
    (hx : 1 ≤ countGe S.w.a' h)
    (hle : layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' h + S.w.b'.length - 1)) :
    layerW S.ctx.F h ≤ S.ctx.Δ + layerW S.ctx.F' h := by
  have hF' := fitBdry_open_F'_ge S.w S.htop.hk0 (by omega) hx S.ht_gt
  have ht := S.ht_gt
  omega

/-- **Top-`τ` closure of the open `Sub1` branch**: when every non-ZO layer `h ≥ 4` lies in `M₂`
(slice `(h - 1, 2)`), layers `2, 3` are `(h, 1)`-sliced, and `x₂ + y₂ ≤ t + 1`, `s + y₄ ≤ t + 1`,
the unique `M₂` layer is paid by `τ_{hs-2,1}(H)` through `trig_close_topTau_zero_allM_exp`. -/
theorem Sub1Ctx.open_topTau_close (S : Sub1Ctx) (M_2 : Finset ℕ)
    (hb_lt : S.w.b_star < 2 * (S.w.a'.length - 1))
    (hcover : ∀ h ∈ Finset.Icc 4 S.ctx.D, ¬ IsZOCovered S.ctx h → h ∈ M_2)
    (hM2 : ∀ h ∈ M_2, h ∈ Finset.Icc 4 S.ctx.D ∧ ¬ IsZOCovered S.ctx h ∧
      S.ctx.Δ < layerW S.ctx.F h ∧
      (layerW S.ctx.F h - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' (h - 1) + countGe S.w.b' 2)
    (hne : M_2.Nonempty)
    (hf2 : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.b'.length + countGe S.w.a' 2)
    (hf3 : (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + S.w.b'.length)
    (ht1 : countGe S.w.a' 2 + countGe S.w.b' 2 ≤ S.w.b'.length + 1)
    (ht2 : S.w.a'.length + countGe S.w.b' 4 ≤ S.w.b'.length + 1) :
    S.ctx.Goal := by
  have hD5 := S.ctx.hD5
  have hk0 := S.htop.hk0
  have ht := S.ht_gt
  have hsEa := S.hsEa
  have hs_le : S.w.a'.length ≤ S.w.w_star := by omega
  have h3b := S.h3b
  have hy2q := S.hy_q (V := 2) (by decide) (by omega)
  have hy2w : countGe S.w.b' 2 ≤ S.w.w_star := by omega
  set hs := M_2.min' hne with hs_def
  have hs_mem : hs ∈ M_2 := Finset.min'_mem M_2 hne
  obtain ⟨hsI, hs_nZO, hs_gt, hs_le2⟩ := hM2 hs hs_mem
  have hs4 : 4 ≤ hs := (Finset.mem_Icc.mp hsI).1
  have hsD : hs ≤ S.ctx.D := (Finset.mem_Icc.mp hsI).2
  have hxU : 2 ≤ countGe S.w.a' (hs - 1) := by omega
  have hx2U : countGe S.w.a' (hs - 1) ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by omega)
  have huniq : ∀ h ∈ M_2, h = hs := by
    intro h hh
    by_contra hne'
    have hlt : hs < h := lt_of_le_of_ne (Finset.min'_le M_2 h hh) (Ne.symm hne')
    obtain ⟨hhI, _, hh_gt, hh_le2⟩ := hM2 h hh
    have hxh1 : 1 ≤ countGe S.w.a' (h - 1) := by omega
    have hxs : countGe S.w.a' (h - 1) ≤ countGe S.w.a' hs := countGe_antitone_nat S.w.a' (by omega)
    have hlt' := fitBdry_open_nonZO_x_lt S.w S.hb_notfit (by omega) hs_nZO (by omega)
    omega
  have hzo : ∀ h ∈ Finset.Icc (hs - 1 + 2) S.ctx.D, IsZOCovered S.ctx h := by
    intro h hh
    have hhI := Finset.mem_Icc.mp hh
    by_contra hnot
    have := huniq h (hcover h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩) hnot)
    omega
  have hlow : ∀ h ∈ Finset.Icc 1 (hs - 1), layerW S.ctx.F h ≤ S.ctx.Δ + layerW S.ctx.F' h := by
    intro h hh
    have hhI := Finset.mem_Icc.mp hh
    by_cases h1 : h = 1
    · subst h1; exact S.ctx.h1_untrapped
    have hx : 1 ≤ countGe S.w.a' h := le_trans (by omega) (countGe_antitone_nat S.w.a' hhI.2)
    refine S.open_low_untrapped (by omega) hx ?_
    by_cases h2 : h = 2
    · subst h2; omega
    by_cases h3 : h = 3
    · subst h3; omega
    by_cases hpos : 1 ≤ layerW S.ctx.F h
    · obtain ⟨U, V, hU1, hV1, hUV, hle⟩ := fitBdry_k0_UV_le S.w hk0 (by omega) hpos
      by_cases hV : V = 1
      · subst hV; have hU : U = h := by omega
        subst hU; rw [countGe_one_eq_length S.w.hb'] at hle; omega
      by_cases hU : U = 1
      · subst hU
        have hVh : V = h := by omega
        subst hVh
        rw [countGe_one_eq_length S.w.ha'] at hle
        have hy4 : countGe S.w.b' V ≤ countGe S.w.b' 4 := countGe_antitone_nat S.w.b' (by omega)
        omega
      · have hxU2 : countGe S.w.a' U ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by omega)
        have hyV2 : countGe S.w.b' V ≤ countGe S.w.b' 2 := countGe_antitone_nat S.w.b' (by omega)
        omega
    · omega
  refine trig_close_topTau_zero_allM_exp S.ctx (M := hs - 1) (α₀ := hs - 2) (β₀ := 1)
    (by omega) (by omega) (by omega) le_rfl (by omega) hlow hzo ?_
  have hcap := fitBdry_tau_uv_cap_ge S.w hs_le (U := hs - 1) (V := 2) (by omega) le_rfl (by omega)
  have hU1 : hs - 1 - 1 = hs - 2 := by omega
  rw [hU1, show (2 : ℕ) - 1 = 1 from rfl] at hcap
  have hP := S.open_Ea_prod (h := hs) (by omega) (by omega)
  have hA4 := open_A4 (f := layerW S.ctx.F hs - S.ctx.Δ) (by omega) S.hB2 hy2q (by omega) hs4
    (by omega) (by omega) (by omega) hP hcap
  have hif : (if 3 ≤ hs - 1 ∧ (hs - 2 = 1 ∨ (1 : ℕ) = 1) then 0 else 1) = 0 := if_pos ⟨by omega, Or.inr rfl⟩
  rw [hif, show hs - 1 + 1 = hs by omega]
  omega

end Erdos561
