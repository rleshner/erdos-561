module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSub1

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma cb_hw3 {Δ W w x3 xh y2 : ℕ} (hgt : Δ < W) (hspec : (W - Δ) + w + 1 ≤ xh + y2)
    (hxa : xh ≤ x3) : w + 2 ≤ x3 + y2 := by omega

private lemma cb_T4c {w s c : ℕ} (hc : 1 ≤ c) : w + 1 ≤ c * (w + 1 - s) + s := by
  have := Nat.le_mul_of_pos_left (w + 1 - s) hc
  omega

private lemma cb_x2 {w b x2 x3 y2 : ℕ} (h3b : 3 * b ≤ 2 * w - 1) (hy2q : (2 + 1) * y2 ≤ 2 * w + 1 + b)
    (hw3 : w + 2 ≤ x3 + y2) (hx3 : x3 ≤ x2) (hw : 1 ≤ w) : 1 ≤ x2 ∧ 3 * b + 1 ≤ 2 * w ∧ 3 * y2 ≤ 2 * w + 1 + b := by
  omega

private lemma cb_y4q {w b y4 : ℕ} (h : (4 + 1) * y4 ≤ 2 * w + 1 + b) : 5 * y4 ≤ 2 * w + 1 + b := by
  omega

private lemma cb_neg {a b : ℕ} (h : ¬ a ≤ b + 1) : b + 1 < a := by omega

/-- Closure of the single open branch of `fitBdry_sub1_close` (`M_ge3 = ∅`, `M₂ ≠ ∅`,
`f₂ = (2,1)`, `f₃ = (3,1)`, `s - 1 ≤ |Z|`): `T₄ ≠ ∅`, `t + 1 < x₂ + y₂` and `t + 1 < s + y₄` are
arithmetically impossible (`open_A1`–`open_A3`), and otherwise `Sub1Ctx.open_topTau_close`
pays the unique `M₂` layer by `τ_{hs-2,1}(H)`. -/
theorem Sub1Ctx.open_cb (S : Sub1Ctx) (T₄ M₄ M_2 : Finset ℕ) {e0 z2 z3 ktri S4 Z4 Y4 fM : ℕ}
    (hb_lt : S.w.b_star < 2 * (S.w.a'.length - 1))
    (hT4_mem : ∀ h, h ∈ T₄ ↔ h ∈ Finset.Icc 4 S.ctx.D ∧ ¬ IsZOCovered S.ctx h ∧
      layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1))
    (hM4_mem : ∀ h, h ∈ M₄ ↔ h ∈ Finset.Icc 4 S.ctx.D ∧ ¬ IsZOCovered S.ctx h ∧
      ¬ (layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1)))
    (hM4_eq : M₄ = M_2) (hM4_gt : ∀ h ∈ M₄, S.ctx.Δ < layerW S.ctx.F h)
    (hM2_spec : ∀ h ∈ M_2,
      (layerW S.ctx.F h - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' (h - 1) + countGe S.w.b' 2)
    (hM2_ne : M_2 ≠ ∅)
    (hZ : 2 * (S.w.b'.length - S.w.w_star + countGe S.w.a' 2 - 1) + (countGe S.w.b' 3 - z3) + S4 ≤
      2 * z2 + 1 + (S.w.b_star - 2 * (countGe S.w.a' 2 - 1)))
    (hfM : fM + S.w.a'.length + countGe S.w.a' 2 + 1 ≤ countGe S.w.b' 2)
    (hacc1 : 2 * (S.w.a'.length + S.w.b'.length - 1) +
      (countGe S.w.b' 2 - (z2 - min (S.w.a'.length - 1) z2)) + (countGe S.w.b' 3 - z3) + S4 +
        2 * ktri ≤ 2 * S.w.w_star + 1 + 2 * (e0 + z2))
    (hacc3 : S.w.a'.length + S.w.b'.length - 1 +
      2 * (countGe S.w.b' 2 - (z2 - min (S.w.a'.length - 1) z2)) + (countGe S.w.b' 3 - z3) + S4 +
        ktri ≤ 2 * S.w.w_star + 1 + e0 + z2)
    (hfs : e0 + 2 * z2 + z3 + Z4 + S.ctx.Bonus + S.w.w_star + 1 +
        T₄.card * (S.w.w_star + 1 - S.w.a'.length) <
      S.w.a'.length + S.w.b'.length + (layerW S.ctx.F 2 - S.ctx.Δ) + (layerW S.ctx.F 3 - S.ctx.Δ) +
        fM + Y4)
    (hY4_le : Y4 ≤ S4 + Z4) (hY4_T4c : 5 * Y4 ≤ 12 * (T₄.card * (S.w.w_star + 1 - S.w.a'.length)))
    (hsZ : S.w.a'.length - 1 ≤ z2)
    (hf2 : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.b'.length + countGe S.w.a' 2)
    (hf3z : layerW S.ctx.F 3 - S.ctx.Δ ≤ z3)
    (hf3 : (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + S.w.b'.length)
    (hwsy4 : S.w.w_star + 2 ≤ S.w.a'.length + countGe S.w.b' 4) :
    S.ctx.Goal := by
  have hD5 := S.ctx.hD5
  have ht := S.ht_gt
  have hsEa := S.hsx2x3
  have hx3 : countGe S.w.a' 3 ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by decide)
  have hy32 : countGe S.w.b' 3 ≤ countGe S.w.b' 2 := countGe_antitone_nat S.w.b' (by decide)
  have hy43 : countGe S.w.b' 4 ≤ countGe S.w.b' 3 := countGe_antitone_nat S.w.b' (by decide)
  have hy4q := cb_y4q (S.hy_q (V := 4) (by decide) (le_trans (by decide) hD5))
  have hs1 : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
  have hw3 : S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2 := by
    obtain ⟨h, hh⟩ := Finset.nonempty_iff_ne_empty.mpr hM2_ne
    have hhI := ((hM4_mem h).mp (hM4_eq ▸ hh)).1
    have hxa : countGe S.w.a' (h - 1) ≤ countGe S.w.a' 3 :=
      countGe_antitone_nat S.w.a' (Nat.le_sub_of_add_le (Finset.mem_Icc.mp hhI).1)
    exact cb_hw3 (hM4_gt h (hM4_eq ▸ hh)) (hM2_spec h hh) hxa
  obtain ⟨hx2, h3b, hy2q⟩ := cb_x2 S.h3b (S.hy_q (V := 2) (by decide) (le_trans (by decide) hD5)) hw3 hx3
    (le_trans hs1 (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hsEa)))
  have hT4 : T₄ = ∅ := by
    by_contra hne
    have hc : 1 ≤ T₄.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    exact open_A1 h3b hx3 hy2q hw3 hY4_le hZ hfM hacc1 hfs hf2
      hf3z ht hx2 hs1 (cb_T4c hc)
  have ht1 : countGe S.w.a' 2 + countGe S.w.b' 2 ≤ S.w.b'.length + 1 := by
    by_contra hneg
    exact open_A2 hy2q hy32 hy43 hY4_le hY4_T4c hZ hfM hacc1 hfs hsZ
      hf2 hf3z hwsy4 hb_lt ht hx2 (cb_neg hneg)
  have ht2 : S.w.a'.length + countGe S.w.b' 4 ≤ S.w.b'.length + 1 := by
    by_contra hneg
    exact open_A3 hx3 hsEa hy4q hy43 hY4_le hfM hacc3 hfs
      hf2 hf3
      hb_lt hsZ ht (cb_neg hneg)
  refine S.open_topTau_close M_2 hb_lt ?_ ?_ (Finset.nonempty_iff_ne_empty.mpr hM2_ne) hf2 hf3 ht1 ht2
  · intro h hh hnot
    by_cases hss : layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1)
    · have hmem : h ∈ T₄ := (hT4_mem h).mpr ⟨hh, hnot, hss⟩
      rw [hT4] at hmem; exact absurd hmem (Finset.notMem_empty h)
    · exact hM4_eq ▸ (hM4_mem h).mpr ⟨hh, hnot, hss⟩
  · intro h hh
    have hh4 : h ∈ M₄ := hM4_eq ▸ hh
    obtain ⟨hhI, hnot, _⟩ := (hM4_mem h).mp hh4
    exact ⟨hhI, hnot, hM4_gt h hh4, hM2_spec h hh⟩

end Erdos561
