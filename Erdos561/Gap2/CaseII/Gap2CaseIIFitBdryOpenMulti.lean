module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtRem
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenContext

public section

open SimpleGraph Finset

namespace Erdos561

private lemma countGe_mul_le_of_tiny {a : List ℕ} (ha : IsValidSeq a) {U w : ℕ}
    (hU : 2 ≤ U) (htiny : a.length + excessSum a ≤ w) : U * countGe a U ≤ w := by
  have hcount : countGe a U ≤ a.length := by
    rw [← countGe_one_eq_length ha]
    exact countGe_antitone_nat a (by omega)
  have hprod := mul_countGe_le_excessSum ha hU
  have hU1 : 1 ≤ U := le_trans (by decide) hU
  calc
    U * countGe a U = ((U - 1) + 1) * countGe a U := by rw [Nat.sub_add_cancel hU1]
    _ = (U - 1) * countGe a U + countGe a U := by rw [Nat.add_mul, one_mul]
    _ ≤ w := by linarith only [hcount, hprod, htiny]

private lemma untriggered_slice_indices {U V w b x y : ℕ}
    (hU : 2 ≤ U) (hV : 3 ≤ V) (hsize : w + 2 ≤ x + y)
    (hx : U * x ≤ w) (hy : (V + 1) * y ≤ 2 * w + 1 + b)
    (hb : 3 * b ≤ 2 * w) : U = 2 ∧ (V = 3 ∨ V = 4) := by
  have hUle : U ≤ 2 := by
    by_contra! hU3
    have hx3 := (Nat.mul_le_mul_right x hU3).trans hx
    have hy4 := (Nat.mul_le_mul_right y (show 4 ≤ V + 1 by omega)).trans hy
    linarith only [hx3, hy4, hsize, hb]
  have hVle : V ≤ 4 := by
    by_contra! hV5
    have hx2 := (Nat.mul_le_mul_right x hU).trans hx
    have hy6 := (Nat.mul_le_mul_right y (show 6 ≤ V + 1 by omega)).trans hy
    linarith only [hx2, hy6, hsize, hb]
  exact ⟨le_antisymm hUle hU, by omega⟩

private lemma positive_slice_sum {W Δ w x y : ℕ} (hpos : Δ < W)
    (hle : W + w ≤ Δ + (x + y - 1)) : w + 2 ≤ x + y := by omega

/-- With a blue trigger at two, a non-ZO layer violating its single-slice bound
has an interior slice. Every such untriggered slice is (2,3) or (2,4). -/
theorem fitBdry_open_multi_slice {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (htiny : w.a'.length + excessSum w.a' ≤ w.w_star)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (htrig : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) (hnot : ¬ IsZOCovered ctx h)
    (hbad : ¬ (layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1))) :
    ∃ U V : ℕ, 2 ≤ U ∧ 2 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) ∧
      w.w_star + 2 ≤ countGe w.a' U + countGe w.b' V ∧
      (gap2Q w.w_star w.b_star V < countGe w.b' V ∨
        (U = 2 ∧ (V = 3 ∨ V = 4))) := by
  obtain ⟨U, V, hU1, hV2, hUV, hle⟩ := fitBdry_nonZO_uv_of_noRedFB htop.hk0 w hnoRedFB hh hnot
  have hU2 : 2 ≤ U := by
    by_contra! hsmall
    have hUeq : U = 1 := le_antisymm (Nat.le_of_lt_succ hsmall) hU1
    have hVeq : V = h := by omega
    rw [hUeq, hVeq, countGe_one_eq_length w.ha'] at hle
    exact hbad hle
  have hpos : ctx.Δ < layerW ctx.F h := by
    by_contra! hsmall
    exact hnot ⟨0, h - 1, Nat.zero_add _, Or.inl rfl, le_trans hsmall (Nat.le_add_right ..)⟩
  have hsize := positive_slice_sum hpos hle
  refine ⟨U, V, hU2, hV2, hUV, hle, hsize, ?_⟩
  by_cases hy : gap2Q w.w_star w.b_star V < countGe w.b' V
  · exact Or.inl hy
  have hV3 : 3 ≤ V := by
    by_contra! hsmall
    have hVeq : V = 2 := le_antisymm (Nat.le_of_lt_succ hsmall) hV2
    exact hy (hVeq ▸ htrig)
  have hyq := (Nat.mul_le_mul_left (V + 1) (Nat.le_of_not_gt hy)).trans (gap2Q_mul_le ..)
  have hb := htop.hbdry3 w.K_star w.hK
  change 3 * w.b_star ≤ ctx.D - 1 at hb
  have hD := (ctx.hcomp w.K_star w.hK).hge
  have hb' : 3 * w.b_star ≤ 2 * w.w_star := by
    have hcard := w.hK_card
    omega
  exact Or.inr (untriggered_slice_indices hU2 hV3 hsize (countGe_mul_le_of_tiny w.ha' hU2 htiny) hyq hb')

private lemma violating_not_single {W Δ w s y : ℕ} (hs : s ≤ w) (hs1 : 1 ≤ s)
    (hgt : Δ + (y - (w + 1 - s)) < W) : ¬ (W + w ≤ Δ + (s + y - 1)) := by
  intro hle
  set c := w + 1 - s with hceq
  have hcs : c + s = w + 1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hsum : 1 ≤ s + y := le_trans hs1 (Nat.le_add_right ..)
  have hlin : W + c ≤ Δ + y := by linarith only [hle, hcs, Nat.sub_add_cancel hsum]
  by_cases hy : c ≤ y
  · linarith only [hgt, hlin, Nat.sub_add_cancel hy]
  · linarith only [hgt, hlin, Nat.lt_of_not_ge hy, Nat.zero_le (y - c)]

/-- The alternatives left after a trigger at two and failure of the `x₂ > 0`,
high-single-slice test. In the zero-count alternative the overflowing blue index
lies strictly below the original trapped boundary. -/
inductive FitBdryMultiResidual {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) : Prop
  | zero (hx : countGe w.a' 2 = 0) {V : ℕ} (hV : 2 ≤ V) (hlt : V < h₀)
      (hy : w.w_star + 2 ≤ countGe w.b' V)
  | high (hx : 1 ≤ countGe w.a' 2) {h U V : ℕ} (hh : h ∈ Icc 4 ctx.D)
      (hn : ¬ IsZOCovered ctx h)
      (hbad : ¬ (layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)))
      (hU : 2 ≤ U) (hV : 2 ≤ V) (hsum : U + V = h + 1)
      (hdom : layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1))
      (hsize : w.w_star + 2 ≤ countGe w.a' U + countGe w.b' V)
      (hkind : gap2Q w.w_star w.b_star V < countGe w.b' V ∨ U = 2 ∧ (V = 3 ∨ V = 4))

theorem fitBdry_open_multi_residual {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ h₁ : ℕ} (w : TrappedWitness ctx h₀) (o : FitBdryOneFitOverflow w)
    (v : FitBdryViolatingSlice w h₁)
    (hno : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (htrig : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hnot : ¬ (1 ≤ countGe w.a' 2 ∧ ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1))) :
    FitBdryMultiResidual w := by
  classical
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA, w.hK_card, Nat.zero_le (excessSum w.a')]
  have htiny : w.a'.length + excessSum w.a' ≤ w.w_star := by
    have he := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
    linarith only [he, Nat.sub_add_cancel (Nat.le_succ_of_le hs)]
  by_cases hx : 1 ≤ countGe w.a' 2
  · have hbad : ¬ ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
        layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1) :=
      fun h => hnot ⟨hx, h⟩
    push Not at hbad
    obtain ⟨h, hh, hn, hg⟩ := hbad
    have hh2 : h ∈ Icc 2 ctx.D :=
      Finset.mem_Icc.mpr ⟨le_trans (by decide) (Finset.mem_Icc.mp hh).1, (Finset.mem_Icc.mp hh).2⟩
    have hv := Nat.not_le_of_lt hg
    obtain ⟨U, V, hU, hV, hsum, hdom, hsize, hkind⟩ := fitBdry_open_multi_slice htop w htiny hno htrig hh2 hn hv
    exact .high hx hh hn hv hU hV hsum hdom hsize hkind
  · have hz : countGe w.a' 2 = 0 := Nat.eq_zero_of_not_pos hx
    obtain ⟨U, V, hU, hV, _, _, hsize, _⟩ := fitBdry_open_multi_slice htop w htiny hno htrig v.hh v.hnotZO
      (violating_not_single hs (isValidSeq_length_pos w.ha') v.hgt)
    have hxu : countGe w.a' U = 0 := Nat.eq_zero_of_le_zero (hz ▸ countGe_antitone_nat w.a' hU)
    rw [hxu, Nat.zero_add] at hsize
    have hv0 : w.v = h₀ := by linarith only [w.huv, o.hu1]
    have hy_at_v : countGe w.b' w.v ≤ w.w_star := le_trans w.hyv_hi (Nat.sub_le ..)
    have hy0 : countGe w.b' h₀ ≤ w.w_star := (congrArg (countGe w.b') hv0) ▸ hy_at_v
    apply FitBdryMultiResidual.zero hz hV _ hsize
    by_contra! hle
    have hyV := (countGe_antitone_nat w.b' hle).trans hy0
    linarith only [hsize, hyV]

end Erdos561
