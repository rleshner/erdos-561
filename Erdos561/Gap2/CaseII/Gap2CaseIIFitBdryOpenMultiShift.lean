module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2Gt

public section

open SimpleGraph Finset

namespace Erdos561

private lemma eq_add_of_sub_pos {n z a : ℕ} (he : a = n - z) (ha : 1 ≤ a) : n = z + a := by
  have hz : z ≤ n := by
    by_contra! hlt
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)] at he
    linarith only [ha, he]
  linarith only [he, Nat.sub_add_cancel hz]

private lemma sub_sum_bound (a b : ℕ) : a ≤ a - b + b := by omega

private lemma rest_counts {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) (hk : ctx.k = 0) :
    ∃ z ∈ ctx.S_rest w.K_star,
      (∀ U, countGe w.a' U = countGe ctx.n U - z) ∧
      (∀ V, countGe w.b' V = countGe ctx.m V - (ctx.d + ctx.Δ_rest w.K_star - z)) := by
  obtain ⟨x, hx, ha, hb⟩ := fitBdry_k0_witness_shift w hk
  refine ⟨x + w.W₁, fitBdry_shift_mem_S_rest w hx, ?_, ?_⟩
  · intro U
    change countGe (w.a.drop w.W₁) U = _
    rw [ha, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2]
  · intro V
    change countGe (w.b.drop (w.W₂ + ctx.X.card)) V = _
    rw [hb, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2]
    have hd := ctx.hS x hx
    have hs : w.W₁ + w.w_star + w.W₂ + ctx.X.card = ctx.Δ := w.hsumΔ
    have he : ctx.Δ = ctx.Δ_rest w.K_star + w.w_star := ctx.Δ_eq_Δ_rest_add w.hK
    have hh : x + w.W₁ ≤ ctx.d + ctx.Δ_rest w.K_star := by
      linarith only [hs, he, hd, Nat.zero_le w.W₂, Nat.zero_le ctx.X.card]
    congr 1
    linarith only [hs, he, Nat.sub_add_cancel hd, Nat.sub_add_cancel hh]

/-- Evaluate a trapped witness against the short counts at an arbitrary other
witness. Both may have different distinguished components. -/
theorem fitBdry_open_multi_compare_witness {ctx : CaseIICtx} {h j : ℕ}
    (w : TrappedWitness ctx j) (other : TrappedWitness ctx h) (hk : ctx.k = 0) :
    layerW ctx.F h + w.w_star ≤ ctx.Δ +
      (countGe w.a' other.u + countGe w.b' other.v - 1) := by
  obtain ⟨z, hz, az, bz⟩ := rest_counts w hk
  obtain ⟨p, hp, ap, bp⟩ := rest_counts other hk
  have hzle := ctx.hS_rest w.K_star z hz
  have hple := ctx.hS_rest other.K_star p hp
  have hn := eq_add_of_sub_pos (ap other.u)
    (le_trans (by omega : 1 ≤ ctx.X.card + 2) other.hxu_lo)
  have hm := eq_add_of_sub_pos (bp other.v) (le_trans (by decide) other.hyv_lo)
  have hn' := sub_sum_bound (countGe ctx.n other.u) z
  have hm' := sub_sum_bound (countGe ctx.m other.v) (ctx.d + ctx.Δ_rest w.K_star - z)
  rw [← az other.u] at hn'
  rw [← bz other.v] at hm'
  have ha : ctx.Δ = ctx.Δ_rest w.K_star + w.w_star := ctx.Δ_eq_Δ_rest_add w.hK
  have hb : ctx.Δ = ctx.Δ_rest other.K_star + other.w_star := ctx.Δ_eq_Δ_rest_add other.hK
  have hs : other.W₁ + other.w_star + other.W₂ + ctx.X.card = ctx.Δ := other.hsumΔ
  have wh := other.hWh
  change layerW ctx.F h = (other.W₁ + other.W₂ + ctx.X.card) +
    (countGe other.a' other.u + countGe other.b' other.v - 1) at wh
  have hpos : 1 ≤ countGe other.a' other.u + countGe other.b' other.v :=
    le_trans (le_trans (by omega : 1 ≤ ctx.X.card + 2) other.hxu_lo) (Nat.le_add_right ..)
  have hle : countGe other.a' other.u + countGe other.b' other.v +
      ctx.Δ_rest other.K_star ≤ countGe w.a' other.u + countGe w.b' other.v + ctx.Δ_rest w.K_star := by
    linarith only [hn, hm, hn', hm', Nat.sub_add_cancel hzle, Nat.sub_add_cancel hple]
  linarith only [hle, wh, ha, hb, hs, Nat.sub_add_cancel hpos,
    sub_sum_bound (countGe w.a' other.u + countGe w.b' other.v) 1]

end Erdos561
