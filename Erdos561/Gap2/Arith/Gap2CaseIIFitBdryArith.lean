module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset

namespace Erdos561

/-- Pure `ℕ` `k = 0` shift-cancellation identity: for any `x₀, x₁ ≤ d`, if `x₁ < a` and `d - x₁ < b`,
then `(a - x₁) + (b - (d - x₁)) ≤ (a - x₀) + (b - (d - x₀))`. -/
lemma fitBdry_k0_shift_cancel {x₀ x₁ d a b : ℕ}
    (hx₀ : x₀ ≤ d) (hx₁ : x₁ ≤ d) (ha : x₁ < a) (hb : d - x₁ < b) :
    (a - x₁) + (b - (d - x₁)) ≤ (a - x₀) + (b - (d - x₀)) := by
  omega

/-- Max-cut blue degree bound: `2 * d_same ≤ d_in`, `d_in + d_bdry ≤ D`, `d_bdry ≤ bstar`,
and `D + bstar < 2 * h` imply `d_same + d_bdry < h`. -/
lemma fitBdry_maxcut_deg_bound {d_same d_in d_bdry D bstar h : ℕ}
    (hsame : 2 * d_same ≤ d_in) (hdeg : d_in + d_bdry ≤ D)
    (hbdry : d_bdry ≤ bstar) (h2h : D + bstar < 2 * h) :
    d_same + d_bdry < h := by
  omega

/-- Generic `dpZ` arithmetic closure from per-layer loss/surplus accounting. -/
lemma fitBdry_dpZ_sum_close {D M Δ E_const need eH : ℕ} (hMD : M ≤ D)
    (W W' tau : ℕ → ℕ)
    (hdpZ : (∑ h ∈ Finset.Icc 1 M, W' h) + (∑ h ∈ Finset.Icc (M + 1) D, tau h) ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 M, W h ≤ Δ + W' h)
    (htail : (∑ h ∈ Finset.Icc (M + 1) D, W h) + need ≤
      (D - M) * Δ + E_const + ∑ h ∈ Finset.Icc (M + 1) D, tau h) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  have hsplit : ∑ h ∈ Finset.Icc 1 D, W h =
      (∑ h ∈ Finset.Icc 1 M, W h) + ∑ h ∈ Finset.Icc (M + 1) D, W h := by
    have hunion : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hhead : ∑ h ∈ Finset.Icc 1 M, W h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
    calc ∑ h ∈ Finset.Icc 1 M, W h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + W' h) := Finset.sum_le_sum hlow
      _ = (∑ _ ∈ Finset.Icc 1 M, Δ) + ∑ h ∈ Finset.Icc 1 M, W' h := Finset.sum_add_distrib
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmul : M * Δ + (D - M) * Δ = D * Δ := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hMD]
  omega

end Erdos561
