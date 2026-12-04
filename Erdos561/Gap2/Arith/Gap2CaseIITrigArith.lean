module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset

namespace Erdos561

/-- Helper: split `∑ h ∈ Icc 1 D, f h` at `M` (`M ≤ D`). -/
lemma sum_Icc_split_at {D M : ℕ} (hMD : M ≤ D) (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      (∑ h ∈ Finset.Icc 1 M, f h) + ∑ h ∈ Finset.Icc (M + 1) D, f h := by
  have hunion : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hunion, Finset.sum_union hdisj]

/-- Case C1 (`dpZ` at `M`): every `h ∈ Icc 1 M` has `W h ≤ Δ + W' h`, and every `h ∈ Icc (M + 1) D`
has `W h ≤ Δ + tau h`. -/
lemma trig_C1_dpZ_arith {D M Δ E_const need eH : ℕ} (hMD : M ≤ D)
    (hBonus : need ≤ E_const) (W W' tau : ℕ → ℕ)
    (hdpZ : (∑ h ∈ Finset.Icc 1 M, W' h) + ∑ h ∈ Finset.Icc (M + 1) D, tau h ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 M, W h ≤ Δ + W' h)
    (hhi : ∀ h ∈ Finset.Icc (M + 1) D, W h ≤ Δ + tau h) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  rw [sum_Icc_split_at hMD W]
  have h1 : ∑ h ∈ Finset.Icc 1 M, W h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
    calc ∑ h ∈ Finset.Icc 1 M, W h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + W' h) := Finset.sum_le_sum hlow
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have h2 : ∑ h ∈ Finset.Icc (M + 1) D, W h ≤ (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tau h := by
    calc ∑ h ∈ Finset.Icc (M + 1) D, W h
        ≤ ∑ h ∈ Finset.Icc (M + 1) D, (Δ + tau h) := Finset.sum_le_sum hhi
      _ = (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tau h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : D + 1 - (M + 1) = D - M := by omega
          rw [this]
  have hmul : M * Δ + (D - M) * Δ = D * Δ := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hMD]
  omega

/-- Case C4 (`dpAB` at `M`): skips `M + 1`, closes whenever the skipped layer `W (M + 1)`
is paid for by `Bonus` plus the net surplus on `Icc (M + 2) D`. -/
lemma trig_C4_dpAB_arith {D M Δ E_const need eH : ℕ} (hMD : M + 1 ≤ D)
    (W W' tau : ℕ → ℕ)
    (hdpAB : (∑ h ∈ Finset.Icc 1 M, W' h) + ∑ h ∈ Finset.Icc (M + 2) D, tau h ≤ eH)
    (hlow : ∀ h ∈ Finset.Icc 1 M, W h ≤ Δ + W' h)
    (hpay : W (M + 1) + (∑ h ∈ Finset.Icc (M + 2) D, W h) + need ≤
      (D - M) * Δ + E_const + ∑ h ∈ Finset.Icc (M + 2) D, tau h) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  have hsp1 := sum_Icc_split_at (by omega : M ≤ D) W
  have hsp2 : ∑ h ∈ Finset.Icc (M + 1) D, W h = W (M + 1) + ∑ h ∈ Finset.Icc (M + 2) D, W h := by
    have h1 : Finset.Icc (M + 1) D = insert (M + 1) (Finset.Icc (M + 2) D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have h1 : ∑ h ∈ Finset.Icc 1 M, W h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
    calc ∑ h ∈ Finset.Icc 1 M, W h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + W' h) := Finset.sum_le_sum hlow
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, W' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmul : M * Δ + (D - M) * Δ = D * Δ := by
    have : M + (D - M) = D := by omega
    nlinarith
  omega

end Erdos561
