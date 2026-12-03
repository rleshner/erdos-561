module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public section

open Finset

namespace Erdos561

/-- Pure `ℕ` `k = 0` shift-cancellation identity: for any `x₀, x₁ ≤ d`, if `x₁ < a` and `d - x₁ < b`,
then `(a - x₁) + (b - (d - x₁)) ≤ (a - x₀) + (b - (d - x₀))`. -/
lemma fitBdry_k0_shift_cancel {x₀ x₁ d a b : ℕ}
    (hx₀ : x₀ ≤ d) (hx₁ : x₁ ≤ d) (ha : x₁ < a) (hb : d - x₁ < b) :
    (a - x₁) + (b - (d - x₁)) ≤ (a - x₀) + (b - (d - x₀)) := by
  omega

/-- From `Y ≤ 2 * c - E_a + tau`, we get `2 * (Y - c) ≤ Y + tau` (cancelling `c` completely!)
and if `tau < Y - c` then `E_a < c` and `1 ≤ c`. -/
lemma fitBdry_U_cancel {Y c E_a tau : ℕ} (hU : Y ≤ 2 * c - E_a + tau) :
    2 * (Y - c) ≤ Y + tau ∧ (tau < Y - c → E_a < c ∧ 1 ≤ c) := by
  constructor <;> omega

/-- Pure arithmetic closure of `peelDrop_M1_blue_tight` + `fitBdry_U_cancel`! -/
lemma fitBdry_peelM1_close {D Δ w s c b_len need E_const eH : ℕ}
    (hD1 : 1 ≤ D) (hs_pos : 1 ≤ s) (hs_le : s ≤ w) (hc : c = w + 1 - s)
    (hBonus : need + 1 ≤ E_const)
    (W Y tau : ℕ → ℕ)
    (hpeel : 2 * b_len + (∑ h ∈ Finset.Icc 2 D, Y h) + 2 * (s - 1) +
        (∑ h ∈ Finset.Icc 2 D, tau h) ≤ 2 * w + 1 + 2 * eH)
    (hW1 : W 1 + w ≤ Δ + s + b_len - 1)
    (hWh : ∀ h ∈ Finset.Icc 2 D, W h ≤ Δ + (Y h - c) ∧ Y h ≤ 2 * c + tau h) :
    (∑ h ∈ Finset.Icc 1 D, W h) + need ≤ D * Δ + E_const + eH := by
  have hsplit : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 D := by simp
  have hsum_W : ∑ h ∈ Finset.Icc 1 D, W h = W 1 + ∑ h ∈ Finset.Icc 2 D, W h := by
    rw [hsplit, Finset.sum_insert hnot1]
  have h2_tail : 2 * ∑ h ∈ Finset.Icc 2 D, W h ≤
      2 * (D - 1) * Δ + (∑ h ∈ Finset.Icc 2 D, Y h) + (∑ h ∈ Finset.Icc 2 D, tau h) := by
    have hper : ∀ h ∈ Finset.Icc 2 D, 2 * W h ≤ 2 * Δ + Y h + tau h := fun h hh => by
      have ⟨h1, h2⟩ := hWh h hh; omega
    calc 2 * ∑ h ∈ Finset.Icc 2 D, W h
        = ∑ h ∈ Finset.Icc 2 D, (2 * W h) := by rw [Finset.mul_sum]
      _ ≤ ∑ h ∈ Finset.Icc 2 D, (2 * Δ + Y h + tau h) := Finset.sum_le_sum hper
      _ = (∑ h ∈ Finset.Icc 2 D, (2 * Δ + Y h)) + ∑ h ∈ Finset.Icc 2 D, tau h := Finset.sum_add_distrib
      _ = (∑ _ ∈ Finset.Icc 2 D, (2 * Δ)) + (∑ h ∈ Finset.Icc 2 D, Y h) + ∑ h ∈ Finset.Icc 2 D, tau h := by
          rw [Finset.sum_add_distrib]
      _ = 2 * (D - 1) * Δ + (∑ h ∈ Finset.Icc 2 D, Y h) + ∑ h ∈ Finset.Icc 2 D, tau h := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have hcard : D + 1 - 2 = D - 1 := by omega
          rw [hcard]; ring_nf
  have hD_mul : 2 * (D - 1) * Δ + 2 * Δ = 2 * (D * Δ) := by
    have : (D - 1) + 1 = D := by omega
    nlinarith
  have h2W1 : 2 * W 1 + 2 * c ≤ 2 * Δ + 2 * b_len := by omega
  omega

/-- Antitone tail-sum cancellation lemma for fixed-size max-cut!
If `k` is antitone on `Icc 1 D` and `∑_{1..D} k h ≤ D * c + E`, then for any `M ≤ D`:
- if `k (M + 1) ≤ c`, then `∑_{M+1..D} k h ≤ (D - M) * c`;
- if `c + 1 ≤ k (M + 1)`, then `∑_{M+1..D} k h ≤ (D - M) * c + (E - M)`. -/
lemma fitBdry_antitone_tail_sum {D M c E : ℕ} (hMD : M ≤ D) (k : ℕ → ℕ)
    (hanti : ∀ i j, 1 ≤ i → i ≤ j → j ≤ D → k j ≤ k i)
    (hsum : ∑ h ∈ Finset.Icc 1 D, k h ≤ D * c + E) :
    (M < D → k (M + 1) ≤ c → ∑ h ∈ Finset.Icc (M + 1) D, k h ≤ (D - M) * c) ∧
    (M < D → c + 1 ≤ k (M + 1) → ∑ h ∈ Finset.Icc (M + 1) D, k h + M ≤ (D - M) * c + E) ∧
    ∑ h ∈ Finset.Icc (M + 1) D, k h ≤ (D - M) * c + (E - M) := by
  have hsplit : ∑ h ∈ Finset.Icc 1 D, k h =
      (∑ h ∈ Finset.Icc 1 M, k h) + ∑ h ∈ Finset.Icc (M + 1) D, k h := by
    have hunion : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hunion, Finset.sum_union hdisj]
  have h1 : M < D → k (M + 1) ≤ c → ∑ h ∈ Finset.Icc (M + 1) D, k h ≤ (D - M) * c := by
    intro hlt hle
    calc ∑ h ∈ Finset.Icc (M + 1) D, k h
        ≤ ∑ _ ∈ Finset.Icc (M + 1) D, c :=
          Finset.sum_le_sum (fun h hh => le_trans (hanti (M + 1) h (by omega)
            (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2) hle)
      _ = (D - M) * c := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]; congr 1; omega
  have h2 : M < D → c + 1 ≤ k (M + 1) → ∑ h ∈ Finset.Icc (M + 1) D, k h + M ≤ (D - M) * c + E := by
    intro hlt hge
    have hhead : M * (c + 1) ≤ ∑ h ∈ Finset.Icc 1 M, k h := by
      calc M * (c + 1)
          = ∑ _ ∈ Finset.Icc 1 M, (c + 1) := by
            rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
        _ ≤ ∑ h ∈ Finset.Icc 1 M, k h :=
            Finset.sum_le_sum (fun h hh => le_trans hge (hanti h (M + 1)
              (Finset.mem_Icc.mp hh).1 (by have := (Finset.mem_Icc.mp hh).2; omega) (by omega)))
    have hmul1 : M * (c + 1) = M * c + M := by ring
    have hmul2 : (D - M) * c + M * c = D * c := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hMD]
    omega
  refine ⟨h1, h2, ?_⟩
  by_cases hlt : M < D
  · by_cases hle : k (M + 1) ≤ c
    · have := h1 hlt hle; omega
    · have := h2 hlt (by omega); omega
  · have hemp : Finset.Icc (M + 1) D = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]; omega

/-- Max-cut blue degree bound: `2 * d_same ≤ d_in`, `d_in + d_bdry ≤ D`, `d_bdry ≤ bstar`,
and `D + bstar < 2 * h` imply `d_same + d_bdry < h`. -/
lemma fitBdry_maxcut_deg_bound {d_same d_in d_bdry D bstar h : ℕ}
    (hsame : 2 * d_same ≤ d_in) (hdeg : d_in + d_bdry ≤ D)
    (hbdry : d_bdry ≤ bstar) (h2h : D + bstar < 2 * h) :
    d_same + d_bdry < h := by
  omega

/-- Floor-division superadditivity bound for `S ∪ I` star-packing (`|S| = w - c`, `|I| = w + c + 1`). -/
lemma fitBdry_S_bdry_piece_bound {w c h : ℕ} (hc : c ≤ w) :
    (w - c) / (h + 1) + (w + c + 1) / (h + 1) ≤ (2 * w + 1) / (h + 1) := by
  have hpos : 0 < h + 1 := Nat.succ_pos h
  rw [Nat.le_div_iff_mul_le hpos]
  have h1 := Nat.div_mul_le_self (w - c) (h + 1)
  have h2 := Nat.div_mul_le_self (w + c + 1) (h + 1)
  rw [Nat.add_mul]; omega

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
