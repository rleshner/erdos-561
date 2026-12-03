module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Abel Summation Identities -/

/-- Telescoping sum of step differences `∑_{k=1}^{a1} (x k - x (k+1)) = x 1`. -/
lemma gap2_sum_step_eq {a1 : ℕ} {x : ℕ → ℕ}
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k) (hzero : x (a1 + 1) = 0) :
    ∑ k ∈ Finset.Icc 1 a1, (x k - x (k + 1)) = x 1 := by
  induction a1 with
  | zero => simp [hzero]
  | succ m ih =>
    have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [h1, Finset.sum_insert hnot]
    cases m with
    | zero => simp [hzero]
    | succ m' =>
      have hrec : ∑ k ∈ Finset.Icc 1 (m' + 1), (x k - x (k + 1)) + x (m' + 2) = x 1 := by
        have hstep : ∀ n (f : ℕ → ℕ), (∀ k, 1 ≤ k → k ≤ n → f (k + 1) ≤ f k) →
            ∑ k ∈ Finset.Icc 1 n, (f k - f (k + 1)) + f (n + 1) = f 1 := by
          intro n f hf
          induction n with
          | zero => simp
          | succ n' ihn =>
            have hI : Finset.Icc 1 (n' + 1) = insert (n' + 1) (Finset.Icc 1 n') := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnm : n' + 1 ∉ Finset.Icc 1 n' := by simp
            rw [hI, Finset.sum_insert hnm]
            have hle := hf (n' + 1) (by omega) (le_rfl)
            have hprev := ihn (fun k hk1 hk2 => hf k hk1 (by omega))
            omega
        exact hstep (m' + 1) x (fun k hk1 hk2 => hant k hk1 (by omega))
      have hle := hant (m' + 2) (by omega) le_rfl
      have h0 : x (m' + 2 + 1) = 0 := hzero
      change ∑ k ∈ Finset.Icc 1 (m' + 1), (x k - x (k + 1)) + x (m' + 2) = x 1 at hrec
      change (x (m' + 2) - x (m' + 2 + 1)) + ∑ k ∈ Finset.Icc 1 (m' + 1), (x k - x (k + 1)) = x 1
      omega

/-- Tail Abel sum: for `1 ≤ u ≤ a1`, `∑_{k=u}^{a1} (x k - x (k+1)) = x u`. -/
lemma gap2_sum_step_tail_eq {a1 u : ℕ} {x : ℕ → ℕ}
    (hu1 : 1 ≤ u) (hua : u ≤ a1)
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k) (hzero : x (a1 + 1) = 0) :
    ∑ k ∈ Finset.Icc u a1, (x k - x (k + 1)) = x u := by
  have hshift : ∑ k ∈ Finset.Icc u a1, (x k - x (k + 1)) =
      ∑ j ∈ Finset.Icc 1 (a1 + 1 - u), (x (j + u - 1) - x (j + u)) := by
    refine Finset.sum_bij (fun k _ => k + 1 - u) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      refine ⟨j + u - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact congrArg₂ (· - ·) (congrArg x (by omega)) (congrArg x (by omega))
  rw [hshift]
  have h := gap2_sum_step_eq (a1 := a1 + 1 - u) (x := fun j => x (j + u - 1))
    (fun k hk1 hk2 => by
      have heq : k + 1 + u - 1 = (k + u - 1) + 1 := by omega
      rw [heq]; exact hant (k + u - 1) (by omega) (by omega))
    (by
      have heq : a1 + 1 - u + 1 + u - 1 = a1 + 1 := by omega
      rw [heq]; exact hzero)
  have h1 : 1 + u - 1 = u := by omega
  rw [h1] at h
  convert h using 2 with j hj
  have hj1 := (Finset.mem_Icc.mp hj).1
  have heq : j + 1 + u - 1 = j + u := by omega
  rw [heq]

/-- Weighted Abel sum: `∑_{k=1}^{a1} k * (x k - x (k+1)) = ∑_{u=1}^{a1} x u`. -/
lemma gap2_sum_mul_step_eq {a1 : ℕ} {x : ℕ → ℕ}
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k) (hzero : x (a1 + 1) = 0) :
    ∑ k ∈ Finset.Icc 1 a1, k * (x k - x (k + 1)) = ∑ u ∈ Finset.Icc 1 a1, x u := by
  calc ∑ k ∈ Finset.Icc 1 a1, k * (x k - x (k + 1))
      = ∑ k ∈ Finset.Icc 1 a1, ∑ _u ∈ Finset.Icc 1 k, (x k - x (k + 1)) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    _ = ∑ k ∈ Finset.Icc 1 a1, ∑ u ∈ Finset.Icc 1 a1, if u ≤ k then x k - x (k + 1) else 0 := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u; simp only [Finset.mem_Icc, Finset.mem_filter]
          have := (Finset.mem_Icc.mp hk).2; omega
    _ = ∑ u ∈ Finset.Icc 1 a1, ∑ k ∈ Finset.Icc 1 a1, if u ≤ k then x k - x (k + 1) else 0 :=
          Finset.sum_comm
    _ = ∑ u ∈ Finset.Icc 1 a1, ∑ k ∈ Finset.Icc u a1, (x k - x (k + 1)) := by
          refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext k; simp only [Finset.mem_Icc, Finset.mem_filter]
          have := (Finset.mem_Icc.mp hu).1; omega
    _ = ∑ u ∈ Finset.Icc 1 a1, x u :=
          Finset.sum_congr rfl (fun u hu =>
            gap2_sum_step_tail_eq (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hu).2 hant hzero)

/-- Prefix-count Abel identity:
`∑_{h ∈ I} x (u h) = ∑_{k=1}^{a1} P_k * (x k - x (k+1))`
where `P_k = |{h ∈ I | 1 ≤ u h ≤ k}|` and `x j = 0` for `j = 0` or `j > a1`. -/
lemma gap2_sum_x_at_u_eq {a1 : ℕ} {x : ℕ → ℕ} (I : Finset ℕ) (u : ℕ → ℕ)
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k)
    (hzero0 : x 0 = 0) (hzero_gt : ∀ j, a1 < j → x j = 0) :
    ∑ h ∈ I, x (u h) =
      ∑ k ∈ Finset.Icc 1 a1, (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card * (x k - x (k + 1)) := by
  have hzero : x (a1 + 1) = 0 := hzero_gt (a1 + 1) (by omega)
  calc ∑ h ∈ I, x (u h)
      = ∑ h ∈ I, ∑ k ∈ Finset.Icc 1 a1, if 1 ≤ u h ∧ u h ≤ k then x k - x (k + 1) else 0 := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          by_cases h1 : 1 ≤ u h ∧ u h ≤ a1
          · rw [← Finset.sum_filter]
            have hflt : (Finset.Icc 1 a1).filter (fun k => 1 ≤ u h ∧ u h ≤ k) = Finset.Icc (u h) a1 := by
              ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hflt]
            exact (gap2_sum_step_tail_eq h1.1 h1.2 hant hzero).symm
          · have hx0 : x (u h) = 0 := by
              by_cases hu0 : u h = 0
              · rw [hu0, hzero0]
              · exact hzero_gt (u h) (by omega)
            rw [hx0, eq_comm]
            refine Finset.sum_eq_zero (fun k hk => ?_)
            have hk2 := (Finset.mem_Icc.mp hk).2
            rw [if_neg]; omega
    _ = ∑ k ∈ Finset.Icc 1 a1, ∑ h ∈ I, if 1 ≤ u h ∧ u h ≤ k then x k - x (k + 1) else 0 :=
          Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 a1, (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card * (x k - x (k + 1)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- Exact split of `∑ P_k α_k` into `∑ (P_k - k) α_k + S_a` (valid in `ℕ` as an upper bound):
`∑_{k=1}^{a1} P_k * α_k ≤ ∑_{k=1}^{a1} (P_k - k) * α_k + ∑_{u=1}^{a1} x u`. -/
lemma gap2_sum_P_le_excess_add_S {a1 : ℕ} {x : ℕ → ℕ} (P : ℕ → ℕ)
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k) (hzero : x (a1 + 1) = 0) :
    ∑ k ∈ Finset.Icc 1 a1, P k * (x k - x (k + 1)) ≤
      (∑ k ∈ Finset.Icc 1 a1, (P k - k) * (x k - x (k + 1))) + ∑ u ∈ Finset.Icc 1 a1, x u := by
  rw [← gap2_sum_mul_step_eq hant hzero, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Bounding `∑ (P_k - k) α_k` using `M := max_k (P_k - k)` and `A_bad := ∑_{k: P_k - k < M} α_k`:
`∑_{k=1}^{a1} (P_k - k) α_k + A_bad ≤ M * x 1` (whenever `1 ≤ M` and `∀ k, P_k - k ≤ M`). -/
lemma gap2_sum_excess_add_bad_le {a1 M : ℕ} {x P : ℕ → ℕ}
    (hPle : ∀ k ∈ Finset.Icc 1 a1, P k - k ≤ M)
    (hant : ∀ k, 1 ≤ k → k ≤ a1 → x (k + 1) ≤ x k) (hzero : x (a1 + 1) = 0) :
    (∑ k ∈ Finset.Icc 1 a1, (P k - k) * (x k - x (k + 1))) +
      (∑ k ∈ (Finset.Icc 1 a1).filter (fun k => P k - k < M), (x k - x (k + 1))) ≤ M * x 1 := by
  rw [← gap2_sum_step_eq hant hzero, Finset.mul_sum]
  have hflt : ∑ k ∈ (Finset.Icc 1 a1).filter (fun k => P k - k < M), (x k - x (k + 1)) =
      ∑ k ∈ Finset.Icc 1 a1, if P k - k < M then x k - x (k + 1) else 0 := Finset.sum_filter ..
  rw [hflt, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hle := hPle k hk
  by_cases hlt : P k - k < M
  · rw [if_pos hlt]
    have : (P k - k + 1) * (x k - x (k + 1)) ≤ M * (x k - x (k + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  · rw [if_neg hlt, add_zero]
    exact Nat.mul_le_mul_right _ hle

/-! ### 2. Unified Lemma 3.1 & Corollary 3.2 -/

/-- **Unified Lemma 3.1**: For any `I ⊆ Icc 1 D`, if every `h ∈ I` satisfies
`(u h = 0 ∨ a1 < u h) ∨ (v h = 0 ∨ b1 < v h) ∨ h + 1 + δ ≤ u h + v h`, then for all
`k ∈ [1, a1]` and `ℓ ∈ [1, b1]`:
`P k + Q ℓ ≤ I.card + (k + ℓ - 1 - δ)`. -/
theorem gap2_prefix_sum_le {D a1 b1 δ : ℕ} (I : Finset ℕ) (hI : I ⊆ Finset.Icc 1 D)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ I, (u h = 0 ∨ a1 < u h) ∨ (v h = 0 ∨ b1 < v h) ∨ h + 1 + δ ≤ u h + v h)
    {k ℓ : ℕ} (hka : k ≤ a1) (hℓb : ℓ ≤ b1) :
    (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card +
      (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card ≤
      I.card + (k + ℓ - 1 - δ) := by
  set A := I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)
  set B := I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)
  have hcard : A.card + B.card = (A ∪ B).card + (A ∩ B).card := (Finset.card_union_add_card_inter A B).symm
  have hunion : (A ∪ B).card ≤ I.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinter : A ∩ B ⊆ Finset.Icc 1 (k + ℓ - 1 - δ) := by
    intro h hh
    have hA := (Finset.mem_inter.mp hh).1
    have hB := (Finset.mem_inter.mp hh).2
    have hhI : h ∈ I := (Finset.mem_filter.mp hA).1
    have hu_bd := (Finset.mem_filter.mp hA).2
    have hv_bd := (Finset.mem_filter.mp hB).2
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp (hI hhI)).1
    rcases huv h hhI with hu_out | hv_out | hsum
    · omega
    · omega
    · exact Finset.mem_Icc.mpr ⟨hh1, by omega⟩
  have hcard_inter : (A ∩ B).card ≤ k + ℓ - 1 - δ := by
    calc (A ∩ B).card ≤ (Finset.Icc 1 (k + ℓ - 1 - δ)).card := Finset.card_le_card hinter
      _ = k + ℓ - 1 - δ := by rw [Nat.card_Icc]; omega
  omega

/-- **Corollary 3.2**: Under Lemma 3.1 on `I = Icc 1 D` with `δ = 0`, for all `k ∈ [1, a1]`
and `ℓ ∈ [1, b1]`, if `k ≤ P k` and `ℓ ≤ Q ℓ`, then `(P k - k) + (Q ℓ - ℓ) ≤ D - 1 - δ`
(and unconditionally `(P k - k) + (Q ℓ - ℓ) ≤ D - 1` whenever `δ = 0` and `P k ≤ D, Q ℓ ≤ D`
and `1 ≤ D`). -/
theorem gap2_Ma_add_Mb_le_of_le {D a1 b1 δ : ℕ} (I : Finset ℕ)
    (hI : I ⊆ Finset.Icc 1 D) (u v : ℕ → ℕ)
    (huv : ∀ h ∈ I, (u h = 0 ∨ a1 < u h) ∨ (v h = 0 ∨ b1 < v h) ∨ h + 1 + δ ≤ u h + v h)
    {k ℓ : ℕ} (hka : k ≤ a1) (hℓb : ℓ ≤ b1) (hδ : δ + 1 ≤ k + ℓ)
    (hPk : k ≤ (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card)
    (hQℓ : ℓ ≤ (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card) :
    ((I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k) +
      ((I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card - ℓ) + 1 + δ ≤ I.card := by
  have h := gap2_prefix_sum_le I hI u v huv hka hℓb
  omega

/-! ### 3. Theorem 3.3 (Exact 10-Line Integer LP Dual) & `(EB1)` -/

/-- **Theorem 3.3 (Exact Integer LP Dual)**:
Closes Step A1 (`ν(H) < min(s', t')`), Case A2-I (both fit in `K*`), and `GOLDEN-PEEL`! -/
theorem gap2_thm33_close {D w s t Sa Sb e Ma Mb : ℕ}
    (hD : 5 ≤ D) (hs : s ≤ w) (ht : t ≤ w) (hst : w + 2 ≤ s + t)
    (hSa : Sa + s ≤ 2 * w + 1) (hSb : Sb + t ≤ 2 * w + 1)
    (hSa_e : Sa + s + t ≤ 2 * w + 2 + e) (hSb_e : Sb + s + t ≤ 2 * w + 2 + e)
    (hMa : Ma ≤ D - 2) (hMb : Mb ≤ D - 2) (hMsum : Ma + Mb ≤ D - 1) :
    Ma * s + Mb * t + Sa + Sb ≤ D * w + e + D := by
  by_cases hew : w ≤ e
  · by_cases hMa0 : Ma = 0
    · subst hMa0
      have h1 : Mb * t ≤ (D - 2) * w := Nat.mul_le_mul hMb ht
      have h2 : (D - 2) * w + 2 * w = D * w := by
        have := Nat.sub_add_cancel (show 2 ≤ D by omega)
        calc (D - 2) * w + 2 * w = (D - 2 + 2) * w := (Nat.add_mul _ _ _).symm
          _ = D * w := by rw [this]
      nlinarith
    · by_cases hMb0 : Mb = 0
      · subst hMb0
        have h1 : Ma * s ≤ (D - 2) * w := Nat.mul_le_mul hMa hs
        have h2 : (D - 2) * w + 2 * w = D * w := by
          have := Nat.sub_add_cancel (show 2 ≤ D by omega)
          calc (D - 2) * w + 2 * w = (D - 2 + 2) * w := (Nat.add_mul _ _ _).symm
            _ = D * w := by rw [this]
        nlinarith
      · have h1 : (Ma - 1) * s + (Mb - 1) * t ≤ (D - 3) * w := by
          have ha1 : (Ma - 1) * s ≤ (Ma - 1) * w := Nat.mul_le_mul_left _ hs
          have hb1 : (Mb - 1) * t ≤ (Mb - 1) * w := Nat.mul_le_mul_left _ ht
          have hsum : (Ma - 1) + (Mb - 1) ≤ D - 3 := by omega
          calc (Ma - 1) * s + (Mb - 1) * t ≤ (Ma - 1) * w + (Mb - 1) * w := Nat.add_le_add ha1 hb1
            _ = ((Ma - 1) + (Mb - 1)) * w := (Nat.add_mul _ _ _).symm
            _ ≤ (D - 3) * w := Nat.mul_le_mul_right _ hsum
        have hMs : Ma * s = (Ma - 1) * s + s := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Ma by omega), Nat.add_mul, one_mul]
        have hMt : Mb * t = (Mb - 1) * t + t := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Mb by omega), Nat.add_mul, one_mul]
        have hDw : (D - 3) * w + 3 * w = D * w := by
          calc (D - 3) * w + 3 * w = (D - 3 + 3) * w := (Nat.add_mul _ _ _).symm
            _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
        omega
  · push Not at hew
    by_cases hMa0 : Ma = 0
    · subst hMa0
      by_cases hMb0 : Mb = 0
      · subst hMb0
        have : 3 * w ≤ D * w := Nat.mul_le_mul_right w (by omega)
        omega
      · have hMt : Mb * t = (Mb - 1) * t + t := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Mb by omega), Nat.add_mul, one_mul]
        have h1 : (Mb - 1) * t ≤ (D - 3) * w := Nat.mul_le_mul (by omega) ht
        have hDw : (D - 3) * w + 3 * w = D * w := by
          calc (D - 3) * w + 3 * w = (D - 3 + 3) * w := (Nat.add_mul _ _ _).symm
            _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
        omega
    · by_cases hMb0 : Mb = 0
      · subst hMb0
        have hMs : Ma * s = (Ma - 1) * s + s := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ Ma by omega), Nat.add_mul, one_mul]
        have h1 : (Ma - 1) * s ≤ (D - 3) * w := Nat.mul_le_mul (by omega) hs
        have hDw : (D - 3) * w + 3 * w = D * w := by
          calc (D - 3) * w + 3 * w = (D - 3 + 3) * w := (Nat.add_mul _ _ _).symm
            _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
        omega
      · by_cases hMa1 : Ma = 1
        · subst hMa1
          by_cases hMb1 : Mb = 1
          · subst hMb1
            have : 4 * w ≤ D * w := Nat.mul_le_mul_right w (by omega)
            omega
          · have hMt : Mb * t = (Mb - 2) * t + 2 * t := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Mb by omega), Nat.add_mul]
            have h1 : (Mb - 2) * t ≤ (D - 4) * w := Nat.mul_le_mul (by omega) ht
            have hDw : (D - 4) * w + 4 * w = D * w := by
              calc (D - 4) * w + 4 * w = (D - 4 + 4) * w := (Nat.add_mul _ _ _).symm
                _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
            omega
        · by_cases hMb1 : Mb = 1
          · subst hMb1
            have hMs : Ma * s = (Ma - 2) * s + 2 * s := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Ma by omega), Nat.add_mul]
            have h1 : (Ma - 2) * s ≤ (D - 4) * w := Nat.mul_le_mul (by omega) hs
            have hDw : (D - 4) * w + 4 * w = D * w := by
              calc (D - 4) * w + 4 * w = (D - 4 + 4) * w := (Nat.add_mul _ _ _).symm
                _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
            omega
          · have hMs : Ma * s = (Ma - 2) * s + 2 * s := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Ma by omega), Nat.add_mul]
            have hMt : Mb * t = (Mb - 2) * t + 2 * t := by
              conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ Mb by omega), Nat.add_mul]
            have h1 : (Ma - 2) * s + (Mb - 2) * t ≤ (D - 5) * w := by
              have ha1 : (Ma - 2) * s ≤ (Ma - 2) * w := Nat.mul_le_mul_left _ hs
              have hb1 : (Mb - 2) * t ≤ (Mb - 2) * w := Nat.mul_le_mul_left _ ht
              calc (Ma - 2) * s + (Mb - 2) * t ≤ (Ma - 2) * w + (Mb - 2) * w := Nat.add_le_add ha1 hb1
                _ = ((Ma - 2) + (Mb - 2)) * w := (Nat.add_mul _ _ _).symm
                _ ≤ (D - 5) * w := Nat.mul_le_mul_right _ (by omega)
            have hDw : (D - 5) * w + 5 * w = D * w := by
              calc (D - 5) * w + 5 * w = (D - 5 + 5) * w := (Nat.add_mul _ _ _).symm
                _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
            omega

/-- **`(EB1)` Instant Closure** when `Ma + Mb ≤ D - 2` OR `w ≤ D` (with `1 ≤ bonus`). -/
theorem gap2_eb1_close {D w s t Sa Sb e bonus Ma Mb : ℕ}
    (hD : 2 ≤ D) (hs : s ≤ w) (ht : t ≤ w) (hbonus : 1 ≤ bonus)
    (heb1 : Sa + Sb ≤ 2 * w + 1 + e)
    (hcase : Ma + Mb ≤ D - 2 ∨ (Ma + Mb ≤ D - 1 ∧ w ≤ D)) :
    Ma * s + Mb * t + Sa + Sb ≤ D * w + e + bonus + D := by
  have hMt : Ma * s + Mb * t ≤ (Ma + Mb) * w := by
    calc Ma * s + Mb * t ≤ Ma * w + Mb * w :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
      _ = (Ma + Mb) * w := (Nat.add_mul _ _ _).symm
  rcases hcase with hle2 | ⟨hle1, hwD⟩
  · have h1 : (Ma + Mb) * w ≤ (D - 2) * w := Nat.mul_le_mul_right w hle2
    have hDw : (D - 2) * w + 2 * w = D * w := by
      calc (D - 2) * w + 2 * w = (D - 2 + 2) * w := (Nat.add_mul _ _ _).symm
        _ = D * w := by rw [Nat.sub_add_cancel hD]
    omega
  · have h1 : (Ma + Mb) * w ≤ (D - 1) * w := Nat.mul_le_mul_right w hle1
    have hDw : (D - 1) * w + w = D * w := by
      calc (D - 1) * w + w = (D - 1 + 1) * w := by rw [Nat.add_mul, one_mul]
        _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
    omega

/-- **`(TIGHT-B)` Dichotomy**: When `Ma + Mb = D - 1` and `(EB1)` does NOT already close,
we obtain the strict deficit bound `A_bad + B_bad + Ma * (w - s) + Mb * (w - t) < w - (D - 1)`
(and in fact `≤ w - D - bonus + 1`). -/
lemma gap2_tight_b {D w s t Sa Sb e bonus Ma Mb Abad Bbad : ℕ}
    (hD : 2 ≤ D) (hs : s ≤ w) (ht : t ≤ w)
    (hMsum : Ma + Mb = D - 1)
    (heb1 : Sa + Sb ≤ 2 * w + 1 + e)
    (hnot : ¬ (Ma * s + Mb * t + Sa + Sb - (Abad + Bbad) ≤ D * w + e + bonus + D)) :
    Abad + Bbad + Ma * (w - s) + Mb * (w - t) + D + bonus ≤ w + 1 := by
  have h1 : Ma * s + Ma * (w - s) = Ma * w := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hs]
  have h2 : Mb * t + Mb * (w - t) = Mb * w := by
    rw [← Nat.mul_add, Nat.add_sub_of_le ht]
  have h3 : Ma * w + Mb * w = (D - 1) * w := by
    rw [← Nat.add_mul, hMsum]
  have hDw : (D - 1) * w + w = D * w := by
    calc (D - 1) * w + w = (D - 1 + 1) * w := by rw [Nat.add_mul, one_mul]
      _ = D * w := by rw [Nat.sub_add_cancel (by omega)]
  omega

/-! ### 4. Subcase III.2: Thunderbolt, Grand Slam, `(MIRACLE)`, & Zero-`b*` `MEGA` -/

/-- **Zero-`b*` `MEGA` Closure for ALL `b1 ≥ 4`** (handles ALL of `ℓ_min = b1`, `ℓ_min = b1 - 1`,
AND `C_b ≠ ∅` simultaneously, with ZERO `b* ≤ 1` and ZERO `Bonus` needed!):
Given cutoff `r` (`3 ≤ r ≤ D - 1`) with `M_a + 1 ≥ r`, `2 * e ≥ 2 * Sb_r - 2 * r * z + (r - 1) * X2 - 2 * (r - 1) - 3`,
and the `(MIRACLE)` upper bound `sumW ≤ D * w - (M_a + 1) * z + X2 + Sb_r - D`, we have
`sumW ≤ D * w + e`! -/
theorem gap2_mega_miracle_close {D w z X2 Sb_r e r Ma1 sumW : ℕ}
    (hr3 : 3 ≤ r) (hrD : r + 1 ≤ D) (hMa : r ≤ Ma1)
    (hmiracle : sumW + Ma1 * z + D ≤ D * w + X2 + Sb_r)
    (hmega : 2 * Sb_r + (r - 1) * X2 ≤ 2 * e + 2 * r * z + 2 * (r - 1) + 3) :
    sumW ≤ D * w + e := by
  have h1 : 2 * X2 ≤ (r - 1) * X2 := Nat.mul_le_mul_right X2 (by omega)
  have h2 : 2 * r * z ≤ 2 * (Ma1 * z) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right z hMa)
  omega

/-- **Grand Slam Inequality**: When `S ⊆ Icc b1 D` and every `h ∈ S` has `v h ≤ b1 - 1`
and `h + 1 ≤ u h + v h`, we have `u h ≥ h + 2 - b1 ∈ [2, a1]`, hence
`∑_{h ∈ S} x (u h) ≤ ∑_{k=2}^{a1} x k`. -/
lemma gap2_grand_slam_sum_le {D a1 b1 : ℕ} (hb1 : 1 ≤ b1) (hsum : a1 + b1 = D + 2)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc b1 D)
    {x u v : ℕ → ℕ}
    (hant : ∀ i j, 1 ≤ i → i ≤ j → x j ≤ x i)
    (huv : ∀ h ∈ S, v h ≤ b1 - 1 ∧ h + 1 ≤ u h + v h) :
    ∑ h ∈ S, x (u h) ≤ ∑ k ∈ Finset.Icc 2 a1, x k := by
  calc ∑ h ∈ S, x (u h)
      ≤ ∑ h ∈ S, x (h + 2 - b1) := by
          refine Finset.sum_le_sum (fun h hh => ?_)
          have hb := (Finset.mem_Icc.mp (hS hh)).1
          have ⟨hv, hadd⟩ := huv h hh
          exact hant (h + 2 - b1) (u h) (by omega) (by omega)
    _ ≤ ∑ h ∈ Finset.Icc b1 D, x (h + 2 - b1) :=
          Finset.sum_le_sum_of_subset hS
    _ = ∑ k ∈ Finset.Icc 2 a1, x k := by
          refine Finset.sum_bij (fun h _ => h + 2 - b1) ?_ ?_ ?_ ?_
          · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
          · intro h1 hh1 h2 hh2 heq; simp only [Finset.mem_Icc] at hh1 hh2; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            exact ⟨k + b1 - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro h _; rfl

/-- **Grand Slam for `ℓ_min = b1`**: When `S ⊆ Icc (b1 + 1) D` and `v h ≤ b1`, `h + 1 ≤ u h + v h`,
we have `u h ≥ h + 1 - b1 ≥ 2`, giving `∑_{h ∈ S} x (u h) ≤ ∑_{k=2}^{a1} x k`! -/
lemma gap2_grand_slam_sum_le_b1 {D a1 b1 : ℕ} (hsum : a1 + b1 = D + 2)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc (b1 + 1) D)
    {x u v : ℕ → ℕ}
    (hant : ∀ i j, 1 ≤ i → i ≤ j → x j ≤ x i)
    (huv : ∀ h ∈ S, v h ≤ b1 ∧ h + 1 ≤ u h + v h) :
    ∑ h ∈ S, x (u h) ≤ ∑ k ∈ Finset.Icc 2 a1, x k := by
  calc ∑ h ∈ S, x (u h)
      ≤ ∑ h ∈ S, x (h + 1 - b1) := by
          refine Finset.sum_le_sum (fun h hh => ?_)
          have hb := (Finset.mem_Icc.mp (hS hh)).1
          have ⟨hv, hadd⟩ := huv h hh
          exact hant (h + 1 - b1) (u h) (by omega) (by omega)
    _ ≤ ∑ h ∈ Finset.Icc (b1 + 1) D, x (h + 1 - b1) :=
          Finset.sum_le_sum_of_subset hS
    _ = ∑ k ∈ Finset.Icc 2 (a1 - 1), x k := by
          refine Finset.sum_bij (fun h _ => h + 1 - b1) ?_ ?_ ?_ ?_
          · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
          · intro h1 hh1 h2 hh2 heq; simp only [Finset.mem_Icc] at hh1 hh2; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            exact ⟨k + b1 - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro h _; rfl
    _ ≤ ∑ k ∈ Finset.Icc 2 a1, x k :=
          Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))

/-! ### 5. Case A2-II Algebraic Closure (ALL `D ≥ 5`, ALL `b*` with `3 * b* < D`!) -/

/-- Helper: `q_u(w, b*) = (2*w + 1 + b*) / (u + 1)` satisfies `(u + 1) * q_u ≤ 2*w + 1 + b*`. -/
def gap2Q (w bstar u : ℕ) : ℕ := (2 * w + 1 + bstar) / (u + 1)

lemma gap2Q_mul_le (w bstar u : ℕ) : (u + 1) * gap2Q w bstar u ≤ 2 * w + 1 + bstar :=
  Nat.mul_div_le (2 * w + 1 + bstar) (u + 1)

lemma gap2Q_anti (w bstar : ℕ) {u1 u2 : ℕ} (h : u1 ≤ u2) :
    gap2Q w bstar u2 ≤ gap2Q w bstar u1 :=
  Nat.div_le_div_left (by omega) (by omega)

/-- **Case A2-II (`b* ≤ 1`, `a1 ≥ 4 ∧ b1 ≥ 4`, OR `D = 5`)**:
Clean `Option A` algebraic closure via `e_3 - save_2 + e_4 + e_5 ≤ save_D + Bonus`. -/
theorem gap2_caseA2II_bstar1_ge4 {D w bstar x2 y2 e3 e4 e5 save2 saveD : ℕ}
    (hb : bstar ≤ 1) (hw : 3 ≤ w)
    (he3 : e3 ≤ x2 + y2 - 1 - w) (hx2 : x2 ≤ gap2Q w bstar 2) (hy2 : y2 ≤ gap2Q w bstar 2)
    (he4 : e4 ≤ gap2Q w bstar 3 + gap2Q w bstar 2 - 1 - w)
    (he5 : (D = 5 ∧ e5 = 0) ∨ (6 ≤ D ∧ e5 ≤ gap2Q w bstar 4 + gap2Q w bstar 2 - 1 - w))
    (hs2 : (x2 - 1) / 3 ≤ save2 ∨ (y2 - 1) / 3 ≤ save2)
    (hsD : (D = 5 ∧ w - gap2Q w bstar 2 ≤ saveD) ∨ (6 ≤ D ∧ w - gap2Q w bstar 3 ≤ saveD)) :
    e3 + e4 + e5 ≤ 1 + save2 + saveD := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  rcases he5 with ⟨rfl, rfl⟩ | ⟨hD6, he5le⟩
  · rcases hsD with ⟨_, hsDle⟩ | ⟨h6, _⟩
    · rcases hs2 with hs2x | hs2y <;> omega
    · omega
  · rcases hsD with ⟨h5, _⟩ | ⟨_, hsDle⟩
    · omega
    · rcases hs2 with hs2x | hs2y <;> omega

private lemma gap2_sum_Icc_cons (a b : ℕ) (h : a ≤ b) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.Icc a b, f x = f a + ∑ x ∈ Finset.Icc (a + 1) b, f x := by
  have hU : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hU, Finset.sum_insert (by simp)]

private lemma gap2_sum_Icc_split (a m b : ℕ) (h1 : a ≤ m + 1) (h2 : m ≤ b) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.Icc a b, f x = (∑ x ∈ Finset.Icc a m, f x) + (∑ x ∈ Finset.Icc (m + 1) b, f x) := by
  have hU : Finset.Icc a b = Finset.Icc a m ∪ Finset.Icc (m + 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdj : Disjoint (Finset.Icc a m) (Finset.Icc (m + 1) b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hU, Finset.sum_union hdj]

def gap2CheckSmall (D w m2 : ℕ) : Bool :=
  let b := (D - 1) / 3
  let q2 := gap2Q w b 2
  let q3 := gap2Q w b 3
  let q4 := gap2Q w b 4
  let q5 := gap2Q w b 5
  let q6 := gap2Q w b 6
  let q7 := gap2Q w b 7
  let q8 := gap2Q w b 8
  let q9 := gap2Q w b 9
  let smin := (m2 - 1) / 3
  if m2 + q2 ≤ w + 1 then true
  else if D = 8 then
    decide ((m2 + q2 - 1 - w) + (q2 + q3 - 1 - w) + (q2 + q4 - 1 - w) +
      (q2 + q5 - 1 - w) + (q2 + q6 - 1 - w) ≤ 1 + smin + (w - q3 + 1))
  else if D = 9 then
    decide ((m2 + q2 - 1 - w) + (q2 + q3 - 1 - w) + (q2 + q4 - 1 - w) +
      (q2 + q5 - 1 - w) + (q2 + q6 - 1 - w) + (q2 + q7 - 1 - w) ≤ 1 + smin + (w - q3 + 1))
  else if D = 10 then
    decide (((m2 + q2 - 1 - w : ℤ) + (q2 + q3 - 1 - w : ℕ) + (q2 + q4 - 1 - w : ℕ) +
      (q2 + q5 - 1 - w : ℕ) + (q2 + q6 - 1 - w : ℕ) -
      min (smin : ℤ) ((w : ℤ) - ((q2 + q7 - 1 : ℕ) : ℤ)) -
      min (smin : ℤ) ((w : ℤ) - ((q2 + q8 - 1 : ℕ) : ℤ))) ≤ 1 + smin + (w - q3 + 1))
  else
    decide (((m2 + q2 - 1 - w : ℤ) + (q2 + q3 - 1 - w : ℕ) + (q2 + q4 - 1 - w : ℕ) +
      (q2 + q5 - 1 - w : ℕ) + (q2 + q6 - 1 - w : ℕ) + (q2 + q7 - 1 - w : ℕ) + (q2 + q8 - 1 - w : ℕ) -
      ((D - 10 : ℕ) : ℤ) * min (smin : ℤ) ((w : ℤ) - ((q2 + q9 - 1 : ℕ) : ℤ))) ≤ 1 + smin + (w - q3 + 1))

set_option maxHeartbeats 800000 in
private lemma gap2CheckSmall_all :
    ∀ D ∈ List.range' 8 15, ∀ w ∈ List.range' (D + 1) (26 - D),
      ∀ m2 ∈ List.range' 1 (gap2Q w ((D - 1) / 3) 2), gap2CheckSmall D w m2 = true := by
  decide

set_option maxHeartbeats 600000 in
private lemma gap2_a2ii_arith_D8_22_w27 {D w bstar m2 smin q2 q3 q4 q5 q6 q7 q8 q9 : ℕ}
    (hD8 : 8 ≤ D) (hD22 : D ≤ 22) (hw : 27 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hm2 : m2 ≤ q2) (hsmin : smin = (m2 - 1) / 3) (hm2_big : w + 1 < m2 + q2)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar) (hq5 : 6 * q5 ≤ 2 * w + 1 + bstar)
    (hq6 : 7 * q6 ≤ 2 * w + 1 + bstar) (hq7 : 8 * q7 ≤ 2 * w + 1 + bstar)
    (hq8 : 9 * q8 ≤ 2 * w + 1 + bstar) (hq9 : 10 * q9 ≤ 2 * w + 1 + bstar) :
    (D ≤ 9 → (m2 + q2 - 1 - w : ℤ) + (q2 + q3 - 1 - w : ℕ) + (q2 + q4 - 1 - w : ℕ) +
      (q2 + q5 - 1 - w : ℕ) + (q2 + q6 - 1 - w : ℕ) + (q2 + q7 - 1 - w : ℕ) ≤ 1 + smin + (w - q3 + 1)) ∧
    (D = 10 → (m2 + q2 - 1 - w : ℤ) + (q2 + q3 - 1 - w : ℕ) + (q2 + q4 - 1 - w : ℕ) +
      (q2 + q5 - 1 - w : ℕ) + (q2 + q6 - 1 - w : ℕ) -
      min (smin : ℤ) ((w : ℤ) - ((q2 + q7 - 1 : ℕ) : ℤ)) -
      min (smin : ℤ) ((w : ℤ) - ((q2 + q8 - 1 : ℕ) : ℤ)) ≤ 1 + smin + (w - q3 + 1)) ∧
    (11 ≤ D → (m2 + q2 - 1 - w : ℤ) + (q2 + q3 - 1 - w : ℕ) + (q2 + q4 - 1 - w : ℕ) +
      (q2 + q5 - 1 - w : ℕ) + (q2 + q6 - 1 - w : ℕ) + (q2 + q7 - 1 - w : ℕ) + (q2 + q8 - 1 - w : ℕ) -
      ((D - 10 : ℕ) : ℤ) * min (smin : ℤ) ((w : ℤ) - ((q2 + q9 - 1 : ℕ) : ℤ)) ≤ 1 + smin + (w - q3 + 1)) := by
  have hbase : 36 * ((m2 + q2 - 1 - w : ℤ) - smin - ((w - q3 + 1 : ℕ) : ℤ) - 1) ≤
      -14 * (w : ℤ) + 29 * bstar - 43 := by omega
  have hwq3 : ((w - q3 + 1 : ℕ) : ℤ) = (w : ℤ) - q3 + 1 := by omega
  have he7_0 : q2 + q7 - 1 - w = 0 := by omega
  have he8_0 : q2 + q8 - 1 - w = 0 := by omega
  have he3_lin : 12 * ((q2 + q3 - 1 - w : ℕ) : ℤ) ≤ 2 * w + 7 * bstar - 5 := by omega
  have he4_lin : 15 * ((q2 + q4 - 1 - w : ℕ) : ℤ) ≤ w + 8 * bstar - 7 := by omega
  have he5_lin : 2 * ((q2 + q5 - 1 - w : ℕ) : ℤ) ≤ bstar := by omega
  have he6_bd : 21 * ((q2 + q6 - 1 - w : ℕ) : ℤ) ≤ 10 * (bstar : ℤ) - w - 11 ∨ ((q2 + q6 - 1 - w : ℕ) : ℤ) = 0 := by
    by_cases h : q2 + q6 ≤ w + 1; · right; omega
    · left; omega
  have hb_le : (bstar : ℤ) ≤ 7 := by omega
  have hw_ge : (27 : ℤ) ≤ w := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro hD9
    rw [he7_0]; push_cast
    have hb2 : (bstar : ℤ) ≤ 2 := by omega
    have he6_0 : ((q2 + q6 - 1 - w : ℕ) : ℤ) = 0 := by omega
    linarith
  · intro rfl
    have hb3 : (bstar : ℤ) ≤ 3 := by omega
    have he6_0 : ((q2 + q6 - 1 - w : ℕ) : ℤ) = 0 := by omega
    have hsv8 : 9 * min (smin : ℤ) ((w : ℤ) - ((q2 + q7 - 1 : ℕ) : ℤ)) ≥ (w : ℤ) - bstar - 4 ∨
        24 * min (smin : ℤ) ((w : ℤ) - ((q2 + q7 - 1 : ℕ) : ℤ)) ≥ 2 * (w : ℤ) - 11 * bstar + 13 := by
      rcases min_choice (smin : ℤ) ((w : ℤ) - ((q2 + q7 - 1 : ℕ) : ℤ)) with h | h <;> rw [h]
      · left; omega
      · right; omega
    have hsv9 : 9 * min (smin : ℤ) ((w : ℤ) - ((q2 + q8 - 1 : ℕ) : ℤ)) ≥ (w : ℤ) - bstar - 4 ∨
        9 * min (smin : ℤ) ((w : ℤ) - ((q2 + q8 - 1 : ℕ) : ℤ)) ≥ (w : ℤ) - 4 * bstar + 5 := by
      rcases min_choice (smin : ℤ) ((w : ℤ) - ((q2 + q8 - 1 : ℕ) : ℤ)) with h | h <;> rw [h]
      · left; omega
      · right; omega
    rcases hsv8 with h8 | h8 <;> rcases hsv9 with h9 | h9 <;> linarith
  · intro hD11
    rw [he7_0, he8_0]; push_cast
    generalize hsv_def : min (smin : ℤ) ((w : ℤ) - ((q2 + q9 - 1 : ℕ) : ℤ)) = sv10
    have hsv_nn : 0 ≤ sv10 := by rw [← hsv_def]; exact le_min (by omega) (by omega)
    have hsv_lin : 9 * sv10 ≥ (w : ℤ) - bstar - 4 ∨ 30 * sv10 ≥ 4 * (w : ℤ) - 13 * bstar + 17 := by
      have hch : sv10 = smin ∨ sv10 = (w : ℤ) - ((q2 + q9 - 1 : ℕ) : ℤ) := by
        rw [← hsv_def]; exact min_choice _ _
      rcases hch with h | h
      · left; omega
      · right; omega
    by_cases h12 : D ≤ 12
    · have hb3 : (bstar : ℤ) ≤ 3 := by clear he3_lin he4_lin he5_lin he6_bd hbase hsv_lin; omega
      have hM : 1 * sv10 ≤ ((D - 10 : ℕ) : ℤ) * sv10 :=
        mul_le_mul_of_nonneg_right (by clear he3_lin he4_lin he5_lin he6_bd hbase hsv_lin; omega) hsv_nn
      rcases hsv_lin with hs | hs <;> rcases he6_bd with h6 | h6 <;> linarith
    · by_cases h15 : D ≤ 15
      · have hb4 : (bstar : ℤ) ≤ 4 := by clear he3_lin he4_lin he5_lin he6_bd hbase hsv_lin; omega
        have hM : 3 * sv10 ≤ ((D - 10 : ℕ) : ℤ) * sv10 :=
          mul_le_mul_of_nonneg_right (by clear he3_lin he4_lin he5_lin he6_bd hbase hsv_lin; omega) hsv_nn
        rcases hsv_lin with hs | hs <;> rcases he6_bd with h6 | h6 <;> linarith
      · by_cases h18 : D ≤ 18
        · have hb5 : (bstar : ℤ) ≤ 5 := by clear he3_lin he4_lin he5_lin he6_bd hbase hsv_lin; omega
          have hM : 6 * sv10 ≤ ((D - 10 : ℕ) : ℤ) * sv10 :=
            mul_le_mul_of_nonneg_right (by clear he3_lin he4_lin he5_lin he6_bd hbase hsv_lin; omega) hsv_nn
          rcases hsv_lin with hs | hs <;> rcases he6_bd with h6 | h6 <;> linarith
        · by_cases h21 : D ≤ 21
          · have hb6 : (bstar : ℤ) ≤ 6 := by clear he3_lin he4_lin he5_lin he6_bd hbase hsv_lin; omega
            have hM : 9 * sv10 ≤ ((D - 10 : ℕ) : ℤ) * sv10 :=
              mul_le_mul_of_nonneg_right (by clear he3_lin he4_lin he5_lin he6_bd hbase hsv_lin; omega) hsv_nn
            rcases hsv_lin with hs | hs <;> rcases he6_bd with h6 | h6 <;> linarith
          · have hM : 12 * sv10 ≤ ((D - 10 : ℕ) : ℤ) * sv10 :=
              mul_le_mul_of_nonneg_right (by clear he3_lin he4_lin he5_lin he6_bd hbase hsv_lin; omega) hsv_nn
            rcases hsv_lin with hs | hs <;> rcases he6_bd with h6 | h6 <;> linarith

set_option maxHeartbeats 600000 in
private lemma gap2_a2ii_d23_core {D w bstar M : ℕ} {base e3 e4 e5 e6 e7 e8 e9 sv : ℤ}
    (hD23 : 23 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hcase : (D ≤ 27 ∧ M = 10) ∨ (D ≤ 34 ∧ M = 15) ∨ (D ≤ 48 ∧ M = 22) ∨ M = 36)
    (hM : (M : ℤ) * sv ≤ ((D - 13 : ℕ) : ℤ) * sv)
    (hbase : 36 * base ≤ -14 * (w : ℤ) + 29 * bstar - 43)
    (he3 : 12 * e3 ≤ 2 * w + 7 * bstar - 5)
    (he4 : 15 * e4 ≤ w + 8 * bstar - 7)
    (he5 : 2 * e5 ≤ bstar)
    (h5 : (e6 = 0 ∧ e7 = 0 ∧ e8 = 0 ∧ e9 = 0) ∨
      (21 * e6 ≤ 10 * bstar - w - 11 ∧ e7 = 0 ∧ e8 = 0 ∧ e9 = 0) ∨
      (21 * e6 ≤ 10 * bstar - w - 11 ∧ 24 * e7 ≤ 11 * bstar - 2 * w - 13 ∧ e8 = 0 ∧ e9 = 0) ∨
      (21 * e6 ≤ 10 * bstar - w - 11 ∧ 24 * e7 ≤ 11 * bstar - 2 * w - 13 ∧
        9 * e8 ≤ 4 * bstar - w - 5 ∧ e9 = 0) ∨
      (21 * e6 ≤ 10 * bstar - w - 11 ∧ 24 * e7 ≤ 11 * bstar - 2 * w - 13 ∧
        9 * e8 ≤ 4 * bstar - w - 5 ∧ 30 * e9 ≤ 13 * bstar - 4 * w - 17))
    (hsv : 9 * sv ≥ (w : ℤ) - bstar - 4 ∨ 39 * sv ≥ 7 * (w : ℤ) - 16 * bstar + 23) :
    base + e3 + e4 + e5 + e6 + e7 + e8 + e9 - ((D - 13 : ℕ) : ℤ) * sv ≤ 0 := by
  have hwb : 3 * (bstar : ℤ) ≤ w - 2 := by omega
  have hw24 : (24 : ℤ) ≤ w := by omega
  rcases hcase with ⟨hD27, rfl⟩ | ⟨hD34, rfl⟩ | ⟨hD48, rfl⟩ | rfl
  · push_cast at hM; have hb8 : (bstar : ℤ) ≤ 8 := by omega
    rcases h5 with ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ <;>
      (rcases hsv with hs | hs <;> linarith)
  · push_cast at hM; have hb11 : (bstar : ℤ) ≤ 11 := by omega
    rcases h5 with ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ <;>
      (rcases hsv with hs | hs <;> linarith)
  · push_cast at hM; have hb15 : (bstar : ℤ) ≤ 15 := by omega
    rcases h5 with ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ <;>
      (rcases hsv with hs | hs <;> linarith)
  · push_cast at hM
    rcases h5 with ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, h7, h8, h9⟩ <;>
      (rcases hsv with hs | hs <;> linarith)

private lemma gap2_a2ii_arith_D23 {D w bstar m2 smin q2 q3 q4 q5 q6 q7 q8 q9 q12 : ℕ}
    (hD23 : 23 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hm2 : m2 ≤ q2) (hsmin : smin = (m2 - 1) / 3) (hm2_big : w + 1 < m2 + q2)
    (hq2 : 3 * q2 ≤ 2 * w + 1 + bstar) (hq3 : 4 * q3 ≤ 2 * w + 1 + bstar)
    (hq4 : 5 * q4 ≤ 2 * w + 1 + bstar) (hq5 : 6 * q5 ≤ 2 * w + 1 + bstar)
    (hq6 : 7 * q6 ≤ 2 * w + 1 + bstar) (hq7 : 8 * q7 ≤ 2 * w + 1 + bstar)
    (hq8 : 9 * q8 ≤ 2 * w + 1 + bstar) (hq9 : 10 * q9 ≤ 2 * w + 1 + bstar)
    (hq12 : 13 * q12 ≤ 2 * w + 1 + bstar) :
    (m2 + q2 - 1 - w : ℤ) + (q2 + q3 - 1 - w : ℕ) + (q2 + q4 - 1 - w : ℕ) +
      (q2 + q5 - 1 - w : ℕ) + (q2 + q6 - 1 - w : ℕ) + (q2 + q7 - 1 - w : ℕ) +
      (q2 + q8 - 1 - w : ℕ) + (q2 + q9 - 1 - w : ℕ) -
      ((D - 13 : ℕ) : ℤ) * min (smin : ℤ) ((w : ℤ) - ((q2 + q12 - 1 : ℕ) : ℤ)) ≤
      1 + smin + (w - q3 + 1) := by
  have hbase : 36 * ((m2 + q2 - 1 - w : ℤ) - smin - ((w - q3 + 1 : ℕ) : ℤ) - 1) ≤
      -14 * (w : ℤ) + 29 * bstar - 43 := by omega
  have he3 : 12 * ((q2 + q3 - 1 - w : ℕ) : ℤ) ≤ 2 * w + 7 * bstar - 5 := by
    clear hbase; omega
  have he4 : 15 * ((q2 + q4 - 1 - w : ℕ) : ℤ) ≤ w + 8 * bstar - 7 := by
    clear hbase he3; omega
  have he5 : 2 * ((q2 + q5 - 1 - w : ℕ) : ℤ) ≤ bstar := by
    clear hbase he3 he4; omega
  have he6 : 21 * ((q2 + q6 - 1 - w : ℕ) : ℤ) ≤ 10 * bstar - w - 11 ∨ ((q2 + q6 - 1 - w : ℕ) : ℤ) = 0 := by
    clear hbase he3 he4 he5; by_cases h : q2 + q6 ≤ w + 1; · right; omega
    · left; omega
  have he7 : 24 * ((q2 + q7 - 1 - w : ℕ) : ℤ) ≤ 11 * bstar - 2 * w - 13 ∨ ((q2 + q7 - 1 - w : ℕ) : ℤ) = 0 := by
    clear hbase he3 he4 he5 he6; by_cases h : q2 + q7 ≤ w + 1; · right; omega
    · left; omega
  have he8 : 9 * ((q2 + q8 - 1 - w : ℕ) : ℤ) ≤ 4 * bstar - w - 5 ∨ ((q2 + q8 - 1 - w : ℕ) : ℤ) = 0 := by
    clear hbase he3 he4 he5 he6 he7; by_cases h : q2 + q8 ≤ w + 1; · right; omega
    · left; omega
  have he9 : 30 * ((q2 + q9 - 1 - w : ℕ) : ℤ) ≤ 13 * bstar - 4 * w - 17 ∨ ((q2 + q9 - 1 - w : ℕ) : ℤ) = 0 := by
    clear hbase he3 he4 he5 he6 he7 he8; by_cases h : q2 + q9 ≤ w + 1; · right; omega
    · left; omega
  generalize hsv_def : min (smin : ℤ) ((w : ℤ) - ((q2 + q12 - 1 : ℕ) : ℤ)) = sv
  have hsv_nn : 0 ≤ sv := by rw [← hsv_def]; clear hbase he3 he4 he5 he6 he7 he8 he9; exact le_min (by omega) (by omega)
  have hsv_lin : 9 * sv ≥ (w : ℤ) - bstar - 4 ∨ 39 * sv ≥ 7 * (w : ℤ) - 16 * bstar + 23 := by
    have hch : sv = smin ∨ sv = (w : ℤ) - ((q2 + q12 - 1 : ℕ) : ℤ) := by
      rw [← hsv_def]; exact min_choice _ _
    clear hbase he3 he4 he5 he6 he7 he8 he9
    rcases hch with h | h
    · left; omega
    · right; omega
  have he6_nn : 0 ≤ ((q2 + q6 - 1 - w : ℕ) : ℤ) := Nat.cast_nonneg _
  have he7_nn : 0 ≤ ((q2 + q7 - 1 - w : ℕ) : ℤ) := Nat.cast_nonneg _
  have he8_nn : 0 ≤ ((q2 + q8 - 1 - w : ℕ) : ℤ) := Nat.cast_nonneg _
  have he9_nn : 0 ≤ ((q2 + q9 - 1 - w : ℕ) : ℤ) := Nat.cast_nonneg _
  generalize ((q2 + q6 - 1 - w : ℕ) : ℤ) = e6 at he6 he6_nn ⊢
  generalize ((q2 + q7 - 1 - w : ℕ) : ℤ) = e7 at he7 he7_nn ⊢
  generalize ((q2 + q8 - 1 - w : ℕ) : ℤ) = e8 at he8 he8_nn ⊢
  generalize ((q2 + q9 - 1 - w : ℕ) : ℤ) = e9 at he9 he9_nn ⊢
  have h5 : (e6 = 0 ∧ e7 = 0 ∧ e8 = 0 ∧ e9 = 0) ∨
      (21 * e6 ≤ 10 * bstar - w - 11 ∧ e7 = 0 ∧ e8 = 0 ∧ e9 = 0) ∨
      (21 * e6 ≤ 10 * bstar - w - 11 ∧ 24 * e7 ≤ 11 * bstar - 2 * w - 13 ∧ e8 = 0 ∧ e9 = 0) ∨
      (21 * e6 ≤ 10 * bstar - w - 11 ∧ 24 * e7 ≤ 11 * bstar - 2 * w - 13 ∧
        9 * e8 ≤ 4 * bstar - w - 5 ∧ e9 = 0) ∨
      (21 * e6 ≤ 10 * bstar - w - 11 ∧ 24 * e7 ≤ 11 * bstar - 2 * w - 13 ∧
        9 * e8 ≤ 4 * bstar - w - 5 ∧ 30 * e9 ≤ 13 * bstar - 4 * w - 17) := by
    have h0_6 : 10 * (bstar : ℤ) - w - 11 < 0 → e6 = 0 := fun hc => by rcases he6 with h | h; linarith; exact h
    have h0_7 : 11 * (bstar : ℤ) - 2 * w - 13 < 0 → e7 = 0 := fun hc => by rcases he7 with h | h; linarith; exact h
    have h0_8 : 4 * (bstar : ℤ) - w - 5 < 0 → e8 = 0 := fun hc => by rcases he8 with h | h; linarith; exact h
    have h0_9 : 13 * (bstar : ℤ) - 4 * w - 17 < 0 → e9 = 0 := fun hc => by rcases he9 with h | h; linarith; exact h
    have h1_6 : ¬ (10 * (bstar : ℤ) - w - 11 < 0) → 21 * e6 ≤ 10 * bstar - w - 11 := fun hc => by rcases he6 with h | h; exact h; linarith
    have h1_7 : ¬ (11 * (bstar : ℤ) - 2 * w - 13 < 0) → 24 * e7 ≤ 11 * bstar - 2 * w - 13 := fun hc => by rcases he7 with h | h; exact h; linarith
    have h1_8 : ¬ (4 * (bstar : ℤ) - w - 5 < 0) → 9 * e8 ≤ 4 * bstar - w - 5 := fun hc => by rcases he8 with h | h; exact h; linarith
    have h1_9 : ¬ (13 * (bstar : ℤ) - 4 * w - 17 < 0) → 30 * e9 ≤ 13 * bstar - 4 * w - 17 := fun hc => by rcases he9 with h | h; exact h; linarith
    by_cases c6 : 10 * (bstar : ℤ) - w - 11 < 0
    · exact Or.inl ⟨h0_6 c6, h0_7 (by linarith), h0_8 (by linarith), h0_9 (by linarith)⟩
    · by_cases c7 : 11 * (bstar : ℤ) - 2 * w - 13 < 0
      · exact Or.inr (Or.inl ⟨h1_6 c6, h0_7 c7, h0_8 (by linarith), h0_9 (by linarith)⟩)
      · by_cases c8 : 4 * (bstar : ℤ) - w - 5 < 0
        · exact Or.inr (Or.inr (Or.inl ⟨h1_6 c6, h1_7 c7, h0_8 c8, h0_9 (by linarith)⟩))
        · by_cases c9 : 13 * (bstar : ℤ) - 4 * w - 17 < 0
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1_6 c6, h1_7 c7, h1_8 c8, h0_9 c9⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1_6 c6, h1_7 c7, h1_8 c8, h1_9 c9⟩)))
  have hwq3 : ((w - q3 + 1 : ℕ) : ℤ) = (w : ℤ) - q3 + 1 := by
    clear h5 hbase he3 he4 he5 he6 he7 he8 he9 hsv_lin; omega
  suffices h : ((m2 + q2 - 1 - w : ℤ) - smin - ((w - q3 + 1 : ℕ) : ℤ) - 1) +
      ((q2 + q3 - 1 - w : ℕ) : ℤ) + ((q2 + q4 - 1 - w : ℕ) : ℤ) + ((q2 + q5 - 1 - w : ℕ) : ℤ) +
      e6 + e7 + e8 + e9 - ((D - 13 : ℕ) : ℤ) * sv ≤ 0 by
    linarith
  by_cases hD27 : D ≤ 27
  · exact gap2_a2ii_d23_core hD23 hw hb (Or.inl ⟨hD27, rfl⟩)
      (mul_le_mul_of_nonneg_right (by omega) hsv_nn) hbase he3 he4 he5 h5 hsv_lin
  · by_cases hD34 : D ≤ 34
    · exact gap2_a2ii_d23_core hD23 hw hb (Or.inr (Or.inl ⟨hD34, rfl⟩))
        (mul_le_mul_of_nonneg_right (by omega) hsv_nn) hbase he3 he4 he5 h5 hsv_lin
    · by_cases hD48 : D ≤ 48
      · exact gap2_a2ii_d23_core hD23 hw hb (Or.inr (Or.inr (Or.inl ⟨hD48, rfl⟩)))
          (mul_le_mul_of_nonneg_right (by omega) hsv_nn) hbase he3 he4 he5 h5 hsv_lin
      · exact gap2_a2ii_d23_core hD23 hw hb (Or.inr (Or.inr (Or.inr rfl)))
          (mul_le_mul_of_nonneg_right (by omega) hsv_nn) hbase he3 he4 he5 h5 hsv_lin

set_option maxHeartbeats 400000 in
private theorem gap2_a2ii_small_D22_w26 {D w bstar m2 : ℕ}
    (hD : 8 ≤ D) (hD22 : D ≤ 22) (hw : D + 1 ≤ w) (hw26 : w ≤ 26) (hb : 3 * bstar ≤ D - 1)
    (hm2 : m2 ≤ gap2Q w bstar 2) (hm2_small : w + 1 < m2 + gap2Q w bstar 2)
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ -1)
    (h2 : δ 2 - (w : ℤ) ≤ -((m2 - 1) / 3 : ℕ))
    (h3'' : δ 3 - (w : ℤ) ≤ (m2 : ℤ) + gap2Q w bstar 2 - 1 - w)
    (hD_bd' : δ D - (w : ℤ) ≤ -((w : ℤ) - gap2Q w bstar 3 + 1))
    (hnat_bd : ∀ h, 4 ≤ h → h ≤ D - 1 →
      δ h - (w : ℤ) ≤ ((gap2Q w bstar 2 + gap2Q w bstar (h - 1) - 1 - w : ℕ) : ℤ))
    (hneg_bd : ∀ h, 4 ≤ h → h ≤ D - 1 →
      δ h - (w : ℤ) ≤ -min (((m2 - 1) / 3 : ℕ) : ℤ)
        ((w : ℤ) - ((gap2Q w bstar 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ))) :
    (δ 1 - (w : ℤ)) + (δ 2 - (w : ℤ)) + (δ 3 - (w : ℤ)) + (δ D - (w : ℤ)) +
      ∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ)) ≤ 0 := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq_mono : ∀ u, gap2Q w bstar u ≤ gap2Q w ((D - 1) / 3) u := fun u =>
    Nat.div_le_div_right (by omega)
  have hchk := gap2CheckSmall_all D (List.mem_range'.mpr ⟨D - 8, by omega, by omega⟩)
    w (List.mem_range'.mpr ⟨w - (D + 1), by omega, by omega⟩)
    m2 (List.mem_range'.mpr ⟨m2 - 1, by have := hq_mono 2; omega, by omega⟩)
  dsimp only [gap2CheckSmall] at hchk
  have hbig_b : ¬ (m2 + gap2Q w ((D - 1) / 3) 2 ≤ w + 1) := by have := hq_mono 2; omega
  simp only [hbig_b, ↓reduceIte] at hchk
  have hq2m := hq_mono 2; have hq3m := hq_mono 3; have hq4m := hq_mono 4
  have hq5m := hq_mono 5; have hq6m := hq_mono 6; have hq7m := hq_mono 7
  have hq8m := hq_mono 8; have hq9m := hq_mono 9
  have hsub_m : ∀ {a b c d : ℕ}, a ≤ c → b ≤ d →
      ((a + b - 1 - w : ℕ) : ℤ) ≤ ((c + d - 1 - w : ℕ) : ℤ) := fun h1 h2 => by
    exact_mod_cast Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.add_le_add h1 h2) 1) w
  have hsub_q3 : ((w - gap2Q w ((D - 1) / 3) 3 + 1 : ℕ) : ℤ) ≤ (w : ℤ) - gap2Q w bstar 3 + 1 := by
    have h1 : gap2Q w ((D - 1) / 3) 3 ≤ w := by have := gap2Q_mul_le w ((D - 1) / 3) 3; omega
    have h2 : ((w - gap2Q w ((D - 1) / 3) 3 + 1 : ℕ) : ℤ) =
        (w : ℤ) - (gap2Q w ((D - 1) / 3) 3 : ℤ) + 1 := by omega
    have h3 : (gap2Q w bstar 3 : ℤ) ≤ (gap2Q w ((D - 1) / 3) 3 : ℤ) := by exact_mod_cast hq3m
    linarith
  have hm2_m : (m2 : ℤ) + gap2Q w bstar 2 - 1 - w ≤ (m2 : ℤ) + gap2Q w ((D - 1) / 3) 2 - 1 - w := by
    have : (gap2Q w bstar 2 : ℤ) ≤ (gap2Q w ((D - 1) / 3) 2 : ℤ) := by exact_mod_cast hq2m
    linarith
  have hm2_nat : (m2 : ℤ) + gap2Q w bstar 2 - 1 - w ≤ ((m2 + gap2Q w ((D - 1) / 3) 2 - 1 - w : ℕ) : ℤ) := by
    have : (m2 : ℤ) + gap2Q w ((D - 1) / 3) 2 - 1 - w =
        ((m2 + gap2Q w ((D - 1) / 3) 2 - 1 - w : ℕ) : ℤ) := by omega
    linarith
  have h4 := hnat_bd 4 (by decide) (by omega)
  have h5 := hnat_bd 5 (by decide) (by omega)
  have h6 := hnat_bd 6 (by decide) (by omega)
  have h7 := hnat_bd 7 (by decide) (by omega)
  have hsum47 : ∀ f : ℕ → ℤ, ∑ h ∈ Finset.Icc 4 7, f h = f 4 + f 5 + f 6 + f 7 := fun f => by
    rw [gap2_sum_Icc_cons 4 7 (by decide), gap2_sum_Icc_cons 5 7 (by decide),
        gap2_sum_Icc_cons 6 7 (by decide), Finset.Icc_self, Finset.sum_singleton]; ring
  have hsum48 : ∀ f : ℕ → ℤ, ∑ h ∈ Finset.Icc 4 8, f h = f 4 + f 5 + f 6 + f 7 + f 8 := fun f => by
    rw [gap2_sum_Icc_cons 4 8 (by decide), gap2_sum_Icc_cons 5 8 (by decide),
        gap2_sum_Icc_cons 6 8 (by decide), gap2_sum_Icc_cons 7 8 (by decide),
        Finset.Icc_self, Finset.sum_singleton]; ring
  have hsum49 : ∀ f : ℕ → ℤ, ∑ h ∈ Finset.Icc 4 9, f h = f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f => by
    rw [gap2_sum_Icc_cons 4 9 (by decide), gap2_sum_Icc_cons 5 9 (by decide),
        gap2_sum_Icc_cons 6 9 (by decide), gap2_sum_Icc_cons 7 9 (by decide),
        gap2_sum_Icc_cons 8 9 (by decide), Finset.Icc_self, Finset.sum_singleton]; ring
  by_cases hD8 : D = 8
  · subst hD8
    simp only [↓reduceIte, decide_eq_true_eq] at hchk
    rw [show (8 - 1 : ℕ) = 7 by rfl, hsum47]
    have hchkZ : ((m2 + gap2Q w ((8 - 1) / 3) 2 - 1 - w : ℕ) : ℤ) +
        ((gap2Q w ((8 - 1) / 3) 2 + gap2Q w ((8 - 1) / 3) 3 - 1 - w : ℕ) : ℤ) +
        ((gap2Q w ((8 - 1) / 3) 2 + gap2Q w ((8 - 1) / 3) 4 - 1 - w : ℕ) : ℤ) +
        ((gap2Q w ((8 - 1) / 3) 2 + gap2Q w ((8 - 1) / 3) 5 - 1 - w : ℕ) : ℤ) +
        ((gap2Q w ((8 - 1) / 3) 2 + gap2Q w ((8 - 1) / 3) 6 - 1 - w : ℕ) : ℤ) ≤
        1 + ((m2 - 1) / 3 : ℕ) + ((w - gap2Q w ((8 - 1) / 3) 3 + 1 : ℕ) : ℤ) := by
      exact_mod_cast hchk
    have := hsub_m hq2m hq3m; have := hsub_m hq2m hq4m
    have := hsub_m hq2m hq5m; have := hsub_m hq2m hq6m
    linarith
  · by_cases hD9 : D = 9
    · subst hD9
      simp only [show ¬(9 = 8) by decide, ↓reduceIte, decide_eq_true_eq] at hchk
      rw [show (9 - 1 : ℕ) = 8 by rfl, hsum48]
      have h8 := hnat_bd 8 (by decide) (by decide)
      have hchkZ : ((m2 + gap2Q w ((9 - 1) / 3) 2 - 1 - w : ℕ) : ℤ) +
          ((gap2Q w ((9 - 1) / 3) 2 + gap2Q w ((9 - 1) / 3) 3 - 1 - w : ℕ) : ℤ) +
          ((gap2Q w ((9 - 1) / 3) 2 + gap2Q w ((9 - 1) / 3) 4 - 1 - w : ℕ) : ℤ) +
          ((gap2Q w ((9 - 1) / 3) 2 + gap2Q w ((9 - 1) / 3) 5 - 1 - w : ℕ) : ℤ) +
          ((gap2Q w ((9 - 1) / 3) 2 + gap2Q w ((9 - 1) / 3) 6 - 1 - w : ℕ) : ℤ) +
          ((gap2Q w ((9 - 1) / 3) 2 + gap2Q w ((9 - 1) / 3) 7 - 1 - w : ℕ) : ℤ) ≤
          1 + ((m2 - 1) / 3 : ℕ) + ((w - gap2Q w ((9 - 1) / 3) 3 + 1 : ℕ) : ℤ) := by
        exact_mod_cast hchk
      have := hsub_m hq2m hq3m; have := hsub_m hq2m hq4m; have := hsub_m hq2m hq5m
      have := hsub_m hq2m hq6m; have := hsub_m hq2m hq7m
      linarith
    · by_cases hD10 : D = 10
      · subst hD10
        simp only [show ¬(10 = 8) by decide, show ¬(10 = 9) by decide, ↓reduceIte, decide_eq_true_eq] at hchk
        rw [show (10 - 1 : ℕ) = 9 by rfl, hsum49]
        have h8 := hneg_bd 8 (by decide) (by decide)
        have h9 := hneg_bd 9 (by decide) (by decide)
        have h8m : min (((m2 - 1) / 3 : ℕ) : ℤ) ((w : ℤ) - ((gap2Q w ((10 - 1) / 3) 2 + gap2Q w ((10 - 1) / 3) 7 - 1 : ℕ) : ℤ)) ≤
            min (((m2 - 1) / 3 : ℕ) : ℤ) ((w : ℤ) - ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 : ℕ) : ℤ)) :=
          le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by
            have : ((gap2Q w bstar 2 + gap2Q w bstar 7 - 1 : ℕ) : ℤ) ≤
                ((gap2Q w ((10 - 1) / 3) 2 + gap2Q w ((10 - 1) / 3) 7 - 1 : ℕ) : ℤ) := by
              exact_mod_cast Nat.sub_le_sub_right (Nat.add_le_add hq2m hq7m) 1
            linarith))
        have h9m : min (((m2 - 1) / 3 : ℕ) : ℤ) ((w : ℤ) - ((gap2Q w ((10 - 1) / 3) 2 + gap2Q w ((10 - 1) / 3) 8 - 1 : ℕ) : ℤ)) ≤
            min (((m2 - 1) / 3 : ℕ) : ℤ) ((w : ℤ) - ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 : ℕ) : ℤ)) :=
          le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by
            have : ((gap2Q w bstar 2 + gap2Q w bstar 8 - 1 : ℕ) : ℤ) ≤
                ((gap2Q w ((10 - 1) / 3) 2 + gap2Q w ((10 - 1) / 3) 8 - 1 : ℕ) : ℤ) := by
              exact_mod_cast Nat.sub_le_sub_right (Nat.add_le_add hq2m hq8m) 1
            linarith))
        have := hsub_m hq2m hq3m; have := hsub_m hq2m hq4m
        have := hsub_m hq2m hq5m; have := hsub_m hq2m hq6m
        linarith
      · simp only [hD8, hD9, hD10, ↓reduceIte, decide_eq_true_eq] at hchk
        have hD11 : 11 ≤ D := by clear hchk hnat_bd hneg_bd; omega
        have h9D : 9 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 9 < 11) hD11)
        rw [gap2_sum_Icc_split 4 9 (D - 1) (by decide) h9D (fun h => δ h - (w : ℤ)), hsum49]
        have h8 := hnat_bd 8 (by decide) (le_trans (by decide : 8 ≤ 9) h9D)
        have h9 := hnat_bd 9 (by decide) h9D
        have h10_sum : ∑ h ∈ Finset.Icc 10 (D - 1), (δ h - (w : ℤ)) ≤
            -(((D - 10 : ℕ) : ℤ) * min (((m2 - 1) / 3 : ℕ) : ℤ)
              ((w : ℤ) - ((gap2Q w ((D - 1) / 3) 2 + gap2Q w ((D - 1) / 3) 9 - 1 : ℕ) : ℤ))) := by
          set sv10b : ℤ := min (((m2 - 1) / 3 : ℕ) : ℤ)
            ((w : ℤ) - ((gap2Q w ((D - 1) / 3) 2 + gap2Q w ((D - 1) / 3) 9 - 1 : ℕ) : ℤ))
          calc ∑ h ∈ Finset.Icc 10 (D - 1), (δ h - (w : ℤ))
              ≤ ∑ _h ∈ Finset.Icc 10 (D - 1), (-sv10b) := by
                refine Finset.sum_le_sum (fun h hh => ?_)
                have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
                have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 9 := gap2Q_anti w bstar (by omega)
                have hneg := hneg_bd h (by omega) hh2
                have hle : sv10b ≤ min (((m2 - 1) / 3 : ℕ) : ℤ)
                    ((w : ℤ) - ((gap2Q w bstar 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ)) :=
                  le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by
                    have : ((gap2Q w bstar 2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) ≤
                        ((gap2Q w ((D - 1) / 3) 2 + gap2Q w ((D - 1) / 3) 9 - 1 : ℕ) : ℤ) := by
                      exact_mod_cast Nat.sub_le_sub_right (Nat.add_le_add hq2m (le_trans hqh hq9m)) 1
                    linarith))
                linarith
            _ = -(((D - 10 : ℕ) : ℤ) * sv10b) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                    show D - 1 + 1 - 10 = D - 10 from by rw [Nat.sub_add_cancel (by exact le_trans (by decide : 1 ≤ 8) hD)]]
                ring
        have := hsub_m hq2m hq3m; have := hsub_m hq2m hq4m; have := hsub_m hq2m hq5m
        have := hsub_m hq2m hq6m; have := hsub_m hq2m hq7m; have := hsub_m hq2m hq8m
        linarith

set_option maxHeartbeats 400000 in
/-- **Case A2-II (`D ≥ 8, a1 ≥ 4, b1 ≥ 4, w ≥ D + 1, 3 * b* ≤ D - 1`) — ALL `b*`!**
Proves our verified 1-variable `m2 := min(x2, y2)` per-layer `Option A` sum inequality:
for `δ : ℕ → ℤ` satisfying the per-layer bounds from Lemma A + Lemma D + Lemma 4.3,
`∑_{h=1}^D (δ h - w) ≤ 0`! -/
theorem gap2_caseA2II_largeD_all_bstar {D w bstar m2 : ℕ}
    (hD : 8 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hm2 : m2 ≤ gap2Q w bstar 2)
    (δ : ℕ → ℤ)
    (h1 : δ 1 - (w : ℤ) ≤ -1)
    (h2 : δ 2 - (w : ℤ) ≤ -((m2 - 1) / 3 : ℕ))
    (hD_bd : δ D - (w : ℤ) ≤ -((w - gap2Q w bstar 3 + 1 : ℕ) : ℤ))
    (h3 : δ 3 - (w : ℤ) ≤ max (-((m2 - 1) / 3 : ℕ) : ℤ) (((m2 + gap2Q w bstar 2 - 1 : ℕ) : ℤ) - w))
    (hmid : ∀ h ∈ Finset.Icc 4 (D - 1),
      δ h - (w : ℤ) ≤ max (-((m2 - 1) / 3 : ℕ) : ℤ)
        (max ((gap2Q w bstar 2 : ℤ) - w)
          (((min m2 (gap2Q w bstar 2) + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) - w))) :
    ∑ h ∈ Finset.Icc 1 D, (δ h - (w : ℤ)) ≤ 0 := by
  set q2 := gap2Q w bstar 2
  set q3 := gap2Q w bstar 3
  set smin : ℕ := (m2 - 1) / 3
  have hq2 : 3 * q2 ≤ 2 * w + 1 + bstar := gap2Q_mul_le w bstar 2
  have hq3 : 4 * q3 ≤ 2 * w + 1 + bstar := gap2Q_mul_le w bstar 3
  have hsplit : Finset.Icc 1 D = insert 1 (insert 2 (insert 3 (insert D (Finset.Icc 4 (D - 1))))) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit]
  rw [Finset.sum_insert (by simp; omega)]
  rw [Finset.sum_insert (by simp; omega)]
  rw [Finset.sum_insert (by simp; omega)]
  rw [Finset.sum_insert (by simp; omega)]
  by_cases hm2_small : m2 + q2 ≤ w + 1
  · have h3_le : δ 3 - (w : ℤ) ≤ 0 :=
      le_trans h3 (max_le (by omega) (by omega))
    have hmid_le : ∑ h ∈ Finset.Icc 4 (D - 1), (δ h - (w : ℤ)) ≤ 0 := by
      refine Finset.sum_nonpos (fun h hh => ?_)
      have hh4 := (Finset.mem_Icc.mp hh).1
      have hqh : gap2Q w bstar (h - 1) ≤ q2 := gap2Q_anti w bstar (by omega)
      have hml : min m2 q2 ≤ m2 := min_le_left _ _
      exact le_trans (hmid h hh) (max_le (by omega) (max_le (by omega) (by omega)))
    linarith
  · push Not at hm2_small
    have hmin_le : min m2 q2 ≤ q2 := min_le_right _ _
    have h3'' : δ 3 - (w : ℤ) ≤ (m2 : ℤ) + q2 - 1 - w :=
      le_trans h3 (max_le (by omega) (by omega))
    have hD_bd' : δ D - (w : ℤ) ≤ -((w : ℤ) - q3 + 1) := by
      have : ((w - q3 + 1 : ℕ) : ℤ) = (w : ℤ) - q3 + 1 := by omega
      linarith
    have hnat_bd : ∀ h, 4 ≤ h → h ≤ D - 1 →
        δ h - (w : ℤ) ≤ ((q2 + gap2Q w bstar (h - 1) - 1 - w : ℕ) : ℤ) := fun h hh1 hh2 =>
      le_trans (hmid h (Finset.mem_Icc.mpr ⟨hh1, hh2⟩))
        (max_le (by omega) (max_le (by omega) (by omega)))
    have hneg_bd : ∀ h, 4 ≤ h → h ≤ D - 1 →
        δ h - (w : ℤ) ≤ -min (smin : ℤ) ((w : ℤ) - ((q2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ)) := by
      intro h hh1 hh2
      have hqpos : 1 ≤ gap2Q w bstar (h - 1) := by
        unfold gap2Q; exact Nat.div_pos (by omega) (by omega)
      refine le_trans (hmid h (Finset.mem_Icc.mpr ⟨hh1, hh2⟩)) (max_le ?_ (max_le ?_ ?_))
      · exact neg_le_neg (min_le_left _ _)
      · have := min_le_right (smin : ℤ) ((w : ℤ) - ((q2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ)); omega
      · have := min_le_right (smin : ℤ) ((w : ℤ) - ((q2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ)); omega
    have hq4 := gap2Q_mul_le w bstar 4
    have hq5 := gap2Q_mul_le w bstar 5
    have hq6 := gap2Q_mul_le w bstar 6
    have hq7 := gap2Q_mul_le w bstar 7
    have hq8 := gap2Q_mul_le w bstar 8
    have hq9 := gap2Q_mul_le w bstar 9
    have hq10 := gap2Q_mul_le w bstar 10
    have hq12 := gap2Q_mul_le w bstar 12
    have hsum47 : ∀ f : ℕ → ℤ, ∑ h ∈ Finset.Icc 4 7, f h = f 4 + f 5 + f 6 + f 7 := fun f => by
      rw [gap2_sum_Icc_cons 4 7 (by omega), gap2_sum_Icc_cons 5 7 (by omega),
          gap2_sum_Icc_cons 6 7 (by omega), Finset.Icc_self, Finset.sum_singleton]; ring
    have hsum48 : ∀ f : ℕ → ℤ, ∑ h ∈ Finset.Icc 4 8, f h = f 4 + f 5 + f 6 + f 7 + f 8 := fun f => by
      rw [gap2_sum_Icc_cons 4 8 (by omega), gap2_sum_Icc_cons 5 8 (by omega),
          gap2_sum_Icc_cons 6 8 (by omega), gap2_sum_Icc_cons 7 8 (by omega),
          Finset.Icc_self, Finset.sum_singleton]; ring
    have hsum49 : ∀ f : ℕ → ℤ, ∑ h ∈ Finset.Icc 4 9, f h = f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f => by
      rw [gap2_sum_Icc_cons 4 9 (by omega), gap2_sum_Icc_cons 5 9 (by omega),
          gap2_sum_Icc_cons 6 9 (by omega), gap2_sum_Icc_cons 7 9 (by omega),
          gap2_sum_Icc_cons 8 9 (by omega), Finset.Icc_self, Finset.sum_singleton]; ring
    have hsum410 : ∀ f : ℕ → ℤ, ∑ h ∈ Finset.Icc 4 10, f h =
        f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := fun f => by
      rw [gap2_sum_Icc_cons 4 10 (by omega), gap2_sum_Icc_cons 5 10 (by omega),
          gap2_sum_Icc_cons 6 10 (by omega), gap2_sum_Icc_cons 7 10 (by omega),
          gap2_sum_Icc_cons 8 10 (by omega), gap2_sum_Icc_cons 9 10 (by omega),
          Finset.Icc_self, Finset.sum_singleton]; ring
    have h4 : δ 4 - (w : ℤ) ≤ ((q2 + q3 - 1 - w : ℕ) : ℤ) := by
      have := hnat_bd 4 (by omega) (by omega); exact this
    have h5 : δ 5 - (w : ℤ) ≤ ((q2 + gap2Q w bstar 4 - 1 - w : ℕ) : ℤ) := hnat_bd 5 (by omega) (by omega)
    have h6 : δ 6 - (w : ℤ) ≤ ((q2 + gap2Q w bstar 5 - 1 - w : ℕ) : ℤ) := hnat_bd 6 (by omega) (by omega)
    have h7 : δ 7 - (w : ℤ) ≤ ((q2 + gap2Q w bstar 6 - 1 - w : ℕ) : ℤ) := hnat_bd 7 (by omega) (by omega)
    by_cases hD22 : D ≤ 22
    · by_cases hw26 : w ≤ 26
      · linarith [gap2_a2ii_small_D22_w26 hD hD22 hw hw26 hb hm2 hm2_small δ h1 h2 h3'' hD_bd' hnat_bd hneg_bd]
      · -- D ∈ [8, 22], w ≥ 27: pure linarith!
        push Not at hw26
        have harith := gap2_a2ii_arith_D8_22_w27 hD hD22 (by omega) hb hm2 rfl hm2_small
          hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9
        by_cases hD8 : D = 8
        · subst hD8
          rw [show (8 - 1 : ℕ) = 7 by rfl, hsum47]
          have := harith.1 (by omega); linarith
        · by_cases hD9 : D = 9
          · subst hD9
            rw [show (9 - 1 : ℕ) = 8 by rfl, hsum48]
            have h8 : δ 8 - (w : ℤ) ≤ ((q2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ) := hnat_bd 8 (by decide) (by omega)
            have := harith.1 (by omega); linarith
          · by_cases hD10 : D = 10
            · subst hD10
              rw [show (10 - 1 : ℕ) = 9 by rfl, hsum49]
              have h8 : δ 8 - (w : ℤ) ≤ -min (smin : ℤ) ((w : ℤ) - ((q2 + gap2Q w bstar 7 - 1 : ℕ) : ℤ)) :=
                hneg_bd 8 (by decide) (by decide)
              have h9 : δ 9 - (w : ℤ) ≤ -min (smin : ℤ) ((w : ℤ) - ((q2 + gap2Q w bstar 8 - 1 : ℕ) : ℤ)) :=
                hneg_bd 9 (by decide) (by decide)
              have := harith.2.1 rfl; linarith
            · have hD11 : 11 ≤ D := by clear hmid hnat_bd hneg_bd harith; omega
              have h9D : 9 ≤ D - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 9 < 11) hD11)
              rw [gap2_sum_Icc_split 4 9 (D - 1) (by decide) h9D (fun h => δ h - (w : ℤ)), hsum49]
              have h8 : δ 8 - (w : ℤ) ≤ ((q2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ) :=
                hnat_bd 8 (by decide) (le_trans (by decide : 8 ≤ 9) h9D)
              have h9 : δ 9 - (w : ℤ) ≤ ((q2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ) :=
                hnat_bd 9 (by decide) h9D
              set sv10 : ℤ := min (smin : ℤ) ((w : ℤ) - ((q2 + gap2Q w bstar 9 - 1 : ℕ) : ℤ))
              have h10_sum : ∑ h ∈ Finset.Icc 10 (D - 1), (δ h - (w : ℤ)) ≤ -(((D - 10 : ℕ) : ℤ) * sv10) := by
                calc ∑ h ∈ Finset.Icc 10 (D - 1), (δ h - (w : ℤ))
                    ≤ ∑ _h ∈ Finset.Icc 10 (D - 1), (-sv10) := by
                      refine Finset.sum_le_sum (fun h hh => ?_)
                      have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
                      have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 9 := gap2Q_anti w bstar (by omega)
                      have hneg := hneg_bd h (by omega) hh2
                      have hle : sv10 ≤ min (smin : ℤ) ((w : ℤ) - ((q2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ)) :=
                        le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by
                          have : ((q2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) ≤ ((q2 + gap2Q w bstar 9 - 1 : ℕ) : ℤ) := by
                            exact_mod_cast Nat.sub_le_sub_right (Nat.add_le_add_left hqh q2) 1
                          linarith))
                      linarith
                  _ = -(((D - 10 : ℕ) : ℤ) * sv10) := by
                      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                          show D - 1 + 1 - 10 = D - 10 from by rw [Nat.sub_add_cancel (by exact le_trans (by decide : 1 ≤ 8) hD)]]
                      ring
              have := harith.2.2 (by omega); linarith
    · push Not at hD22
      have harith := gap2_a2ii_arith_D23 (by omega) hw hb hm2 rfl hm2_small
        hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 hq12
      have h10D : 10 ≤ D - 1 := by clear hmid hnat_bd hneg_bd harith; omega
      have h12D : 12 ≤ D - 1 := by clear hmid hnat_bd hneg_bd harith; omega
      rw [gap2_sum_Icc_split 4 10 (D - 1) (by decide) h10D (fun h => δ h - (w : ℤ)), hsum410,
          gap2_sum_Icc_split 11 12 (D - 1) (by decide) h12D (fun h => δ h - (w : ℤ))]
      have h1112 : ∑ h ∈ Finset.Icc 11 12, (δ h - (w : ℤ)) ≤ 0 := by
        refine Finset.sum_nonpos (fun h hh => ?_)
        have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
        have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 10 := gap2Q_anti w bstar (by clear hmid hnat_bd hneg_bd harith; omega)
        have hnat := hnat_bd h (le_trans (by decide : 4 ≤ 11) hh1) (le_trans hh2 h12D)
        have h0 : q2 + gap2Q w bstar (h - 1) - 1 - w = 0 := by clear hmid hnat_bd hneg_bd harith hnat; omega
        rw [h0] at hnat; exact hnat
      set sv : ℤ := min (smin : ℤ) ((w : ℤ) - ((q2 + gap2Q w bstar 12 - 1 : ℕ) : ℤ))
      have h13 : ∑ h ∈ Finset.Icc 13 (D - 1), (δ h - (w : ℤ)) ≤ -(((D - 13 : ℕ) : ℤ) * sv) := by
        calc ∑ h ∈ Finset.Icc 13 (D - 1), (δ h - (w : ℤ))
            ≤ ∑ _h ∈ Finset.Icc 13 (D - 1), (-sv) := by
              refine Finset.sum_le_sum (fun h hh => ?_)
              have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
              have hqh : gap2Q w bstar (h - 1) ≤ gap2Q w bstar 12 := gap2Q_anti w bstar (by clear hmid hnat_bd hneg_bd harith; omega)
              have hneg := hneg_bd h (le_trans (by decide : 4 ≤ 13) hh1) hh2
              have hle : sv ≤ min (smin : ℤ) ((w : ℤ) - ((q2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ)) :=
                le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by
                  have : ((q2 + gap2Q w bstar (h - 1) - 1 : ℕ) : ℤ) ≤ ((q2 + gap2Q w bstar 12 - 1 : ℕ) : ℤ) := by
                    exact_mod_cast Nat.sub_le_sub_right (Nat.add_le_add_left hqh q2) 1
                  linarith))
              linarith
          _ = -(((D - 13 : ℕ) : ℤ) * sv) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                  show D - 1 + 1 - 13 = D - 13 from by rw [Nat.sub_add_cancel (by exact le_trans (by decide : 1 ≤ 8) hD)]]
              ring
      have h8 : δ 8 - (w : ℤ) ≤ ((q2 + gap2Q w bstar 7 - 1 - w : ℕ) : ℤ) :=
        hnat_bd 8 (by decide) (le_trans (by decide : 8 ≤ 10) h10D)
      have h9 : δ 9 - (w : ℤ) ≤ ((q2 + gap2Q w bstar 8 - 1 - w : ℕ) : ℤ) :=
        hnat_bd 9 (by decide) (le_trans (by decide : 9 ≤ 10) h10D)
      have h10 : δ 10 - (w : ℤ) ≤ ((q2 + gap2Q w bstar 9 - 1 - w : ℕ) : ℤ) :=
        hnat_bd 10 (by decide) h10D
      linarith

/-- **Case A2-II (`b1 = 3`, `D ≥ 6`, `b* ≤ 1`)**:
Exact `Option A` closure for both `(u_2, v_2) = (1, 2)` and `(u_2, v_2) = (2, 1)`. -/
theorem gap2_caseA2II_b1_eq3 {w bstar t x2 x3 x4 y2 e3 e4 e5 save2 saveD : ℕ}
    (hb : bstar ≤ 1) (hw : 3 ≤ w)
    (ht : t ≤ w) (hx2 : x2 ≤ gap2Q w bstar 2) (hx3 : x3 ≤ gap2Q w bstar 3)
    (hx4 : x4 ≤ gap2Q w bstar 4) (hy2 : y2 ≤ gap2Q w bstar 2)
    (hx32 : x3 ≤ x2) (hx43 : x4 ≤ x3)
    (he3 : e3 ≤ x2 + y2 - 1 - w)
    (he4 : e4 ≤ x3 + y2 - 1 - w)
    (he5 : e5 ≤ x4 + y2 - 1 - w)
    (hsD : w - y2 ≤ saveD)
    (hs2 : ((x2 + x3 - 1) / 4 ≤ save2) ∨
      (((w - t) + y2 - 1) / 3 ≤ save2 ∧ (1 ≤ e3 → x3 + t ≤ x2 + y2))) :
    e3 + e4 + e5 ≤ 1 + save2 + saveD := by
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  rcases hs2 with h12 | ⟨h21, hbeat⟩
  · omega
  · by_cases he3_0 : e3 = 0
    · omega
    · have := hbeat (by omega)
      omega

end Erdos561
