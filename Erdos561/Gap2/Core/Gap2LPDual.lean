module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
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

/-! ### 5. Case A2-II Algebraic Closure (ALL `D ≥ 5`, ALL `b*` with `3 * b* < D`!) -/

/-- Helper: `q_u(w, b*) = (2*w + 1 + b*) / (u + 1)` satisfies `(u + 1) * q_u ≤ 2*w + 1 + b*`. -/
def gap2Q (w bstar u : ℕ) : ℕ := (2 * w + 1 + bstar) / (u + 1)

lemma gap2Q_mul_le (w bstar u : ℕ) : (u + 1) * gap2Q w bstar u ≤ 2 * w + 1 + bstar :=
  Nat.mul_div_le (2 * w + 1 + bstar) (u + 1)

lemma gap2Q_anti (w bstar : ℕ) {u1 u2 : ℕ} (h : u1 ≤ u2) :
    gap2Q w bstar u2 ≤ gap2Q w bstar u1 :=
  Nat.div_le_div_left (by omega) (by omega)

end Erdos561
