module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos561

open Finset

private def prefSum (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefSum c k + c k

private lemma prefSum_eq_sum_range (c : ℕ → ℕ) (k : ℕ) :
    prefSum c k = ∑ j ∈ Finset.range k, c j := by
  induction k with
  | zero => simp [prefSum]
  | succ k ih => rw [prefSum, ih, Finset.sum_range_succ]

private lemma prefSum_mono (c : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefSum c a ≤ prefSum c b := by
  rw [prefSum_eq_sum_range, prefSum_eq_sum_range]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma abel_nondecreasing_le (w c : ℕ → ℕ) (m : ℕ)
    (hmono : ∀ i j : ℕ, i ≤ j → j < m → w i ≤ w j)
    (hgood : ∀ t < m, 2 * (prefSum c m - prefSum c t) ≤ ∑ i ∈ Finset.Ico t m, prefSum c (i + 1)) :
    ∑ j ∈ Finset.range m, c j * (2 * w j) ≤
      ∑ i ∈ Finset.range m, prefSum c (i + 1) * w i := by
  let δ : ℕ → ℕ := fun t => if t = 0 then w 0 else w t - w (t - 1)
  have hw_eq : ∀ i < m, w i = ∑ t ∈ Finset.range (i + 1), δ t := by
    intro i hi
    induction i with
    | zero => simp [δ]
    | succ i ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hle : w i ≤ w (i + 1) := hmono i (i + 1) (by omega) hi
      simp only [δ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      omega
  have hlhs : ∑ j ∈ Finset.range m, c j * (2 * w j) =
      ∑ t ∈ Finset.range m, δ t * (2 * (prefSum c m - prefSum c t)) := by
    have h1 : ∑ j ∈ Finset.range m, c j * (2 * w j) =
        ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range (j + 1), δ t * (2 * c j) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [hw_eq j (Finset.mem_range.mp hj), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [h1]
    have h2 : ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range (j + 1), δ t * (2 * c j) =
        ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range m, if t ≤ j then δ t * (2 * c j) else 0 := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjm : j < m := Finset.mem_range.mp hj
      rw [← Finset.sum_filter]
      have hf : (Finset.range m).filter (fun t => t ≤ j) = Finset.range (j + 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have htm : t < m := Finset.mem_range.mp ht
    rw [← Finset.sum_filter]
    have hf : (Finset.range m).filter (fun j => t ≤ j) = Finset.Ico t m := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hf, ← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    have hsplit : Finset.range m = Finset.range t ∪ Finset.Ico t m := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range t) (Finset.Ico t m) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hsum_eq : prefSum c m = prefSum c t + ∑ j ∈ Finset.Ico t m, c j := by
      rw [prefSum_eq_sum_range, prefSum_eq_sum_range, hsplit, Finset.sum_union hdisj]
    omega
  have hrhs : ∑ i ∈ Finset.range m, prefSum c (i + 1) * w i =
      ∑ t ∈ Finset.range m, δ t * (∑ i ∈ Finset.Ico t m, prefSum c (i + 1)) := by
    have h1 : ∑ i ∈ Finset.range m, prefSum c (i + 1) * w i =
        ∑ i ∈ Finset.range m, ∑ t ∈ Finset.range (i + 1), δ t * prefSum c (i + 1) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [hw_eq i (Finset.mem_range.mp hi), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [h1]
    have h2 : ∑ i ∈ Finset.range m, ∑ t ∈ Finset.range (i + 1), δ t * prefSum c (i + 1) =
        ∑ i ∈ Finset.range m, ∑ t ∈ Finset.range m, if t ≤ i then δ t * prefSum c (i + 1) else 0 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have him : i < m := Finset.mem_range.mp hi
      rw [← Finset.sum_filter]
      have hf : (Finset.range m).filter (fun t => t ≤ i) = Finset.range (i + 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have htm : t < m := Finset.mem_range.mp ht
    rw [← Finset.sum_filter]
    have hf : (Finset.range m).filter (fun i => t ≤ i) = Finset.Ico t m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hf, ← Finset.mul_sum]
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum (fun t ht => Nat.mul_le_mul_left _ (hgood t (Finset.mem_range.mp ht)))

private lemma sum_pow_two_range (k : ℕ) :
    ∑ j ∈ Finset.range k, 2 ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

/-- Exponential Abel-summation closure for greedy component peeling:
banks `∑ i ∈ range m, e i` for some `m ≤ q` with `q - m ≤ Nat.log 2 M + 1` (for `1 ≤ M`). -/
theorem greedy_peel_abel_exp_arith {M q S E : ℕ} (_hM1 : 1 ≤ M)
    (w e c : ℕ → ℕ)
    (hmono : ∀ i j : ℕ, i ≤ j → j < q → w i ≤ w j)
    (hc_sum : ∑ j ∈ Finset.range q, c j ≤ M)
    (hpre : ∀ m ≤ q,
      S + ∑ i ∈ Finset.range m, ((∑ j ∈ Finset.range (i + 1), c j) * w i + e i) ≤
        (∑ j ∈ Finset.range m, c j * (2 * w j - 1)) + E) :
    ∃ m ≤ q, S + ∑ i ∈ Finset.range m, e i ≤ E ∧ (m = q ∨ q - m ≤ Nat.log 2 M + 1) := by
  let Good : ℕ → Prop := fun m =>
    ∀ t < m, 2 * (prefSum c m - prefSum c t) ≤ ∑ i ∈ Finset.Ico t m, prefSum c (i + 1)
  have hbank : ∀ m ≤ q, Good m → S + ∑ i ∈ Finset.range m, e i ≤ E := by
    intro m hm hgm
    have h1 := hpre m hm
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ i ∈ Finset.range m, (∑ j ∈ Finset.range (i + 1), c j) * w i =
        ∑ i ∈ Finset.range m, prefSum c (i + 1) * w i :=
      Finset.sum_congr rfl (fun i _ => by rw [prefSum_eq_sum_range])
    have h3 : ∑ j ∈ Finset.range m, c j * (2 * w j - 1) ≤ ∑ j ∈ Finset.range m, c j * (2 * w j) :=
      Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h4 := abel_nondecreasing_le w c m (fun i j hij hj => hmono i j hij (lt_of_lt_of_le hj hm)) hgm
    omega
  let Gset := (Finset.range (q + 1)).filter Good
  have h0_mem : 0 ∈ Gset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun t ht => by omega⟩
  set m := Gset.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ Gset := Finset.max'_mem Gset ⟨0, h0_mem⟩
  have hm_le : m ≤ q := by have := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1; omega
  have hm_good : Good m := (Finset.mem_filter.mp hm_mem).2
  by_cases hmq : m = q
  · exact ⟨m, hm_le, hbank m hm_le hm_good, Or.inl hmq⟩
  · refine ⟨m, hm_le, hbank m hm_le hm_good, Or.inr ?_⟩
    let A : ℕ → ℕ := fun r => prefSum c (m + r) - prefSum c m
    have hA_exp : ∀ r : ℕ, 1 ≤ r → r ≤ q - m → 2 ^ (r - 1) ≤ A r := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ihr =>
        intro hr1 hrle
        have hnotG : ¬ Good (m + r) := by
          intro hG
          have hmem : m + r ∈ Gset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hG⟩
          have := Finset.le_max' Gset (m + r) hmem
          omega
        dsimp only [Good] at hnotG
        push Not at hnotG
        obtain ⟨t, ht_lt, hlt⟩ := hnotG
        have hstep : ∃ t' < r, A r > 2 * A t' + ∑ j ∈ Finset.Ico (t' + 1) r, A j := by
          by_cases htm : t < m
          · have hgm := hm_good t htm
            have hIco_split : Finset.Ico t (m + r) = Finset.Ico t m ∪ Finset.Ico m (m + r) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
            have hIco_disj : Disjoint (Finset.Ico t m) (Finset.Ico m (m + r)) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              simp only [Finset.mem_Ico] at h1 h2; omega
            rw [hIco_split, Finset.sum_union hIco_disj] at hlt
            have hpm1 : prefSum c t ≤ prefSum c m := prefSum_mono c (le_of_lt htm)
            have hpm2 : prefSum c m ≤ prefSum c (m + r) := prefSum_mono c (by omega)
            have hlt_tail : ∑ i ∈ Finset.Ico m (m + r), prefSum c (i + 1) <
                2 * (prefSum c (m + r) - prefSum c m) := by omega
            have hge_A : ∑ j ∈ Finset.Ico 1 (r + 1), A j ≤
                ∑ i ∈ Finset.Ico m (m + r), prefSum c (i + 1) := by
              have hbij : ∑ j ∈ Finset.Ico 1 (r + 1), A j =
                  ∑ i ∈ Finset.Ico m (m + r), (prefSum c (i + 1) - prefSum c m) := by
                refine Finset.sum_bij (fun j _ => m + j - 1) ?_ ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
                · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
                · intro i hi; simp only [Finset.mem_Ico] at hi
                  exact ⟨i - m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro j hj; simp only [Finset.mem_Ico] at hj
                  dsimp only [A]; congr 2; omega
              rw [hbij]
              exact Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
            have hsplit_r : ∑ j ∈ Finset.Ico 1 (r + 1), A j =
                (∑ j ∈ Finset.Ico 1 r, A j) + A r := by
              have h1 : Finset.Ico 1 (r + 1) = insert r (Finset.Ico 1 r) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [h1, Finset.sum_insert (by simp), add_comm]
            have hlt_tail' : ∑ i ∈ Finset.Ico m (m + r), prefSum c (i + 1) < 2 * A r := hlt_tail
            rw [hsplit_r] at hge_A
            have hA0 : A 0 = 0 := by simp [A]
            refine ⟨0, by omega, ?_⟩
            rw [hA0, mul_zero, zero_add]; simp only [zero_add]; omega
          · let t' := t - m
            have ht'_lt : t' < r := by omega
            have ht_eq : m + t' = t := by omega
            have hpm1 : prefSum c m ≤ prefSum c t := prefSum_mono c (by omega)
            have hpm2 : prefSum c t ≤ prefSum c (m + r) := prefSum_mono c (by omega)
            have hge_A : ∑ j ∈ Finset.Ico (t' + 1) (r + 1), A j ≤
                ∑ i ∈ Finset.Ico t (m + r), prefSum c (i + 1) := by
              have hbij : ∑ j ∈ Finset.Ico (t' + 1) (r + 1), A j =
                  ∑ i ∈ Finset.Ico t (m + r), (prefSum c (i + 1) - prefSum c m) := by
                refine Finset.sum_bij (fun j _ => m + j - 1) ?_ ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
                · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
                · intro i hi; simp only [Finset.mem_Ico] at hi
                  exact ⟨i - m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro j hj; simp only [Finset.mem_Ico] at hj
                  dsimp only [A]; congr 2; omega
              rw [hbij]
              exact Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
            have hsplit_r : ∑ j ∈ Finset.Ico (t' + 1) (r + 1), A j =
                (∑ j ∈ Finset.Ico (t' + 1) r, A j) + A r := by
              have h1 : Finset.Ico (t' + 1) (r + 1) = insert r (Finset.Ico (t' + 1) r) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [h1, Finset.sum_insert (by simp), add_comm]
            have hsub_eq : prefSum c (m + r) - prefSum c t = A r - A t' := by
              dsimp only [A]; rw [ht_eq]; omega
            refine ⟨t', ht'_lt, ?_⟩
            omega
        rcases hstep with ⟨t', ht'_lt, hAr_gt⟩
        by_cases ht'0 : t' = 0
        · subst ht'0
          have hsum_ge : 2 ^ (r - 1) - 1 ≤ ∑ j ∈ Finset.Ico 1 r, A j := by
            have h1 : ∑ j ∈ Finset.range (r - 1), 2 ^ j ≤ ∑ j ∈ Finset.Ico 1 r, A j := by
              have hbij : ∑ j ∈ Finset.range (r - 1), 2 ^ j =
                  ∑ j ∈ Finset.Ico 1 r, 2 ^ (j - 1) := by
                refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
                · intro j₁ _ j₂ _ heq; omega
                · intro j hj; simp only [Finset.mem_Ico] at hj
                  exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
                · intro j _; simp
              rw [hbij]
              exact Finset.sum_le_sum (fun j hj => ihr j (Finset.mem_Ico.mp hj).2
                (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega))
            rw [sum_pow_two_range] at h1; exact h1
          have hA0 : A 0 = 0 := by simp [A]
          have hpow1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by omega)
          rw [hA0] at hAr_gt
          simp only [mul_zero, zero_add] at hAr_gt
          omega
        · have ht'1 : 1 ≤ t' := by omega
          have hAt' : 2 ^ (t' - 1) ≤ A t' := ihr t' ht'_lt ht'1 (by omega)
          have hsum_ge : 2 ^ (r - 1) - 2 ^ t' ≤ ∑ j ∈ Finset.Ico (t' + 1) r, A j := by
            have hbij : ∑ j ∈ Finset.Ico t' (r - 1), 2 ^ j =
                ∑ j ∈ Finset.Ico (t' + 1) r, 2 ^ (j - 1) := by
              refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
              · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
              · intro j₁ _ j₂ _ heq; omega
              · intro j hj; simp only [Finset.mem_Ico] at hj
                exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j _; simp
            have hle1 : ∑ j ∈ Finset.Ico t' (r - 1), 2 ^ j ≤ ∑ j ∈ Finset.Ico (t' + 1) r, A j := by
              rw [hbij]
              exact Finset.sum_le_sum (fun j hj => ihr j (Finset.mem_Ico.mp hj).2
                (by have := (Finset.mem_Ico.mp hj).1; omega) (by have := (Finset.mem_Ico.mp hj).2; omega))
            have hsplit : Finset.range (r - 1) = Finset.range t' ∪ Finset.Ico t' (r - 1) := by
              ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            have hdisj : Disjoint (Finset.range t') (Finset.Ico t' (r - 1)) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
            have hsum_tot := sum_pow_two_range (r - 1)
            rw [hsplit, Finset.sum_union hdisj, sum_pow_two_range t'] at hsum_tot
            have hpow_le : 2 ^ t' ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have h1 : 1 ≤ 2 ^ t' := Nat.one_le_pow t' 2 (by omega)
            omega
          have hpow_eq : 2 * 2 ^ (t' - 1) = 2 ^ t' := by
            have : t' = (t' - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ, mul_comm]
          have hpow_le : 2 ^ t' ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hpow1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by omega)
          omega
    have hpow_le_M : 2 ^ (q - m - 1) ≤ M := by
      have h1 := hA_exp (q - m) (by omega) le_rfl
      have h2 : m + (q - m) = q := by omega
      dsimp only [A] at h1
      rw [h2, prefSum_eq_sum_range] at h1
      omega
    have hlog := Nat.le_log_of_pow_le (by omega : 1 < 2) hpow_le_M
    omega

/-- Translates `greedy_peel_abel_exp_arith` and `M * (tau - off) ≤ 2 * ∑_{i < q} e_i` into
`S + tau ≤ E + (Nat.log 2 M + 1 + off)` for any `M ≥ 2` and `off ∈ ℕ`. -/
theorem greedy_peel_exp_tau_close {M q S E tau off : ℕ} (hM2 : 2 ≤ M)
    (e : ℕ → ℕ)
    (he_le : ∀ i < q, e i ≤ M / 2)
    (htau : M * (tau - off) ≤ 2 * ∑ i ∈ Finset.range q, e i)
    (hres : ∃ m ≤ q, S + ∑ i ∈ Finset.range m, e i ≤ E ∧ (m = q ∨ q - m ≤ Nat.log 2 M + 1)) :
    S + tau ≤ E + (Nat.log 2 M + 1 + off) := by
  rcases hres with ⟨m, hmq, hbank, hqm⟩
  rcases hqm with rfl | hdiff
  · have htau_le : tau - off ≤ ∑ i ∈ Finset.range m, e i := by
      have h1 : M * (tau - off) ≤ M * ∑ i ∈ Finset.range m, e i :=
        le_trans htau (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    omega
  · have hsplit : ∑ i ∈ Finset.range q, e i =
        (∑ i ∈ Finset.range m, e i) + ∑ i ∈ Finset.Ico m q, e i := by
      have hu : Finset.range q = Finset.range m ∪ Finset.Ico m q := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range m) (Finset.Ico m q) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      rw [hu, Finset.sum_union hd]
    have hdrop_le : ∑ i ∈ Finset.Ico m q, e i ≤ (q - m) * (M / 2) := by
      calc ∑ i ∈ Finset.Ico m q, e i ≤ ∑ _i ∈ Finset.Ico m q, (M / 2) :=
            Finset.sum_le_sum (fun i hi => he_le i (Finset.mem_Ico.mp hi).2)
        _ = (q - m) * (M / 2) := by simp [Nat.card_Ico]
    have hdrop2 : 2 * ∑ i ∈ Finset.Ico m q, e i ≤ M * (Nat.log 2 M + 1) := by
      calc 2 * ∑ i ∈ Finset.Ico m q, e i ≤ 2 * ((q - m) * (M / 2)) := Nat.mul_le_mul_left 2 hdrop_le
        _ = (q - m) * (2 * (M / 2)) := by ring
        _ ≤ (Nat.log 2 M + 1) * M := Nat.mul_le_mul hdiff (by omega)
        _ = M * (Nat.log 2 M + 1) := Nat.mul_comm _ _
    have h2t : 2 * ∑ i ∈ Finset.range m, e i ≤ M * ∑ i ∈ Finset.range m, e i :=
      Nat.mul_le_mul_right (∑ i ∈ Finset.range m, e i) (by omega)
    have hMtau : M * (tau - off) ≤ M * ((∑ i ∈ Finset.range m, e i) + (Nat.log 2 M + 1)) := by
      rw [Nat.mul_add]; omega
    have htau_le := Nat.le_of_mul_le_mul_left hMtau (by omega : 0 < M)
    omega

end Erdos561
