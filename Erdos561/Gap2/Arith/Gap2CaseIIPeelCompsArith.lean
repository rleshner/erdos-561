module

public import Erdos561.Gap2.Arith.Gap2CaseIITrigC4Arith

@[expose] public section

namespace Erdos561

open Finset

/-! ### 1. Pure Abel-Summation Lemma for Greedy Component Peeling -/

/-- Pure `ℕ` Abel summation on `Finset.range m`:
`∑ i ∈ range m, (∑ j ∈ range (i + 1), c j) * w i = ∑ j ∈ range m, c j * (∑ i ∈ Ico j m, w i)`. -/
private lemma sum_range_prefix_mul_eq_abel (w c : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (∑ j ∈ Finset.range (i + 1), c j) * w i =
      ∑ j ∈ Finset.range m, c j * (∑ i ∈ Finset.Ico j m, w i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (f := fun i => (∑ j ∈ Finset.range (i + 1), c j) * w i),
        Finset.sum_range_succ (f := fun j => c j * (∑ i ∈ Finset.Ico j (m + 1), w i)), ih]
    have hstep : ∑ j ∈ Finset.range m, c j * (∑ i ∈ Finset.Ico j (m + 1), w i) =
        (∑ j ∈ Finset.range m, c j * (∑ i ∈ Finset.Ico j m, w i)) +
        (∑ j ∈ Finset.range m, c j * w m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjlt : j < m := Finset.mem_range.mp hj
      have hIco : Finset.Ico j (m + 1) = insert m (Finset.Ico j m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), mul_add, add_comm]
    have hlast : Finset.Ico m (m + 1) = {m} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hstep, hlast, Finset.sum_singleton, Finset.sum_range_succ, add_mul, Finset.sum_mul]
    ring

/-- Pure Abel-summation closure for greedy component peeling:
given `w, e, c : ℕ → ℕ` on `range q` with `w` nondecreasing, `∑ j ∈ range q, c j ≤ M`, and
for every `m ≤ q`,
`S + ∑ i ∈ range m, ((∑ j ∈ range (i + 1), c j) * w i + e i) ≤ (∑ j ∈ range m, c j * (2 * w j - 1)) + E`,
either ALL `∑ i ∈ range q, e i` edges are banked, or some `m < q` banks `∑ i ∈ range m, e i`
with `2 * (q - m) ≤ M + 2`. -/
lemma greedy_peel_abel_arith {M q S E : ℕ} (hM2 : 2 ≤ M)
    (w e c : ℕ → ℕ)
    (hmono : ∀ i j : ℕ, i ≤ j → j < q → w i ≤ w j)
    (hc_sum : ∑ j ∈ Finset.range q, c j ≤ M)
    (hpre : ∀ m ≤ q,
      S + ∑ i ∈ Finset.range m, ((∑ j ∈ Finset.range (i + 1), c j) * w i + e i) ≤
        (∑ j ∈ Finset.range m, c j * (2 * w j - 1)) + E) :
    (S + ∑ i ∈ Finset.range q, e i ≤ E) ∨
    (∃ m < q, S + ∑ i ∈ Finset.range m, e i ≤ E ∧ 2 * (q - m) ≤ M + 2) := by
  have hbank : ∀ m ≤ q, (m = 0 ∨ c (m - 1) = 0) → S + ∑ i ∈ Finset.range m, e i ≤ E := by
    intro m hm hzero
    have h1 := hpre m hm
    rw [Finset.sum_add_distrib, sum_range_prefix_mul_eq_abel w c m] at h1
    have hdom : ∑ j ∈ Finset.range m, c j * (2 * w j - 1) ≤
        ∑ j ∈ Finset.range m, c j * (∑ i ∈ Finset.Ico j m, w i) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hjlt : j < m := Finset.mem_range.mp hj
      by_cases hlast : j + 1 = m
      · rcases hzero with rfl | hcz
        · omega
        · have : j = m - 1 := by omega
          rw [this, hcz]; simp
      · refine Nat.mul_le_mul_left _ ?_
        have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.Ico j m := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_Ico]; rcases hx with rfl | rfl <;> omega
        have hle := Finset.sum_le_sum_of_subset (f := w) hsub
        rw [Finset.sum_pair (by omega : j ≠ j + 1)] at hle
        have hm12 := hmono j (j + 1) (by omega) (by omega)
        omega
    omega
  by_cases hq2 : q ≤ 2
  · by_cases hq0 : q = 0
    · left; subst hq0; simpa using hbank 0 le_rfl (Or.inl rfl)
    · right; exact ⟨0, by omega, by simpa using hbank 0 (by omega) (Or.inl rfl), by omega⟩
  let zeros := (Finset.range (q + 1)).filter (fun m => m = 0 ∨ c (m - 1) = 0)
  have h0_mem : 0 ∈ zeros := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  set m := zeros.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ zeros := Finset.max'_mem zeros ⟨0, h0_mem⟩
  have hm_le : m ≤ q := by have := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1; omega
  have hm_prop : m = 0 ∨ c (m - 1) = 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_pos_after : ∀ j : ℕ, m ≤ j → j < q → 1 ≤ c j := by
    intro j hmj hjq
    by_contra h0
    have hcz : c j = 0 := by omega
    have hj1_mem : j + 1 ∈ zeros :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr (by simpa using hcz)⟩
    have := Finset.le_max' zeros (j + 1) hj1_mem
    omega
  by_cases hmq : m = q
  · left; exact hbank q le_rfl (by rwa [← hmq])
  · have hm_lt : m < q := by omega
    by_cases hqm1 : q - m = 1
    · right; exact ⟨m, hm_lt, hbank m hm_le hm_prop, by omega⟩
    · by_cases htail_le : c (q - 1) ≤ ∑ j ∈ Finset.range (q - 2), c j
      · left
        have h1 := hpre q le_rfl
        rw [Finset.sum_add_distrib, sum_range_prefix_mul_eq_abel w c q] at h1
        have hsum_all : ∑ j ∈ Finset.range q,
              (c j * (2 * w j - 1) + if j < q - 2 then c j * (w (q - 1) - 1) else 0) ≤
            ∑ j ∈ Finset.range q,
              (c j * (∑ i ∈ Finset.Ico j q, w i) + if j = q - 1 then c j * (w (q - 1) - 1) else 0) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hjlt : j < q := Finset.mem_range.mp hj
          by_cases hj1 : j < q - 2
          · have hjne : j ≠ q - 1 := by omega
            simp only [hj1, hjne, ↓reduceIte, add_zero]
            rw [← mul_add]; refine Nat.mul_le_mul_left _ ?_
            have hsub : ({j, j + 1, q - 1} : Finset ℕ) ⊆ Finset.Ico j q := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [Finset.mem_Ico]; rcases hx with rfl | rfl | rfl <;> omega
            have hle := Finset.sum_le_sum_of_subset (f := w) hsub
            rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : j + 1 ≠ q - 1)] at hle
            have hm1 := hmono j (j + 1) (by omega) (by omega)
            omega
          · by_cases hj2 : j = q - 2
            · have hjne : j ≠ q - 1 := by omega
              simp only [hj1, hjne, ↓reduceIte, add_zero]
              refine Nat.mul_le_mul_left _ ?_
              have hsub : ({j, q - 1} : Finset ℕ) ⊆ Finset.Ico j q := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                simp only [Finset.mem_Ico]; rcases hx with rfl | rfl <;> omega
              have hle := Finset.sum_le_sum_of_subset (f := w) hsub
              rw [Finset.sum_pair (by omega : j ≠ q - 1)] at hle
              have hm1 := hmono j (q - 1) (by omega) (by omega)
              omega
            · have hj3 : j = q - 1 := by omega
              subst hj3
              simp only [show ¬ (q - 1 < q - 2) by omega, ↓reduceIte, add_zero]
              rw [← mul_add]; refine Nat.mul_le_mul_left _ ?_
              have hsing : Finset.Ico (q - 1) q = {q - 1} := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
              rw [hsing, Finset.sum_singleton]; omega
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
        have hlhs_ex : ∑ j ∈ Finset.range q, (if j < q - 2 then c j * (w (q - 1) - 1) else 0) =
            (∑ j ∈ Finset.range (q - 2), c j) * (w (q - 1) - 1) := by
          rw [← Finset.sum_filter, Finset.sum_mul]
          have hfilt : (Finset.range q).filter (fun j => j < q - 2) = Finset.range (q - 2) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
        have hrhs_ex : ∑ j ∈ Finset.range q, (if j = q - 1 then c j * (w (q - 1) - 1) else 0) =
            c (q - 1) * (w (q - 1) - 1) := by
          rw [Finset.sum_eq_single (q - 1)]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        rw [hlhs_ex, hrhs_ex] at hsum_all
        have hmul_le : c (q - 1) * (w (q - 1) - 1) ≤ (∑ j ∈ Finset.range (q - 2), c j) * (w (q - 1) - 1) :=
          Nat.mul_le_mul_right _ htail_le
        omega
      · right
        refine ⟨m, hm_lt, hbank m hm_le hm_prop, ?_⟩
        have htake_ge : q - 2 - m ≤ ∑ j ∈ Finset.range (q - 2), c j := by
          calc q - 2 - m = (Finset.Ico m (q - 2)).card := by rw [Nat.card_Ico]
            _ = ∑ _j ∈ Finset.Ico m (q - 2), 1 := by simp
            _ ≤ ∑ j ∈ Finset.Ico m (q - 2), c j :=
                Finset.sum_le_sum (fun j hj => hm_pos_after j (Finset.mem_Ico.mp hj).1 (by
                  have := (Finset.mem_Ico.mp hj).2; omega))
            _ ≤ ∑ j ∈ Finset.range (q - 2), c j :=
                Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
        have hcs_full : (∑ j ∈ Finset.range (q - 2), c j) + c (q - 2) + c (q - 1) =
            ∑ j ∈ Finset.range q, c j := by
          have hq1 : q = (q - 1) + 1 := by omega
          have hq2' : q - 1 = (q - 2) + 1 := by omega
          conv_rhs => rw [hq1, Finset.sum_range_succ, hq2', Finset.sum_range_succ]
          rw [← hq2']
        have hcq2 : 1 ≤ c (q - 2) := hm_pos_after (q - 2) (by omega) (by omega)
        omega

/-! ### 2. `tauAB` Slack Corollaries (`α₀ = 1` and `α₀ ≥ 3, M ∈ {5, 6, 7}`) -/

lemma greedy_peel_alpha1_close {M q S E tau : ℕ} (hM3 : 3 ≤ M)
    (e : ℕ → ℕ)
    (he_le : ∀ i < q, e i ≤ M / 2)
    (htau : M * tau ≤ 2 * ∑ i ∈ Finset.range q, e i)
    (hres : (S + ∑ i ∈ Finset.range q, e i ≤ E) ∨
      (∃ m < q, S + ∑ i ∈ Finset.range m, e i ≤ E ∧ 2 * (q - m) ≤ M + 2)) :
    S + tau ≤ E + (if M = 3 then 1 else M / 2 + 1) := by
  rcases hres with hall | ⟨m, hmq, hbank, hqm⟩
  · have htau_le : tau ≤ ∑ i ∈ Finset.range q, e i := by
      have : M * tau ≤ M * ∑ i ∈ Finset.range q, e i :=
        le_trans htau (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_of_mul_le_mul_left this (by omega)
    split_ifs <;> omega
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
        _ = (q - m) * (M / 2) := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
    split_ifs with hM3eq
    · subst hM3eq
      have : ∑ i ∈ Finset.Ico m q, e i ≤ 2 := by
        have h2 : (q - m) * (3 / 2) ≤ 2 := by omega
        omega
      omega
    · have hM4 : 4 ≤ M := by omega
      have hqm' : q - m ≤ M / 2 + 1 := by omega
      have hdrop2 : 2 * ∑ i ∈ Finset.Ico m q, e i ≤ M * (M / 2 + 1) := by
        calc 2 * ∑ i ∈ Finset.Ico m q, e i ≤ 2 * ((q - m) * (M / 2)) := Nat.mul_le_mul_left 2 hdrop_le
          _ = (q - m) * (2 * (M / 2)) := by ring
          _ ≤ (M / 2 + 1) * M := Nat.mul_le_mul hqm' (by omega)
          _ = M * (M / 2 + 1) := Nat.mul_comm _ _
      have h2t : 2 * ∑ i ∈ Finset.range m, e i ≤ M * ∑ i ∈ Finset.range m, e i :=
        Nat.mul_le_mul_right _ (by omega)
      have hMtau : M * tau ≤ M * ((∑ i ∈ Finset.range m, e i) + (M / 2 + 1)) := by
        rw [Nat.mul_add]; omega
      have htau_le := Nat.le_of_mul_le_mul_left hMtau (by omega : 0 < M)
      omega

lemma greedy_peel_alpha_ge3_close {M q S E tau : ℕ} (hM5 : 5 ≤ M) (hM7 : M ≤ 7)
    (e : ℕ → ℕ) (he_pos : ∀ i < q, 1 ≤ e i) (htau : tau ≤ q)
    (hres : (S + ∑ i ∈ Finset.range q, e i ≤ E) ∨
      (∃ m < q, S + ∑ i ∈ Finset.range m, e i ≤ E ∧ 2 * (q - m) ≤ M + 2)) :
    S + tau ≤ E + 4 := by
  rcases hres with hall | ⟨m, hmq, hbank, hqm⟩
  · have hq_le : q ≤ ∑ i ∈ Finset.range q, e i := by
      calc q = ∑ _i ∈ Finset.range q, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range q, e i := Finset.sum_le_sum (fun i hi => he_pos i (Finset.mem_range.mp hi))
    omega
  · have hm_le : m ≤ ∑ i ∈ Finset.range m, e i := by
      calc m = ∑ _i ∈ Finset.range m, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range m, e i :=
            Finset.sum_le_sum (fun i hi => he_pos i (by have := Finset.mem_range.mp hi; omega))
    omega

/-! ### 3. Single-Bad `IsNoTrigBounded` Surplus Bounds (`M ≥ 4`) -/

/-- For `3 ≤ u`, `3 ≤ v`, `¬ (Even (u - 1) ∧ Even (v - 1))`, `3 * b < 2 * w`,
and `w + 2 ≤ q_u + q_v`, the only possible `(u, v)` pairs are `(3,4), (4,3), (4,4), (3,6), (6,3)`. -/
lemma noTrig_ge3_ge3_pairs {w b u v x y : ℕ}
    (hb : 3 * b < 2 * w)
    (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hE : w + 2 ≤ x + y) :
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 4) ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3) := by
  have hx' : (u + 1) * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left _ hx) (Nat.mul_div_le _ _)
  have hy' : (v + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left _ hy) (Nat.mul_div_le _ _)
  by_cases hu4 : 4 ≤ u
  · by_cases hv5 : 5 ≤ v
    · have h5x : 5 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right x (by omega : 5 ≤ u + 1)) hx'
      have h6y : 6 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y (by omega : 6 ≤ v + 1)) hy'
      omega
    · by_cases hu5 : 5 ≤ u
      · have h6x : 6 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right x (by omega : 6 ≤ u + 1)) hx'
        have h4y : 4 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y (by omega : 4 ≤ v + 1)) hy'
        by_cases hv4 : 4 ≤ v
        · have h5y : 5 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y (by omega : 5 ≤ v + 1)) hy'
          omega
        · have hv3 : v = 3 := by omega
          by_cases hu7 : 7 ≤ u
          · have h8x : 8 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right x (by omega : 8 ≤ u + 1)) hx'
            omega
          · by_cases hu6 : u = 6
            · right; right; right; right; exact ⟨hu6, hv3⟩
            · exfalso; apply hnotEE; subst hv3; have hu5' : u = 5 := by omega
              subst hu5'; exact ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩
      · have hu4' : u = 4 := by omega
        by_cases hv4 : v = 4
        · right; right; left; exact ⟨hu4', hv4⟩
        · right; left; exact ⟨hu4', by omega⟩
  · have hu3 : u = 3 := by omega
    by_cases hv7 : 7 ≤ v
    · have h4x : 4 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right x (by omega : 4 ≤ u + 1)) hx'
      have h8y : 8 * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_right y (by omega : 8 ≤ v + 1)) hy'
      omega
    · by_cases hv4 : v = 4
      · left; exact ⟨hu3, hv4⟩
      · by_cases hv6 : v = 6
        · right; right; right; left; exact ⟨hu3, hv6⟩
        · exfalso; apply hnotEE; subst hu3
          have : v = 3 ∨ v = 5 := by omega
          rcases this with rfl | rfl
          · exact ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
          · exact ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩

set_option maxHeartbeats 600000 in
/-- For `u = 2, v = M` (`4 ≤ M ≤ 22`), `3 * b < 2 * w`, `bonus ≥ 1`, `b ≥ 1 → bonus ≥ 2`,
and `bonus < x + y - 1 - w`: `witness_smart_bRB` achieves surplus `s` with `M / 2 + 1 ≤ s + bonus`! -/
lemma noTrig_singleBad_surp_u2 {w b M x y bonus bR bB : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hM4 : 4 ≤ M) (hM22 : M ≤ 22)
    (hbon1 : 1 ≤ bonus) (hbon_b : 1 ≤ b → 2 ≤ bonus)
    (hx : x ≤ (2 * w + 1 + b) / 3) (hy : y ≤ (2 * w + 1 + b) / (M + 1))
    (hE_gt : bonus < x + y - 1 - w) (hbRB : bR + bB ≤ b) :
    (M / 2 + 1 ≤ bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y ∧ (2 * w + 1 - t + (bR - t)) / 3 < x ∧
      M / 2 + 1 ≤ (w - (2 * w + 1 - t + (bR - t)) / 3 - t) + bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x ∧ (2 * w + 1 - t + (bB - t)) / (M + 1) < y ∧
      M / 2 + 1 ≤ (w - (2 * w + 1 - t + (bB - t)) / (M + 1) - t) + bonus) := by
  by_cases htriv : M / 2 + 1 ≤ bonus
  · exact Or.inl htriv
  right
  set tgt := M / 2 + 1 - bonus
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + bonus = M / 2 + 1 := by dsimp only [tgt]; omega
  have hxy : bonus + w + 2 ≤ x + y := by omega
  have hx3 : 3 * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left 3 hx) (Nat.mul_div_le _ 3)
  have hyM : (M + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left (M + 1) hy) (Nat.mul_div_le _ (M + 1))
  have hx_pos : 1 ≤ x := by
    have : 5 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
    omega
  have hy_pos : 1 ≤ y := by omega
  clear hx hy hE_gt
  by_cases hR :
      (2 * w + 1 + bR < 3 * x → tgt + (2 * w + 1 + bR) / 3 ≤ w) ∧
      (2 * w + 1 < bR + 3 * x → 3 * x ≤ 2 * w + 1 + bR → 2 * tgt + bR + 1 + 2 * x ≤ 3 * x) ∧
      (bR + 3 * x ≤ 2 * w + 1 → tgt + w + 1 + x ≤ 3 * x)
  · left
    have hres := smart_div_target (w := w) (B := bR) (d := 3) (z := x) (opp := y)
      (G_s := 0) (G_o := 0) (tgt := tgt) le_rfl (by omega) hx_pos hy_pos
      (fun h0 => by simpa using hR.1 h0)
      (fun h1 h2 => by simp only [add_zero] at h1 h2 ⊢; exact ⟨hR.2.1 h1 h2, by have := hR.2.1 h1 h2; omega⟩)
      (fun h2 => by simp only [add_zero] at h2 ⊢; exact ⟨hR.2.2 h2, by have := hR.2.2 h2; omega⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    exact ⟨t, h1, h2, h3, by omega⟩
  · right
    have hfR : (2 * w + 1 + bR < 3 * x ∧ w < tgt + (2 * w + 1 + bR) / 3) ∨
        (2 * w + 1 < bR + 3 * x ∧ 3 * x ≤ 2 * w + 1 + bR ∧ 3 * x < 2 * tgt + bR + 1 + 2 * x) ∨
        (bR + 3 * x ≤ 2 * w + 1 ∧ 3 * x < tgt + w + 1 + x) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hR
    have hqR : 3 * ((2 * w + 1 + bR) / 3) ≤ 2 * w + 1 + bR := Nat.mul_div_le _ 3
    have hqB : (M + 1) * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB := Nat.mul_div_le _ (M + 1)
    have hbuck :
        (5 * y ≤ (M + 1) * y ∧ 5 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          (b = 0 ∧ tgt ≤ 2 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ tgt ≤ 1 ∧ 2 ≤ bonus)) ∨
        (6 * y ≤ (M + 1) * y ∧ 6 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          (b = 0 ∧ tgt ≤ 2 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ tgt ≤ 1 ∧ 2 ≤ bonus)) ∨
        (7 * y ≤ (M + 1) * y ∧ 7 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          (b = 0 ∧ tgt ≤ 3 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ tgt ≤ 2 ∧ 2 ≤ bonus)) ∨
        (8 * y ≤ (M + 1) * y ∧ 8 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          (b = 0 ∧ tgt ≤ 3 ∧ 1 ≤ bonus ∨ 1 ≤ b ∧ tgt ≤ 2 ∧ 2 ≤ bonus)) ∨
        (9 * y ≤ (M + 1) * y ∧ 9 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          1 ≤ b ∧ tgt ≤ 4 ∧ 2 ≤ bonus) ∨
        (13 * y ≤ (M + 1) * y ∧ 13 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          1 ≤ b ∧ tgt ≤ 7 ∧ 2 ≤ bonus) ∨
        (18 * y ≤ (M + 1) * y ∧ 18 * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB ∧
          1 ≤ b ∧ tgt ≤ 10 ∧ 2 ≤ bonus) := by
      have hmul_q : ∀ d : ℕ, d ≤ M + 1 → d * ((2 * w + 1 + bB) / (M + 1)) ≤ 2 * w + 1 + bB :=
        fun d hd => le_trans (Nat.mul_le_mul_right _ hd) hqB
      have hb0_or : (b = 0 ∧ 1 ≤ bonus) ∨ (1 ≤ b ∧ 2 ≤ bonus) := by
        by_cases hb0 : b = 0; exact Or.inl ⟨hb0, hbon1⟩; exact Or.inr ⟨by omega, hbon_b (by omega)⟩
      by_cases hM4' : M = 4
      · left; exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 5 (by omega), by rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;> [left; right] <;> omega⟩
      by_cases hM5' : M = 5
      · right; left; exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 6 (by omega), by rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;> [left; right] <;> omega⟩
      by_cases hM6' : M = 6
      · right; right; left; exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 7 (by omega), by rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;> [left; right] <;> omega⟩
      by_cases hM7' : M = 7
      · right; right; right; left; exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 8 (by omega), by rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;> [left; right] <;> omega⟩
      have hb_pos : 1 ≤ b := by
        have h9y : 9 * y ≤ (M + 1) * y := Nat.mul_le_mul_right y (by omega)
        omega
      have hbon2 : 2 ≤ bonus := hbon_b hb_pos
      by_cases hM11 : M ≤ 11
      · right; right; right; right; left
        exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 9 (by omega), hb_pos, by omega, hbon2⟩
      by_cases hM16 : M ≤ 16
      · right; right; right; right; right; left
        exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 13 (by omega), hb_pos, by omega, hbon2⟩
      · right; right; right; right; right; right
        exact ⟨Nat.mul_le_mul_right y (by omega), hmul_q 18 (by omega), hb_pos, by omega, hbon2⟩
    have h0B : 2 * w + 1 + bB < (M + 1) * y → tgt + (2 * w + 1 + bB) / (M + 1) ≤ w := by
      intro _
      rcases hbuck with ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ |
          ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < bB + (M + 1) * y → (M + 1) * y ≤ 2 * w + 1 + bB →
        2 * tgt + bB + 1 + 2 * y ≤ (M + 1) * y := by
      intro _ _
      rcases hbuck with ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ |
          ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : bB + (M + 1) * y ≤ 2 * w + 1 → tgt + w + 1 + y ≤ (M + 1) * y := by
      intro _
      rcases hbuck with ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ | ⟨hy', hqB', hbt⟩ |
          ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩ | ⟨hy', hqB', _, _, _⟩
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hbt with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
      · rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := bB) (d := M + 1) (z := y) (opp := x)
      (G_s := 0) (G_o := 0) (tgt := tgt) (by omega) (by omega) hy_pos hx_pos
      (fun h0 => by simpa using h0B h0)
      (fun h1 h2 => by simp only [add_zero] at h1 h2 ⊢; exact ⟨h1B h1 h2, by have := h1B h1 h2; omega⟩)
      (fun h2 => by simp only [add_zero] at h2 ⊢; exact ⟨h2B h2, by have := h2B h2; omega⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    exact ⟨t, h1, h2, h3, by omega⟩

/-- For `(u, v) ∈ {(3, 4), (4, 4), (3, 6)}` (`M ∈ {5, 6, 7}`), `3 * b < 2 * w`, `bonus ≥ 1`,
`b ≥ 1 → bonus ≥ 2`, and `bonus < x + y - 1 - w`: `witness_smart_bRB` achieves surplus `s`
with `4 ≤ s + bonus`! -/
lemma noTrig_singleBad_surp_ge3 {w b u v x y bonus bR bB : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (huv : (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 4) ∨ (u = 3 ∧ v = 6))
    (hbon1 : 1 ≤ bonus) (hbon_b : 1 ≤ b → 2 ≤ bonus)
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hE_gt : bonus < x + y - 1 - w) (hbRB : bR + bB ≤ b) :
    (4 ≤ bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < y ∧ (2 * w + 1 - t + (bR - t)) / (u + 1) < x ∧
      4 ≤ (w - (2 * w + 1 - t + (bR - t)) / (u + 1) - t) + bonus) ∨
    (∃ t, t ≤ 2 * w + 1 ∧ t < x ∧ (2 * w + 1 - t + (bB - t)) / (v + 1) < y ∧
      4 ≤ (w - (2 * w + 1 - t + (bB - t)) / (v + 1) - t) + bonus) := by
  by_cases htriv : 4 ≤ bonus
  · exact Or.inl htriv
  right
  set tgt := 4 - bonus
  have ht_pos : 1 ≤ tgt := by dsimp only [tgt]; omega
  have ht_eq : tgt + bonus = 4 := by dsimp only [tgt]; omega
  have hxy : bonus + w + 2 ≤ x + y := by omega
  have hx' : (u + 1) * x ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left _ hx) (Nat.mul_div_le _ _)
  have hy' : (v + 1) * y ≤ 2 * w + 1 + b := le_trans (Nat.mul_le_mul_left _ hy) (Nat.mul_div_le _ _)
  have hx_pos : 1 ≤ x := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hy_pos : 1 ≤ y := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  clear hx hy hE_gt
  by_cases hR :
      (2 * w + 1 + bR < (u + 1) * x → tgt + (2 * w + 1 + bR) / (u + 1) ≤ w) ∧
      (2 * w + 1 < bR + (u + 1) * x → (u + 1) * x ≤ 2 * w + 1 + bR → 2 * tgt + bR + 1 + 2 * x ≤ (u + 1) * x) ∧
      (bR + (u + 1) * x ≤ 2 * w + 1 → tgt + w + 1 + x ≤ (u + 1) * x)
  · left
    have hres := smart_div_target (w := w) (B := bR) (d := u + 1) (z := x) (opp := y)
      (G_s := 0) (G_o := 0) (tgt := tgt) (by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by omega) hx_pos hy_pos
      (fun h0 => by simpa using hR.1 h0)
      (fun h1 h2 => by simp only [add_zero] at h1 h2 ⊢; exact ⟨hR.2.1 h1 h2, by have := hR.2.1 h1 h2; omega⟩)
      (fun h2 => by simp only [add_zero] at h2 ⊢; exact ⟨hR.2.2 h2, by have := hR.2.2 h2; omega⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    exact ⟨t, h1, h2, h3, by omega⟩
  · right
    have hfR : (2 * w + 1 + bR < (u + 1) * x ∧ w < tgt + (2 * w + 1 + bR) / (u + 1)) ∨
        (2 * w + 1 < bR + (u + 1) * x ∧ (u + 1) * x ≤ 2 * w + 1 + bR ∧ (u + 1) * x < 2 * tgt + bR + 1 + 2 * x) ∨
        (bR + (u + 1) * x ≤ 2 * w + 1 ∧ (u + 1) * x < tgt + w + 1 + x) := by
      by_contra hn; push Not at hn
      exact hR ⟨fun h0 => hn.1 h0, fun h1 h2 => hn.2.1 h1 h2, fun h2 => hn.2.2 h2⟩
    clear hR
    have hqR : (u + 1) * ((2 * w + 1 + bR) / (u + 1)) ≤ 2 * w + 1 + bR := Nat.mul_div_le _ (u + 1)
    have hqB : (v + 1) * ((2 * w + 1 + bB) / (v + 1)) ≤ 2 * w + 1 + bB := Nat.mul_div_le _ (v + 1)
    have hb0_or : (b = 0 ∧ 1 ≤ bonus) ∨ (1 ≤ b ∧ 2 ≤ bonus) := by
      by_cases hb0 : b = 0; exact Or.inl ⟨hb0, hbon1⟩; exact Or.inr ⟨by omega, hbon_b (by omega)⟩
    have h0B : 2 * w + 1 + bB < (v + 1) * y → tgt + (2 * w + 1 + bB) / (v + 1) ≤ w := by
      intro _
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h1B : 2 * w + 1 < bB + (v + 1) * y → (v + 1) * y ≤ 2 * w + 1 + bB →
        2 * tgt + bB + 1 + 2 * y ≤ (v + 1) * y := by
      intro _ _
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have h2B : bB + (v + 1) * y ≤ 2 * w + 1 → tgt + w + 1 + y ≤ (v + 1) * y := by
      intro _
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hb0_or with ⟨rfl, _⟩ | ⟨_, _⟩ <;>
        rcases hfR with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> linarith
    have hres := smart_div_target (w := w) (B := bB) (d := v + 1) (z := y) (opp := x)
      (G_s := 0) (G_o := 0) (tgt := tgt) (by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by omega) hy_pos hx_pos
      (fun h0 => by simpa using h0B h0)
      (fun h1 h2 => by simp only [add_zero] at h1 h2 ⊢; exact ⟨h1B h1 h2, by have := h1B h1 h2; omega⟩)
      (fun h2 => by simp only [add_zero] at h2 ⊢; exact ⟨h2B h2, by have := h2B h2; omega⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    simp only [add_zero] at h2 h3 h4
    exact ⟨t, h1, h2, h3, by omega⟩

end Erdos561
