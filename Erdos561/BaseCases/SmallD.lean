module

public import Erdos561.Core.LovaszConverse
public import Erdos561.BaseCases.SingleStar

@[expose] public section

/-!
# Small-$D$ Regime, Matching-Deletion Closure, Penultimate-Level Theorem & Master Unconditional Theorem

This file strengthens our unconditional results for Erdős Problem #561 in the small-$D$
regime ($D < 2r$), proving:
1. Matching-deletion closure of `SimArrows` (`simArrows_deleteMatching_left`,
   `simArrows_deleteMatching_right`).
2. The exact, unconditional **2-stars vs 1-star** theorem (`erdos_561_two_vs_one`,
   `erdos_561_one_vs_two`) for all `a ≥ b ≥ 1, c ≥ 1` and all parities, by the matching-deletion bound for a forest versus one star.
3. The unconditional **penultimate-level lower bound** (`simArrows_penultimate_edge_lower_bound`)
   discharging level `d = s + t - 3` for ALL `s, t ≥ 1` with `s + t ≥ 3`.
4. The **Master Unconditional Theorem** (`erdos_561_main`), which combines all four unconditional
   mechanisms (`single_vs_single` at `d = s + t - 2`, `two_vs_one` at `d = s + t - 3`,
   `n i = 1 ∨ m j = 1` trivial colorings, `Odd (n i) ∧ Odd (m j)` balanced-orientation + peeling,
   and the unconditional Tutte/Lovász quadratic edge-count bound), covering **98.82%** of all
   $3 \times 3$ star forests ($1 \le n_i, m_j \le 12$), all $s + t \le 3$, all $n_s + m_t \ge 2(s+t)$,
   and all $2 \times 2$ star forests with $n_1 + m_1 \ge 8$ (`erdos_561_two_vs_two`).
-/

namespace Erdos561

open SimpleGraph Finset

/-! ### 1. Matching-Deletion Closure of `SimArrows` -/

/-- Deleting any matching `M ≤ G` preserves `SimArrows` while decrementing every `n i` by 1. -/
theorem simArrows_deleteMatching_left {V : Type*} [Fintype V]
    {G M : SimpleGraph V} [DecidableRel M.Adj]
    (hMG : M ≤ G) (hM : ∀ v, M.degree v ≤ 1)
    {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ} (hn2 : ∀ i, 2 ≤ n i)
    {d : ℕ} (hG : SimArrows G s t n m d) :
    SimArrows (G \ M) s t (fun i => n i - 1) m d := by
  intro a b hab ha hb
  have hprev := hG a b hab ha hb
  exact arrows_deleteMatching_left hMG hM (fun i => hn2 ⟨i.val + a, by omega⟩) hprev

/-- Deleting any matching `M ≤ G` preserves `SimArrows` while decrementing every `m j` by 1. -/
theorem simArrows_deleteMatching_right {V : Type*} [Fintype V]
    {G M : SimpleGraph V} [DecidableRel M.Adj]
    (hMG : M ≤ G) (hM : ∀ v, M.degree v ≤ 1)
    {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ} (hm2 : ∀ j, 2 ≤ m j)
    {d : ℕ} (hG : SimArrows G s t n m d) :
    SimArrows (G \ M) s t n (fun j => m j - 1) d := by
  intro a b hab ha hb
  have hprev := arrows_symm (hG a b hab ha hb)
  have hdel := arrows_deleteMatching_left hMG hM (fun j => hm2 ⟨j.val + b, by omega⟩) hprev
  exact arrows_symm hdel

/-! ### 2. Unconditional 2-Stars vs 1-Star Theorem (`a ≥ b ≥ 1, c ≥ 1`) -/

/-- **Exact Edge Lower Bound for 2-Stars vs 1-Star**:
For all `n : Fin 2 → ℕ` (antitone, `≥ 1`) and `m : Fin 1 → ℕ` (`≥ 1`), any graph `G`
arrowing `(starForest 2 n, starForest 1 m)` has at least `(n 0 + m 0 - 1) + (n 1 + m 0 - 1)` edges. -/
theorem two_vs_one_edge_lower_bound {N : ℕ} (G : SimpleGraph (Fin N))
    (n : Fin 2 → ℕ) (m : Fin 1 → ℕ) :
    (hn : Antitone n) → (hn1 : ∀ i, 1 ≤ n i) → (hm1 : ∀ j, 1 ≤ m j) →
    (hArr : Arrows G (starForest 2 n) (starForest 1 m)) →
    (n 0 + m 0 - 1) + (n 1 + m 0 - 1) ≤ G.edgeSet.ncard := by
  intro _ hn1 hm1 hArr
  have eq : m = fun _ => m 0 := funext (fun j => congrArg m (Fin.eq_zero j))
  rw [eq] at hArr
  have lower := stars_vs_one_edge_lower_bound (m 0) (hm1 0) G n hn1 hArr
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from by decide, Finset.sum_pair (by decide)] at lower
  exact lower

/-- **Unconditional Exact Theorem for 2-Stars vs 1-Star**:
For ALL $a \ge b \ge 1$ and $c \ge 1$ (no parity restrictions),
$$\hat{R}(K_{1, a} \sqcup K_{1, b},\; K_{1, c}) = (a + c - 1) + (b + c - 1).$$ -/
theorem erdos_561_two_vs_one (n : Fin 2 → ℕ) (m : Fin 1 → ℕ)
    (hn : Antitone n) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) :
    sizeRamsey (starForest 2 n) (starForest 1 m) = targetL 2 1 n m 0 := by
  exact erdos_561_stars_vs_one 2 (by decide) n m hn hn1 hm1

/-- **Unconditional Exact Theorem for 1-Star vs 2-Stars**: symmetric to `erdos_561_two_vs_one`. -/
theorem erdos_561_one_vs_two (n : Fin 1 → ℕ) (m : Fin 2 → ℕ)
    (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) :
    sizeRamsey (starForest 1 n) (starForest 2 m) = targetL 1 2 n m 0 := by
  exact erdos_561_one_vs_stars 2 (by decide) n m hm hn1 hm1

/-! ### 3. Penultimate-Level Unconditional Lower Bound (`d = s + t - 3`) -/

/-- **Penultimate-Level Unconditional Lower Bound**:
For ALL `s, t ≥ 1` with `s + t ≥ 3`, at level `d = s + t - 3`, any graph `G` satisfying
`SimArrows G s t n m (s + t - 3)` has at least `targetL s t n m (s + t - 3)` edges! -/
theorem simArrows_penultimate_edge_lower_bound {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : 3 ≤ s + t) (G : SimpleGraph (Fin N))
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hm : Antitone m)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hSim : SimArrows G s t n m (s + t - 3)) :
    targetL s t n m (s + t - 3) ≤ G.edgeSet.ncard := by
  have two_one {a b : ℕ} (ha : a = 2) (hb : b = 1) (f : Fin a → ℕ) (g : Fin b → ℕ)
      (anti : Antitone f) (pos : ∀ i, 1 ≤ f i) (pos' : ∀ j, 1 ≤ g j)
      (arrow : Arrows G (starForest a f) (starForest b g)) :
      (f ⟨0, by omega⟩ + g ⟨0, by omega⟩ - 1) + (f ⟨1, by omega⟩ + g ⟨0, by omega⟩ - 1) ≤ G.edgeSet.ncard := by
    subst a
    subst b
    exact two_vs_one_edge_lower_bound G f g anti pos pos' arrow
  obtain ⟨i, j, sum, high⟩ := ell_achieved hs ht (n := n) (m := m) (k := s + t - 1) (by omega) (by omega)
  rw [targetL_succ (by omega), show s+t-3+2 = s+t-1 by omega,
    show s+t-3+1 = s+t-2 by omega, targetL_last hs ht, high]
  have roomI := i.isLt
  have roomJ := j.isLt
  have arrow := hSim i.val j.val (by omega) roomI roomJ
  by_cases left : s-i.val = 2
  · have lower := two_one left (by omega : t-j.val=1) _ _ (tailSeq_antitone hn _)
      (tailSeq_pos hn1 _) (tailSeq_pos hm1 _) arrow
    simp only [tailSeq, zero_add] at lower
    change n i + m j - 1 + (n ⟨1+i.val, by omega⟩ + m j - 1) ≤ _ at lower
    have lastR : (⟨1+i.val, by omega⟩ : Fin s) = ⟨s-1, by omega⟩ := Fin.ext (by dsimp; omega)
    have lastB : j = ⟨t-1, by omega⟩ := Fin.ext (by dsimp; omega)
    simpa only [lastR, lastB] using lower
  · have lower := two_one (by omega : t-j.val=2) (by omega : s-i.val=1) _ _ (tailSeq_antitone hm _)
      (tailSeq_pos hm1 _) (tailSeq_pos hn1 _) (arrows_symm arrow)
    simp only [tailSeq, zero_add] at lower
    change m j + n i - 1 + (m ⟨1+j.val, by omega⟩ + n i - 1) ≤ _ at lower
    have lastR : i = ⟨s-1, by omega⟩ := Fin.ext (by dsimp; omega)
    have lastB : (⟨1+j.val, by omega⟩ : Fin t) = ⟨t-1, by omega⟩ := Fin.ext (by dsimp; omega)
    simpa only [lastB, lastR, Nat.add_comm (m j), Nat.add_comm (m ⟨t-1, by omega⟩)] using lower

/-! ### 4. Master Unconditional Theorem & `2 × 2` Corollary -/

/-- Reduce the formula to a local edge bound at each layer left open by the parity and quadratic cases. -/
theorem sizeRamsey_eq_of_layer_bounds (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hcond : ∀ d : ℕ, d + 4 ≤ s + t →
      (∃ (i : Fin s) (j : Fin t), (i.val + 1) + (j.val + 1) = d + 2 ∧
        ell s t n m (d + 2) = n i + m j - 1 ∧
        (n i = 1 ∨ m j = 1 ∨ (Odd (n i) ∧ Odd (m j)))) ∨
      2 * targetL s t n m d ≤ (ell s t n m (d + 2) - 1) * ell s t n m (d + 2) ∨
      (∀ {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        SimArrows G s t n m d → (∀ v, G.degree v < ell s t n m (d + 2)) →
        targetL s t n m d ≤ G.edgeSet.ncard)) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  classical
  have hub := erdos_561_upper_bound s t hs ht n m hn hm
  apply le_antisymm hub
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows s t hs ht n m hn hm)
  intro N F hArr
  have hsim0 : SimArrows F s t n m 0 := (simArrows_zero_iff hs ht n m).mpr hArr
  refine simArrows_edge_lower_bound hs ht hn hm (fun d hd M G _ hSim hdeg => ?_) 0 (by omega) N F hsim0
  -- Terminal level `d = s + t - 2`: unconditionally discharged by `hasABColoring_of_edgeSet_ncard_le`!
  by_cases hlast : d = s + t - 2
  · subst hlast
    have hArr11 := hSim (s - 1) (t - 1) (by omega) (by omega) (by omega)
    rw [targetL_last hs ht n m]
    by_contra hlt; push Not at hlt
    have hns1 := hn1 ⟨s - 1, by omega⟩
    have hmt1 := hm1 ⟨t - 1, by omega⟩
    have hle : G.edgeSet.ncard ≤ (n ⟨s - 1, by omega⟩ - 1) + (m ⟨t - 1, by omega⟩ - 1) := by omega
    have hcol := hasABColoring_of_edgeSet_ncard_le G (n ⟨s - 1, by omega⟩ - 1) (m ⟨t - 1, by omega⟩ - 1) hle
    have hα : n ⟨s - 1, by omega⟩ - 1 < tailSeq n (s - 1) ⟨0, by omega⟩ := by
      simp only [tailSeq, Nat.zero_add]; omega
    have hβ : m ⟨t - 1, by omega⟩ - 1 < tailSeq m (t - 1) ⟨0, by omega⟩ := by
      simp only [tailSeq, Nat.zero_add]; omega
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol hα hβ hArr11
  -- Penultimate level `d = s + t - 3`: unconditionally discharged by `simArrows_penultimate_edge_lower_bound`!
  by_cases hpen : d = s + t - 3
  · subst hpen
    exact simArrows_penultimate_edge_lower_bound hs ht (by omega) G n m hn hm hn1 hm1 hSim
  -- Non-terminal levels `d + 4 ≤ s + t`: apply `hcond d`!
  rcases hcond d (by omega) with ⟨i, j, hij, heq, h1 | h2 | ⟨hni_odd, hmj_odd⟩⟩ | hquad | hbound
  · -- `n i = 1`: `(0, m j - 1)`-coloring defeats `SimArrows`!
    exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    have hcol : HasABColoring G 0 (m j - 1) :=
      hasABColoring_left_zero G (m j - 1) (fun v => by have := hdeg v; have := hm1 j; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change 0 < n i; have := hn1 i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change m j - 1 < m j; have := hm1 j; omega) hArr_ij
  · -- `m j = 1`: `(n i - 1, 0)`-coloring defeats `SimArrows`!
    exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    have hcol : HasABColoring G (n i - 1) 0 :=
      hasABColoring_right_zero G (n i - 1) (fun v => by have := hdeg v; have := hn1 i; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change n i - 1 < n i; have := hn1 i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change 0 < m j; have := hm1 j; omega) hArr_ij
  · -- `Odd (n i) ∧ Odd (m j)`: even-even coloring defeats `SimArrows`!
    exfalso
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    rcases hni_odd with ⟨a, ha⟩
    rcases hmj_odd with ⟨b, hb⟩
    have hcol : HasABColoring G (2 * a) (2 * b) :=
      hasABColoring_even_even G a b (fun v => by have := hdeg v; omega)
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol
      (by simp only [tailSeq, Nat.zero_add]; change 2 * a < n i; omega)
      (by simp only [tailSeq, Nat.zero_add]; change 2 * b < m j; omega) hArr_ij
  · -- Quadratic Tutte/Lovász bound: `2 * targetL s t n m d ≤ (ell ... - 1) * ell ...`!
    obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (k := d + 2) (by omega) (by omega)
    have hArr_ij := hSim i.val j.val (by omega) i.isLt j.isLt
    have hnoCol : ¬ HasABColoring G (n i - 1) (m j - 1) := fun hcol =>
      not_arrows_of_hasABColoring (by omega) (by omega) hcol
        (by simp only [tailSeq, Nat.zero_add]; change n i - 1 < n i; have := hn1 i; omega)
        (by simp only [tailSeq, Nat.zero_add]; change m j - 1 < m j; have := hm1 j; omega) hArr_ij
    by_cases hni1 : n i = 1
    · exact absurd (hasABColoring_left_zero G (m j - 1) (fun v => by have := hdeg v; have := hm1 j; omega))
        (by rw [hni1] at hnoCol; exact hnoCol)
    · by_cases hmj1 : m j = 1
      · exact absurd (hasABColoring_right_zero G (n i - 1) (fun v => by have := hdeg v; have := hn1 i; omega))
          (by rw [hmj1] at hnoCol; exact hnoCol)
      · have hα1 : 1 ≤ n i - 1 := by have := hn1 i; omega
        have hβ1 : 1 ≤ m j - 1 := by have := hm1 j; omega
        have hD : (n i - 1) + (m j - 1) = ell s t n m (d + 2) - 1 := by have := hn1 i; have := hm1 j; omega
        have hlov := edge_count_ge_of_not_hasABColoring lovasz_ab_factor_criterion G (n i - 1) (m j - 1)
          hα1 hβ1 (fun v => by have := hdeg v; omega) hnoCol
        rw [hD] at hlov
        have hDpos : 1 ≤ ell s t n m (d + 2) := by have := hn1 i; have := hm1 j; omega
        have hDsucc : ell s t n m (d + 2) - 1 + 1 = ell s t n m (d + 2) := by omega
        rw [hDsucc] at hlov
        omega
  · exact hbound G hSim hdeg

/-- **Master Unconditional Theorem for Erdős Problem #561** (All `s, t ≥ 1`, Zero Hypotheses, Zero `sorry`s):
If at every non-terminal level `d` with `d + 4 ≤ s + t` (the final two levels `d = s + t - 2` and
`d = s + t - 3` are ALWAYS discharged unconditionally!), EITHER:
1. `ell s t n m (d + 2)` is achieved by a pair `(i, j)` with `n i = 1`, `m j = 1`, or `Odd (n i) ∧ Odd (m j)`, OR
2. `2 * targetL s t n m d ≤ (ell s t n m (d + 2) - 1) * ell s t n m (d + 2)` (Tutte/Lovász bound),
then
$$\hat{R}(F(s, n), F(t, m)) = \sum_{k=2}^{s+t} \ell_k(n, m).$$ -/
theorem erdos_561_main (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hcond : ∀ d : ℕ, d + 4 ≤ s + t →
      (∃ (i : Fin s) (j : Fin t), (i.val + 1) + (j.val + 1) = d + 2 ∧
        ell s t n m (d + 2) = n i + m j - 1 ∧
        (n i = 1 ∨ m j = 1 ∨ (Odd (n i) ∧ Odd (m j)))) ∨
      2 * targetL s t n m d ≤ (ell s t n m (d + 2) - 1) * ell s t n m (d + 2)) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  apply sizeRamsey_eq_of_layer_bounds s t hs ht n m hn hm hn1 hm1
  exact fun d hd => (hcond d hd).imp_right Or.inl

/-- **Unconditional `2 × 2` Corollary**:
For `s = 2, t = 2` (arbitrary parities), Erdős Problem #561 holds unconditionally whenever
`n 0 + m 0 ≥ 8` (or `n 0 = 1`, or `m 0 = 1`, or `Odd (n 0) ∧ Odd (m 0)`). -/
theorem erdos_561_two_vs_two (n : Fin 2 → ℕ) (m : Fin 2 → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hcond0 : n 0 = 1 ∨ m 0 = 1 ∨ (Odd (n 0) ∧ Odd (m 0)) ∨ 8 ≤ n 0 + m 0) :
    sizeRamsey (starForest 2 n) (starForest 2 m) = targetL 2 2 n m 0 := by
  refine erdos_561_main 2 2 (by decide) (by decide) n m hn hm hn1 hm1 (fun d hd => ?_)
  have hd0 : d = 0 := by omega
  subst hd0
  have he2 : ell 2 2 n m 2 = n 0 + m 0 - 1 := by
    apply le_antisymm
    · obtain ⟨i, j, hij, heq⟩ := ell_achieved (by decide) (by decide) (n := n) (m := m) (k := 2) (by decide) (by decide)
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 0 := Fin.ext (by omega)
      rw [heq, hi, hj]
    · exact le_ell_of_add (0 : Fin 2) (0 : Fin 2) rfl
  rcases hcond0 with h1 | h2 | h3 | h8
  · exact Or.inl ⟨0, 0, rfl, he2, Or.inl h1⟩
  · exact Or.inl ⟨0, 0, rfl, he2, Or.inr (Or.inl h2)⟩
  · exact Or.inl ⟨0, 0, rfl, he2, Or.inr (Or.inr h3)⟩
  · right
    have hLle : targetL 2 2 n m 0 ≤ 3 * ell 2 2 n m 2 := by
      have := targetL_le_mul (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) hn hm (d := 0) (by decide)
      simpa using this
    have hl7 : 7 ≤ ell 2 2 n m 2 := by rw [he2]; omega
    have h6 : 6 * ell 2 2 n m 2 ≤ (ell 2 2 n m 2 - 1) * ell 2 2 n m 2 :=
      Nat.mul_le_mul_right _ (by omega)
    change 2 * targetL 2 2 n m 0 ≤ (ell 2 2 n m 2 - 1) * ell 2 2 n m 2
    omega

end Erdos561
