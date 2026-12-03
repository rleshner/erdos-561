module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SizeRamsey
public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Core Definitions for Erdős Problem #561

This file defines star forests `starForest s n`, the antidiagonal maximums `ell s t n m k`,
the shifted target edge sums `targetL s t n m d`, the Ramsey arrowing relation `Arrows`,
and helper lemmas matching `FormalConjectures/ErdosProblems/561.lean` (`Erdos561.erdos_561`).
-/

namespace Erdos561

open SimpleGraph Finset

/-- `starForest s n` is the vertex-disjoint union of stars $K_{1, n_i}$ for $i \in \mathrm{Fin}\, s$.
Matches `F(s, n)` in `FormalConjectures/ErdosProblems/561.lean`. -/
def starForest (s : ℕ) (n : Fin s → ℕ) : SimpleGraph (Σ i : Fin s, Fin (n i + 1)) :=
  fromRel (fun u v ↦
    u.1 = v.1 ∧ (u.2.val = 0 ∨ v.2.val = 0))

/-- The antidiagonal maximum $\ell_k = \max\{n_i + m_j - 1 : (i+1) + (j+1) = k\}$. -/
def ell (s t : ℕ) (n : Fin s → ℕ) (m : Fin t → ℕ) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin s × Fin t)).filter
    (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
      (fun p ↦ n p.1 + m p.2 - 1)

/-- The shifted target edge count $L_d(n, m) = \sum_{k = d + 2}^{s + t} \ell_k(n, m)$.
When `d = 0`, this is the exact conjectured value of $\hat{R}(F(s, n), F(t, m))$. -/
def targetL (s t : ℕ) (n : Fin s → ℕ) (m : Fin t → ℕ) (d : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc (d + 2) (s + t), ell s t n m k

/-- `Arrows F G H` means every 2-coloring `(R, F \ R)` of `F` contains a copy of `G` in `R`
or a copy of `H` in `F \ R`. -/
def Arrows {V α β : Type*} (F : SimpleGraph V) (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∀ R : SimpleGraph V, R ≤ F → G.IsContained R ∨ H.IsContained (F \ R)

/-- `sizeRamsey` upper bound from an explicit arrowing host graph on `Fin N`. -/
lemma sizeRamsey_le_of_arrows {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {N : ℕ} (F : SimpleGraph (Fin N))
    (hF : Arrows F G H) :
    sizeRamsey G H ≤ F.edgeSet.ncard := by
  unfold sizeRamsey
  exact Nat.sInf_le ⟨N, F, rfl, hF⟩

/-- `sizeRamsey` lower bound from a universal edge-count lower bound on arrowing graphs. -/
lemma le_sizeRamsey_of_forall_arrows {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {M : ℕ}
    (hnonempty : ∃ (N : ℕ) (F : SimpleGraph (Fin N)), Arrows F G H)
    (hlb : ∀ (N : ℕ) (F : SimpleGraph (Fin N)), Arrows F G H → M ≤ F.edgeSet.ncard) :
    M ≤ sizeRamsey G H := by
  unfold sizeRamsey
  apply le_csInf
  · rcases hnonempty with ⟨N, F, hF⟩
    exact ⟨F.edgeSet.ncard, N, F, rfl, hF⟩
  · rintro m ⟨N, F, rfl, hF⟩
    exact hlb N F hF

/-! ### Basic properties of `ell` and `targetL` -/

lemma le_ell_of_add {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ} {k : ℕ}
    (i : Fin s) (j : Fin t) (hij : (i.val + 1) + (j.val + 1) = k) :
    n i + m j - 1 ≤ ell s t n m k := by
  unfold ell
  exact Finset.le_sup (f := fun p : Fin s × Fin t ↦ n p.1 + m p.2 - 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)

lemma ell_filter_nonempty {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (k : ℕ)
    (hk1 : 2 ≤ k) (hk2 : k ≤ s + t) :
    ((Finset.univ : Finset (Fin s × Fin t)).filter
      (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).Nonempty := by
  by_cases h : k - 1 ≤ t
  · refine ⟨(⟨0, by omega⟩, ⟨k - 2, by omega⟩), ?_⟩
    simp [Finset.mem_filter]
    omega
  · refine ⟨(⟨k - t - 1, by omega⟩, ⟨t - 1, by omega⟩), ?_⟩
    simp [Finset.mem_filter]
    omega

lemma ell_achieved {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {n : Fin s → ℕ} {m : Fin t → ℕ} {k : ℕ}
    (hk1 : 2 ≤ k) (hk2 : k ≤ s + t) :
    ∃ (i : Fin s) (j : Fin t), (i.val + 1) + (j.val + 1) = k ∧
      ell s t n m k = n i + m j - 1 := by
  have hne := ell_filter_nonempty hs ht k hk1 hk2
  obtain ⟨⟨i, j⟩, hmem, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun p : Fin s × Fin t ↦ n p.1 + m p.2 - 1)
  refine ⟨i, j, (Finset.mem_filter.mp hmem).2, ?_⟩
  simpa [ell] using hmax

lemma ell_ge_of_le_add {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hn : Antitone n) (hm : Antitone m)
    {k : ℕ} (hk : 2 ≤ k) (i : Fin s) (j : Fin t) (hle : k ≤ (i.val + 1) + (j.val + 1)) :
    n i + m j - 1 ≤ ell s t n m k := by
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  by_cases h : k ≤ j.val + 2
  · let i' : Fin s := ⟨0, by omega⟩
    let j' : Fin t := ⟨k - 2, by omega⟩
    have hi' : i' ≤ i := by show i'.val ≤ i.val; simp [i']
    have hj' : j' ≤ j := by show j'.val ≤ j.val; simp [j']; omega
    have h1 : n i ≤ n i' := hn hi'
    have h2 : m j ≤ m j' := hm hj'
    have hsum : (i'.val + 1) + (j'.val + 1) = k := by simp [i', j']; omega
    have hle' := le_ell_of_add (n := n) (m := m) i' j' hsum
    omega
  · let i' : Fin s := ⟨k - (j.val + 2), by omega⟩
    have hi' : i' ≤ i := by show i'.val ≤ i.val; simp [i']; omega
    have h1 : n i ≤ n i' := hn hi'
    have hsum : (i'.val + 1) + (j.val + 1) = k := by simp [i']; omega
    have hle' := le_ell_of_add (n := n) (m := m) i' j hsum
    omega

lemma ell_antitone {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hn : Antitone n) (hm : Antitone m)
    {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ s + t) :
    ell s t n m k₂ ≤ ell s t n m k₁ := by
  obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (by omega) hk₂
  rw [heq]
  exact ell_ge_of_le_add hn hm hk₁ i j (by omega)

lemma ell_pos {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ s + t) :
    1 ≤ ell s t n m k := by
  obtain ⟨i, j, _, heq⟩ := ell_achieved hs ht (n := n) (m := m) hk1 hk2
  have := hn1 i
  have := hm1 j
  omega

lemma targetL_succ {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ} {d : ℕ}
    (hd : d + 2 ≤ s + t) :
    targetL s t n m d = ell s t n m (d + 2) + targetL s t n m (d + 1) := by
  unfold targetL
  have hEq : Finset.Icc (d + 2) (s + t) = insert (d + 2) (Finset.Icc (d + 3) (s + t)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hEq, Finset.sum_insert (by simp [Finset.mem_Icc])]

lemma targetL_last {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (n : Fin s → ℕ) (m : Fin t → ℕ) :
    targetL s t n m (s + t - 2) = n ⟨s - 1, by omega⟩ + m ⟨t - 1, by omega⟩ - 1 := by
  unfold targetL
  have h1 : s + t - 2 + 2 = s + t := by omega
  rw [h1, Finset.Icc_self, Finset.sum_singleton]
  apply le_antisymm
  · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (by omega) le_rfl
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hi : i = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hj : j = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    simp only [heq, hi, hj, le_refl]
  · exact le_ell_of_add ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ (by simp; omega)

lemma targetL_le_mul {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hn : Antitone n) (hm : Antitone m) {d : ℕ} (hd : d + 2 ≤ s + t) :
    targetL s t n m d ≤ (s + t - 1 - d) * ell s t n m (d + 2) := by
  unfold targetL
  calc ∑ k ∈ Finset.Icc (d + 2) (s + t), ell s t n m k
      ≤ ∑ _k ∈ Finset.Icc (d + 2) (s + t), ell s t n m (d + 2) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact ell_antitone hs ht hn hm (by omega) hk.1 hk.2
    _ = (Finset.Icc (d + 2) (s + t)).card * ell s t n m (d + 2) := by
        simp
    _ = (s + t - 1 - d) * ell s t n m (d + 2) := by
        rw [Nat.card_Icc]
        congr 1
        omega

end Erdos561
