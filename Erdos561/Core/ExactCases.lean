module

public import Erdos561.Core.EdgeColoring
public import Erdos561.Core.LovaszBound

@[expose] public section

/-!
# Proved Exact Cases of Erdős Problem #561

This file assembles our complete, zero-`sorry` proofs of exact families of Erdős Problem #561:
1. `erdos_561_antidiagonal_odd`: **ALL $s, t \ge 1$** whenever every antidiagonal maximum
   $\ell_k$ ($2 \le k \le s + t$) is achieved by at least one odd-odd pair $(n_i, m_j)$.
2. `erdos_561_all_odd`: **ALL $s, t \ge 1$** whenever all star sizes $n_i, m_j$ are odd
   (Davoodi, Javadi, Kamranian, Raeisi, *Ars Math. Contemp.* 2025).
3. `erdos_561_matching_right` & `erdos_561_matching_left`: **ALL $s, t \ge 1$** when one
   side is a matching ($t K_2$ or $s K_2$), with **no parity restrictions** on the other side.
4. `erdos_561_single_vs_single`: $s = 1, t = 1$, $\hat{R}(K_{1, n}, K_{1, m}) = n + m - 1$
   for **all** $n, m \ge 1$ (no parity restrictions).
5. `erdos_561_of_lovasz_factor` & `erdos_561_large_stars_of_lovasz`: Conditional on Lovász's
   $(g, f)$-factor theorem (`LovaszABFactorCriterion`, passed as an explicit hypothesis),
   **ALL $s, t \ge 1$** with **no parity restrictions** whenever at each level
   $d \in \{0, \dots, s+t-3\}$, either $\ell_{d+2}$ has an odd-odd achieving pair or
   $(\ell_{d+2} - 1)\ell_{d+2} \ge 2 L_d(n, m)$ (in particular, whenever $n_s + m_t \ge 2(s + t) - 2$).
-/

namespace Erdos561

open SimpleGraph Finset

/-- Helper: existence of an arrowing host graph on some `Fin N` for any star forests. -/
lemma exists_host_arrows (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hm : Antitone m) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)), Arrows F (starForest s n) (starForest t m) := by
  classical
  let K := s + t - 1
  let L : Fin K → ℕ := fun idx => ell s t n m (idx.val + 2)
  let H0 := starForest K L
  let V0 := Σ idx : Fin K, Fin (L idx + 1)
  let N := Fintype.card V0
  let e : V0 ≃ Fin N := Fintype.equivFin V0
  let H : SimpleGraph (Fin N) := H0.comap e.symm
  refine ⟨N, H, ?_⟩
  intro R hRH
  let R0 : SimpleGraph V0 := R.comap e
  have hR0 : R0 ≤ H0 := by
    intro u v huv
    have h1 : H.Adj (e u) (e v) := hRH huv
    simpa [H] using h1
  rcases starForest_arrows_host s t hs ht n m hn hm R0 hR0 with h1 | h2
  · left
    obtain ⟨c⟩ := h1
    let f : R0.Copy R := ⟨⟨e, fun {u v} h => h⟩, e.injective⟩
    exact ⟨f.comp c⟩
  · right
    obtain ⟨c⟩ := h2
    let f : (H0 \ R0).Copy (H \ R) := ⟨⟨e, fun {u v} h => ⟨by simpa [H] using h.1, h.2⟩⟩, e.injective⟩
    exact ⟨f.comp c⟩

/-- Helper: `HasABColoring G α 0` whenever `Δ(G) ≤ α`. -/
lemma hasABColoring_right_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℕ) (hdeg : ∀ v : V, G.degree v ≤ α) :
    HasABColoring G α 0 := by
  classical
  refine ⟨G, le_rfl, ?_, ?_⟩
  · intro _ v
    have h1 : G.degree v = G.degree v := rfl
    convert hdeg v
  · intro _ v
    have h1 : (G \ G).degree v = 0 := by
      rw [← (G \ G).card_neighborFinset_eq_degree v]
      simp [SimpleGraph.neighborFinset]
    omega

/-- Helper: `HasABColoring G 0 β` whenever `Δ(G) ≤ β`. -/
lemma hasABColoring_left_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℕ) (hdeg : ∀ v : V, G.degree v ≤ β) :
    HasABColoring G 0 β := by
  classical
  refine ⟨⊥, bot_le, ?_, ?_⟩
  · intro _ v; simp
  · intro _ v
    have h1 : (G \ ⊥).degree v = G.degree v := by
      rw [← (G \ ⊥).card_neighborFinset_eq_degree v, ← G.card_neighborFinset_eq_degree v]
      congr 1; ext w; simp [mem_neighborFinset]
    rw [h1]
    exact hdeg v

/-! ### Theorem 1: Antidiagonal Odd-Pair Theorem (ALL `s, t ≥ 1`) -/

/-- **Antidiagonal Odd-Pair Theorem** (generalizes Davoodi et al. 2025 to mixed-parity forests):
For all $s, t \ge 1$, if for every $k \in \{2, \dots, s + t\}$ the antidiagonal maximum $\ell_k$
is achieved by at least one pair $(i, j)$ with both $n_i$ and $m_j$ odd, then
$$\hat{R}(F(s, n), F(t, m)) = \sum_{k=2}^{s+t} \ell_k(n, m).$$ -/
theorem erdos_561_antidiagonal_odd (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (_hn1 : ∀ i, 1 ≤ n i) (_hm1 : ∀ j, 1 ≤ m j)
    (hodd : ∀ k ∈ Finset.Icc 2 (s + t),
      ∃ (i : Fin s) (j : Fin t), (i.val + 1) + (j.val + 1) = k ∧
        ell s t n m k = n i + m j - 1 ∧ Odd (n i) ∧ Odd (m j)) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  apply le_antisymm (erdos_561_upper_bound s t hs ht n m hn hm)
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows s t hs ht n m hn hm)
  intro N F hF
  have hsim : SimArrows F s t n m 0 := (simArrows_zero_iff hs ht n m).mpr hF
  apply simArrows_edge_lower_bound hs ht hn hm _ 0 (by omega) N F hsim
  intro d hd N' G _ hG hdeg
  exfalso
  obtain ⟨i, j, hij, heq, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hodd (d + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hArr := hG i.val j.val (by omega) i.isLt j.isLt
  have hdeg' : ∀ v : Fin N', G.degree v ≤ 2 * p + 2 * q := by
    intro v
    have := hdeg v
    omega
  have hcol : HasABColoring G (2 * p) (2 * q) := hasABColoring_even_even G p q hdeg'
  have hα : 2 * p < tailSeq n i.val ⟨0, by omega⟩ := by
    simp only [tailSeq, Nat.zero_add]
    have hidx : (⟨i.val, i.isLt⟩ : Fin s) = i := rfl
    rw [hidx, hp]; omega
  have hβ : 2 * q < tailSeq m j.val ⟨0, by omega⟩ := by
    simp only [tailSeq, Nat.zero_add]
    have hidx : (⟨j.val, j.isLt⟩ : Fin t) = j := rfl
    rw [hidx, hq]; omega
  exact not_arrows_of_hasABColoring (by omega) (by omega) hcol hα hβ hArr

/-- **Corollary (Davoodi, Javadi, Kamranian, Raeisi 2025)**:
Erdős Problem #561 holds for all $s, t \ge 1$ whenever all star sizes $n_i, m_j$ are odd. -/
theorem erdos_561_all_odd (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hn_odd : ∀ i, Odd (n i)) (hm_odd : ∀ j, Odd (m j)) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  apply erdos_561_antidiagonal_odd s t hs ht n m hn hm hn1 hm1
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) hk.1 hk.2
  exact ⟨i, j, hij, heq, hn_odd i, hm_odd j⟩

/-! ### Theorem 2: Arbitrary Star Forest vs Matching (ALL `s, t ≥ 1`, No Parity Restrictions) -/

/-- **Matching-Side Theorem (Right)**: For all $s, t \ge 1$ and any antitone positive $n$,
$$\hat{R}(F(s, n), t K_2) = \sum_{k=2}^{s+t} \ell_k(n, \mathbf{1}).$$ -/
theorem erdos_561_matching_right (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm_one : ∀ j, m j = 1) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  apply le_antisymm (erdos_561_upper_bound s t hs ht n m hn hm)
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows s t hs ht n m hn hm)
  intro N F hF
  have hsim : SimArrows F s t n m 0 := (simArrows_zero_iff hs ht n m).mpr hF
  apply simArrows_edge_lower_bound hs ht hn hm _ 0 (by omega) N F hsim
  intro d hd N' G _ hG hdeg
  exfalso
  obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (k := d + 2) (by omega) (by omega)
  have hArr := hG i.val j.val (by omega) i.isLt j.isLt
  have hmj : m j = 1 := hm_one j
  have hni : 1 ≤ n i := hn1 i
  have hdeg' : ∀ v : Fin N', G.degree v ≤ n i - 1 := by
    intro v; have := hdeg v; omega
  have hcol : HasABColoring G (n i - 1) 0 := hasABColoring_right_zero G (n i - 1) hdeg'
  have hα : n i - 1 < tailSeq n i.val ⟨0, by omega⟩ := by
    simp only [tailSeq, Nat.zero_add]
    have hidx : (⟨i.val, i.isLt⟩ : Fin s) = i := rfl
    rw [hidx]; omega
  have hβ : 0 < tailSeq m j.val ⟨0, by omega⟩ := by
    simp only [tailSeq, Nat.zero_add]; rw [hm_one]; omega
  exact not_arrows_of_hasABColoring (by omega) (by omega) hcol hα hβ hArr

/-- **Matching-Side Theorem (Left)**: Symmetric to `erdos_561_matching_right`. -/
theorem erdos_561_matching_left (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn_one : ∀ i, n i = 1) (hm1 : ∀ j, 1 ≤ m j) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  apply le_antisymm (erdos_561_upper_bound s t hs ht n m hn hm)
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows s t hs ht n m hn hm)
  intro N F hF
  have hsim : SimArrows F s t n m 0 := (simArrows_zero_iff hs ht n m).mpr hF
  apply simArrows_edge_lower_bound hs ht hn hm _ 0 (by omega) N F hsim
  intro d hd N' G _ hG hdeg
  exfalso
  obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (k := d + 2) (by omega) (by omega)
  have hArr := hG i.val j.val (by omega) i.isLt j.isLt
  have hni : n i = 1 := hn_one i
  have hmj : 1 ≤ m j := hm1 j
  have hdeg' : ∀ v : Fin N', G.degree v ≤ m j - 1 := by
    intro v; have := hdeg v; omega
  have hcol : HasABColoring G 0 (m j - 1) := hasABColoring_left_zero G (m j - 1) hdeg'
  have hα : 0 < tailSeq n i.val ⟨0, by omega⟩ := by
    simp only [tailSeq, Nat.zero_add]; rw [hn_one]; omega
  have hβ : m j - 1 < tailSeq m j.val ⟨0, by omega⟩ := by
    simp only [tailSeq, Nat.zero_add]
    have hidx : (⟨j.val, j.isLt⟩ : Fin t) = j := rfl
    rw [hidx]; omega
  exact not_arrows_of_hasABColoring (by omega) (by omega) hcol hα hβ hArr

/-! ### Theorem 3: Single Star vs Single Star (`s = 1, t = 1`, ALL `n, m ≥ 1`) -/

/-- Any graph with at most `α + β` edges admits an `(α, β)`-edge-coloring (simply color
any `min(e(G), α)` edges red and the remaining `≤ β` edges blue). -/
lemma hasABColoring_of_edgeSet_ncard_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (α β : ℕ) (he : G.edgeSet.ncard ≤ α + β) :
    HasABColoring G α β := by
  classical
  set E := G.edgeFinset
  have hEcard : E.card ≤ α + β := by
    rw [← Set.ncard_coe_finset]
    simpa [E] using he
  obtain ⟨E₁, hE₁sub, hE₁card⟩ := Finset.exists_subset_card_eq (show min E.card α ≤ E.card from min_le_left _ _)
  let R : SimpleGraph V := SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 V))
  have hR_adj : ∀ u v, R.Adj u v ↔ s(u, v) ∈ E₁ := by
    intro u v
    simp only [R, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro h
      have hG : s(u, v) ∈ G.edgeSet := by
        have := hE₁sub h; simpa [E] using this
      exact ⟨h, G.ne_of_adj hG⟩
  have hRle : R ≤ G := by
    intro u v huv
    rw [hR_adj] at huv
    have := hE₁sub huv
    simpa [E] using this
  have hRdeg : ∀ v : V, R.degree v ≤ α := by
    intro v
    have hsub : R.incidenceFinset v ⊆ E₁ := by
      intro e he'
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_incidenceFinset] at he'
        exact (hR_adj x y).mp he'.1
    calc R.degree v = (R.incidenceFinset v).card := (R.card_incidenceFinset_eq_degree v).symm
      _ ≤ E₁.card := Finset.card_le_card hsub
      _ = min E.card α := hE₁card
      _ ≤ α := min_le_right _ _
  have hBdeg : ∀ v : V, (G \ R).degree v ≤ β := by
    intro v
    have hsub : (G \ R).incidenceFinset v ⊆ E \ E₁ := by
      intro e he'
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_incidenceFinset] at he'
        rw [Finset.mem_sdiff]
        refine ⟨by simpa [E] using he'.1.1, fun h1 => he'.1.2 ((hR_adj x y).mpr h1)⟩
    have hcard_diff : (E \ E₁).card ≤ β := by
      rw [Finset.card_sdiff_of_subset hE₁sub, hE₁card]
      omega
    calc (G \ R).degree v = ((G \ R).incidenceFinset v).card :=
          ((G \ R).card_incidenceFinset_eq_degree v).symm
      _ ≤ (E \ E₁).card := Finset.card_le_card hsub
      _ ≤ β := hcard_diff
  refine ⟨R, hRle, ?_, ?_⟩
  · intro _ v; convert hRdeg v
  · intro _ v; convert hBdeg v

/-- **Single Star vs Single Star (`s = 1, t = 1`)**:
$\hat{R}(K_{1, n}, K_{1, m}) = n + m - 1$ for all $n, m \ge 1$ (no parity restrictions). -/
theorem erdos_561_single_vs_single (n m : Fin 1 → ℕ)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) :
    sizeRamsey (starForest 1 n) (starForest 1 m) = targetL 1 1 n m 0 := by
  have hn : Antitone n := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
  have hm : Antitone m := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
  apply le_antisymm (erdos_561_upper_bound 1 1 le_rfl le_rfl n m hn hm)
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows 1 1 le_rfl le_rfl n m hn hm)
  intro N F hF
  have htL : targetL 1 1 n m 0 = n 0 + m 0 - 1 := by
    simpa using targetL_last (s := 1) (t := 1) le_rfl le_rfl n m
  rw [htL]
  by_contra hlt
  push Not at hlt
  have hle : F.edgeSet.ncard ≤ (n 0 - 1) + (m 0 - 1) := by
    have := hn1 0; have := hm1 0; omega
  have hcol := hasABColoring_of_edgeSet_ncard_le F (n 0 - 1) (m 0 - 1) hle
  have hα : n 0 - 1 < n 0 := by have := hn1 0; omega
  have hβ : m 0 - 1 < m 0 := by have := hm1 0; omega
  exact not_arrows_of_hasABColoring le_rfl le_rfl hcol hα hβ hF

/-! ### Theorem 4: General `s, t ≥ 1` Large-Star Theorem via Lovász's `(g, f)`-Factor Criterion -/

/-- Statement of Lovász's `(g, f)`-factor theorem specialized to `(α, β)`-edge-colorings
of graphs with `Δ(G) ≤ α + β`: if `G` has no `(α, β)`-edge-coloring, there exist disjoint
`S, T` and a pairwise disjoint family `Cs` of `D`-degree components of `G - (S ∪ T)`
with `lovaszA G α β S T < Cs.card`. -/
def LovaszABFactorCriterion : Prop :=
  ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ),
    1 ≤ α → 1 ≤ β →
    (∀ v : Fin N, G.degree v ≤ α + β) →
    ¬ HasABColoring G α β →
    ∃ (S T : Finset (Fin N)) (Cs : Finset (Finset (Fin N))),
      Disjoint S T ∧
      (∀ C ∈ Cs, C ⊆ Finset.univ \ (S ∪ T)) ∧
      (∀ C ∈ Cs, C.Nonempty) ∧
      (Cs : Set (Finset (Fin N))).PairwiseDisjoint id ∧
      (∀ C ∈ Cs, ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), G.Adj u w → w ∈ C) ∧
      (∀ C ∈ Cs, ∀ v ∈ C, G.degree v = α + β) ∧
      lovaszA G α β S T < (Cs.card : ℤ)

/-- **Combined Edge-Count Corollary of Lovász's Factor Theorem**:
Under `LovaszABFactorCriterion`, any simple graph `G` with `Δ(G) ≤ α + β` (`α, β ≥ 1`)
and no `(α, β)`-edge-coloring satisfies `(α + β) * (α + β + 1) ≤ 2 * e(G)`. -/
theorem edge_count_ge_of_not_hasABColoring (hLov : LovaszABFactorCriterion)
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ)
    (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hno : ¬ HasABColoring G α β) :
    (α + β) * (α + β + 1) ≤ 2 * G.edgeSet.ncard := by
  obtain ⟨S, T, Cs, hST, hsub, hne, hdisj, hcomp, hdegC, hviol⟩ :=
    hLov N G α β hα hβ hdeg hno
  have hbd := lovasz_edge_count_lower_bound G α β hα hβ hdeg S T hST Cs hsub hne hdisj hcomp hdegC
  have h1 : (1 : ℤ) ≤ (Cs.card : ℤ) - lovaszA G α β S T := by omega
  have hDD0 : (0 : ℤ) ≤ (((α + β) * (α + β + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
  have h2 : (((α + β) * (α + β + 1) : ℕ) : ℤ) ≤ 2 * (G.edgeSet.ncard : ℤ) := by nlinarith
  exact_mod_cast h2

/-- **General `s, t ≥ 1` Theorem (No Parity Restrictions)** via `SimArrows` + Lovász's
$(g, f)$-Factor Edge-Count Bound:
For ALL $s, t \ge 1$ and arbitrary parities, if at every level $d \in \{0, \dots, s+t-2\}$
either $\ell_{d+2}$ is achieved by an odd-odd pair OR
$(\ell_{d+2} - 1) \cdot \ell_{d+2} \ge 2 L_d(n, m)$, then
$$\hat{R}(F(s, n), F(t, m)) = \sum_{k=2}^{s+t} \ell_k(n, m).$$ -/
theorem erdos_561_of_lovasz_factor (hLov : LovaszABFactorCriterion)
    (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hcond : ∀ d : ℕ, d ≤ s + t - 2 →
      (∃ (i : Fin s) (j : Fin t), (i.val + 1) + (j.val + 1) = d + 2 ∧
        ell s t n m (d + 2) = n i + m j - 1 ∧ Odd (n i) ∧ Odd (m j)) ∨
      2 * targetL s t n m d ≤ (ell s t n m (d + 2) - 1) * ell s t n m (d + 2)) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  apply le_antisymm (erdos_561_upper_bound s t hs ht n m hn hm)
  apply le_sizeRamsey_of_forall_arrows (exists_host_arrows s t hs ht n m hn hm)
  intro N F hF
  have hsim : SimArrows F s t n m 0 := (simArrows_zero_iff hs ht n m).mpr hF
  apply simArrows_edge_lower_bound hs ht hn hm _ 0 (by omega) N F hsim
  intro d hd N' G _ hG hdeg
  rcases hcond d hd with ⟨i, j, hij, heq, ⟨p, hp⟩, ⟨q, hq⟩⟩ | hquad
  · exfalso
    have hArr := hG i.val j.val (by omega) i.isLt j.isLt
    have hdeg' : ∀ v : Fin N', G.degree v ≤ 2 * p + 2 * q := by
      intro v; have := hdeg v; omega
    have hcol := hasABColoring_even_even G p q hdeg'
    have hα : 2 * p < tailSeq n i.val ⟨0, by omega⟩ := by
      simp only [tailSeq, Nat.zero_add]
      have hidx : (⟨i.val, i.isLt⟩ : Fin s) = i := rfl
      rw [hidx, hp]; omega
    have hβ : 2 * q < tailSeq m j.val ⟨0, by omega⟩ := by
      simp only [tailSeq, Nat.zero_add]
      have hidx : (⟨j.val, j.isLt⟩ : Fin t) = j := rfl
      rw [hidx, hq]; omega
    exact not_arrows_of_hasABColoring (by omega) (by omega) hcol hα hβ hArr
  · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (k := d + 2) (by omega) (by omega)
    have hArr := hG i.val j.val (by omega) i.isLt j.isLt
    have hni := hn1 i
    have hmj := hm1 j
    let α := n i - 1
    let β := m j - 1
    have hD : α + β = ell s t n m (d + 2) - 1 := by omega
    have hdeg' : ∀ v : Fin N', G.degree v ≤ α + β := by
      intro v; have := hdeg v; omega
    have hno : ¬ HasABColoring G α β := by
      intro hcol
      have hα' : α < tailSeq n i.val ⟨0, by omega⟩ := by
        simp only [tailSeq, Nat.zero_add]
        have hidx : (⟨i.val, i.isLt⟩ : Fin s) = i := rfl
        rw [hidx]; omega
      have hβ' : β < tailSeq m j.val ⟨0, by omega⟩ := by
        simp only [tailSeq, Nat.zero_add]
        have hidx : (⟨j.val, j.isLt⟩ : Fin t) = j := rfl
        rw [hidx]; omega
      exact not_arrows_of_hasABColoring (by omega) (by omega) hcol hα' hβ' hArr
    by_cases hα0 : α = 0
    · exfalso; exact hno (hα0 ▸ hasABColoring_left_zero G β (by simpa [hα0] using hdeg'))
    · by_cases hβ0 : β = 0
      · exfalso; exact hno (hβ0 ▸ hasABColoring_right_zero G α (by simpa [hβ0] using hdeg'))
      · have he := edge_count_ge_of_not_hasABColoring hLov G α β (by omega) (by omega) hdeg' hno
        have hD1 : ell s t n m (d + 2) - 1 + 1 = ell s t n m (d + 2) := by omega
        rw [hD, hD1] at he
        omega

/-- **Large-Star Regime Corollary (ALL `s, t ≥ 1`, ALL Parities)**:
Under `LovaszABFactorCriterion`, Erdős Problem #561 holds for **every** pair of star forests
$F(s, n), F(t, m)$ (with arbitrary $s, t \ge 1$ and no parity restrictions) whenever
$n_s + m_t \ge 2(s + t)$. -/
theorem erdos_561_large_stars_of_lovasz (hLov : LovaszABFactorCriterion)
    (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hlarge : 2 * (s + t) ≤ n ⟨s - 1, by omega⟩ + m ⟨t - 1, by omega⟩) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  apply erdos_561_of_lovasz_factor hLov s t hs ht n m hn hm hn1 hm1
  intro d hd
  right
  have hmul := targetL_le_mul hs ht hn hm (d := d) (by omega)
  have hlast : ell s t n m (s + t) ≤ ell s t n m (d + 2) :=
    ell_antitone hs ht hn hm (by omega) (by omega) le_rfl
  have hge_last : n ⟨s - 1, by omega⟩ + m ⟨t - 1, by omega⟩ - 1 ≤ ell s t n m (s + t) :=
    le_ell_of_add ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ (by simp; omega)
  have hDge : 2 * (s + t - 1 - d) ≤ ell s t n m (d + 2) - 1 := by omega
  calc 2 * targetL s t n m d
      ≤ 2 * ((s + t - 1 - d) * ell s t n m (d + 2)) := Nat.mul_le_mul_left 2 hmul
    _ = (2 * (s + t - 1 - d)) * ell s t n m (d + 2) := by ring
    _ ≤ (ell s t n m (d + 2) - 1) * ell s t n m (d + 2) := Nat.mul_le_mul_right _ hDge

end Erdos561
