module

public import Erdos561.Core.Defs


@[expose] public section

/-!
# Lovász $(g, f)$-Factor Cut & Edge-Count Bounds for Erdős Problem #561

For a finite simple graph $G$ with maximum degree $\Delta(G) \le D = \alpha + \beta$
($\alpha, \beta \ge 1$), an $(\alpha, \beta)$-edge-coloring is equivalent to a $(g, f)$-factor
with $f(v) = \alpha$ and $g(v) = \max(0, \deg_G(v) - \beta)$.

In Lovász's $(g, f)$-factor theorem, the deficiency for disjoint vertex subsets $S, T$
(with $Y = V \setminus (S \cup T)$) is $q(S, T) - A(S, T)$, where
$$A(S, T) = \alpha |S| + \sum_{v \in T} \min(\deg_G(v), \beta) - e_G(S, T)$$
and $q(S, T)$ counts odd components $C$ of $G - (S \cup T)$ whose vertices all satisfy
$\deg_G(v) = D$.

This file proves, completely from scratch with zero `sorry`s:
1. `lovaszA_ineq`: $D \cdot A(S, T) \ge \alpha e_G(S, Y) + \beta e_G(T, Y)$.
2. `component_card_ge_of_boundary_lt`: every component $C$ of $D$-degree vertices with
   boundary $e_G(C, V \setminus C) < D$ has $|V(C)| \ge D + 1$.
3. `lovasz_edge_count_lower_bound`: for any pairwise disjoint family $\mathcal{C}$ of
   $D$-degree components in $Y$,
   $$D(D + 1) \cdot (|\mathcal{C}| - A(S, T)) \le 2 e(G).$$
   In particular, any Lovász violation ($|\mathcal{C}| > A(S, T)$) forces
   $$e(G) \ge \frac{D(D + 1)}{2}.$$
-/

namespace Erdos561

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered adjacency pairs from `X` to `Y`. When `Disjoint X Y`, its cardinality is `e_G(X, Y)`. -/
def crossEdges (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset (V × V) :=
  (X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)

omit [Fintype V] [DecidableEq V] in
lemma crossEdges_symm (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    (crossEdges G X Y).card = (crossEdges G Y X).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [crossEdges, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro ⟨y, x⟩ hp
    simp only [crossEdges, mem_filter, mem_product] at hp
    refine ⟨(x, y), ?_, rfl⟩
    simp only [crossEdges, mem_filter, mem_product]
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩

omit [Fintype V] [DecidableEq V] in
lemma card_crossEdges_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    (crossEdges G X Y).card = ∑ x ∈ X, (Y.filter (fun y => G.Adj x y)).card := by
  unfold crossEdges
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

omit [DecidableEq V] in
lemma sum_degree_eq_crossEdges_univ (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    ∑ x ∈ X, G.degree x = (crossEdges G X Finset.univ).card := by
  rw [card_crossEdges_eq_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← G.card_neighborFinset_eq_degree x]
  congr 1
  ext y
  simp [mem_neighborFinset]

omit [Fintype V] in
lemma crossEdges_union_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y₁ Y₂ : Finset V) (hdisj : Disjoint Y₁ Y₂) :
    (crossEdges G X (Y₁ ∪ Y₂)).card = (crossEdges G X Y₁).card + (crossEdges G X Y₂).card := by
  rw [card_crossEdges_eq_sum, card_crossEdges_eq_sum, card_crossEdges_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

lemma sum_degree_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (hST : Disjoint S T) :
    ∑ v ∈ S, G.degree v =
      (crossEdges G S S).card + (crossEdges G S T).card +
        (crossEdges G S (Finset.univ \ (S ∪ T))).card := by
  have h1 : (Finset.univ : Finset V) = (S ∪ T) ∪ (Finset.univ \ (S ∪ T)) := by
    ext v; simp
  have hdisj1 : Disjoint (S ∪ T) (Finset.univ \ (S ∪ T)) := disjoint_sdiff
  rw [sum_degree_eq_crossEdges_univ]
  conv_lhs => rw [h1]
  rw [crossEdges_union_right G S _ _ hdisj1, crossEdges_union_right G S S T hST]

/-- Lovász's cut quantity $A(S, T) = \alpha |S| + \sum_{v \in T} \min(\deg_G(v), \beta) - e_G(S, T)$. -/
def lovaszA (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℕ) (S T : Finset V) : ℤ :=
  (α : ℤ) * S.card + ∑ v ∈ T, (min (G.degree v) β : ℤ) - (crossEdges G S T).card

/-- **Lovász Cut Inequality**: For any graph `G` with `Δ(G) ≤ α + β` and disjoint `S, T`,
$$(\alpha + \beta) \cdot A(S, T) \ge \alpha e_G(S, Y) + \beta e_G(T, Y),$$
where $Y = V \setminus (S \cup T)$. -/
theorem lovaszA_ineq (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℕ)
    (hdeg : ∀ v : V, G.degree v ≤ α + β)
    (S T : Finset V) (hST : Disjoint S T) :
    (α : ℤ) * (crossEdges G S (Finset.univ \ (S ∪ T))).card +
      (β : ℤ) * (crossEdges G T (Finset.univ \ (S ∪ T))).card ≤
      ((α + β : ℕ) : ℤ) * lovaszA G α β S T := by
  set Y := Finset.univ \ (S ∪ T)
  have hS_deg : ∑ v ∈ S, (G.degree v : ℤ) ≤ ((α + β : ℕ) : ℤ) * S.card := by
    calc ∑ v ∈ S, (G.degree v : ℤ)
        ≤ ∑ _v ∈ S, ((α + β : ℕ) : ℤ) := by
          apply Finset.sum_le_sum
          intro v _; exact_mod_cast hdeg v
      _ = ((α + β : ℕ) : ℤ) * S.card := by simp [mul_comm]
  have hT_min : (β : ℤ) * ∑ v ∈ T, (G.degree v : ℤ) ≤
      ((α + β : ℕ) : ℤ) * ∑ v ∈ T, (min (G.degree v) β : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    have hv := hdeg v
    by_cases hle : G.degree v ≤ β
    · rw [min_eq_left (by exact_mod_cast hle : (G.degree v : ℤ) ≤ (β : ℤ))]
      have : (β : ℤ) ≤ ((α + β : ℕ) : ℤ) := by omega
      nlinarith
    · rw [min_eq_right (by exact_mod_cast le_of_not_ge hle : (β : ℤ) ≤ (G.degree v : ℤ))]
      have : (G.degree v : ℤ) ≤ ((α + β : ℕ) : ℤ) := by exact_mod_cast hv
      nlinarith
  have hS_part : ∑ v ∈ S, (G.degree v : ℤ) =
      (crossEdges G S S).card + (crossEdges G S T).card + (crossEdges G S Y).card := by
    exact_mod_cast sum_degree_partition G S T hST
  have hT_part : ∑ v ∈ T, (G.degree v : ℤ) =
      (crossEdges G T T).card + (crossEdges G T S).card + (crossEdges G T Y).card := by
    have hEq : Finset.univ \ (T ∪ S) = Y := by
      simp [Y, Finset.union_comm]
    have h := sum_degree_partition G T S hST.symm
    rw [hEq] at h
    exact_mod_cast h
  have hST_symm : ((crossEdges G T S).card : ℤ) = ((crossEdges G S T).card : ℤ) := by
    exact_mod_cast crossEdges_symm G T S
  unfold lovaszA
  have hα0 : (0 : ℤ) ≤ α := Nat.cast_nonneg α
  have hβ0 : (0 : ℤ) ≤ β := Nat.cast_nonneg β
  have hSS0 : (0 : ℤ) ≤ (crossEdges G S S).card := Nat.cast_nonneg _
  have hTT0 : (0 : ℤ) ≤ (crossEdges G T T).card := Nat.cast_nonneg _
  have hcast : ((α + β : ℕ) : ℤ) = (α : ℤ) + (β : ℤ) := by push_cast; ring
  nlinarith

/-- **Simple-Graph Component Size Bound**: If every vertex in a nonempty subset `C` has
degree `D` in `G` and the boundary `e_G(C, V \ C) < D`, then `|C| ≥ D + 1`. -/
theorem component_card_ge_of_boundary_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (C : Finset V) (hCne : C.Nonempty)
    (hdegC : ∀ v ∈ C, G.degree v = D)
    (hb : (crossEdges G C (Finset.univ \ C)).card < D) :
    D + 1 ≤ C.card := by
  by_contra hlt
  push Not at hlt
  have hCpos : 1 ≤ C.card := Finset.Nonempty.card_pos hCne
  have hCle : C.card ≤ D := by omega
  have hCle1 : C.card ≤ D + 1 := by omega
  have hsum : ∑ v ∈ C, G.degree v =
      (crossEdges G C C).card + (crossEdges G C (Finset.univ \ C)).card := by
    have h1 : (Finset.univ : Finset V) = C ∪ (Finset.univ \ C) := by ext v; simp
    rw [sum_degree_eq_crossEdges_univ]
    conv_lhs => rw [h1]
    rw [crossEdges_union_right G C _ _ disjoint_sdiff]
  have hint : (crossEdges G C C).card ≤ C.card * (C.card - 1) := by
    rw [card_crossEdges_eq_sum]
    calc ∑ x ∈ C, (C.filter (fun y => G.Adj x y)).card
        ≤ ∑ x ∈ C, (C.erase x).card := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.card_le_card
          intro y hy
          rw [mem_filter] at hy
          rw [mem_erase]
          exact ⟨fun h => G.loopless.irrefl x (h ▸ hy.2), hy.1⟩
      _ = ∑ _x ∈ C, (C.card - 1) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact Finset.card_erase_of_mem hx
      _ = C.card * (C.card - 1) := by simp
  have hdeg_sum : ∑ v ∈ C, G.degree v = C.card * D := by
    calc ∑ v ∈ C, G.degree v = ∑ _v ∈ C, D := Finset.sum_congr rfl hdegC
      _ = C.card * D := by simp
  have hquad : D ≤ C.card * (D + 1 - C.card) := by
    have h1 : (C.card - 1) * (D - C.card) ≥ 0 := Nat.zero_le _
    zify [hCpos, hCle, hCle1] at h1 ⊢
    nlinarith
  have hbound : C.card * (D + 1 - C.card) ≤ (crossEdges G C (Finset.univ \ C)).card := by
    zify [hCpos, hCle, hCle1] at hsum hint hdeg_sum ⊢
    nlinarith
  omega

/-- **Lovász Edge-Count Lower Bound**:
Let `G` be a finite simple graph with `Δ(G) ≤ D = α + β` (`α, β ≥ 1`), let `S, T` be
disjoint vertex sets with `Y = V \ (S ∪ T)`, and let `Cs` be a family of pairwise disjoint
nonempty subsets of `Y` with no edges between `C ∈ Cs` and `Y \ C` (i.e., components of
`G - (S ∪ T)`), such that every vertex in every `C ∈ Cs` has degree `D` in `G`.
Then
$$D(D + 1) \cdot (|\mathrm{Cs}| - A(S, T)) \le 2 e(G).$$
In particular, any Lovász violation ($|\mathrm{Cs}| > A(S, T)$) forces $2 e(G) \ge D(D + 1)$. -/
theorem lovasz_edge_count_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hdeg : ∀ v : V, G.degree v ≤ α + β)
    (S T : Finset V) (hST : Disjoint S T)
    (Cs : Finset (Finset V))
    (hCs_sub : ∀ C ∈ Cs, C ⊆ Finset.univ \ (S ∪ T))
    (hCs_ne : ∀ C ∈ Cs, C.Nonempty)
    (hCs_disj : (Cs : Set (Finset V)).PairwiseDisjoint id)
    (hCs_comp : ∀ C ∈ Cs, ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), G.Adj u w → w ∈ C)
    (hCs_deg : ∀ C ∈ Cs, ∀ v ∈ C, G.degree v = α + β) :
    (((α + β) * (α + β + 1) : ℕ) : ℤ) * ((Cs.card : ℤ) - lovaszA G α β S T) ≤
      2 * (G.edgeSet.ncard : ℤ) := by
  set D := α + β
  set Y := Finset.univ \ (S ∪ T)
  -- For each component C ∈ Cs, its boundary in V \ C lies entirely in S ∪ T.
  have hbdry_eq : ∀ C ∈ Cs,
      (crossEdges G C (Finset.univ \ C)).card =
        (crossEdges G C S).card + (crossEdges G C T).card := by
    intro C hC
    have hdisj_ST : Disjoint S T := hST
    have hsub : S ∪ T ⊆ Finset.univ \ C := by
      intro x hx
      rw [mem_sdiff]
      refine ⟨mem_univ x, fun hxC => ?_⟩
      have := hCs_sub C hC hxC
      rw [mem_sdiff] at this
      exact this.2 hx
    rw [← crossEdges_union_right G C S T hdisj_ST]
    congr 1
    ext ⟨u, w⟩
    simp only [crossEdges, mem_filter, mem_product, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hu, hwnotC⟩, hadj⟩
      refine ⟨⟨hu, ?_⟩, hadj⟩
      by_contra hwY
      have hwInY : w ∈ Y := by rw [mem_sdiff]; exact ⟨mem_univ w, hwY⟩
      exact hwnotC (hCs_comp C hC u hu w hwInY hadj)
    · rintro ⟨⟨hu, hwST⟩, hadj⟩
      exact ⟨⟨hu, (mem_sdiff.mp (hsub hwST)).2⟩, hadj⟩
  -- Sum of α e(C, S) + β e(C, T) over C ∈ Cs is ≤ D * A(S, T).
  have hsum_CS : ∑ C ∈ Cs, (crossEdges G C S).card ≤ (crossEdges G S Y).card := by
    rw [crossEdges_symm G S Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
      exact hCs_sub C hC hxC
    have hle1 : (crossEdges G (Cs.biUnion id) S).card ≤ (crossEdges G Y S).card := by
      apply Finset.card_le_card
      intro ⟨u, w⟩ hp
      simp only [crossEdges, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩
    have heq : (crossEdges G (Cs.biUnion id) S).card = ∑ C ∈ Cs, (crossEdges G C S).card := by
      rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
      refine Finset.sum_congr rfl (fun C _ => (card_crossEdges_eq_sum G C S).symm)
    omega
  have hsum_CT : ∑ C ∈ Cs, (crossEdges G C T).card ≤ (crossEdges G T Y).card := by
    rw [crossEdges_symm G T Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
      exact hCs_sub C hC hxC
    have hle1 : (crossEdges G (Cs.biUnion id) T).card ≤ (crossEdges G Y T).card := by
      apply Finset.card_le_card
      intro ⟨u, w⟩ hp
      simp only [crossEdges, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩
    have heq : (crossEdges G (Cs.biUnion id) T).card = ∑ C ∈ Cs, (crossEdges G C T).card := by
      rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
      refine Finset.sum_congr rfl (fun C _ => (card_crossEdges_eq_sum G C T).symm)
    omega
  -- Split Cs into "good" components where α e(C, S) + β e(C, T) < D.
  let Good := Cs.filter (fun C => α * (crossEdges G C S).card + β * (crossEdges G C T).card < D)
  -- Show (Cs.card : ℤ) - lovaszA ≤ Good.card.
  have hgood_ge : (Cs.card : ℤ) - lovaszA G α β S T ≤ (Good.card : ℤ) := by
    have hA := lovaszA_ineq G α β hdeg S T hST
    have hDpos : (0 : ℤ) < (D : ℤ) := by omega
    have hsum_wt : ∑ C ∈ Cs, ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ) ≤
        (D : ℤ) * lovaszA G α β S T := by
      have h1 : ∑ C ∈ Cs, (α * (crossEdges G C S).card + β * (crossEdges G C T).card) =
          α * ∑ C ∈ Cs, (crossEdges G C S).card + β * ∑ C ∈ Cs, (crossEdges G C T).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h2 : (α : ℤ) * (∑ C ∈ Cs, (crossEdges G C S).card : ℕ) +
          (β : ℤ) * (∑ C ∈ Cs, (crossEdges G C T).card : ℕ) ≤
          (α : ℤ) * (crossEdges G S Y).card + (β : ℤ) * (crossEdges G T Y).card := by
        have hCS' : ((∑ C ∈ Cs, (crossEdges G C S).card : ℕ) : ℤ) ≤ (crossEdges G S Y).card := by
          exact_mod_cast hsum_CS
        have hCT' : ((∑ C ∈ Cs, (crossEdges G C T).card : ℕ) : ℤ) ≤ (crossEdges G T Y).card := by
          exact_mod_cast hsum_CT
        nlinarith
      have h1z : (∑ C ∈ Cs, ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ)) =
          (α : ℤ) * (∑ C ∈ Cs, (crossEdges G C S).card : ℕ) +
            (β : ℤ) * (∑ C ∈ Cs, (crossEdges G C T).card : ℕ) := by
        exact_mod_cast h1
      linarith
    -- Every C ∈ Cs \ Good has weight ≥ D.
    have hbad : (D : ℤ) * ((Cs \ Good).card : ℤ) ≤
        ∑ C ∈ Cs, ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ) := by
      have hsub : Cs \ Good ⊆ Cs := sdiff_subset
      calc (D : ℤ) * ((Cs \ Good).card : ℤ)
          = ∑ _C ∈ Cs \ Good, (D : ℤ) := by simp [mul_comm]
        _ ≤ ∑ C ∈ Cs \ Good, ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ) := by
            apply Finset.sum_le_sum
            intro C hC
            rw [mem_sdiff, mem_filter] at hC
            have hnot : ¬ (α * (crossEdges G C S).card + β * (crossEdges G C T).card < D) :=
              fun h => hC.2 ⟨hC.1, h⟩
            exact_mod_cast le_of_not_gt hnot
        _ ≤ ∑ C ∈ Cs, ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro _ _ _; exact Nat.cast_nonneg _
    have hcard_split : (Good.card : ℤ) + ((Cs \ Good).card : ℤ) = (Cs.card : ℤ) := by
      have hsub : Good ⊆ Cs := filter_subset _ _
      have h1 : (Cs \ Good).card + Good.card = Cs.card := Finset.card_sdiff_add_card_eq_card hsub
      have h2 : Good.card + (Cs \ Good).card = Cs.card := by omega
      exact_mod_cast h2
    nlinarith
  -- Every C ∈ Good has |C| ≥ D + 1, hence ∑ v ∈ C, deg v = D * |C| ≥ D * (D + 1).
  have hgood_deg : Good.card * (D * (D + 1)) ≤ ∑ v ∈ Finset.univ, G.degree v := by
    have hbiU_deg : ∑ C ∈ Good, ∑ v ∈ C, G.degree v ≤ ∑ v ∈ Finset.univ, G.degree v := by
      have hbiU_eq : ∑ v ∈ Good.biUnion id, G.degree v = ∑ C ∈ Good, ∑ v ∈ C, G.degree v := by
        rw [Finset.sum_biUnion (hCs_disj.subset (Finset.filter_subset _ _))]
        rfl
      rw [← hbiU_eq]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    calc Good.card * (D * (D + 1))
        = ∑ _C ∈ Good, D * (D + 1) := by simp
      _ ≤ ∑ C ∈ Good, ∑ v ∈ C, G.degree v := by
          apply Finset.sum_le_sum
          intro C hC
          have hCmem : C ∈ Cs := (mem_filter.mp hC).1
          have hCwt : α * (crossEdges G C S).card + β * (crossEdges G C T).card < D :=
            (mem_filter.mp hC).2
          have hb_lt : (crossEdges G C (Finset.univ \ C)).card < D := by
            rw [hbdry_eq C hCmem]
            have h1 : (crossEdges G C S).card ≤ α * (crossEdges G C S).card := Nat.le_mul_of_pos_left _ hα
            have h2 : (crossEdges G C T).card ≤ β * (crossEdges G C T).card := Nat.le_mul_of_pos_left _ hβ
            omega
          have hcard := component_card_ge_of_boundary_lt G D C (hCs_ne C hCmem) (hCs_deg C hCmem) hb_lt
          calc D * (D + 1) ≤ D * C.card := Nat.mul_le_mul_left D hcard
            _ = ∑ _v ∈ C, D := by simp [mul_comm]
            _ = ∑ v ∈ C, G.degree v := (Finset.sum_congr rfl (hCs_deg C hCmem)).symm
      _ ≤ ∑ v ∈ Finset.univ, G.degree v := hbiU_deg
  -- Handshaking lemma: ∑ v, G.degree v = 2 * G.edgeSet.ncard.
  have hhand : ∑ v ∈ Finset.univ, G.degree v = 2 * G.edgeSet.ncard := by
    rw [G.sum_degrees_eq_twice_card_edges]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    exact G.coe_edgeFinset
  have hgood_z : ((D * (D + 1) : ℕ) : ℤ) * (Good.card : ℤ) ≤ 2 * (G.edgeSet.ncard : ℤ) := by
    have : Good.card * (D * (D + 1)) ≤ 2 * G.edgeSet.ncard := hhand ▸ hgood_deg
    exact_mod_cast (mul_comm Good.card (D * (D + 1)) ▸ this)
  have hDD0 : (0 : ℤ) ≤ ((D * (D + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
  nlinarith

end Erdos561
