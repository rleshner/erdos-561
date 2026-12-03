module

public import Erdos561.Core.CompSubgraph
public import Erdos561.BaseCases.MultiLovasz

@[expose] public section

/-!
# General Parity-Augmented Lovász Theorems (Odd-$D$ & Even-$D$ Dichotomy — ALL $s, t \ge 1$)

This module proves two universal, $s, t$-independent parity-augmented Lovász theorems directly
from `lovasz_ab_factor_criterion_parity`:

1. **Universal Odd-$D$ Lovász Parity Theorem (`lovasz_odd_D_edge_lower_bound`)**:
   For ALL odd `α ≥ 1` and ALL even `β ≥ 2` (`D = α + β` odd), any graph `G` with `Δ(G) ≤ D`
   and `¬ HasABColoring G α β` satisfies
   $$\exists k,\quad D \le \beta \cdot k \;\wedge\; k \cdot (D(D + 2) + 1) \le 2 e(G).$$
   In particular `k ≥ 2`, doubling the classical Lovász quadratic bound for every odd `D`!
   Combined with `(p + q - 2)`-step degree-`D` deletion (`multi_lovasz_odd_D_right/left`), this
   gives `2 * (p + q - 2) * D + k * (D * (D + 2) + 1) ≤ 2 * e(G)`.

2. **Universal Even-$D$ Isolated-Component Dichotomy (`lovasz_even_D_dichotomy`)**:
   For ALL odd `α, β ≥ 1` (`D = α + β` even), any graph `G` with `Δ(G) ≤ D` and
   `¬ HasABColoring G α β` satisfies:
   - **Either** `G` contains an isolated `D`-regular odd-order connected component `C`
     (`|C| ≥ D + 1`, `Odd |C|`, `2 * e(C) = D * |C|`),
   - **Or** `α ≠ β` and `∃ k, D ≤ (max α β - min α β) * k ∧ k * (D * (D + 1) + 2) ≤ 2 * e(G)`.

3. **Even-$D$ Component-Peeling Decomposition & Coloring Obstructions (`even_D_peel_decomposition`,
   `even_D_strategy1_contradiction`, `even_D_strategy2_contradiction`)**:
   Peeling all `D`-regular odd-order components `IsoC` leaves `H = G \ IsoC` which either fails
   `(α, β)`-colorability (giving the doubled Case A bound) or admits an `(α, β)`-coloring,
   where Strategies 1 and 2 yield universal contradiction criteria for ALL `s, t ≥ 1`.
-/

namespace Erdos561

open SimpleGraph Finset

section GeneralLovaszParity
open Classical

/-- Helper: `crossEdges G C C` has even cardinality (`2 * e(G[C])`). -/
lemma crossEdges_self_even {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (C : Finset (Fin N)) :
    Even (crossEdges G C C).card := by
  let GC : SimpleGraph C :=
    { Adj := fun a b => G.Adj a.1 b.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G.loopless.irrefl _ h⟩ }
  have hhand := GC.sum_degrees_eq_twice_card_edges
  have hsum : ∑ a : C, GC.degree a = (crossEdges G C C).card := by
    rw [card_crossEdges_eq_sum, ← Finset.sum_attach C (fun x => (C.filter (fun y => G.Adj x y)).card)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← GC.card_neighborFinset_eq_degree a]
    refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
    · intro b hb; rw [mem_neighborFinset] at hb; exact Finset.mem_filter.mpr ⟨b.2, hb⟩
    · intro b₁ _ b₂ _ h; exact Subtype.ext h
    · intro y hy; rw [Finset.mem_filter] at hy; exact ⟨⟨y, hy.1⟩, (mem_neighborFinset GC a ⟨y, hy.1⟩).mpr hy.2, rfl⟩
  exact ⟨GC.edgeFinset.card, by omega⟩

/-- Helper: `HasABColoring G α β ↔ HasABColoring G β α`. -/
lemma hasABColoring_comm {N : ℕ} (G : SimpleGraph (Fin N)) (α β : ℕ) :
    HasABColoring G α β ↔ HasABColoring G β α := by
  have hdir : ∀ a b, HasABColoring G a b → HasABColoring G b a := by
    intro a b ⟨R, hRle, hRa, hBb⟩
    refine ⟨G \ R, sdiff_le, hBb, ?_⟩
    intro _ v
    have hnb : (G \ (G \ R)).neighborFinset v = R.neighborFinset v := by
      ext w; simp only [mem_neighborFinset, sdiff_adj]
      exact ⟨fun ⟨hG, hnot⟩ => by by_contra hR; exact hnot ⟨hG, hR⟩, fun hR => ⟨hRle hR, fun h => h.2 hR⟩⟩
    rw [← (G \ (G \ R)).card_neighborFinset_eq_degree, hnb, R.card_neighborFinset_eq_degree]
    exact hRa v
  exact ⟨hdir α β, hdir β α⟩

/-! ### Part 1: Universal Odd-$D$ Lovász Parity Theorem (All Odd `α ≥ 1`, Even `β ≥ 2`) -/

/-- **Universal Odd-$D$ Lovász Parity Theorem**:
For ANY odd `α ≥ 1` and ANY even `β ≥ 2` (`D = α + β` odd), if `Δ(G) ≤ D` and
`¬ HasABColoring G α β`, then `∃ k, D ≤ β * k ∧ k * (D * (D + 2) + 1) ≤ 2 * e(G)`. -/
theorem lovasz_odd_D_edge_lower_bound {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα1 : 1 ≤ α) (hβ2 : 2 ≤ β) (hα_odd : Odd α) (hβ_even : Even β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hnoCol : ¬ HasABColoring G α β) :
    ∃ k : ℕ, α + β ≤ β * k ∧ k * ((α + β) * (α + β + 2) + 1) ≤ 2 * G.edgeSet.ncard := by
  classical
  set D : ℕ := α + β
  obtain ⟨S, T, Cs, hST, hCs_sub, hCs_ne, hCs_disj, hCs_comp, hCs_deg, hviol, hCs_par⟩ :=
    lovasz_ab_factor_criterion_parity N G α β hα1 (by omega) hdeg hnoCol
  set Y : Finset (Fin N) := Finset.univ \ (S ∪ T)
  have hA_le : lovaszA G α β S T ≤ (Cs.card : ℤ) - 1 := by omega
  have hA_ineq := lovaszA_ineq G α β hdeg S T hST
  -- Every `C ∈ Cs` has `Odd (e(C, S))` since `β` is even!
  have hCS_odd : ∀ C ∈ Cs, Odd (crossEdges G C S).card := by
    intro C hC
    rcases hCs_par C hC with ⟨r, hr⟩
    rcases hβ_even with ⟨b, hb⟩
    rw [hb] at hr
    have hmul : (b + b) * C.card = 2 * (b * C.card) := by ring
    rw [hmul] at hr
    exact ⟨r - b * C.card, by omega⟩
  have hbdry_eq : ∀ C ∈ Cs,
      (crossEdges G C (Finset.univ \ C)).card = (crossEdges G C S).card + (crossEdges G C T).card := by
    intro C hC
    have hsub : S ∪ T ⊆ Finset.univ \ C := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ x, fun hxC => (mem_sdiff.mp (hCs_sub C hC hxC)).2 hx⟩
    rw [← crossEdges_union_right G C S T hST]
    congr 1; ext ⟨u, w⟩
    simp only [crossEdges, mem_filter, mem_product, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hu, hwnotC⟩, hadj⟩
      refine ⟨⟨hu, ?_⟩, hadj⟩
      by_contra hwY
      exact hwnotC (hCs_comp C hC u hu w (mem_sdiff.mpr ⟨mem_univ w, hwY⟩) hadj)
    · rintro ⟨⟨hu, hwST⟩, hadj⟩
      exact ⟨⟨hu, (mem_sdiff.mp (hsub hwST)).2⟩, hadj⟩
  have hsum_CS : ∑ C ∈ Cs, (crossEdges G C S).card ≤ (crossEdges G S Y).card := by
    rw [crossEdges_symm G S Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩; exact hCs_sub C hC hxC
    calc ∑ C ∈ Cs, (crossEdges G C S).card
        = (crossEdges G (Cs.biUnion id) S).card := by
          rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
          exact Finset.sum_congr rfl (fun C _ => card_crossEdges_eq_sum G C S)
      _ ≤ (crossEdges G Y S).card := Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩)
  have hsum_CT : ∑ C ∈ Cs, (crossEdges G C T).card ≤ (crossEdges G T Y).card := by
    rw [crossEdges_symm G T Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩; exact hCs_sub C hC hxC
    calc ∑ C ∈ Cs, (crossEdges G C T).card
        = (crossEdges G (Cs.biUnion id) T).card := by
          rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
          exact Finset.sum_congr rfl (fun C _ => card_crossEdges_eq_sum G C T)
      _ ≤ (crossEdges G Y T).card := Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩)
  let wt : Finset (Fin N) → ℕ := fun C => α * (crossEdges G C S).card + β * (crossEdges G C T).card
  let Small : Finset (Finset (Fin N)) := Cs.filter (fun C => wt C < D)
  have hSmall_props : ∀ C ∈ Small, 1 ≤ (crossEdges G C S).card ∧ (crossEdges G C T).card = 0 ∧ D + 2 ≤ C.card := by
    intro C hC
    have hCmem : C ∈ Cs := (Finset.mem_filter.mp hC).1
    have hwt : α * (crossEdges G C S).card + β * (crossEdges G C T).card < α + β := (Finset.mem_filter.mp hC).2
    have hodd := hCS_odd C hCmem
    have hCS_pos : 1 ≤ (crossEdges G C S).card := by rcases hodd with ⟨r, hr⟩; omega
    have hCT0 : (crossEdges G C T).card = 0 := by
      by_contra hne
      have h1 : α * 1 ≤ α * (crossEdges G C S).card := Nat.mul_le_mul_left α hCS_pos
      have h2 : β * 1 ≤ β * (crossEdges G C T).card := Nat.mul_le_mul_left β (by omega)
      omega
    have hbdry_lt : (crossEdges G C (Finset.univ \ C)).card < D := by
      rw [hbdry_eq C hCmem, hCT0, add_zero]
      have h1 : (crossEdges G C S).card ≤ α * (crossEdges G C S).card := Nat.le_mul_of_pos_left _ hα1
      omega
    have hge1 : D + 1 ≤ C.card := component_card_ge_of_boundary_lt G D C (hCs_ne C hCmem) (hCs_deg C hCmem) hbdry_lt
    have hsumC : C.card * D = (crossEdges G C C).card + (crossEdges G C S).card := by
      have h1 : (Finset.univ : Finset (Fin N)) = C ∪ (Finset.univ \ C) := by ext v; simp
      have h2 := sum_degree_eq_crossEdges_univ G C
      conv_rhs at h2 => rw [h1, crossEdges_union_right G C C (Finset.univ \ C) disjoint_sdiff]
      have h3 : ∑ v ∈ C, G.degree v = C.card * D := by
        calc ∑ v ∈ C, G.degree v = ∑ _v ∈ C, D := Finset.sum_congr rfl (hCs_deg C hCmem)
          _ = C.card * D := by simp
      rw [hbdry_eq C hCmem, hCT0, add_zero] at h2; omega
    have hev := crossEdges_self_even G C
    have hne : C.card ≠ D + 1 := by
      intro heq; rw [heq] at hsumC
      rcases hα_odd with ⟨p, hp⟩; rcases hβ_even with ⟨b, hb⟩
      rcases hev with ⟨q, hq⟩; rcases hodd with ⟨r, hr⟩
      dsimp only [D] at hsumC; rw [hp, hb, hq, hr] at hsumC; ring_nf at hsumC; omega
    exact ⟨hCS_pos, hCT0, by omega⟩
  have hSmall_count : D ≤ β * Small.card := by
    have hsum_wt_ub : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (D : ℤ) * ((Cs.card : ℤ) - 1) := by
      have h1 : ∑ C ∈ Cs, wt C ≤ α * (crossEdges G S Y).card + β * (crossEdges G T Y).card := by
        dsimp only [wt]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1' := Nat.mul_le_mul_left α hsum_CS
        have h2' := Nat.mul_le_mul_left β hsum_CT
        omega
      have h1z : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (α : ℤ) * (crossEdges G S Y).card + (β : ℤ) * (crossEdges G T Y).card := by
        exact_mod_cast h1
      have hD0 : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
      change (α : ℤ) * (crossEdges G S Y).card + (β : ℤ) * (crossEdges G T Y).card ≤ (D : ℤ) * lovaszA G α β S T at hA_ineq
      nlinarith only [h1z, hA_ineq, hA_le, hD0]
    have hsum_wt_lb : α * Small.card + D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs, wt C := by
      have hsplit : ∑ C ∈ Cs, wt C = ∑ C ∈ Small, wt C + ∑ C ∈ Cs \ Small, wt C := by
        rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
      have h1 : α * Small.card ≤ ∑ C ∈ Small, wt C := by
        calc α * Small.card = ∑ _C ∈ Small, α := by simp [mul_comm]
          _ ≤ ∑ C ∈ Small, wt C := Finset.sum_le_sum (fun C hC => by
              have ⟨hCS1, hCT0, _⟩ := hSmall_props C hC
              dsimp only [wt]; rw [hCT0, mul_zero, add_zero]
              exact Nat.le_mul_of_pos_right α hCS1)
      have h2 : D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs \ Small, wt C := by
        have hcard : (Cs \ Small).card = Cs.card - Small.card := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun C => wt C < D) Cs)
          change (Cs \ Small).card + Small.card = Cs.card at this; omega
        calc D * (Cs.card - Small.card) = ∑ _C ∈ Cs \ Small, D := by rw [← hcard]; simp [mul_comm]
          _ ≤ ∑ C ∈ Cs \ Small, wt C := Finset.sum_le_sum (fun C hC => by
              have hnot : ¬ (wt C < D) := fun h => (Finset.mem_sdiff.mp hC).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hC).1, h⟩)
              omega)
      omega
    have hsub_le : Small.card ≤ Cs.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hsum_wt_lb_z : (α : ℤ) * (Small.card : ℤ) + (D : ℤ) * ((Cs.card : ℤ) - (Small.card : ℤ)) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by
      have hz : ((α * Small.card + D * (Cs.card - Small.card) : ℕ) : ℤ) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by exact_mod_cast hsum_wt_lb
      zify [hsub_le] at hz; simpa [Nat.cast_sum] using hz
    have hDeq : (D : ℤ) = (α : ℤ) + (β : ℤ) := by dsimp only [D]; push_cast; ring
    have hres : (D : ℤ) ≤ (β : ℤ) * (Small.card : ℤ) := by nlinarith only [hsum_wt_ub, hsum_wt_lb_z, hDeq]
    exact_mod_cast hres
  refine ⟨Small.card, hSmall_count, ?_⟩
  have hdisj_SY : Disjoint S (Small.biUnion id) := by
    rw [Finset.disjoint_left]; intro v hvS hvU
    rcases Finset.mem_biUnion.mp hvU with ⟨C, hC, hvC⟩
    exact (mem_sdiff.mp (hCs_sub C (Finset.mem_filter.mp hC).1 hvC)).2 (Finset.mem_union_left _ hvS)
  have hdeg_Small : Small.card * (D * (D + 2)) ≤ ∑ v ∈ Small.biUnion id, G.degree v := by
    rw [Finset.sum_biUnion (hCs_disj.subset (Finset.filter_subset _ _))]
    calc Small.card * (D * (D + 2)) = ∑ _C ∈ Small, D * (D + 2) := by simp
      _ ≤ ∑ C ∈ Small, ∑ v ∈ C, G.degree v := Finset.sum_le_sum (fun C hC => by
          have ⟨_, _, hCge⟩ := hSmall_props C hC
          have hCmem : C ∈ Cs := (Finset.mem_filter.mp hC).1
          calc D * (D + 2) ≤ D * C.card := Nat.mul_le_mul_left D hCge
            _ = ∑ _v ∈ C, D := by simp [mul_comm]
            _ = ∑ v ∈ C, G.degree v := (Finset.sum_congr rfl (hCs_deg C hCmem)).symm)
  have hdeg_S : Small.card ≤ ∑ v ∈ S, G.degree v := by
    have h1 : Small.card ≤ ∑ C ∈ Small, (crossEdges G C S).card := by
      calc Small.card = ∑ _C ∈ Small, 1 := by simp
        _ ≤ ∑ C ∈ Small, (crossEdges G C S).card := Finset.sum_le_sum (fun C hC => (hSmall_props C hC).1)
    have h2 : ∑ C ∈ Small, (crossEdges G C S).card ≤ ∑ C ∈ Cs, (crossEdges G C S).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 : (crossEdges G S Y).card ≤ ∑ v ∈ S, G.degree v := by
      rw [sum_degree_partition G S T hST]; dsimp only [Y]; omega
    omega
  have htot : ∑ v ∈ S ∪ Small.biUnion id, G.degree v ≤ 2 * G.edgeSet.ncard := by
    have hhand : ∑ v : Fin N, G.degree v = 2 * G.edgeSet.ncard := by
      rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset]
    rw [← hhand]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_union hdisj_SY] at htot
  dsimp only [D] at hdeg_Small ⊢
  nlinarith only [hdeg_Small, hdeg_S, htot]

/-- `(p + q - 2)`-step degree-`D` version of `lovasz_odd_D_edge_lower_bound` (right `m 0 - 1` even, left `n 0 - 1` odd). -/
theorem multi_lovasz_odd_D_right {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn0 : 2 ≤ n ⟨0, hs⟩) (hm0 : 3 ≤ m ⟨0, ht⟩)
    (hn0_odd : Odd (n ⟨0, hs⟩ - 1)) (hm0_even : Even (m ⟨0, ht⟩ - 1))
    (hdeg : ∀ v : Fin N, G.degree v ≤ n ⟨0, hs⟩ + m ⟨0, ht⟩ - 2)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    let D := n ⟨0, hs⟩ + m ⟨0, ht⟩ - 2
    let p := (Finset.univ.filter (fun i : Fin s => n i = n ⟨0, hs⟩)).card
    let q := (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card
    ∃ k : ℕ, D ≤ (m ⟨0, ht⟩ - 1) * k ∧
      2 * (p + q - 2) * D + k * (D * (D + 2) + 1) ≤ 2 * G.edgeSet.ncard := by
  classical
  intro D p q
  have hD_eq : (n ⟨0, hs⟩ - 1) + (m ⟨0, ht⟩ - 1) = D := by omega
  obtain ⟨U, hUcard, hUedges⟩ := exists_deleteVerts_step_edges G (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1) (p + q - 2)
    (by omega) (by omega) (fun v => by have := hdeg v; omega)
    (fun U hU => multi_lovasz_no_coloring_of_deleteVerts hs ht G n m hn0 (by omega) hArr U hU)
  have hnoCol := multi_lovasz_no_coloring_of_deleteVerts hs ht G n m hn0 (by omega) hArr U (le_of_eq hUcard)
  have hGU_deg : ∀ v : Fin N, (deleteVertsEdges G U).degree v ≤ (n ⟨0, hs⟩ - 1) + (m ⟨0, ht⟩ - 1) :=
    fun v => le_trans (deleteVertsEdges_degree_le G U v) (by have := hdeg v; omega)
  obtain ⟨k, hk1, hk2⟩ := lovasz_odd_D_edge_lower_bound (deleteVertsEdges G U) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1)
    (by omega) (by omega) hn0_odd hm0_even hGU_deg hnoCol
  rw [hD_eq] at hk1 hk2 hUedges
  have h2mul : 2 * (p + q - 2) * D = 2 * ((p + q - 2) * D) := by ring
  exact ⟨k, hk1, by omega⟩

/-- Symmetric `(p + q - 2)`-step degree-`D` version of `lovasz_odd_D_edge_lower_bound` (left `n 0 - 1` even, right `m 0 - 1` odd). -/
theorem multi_lovasz_odd_D_left {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn0 : 3 ≤ n ⟨0, hs⟩) (hm0 : 2 ≤ m ⟨0, ht⟩)
    (hn0_even : Even (n ⟨0, hs⟩ - 1)) (hm0_odd : Odd (m ⟨0, ht⟩ - 1))
    (hdeg : ∀ v : Fin N, G.degree v ≤ n ⟨0, hs⟩ + m ⟨0, ht⟩ - 2)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    let D := n ⟨0, hs⟩ + m ⟨0, ht⟩ - 2
    let p := (Finset.univ.filter (fun i : Fin s => n i = n ⟨0, hs⟩)).card
    let q := (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card
    ∃ k : ℕ, D ≤ (n ⟨0, hs⟩ - 1) * k ∧
      2 * (p + q - 2) * D + k * (D * (D + 2) + 1) ≤ 2 * G.edgeSet.ncard := by
  have h := multi_lovasz_odd_D_right ht hs G m n hm0 hn0 hm0_odd hn0_even
    (fun v => by have := hdeg v; omega) (arrows_symm hArr)
  dsimp only at h ⊢
  obtain ⟨k, hk1, hk2⟩ := h
  have hD : m ⟨0, ht⟩ + n ⟨0, hs⟩ - 2 = n ⟨0, hs⟩ + m ⟨0, ht⟩ - 2 := by omega
  rw [hD] at hk1 hk2
  have hcomm : (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card +
      (Finset.univ.filter (fun i : Fin s => n i = n ⟨0, hs⟩)).card =
      (Finset.univ.filter (fun i : Fin s => n i = n ⟨0, hs⟩)).card +
      (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card := add_comm _ _
  rw [hcomm] at hk2
  exact ⟨k, hk1, hk2⟩

/-! ### Part 2: Universal Even-$D$ Isolated-Component Dichotomy (All Odd `α, β ≥ 1`) -/

/-- A connected component `C` of `G` is a **`D`-regular odd-order component**. -/
def IsOddDRegComp {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (D : ℕ)
    (C : G.ConnectedComponent) : Prop :=
  Odd C.supp.ncard ∧ ∀ v ∈ C.supp, G.degree v = D

lemma oddDRegComp_card_ge {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (D : ℕ)
    (C : G.ConnectedComponent) (hC : IsOddDRegComp G D C) : D + 1 ≤ C.supp.ncard := by
  obtain ⟨v, hv⟩ := C.exists_rep
  have hvC : v ∈ C.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hv
  have hdegv : G.degree v = D := hC.2 v hvC
  have hsub : insert v (G.neighborFinset v) ⊆ C.supp.toFinset := by
    intro w hw; rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hv
    · rw [mem_neighborFinset] at hw'
      exact (ConnectedComponent.eq.mpr hw'.reachable.symm).trans hv
  have hv_not : v ∉ G.neighborFinset v := fun h => G.loopless.irrefl v ((mem_neighborFinset _ _ _).mp h)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hv_not, G.card_neighborFinset_eq_degree v, hdegv,
    ← Set.ncard_eq_toFinset_card'] at hcard
  exact hcard

lemma compEdgeFinset_twice_card_of_oddDRegComp {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D : ℕ) (C : G.ConnectedComponent) (hC : IsOddDRegComp G D C) :
    2 * (compEdgeFinset G C).card = D * C.supp.ncard := by
  classical
  let GC : SimpleGraph C.supp.toFinset :=
    { Adj := fun a b => G.Adj a.1 b.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G.loopless.irrefl _ h⟩ }
  have hdeg_GC : ∀ a : C.supp.toFinset, GC.degree a = D := by
    intro a
    rw [← GC.card_neighborFinset_eq_degree, ← hC.2 a.1 (Set.mem_toFinset.mp a.2), ← G.card_neighborFinset_eq_degree]
    have hbij : GC.neighborFinset a = (G.neighborFinset a.1).attach.image (fun y =>
        ⟨y.1, Set.mem_toFinset.mpr (by
          have haC := Set.mem_toFinset.mp a.2
          rw [ConnectedComponent.mem_supp_iff] at haC ⊢
          exact (ConnectedComponent.eq.mpr ((mem_neighborFinset G a.1 y.1).mp y.2).reachable.symm).trans haC)⟩) := by
      ext ⟨y, hy⟩
      simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.mk.injEq]
      exact ⟨fun h => ⟨⟨y, (mem_neighborFinset G a.1 y).mpr h⟩, rfl⟩,
        fun ⟨⟨z, hz⟩, heq⟩ => by subst heq; exact (mem_neighborFinset G a.1 z).mp hz⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y h; exact Subtype.ext (congrArg (fun p : C.supp.toFinset => p.1) h)
  have hhand := GC.sum_degrees_eq_twice_card_edges
  have hsum : ∑ a : C.supp.toFinset, GC.degree a = D * C.supp.ncard := by
    calc ∑ a : C.supp.toFinset, GC.degree a = ∑ _a : C.supp.toFinset, D := Finset.sum_congr rfl (fun a _ => hdeg_GC a)
      _ = C.supp.toFinset.card * D := by simp
      _ = D * C.supp.ncard := by rw [← Set.ncard_eq_toFinset_card', mul_comm]
  have hcard_eq : (compEdgeFinset G C).card = GC.edgeFinset.card := by
    let fE : Sym2 C.supp.toFinset → Sym2 (Fin N) := Sym2.map Subtype.val
    have hfE_inj : Function.Injective fE := Sym2.map.injective Subtype.val_injective
    have him : GC.edgeFinset.image fE = compEdgeFinset G C := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_image, compEdgeFinset, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, fE]
        constructor
        · rintro ⟨e', he', heq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨he', a.1, Set.mem_toFinset.mp a.2, Sym2.mem_mk_left _ _⟩
            · exact ⟨he'.symm, a.1, Set.mem_toFinset.mp a.2, Sym2.mem_mk_right _ _⟩
        · rintro ⟨hGuv, w, hwC, hwmem⟩
          rw [Sym2.mem_iff] at hwmem
          have ⟨huC, hvC⟩ : u ∈ C.supp ∧ v ∈ C.supp := by
            rcases hwmem with rfl | rfl
            · exact ⟨hwC, by rw [ConnectedComponent.mem_supp_iff] at hwC ⊢; exact (ConnectedComponent.eq.mpr hGuv.reachable.symm).trans hwC⟩
            · exact ⟨by rw [ConnectedComponent.mem_supp_iff] at hwC ⊢; exact (ConnectedComponent.eq.mpr hGuv.reachable).trans hwC, hwC⟩
          exact ⟨s(⟨u, Set.mem_toFinset.mpr huC⟩, ⟨v, Set.mem_toFinset.mpr hvC⟩), hGuv, rfl⟩
    rw [← him, Finset.card_image_of_injective _ hfE_inj]
  omega

/-- **Universal Even-$D$ Isolated-Component Dichotomy (`α ≤ β` form)**:
For ANY odd `α, β ≥ 1` with `α ≤ β` (`D = α + β` even), if `Δ(G) ≤ D` and `¬ HasABColoring G α β`,
then EITHER `G` contains a `D`-regular odd-order connected component `C`, OR `α < β` and
`∃ k, D ≤ (β - α) * k ∧ k * (D * (D + 1) + 2) ≤ 2 * e(G)`. -/
theorem lovasz_even_D_dichotomy {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hα_odd : Odd α) (hβ_odd : Odd β) (hle : α ≤ β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hnoCol : ¬ HasABColoring G α β) :
    (∃ C : G.ConnectedComponent, IsOddDRegComp G (α + β) C) ∨
    (α < β ∧ ∃ k : ℕ, α + β ≤ (β - α) * k ∧ k * ((α + β) * (α + β + 1) + 2) ≤ 2 * G.edgeSet.ncard) := by
  classical
  set D : ℕ := α + β
  have hD_even : Even D := by rcases hα_odd with ⟨a, ha⟩; rcases hβ_odd with ⟨b, hb⟩; exact ⟨a + b + 1, by omega⟩
  obtain ⟨S, T, Cs, hST, hCs_sub, hCs_ne, hCs_disj, hCs_comp, hCs_deg, hviol, hCs_par⟩ :=
    lovasz_ab_factor_criterion_parity N G α β hα1 hβ1 hdeg hnoCol
  set Y : Finset (Fin N) := Finset.univ \ (S ∪ T)
  have hA_le : lovaszA G α β S T ≤ (Cs.card : ℤ) - 1 := by omega
  have hA_ineq := lovaszA_ineq G α β hdeg S T hST
  have hbdry_eq : ∀ C ∈ Cs,
      (crossEdges G C (Finset.univ \ C)).card = (crossEdges G C S).card + (crossEdges G C T).card := by
    intro C hC
    have hsub : S ∪ T ⊆ Finset.univ \ C := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ x, fun hxC => (mem_sdiff.mp (hCs_sub C hC hxC)).2 hx⟩
    rw [← crossEdges_union_right G C S T hST]
    congr 1; ext ⟨u, w⟩
    simp only [crossEdges, mem_filter, mem_product, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hu, hwnotC⟩, hadj⟩
      refine ⟨⟨hu, ?_⟩, hadj⟩
      by_contra hwY
      exact hwnotC (hCs_comp C hC u hu w (mem_sdiff.mpr ⟨mem_univ w, hwY⟩) hadj)
    · rintro ⟨⟨hu, hwST⟩, hadj⟩
      exact ⟨⟨hu, (mem_sdiff.mp (hsub hwST)).2⟩, hadj⟩
  -- Case 1: Some `C₀ ∈ Cs` has boundary 0 (`b_{C₀} = 0`) -> `C₀` is an isolated `D`-regular odd union of components!
  by_cases hex_iso : ∃ C₀ ∈ Cs, (crossEdges G C₀ (Finset.univ \ C₀)).card = 0
  · left
    obtain ⟨C₀, hC₀_mem, hC₀_b0⟩ := hex_iso
    have hC₀_iso : ∀ u ∈ C₀, ∀ w : Fin N, G.Adj u w → w ∈ C₀ := by
      intro u hu w hadj; by_contra hnot
      have hmem : (u, w) ∈ crossEdges G C₀ (Finset.univ \ C₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩, hadj⟩
      have hpos := Finset.card_pos.mpr ⟨(u, w), hmem⟩; omega
    have hC₀_odd : Odd C₀.card := by
      have hpar := hCs_par C₀ hC₀_mem
      have hCS0 : (crossEdges G C₀ S).card = 0 := by have := hbdry_eq C₀ hC₀_mem; omega
      rw [hCS0, add_zero] at hpar
      exact (Nat.odd_mul.mp hpar).2
    -- Partition `C₀` into connected components of `G`; since `|C₀|` is odd, some component `K` in `C₀` has odd order!
    let Comps : Finset G.ConnectedComponent := C₀.image G.connectedComponentMk
    have hK_sub : ∀ K ∈ Comps, K.supp.toFinset ⊆ C₀ := by
      intro K hK v hv
      rcases Finset.mem_image.mp hK with ⟨u, huC, rfl⟩
      rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hv
      obtain ⟨p⟩ := ConnectedComponent.eq.mp hv.symm
      have hwalk : ∀ {a b : Fin N} (q : G.Walk a b), a ∈ C₀ → b ∈ C₀ := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a b c hab _ ihq => intro ha; exact ihq (hC₀_iso a ha b hab)
      exact hwalk p huC
    have hpart : C₀ = Comps.biUnion (fun K => K.supp.toFinset) := by
      ext v; simp only [Finset.mem_biUnion, Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
      exact ⟨fun hv => ⟨G.connectedComponentMk v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, rfl⟩,
        fun ⟨K, hK, hKv⟩ => hK_sub K hK (Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr hKv))⟩
    have hdisj : (Comps : Set G.ConnectedComponent).PairwiseDisjoint (fun K => K.supp.toFinset) := by
      intro K₁ _ K₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro v h1 h2; rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at h1 h2
      exact hne (h1.symm.trans h2)
    have hsum_odd : Odd (∑ K ∈ Comps, K.supp.ncard) := by
      have heq : ∑ K ∈ Comps, K.supp.ncard = C₀.card := by
        conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
        exact Finset.sum_congr rfl (fun K _ => Set.ncard_eq_toFinset_card' _)
      rwa [heq]
    have hex_K : ∃ K ∈ Comps, Odd K.supp.ncard := by
      by_contra hall; push Not at hall
      have hEvenSum : ∀ (S' : Finset G.ConnectedComponent), (∀ K ∈ S', Even K.supp.ncard) → Even (∑ K ∈ S', K.supp.ncard) := by
        intro S'; induction S' using Finset.induction_on with
        | empty => intro _; simp
        | @insert K S' hnot ih =>
          intro hS'; rw [Finset.sum_insert hnot]
          exact (hS' K (Finset.mem_insert_self _ _)).add (ih (fun K' hK' => hS' K' (Finset.mem_insert_of_mem hK')))
      exact (Nat.not_even_iff_odd.mpr hsum_odd) (hEvenSum Comps (fun K hK => Nat.not_odd_iff_even.mp (hall K hK)))
    obtain ⟨K, hK_mem, hK_odd⟩ := hex_K
    exact ⟨K, hK_odd, fun v hv => hCs_deg C₀ hC₀_mem v (hK_sub K hK_mem (Set.mem_toFinset.mpr hv))⟩
  -- Case 2: Every `C ∈ Cs` has even boundary `b_C ≥ 2`!
  right
  push Not at hex_iso
  have hb_ge2 : ∀ C ∈ Cs, 2 ≤ (crossEdges G C S).card + (crossEdges G C T).card := by
    intro C hC
    have hne0 := hex_iso C hC
    have h1 : (Finset.univ : Finset (Fin N)) = C ∪ (Finset.univ \ C) := by ext v; simp
    have h2 := sum_degree_eq_crossEdges_univ G C
    conv_rhs at h2 => rw [h1, crossEdges_union_right G C C (Finset.univ \ C) disjoint_sdiff]
    have h3 : ∑ v ∈ C, G.degree v = C.card * D := by
      calc ∑ v ∈ C, G.degree v = ∑ _v ∈ C, D := Finset.sum_congr rfl (hCs_deg C hC)
        _ = C.card * D := by simp
    have hev := crossEdges_self_even G C
    rw [hbdry_eq C hC] at h2 hne0
    rcases hD_even with ⟨d', hd'⟩; rcases hev with ⟨q, hq⟩
    have hmul : C.card * D = 2 * (C.card * d') := by rw [hd']; ring
    omega
  have hsum_CS : ∑ C ∈ Cs, (crossEdges G C S).card ≤ (crossEdges G S Y).card := by
    rw [crossEdges_symm G S Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩; exact hCs_sub C hC hxC
    calc ∑ C ∈ Cs, (crossEdges G C S).card
        = (crossEdges G (Cs.biUnion id) S).card := by
          rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
          exact Finset.sum_congr rfl (fun C _ => card_crossEdges_eq_sum G C S)
      _ ≤ (crossEdges G Y S).card := Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩)
  have hsum_CT : ∑ C ∈ Cs, (crossEdges G C T).card ≤ (crossEdges G T Y).card := by
    rw [crossEdges_symm G T Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩; exact hCs_sub C hC hxC
    calc ∑ C ∈ Cs, (crossEdges G C T).card
        = (crossEdges G (Cs.biUnion id) T).card := by
          rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
          exact Finset.sum_congr rfl (fun C _ => card_crossEdges_eq_sum G C T)
      _ ≤ (crossEdges G Y T).card := Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩)
  let wt : Finset (Fin N) → ℕ := fun C => α * (crossEdges G C S).card + β * (crossEdges G C T).card
  let Small : Finset (Finset (Fin N)) := Cs.filter (fun C => wt C < D)
  have hwt_ge : ∀ C ∈ Cs, 2 * α ≤ wt C := by
    intro C hC; have hb := hb_ge2 C hC; dsimp only [wt]
    have h1 : α * (crossEdges G C T).card ≤ β * (crossEdges G C T).card := Nat.mul_le_mul_right _ hle
    have h2 : 2 * α ≤ α * ((crossEdges G C S).card + (crossEdges G C T).card) := by
      rw [mul_comm 2 α]; exact Nat.mul_le_mul_left α hb
    rw [mul_add] at h2; omega
  have hsum_wt_ub : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (D : ℤ) * ((Cs.card : ℤ) - 1) := by
    have h1 : ∑ C ∈ Cs, wt C ≤ α * (crossEdges G S Y).card + β * (crossEdges G T Y).card := by
      dsimp only [wt]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1' := Nat.mul_le_mul_left α hsum_CS
      have h2' := Nat.mul_le_mul_left β hsum_CT
      omega
    have h1z : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (α : ℤ) * (crossEdges G S Y).card + (β : ℤ) * (crossEdges G T Y).card := by
      exact_mod_cast h1
    have hD0 : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
    change (α : ℤ) * (crossEdges G S Y).card + (β : ℤ) * (crossEdges G T Y).card ≤ (D : ℤ) * lovaszA G α β S T at hA_ineq
    nlinarith only [h1z, hA_ineq, hA_le, hD0]
  have hsum_wt_lb : 2 * α * Small.card + D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs, wt C := by
    have hsplit : ∑ C ∈ Cs, wt C = ∑ C ∈ Small, wt C + ∑ C ∈ Cs \ Small, wt C := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
    have h1 : 2 * α * Small.card ≤ ∑ C ∈ Small, wt C := by
      calc 2 * α * Small.card = ∑ _C ∈ Small, (2 * α) := by simp [mul_comm]
        _ ≤ ∑ C ∈ Small, wt C := Finset.sum_le_sum (fun C hC => hwt_ge C (Finset.mem_filter.mp hC).1)
    have h2 : D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs \ Small, wt C := by
      have hcard : (Cs \ Small).card = Cs.card - Small.card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun C => wt C < D) Cs)
        change (Cs \ Small).card + Small.card = Cs.card at this; omega
      calc D * (Cs.card - Small.card) = ∑ _C ∈ Cs \ Small, D := by rw [← hcard]; simp [mul_comm]
        _ ≤ ∑ C ∈ Cs \ Small, wt C := Finset.sum_le_sum (fun C hC => by
            have hnot : ¬ (wt C < D) := fun h => (Finset.mem_sdiff.mp hC).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hC).1, h⟩)
            omega)
    omega
  have hsub_le : Small.card ≤ Cs.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hsum_wt_lb_z : (2 * α : ℤ) * (Small.card : ℤ) + (D : ℤ) * ((Cs.card : ℤ) - (Small.card : ℤ)) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by
    have hz : ((2 * α * Small.card + D * (Cs.card - Small.card) : ℕ) : ℤ) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by exact_mod_cast hsum_wt_lb
    zify [hsub_le] at hz; simpa [Nat.cast_sum] using hz
  have hDeq : (D : ℤ) = (α : ℤ) + (β : ℤ) := by dsimp only [D]; push_cast; ring
  have hcount_z : (D : ℤ) ≤ ((β : ℤ) - (α : ℤ)) * (Small.card : ℤ) := by nlinarith only [hsum_wt_ub, hsum_wt_lb_z, hDeq]
  have hα_lt_β : α < β := by
    by_contra hnot
    have hEq : α = β := by omega
    subst hEq; simp at hcount_z; omega
  have hSmall_count : D ≤ (β - α) * Small.card := by
    have hz : (D : ℤ) ≤ ((β - α : ℕ) : ℤ) * (Small.card : ℤ) := by zify [hle]; exact hcount_z
    exact_mod_cast hz
  refine ⟨hα_lt_β, Small.card, hSmall_count, ?_⟩
  have hSmall_card_ge : ∀ C ∈ Small, D + 1 ≤ C.card := by
    intro C hC
    have hCmem : C ∈ Cs := (Finset.mem_filter.mp hC).1
    have hwt : α * (crossEdges G C S).card + β * (crossEdges G C T).card < D := (Finset.mem_filter.mp hC).2
    have hbdry_lt : (crossEdges G C (Finset.univ \ C)).card < D := by
      rw [hbdry_eq C hCmem]
      have h1 : (crossEdges G C S).card ≤ α * (crossEdges G C S).card := Nat.le_mul_of_pos_left _ hα1
      have h2 : (crossEdges G C T).card ≤ β * (crossEdges G C T).card := Nat.le_mul_of_pos_left _ hβ1
      omega
    exact component_card_ge_of_boundary_lt G D C (hCs_ne C hCmem) (hCs_deg C hCmem) hbdry_lt
  have hdisj_STY : Disjoint (S ∪ T) (Small.biUnion id) := by
    rw [Finset.disjoint_left]; intro v hvST hvU
    rcases Finset.mem_biUnion.mp hvU with ⟨C, hC, hvC⟩
    exact (mem_sdiff.mp (hCs_sub C (Finset.mem_filter.mp hC).1 hvC)).2 hvST
  have hdeg_Small : Small.card * (D * (D + 1)) ≤ ∑ v ∈ Small.biUnion id, G.degree v := by
    rw [Finset.sum_biUnion (hCs_disj.subset (Finset.filter_subset _ _))]
    calc Small.card * (D * (D + 1)) = ∑ _C ∈ Small, D * (D + 1) := by simp
      _ ≤ ∑ C ∈ Small, ∑ v ∈ C, G.degree v := Finset.sum_le_sum (fun C hC => by
          have hCge := hSmall_card_ge C hC
          have hCmem : C ∈ Cs := (Finset.mem_filter.mp hC).1
          calc D * (D + 1) ≤ D * C.card := Nat.mul_le_mul_left D hCge
            _ = ∑ _v ∈ C, D := by simp [mul_comm]
            _ = ∑ v ∈ C, G.degree v := (Finset.sum_congr rfl (hCs_deg C hCmem)).symm)
  have hdeg_ST : 2 * Small.card ≤ ∑ v ∈ S ∪ T, G.degree v := by
    have h1 : 2 * Small.card ≤ ∑ C ∈ Small, ((crossEdges G C S).card + (crossEdges G C T).card) := by
      calc 2 * Small.card = ∑ _C ∈ Small, 2 := by simp [mul_comm]
        _ ≤ ∑ C ∈ Small, ((crossEdges G C S).card + (crossEdges G C T).card) :=
            Finset.sum_le_sum (fun C hC => hb_ge2 C (Finset.mem_filter.mp hC).1)
    have h2 : ∑ C ∈ Small, ((crossEdges G C S).card + (crossEdges G C T).card) ≤
        ∑ C ∈ Cs, ((crossEdges G C S).card + (crossEdges G C T).card) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 : (crossEdges G S Y).card + (crossEdges G T Y).card ≤ ∑ v ∈ S ∪ T, G.degree v := by
      rw [Finset.sum_union hST, sum_degree_partition G S T hST, sum_degree_partition G T S hST.symm]
      have hY : Finset.univ \ (T ∪ S) = Y := by simp [Y, Finset.union_comm]
      rw [hY]; dsimp only [Y]; omega
    rw [Finset.sum_add_distrib] at h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
    omega
  have htot : ∑ v ∈ (S ∪ T) ∪ Small.biUnion id, G.degree v ≤ 2 * G.edgeSet.ncard := by
    have hhand : ∑ v : Fin N, G.degree v = 2 * G.edgeSet.ncard := by
      rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset]
    rw [← hhand]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_union hdisj_STY] at htot
  dsimp only [D] at hdeg_Small ⊢
  nlinarith only [hdeg_Small, hdeg_ST, htot]

/-- Symmetric version of `lovasz_even_D_dichotomy` (no `α ≤ β` assumption). -/
theorem lovasz_even_D_dichotomy_symm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hα_odd : Odd α) (hβ_odd : Odd β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hnoCol : ¬ HasABColoring G α β) :
    (∃ C : G.ConnectedComponent, IsOddDRegComp G (α + β) C) ∨
    (α ≠ β ∧ ∃ k : ℕ, α + β ≤ (max α β - min α β) * k ∧ k * ((α + β) * (α + β + 1) + 2) ≤ 2 * G.edgeSet.ncard) := by
  by_cases hle : α ≤ β
  · rcases lovasz_even_D_dichotomy G α β hα1 hβ1 hα_odd hβ_odd hle hdeg hnoCol with h1 | ⟨hlt, k, hk1, hk2⟩
    · exact Or.inl h1
    · right; refine ⟨by omega, k, ?_, hk2⟩
      rw [max_eq_right hle, min_eq_left hle]; exact hk1
  · have hle' : β ≤ α := by omega
    have hnoCol' : ¬ HasABColoring G β α := fun h => hnoCol ((hasABColoring_comm G α β).mpr h)
    rcases lovasz_even_D_dichotomy G β α hβ1 hα1 hβ_odd hα_odd hle' (fun v => by have := hdeg v; omega) hnoCol' with h1 | ⟨hlt, k, hk1, hk2⟩
    · left; rcases h1 with ⟨C, hC⟩; exact ⟨C, by rw [add_comm]; exact hC⟩
    · right; refine ⟨by omega, k, ?_, ?_⟩
      · rw [max_eq_left hle', min_eq_right hle', add_comm]; exact hk1
      · rw [add_comm α β]; exact hk2

/-- **Even-$D$ Component-Peeling Decomposition**:
Let `IsoC` be the set of all `D`-regular odd-order components of `G`, and `H = compSubgraph G (univ \ IsoC)`.
Then EITHER `HasABColoring H α β`, OR `α ≠ β` and `2 * H.edgeSet.ncard ≥ k * (D * (D + 1) + 2)`
with `D ≤ (max α β - min α β) * k`! -/
theorem even_D_peel_decomposition {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hα_odd : Odd α) (hβ_odd : Odd β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β) :
    let IsoC := Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G (α + β) C)
    let H := compSubgraph G (Finset.univ \ IsoC)
    HasABColoring H α β ∨
      (α ≠ β ∧ ∃ k : ℕ, α + β ≤ (max α β - min α β) * k ∧ k * ((α + β) * (α + β + 1) + 2) ≤ 2 * H.edgeSet.ncard) := by
  classical
  intro IsoC H
  by_cases hcol : HasABColoring H α β
  · exact Or.inl hcol
  · right
    have hHdeg : ∀ v : Fin N, H.degree v ≤ α + β := fun v =>
      le_trans (Finset.card_le_card (fun w hw => by rw [mem_neighborFinset] at hw ⊢; exact (compSubgraph_le G _) hw)) (hdeg v)
    rcases lovasz_even_D_dichotomy_symm H α β hα1 hβ1 hα_odd hβ_odd hHdeg hcol with ⟨K, hK⟩ | hCaseA
    · exfalso
      obtain ⟨v, hv⟩ := K.exists_rep
      have hvK : v ∈ K.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hv
      have hdegv : H.degree v = α + β := hK.2 v hvK
      have hv_pos : 0 < (H.neighborFinset v).card := by rw [H.card_neighborFinset_eq_degree]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hv_pos
      have hv_notIso : G.connectedComponentMk v ∉ IsoC :=
        (Finset.mem_sdiff.mp ((mem_neighborFinset _ _ _).mp hw).2).2
      have hK_eq : K.supp = (G.connectedComponentMk v).supp := by
        ext z; simp only [ConnectedComponent.mem_supp_iff]
        constructor
        · intro hz; exact ConnectedComponent.eq.mpr ((ConnectedComponent.eq.mp (hz.trans hv.symm)).mono (compSubgraph_le G _))
        · intro hz
          obtain ⟨p⟩ := ConnectedComponent.eq.mp hz
          have hwalk : ∀ {a b : Fin N} (q : G.Walk a b), a ∈ K.supp → b ∈ K.supp := by
            intro a b q; induction q with
            | nil => exact id
            | @cons a b c hab _ ihq =>
              intro ha
              have h1 := hK.2 a ha; have h2 := hdeg a
              have hnb : H.neighborFinset a = G.neighborFinset a :=
                Finset.eq_of_subset_of_card_le
                  (fun y hy => by rw [mem_neighborFinset] at hy ⊢; exact (compSubgraph_le G _) hy)
                  (by rw [H.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]; omega)
              have hab' : H.Adj a b := (mem_neighborFinset _ _ _).mp (hnb.symm ▸ (mem_neighborFinset _ _ _).mpr hab)
              exact ihq (by rw [ConnectedComponent.mem_supp_iff] at ha ⊢; exact (ConnectedComponent.eq.mpr hab'.reachable.symm).trans ha)
          have hz' := hwalk p.reverse hvK
          rw [ConnectedComponent.mem_supp_iff] at hz'; exact hz'
      apply hv_notIso
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK_eq ▸ hK.1, fun z hz => ?_⟩
      rw [← hK_eq] at hz
      have h1 := hK.2 z hz; have h2 := hdeg z
      have h3 : H.degree z ≤ G.degree z :=
        Finset.card_le_card (fun y hy => by rw [mem_neighborFinset] at hy ⊢; exact (compSubgraph_le G _) hy)
      omega
    · exact hCaseA

/-! ### Part 3: Universal Strategy 1 & Strategy 2 Coloring Obstructions (ALL `s, t ≥ 1`) -/

/-- Helper: if `F = compSubgraph G I ⊔ R_H` where `R_H ≤ compSubgraph G (univ \ I)` has `Δ(R_H) ≤ d - 1`,
then the number of `d`-stars in any `starForest s seq` contained in `F` is at most
`∑ C ∈ I, C.supp.ncard / (d + 1)`. -/
lemma top_stars_le_comp_capacity {N s d : ℕ} (G R_H : SimpleGraph (Fin N)) [DecidableRel R_H.Adj]
    (I : Finset G.ConnectedComponent) (seq : Fin s → ℕ)
    (hd : 1 ≤ d)
    (hRH_le : R_H ≤ compSubgraph G (Finset.univ \ I))
    (hRH_deg : ∀ v : Fin N, R_H.degree v ≤ d - 1)
    (hcont : (starForest s seq).IsContained (compSubgraph G I ⊔ R_H)) :
    (Finset.univ.filter (fun i : Fin s => seq i = d)).card ≤ ∑ C ∈ I, C.supp.ncard / (d + 1) := by
  classical
  obtain ⟨c⟩ := hcont
  let Top := Finset.univ.filter (fun i : Fin s => seq i = d)
  let compOf : Fin s → G.ConnectedComponent := fun i => G.connectedComponentMk (c ⟨i, 0⟩)
  have hTop_in_I : ∀ i ∈ Top, compOf i ∈ I := by
    intro i hi
    have hdi : seq i = d := (Finset.mem_filter.mp hi).2
    by_contra hnotI
    have hsub : (Finset.univ : Finset (Fin (seq i))).image (fun l => c ⟨i, l.succ⟩) ⊆ R_H.neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      rcases c.toHom.map_rel (starForest_adj_center_leaf i l) with hI | hR
      · exact absurd hI.2 hnotI
      · exact hR
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hcard
    · simp only [Finset.card_univ, Fintype.card_fin, R_H.card_neighborFinset_eq_degree] at hcard
      have := hRH_deg (c ⟨i, 0⟩); omega
    · intro l₁ l₂ h; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hcap : ∀ C ∈ I, (Top.filter (fun i => compOf i = C)).card ≤ C.supp.ncard / (d + 1) := by
    intro C _
    let S_C := Top.filter (fun i => compOf i = C)
    let Dom : Finset (Σ i : Fin s, Fin (seq i + 1)) := S_C.sigma (fun _ => Finset.univ)
    have hsub : Dom.image c ⊆ C.supp.toFinset := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨i, k⟩, hx, rfl⟩
      have hiC : compOf i = C := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
      rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff, ← hiC]
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := Fin.ext hk0; subst hk; rfl
      · have hadj := c.toHom.map_rel (starForest_adj_center_leaf i ⟨k.val - 1, by have := k.isLt; omega⟩)
        have hsucc : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin (seq i)).succ = k := Fin.ext (by dsimp; omega)
        rw [hsucc] at hadj
        have hG : G.Adj (c ⟨i, 0⟩) (c ⟨i, k⟩) := hadj.elim (fun h => h.1) (fun h => (hRH_le h).1)
        exact ConnectedComponent.eq.mpr hG.reachable.symm
    have h1 := Finset.card_le_card hsub
    have hinj : Function.Injective (fun x : Σ i : Fin s, Fin (seq i + 1) => c x) := fun x y h => c.injective h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_sigma, ← Set.ncard_eq_toFinset_card'] at h1
    have hsum : ∑ i ∈ S_C, (Finset.univ : Finset (Fin (seq i + 1))).card = S_C.card * (d + 1) := by
      calc ∑ i ∈ S_C, (Finset.univ : Finset (Fin (seq i + 1))).card
          = ∑ i ∈ S_C, (seq i + 1) := by simp
        _ = ∑ _i ∈ S_C, (d + 1) := Finset.sum_congr rfl (fun i hi => by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; omega)
        _ = S_C.card * (d + 1) := by simp
    rw [hsum] at h1
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have hpart : Top.card = ∑ C ∈ I, (Top.filter (fun i => compOf i = C)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hi => ⟨compOf i, hTop_in_I i hi, hi, rfl⟩, fun ⟨_, _, hi, _⟩ => hi⟩
    · intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  exact Finset.sum_le_sum hcap

/-- **Strategy 1 Contradiction (ALL `s, t ≥ 1`)**:
If `H = compSubgraph G (univ \ IsoC)` admits an `(n 0 - 1, m 0 - 1)`-edge-coloring and `IsoC`
can be partitioned into `I ⊆ IsoC` and `IsoC \ I` with top-star capacities `≤ p - 1` and `≤ q - 1`,
then `¬ Arrows G (starForest s n) (starForest t m)`. -/
theorem even_D_strategy1_contradiction {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn0 : 2 ≤ n ⟨0, hs⟩) (hm0 : 2 ≤ m ⟨0, ht⟩)
    (IsoC I : Finset G.ConnectedComponent) (hI_sub : I ⊆ IsoC)
    (hHcol : HasABColoring (compSubgraph G (Finset.univ \ IsoC)) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1))
    (hcapR : ∑ C ∈ I, C.supp.ncard / (n ⟨0, hs⟩ + 1) < (Finset.univ.filter (fun i : Fin s => n i = n ⟨0, hs⟩)).card)
    (hcapB : ∑ C ∈ IsoC \ I, C.supp.ncard / (m ⟨0, ht⟩ + 1) < (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card) :
    ¬ Arrows G (starForest s n) (starForest t m) := by
  classical
  obtain ⟨R_H, hRH_le, hRH_deg, hBH_deg⟩ := hHcol
  let R : SimpleGraph (Fin N) := compSubgraph G I ⊔ R_H
  have hRle : R ≤ G := sup_le (compSubgraph_le G I) (le_trans hRH_le (compSubgraph_le G _))
  intro hArr
  rcases hArr R hRle with hred | hblue
  · have hRH_le' : R_H ≤ compSubgraph G (Finset.univ \ I) := fun x y hxy =>
      ⟨(hRH_le hxy).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hI => (Finset.mem_sdiff.mp (hRH_le hxy).2).2 (hI_sub hI)⟩⟩
    have h1 := top_stars_le_comp_capacity G R_H I n (by omega) hRH_le' hRH_deg hred
    omega
  · let B_H : SimpleGraph (Fin N) := compSubgraph G (Finset.univ \ IsoC) \ R_H
    have hB_le : (G \ R) ≤ compSubgraph G (IsoC \ I) ⊔ B_H := by
      intro x y ⟨hG, hnotR⟩
      by_cases hxIso : G.connectedComponentMk x ∈ IsoC
      · left; exact ⟨hG, Finset.mem_sdiff.mpr ⟨hxIso, fun hI => hnotR (Or.inl ⟨hG, hI⟩)⟩⟩
      · right; exact ⟨⟨hG, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxIso⟩⟩, fun hRH => hnotR (Or.inr hRH)⟩
    have hblue' : (starForest t m).IsContained (compSubgraph G (IsoC \ I) ⊔ B_H) := by
      obtain ⟨c⟩ := hblue; exact ⟨⟨⟨c, fun h => hB_le (c.toHom.map_rel h)⟩, c.injective⟩⟩
    have hBH_le' : B_H ≤ compSubgraph G (Finset.univ \ (IsoC \ I)) := fun x y hxy =>
      ⟨hxy.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hJ => (Finset.mem_sdiff.mp hxy.1.2).2 (Finset.mem_sdiff.mp hJ).1⟩⟩
    have h1 := top_stars_le_comp_capacity G B_H (IsoC \ I) m (by omega) hBH_le' hBH_deg hblue'
    omega

/-- **Strategy 2 Contradiction (ALL `s, t ≥ 1`)**:
Coloring `I ⊆ IsoC` plus any `eHR ≤ e(H)` edges of `H = compSubgraph G (univ \ IsoC)` red,
and the rest blue, yields a contradiction whenever red fails vertex/edge count for `F(s, n)`
and blue fails vertex/edge count for `F(t, m)`. -/
theorem even_D_strategy2_contradiction {N s t : ℕ}
    (G : SimpleGraph (Fin N)) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (IsoC I : Finset G.ConnectedComponent) (_hI_sub : I ⊆ IsoC)
    (eHR : ℕ) (heHR : eHR ≤ (compSubgraph G (Finset.univ \ IsoC)).edgeSet.ncard)
    (hRed : (∑ C ∈ I, C.supp.ncard) + 2 * eHR < ∑ i : Fin s, (n i + 1) ∨
      (compSubgraph G I).edgeSet.ncard + eHR < ∑ i : Fin s, n i)
    (hBlue : (∑ C ∈ IsoC \ I, C.supp.ncard) + 2 * ((compSubgraph G (Finset.univ \ IsoC)).edgeSet.ncard - eHR) < ∑ j : Fin t, (m j + 1) ∨
      (compSubgraph G (IsoC \ I)).edgeSet.ncard + ((compSubgraph G (Finset.univ \ IsoC)).edgeSet.ncard - eHR) < ∑ j : Fin t, m j) :
    ¬ Arrows G (starForest s n) (starForest t m) := by
  let H := compSubgraph G (Finset.univ \ IsoC)
  have hcard : eHR ≤ H.edgeFinset.card := by rw [← Set.ncard_coe_finset, H.coe_edgeFinset]; exact heHR
  obtain ⟨ER, hER_sub, hER_card⟩ := Finset.exists_subset_card_eq hcard
  let HR : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (ER : Set (Sym2 (Fin N)))
  have hHR_adj : ∀ u v : Fin N, HR.Adj u v ↔ s(u, v) ∈ ER := by
    intro u v; simp only [HR, fromEdgeSet_adj, Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, H.ne_of_adj (mem_edgeFinset.mp (hER_sub h))⟩⟩
  have hHR_le : HR ≤ H := fun u v h => mem_edgeFinset.mp (hER_sub ((hHR_adj u v).mp h))
  have hHR_edges : HR.edgeSet.ncard = eHR := by
    have hEq : HR.edgeSet = (ER : Set (Sym2 (Fin N))) := by
      ext e; induction e using Sym2.ind with | _ u v => rw [mem_edgeSet, Finset.mem_coe, hHR_adj]
    rw [hEq, Set.ncard_coe_finset, hER_card]
  have hnoniso_le_twice : ∀ (F : SimpleGraph (Fin N)),
      (Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v)).card ≤ 2 * F.edgeSet.ncard := by
    intro F
    have hhand := F.sum_degrees_eq_twice_card_edges
    have h1 : (Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v)).card ≤ ∑ v : Fin N, F.degree v := by
      calc (Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v)).card
          = ∑ _v ∈ Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v), 1 := by simp
        _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v), F.degree v :=
            Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
        _ ≤ ∑ v : Fin N, F.degree v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [← Set.ncard_coe_finset F.edgeFinset, F.coe_edgeFinset] at hhand; omega
  let R : SimpleGraph (Fin N) := compSubgraph G I ⊔ HR
  have hRle : R ≤ G := sup_le (compSubgraph_le G I) (le_trans hHR_le (compSubgraph_le G _))
  intro hArr
  rcases hArr R hRle with hred | hblue
  · rcases hRed with hV | hE
    · have h1 := starForest_noniso_card_le hn1 hred
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R.degree v) ⊆
          Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G I).degree v) ∪
          Finset.univ.filter (fun v : Fin N => 1 ≤ HR.degree v) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← R.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        rcases (mem_neighborFinset _ _ _).mp hw with hI | hHR'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← (compSubgraph G I).card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hI⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← HR.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hHR'⟩⟩)
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_union_le (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G I).degree v))
        (Finset.univ.filter (fun v : Fin N => 1 ≤ HR.degree v))
      have h4 := compSubgraph_noniso_le G I
      have h5 : (Finset.univ.filter (fun v : Fin N => 1 ≤ HR.degree v)).card ≤ 2 * HR.edgeSet.ncard := by
        convert hnoniso_le_twice HR
      omega
    · have h1 := starForest_edgeSet_ncard_le hred
      have hunion : R.edgeSet ⊆ (compSubgraph G I).edgeSet ∪ HR.edgeSet := by
        intro e he; induction e using Sym2.ind with | _ u v =>
          rw [mem_edgeSet] at he; exact he.elim (fun h => Or.inl h) (fun h => Or.inr h)
      have h2 := le_trans (Set.ncard_le_ncard hunion (Set.toFinite _)) (Set.ncard_union_le _ _)
      omega
  · let HB : SimpleGraph (Fin N) := H \ HR
    have hHB_edges : HB.edgeSet.ncard = H.edgeSet.ncard - eHR := by
      have hdisj : Disjoint HB.edgeSet HR.edgeSet := by
        rw [Set.disjoint_left]; intro e h1 h2; induction e using Sym2.ind with | _ u v => exact h1.2 h2
      have hunion : HB.edgeSet ∪ HR.edgeSet = H.edgeSet := by
        ext e; induction e using Sym2.ind with | _ u v =>
          simp only [Set.mem_union, mem_edgeSet, HB, sdiff_adj]
          exact ⟨fun h => h.elim And.left (fun hr => hHR_le hr), fun hh => by by_cases hr : HR.Adj u v; exact Or.inr hr; exact Or.inl ⟨hh, hr⟩⟩
      have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      rw [hunion, hHR_edges] at hsum; omega
    change HB.edgeSet.ncard = (compSubgraph G (Finset.univ \ IsoC)).edgeSet.ncard - eHR at hHB_edges
    have hB_le : (G \ R) ≤ compSubgraph G (IsoC \ I) ⊔ HB := by
      intro x y ⟨hG, hnotR⟩
      by_cases hxIso : G.connectedComponentMk x ∈ IsoC
      · left; exact ⟨hG, Finset.mem_sdiff.mpr ⟨hxIso, fun hI => hnotR (Or.inl ⟨hG, hI⟩)⟩⟩
      · right; exact ⟨⟨hG, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxIso⟩⟩, fun hHR' => hnotR (Or.inr hHR')⟩
    have hblue' : (starForest t m).IsContained (compSubgraph G (IsoC \ I) ⊔ HB) := by
      obtain ⟨c⟩ := hblue; exact ⟨⟨⟨c, fun h => hB_le (c.toHom.map_rel h)⟩, c.injective⟩⟩
    rcases hBlue with hV | hE
    · have h1 := starForest_noniso_card_le hm1 hblue'
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G (IsoC \ I) ⊔ HB).degree v) ⊆
          Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G (IsoC \ I)).degree v) ∪
          Finset.univ.filter (fun v : Fin N => 1 ≤ HB.degree v) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← (compSubgraph G (IsoC \ I) ⊔ HB).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        rcases (mem_neighborFinset _ _ _).mp hw with hJ | hHB'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← (compSubgraph G (IsoC \ I)).card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hJ⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← HB.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hHB'⟩⟩)
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_union_le (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G (IsoC \ I)).degree v))
        (Finset.univ.filter (fun v : Fin N => 1 ≤ HB.degree v))
      have h4 := compSubgraph_noniso_le G (IsoC \ I)
      have h5 : (Finset.univ.filter (fun v : Fin N => 1 ≤ HB.degree v)).card ≤ 2 * HB.edgeSet.ncard := by
        convert hnoniso_le_twice HB
      have h1' : ∑ j : Fin t, (m j + 1) ≤ (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G (IsoC \ I) ⊔ HB).degree v)).card := by
        convert h1
      omega
    · have h1 := starForest_edgeSet_ncard_le hblue'
      have hunion : (compSubgraph G (IsoC \ I) ⊔ HB).edgeSet ⊆ (compSubgraph G (IsoC \ I)).edgeSet ∪ HB.edgeSet := by
        intro e he; induction e using Sym2.ind with | _ u v =>
          rw [mem_edgeSet] at he; exact he.elim (fun h => Or.inl h) (fun h => Or.inr h)
      have h2 := le_trans (Set.ncard_le_ncard hunion (Set.toFinite _)) (Set.ncard_union_le _ _)
      omega

end GeneralLovaszParity

end Erdos561
