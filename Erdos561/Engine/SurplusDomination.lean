module

public import Mathlib.Tactic.FieldSimp
public import Erdos561.Core.GallaiEdmonds
public import Erdos561.Engine.Domination

@[expose] public section

/-!
# Universal Surplus-Domination Theorem (ALL $D \ge 3$ to $\infty$)

This module proves the **Universal Surplus-Domination Theorem**, combining `Domination.lean` (`ore_domination_le_half`,
`small_comp_domination`, `weighted_finset_domination`), `GallaiEdmonds.lean`
(`exists_tutte_berge_barrier`), and elementary componentwise / `T`-assisted domination:

Given any graph `G` on `Fin N`, `D ≥ 4`, a connected vertex subset `K ⊆ Fin N` of odd
cardinality `K.card = 2 * w + 1` with `∀ v ∈ K, degIn G K v ≤ D` and internal deficit
`b := ∑ v ∈ K, (D - degIn G K v) ≤ D - 1`, and any boundary-active subset `R_bdry ⊆ K`
with `∀ v ∈ R_bdry, degIn G K v < D`:
Let `H₁` be the subgraph induced on `K \ R_bdry` and `d₀ := (K \ R_bdry).card - 2 * matchingNum H₁`.
Then:
1. **`usd_general`** (ALL `D ≥ 4` to `∞`):
   `(D - b) / 2 + (w - domNumOn G K) ≥ d₀`.
2. **`usd_D4`** (`D = 4`):
   `w - domNumOn G K ≥ d₀`.
3. **`usd_D4_b0_ge2`** (`D = 4, b = 0, d₀ ≥ 2`):
   `w - domNumOn G K ≥ (5 * d₀) / 2`.
-/

namespace Erdos561

open SimpleGraph Finset

section SurplusDomination
open Classical

/-! ### Part 1: Elementary Connectedness, Internal Subgraphs, and Convex Weighted Domination -/

/-- Elementary Finset connectedness of `G` on `K`: every nontrivial bipartition of `K` has a crossing edge. -/
def IsConnOn {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) : Prop :=
  ∀ A B : Finset (Fin N), A ∪ B = K → Disjoint A B → A.Nonempty → B.Nonempty →
    ∃ u ∈ A, ∃ v ∈ B, G.Adj u v

/-- Internal induced subgraph of `G` on vertex set `S ⊆ Fin N` (vertices outside `S` are isolated). -/
def inducedOn {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun v ⟨_, _, h⟩ => G.loopless.irrefl v h⟩

lemma inducedOn_adj {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (u v : Fin N) :
    (inducedOn G S).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := Iff.rfl

/-- Parity of internal degree sum: `∑ v ∈ S, degIn G S v` is always even (handshake lemma on `inducedOn G S`). -/
lemma even_sum_degIn {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) :
    Even (∑ v ∈ S, degIn G S v) := by
  let H := inducedOn G S
  have hdeg_in : ∀ v ∈ S, H.degree v = degIn G S v := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold degIn
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, H, inducedOn_adj, hv]
  have hdeg_out : ∀ v ∉ S, H.degree v = 0 := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw; exact hv hw.1
  have hsum_all : ∑ v : Fin N, H.degree v = ∑ v ∈ S, degIn G S v := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => hdeg_out v hv)]
    exact Finset.sum_congr rfl (fun v hv => hdeg_in v hv)
  rw [← hsum_all, SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

/-- Parity of internal deficit `b = ∑ v ∈ S, (D - degIn G S v)`: `D * |S| - b` is even. -/
lemma deficit_parity {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N))
    (hdeg : ∀ v ∈ S, degIn G S v ≤ D) :
    Even (D * S.card - ∑ v ∈ S, (D - degIn G S v)) ∧
    ∑ v ∈ S, (D - degIn G S v) ≤ D * S.card := by
  have hadd : ∑ v ∈ S, degIn G S v + ∑ v ∈ S, (D - degIn G S v) = D * S.card := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∑ v ∈ S, (degIn G S v + (D - degIn G S v)) = ∑ _v ∈ S, D :=
      Finset.sum_congr rfl (fun v hv => Nat.add_sub_of_le (hdeg v hv))
    rw [h1, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : ∑ v ∈ S, (D - degIn G S v) ≤ D * S.card := by omega
  have hsub : D * S.card - ∑ v ∈ S, (D - degIn G S v) = ∑ v ∈ S, degIn G S v := by omega
  rw [hsub]
  exact ⟨even_sum_degIn G S, hle⟩

/-- Any vertex set `S` with `degIn ≤ D` and `b := ∑ (D - degIn) < D` (and `S.Nonempty`) has `D + 1 ≤ S.card`! -/
lemma card_ge_succ_of_deficit_lt {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N))
    (hne : S.Nonempty) (hdeg : ∀ v ∈ S, degIn G S v ≤ D)
    (hb : ∑ v ∈ S, (D - degIn G S v) < D) :
    D + 1 ≤ S.card := by
  by_contra hlt; push Not at hlt
  have hc1 : 1 ≤ S.card := Finset.card_pos.mpr hne
  have hdeg_le_c : ∀ v ∈ S, degIn G S v ≤ S.card - 1 := by
    intro v hv
    have hsub : nbrIn G S v ⊆ S.erase v := by
      intro w hw; simp only [nbrIn, Finset.mem_filter] at hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv] at hc
    exact hc
  have hdef_ge : ∀ v ∈ S, D + 1 - S.card ≤ D - degIn G S v := by
    intro v hv; have := hdeg_le_c v hv; have := hdeg v hv; omega
  have hsum_ge : S.card * (D + 1 - S.card) ≤ ∑ v ∈ S, (D - degIn G S v) := by
    calc S.card * (D + 1 - S.card) = ∑ _v ∈ S, (D + 1 - S.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ S, (D - degIn G S v) := Finset.sum_le_sum hdef_ge
  have hquad : D ≤ S.card * (D + 1 - S.card) := by
    have h1 : (S.card - 1) * (D - S.card) ≥ 0 := Nat.zero_le _
    zify [hc1, (show S.card ≤ D by omega), (show S.card ≤ D + 1 by omega)] at h1 ⊢
    nlinarith
  omega

/-- Pure-`ℕ` convexity step for weighted domination:
for `0 < a < m`, `b ≤ D`, and `x_v ≤ D` with `∑ x_v = b` (`K.Nonempty`),
`∑ v ∈ K, (m - a)^(D + 1 - x_v) * m^(x_v) ≤ (K.card - 1) * (m - a)^(D + 1) + (m - a)^(D + 1 - b) * m^b`. -/
lemma sum_pow_convex_le {α : Type*} (K : Finset α) (hKne : K.Nonempty)
    (D a m b : ℕ) (ha : a < m) (hb : b ≤ D)
    (x : α → ℕ) (hx_sum : ∑ v ∈ K, x v = b) :
    ∑ v ∈ K, (m - a) ^ (D + 1 - x v) * m ^ (x v) ≤
      (K.card - 1) * (m - a) ^ (D + 1) + (m - a) ^ (D + 1 - b) * m ^ b := by
  -- 2-element convexity: for p + q ≤ D, f(p) + f(q) ≤ f(0) + f(p + q) where f(t) = (m-a)^(D+1-t) * m^t!
  have hpair : ∀ p q : ℕ, p + q ≤ D →
      (m - a) ^ (D + 1 - p) * m ^ p + (m - a) ^ (D + 1 - q) * m ^ q ≤
      (m - a) ^ (D + 1) + (m - a) ^ (D + 1 - (p + q)) * m ^ (p + q) := by
    intro p q hpq
    set r := m - a
    have hrm : r ≤ m := Nat.sub_le m a
    have hrp : r ^ p ≤ m ^ p := Nat.pow_le_pow_left hrm p
    have hrq : r ^ q ≤ m ^ q := Nat.pow_le_pow_left hrm q
    -- Factor out r^(D + 1 - p - q):
    -- LHS = r^(D+1-p-q) * (r^q * m^p + r^p * m^q)
    -- RHS = r^(D+1-p-q) * (r^p * r^q + m^p * m^q)
    -- And (m^p - r^p) * (m^q - r^q) ≥ 0 <=> r^q * m^p + r^p * m^q ≤ r^p * r^q + m^p * m^q!
    have hprod : r ^ q * m ^ p + r ^ p * m ^ q ≤ r ^ p * r ^ q + m ^ p * m ^ q := by
      zify at hrp hrq ⊢
      nlinarith
    have hmul := Nat.mul_le_mul_left (r ^ (D + 1 - (p + q))) hprod
    have h1 : r ^ (D + 1 - (p + q)) * (r ^ q * m ^ p) = r ^ (D + 1 - p) * m ^ p := by
      rw [← mul_assoc, ← pow_add, show D + 1 - (p + q) + q = D + 1 - p by omega]
    have h2 : r ^ (D + 1 - (p + q)) * (r ^ p * m ^ q) = r ^ (D + 1 - q) * m ^ q := by
      rw [← mul_assoc, ← pow_add, show D + 1 - (p + q) + p = D + 1 - q by omega]
    have h3 : r ^ (D + 1 - (p + q)) * (r ^ p * r ^ q) = r ^ (D + 1) := by
      rw [← pow_add, ← pow_add, show D + 1 - (p + q) + (p + q) = D + 1 by omega]
    have h4 : r ^ (D + 1 - (p + q)) * (m ^ p * m ^ q) = r ^ (D + 1 - (p + q)) * m ^ (p + q) := by
      rw [← pow_add]
    rw [mul_add, mul_add, h1, h2, h3, h4] at hmul
    exact hmul
  -- Induction on K
  clear ha
  induction K using Finset.induction_on generalizing b with
  | empty => exact absurd hKne Finset.not_nonempty_empty
  | @insert u S hu ih =>
    by_cases hS : S.Nonempty
    · rw [Finset.sum_insert hu] at hx_sum ⊢
      set b' := ∑ v ∈ S, x v
      have hb' : b' ≤ D := by omega
      have hih := ih hS b' hb' rfl
      have hp := hpair (x u) b' (by omega)
      rw [Finset.card_insert_of_notMem hu]
      have hSc : 1 ≤ S.card := Finset.card_pos.mpr hS
      have hxb : x u + b' = b := hx_sum
      rw [hxb] at hp
      have hcard : S.card = (S.card - 1) + 1 := by omega
      calc (m - a) ^ (D + 1 - x u) * m ^ x u + ∑ v ∈ S, (m - a) ^ (D + 1 - x v) * m ^ x v
          ≤ (m - a) ^ (D + 1 - x u) * m ^ x u +
              ((S.card - 1) * (m - a) ^ (D + 1) + (m - a) ^ (D + 1 - b') * m ^ b') := by omega
        _ = (S.card - 1) * (m - a) ^ (D + 1) +
              ((m - a) ^ (D + 1 - x u) * m ^ x u + (m - a) ^ (D + 1 - b') * m ^ b') := by ring
        _ ≤ (S.card - 1) * (m - a) ^ (D + 1) +
              ((m - a) ^ (D + 1) + (m - a) ^ (D + 1 - b) * m ^ b) := by omega
        _ = S.card * (m - a) ^ (D + 1) + (m - a) ^ (D + 1 - b) * m ^ b := by
              conv_rhs => rw [hcard]
              rw [add_mul, one_mul]; ring
        _ = (S.card + 1 - 1) * (m - a) ^ (D + 1) + (m - a) ^ (D + 1 - b) * m ^ b := by simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp only [Finset.sum_insert (Finset.notMem_empty u), Finset.sum_empty, add_zero,
        Finset.card_insert_of_notMem (Finset.notMem_empty u), Finset.card_empty,
        Nat.sub_self, zero_mul, zero_add] at hx_sum ⊢
      rw [hx_sum]

/-- Concrete convex weighted domination bound (`weighted_finset_domination` + `sum_pow_convex_le`). -/
lemma weighted_dom_convex {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (hKne : K.Nonempty)
    (D a m b : ℕ) (ha1 : 1 ≤ a) (ha : a < m) (hb : b ≤ D)
    (hdeg : ∀ v ∈ K, degIn G K v ≤ D)
    (hb_eq : ∑ v ∈ K, (D - degIn G K v) = b) :
    domNumOn G K * m ^ (D + 1) ≤
      K.card * a * m ^ D + (K.card - 1) * (m - a) ^ (D + 1) + (m - a) ^ (D + 1 - b) * m ^ b := by
  have hwf := weighted_finset_domination G K hdeg ha1 ha
  have hconv := sum_pow_convex_le K hKne D a m b ha hb (fun v => D - degIn G K v) hb_eq
  have hsum_eq : ∑ v ∈ K, (m - a) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) =
      ∑ v ∈ K, (m - a) ^ (D + 1 - (D - degIn G K v)) * m ^ (D - degIn G K v) := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have := hdeg v hv
    rw [show D + 1 - (D - degIn G K v) = degIn G K v + 1 by omega]
  rw [hsum_eq] at hwf
  omega

/-- Universal `D ≥ 11` linear domination bound (from `p = 1/4`):
`10 * domNumOn G K ≤ 3 * K.card + 5` (hence `5 * (w - domNumOn G K) ≥ K.card - 5`)! -/
lemma dom_le_three_tenths_of_ge11 {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hKne : K.Nonempty) (D b : ℕ) (hD : 11 ≤ D) (hb : b ≤ D - 2)
    (hdeg : ∀ v ∈ K, degIn G K v ≤ D)
    (hb_eq : ∑ v ∈ K, (D - degIn G K v) = b) :
    10 * domNumOn G K ≤ 3 * K.card + 5 := by
  have hwf := weighted_dom_convex G K hKne D 1 4 b (by omega) (by omega) (by omega) hdeg hb_eq
  -- Bound (4 - 1)^(D + 1) = 3^(D + 1) ≤ 4^(D + 1) / 20 for D ≥ 11: i.e. 20 * 3^(D + 1) ≤ 4^(D + 1)!
  have hpow34 : 20 * 3 ^ (D + 1) ≤ 4 ^ (D + 1) := by
    have hbase : 20 * 3 ^ 12 ≤ 4 ^ 12 := by norm_num
    have hstep : ∀ k : ℕ, 20 * 3 ^ (12 + k) ≤ 4 ^ (12 + k) := by
      intro k; induction k with
      | zero => simpa using hbase
      | succ k ih =>
        rw [show 12 + (k + 1) = (12 + k) + 1 by omega, pow_succ, pow_succ]
        have h1 : 20 * 3 ^ (12 + k) * 3 ≤ 4 ^ (12 + k) * 3 := Nat.mul_le_mul_right 3 ih
        have h2 : 4 ^ (12 + k) * 3 ≤ 4 ^ (12 + k) * 4 := Nat.mul_le_mul_left _ (by omega)
        linarith
    have heq : D + 1 = 12 + (D - 11) := by omega
    rw [heq]; exact hstep (D - 11)
  -- Bound 3^(D + 1 - b) * 4^b ≤ 3^3 * 4^(D - 2) = 27 * 4^(D - 2) and 2 * 27 * 4^(D - 2) ≤ 4^(D + 1)!
  have htail : 2 * (3 ^ (D + 1 - b) * 4 ^ b) ≤ 4 ^ (D + 1) := by
    have h1 : 3 ^ (D + 1 - b) * 4 ^ b ≤ 3 ^ 3 * 4 ^ (D - 2) := by
      have hdiff : D + 1 - b = 3 + (D - 2 - b) := by omega
      have hpow_le : 3 ^ (D - 2 - b) ≤ 4 ^ (D - 2 - b) := Nat.pow_le_pow_left (by omega) _
      calc 3 ^ (D + 1 - b) * 4 ^ b = 3 ^ 3 * (3 ^ (D - 2 - b) * 4 ^ b) := by rw [hdiff, pow_add]; ring
        _ ≤ 3 ^ 3 * (4 ^ (D - 2 - b) * 4 ^ b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
        _ = 3 ^ 3 * 4 ^ (D - 2) := by rw [← pow_add, show D - 2 - b + b = D - 2 by omega]
    have h2 : 4 ^ (D + 1) = 64 * 4 ^ (D - 2) := by
      rw [show D + 1 = (D - 2) + 3 by omega, pow_add]; ring
    have h3 : 2 * (3 ^ 3 * 4 ^ (D - 2)) ≤ 64 * 4 ^ (D - 2) := by
      have hc : 2 * 3 ^ 3 ≤ 64 := by norm_num
      calc 2 * (3 ^ 3 * 4 ^ (D - 2)) = (2 * 3 ^ 3) * 4 ^ (D - 2) := by ring
        _ ≤ 64 * 4 ^ (D - 2) := Nat.mul_le_mul_right _ hc
    omega
  have h4pos : 0 < 4 ^ (D + 1) := by positivity
  have h4D : 4 ^ (D + 1) = 4 * 4 ^ D := by rw [pow_succ]; ring
  have hmul : 10 * domNumOn G K * 4 ^ (D + 1) ≤ (3 * K.card + 5) * 4 ^ (D + 1) := by
    have h1 : 10 * (domNumOn G K * 4 ^ (D + 1)) ≤
        10 * (K.card * 1 * 4 ^ D + (K.card - 1) * 3 ^ (D + 1) + 3 ^ (D + 1 - b) * 4 ^ b) :=
      Nat.mul_le_mul_left 10 hwf
    have h2 : 10 * ((K.card - 1) * 3 ^ (D + 1)) ≤ K.card * (10 * 3 ^ (D + 1)) := by
      have : K.card - 1 ≤ K.card := Nat.sub_le _ _
      calc 10 * ((K.card - 1) * 3 ^ (D + 1)) = (K.card - 1) * (10 * 3 ^ (D + 1)) := by ring
        _ ≤ K.card * (10 * 3 ^ (D + 1)) := Nat.mul_le_mul_right _ this
    have h3 : 2 * (10 * domNumOn G K * 4 ^ (D + 1)) ≤ 2 * ((3 * K.card + 5) * 4 ^ (D + 1)) := by
      calc 2 * (10 * domNumOn G K * 4 ^ (D + 1))
          = 2 * (10 * (domNumOn G K * 4 ^ (D + 1))) := by ring
        _ ≤ 2 * (10 * (K.card * 1 * 4 ^ D + (K.card - 1) * 3 ^ (D + 1) + 3 ^ (D + 1 - b) * 4 ^ b)) :=
              Nat.mul_le_mul_left 2 h1
        _ = 5 * K.card * (4 * 4 ^ D) + 2 * (10 * ((K.card - 1) * 3 ^ (D + 1))) +
              10 * (2 * (3 ^ (D + 1 - b) * 4 ^ b)) := by ring
        _ ≤ 5 * K.card * 4 ^ (D + 1) + K.card * (20 * 3 ^ (D + 1)) + 10 * 4 ^ (D + 1) := by
              rw [← h4D]
              have h2' : 2 * (10 * ((K.card - 1) * 3 ^ (D + 1))) ≤ K.card * (20 * 3 ^ (D + 1)) := by
                have := Nat.mul_le_mul_left 2 h2; linarith
              have h3' := Nat.mul_le_mul_left 10 htail
              omega
        _ ≤ 5 * K.card * 4 ^ (D + 1) + K.card * 4 ^ (D + 1) + 10 * 4 ^ (D + 1) := by
              have := Nat.mul_le_mul_left K.card hpow34; omega
        _ = 2 * ((3 * K.card + 5) * 4 ^ (D + 1)) := by ring
    omega
  exact Nat.le_of_mul_le_mul_right hmul h4pos

/-! ### Part 2: Tutte–Berge Decomposition on `K \ R_bdry` and Component Accounting -/

/-- Component partition of `K \ T` induced by `inducedOn G (K \ T)`:
returns the list of vertex-set Finsets of connected components inside `K \ T`. -/
noncomputable def compsOf {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    Finset (Finset (Fin N)) :=
  let H := inducedOn G U
  (Finset.univ.filter (fun c : H.ConnectedComponent => ∃ v ∈ U, H.connectedComponentMk v = c)).image
    (fun c => Finset.univ.filter (fun v : Fin N => H.connectedComponentMk v = c))

/-- Apply `exists_tutte_berge_barrier` to `H₁ = inducedOn G (K \ R_bdry)` to obtain a barrier
`S ⊆ K \ R_bdry` and the exact partition `Cs := compsOf G (K \ (S ∪ R_bdry))` of `K \ (S ∪ R_bdry)`
whose odd-component count `m` satisfies `m = S.card + ((K \ R_bdry).card - 2 * matchingNum H₁)`! -/
lemma exists_tutte_barrier_on {N : ℕ} (G : SimpleGraph (Fin N)) (K R_bdry : Finset (Fin N))
    (hRK : R_bdry ⊆ K) :
    let H₁ := inducedOn G (K \ R_bdry)
    let d₀ := (K \ R_bdry).card - 2 * matchingNum H₁
    ∃ S : Finset (Fin N), S ⊆ K \ R_bdry ∧
      let T := S ∪ R_bdry
      let Cs := compsOf G (K \ T)
      (∀ C ∈ Cs, C.Nonempty ∧ C ⊆ K \ T) ∧
      (Cs : Set (Finset (Fin N))).PairwiseDisjoint id ∧
      Cs.biUnion id = K \ T ∧
      (∀ C ∈ Cs, ∀ u ∈ C, ∀ v ∈ K \ T, G.Adj u v → v ∈ C) ∧
      (∀ C ∈ Cs, 2 ≤ C.card → ∀ v ∈ C, ∃ u ∈ C, G.Adj v u) ∧
      (Cs.filter (fun C => Odd C.card)).card = S.card + d₀ ∧
      2 * matchingNum H₁ ≤ (K \ R_bdry).card := by
  intro H₁ d₀
  obtain ⟨A, hA_eq⟩ := exists_tutte_berge_barrier H₁
  -- Every vertex in A must be in K \ R_bdry (vertices outside K \ R_bdry are isolated in H₁!)
  have hA_sub : A ⊆ K \ R_bdry := by
    intro u huA
    by_contra hu_out
    have hdel : deleteVertexEdges H₁ u = H₁ := by
      ext x y; simp only [deleteVertexEdges, H₁, inducedOn_adj]
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, fun hx => hu_out (hx ▸ h.1), fun hy => hu_out (hy ▸ h.2.1)⟩
    have hdrop := matchingNum_deleteVertexEdges_of_mem_barrier H₁ A hA_eq u huA
    rw [hdel] at hdrop; omega
  let T := A ∪ R_bdry
  have hKT_eq : K \ T = (K \ R_bdry) \ A := by
    ext x; simp only [T, Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
  let H_sub := inducedOn G (K \ T)
  -- Establish basic properties of Cs = compsOf G (K \ T)
  let Cs := compsOf G (K \ T)
  have hcomp_in : ∀ c : H_sub.ConnectedComponent, (∃ v ∈ K \ T, H_sub.connectedComponentMk v = c) →
      Finset.univ.filter (fun v : Fin N => H_sub.connectedComponentMk v = c) ⊆ K \ T := by
    intro c ⟨v, hv, hvc⟩ u hu
    have huc := (Finset.mem_filter.mp hu).2
    have hreach : H_sub.Reachable v u := SimpleGraph.ConnectedComponent.exact (hvc.trans huc.symm)
    obtain ⟨p⟩ := hreach
    clear hvc huc hu
    induction p with
    | nil => exact hv
    | @cons x y z hxy _ ih => exact ih hxy.2.1
  have hCs_mem : ∀ C ∈ Cs, C.Nonempty ∧ C ⊆ K \ T := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨c, hc, rfl⟩
    have hc' := (Finset.mem_filter.mp hc).2
    obtain ⟨v, hv, hvc⟩ := hc'
    exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩⟩, hcomp_in c ⟨v, hv, hvc⟩⟩
  have hCs_disj : (Cs : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨c₂, _, rfl⟩
    have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro v hv1 hv2
    exact hcne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hCs_union : Cs.biUnion id = K \ T := by
    ext v; simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C, hC, hvC⟩; exact (hCs_mem C hC).2 hvC
    · intro hv
      let c := H_sub.connectedComponentMk v
      refine ⟨Finset.univ.filter (fun u => H_sub.connectedComponentMk u = c),
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv, rfl⟩⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hCs_closed : ∀ C ∈ Cs, ∀ u ∈ C, ∀ v ∈ K \ T, G.Adj u v → v ∈ C := by
    intro C hC u hu v hv hadj
    rcases Finset.mem_image.mp hC with ⟨c, _, rfl⟩
    have huKT : u ∈ K \ T := (hCs_mem _ hC).2 hu
    have huc := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hHadj : H_sub.Adj v u := ⟨hv, huKT, hadj.symm⟩
    exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hHadj)).trans huc
  have hCs_no_iso : ∀ C ∈ Cs, 2 ≤ C.card → ∀ v ∈ C, ∃ u ∈ C, G.Adj v u := by
    intro C hC hC2 v hv
    dsimp only [Cs, compsOf] at hC
    rcases Finset.mem_image.mp hC with ⟨c, _, rfl⟩
    have h1lt : 1 < (Finset.univ.filter (fun x : Fin N => H_sub.connectedComponentMk x = c)).card := by
      simpa [H_sub] using (show 1 < _ by omega)
    obtain ⟨w, hw, hwne⟩ := Finset.exists_mem_ne h1lt v
    have hvc := (Finset.mem_filter.mp hv).2
    have hwc := (Finset.mem_filter.mp hw).2
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hvc.trans hwc.symm)
    cases p with
    | nil => exact absurd rfl hwne
    | @cons x y z hxy _ =>
      have hyC : y ∈ Finset.univ.filter (fun u => H_sub.connectedComponentMk u = c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxy.symm)).trans hvc⟩
      exact ⟨y, hyC, hxy.2.2⟩
  -- Connect oddCompCount H₁ A to (Cs.filter (fun C => Odd C.card)).card!
  let G_A := ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).coe
  -- Every vertex outside K \ R_bdry is NOT in A (since A ⊆ K \ R_bdry) and is isolated in G_A!
  have hGA_adj : ∀ x y : ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts,
      G_A.Adj x y ↔ H_sub.Adj x.1 y.1 := by
    intro x y
    simp only [G_A, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
      SimpleGraph.Subgraph.top_adj, H₁, H_sub, inducedOn_adj, Finset.mem_coe, hKT_eq, Finset.mem_sdiff]
    have hx : x.1 ∉ A := x.2.2
    have hy : y.1 ∉ A := y.2.2
    tauto
  -- Partition G_A.ConnectedComponent into those inside K \ T and singletons outside K \ R_bdry
  have hodd_count : oddCompCount H₁ A = (Cs.filter (fun C => Odd C.card)).card + (N - (K \ R_bdry).card) := by
    let S_all : Finset G_A.ConnectedComponent := Finset.univ.filter (fun c => Odd c.supp.ncard)
    let P : G_A.ConnectedComponent → Prop := fun c => ∃ v ∈ K \ T, ∃ hv, G_A.connectedComponentMk ⟨v, hv⟩ = c
    have hsplit : S_all.card = (S_all.filter P).card + (S_all.filter (fun c => ¬ P c)).card :=
      (Finset.card_filter_add_card_filter_not P).symm
    -- Part 1: S_all.filter P bijects with Cs.filter (fun C => Odd C.card)
    let toSet : G_A.ConnectedComponent → Finset (Fin N) :=
      fun c => Finset.univ.filter (fun v => ∃ hv, G_A.connectedComponentMk ⟨v, hv⟩ = c)
    have hcard_toSet : ∀ c : G_A.ConnectedComponent, (toSet c).card = c.supp.ncard := by
      intro c
      have him : (Finset.univ.filter (fun x => x ∈ c.supp)).image Subtype.val = toSet c := by
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.ConnectedComponent.mem_supp_iff, toSet]
        exact ⟨fun ⟨⟨x, hx⟩, hxc, hxv⟩ => hxv ▸ ⟨hx, hxc⟩, fun ⟨hv, hvc⟩ => ⟨⟨v, hv⟩, hvc, rfl⟩⟩
      rw [← him, Finset.card_image_of_injective _ Subtype.val_injective]
      have hset : c.supp = ((Finset.univ.filter (fun x => x ∈ c.supp) : Finset _) : Set _) := by
        ext x; simp
      conv_rhs => rw [hset]
      rw [Set.ncard_coe_finset]
    have hreach_iff : ∀ (u v : Fin N) (hu : u ∈ ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts)
        (hv : v ∈ ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts),
        G_A.Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔ H_sub.Reachable u v := by
      have hfwd : ∀ (a b : ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts),
          G_A.Walk a b → H_sub.Reachable a.1 b.1 := by
        intro a b p; induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih => exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ((hGA_adj x y).mp hxy)) ih
      have hbwd : ∀ (a b : Fin N), H_sub.Walk a b →
          ∀ (ha : a ∈ ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts)
            (hb : b ∈ ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts),
            G_A.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b p; induction p with
        | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          intro hx hz
          have hy : y ∈ ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts := by
            have hyKT : y ∈ K \ T := hxy.2.1
            rw [hKT_eq, Finset.mem_sdiff] at hyKT
            exact ⟨trivial, hyKT.2⟩
          exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ((hGA_adj ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy)) (ih hy hz)
      intro u v hu hv
      exact ⟨fun ⟨p⟩ => hfwd _ _ p, fun ⟨p⟩ => hbwd _ _ p hu hv⟩
    have him1 : (S_all.filter P).image toSet = Cs.filter (fun C => Odd C.card) := by
      ext C; simp only [Finset.mem_image, Finset.mem_filter, S_all, Finset.mem_univ, true_and, P]
      constructor
      · rintro ⟨c, ⟨hodd, ⟨v, hvKT, hv, hvc⟩⟩, rfl⟩
        refine ⟨?_, by rw [hcard_toSet c]; exact hodd⟩
        refine Finset.mem_image.mpr ⟨H_sub.connectedComponentMk v,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hvKT, rfl⟩⟩, ?_⟩
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, toSet]
        constructor
        · intro hu_mk
          have huKT : u ∈ K \ T := hcomp_in (H_sub.connectedComponentMk v) ⟨v, hvKT, rfl⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_mk⟩)
          have hu : u ∈ ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts := by
            rw [hKT_eq, Finset.mem_sdiff] at huKT; exact ⟨trivial, huKT.2⟩
          refine ⟨hu, ?_⟩
          have hr := (hreach_iff u v hu hv).mpr (SimpleGraph.ConnectedComponent.exact hu_mk)
          exact (SimpleGraph.ConnectedComponent.sound hr).trans hvc
        · rintro ⟨hu, huc⟩
          have hr := (hreach_iff u v hu hv).mp (SimpleGraph.ConnectedComponent.exact (huc.trans hvc.symm))
          exact SimpleGraph.ConnectedComponent.sound hr
      · rintro ⟨hCCs, hodd⟩
        rcases Finset.mem_image.mp hCCs with ⟨c₀, hc₀, rfl⟩
        obtain ⟨v, hvKT, hvc₀⟩ := (Finset.mem_filter.mp hc₀).2
        have hv : v ∈ ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts := by
          rw [hKT_eq, Finset.mem_sdiff] at hvKT; exact ⟨trivial, hvKT.2⟩
        let c := G_A.connectedComponentMk ⟨v, hv⟩
        have hto : toSet c = Finset.univ.filter (fun u => H_sub.connectedComponentMk u = c₀) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, toSet]
          constructor
          · rintro ⟨hu, huc⟩
            have hr := (hreach_iff u v hu hv).mp (SimpleGraph.ConnectedComponent.exact huc)
            exact (SimpleGraph.ConnectedComponent.sound hr).trans hvc₀
          · intro huc₀
            have huKT : u ∈ K \ T := hcomp_in c₀ ⟨v, hvKT, hvc₀⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc₀⟩)
            have hu : u ∈ ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts := by
              rw [hKT_eq, Finset.mem_sdiff] at huKT; exact ⟨trivial, huKT.2⟩
            refine ⟨hu, ?_⟩
            have hr := (hreach_iff u v hu hv).mpr (SimpleGraph.ConnectedComponent.exact (huc₀.trans hvc₀.symm))
            exact SimpleGraph.ConnectedComponent.sound hr
        refine ⟨c, ⟨by rw [← hcard_toSet c, hto]; exact hodd, ⟨v, hvKT, hv, rfl⟩⟩, hto⟩
    have hinj1 : Set.InjOn toSet ((S_all.filter P : Finset _) : Set _) := by
      intro c₁ _ c₂ _ h
      obtain ⟨⟨v, hv⟩, hvc₁⟩ := c₁.exists_rep
      have hv1 : v ∈ toSet c₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hv, hvc₁⟩⟩
      rw [h] at hv1
      obtain ⟨hv', hvc₂⟩ := (Finset.mem_filter.mp hv1).2
      exact hvc₁.symm.trans hvc₂
    have hcard1 : (S_all.filter P).card = (Cs.filter (fun C => Odd C.card)).card := by
      rw [← Finset.card_image_of_injOn hinj1, him1]
    -- Part 2: S_all.filter (¬ P) bijects with (Finset.univ \ (K \ R_bdry)) (each is an isolated singleton!)
    have hcomp_out : ∀ (v : Fin N) (hv_out : v ∉ K \ R_bdry),
        ∃ hv : v ∈ ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts,
          toSet (G_A.connectedComponentMk ⟨v, hv⟩) = {v} := by
      intro v hv_out
      have hvA : v ∉ A := fun h => hv_out (hA_sub h)
      have hv : v ∈ ((⊤ : H₁.Subgraph).deleteVerts (A : Set (Fin N))).verts := ⟨trivial, hvA⟩
      refine ⟨hv, ?_⟩
      ext u; simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, huc⟩
        have hr := (hreach_iff u v hu hv).mp (SimpleGraph.ConnectedComponent.exact huc)
        obtain ⟨p⟩ := hr.symm
        cases p with
        | nil => rfl
        | @cons a b c hab _ =>
          exfalso; have haKT := hab.1; rw [hKT_eq, Finset.mem_sdiff] at haKT; exact hv_out haKT.1
      · rintro rfl; exact ⟨hv, rfl⟩
    have hcard2 : (S_all.filter (fun c => ¬ P c)).card = (Finset.univ \ (K \ R_bdry)).card := by
      refine Finset.card_bij (fun c _ => (c.exists_rep.choose).1) ?_ ?_ ?_
      · intro c hc
        have hnotP := (Finset.mem_filter.mp hc).2
        let rep := c.exists_rep.choose
        have hrep : G_A.connectedComponentMk rep = c := c.exists_rep.choose_spec
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hmem
        apply hnotP
        have hnotA : rep.1 ∉ A := rep.2.2
        have hKT : rep.1 ∈ K \ T := by rw [hKT_eq, Finset.mem_sdiff]; exact ⟨hmem, hnotA⟩
        exact ⟨rep.1, hKT, rep.2, hrep⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 := c₁.exists_rep.choose_spec
        have h2 := c₂.exists_rep.choose_spec
        have hsub : c₁.exists_rep.choose = c₂.exists_rep.choose := Subtype.ext heq
        rw [← h1, ← h2, hsub]
      · intro v hv
        have hv_out : v ∉ K \ R_bdry := (Finset.mem_sdiff.mp hv).2
        obtain ⟨hvv, hsing⟩ := hcomp_out v hv_out
        let c := G_A.connectedComponentMk ⟨v, hvv⟩
        have hc_odd : Odd c.supp.ncard := by
          rw [← hcard_toSet c, hsing, Finset.card_singleton]; exact odd_one
        have hc_notP : ¬ P c := by
          rintro ⟨u, huKT, hu, huc⟩
          have hu_in : u ∈ toSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hu, huc⟩⟩
          rw [hsing, Finset.mem_singleton] at hu_in
          rw [hu_in, hKT_eq, Finset.mem_sdiff] at huKT
          exact hv_out huKT.1
        refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_odd⟩, hc_notP⟩, ?_⟩
        have hrep_in : (c.exists_rep.choose).1 ∈ toSet c :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(c.exists_rep.choose).2, c.exists_rep.choose_spec⟩⟩
        rw [hsing, Finset.mem_singleton] at hrep_in
        exact hrep_in
    have hcard_compl : (Finset.univ \ (K \ R_bdry)).card = N - (K \ R_bdry).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hSall_eq : S_all.card = oddCompCount H₁ A := by
      unfold oddCompCount
      rw [← Set.ncard_coe_finset]
      congr 1
      ext c
      simp only [Finset.mem_coe, S_all, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [← hSall_eq, hsplit, hcard1, hcard2, hcard_compl]
  -- Also 2 * matchingNum H₁ ≤ (K \ R_bdry).card since every edge of H₁ lies inside K \ R_bdry!
  have h2nu_le : 2 * matchingNum H₁ ≤ (K \ R_bdry).card := by
    obtain ⟨M, hMH, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H₁
    have hdeg_out : ∀ v ∉ K \ R_bdry, M.degree v = 0 := by
      intro v hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw; exact hv (hMH hw).1
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges M
    have hMcard' : M.edgeFinset.card = matchingNum H₁ := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]; exact hMcard
    rw [hMcard', ← Finset.sum_subset (Finset.subset_univ (K \ R_bdry)) (fun v _ hv => hdeg_out v hv)] at hsum
    have hle : ∑ v ∈ K \ R_bdry, M.degree v ≤ ∑ _v ∈ K \ R_bdry, 1 :=
      Finset.sum_le_sum (fun v _ => hMdeg v)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hle
    omega
  refine ⟨A, hA_sub, hCs_mem, hCs_disj, hCs_union, hCs_closed, hCs_no_iso, ?_, h2nu_le⟩
  have hKR_le : (K \ R_bdry).card ≤ N := by
    calc (K \ R_bdry).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = N := by simp
  dsimp only [Cs, T, d₀] at hodd_count ⊢
  omega

/-! ### Part 3: Three Elementary 5-Line Domination Lemmas on `(T, Cs)` -/

/-- **5-Line `T`-Assisted Component Domination Lemma**:
If `D ≥ 4`, `T ⊆ K`, `T.card < D`, and `C ⊆ K \ T` is a component of odd size `C.card = 2 * w₁ + 1`
with `∀ u ∈ C, ∀ v ∈ K \ T, G.Adj u v → v ∈ C`, `∀ u ∈ C, degIn G K u = D` (`b(C) = 0`), and
`∑ u ∈ C, (D - degIn G C u) = D` (`e(C, T) = D`), then there exists `Q₁ ⊆ C` with `Q₁.card ≤ w₁ - 1`
such that every vertex in `C` is dominated by `T ∪ Q₁` (inside `K`)! -/
lemma dom_with_T_saving {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (hD : 4 ≤ D)
    (K T C : Finset (Fin N)) (hTK : T ⊆ K) (hCKT : C ⊆ K \ T)
    (hclosed : ∀ u ∈ C, ∀ v ∈ K \ T, G.Adj u v → v ∈ C)
    (w₁ : ℕ) (hCcard : C.card = 2 * w₁ + 1)
    (hb0 : ∀ u ∈ C, degIn G K u = D)
    (heT : ∑ u ∈ C, (D - degIn G C u) = D)
    (hTlt : T.card < D) :
    ∃ Q₁ : Finset (Fin N), Q₁ ⊆ C ∧ Q₁.card ≤ w₁ - 1 ∧
      ∀ v ∈ C, v ∈ T ∪ Q₁ ∨ ∃ u ∈ T ∪ Q₁, G.Adj u v := by
  have hCK : C ⊆ K := Finset.Subset.trans hCKT Finset.sdiff_subset
  have hdeg_le : ∀ u ∈ C, degIn G C u ≤ D := fun u hu => by
    have hsub : nbrIn G C u ⊆ nbrIn G K u := fun w hw => by
      simp only [nbrIn, Finset.mem_filter] at hw ⊢; exact ⟨hCK hw.1, hw.2⟩
    calc degIn G C u ≤ degIn G K u := Finset.card_le_card hsub
      _ = D := hb0 u hu
  -- Every u ∈ C has nbrIn G K u = nbrIn G C u ∪ (T.filter (G.Adj u)) (disjoint!)
  have hnbr_split : ∀ u ∈ C, degIn G C u + (T.filter (G.Adj u)).card = D := by
    intro u hu
    have hunion : nbrIn G C u ∪ T.filter (G.Adj u) = nbrIn G K u := by
      ext w; simp only [Finset.mem_union, nbrIn, Finset.mem_filter]
      constructor
      · rintro (⟨hwC, hadj⟩ | ⟨hwT, hadj⟩)
        · exact ⟨hCK hwC, hadj⟩
        · exact ⟨hTK hwT, hadj⟩
      · rintro ⟨hwK, hadj⟩
        by_cases hwT : w ∈ T
        · exact Or.inr ⟨hwT, hadj⟩
        · exact Or.inl ⟨hclosed u hu w (Finset.mem_sdiff.mpr ⟨hwK, hwT⟩) hadj, hadj⟩
    have hdisj : Disjoint (nbrIn G C u) (T.filter (G.Adj u)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (hCKT (Finset.mem_filter.mp h1).1)).2 (Finset.mem_filter.mp h2).1
    rw [← hb0 u hu]
    change (nbrIn G C u).card + (T.filter (G.Adj u)).card = (nbrIn G K u).card
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  let U₁ := C.filter (fun u => ∃ t ∈ T, G.Adj t u)
  have hU₁_sub : U₁ ⊆ C := Finset.filter_subset _ _
  -- Show 2 ≤ U₁.card (since ∑_{u ∈ U₁} (T.filter (G.Adj u)).card = D and each term ≤ T.card < D)
  have hsum_U₁ : ∑ u ∈ U₁, (T.filter (G.Adj u)).card = D := by
    rw [← heT]
    have hsub_sum : ∑ u ∈ C, (D - degIn G C u) = ∑ u ∈ C, (T.filter (G.Adj u)).card :=
      Finset.sum_congr rfl (fun u hu => by have := hnbr_split u hu; omega)
    rw [hsub_sum, ← Finset.sum_subset hU₁_sub]
    intro u huC huU
    simp only [U₁, Finset.mem_filter, not_and, not_exists] at huU
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht hadj; exact huU huC t ht hadj.symm
  have hU₁_ge2 : 2 ≤ U₁.card := by
    have hle : D ≤ U₁.card * T.card := by
      calc D = ∑ u ∈ U₁, (T.filter (G.Adj u)).card := hsum_U₁.symm
        _ ≤ ∑ _u ∈ U₁, T.card := Finset.sum_le_sum (fun u _ => Finset.card_le_card (Finset.filter_subset _ _))
        _ = U₁.card * T.card := by rw [Finset.sum_const, smul_eq_mul]
    by_contra hlt; push Not at hlt
    have : U₁.card ≤ 1 := by omega
    have : U₁.card * T.card ≤ T.card := by nlinarith
    omega
  have hU₁_leD : U₁.card ≤ D := by
    calc U₁.card = ∑ _u ∈ U₁, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ u ∈ U₁, (T.filter (G.Adj u)).card := Finset.sum_le_sum (fun u hu => by
          obtain ⟨t, ht, hadj⟩ := (Finset.mem_filter.mp hu).2
          exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hadj.symm⟩⟩)
      _ = D := hsum_U₁
  let R₁ := C \ U₁
  have hR₁_card : R₁.card = 2 * w₁ + 1 - U₁.card := by
    rw [Finset.card_sdiff_of_subset hU₁_sub, hCcard]
  let I₀ := R₁.filter (fun z => degIn G R₁ z = 0)
  let R₂ := R₁ \ I₀
  have hI₀_sub : I₀ ⊆ R₁ := Finset.filter_subset _ _
  -- Every vertex in R₂ has a neighbor in R₂!
  have hR₂_no_iso : ∀ v ∈ R₂, ∃ u ∈ R₂, G.Adj v u := by
    intro v hv
    have hvR₁ : v ∈ R₁ := (Finset.mem_sdiff.mp hv).1
    have hpos : 0 < degIn G R₁ v := by
      have hnot := (Finset.mem_sdiff.mp hv).2
      simp only [I₀, Finset.mem_filter, hvR₁, true_and] at hnot; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_filter.mp hu with ⟨huR₁, hadj⟩
    refine ⟨u, Finset.mem_sdiff.mpr ⟨huR₁, ?_⟩, hadj⟩
    intro huI
    have h0 := (Finset.mem_filter.mp huI).2
    have hpos_u : 0 < degIn G R₁ u := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvR₁, hadj.symm⟩⟩
    omega
  obtain ⟨Q₂, hQ₂_dom, hQ₂_card⟩ := exists_min_domSet G R₂
  have hQ₂_ore : 2 * Q₂.card ≤ R₂.card := by rw [hQ₂_card]; exact ore_domination_le_half G R₂ hR₂_no_iso
  by_cases hI₀_empty : I₀ = ∅
  · -- No isolated vertices in R₁: Q₁ = Q₂ dominates all of R₁ = R₂, and T dominates U₁!
    have hR₂_eq : R₂ = R₁ := by simp [R₂, hI₀_empty]
    refine ⟨Q₂, Finset.Subset.trans hQ₂_dom.1 (by rw [hR₂_eq]; exact Finset.sdiff_subset), ?_, ?_⟩
    · rw [hR₂_eq, hR₁_card] at hQ₂_ore; omega
    · intro v hvC
      by_cases hvU : v ∈ U₁
      · obtain ⟨t, ht, hadj⟩ := (Finset.mem_filter.mp hvU).2
        exact Or.inr ⟨t, Finset.mem_union_left _ ht, hadj⟩
      · have hvR₂ : v ∈ R₂ := by rw [hR₂_eq]; exact Finset.mem_sdiff.mpr ⟨hvC, hvU⟩
        rcases hQ₂_dom.2 v hvR₂ with hvQ | ⟨u, huQ, hadj⟩
        · exact Or.inl (Finset.mem_union_right _ hvQ)
        · exact Or.inr ⟨u, Finset.mem_union_right _ huQ, hadj⟩
  · -- I₀ nonempty: pick z ∈ I₀! Every z ∈ I₀ has degIn G C z = D and ALL D neighbors in U₁!
    obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI₀_empty
    have hI₀_nbrs : ∀ z ∈ I₀, nbrIn G C z = U₁ := by
      intro z hz
      have hzR₁ : z ∈ R₁ := hI₀_sub hz
      have hzC : z ∈ C := (Finset.mem_sdiff.mp hzR₁).1
      have hz_notU : z ∉ U₁ := (Finset.mem_sdiff.mp hzR₁).2
      have hdegC_z : degIn G C z = D := by
        have hsp := hnbr_split z hzC
        have hT0 : (T.filter (G.Adj z)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t ht hadj; exact hz_notU (Finset.mem_filter.mpr ⟨hzC, ⟨t, ht, hadj.symm⟩⟩)
        omega
      have hsub_U : nbrIn G C z ⊆ U₁ := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyC, hadj⟩
        by_contra hy_notU
        have hyR₁ : y ∈ R₁ := Finset.mem_sdiff.mpr ⟨hyC, hy_notU⟩
        have h0 := (Finset.mem_filter.mp hz).2
        have hpos : 0 < degIn G R₁ z := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyR₁, hadj⟩⟩
        omega
      have hcard_le : U₁.card ≤ (nbrIn G C z).card := by
        change (nbrIn G C z).card = D at hdegC_z; omega
      exact Finset.eq_of_subset_of_card_le hsub_U hcard_le
    have hU₁_eqD : U₁.card = D := by
      have hzC : z₀ ∈ C := (Finset.mem_sdiff.mp (hI₀_sub hz₀)).1
      have hsub_eq := hI₀_nbrs z₀ hz₀
      have hT0 : (T.filter (G.Adj z₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht hadj; exact (Finset.mem_sdiff.mp (hI₀_sub hz₀)).2 (Finset.mem_filter.mpr ⟨hzC, ⟨t, ht, hadj.symm⟩⟩)
      have hsp := hnbr_split z₀ hzC
      change (nbrIn G C z₀).card + (T.filter (G.Adj z₀)).card = D at hsp
      rw [hsub_eq] at hsp; omega
    obtain ⟨y₁, hy₁U⟩ := Finset.card_pos.mp (by omega : 0 < U₁.card)
    refine ⟨insert y₁ Q₂, ?_, ?_, ?_⟩
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxQ
      · exact hU₁_sub hy₁U
      · exact Finset.sdiff_subset (Finset.sdiff_subset (hQ₂_dom.1 hxQ))
    · have hI₀_pos : 1 ≤ I₀.card := Finset.card_pos.mpr ⟨z₀, hz₀⟩
      have hR₂_card : R₂.card = 2 * w₁ + 1 - D - I₀.card := by
        rw [Finset.card_sdiff_of_subset hI₀_sub, hR₁_card, hU₁_eqD]
      have hD_le : D ≤ 2 * w₁ + 1 := by rw [← hU₁_eqD, ← hCcard]; exact Finset.card_le_card hU₁_sub
      have hcard_ins : (insert y₁ Q₂).card ≤ 1 + Q₂.card := by
        have := Finset.card_insert_le y₁ Q₂; omega
      omega
    · intro v hvC
      by_cases hvU : v ∈ U₁
      · obtain ⟨t, ht, hadj⟩ := (Finset.mem_filter.mp hvU).2
        exact Or.inr ⟨t, Finset.mem_union_left _ ht, hadj⟩
      · have hvR₁ : v ∈ R₁ := Finset.mem_sdiff.mpr ⟨hvC, hvU⟩
        by_cases hvI : v ∈ I₀
        · have hy₁_nbr : y₁ ∈ nbrIn G C v := by rw [hI₀_nbrs v hvI]; exact hy₁U
          exact Or.inr ⟨y₁, Finset.mem_union_right _ (Finset.mem_insert_self _ _), (Finset.mem_filter.mp hy₁_nbr).2.symm⟩
        · have hvR₂ : v ∈ R₂ := Finset.mem_sdiff.mpr ⟨hvR₁, hvI⟩
          rcases hQ₂_dom.2 v hvR₂ with hvQ | ⟨u, huQ, hadj⟩
          · exact Or.inl (Finset.mem_union_right _ (Finset.mem_insert_of_mem hvQ))
          · exact Or.inr ⟨u, Finset.mem_union_right _ (Finset.mem_insert_of_mem huQ), hadj⟩

/-- **Componentwise Domination Assembly (`Q` bound)**:
Given `T ⊆ K`, partition `Cs` of `K \ T` into components of `G[K \ T]`, and a chosen subset
`Cs_low ⊆ Cs.filter (Odd ·.card)` where every `C ∈ Cs_low` satisfies `domNumOn G C ≤ (C.card - 1) / 2 - s_dom`,
plus optionally ONE component `C₀ ∈ Cs.filter (Odd ·.card) \ Cs_low` with a `T`-assisted dominating set
of size `≤ (C₀.card - 1) / 2 - 1` (controlled by `extra ∈ {0, 1}`), we get:
`2 * domNumOn G K ≤ K.card + T.card - (Cs.filter (Odd ·.card)).card - 2 * s_dom * Cs_low.card - 2 * extra`! -/
lemma dom_from_partition {N : ℕ} (G : SimpleGraph (Fin N)) (K T : Finset (Fin N))
    (hTK : T ⊆ K) (hno_iso_K : ∀ v ∈ K, ∃ u ∈ K, G.Adj v u)
    (Cs : Finset (Finset (Fin N)))
    (hCs_mem : ∀ C ∈ Cs, C.Nonempty ∧ C ⊆ K \ T)
    (hCs_disj : (Cs : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hCs_union : Cs.biUnion id = K \ T)
    (hCs_closed : ∀ C ∈ Cs, ∀ u ∈ C, ∀ v ∈ K \ T, G.Adj u v → v ∈ C)
    (s_dom : ℕ) (Cs_low : Finset (Finset (Fin N)))
    (hlow_sub : Cs_low ⊆ Cs.filter (fun C => Odd C.card))
    (hlow_dom : ∀ C ∈ Cs_low, 2 * domNumOn G C + 2 * s_dom + 1 ≤ C.card)
    (extra : ℕ)
    (hextra : extra = 0 ∨ (extra = 1 ∧ ∃ C₀ ∈ Cs.filter (fun C => Odd C.card) \ Cs_low,
      ∃ Q₀ ⊆ C₀, 2 * Q₀.card + 3 ≤ C₀.card ∧
        ∀ v ∈ C₀, v ∈ T ∪ Q₀ ∨ ∃ u ∈ T ∪ Q₀, G.Adj u v)) :
    2 * domNumOn G K + (Cs.filter (fun C => Odd C.card)).card + 2 * s_dom * Cs_low.card + 2 * extra ≤
      K.card + T.card := by
  -- For EVERY component C ∈ Cs, define its local dominating contribution Q(C) ⊆ C dominated by T ∪ Q(C)
  have hloc_ex : ∀ C ∈ Cs, ∃ Q : Finset (Fin N), Q ⊆ C ∧
      (∀ v ∈ C, v ∈ T ∪ Q ∨ ∃ u ∈ T ∪ Q, G.Adj u v) ∧
      2 * Q.card + (if Odd C.card then 1 else 0) + (if C ∈ Cs_low then 2 * s_dom else 0) ≤ C.card := by
    intro C hC
    by_cases hlow : C ∈ Cs_low
    · obtain ⟨Q, hQ_dom, hQ_card⟩ := exists_min_domSet G C
      have hodd : Odd C.card := (Finset.mem_filter.mp (hlow_sub hlow)).2
      refine ⟨Q, hQ_dom.1, fun v hv => ?_, ?_⟩
      · rcases hQ_dom.2 v hv with h1 | ⟨u, hu, hadj⟩
        · exact Or.inl (Finset.mem_union_right _ h1)
        · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
      · simp only [hodd, hlow, ↓reduceIte]; rw [hQ_card]; have := hlow_dom C hlow; omega
    · by_cases h1 : C.card = 1
      · -- Singleton C = {v}: dominated by T alone (Q = ∅)!
        refine ⟨∅, Finset.empty_subset _, fun v hv => ?_, ?_⟩
        · have hvK : v ∈ K := Finset.sdiff_subset ((hCs_mem C hC).2 hv)
          obtain ⟨u, huK, hadj⟩ := hno_iso_K v hvK
          have huT : u ∈ T := by
            by_contra hu_notT
            have huC := hCs_closed C hC v hv u (Finset.mem_sdiff.mpr ⟨huK, hu_notT⟩) hadj
            have hne : u ≠ v := (G.ne_of_adj hadj).symm
            have h2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨u, huC, v, hv, hne⟩
            omega
          exact Or.inr ⟨u, Finset.mem_union_left _ huT, hadj.symm⟩
        · simp [hlow, h1]
      · -- Non-singleton component (|C| ≥ 2): every vertex has a neighbor in C (Wait: if C is a connected component of G[K \ T], EVERY vertex in C has a neighbor in C!).
        -- Let's verify: C = compsOf, wait we didn't assume C is connected inside dom_from_partition, ONLY hCs_closed!
        -- Actually any isolated vertex of G[C] has ALL its K-neighbors in T (hence dominated by T!).
        -- So split C = I_C ∪ C_rest where I_C = isolated in C (dominated by T), C_rest has no isolated vertices (Ore: 2*|Q| ≤ |C_rest|)!
        let I_C := C.filter (fun v => degIn G C v = 0)
        let C_rest := C \ I_C
        have hI_sub : I_C ⊆ C := Finset.filter_subset _ _
        have hrest_no_iso : ∀ v ∈ C_rest, ∃ u ∈ C_rest, G.Adj v u := by
          intro v hv
          have hvC := (Finset.mem_sdiff.mp hv).1
          have hpos : 0 < degIn G C v := by
            have hnot := (Finset.mem_sdiff.mp hv).2
            simp only [I_C, Finset.mem_filter, hvC, true_and] at hnot; omega
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          rcases Finset.mem_filter.mp hu with ⟨huC, hadj⟩
          refine ⟨u, Finset.mem_sdiff.mpr ⟨huC, ?_⟩, hadj⟩
          intro huI; have h0 := (Finset.mem_filter.mp huI).2
          have : 0 < degIn G C u := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvC, hadj.symm⟩⟩
          omega
        obtain ⟨Q, hQ_dom, hQ_card⟩ := exists_min_domSet G C_rest
        have hQ_ore : 2 * Q.card ≤ C_rest.card := by rw [hQ_card]; exact ore_domination_le_half G C_rest hrest_no_iso
        refine ⟨Q, Finset.Subset.trans hQ_dom.1 Finset.sdiff_subset, fun v hv => ?_, ?_⟩
        · by_cases hvI : v ∈ I_C
          · have hvK : v ∈ K := Finset.sdiff_subset ((hCs_mem C hC).2 hv)
            obtain ⟨u, huK, hadj⟩ := hno_iso_K v hvK
            have huT : u ∈ T := by
              by_contra hu_notT
              have huC := hCs_closed C hC v hv u (Finset.mem_sdiff.mpr ⟨huK, hu_notT⟩) hadj
              have h0 := (Finset.mem_filter.mp hvI).2
              have : 0 < degIn G C v := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huC, hadj⟩⟩
              omega
            exact Or.inr ⟨u, Finset.mem_union_left _ huT, hadj.symm⟩
          · rcases hQ_dom.2 v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩) with h1' | ⟨u, hu, hadj⟩
            · exact Or.inl (Finset.mem_union_right _ h1')
            · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
        · have hrc : C_rest.card ≤ C.card := Finset.card_le_card Finset.sdiff_subset
          simp only [hlow, ↓reduceIte, add_zero]
          split_ifs with hodd
          · rcases hodd with ⟨k, hk⟩; omega
          · omega
  -- Assemble global Q_all = T ∪ ⋃_{C ∈ Cs} Q_pick(C)
  have hbuild : ∀ (C₀_opt : Option (Finset (Fin N))),
      (∀ C₀, C₀_opt = some C₀ → C₀ ∈ Cs.filter (fun C => Odd C.card) \ Cs_low ∧
        ∃ Q₀ ⊆ C₀, 2 * Q₀.card + 3 ≤ C₀.card ∧ ∀ v ∈ C₀, v ∈ T ∪ Q₀ ∨ ∃ u ∈ T ∪ Q₀, G.Adj u v) →
      2 * domNumOn G K + (Cs.filter (fun C => Odd C.card)).card + 2 * s_dom * Cs_low.card +
        (if C₀_opt.isSome then 2 else 0) ≤ K.card + T.card := by
    intro C₀_opt hopt
    let pickQ : Finset (Fin N) → Finset (Fin N) := fun C =>
      if hC : C ∈ Cs then
        if h0 : C₀_opt = some C then
          Classical.choose (hopt C h0).2
        else
          Classical.choose (hloc_ex C hC)
      else ∅
    let Q_all := T ∪ Cs.biUnion pickQ
    have hdom_all : IsDomSet G K Q_all := by
      refine ⟨?_, ?_⟩
      · intro v hv
        rcases Finset.mem_union.mp hv with hvT | hvB
        · exact hTK hvT
        · rcases Finset.mem_biUnion.mp hvB with ⟨C, hC, hvQ⟩
          dsimp only [pickQ] at hvQ
          rw [dif_pos hC] at hvQ
          by_cases h0 : C₀_opt = some C
          · rw [dif_pos h0] at hvQ
            exact Finset.sdiff_subset ((hCs_mem C hC).2 ((Classical.choose_spec (hopt C h0).2).1 hvQ))
          · rw [dif_neg h0] at hvQ
            exact Finset.sdiff_subset ((hCs_mem C hC).2 ((Classical.choose_spec (hloc_ex C hC)).1 hvQ))
      · intro v hvK
        by_cases hvT : v ∈ T
        · exact Or.inl (Finset.mem_union_left _ hvT)
        · have hvKT : v ∈ K \ T := Finset.mem_sdiff.mpr ⟨hvK, hvT⟩
          rw [← hCs_union] at hvKT
          rcases Finset.mem_biUnion.mp hvKT with ⟨C, hC, hvC⟩
          have hsub_all : T ∪ pickQ C ⊆ Q_all := by
            intro x hx; rcases Finset.mem_union.mp hx with hxT | hxQ
            · exact Finset.mem_union_left _ hxT
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, hxQ⟩)
          have hcov : v ∈ T ∪ pickQ C ∨ ∃ u ∈ T ∪ pickQ C, G.Adj u v := by
            dsimp only [pickQ]; rw [dif_pos hC]
            by_cases h0 : C₀_opt = some C
            · rw [dif_pos h0]; exact (Classical.choose_spec (hopt C h0).2).2.2 v hvC
            · rw [dif_neg h0]; exact (Classical.choose_spec (hloc_ex C hC)).2.1 v hvC
          rcases hcov with h1 | ⟨u, hu, hadj⟩
          · exact Or.inl (hsub_all h1)
          · exact Or.inr ⟨u, hsub_all hu, hadj⟩
    have hcard_all : domNumOn G K ≤ T.card + ∑ C ∈ Cs, (pickQ C).card :=
      le_trans (domNumOn_le_of_isDomSet G hdom_all)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hsum_C : ∑ C ∈ Cs, C.card = K.card - T.card := by
      rw [← Finset.card_sdiff_of_subset hTK, ← hCs_union, Finset.card_biUnion hCs_disj]
      rfl
    have hsum_le : ∑ C ∈ Cs, (2 * (pickQ C).card + (if Odd C.card then 1 else 0) +
        (if C ∈ Cs_low then 2 * s_dom else 0) + (if C₀_opt = some C then 2 else 0)) ≤ ∑ C ∈ Cs, C.card := by
      refine Finset.sum_le_sum (fun C hC => ?_)
      dsimp only [pickQ]; rw [dif_pos hC]
      by_cases h0 : C₀_opt = some C
      · rw [dif_pos h0, if_pos h0]
        have hmem0 := (hopt C h0).1
        have hodd : Odd C.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem0).1).2
        have hnotlow : C ∉ Cs_low := (Finset.mem_sdiff.mp hmem0).2
        rw [if_pos hodd, if_neg hnotlow]
        have hq := (Classical.choose_spec (hopt C h0).2).2.1
        omega
      · rw [dif_neg h0, if_neg h0]
        have hq := (Classical.choose_spec (hloc_ex C hC)).2.2
        omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hsum_odd : ∑ C ∈ Cs, (if Odd C.card then 1 else 0) = (Cs.filter (fun C => Odd C.card)).card := by
      rw [Finset.sum_boole]; simp
    have hsum_low : ∑ C ∈ Cs, (if C ∈ Cs_low then 2 * s_dom else 0) = 2 * s_dom * Cs_low.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hsub_Cs : Cs_low ⊆ Cs := Finset.Subset.trans hlow_sub (Finset.filter_subset _ _)
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_Cs]; ring
    have hsum_opt : ∑ C ∈ Cs, (if C₀_opt = some C then 2 else 0) = if C₀_opt.isSome then 2 else 0 := by
      cases C₀_opt with
      | none => simp
      | some C₀ =>
        have hC₀_Cs : C₀ ∈ Cs := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hopt C₀ rfl).1).1).1
        simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
        rw [Finset.sum_ite_eq Cs C₀ (fun _ => 2), if_pos hC₀_Cs]
    rw [hsum_odd, hsum_low, hsum_opt, hsum_C] at hsum_le
    have hTK_card : T.card ≤ K.card := Finset.card_le_card hTK
    omega
  rcases hextra with rfl | ⟨rfl, C₀, hC₀_mem, Q₀, hQ₀_sub, hQ₀_card, hQ₀_cov⟩
  · have h := hbuild none (fun _ h => by simp at h)
    simpa using h
  · have h := hbuild (some C₀) (fun C hC => by
      have heq : C₀ = C := Option.some.inj hC
      subst heq; exact ⟨hC₀_mem, Q₀, hQ₀_sub, hQ₀_card, hQ₀_cov⟩)
    simpa using h

/-- **3-Line `Q_T` Singleton-Saving Domination Lemma**:
If `T ⊆ K` and `I_bf ⊆ K \ T` is a nonempty set of isolated vertices of `G[K \ T]` with
`∀ z ∈ I_bf, degIn G K z = D` (so `N_K(z) ⊆ T` has size `D` and `D ≤ T.card`), then letting
`I_1 := {v ∈ K \ T : degIn G (K \ T) v = 0}` and `b_rem := (I_1 \ I_bf).card`, we save
`D - 2 - b_rem` vertices over `T` (so `2 * domNumOn G K + m + 2 * s_dom * Cs_low.card + 2 * (D - 2) ≤ K.card + T.card + 2 * b_rem`)! -/
lemma dom_with_Ibf_saving {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (hD : 4 ≤ D)
    (K T : Finset (Fin N)) (hTK : T ⊆ K)
    (Cs : Finset (Finset (Fin N)))
    (hCs_mem : ∀ C ∈ Cs, C.Nonempty ∧ C ⊆ K \ T)
    (hCs_disj : (Cs : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hCs_union : Cs.biUnion id = K \ T)
    (hCs_closed : ∀ C ∈ Cs, ∀ u ∈ C, ∀ v ∈ K \ T, G.Adj u v → v ∈ C)
    (hCs_no_iso : ∀ C ∈ Cs, 2 ≤ C.card → ∀ v ∈ C, ∃ u ∈ C, G.Adj v u)
    (s_dom : ℕ) (Cs_low : Finset (Finset (Fin N)))
    (hlow_sub : Cs_low ⊆ Cs.filter (fun C => Odd C.card))
    (hlow_dom : ∀ C ∈ Cs_low, 2 * domNumOn G C + 2 * s_dom + 1 ≤ C.card)
    (z₀ : Fin N) (hz₀_sing : ({z₀} : Finset (Fin N)) ∈ Cs) (hz₀_deg : degIn G K z₀ = D)
    (b_rem : ℕ)
    (hb_rem : (Cs.filter (fun C => C.card = 1 ∧ ∃ v ∈ C, degIn G K v < D)).card ≤ b_rem) :
    2 * domNumOn G K + (Cs.filter (fun C => Odd C.card)).card + 2 * s_dom * Cs_low.card + 2 * (D - 2) ≤
      K.card + T.card + 2 * b_rem := by
  -- Every neighbor of z₀ in K lies in T!
  have hz₀_nbr_T : nbrIn G K z₀ ⊆ T := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huK, hadj⟩
    by_contra hu_notT
    have huC := hCs_closed {z₀} hz₀_sing z₀ (Finset.mem_singleton_self _) u (Finset.mem_sdiff.mpr ⟨huK, hu_notT⟩) hadj
    rw [Finset.mem_singleton] at huC
    exact G.loopless.irrefl z₀ (huC ▸ hadj)
  have hNz_card : (nbrIn G K z₀).card = D := hz₀_deg
  obtain ⟨u₁, hu₁N⟩ := Finset.card_pos.mp (by omega : 0 < (nbrIn G K z₀).card)
  let Cs_bad := Cs.filter (fun C => C.card = 1 ∧ ∃ v ∈ C, degIn G K v < D)
  let T_rep : Finset (Fin N) := insert z₀ (insert u₁ (T \ nbrIn G K z₀)) ∪ Cs_bad.biUnion id
  have hT_rep_sub : T_rep ⊆ K := by
    intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | h1'
      · exact Finset.sdiff_subset ((hCs_mem _ hz₀_sing).2 (Finset.mem_singleton_self _))
      · rcases Finset.mem_insert.mp h1' with rfl | h1''
        · exact hTK (hz₀_nbr_T hu₁N)
        · exact hTK (Finset.sdiff_subset h1'')
    · rcases Finset.mem_biUnion.mp h2 with ⟨C, hC, hxC⟩
      exact Finset.sdiff_subset ((hCs_mem C (Finset.mem_filter.mp hC).1).2 hxC)
  have hT_rep_card : T_rep.card + (D - 2) ≤ T.card + b_rem := by
    have h1 : (insert z₀ (insert u₁ (T \ nbrIn G K z₀))).card ≤ 2 + (T.card - D) := by
      have hcard_sdiff : (T \ nbrIn G K z₀).card = T.card - D := by
        rw [Finset.card_sdiff_of_subset hz₀_nbr_T, hNz_card]
      have ha := Finset.card_insert_le z₀ (insert u₁ (T \ nbrIn G K z₀))
      have hb' := Finset.card_insert_le u₁ (T \ nbrIn G K z₀)
      omega
    have h2 : (Cs_bad.biUnion id).card ≤ b_rem := by
      calc (Cs_bad.biUnion id).card ≤ ∑ C ∈ Cs_bad, C.card := Finset.card_biUnion_le
        _ = ∑ _C ∈ Cs_bad, 1 := Finset.sum_congr rfl (fun C hC => (Finset.mem_filter.mp hC).2.1)
        _ = Cs_bad.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ b_rem := hb_rem
    have hDT : D ≤ T.card := by rw [← hNz_card]; exact Finset.card_le_card hz₀_nbr_T
    have hu := Finset.card_union_le (insert z₀ (insert u₁ (T \ nbrIn G K z₀))) (Cs_bad.biUnion id)
    have hT_eq : T_rep = insert z₀ (insert u₁ (T \ nbrIn G K z₀)) ∪ Cs_bad.biUnion id := rfl
    rw [hT_eq]; omega
  -- Check T_rep dominates ALL of T AND ALL singleton components C ∈ Cs!
  have hdom_T : ∀ x ∈ T, x ∈ T_rep ∨ ∃ y ∈ T_rep, G.Adj y x := by
    intro x hxT
    by_cases hxN : x ∈ nbrIn G K z₀
    · exact Or.inr ⟨z₀, Finset.mem_union_left _ (Finset.mem_insert_self _ _), (Finset.mem_filter.mp hxN).2⟩
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxT, hxN⟩))))
  have hdom_sing : ∀ C ∈ Cs, C.card = 1 → ∀ v ∈ C, v ∈ T_rep ∨ ∃ y ∈ T_rep, G.Adj y v := by
    intro C hC hC1 v hvC
    by_cases hlt : degIn G K v < D
    · have hCbad : C ∈ Cs_bad := Finset.mem_filter.mpr ⟨hC, hC1, ⟨v, hvC, hlt⟩⟩
      exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCbad, hvC⟩))
    · -- degIn G K v ≥ D (actually = D? wait: even ≥ D suffices!), and ALL neighbors of v in K lie in T!
      have hv_nbr_T : nbrIn G K v ⊆ T := by
        intro u hu; rcases Finset.mem_filter.mp hu with ⟨huK, hadj⟩
        by_contra hu_notT
        have huC := hCs_closed C hC v hvC u (Finset.mem_sdiff.mpr ⟨huK, hu_notT⟩) hadj
        have h2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨u, huC, v, hvC, (G.ne_of_adj hadj).symm⟩
        omega
      by_cases hex : ∃ u ∈ nbrIn G K v, u ∉ nbrIn G K z₀
      · obtain ⟨u, huN, hu_not⟩ := hex
        have huT : u ∈ T \ nbrIn G K z₀ := Finset.mem_sdiff.mpr ⟨hv_nbr_T huN, hu_not⟩
        exact Or.inr ⟨u, Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huT)),
          (Finset.mem_filter.mp huN).2.symm⟩
      · push Not at hex
        have hsub : nbrIn G K v ⊆ nbrIn G K z₀ := hex
        have heq : nbrIn G K v = nbrIn G K z₀ := by
          have hcard_le : (nbrIn G K z₀).card ≤ (nbrIn G K v).card := by
            rw [hNz_card]; change ¬ (nbrIn G K v).card < D at hlt; omega
          exact Finset.eq_of_subset_of_card_le hsub hcard_le
        have hu₁_v : u₁ ∈ nbrIn G K v := by rw [heq]; exact hu₁N
        exact Or.inr ⟨u₁, Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
          (Finset.mem_filter.mp hu₁_v).2.symm⟩
  -- For EVERY non-singleton component C ∈ Cs (or C ∈ Cs_low), take Q(C) ⊆ C dominating C (with T_rep dominating any isolated vertices!)
  have hloc_ex : ∀ C ∈ Cs, ∃ Q : Finset (Fin N), Q ⊆ C ∧
      (∀ v ∈ C, v ∈ T_rep ∪ Q ∨ ∃ u ∈ T_rep ∪ Q, G.Adj u v) ∧
      2 * Q.card + (if Odd C.card then 1 else 0) + (if C ∈ Cs_low then 2 * s_dom else 0) ≤ C.card := by
    intro C hC
    by_cases hlow : C ∈ Cs_low
    · obtain ⟨Q, hQ_dom, hQ_card⟩ := exists_min_domSet G C
      have hodd : Odd C.card := (Finset.mem_filter.mp (hlow_sub hlow)).2
      refine ⟨Q, hQ_dom.1, fun v hv => ?_, ?_⟩
      · rcases hQ_dom.2 v hv with h1 | ⟨u, hu, hadj⟩
        · exact Or.inl (Finset.mem_union_right _ h1)
        · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
      · simp only [hodd, hlow, ↓reduceIte]; rw [hQ_card]; have := hlow_dom C hlow; omega
    · by_cases h1 : C.card = 1
      · refine ⟨∅, Finset.empty_subset _, fun v hv => ?_, ?_⟩
        · rcases hdom_sing C hC h1 v hv with h | ⟨y, hy, hadj⟩
          · exact Or.inl (Finset.mem_union_left _ h)
          · exact Or.inr ⟨y, Finset.mem_union_left _ hy, hadj⟩
        · simp [hlow, h1]
      · -- Non-singleton component (|C| ≥ 2): every vertex has a neighbor in C, so Ore gives 2 * Q.card ≤ C.card!
        have hC2 : 2 ≤ C.card := by have := Finset.card_pos.mpr (hCs_mem C hC).1; omega
        obtain ⟨Q, hQ_dom, hQ_card⟩ := exists_min_domSet G C
        have hQ_ore : 2 * Q.card ≤ C.card := by
          rw [hQ_card]; exact ore_domination_le_half G C (hCs_no_iso C hC hC2)
        refine ⟨Q, hQ_dom.1, fun v hv => ?_, ?_⟩
        · rcases hQ_dom.2 v hv with h1' | ⟨u, hu, hadj⟩
          · exact Or.inl (Finset.mem_union_right _ h1')
          · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
        · simp only [hlow, ↓reduceIte, add_zero]
          split_ifs with hodd
          · rcases hodd with ⟨k, hk⟩; omega
          · omega
  -- Assemble Q_all = T_rep ∪ ⋃_{C ∈ Cs} Q(C)
  let pickQ : Finset (Fin N) → Finset (Fin N) := fun C =>
    if hC : C ∈ Cs then Classical.choose (hloc_ex C hC) else ∅
  let Q_all := T_rep ∪ Cs.biUnion pickQ
  have hdom_all : IsDomSet G K Q_all := by
    refine ⟨?_, ?_⟩
    · intro v hv; rcases Finset.mem_union.mp hv with hvT | hvB
      · exact hT_rep_sub hvT
      · rcases Finset.mem_biUnion.mp hvB with ⟨C, hC, hvQ⟩
        dsimp only [pickQ] at hvQ; rw [dif_pos hC] at hvQ
        exact Finset.sdiff_subset ((hCs_mem C hC).2 ((Classical.choose_spec (hloc_ex C hC)).1 hvQ))
    · intro v hvK
      by_cases hvT : v ∈ T
      · rcases hdom_T v hvT with h1 | ⟨y, hy, hadj⟩
        · exact Or.inl (Finset.mem_union_left _ h1)
        · exact Or.inr ⟨y, Finset.mem_union_left _ hy, hadj⟩
      · have hvKT : v ∈ K \ T := Finset.mem_sdiff.mpr ⟨hvK, hvT⟩
        rw [← hCs_union] at hvKT
        rcases Finset.mem_biUnion.mp hvKT with ⟨C, hC, hvC⟩
        have hsub_all : T_rep ∪ pickQ C ⊆ Q_all := by
          intro x hx; rcases Finset.mem_union.mp hx with hxT | hxQ
          · exact Finset.mem_union_left _ hxT
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, hxQ⟩)
        have hcov : v ∈ T_rep ∪ pickQ C ∨ ∃ u ∈ T_rep ∪ pickQ C, G.Adj u v := by
          dsimp only [pickQ]; rw [dif_pos hC]
          exact (Classical.choose_spec (hloc_ex C hC)).2.1 v hvC
        rcases hcov with h1 | ⟨u, hu, hadj⟩
        · exact Or.inl (hsub_all h1)
        · exact Or.inr ⟨u, hsub_all hu, hadj⟩
  have hcard_all : domNumOn G K ≤ T_rep.card + ∑ C ∈ Cs, (pickQ C).card :=
    le_trans (domNumOn_le_of_isDomSet G hdom_all)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hsum_C : ∑ C ∈ Cs, C.card = K.card - T.card := by
    rw [← Finset.card_sdiff_of_subset hTK, ← hCs_union, Finset.card_biUnion hCs_disj]; rfl
  have hsum_le : ∑ C ∈ Cs, (2 * (pickQ C).card + (if Odd C.card then 1 else 0) +
      (if C ∈ Cs_low then 2 * s_dom else 0)) ≤ ∑ C ∈ Cs, C.card := by
    refine Finset.sum_le_sum (fun C hC => ?_)
    dsimp only [pickQ]; rw [dif_pos hC]
    exact (Classical.choose_spec (hloc_ex C hC)).2.2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hsum_odd : ∑ C ∈ Cs, (if Odd C.card then 1 else 0) = (Cs.filter (fun C => Odd C.card)).card := by
    rw [Finset.sum_boole]; simp
  have hsum_low : ∑ C ∈ Cs, (if C ∈ Cs_low then 2 * s_dom else 0) = 2 * s_dom * Cs_low.card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hsub_Cs : Cs_low ⊆ Cs := Finset.Subset.trans hlow_sub (Finset.filter_subset _ _)
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_Cs]; ring
  rw [hsum_odd, hsum_low, hsum_C] at hsum_le
  have hTK_card : T.card ≤ K.card := Finset.card_le_card hTK
  omega

/-! ### Part 4: Component Budget Accounting & Universal Surplus-Domination Theorems -/

/-- Exact component deficit accounting on `(K, T, Cs)`:
Let `b_C := ∑ v ∈ C, (D - degIn G C v)` for each `C ∈ Cs`. Then:
1. `∑ C ∈ Cs, b_C ≤ D * T.card + b - 2 * k₁` (where `b = ∑ v ∈ K, (D - degIn G K v)` and
   `k₁ = R_bdry.card` with `R_bdry ⊆ T` and `∀ v ∈ R_bdry, degIn G K v < D`),
2. If `K` is connected (`IsConnOn G K`) and `T.Nonempty`, then every `C ∈ Cs` has `1 ≤ b_C`,
   and if `Even D` and `Odd C.card` then `2 ≤ b_C`,
3. Every `C ∈ Cs` with `3 ≤ C.card ≤ D - 1` satisfies `2 * (D - 1) ≤ b_C` (for `D ≥ 4`). -/
private lemma comp_budget_accounting {N : ℕ} (G : SimpleGraph (Fin N)) (D b : ℕ) (hD : 4 ≤ D)
    (K R_bdry T : Finset (Fin N)) (hRT : R_bdry ⊆ T) (hTK : T ⊆ K)
    (hconn : IsConnOn G K)
    (hdeg : ∀ v ∈ K, degIn G K v ≤ D)
    (hb_eq : ∑ v ∈ K, (D - degIn G K v) = b)
    (hR_lt : ∀ v ∈ R_bdry, degIn G K v < D)
    (Cs : Finset (Finset (Fin N)))
    (hCs_mem : ∀ C ∈ Cs, C.Nonempty ∧ C ⊆ K \ T)
    (hCs_disj : (Cs : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hCs_union : Cs.biUnion id = K \ T)
    (hCs_closed : ∀ C ∈ Cs, ∀ u ∈ C, ∀ v ∈ K \ T, G.Adj u v → v ∈ C) :
    (∑ C ∈ Cs, ∑ v ∈ C, (D - degIn G C v)) + 2 * R_bdry.card ≤ D * T.card + b ∧
    (∀ C ∈ Cs, T.Nonempty → 1 ≤ ∑ v ∈ C, (D - degIn G C v)) ∧
    (∀ C ∈ Cs, T.Nonempty → Even D → Odd C.card → 2 ≤ ∑ v ∈ C, (D - degIn G C v)) ∧
    (∀ C ∈ Cs, 3 ≤ C.card → C.card ≤ D - 1 → 2 * (D - 1) ≤ ∑ v ∈ C, (D - degIn G C v)) ∧
    (∀ C ∈ Cs, C.card = 1 → D ≤ ∑ v ∈ C, (D - degIn G C v)) ∧
    (∀ C ∈ Cs, ∑ v ∈ C, (D - degIn G K v) ≤ ∑ v ∈ C, (D - degIn G C v)) := by
  -- Helper: for C ∈ Cs and v ∈ C, degIn G K v = degIn G C v + (T.filter (G.Adj v)).card
  have hsplit_v : ∀ C ∈ Cs, ∀ v ∈ C, degIn G C v + (T.filter (G.Adj v)).card = degIn G K v := by
    intro C hC v hv
    have hCKT : C ⊆ K \ T := (hCs_mem C hC).2
    have hCK : C ⊆ K := Finset.Subset.trans hCKT Finset.sdiff_subset
    have hunion : nbrIn G C v ∪ T.filter (G.Adj v) = nbrIn G K v := by
      ext w; simp only [Finset.mem_union, nbrIn, Finset.mem_filter]
      constructor
      · rintro (⟨hwC, hadj⟩ | ⟨hwT, hadj⟩); exact ⟨hCK hwC, hadj⟩; exact ⟨hTK hwT, hadj⟩
      · rintro ⟨hwK, hadj⟩
        by_cases hwT : w ∈ T
        · exact Or.inr ⟨hwT, hadj⟩
        · exact Or.inl ⟨hCs_closed C hC v hv w (Finset.mem_sdiff.mpr ⟨hwK, hwT⟩) hadj, hadj⟩
    have hdisj : Disjoint (nbrIn G C v) (T.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (hCKT (Finset.mem_filter.mp h1).1)).2 (Finset.mem_filter.mp h2).1
    change (nbrIn G C v).card + (T.filter (G.Adj v)).card = (nbrIn G K v).card
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- 1. Total crossing edges ∑_{C ∈ Cs} ∑_{v ∈ C} e(v, T) ≤ ∑_{t ∈ T} degIn G K t = D * |T| - b(T)
  have hcross_le : ∑ C ∈ Cs, ∑ v ∈ C, (T.filter (G.Adj v)).card ≤ ∑ t ∈ T, degIn G K t := by
    have hbi : ∑ C ∈ Cs, ∑ v ∈ C, (T.filter (G.Adj v)).card = ∑ v ∈ K \ T, (T.filter (G.Adj v)).card := by
      rw [← hCs_union, Finset.sum_biUnion hCs_disj]; rfl
    rw [hbi]
    -- Double-counting crossing edges between K \ T and T
    have hdc : ∑ v ∈ K \ T, (T.filter (G.Adj v)).card = ∑ t ∈ T, ((K \ T).filter (G.Adj t)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun v _ => by
        by_cases h : G.Adj v t
        · simp [h, h.symm]
        · have h' : ¬ G.Adj t v := fun h1 => h h1.symm
          simp [h, h']))
    rw [hdc]
    refine Finset.sum_le_sum (fun t _ => ?_)
    exact Finset.card_le_card (fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_sdiff] at hv ⊢
      exact ⟨hv.1.1, hv.2⟩)
  -- b(T) := ∑ t ∈ T, (D - degIn G K t) ≥ R_bdry.card, and b(K \ T) + b(T) = b!
  have hbT_ge : R_bdry.card ≤ ∑ t ∈ T, (D - degIn G K t) := by
    calc R_bdry.card = ∑ _t ∈ R_bdry, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ t ∈ R_bdry, (D - degIn G K t) := Finset.sum_le_sum (fun t ht => by have := hR_lt t ht; omega)
      _ ≤ ∑ t ∈ T, (D - degIn G K t) := Finset.sum_le_sum_of_subset hRT
  have hb_split : ∑ v ∈ K \ T, (D - degIn G K v) + ∑ t ∈ T, (D - degIn G K t) = b := by
    rw [← hb_eq, ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hTK]
  have hT_deg_sum : ∑ t ∈ T, degIn G K t + ∑ t ∈ T, (D - degIn G K t) = D * T.card := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∑ t ∈ T, (degIn G K t + (D - degIn G K t)) = ∑ _t ∈ T, D :=
      Finset.sum_congr rfl (fun t ht => Nat.add_sub_of_le (hdeg t (hTK ht)))
    rw [h1, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbc_decomp : ∀ C ∈ Cs, ∑ v ∈ C, (D - degIn G C v) =
      ∑ v ∈ C, (D - degIn G K v) + ∑ v ∈ C, (T.filter (G.Adj v)).card := by
    intro C hC; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hsp := hsplit_v C hC v hv
    have hd := hdeg v (Finset.sdiff_subset ((hCs_mem C hC).2 hv))
    omega
  have hbud : (∑ C ∈ Cs, ∑ v ∈ C, (D - degIn G C v)) + 2 * R_bdry.card ≤ D * T.card + b := by
    have hsum_eq : ∑ C ∈ Cs, ∑ v ∈ C, (D - degIn G C v) =
        ∑ C ∈ Cs, ∑ v ∈ C, (D - degIn G K v) + ∑ C ∈ Cs, ∑ v ∈ C, (T.filter (G.Adj v)).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hbc_decomp
    have hbi2 : ∑ C ∈ Cs, ∑ v ∈ C, (D - degIn G K v) = ∑ v ∈ K \ T, (D - degIn G K v) := by
      rw [← hCs_union, Finset.sum_biUnion hCs_disj]; rfl
    rw [hsum_eq, hbi2]
    omega
  -- 2. Connectedness => e(C, T) ≥ 1 whenever T.Nonempty
  have hge1 : ∀ C ∈ Cs, T.Nonempty → 1 ≤ ∑ v ∈ C, (D - degIn G C v) := by
    intro C hC hTne
    have hCK : C ⊆ K := Finset.Subset.trans (hCs_mem C hC).2 Finset.sdiff_subset
    have hKne : (K \ C).Nonempty := by
      obtain ⟨t, ht⟩ := hTne
      exact ⟨t, Finset.mem_sdiff.mpr ⟨hTK ht, fun htC => (Finset.mem_sdiff.mp ((hCs_mem C hC).2 htC)).2 ht⟩⟩
    obtain ⟨u, huC, v, hvKC, hadj⟩ := hconn C (K \ C) (Finset.union_sdiff_of_subset hCK) Finset.disjoint_sdiff (hCs_mem C hC).1 hKne
    have hvK : v ∈ K := (Finset.mem_sdiff.mp hvKC).1
    have hv_notC : v ∉ C := (Finset.mem_sdiff.mp hvKC).2
    have hvT : v ∈ T := by
      by_contra hv_notT; exact hv_notC (hCs_closed C hC u huC v (Finset.mem_sdiff.mpr ⟨hvK, hv_notT⟩) hadj)
    have hpos : 1 ≤ (T.filter (G.Adj u)).card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvT, hadj⟩⟩
    have hsp := hsplit_v C hC u huC
    have hd := hdeg u (hCK huC)
    have h1 : 1 ≤ D - degIn G C u := by omega
    calc 1 ≤ D - degIn G C u := h1
      _ ≤ ∑ x ∈ C, (D - degIn G C x) := Finset.single_le_sum (f := fun x => D - degIn G C x) (fun _ _ => Nat.zero_le _) huC
  -- 3. Parity for even D and odd C
  have hge2 : ∀ C ∈ Cs, T.Nonempty → Even D → Odd C.card → 2 ≤ ∑ v ∈ C, (D - degIn G C v) := by
    intro C hC hTne hDeven hCodd
    have h1 := hge1 C hC hTne
    have hdegC : ∀ v ∈ C, degIn G C v ≤ D := fun v hv => by
      have := hsplit_v C hC v hv; have := hdeg v (Finset.sdiff_subset ((hCs_mem C hC).2 hv)); omega
    have hpar := (deficit_parity G D C hdegC).1
    have hle := (deficit_parity G D C hdegC).2
    rcases hDeven with ⟨k, hk⟩
    rcases hpar with ⟨r, hr⟩
    have hmul : D * C.card = 2 * (k * C.card) := by rw [hk]; ring
    omega
  -- 4. Concavity for 3 ≤ |C| ≤ D - 1: b_C ≥ |C| * (D + 1 - |C|) ≥ 2 * (D - 1)
  have hmid : ∀ C ∈ Cs, 3 ≤ C.card → C.card ≤ D - 1 → 2 * (D - 1) ≤ ∑ v ∈ C, (D - degIn G C v) := by
    intro C hC h3 hD1
    have hdeg_le_c : ∀ v ∈ C, degIn G C v ≤ C.card - 1 := by
      intro v hv
      have hsub : nbrIn G C v ⊆ C.erase v := fun w hw => by
        simp only [nbrIn, Finset.mem_filter] at hw
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hv] at hc; exact hc
    have hsum_ge : C.card * (D + 1 - C.card) ≤ ∑ v ∈ C, (D - degIn G C v) := by
      calc C.card * (D + 1 - C.card) = ∑ _v ∈ C, (D + 1 - C.card) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ C, (D - degIn G C v) := Finset.sum_le_sum (fun v hv => by have := hdeg_le_c v hv; omega)
    have hquad : 2 * (D - 1) ≤ C.card * (D + 1 - C.card) := by
      -- For 3 ≤ c ≤ D - 1: (c - 2) * (D - 1 - c) ≥ 0 => c*(D + 1 - c) ≥ 2*(D - 1) + (c - 2)*... wait:
      -- Check c = D - 1: (D - 1) * 2 = 2*(D - 1)!
      -- Check c = 3: 3 * (D - 2) = 3D - 6 ≥ 2D - 2 for D ≥ 4!
      -- General: (c - 2) * (D - 1 - c) ≥ 0 => c*(D + 1 - c) - 2*(D - 1) = (c - 2)*(D - 1 - c) + 2*(c - 2) - ... wait:
      -- Expand: c*(D + 1 - c) - 2*(D - 1) = (D - 1 - c)*(c - 2) + 2*c - 4? Check: (D - 1 - c)*(c - 2) = (D-1)c - 2(D-1) - c^2 + 2c
      -- = c*(D + 1 - c) - 2*(D - 1)!! EXACT IDENTITY!!
      have hnonneg : 0 ≤ (D - 1 - C.card) * (C.card - 2) := Nat.zero_le _
      zify [h3, hD1, (show 2 ≤ C.card by omega), (show 1 ≤ D by omega), (show C.card ≤ D + 1 by omega)] at hnonneg ⊢
      nlinarith
    omega
  -- 5. Singleton: b_C = D
  have hsing : ∀ C ∈ Cs, C.card = 1 → D ≤ ∑ v ∈ C, (D - degIn G C v) := by
    intro C hC h1
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    have h0 : degIn G {v} v = 0 := by
      rw [degIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; rw [Finset.mem_singleton.mp hw]; exact G.loopless.irrefl v
    simp [h0]
  -- 6. Monotonicity b(C) ≤ b_C
  have hmono : ∀ C ∈ Cs, ∑ v ∈ C, (D - degIn G K v) ≤ ∑ v ∈ C, (D - degIn G C v) := by
    intro C hC; rw [hbc_decomp C hC]; omega
  exact ⟨hbud, hge1, hge2, hmid, hsing, hmono⟩

/-- **Universal Surplus-Domination Theorem (`D = 4, b = 0, d₀ ≥ 2`)**:
For `D = 4`, connected `4`-regular `K` of odd order `2 * w + 1`, and `d₀ = K.card - 2 * matchingNum (inducedOn G K) ≥ 2`:
`w - domNumOn G K ≥ (5 * d₀) / 2`! -/
theorem usd_D4_b0_ge2 {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (w : ℕ)
    (hKcard : K.card = 2 * w + 1) (hconn : IsConnOn G K)
    (hdeg : ∀ v ∈ K, degIn G K v = 4)
    (hd0 : 2 ≤ K.card - 2 * matchingNum (inducedOn G K)) :
    (5 * (K.card - 2 * matchingNum (inducedOn G K))) / 2 ≤ w - domNumOn G K := by
  have hdeg_le : ∀ v ∈ K, degIn G K v ≤ 4 := fun v hv => le_of_eq (hdeg v hv)
  have hb0 : ∑ v ∈ K, (4 - degIn G K v) = 0 :=
    Finset.sum_eq_zero (fun v hv => by rw [hdeg v hv]; rfl)
  have hno_iso : ∀ v ∈ K, ∃ u ∈ K, G.Adj v u := fun v hv => by
    have hpos : 0 < degIn G K v := by rw [hdeg v hv]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  have hEmpty : (∅ : Finset (Fin N)) ⊆ K := Finset.empty_subset _
  have hKdiff : K \ ∅ = K := Finset.sdiff_empty
  obtain ⟨S, hS_sub, hCs_mem, hCs_disj, hCs_union, hCs_closed, _, hodd_eq, h2nu⟩ :=
    exists_tutte_barrier_on G K ∅ hEmpty
  rw [hKdiff] at hS_sub hodd_eq h2nu
  set d₀ := K.card - 2 * matchingNum (inducedOn G K)
  set T := S ∪ ∅
  have hT_eq : T = S := Finset.union_empty S
  set Cs := compsOf G (K \ T)
  set Cs_odd := Cs.filter (fun C => Odd C.card)
  set Cs_low := Cs_odd.filter (fun C => ∑ v ∈ C, (4 - degIn G C v) ≤ 3)
  have hTne : T.Nonempty := by
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    have hS0 : S.card = 0 := by rw [← hT_eq, hTe]; rfl
    have hm2 : 2 ≤ Cs_odd.card := by omega
    obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Cs_odd.card)
    have hC₁_Cs := (Finset.mem_filter.mp hC₁).1
    have hC₂_Cs := (Finset.mem_filter.mp hC₂).1
    have hCKT : K \ T = K := by rw [hTe]; exact Finset.sdiff_empty
    have hC₁_K : C₁ ⊆ K := by rw [← hCKT]; exact (hCs_mem C₁ hC₁_Cs).2
    have hC₂_disj : Disjoint C₁ C₂ := hCs_disj hC₁_Cs hC₂_Cs hne
    have hKC₁_ne : (K \ C₁).Nonempty := by
      obtain ⟨v, hv⟩ := (hCs_mem C₂ hC₂_Cs).1
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hCKT ▸ (hCs_mem C₂ hC₂_Cs).2 hv, Finset.disjoint_right.mp hC₂_disj hv⟩⟩
    obtain ⟨u, huC₁, v, hvKC₁, hadj⟩ := hconn C₁ (K \ C₁) (Finset.union_sdiff_of_subset hC₁_K)
      Finset.disjoint_sdiff (hCs_mem C₁ hC₁_Cs).1 hKC₁_ne
    have hvC₁ := hCs_closed C₁ hC₁_Cs u huC₁ v (hCKT.symm ▸ (Finset.mem_sdiff.mp hvKC₁).1) hadj
    exact (Finset.mem_sdiff.mp hvKC₁).2 hvC₁
  have hacc := comp_budget_accounting G 4 0 (by omega) K ∅ T (Finset.empty_subset _)
    (by rw [hT_eq]; exact hS_sub) hconn hdeg_le hb0 (fun _ h => by simp at h)
    Cs hCs_mem hCs_disj hCs_union hCs_closed
  -- Count 2 * m_low + 4 * m_hi ≤ 4 * T.card
  have hsum_odd_le : ∑ C ∈ Cs_odd, ∑ v ∈ C, (4 - degIn G C v) ≤ 4 * T.card := by
    have h1 : ∑ C ∈ Cs_odd, ∑ v ∈ C, (4 - degIn G C v) ≤ ∑ C ∈ Cs, ∑ v ∈ C, (4 - degIn G C v) :=
      Finset.sum_le_sum_of_subset (f := fun C => ∑ v ∈ C, (4 - degIn G C v))
        (Finset.filter_subset (fun C => Odd C.card) Cs)
    have h2 := hacc.1; simp at h2; omega
  have hlow_hi : 2 * Cs_low.card + 4 * (Cs_odd \ Cs_low).card ≤ 4 * T.card := by
    have hpart : ∑ C ∈ Cs_odd, ∑ v ∈ C, (4 - degIn G C v) =
        ∑ C ∈ Cs_low, ∑ v ∈ C, (4 - degIn G C v) + ∑ C ∈ Cs_odd \ Cs_low, ∑ v ∈ C, (4 - degIn G C v) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hL : 2 * Cs_low.card ≤ ∑ C ∈ Cs_low, ∑ v ∈ C, (4 - degIn G C v) := by
      calc 2 * Cs_low.card = ∑ _C ∈ Cs_low, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ Cs_low, ∑ v ∈ C, (4 - degIn G C v) := Finset.sum_le_sum (fun C hC =>
            hacc.2.2.1 C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1 hTne (by decide)
              (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2)
    have hH : 4 * (Cs_odd \ Cs_low).card ≤ ∑ C ∈ Cs_odd \ Cs_low, ∑ v ∈ C, (4 - degIn G C v) := by
      calc 4 * (Cs_odd \ Cs_low).card = ∑ _C ∈ Cs_odd \ Cs_low, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ Cs_odd \ Cs_low, ∑ v ∈ C, (4 - degIn G C v) := Finset.sum_le_sum (fun C hC => by
            have hnot := (Finset.mem_sdiff.mp hC).2
            have hmem := (Finset.mem_sdiff.mp hC).1
            simp only [Cs_low, Finset.mem_filter, hmem, true_and] at hnot; omega)
    omega
  have hcard_split : Cs_low.card + (Cs_odd \ Cs_low).card = Cs_odd.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hlow_ge : 2 * d₀ ≤ Cs_low.card := by
    have : T.card = S.card := by rw [hT_eq]
    omega
  -- Every C ∈ Cs_low satisfies small_comp_domination with s_dom = 1!
  have hlow_dom : ∀ C ∈ Cs_low, 2 * domNumOn G C + 2 * 1 + 1 ≤ C.card := by
    intro C hC
    have hCodd_mem := (Finset.mem_filter.mp hC).1
    have hC_Cs := (Finset.mem_filter.mp hCodd_mem).1
    have hCodd := (Finset.mem_filter.mp hCodd_mem).2
    have hbC : ∑ v ∈ C, (4 - degIn G C v) ≤ 3 := (Finset.mem_filter.mp hC).2
    have hdegC : ∀ v ∈ C, degIn G C v ≤ 4 := fun v hv => by
      have hsub : nbrIn G C v ⊆ nbrIn G K v := fun w hw => by
        simp only [nbrIn, Finset.mem_filter] at hw ⊢
        exact ⟨Finset.sdiff_subset ((hCs_mem C hC_Cs).2 hw.1), hw.2⟩
      exact le_trans (Finset.card_le_card hsub) (hdeg_le v (Finset.sdiff_subset ((hCs_mem C hC_Cs).2 hv)))
    have hCge5 : 5 ≤ C.card := card_ge_succ_of_deficit_lt G 4 C (hCs_mem C hC_Cs).1 hdegC (by omega)
    rcases hCodd with ⟨wC, hwC⟩
    have hdom := small_comp_domination (D := 4) (w := wC) (by omega) G C hwC (by omega) hdegC hbC
    omega
  have hQ := dom_from_partition G K T (by rw [hT_eq]; exact hS_sub) hno_iso Cs hCs_mem hCs_disj hCs_union
    hCs_closed 1 Cs_low (Finset.filter_subset _ _) hlow_dom 0 (Or.inl rfl)
  change 2 * domNumOn G K + Cs_odd.card + 2 * 1 * Cs_low.card + 2 * 0 ≤ K.card + T.card at hQ
  change Cs_odd.card = S.card + d₀ at hodd_eq
  have hTcard : T.card = S.card := by rw [hT_eq]
  omega

/-- **Universal Surplus-Domination Theorem (`D = 4`, ALL `b ≤ 3`)**:
For `D = 4`, connected `K` of odd order `2 * w + 1` with `∀ v ∈ K, degIn G K v ≤ 4`,
`b := ∑ v ∈ K, (4 - degIn G K v) ≤ 3`, and `R_bdry ⊆ K` (`∀ v ∈ R_bdry, degIn G K v < 4`):
`d₀ ≤ w - domNumOn G K` where `d₀ = (K \ R_bdry).card - 2 * matchingNum (inducedOn G (K \ R_bdry))`! -/
theorem usd_D4 {N : ℕ} (G : SimpleGraph (Fin N)) (K R_bdry : Finset (Fin N)) (w b : ℕ)
    (hKcard : K.card = 2 * w + 1) (hconn : IsConnOn G K)
    (hdeg : ∀ v ∈ K, degIn G K v ≤ 4)
    (hb_eq : ∑ v ∈ K, (4 - degIn G K v) = b) (hb_le : b ≤ 3)
    (hRK : R_bdry ⊆ K) (hR_lt : ∀ v ∈ R_bdry, degIn G K v < 4) :
    (K \ R_bdry).card - 2 * matchingNum (inducedOn G (K \ R_bdry)) ≤ w - domNumOn G K := by
  have hb_par : Even (4 * K.card - b) := by rw [← hb_eq]; exact (deficit_parity G 4 K hdeg).1
  have hb_even : b = 0 ∨ b = 2 := by
    have hle : b ≤ 4 * K.card := by rw [← hb_eq]; exact (deficit_parity G 4 K hdeg).2
    rcases hb_par with ⟨r, hr⟩; omega
  have hKge5 : 5 ≤ K.card := card_ge_succ_of_deficit_lt G 4 K (Finset.card_pos.mp (by omega)) hdeg (by omega)
  have hbase : domNumOn G K ≤ w - 1 := by
    have := small_comp_domination (D := 4) (w := w) (by omega) G K hKcard hKge5 hdeg (by omega)
    omega
  set d₀ := (K \ R_bdry).card - 2 * matchingNum (inducedOn G (K \ R_bdry))
  by_cases hd1 : d₀ ≤ 1
  · omega
  have hno_iso : ∀ v ∈ K, ∃ u ∈ K, G.Adj v u := fun v hv => by
    have hdef_v : 4 - degIn G K v ≤ b := by
      rw [← hb_eq]; exact Finset.single_le_sum (f := fun x => 4 - degIn G K x) (fun _ _ => Nat.zero_le _) hv
    have hpos : 0 < degIn G K v := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  obtain ⟨S, hS_sub, hCs_mem, hCs_disj, hCs_union, hCs_closed, _, hodd_eq, h2nu⟩ :=
    exists_tutte_barrier_on G K R_bdry hRK
  set T := S ∪ R_bdry
  have hTK : T ⊆ K := Finset.union_subset (Finset.Subset.trans hS_sub Finset.sdiff_subset) hRK
  have hSR_disj : Disjoint S R_bdry := Disjoint.mono_left hS_sub Finset.sdiff_disjoint
  have hTcard : T.card = S.card + R_bdry.card := Finset.card_union_of_disjoint hSR_disj
  set Cs := compsOf G (K \ T)
  set Cs_odd := Cs.filter (fun C => Odd C.card)
  set Cs_low := Cs_odd.filter (fun C => ∑ v ∈ C, (4 - degIn G C v) ≤ 3)
  have hTne : T.Nonempty := by
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    have hT0 : T.card = 0 := by rw [hTe]; exact Finset.card_empty
    have hS0 : S.card = 0 := by omega
    have hm2 : 2 ≤ Cs_odd.card := by omega
    obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Cs_odd.card)
    have hC₁_Cs := (Finset.mem_filter.mp hC₁).1
    have hC₂_Cs := (Finset.mem_filter.mp hC₂).1
    have hCKT : K \ T = K := by rw [hTe]; exact Finset.sdiff_empty
    have hC₁_K : C₁ ⊆ K := by rw [← hCKT]; exact (hCs_mem C₁ hC₁_Cs).2
    have hC₂_disj : Disjoint C₁ C₂ := hCs_disj hC₁_Cs hC₂_Cs hne
    have hKC₁_ne : (K \ C₁).Nonempty := by
      obtain ⟨v, hv⟩ := (hCs_mem C₂ hC₂_Cs).1
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hCKT ▸ (hCs_mem C₂ hC₂_Cs).2 hv, Finset.disjoint_right.mp hC₂_disj hv⟩⟩
    obtain ⟨u, huC₁, v, hvKC₁, hadj⟩ := hconn C₁ (K \ C₁) (Finset.union_sdiff_of_subset hC₁_K)
      Finset.disjoint_sdiff (hCs_mem C₁ hC₁_Cs).1 hKC₁_ne
    have hvC₁ := hCs_closed C₁ hC₁_Cs u huC₁ v (hCKT.symm ▸ (Finset.mem_sdiff.mp hvKC₁).1) hadj
    exact (Finset.mem_sdiff.mp hvKC₁).2 hvC₁
  have hacc := comp_budget_accounting G 4 b (by omega) K R_bdry T Finset.subset_union_right
    hTK hconn hdeg hb_eq hR_lt Cs hCs_mem hCs_disj hCs_union hCs_closed
  have hsum_odd_le : (∑ C ∈ Cs_odd, ∑ v ∈ C, (4 - degIn G C v)) + 2 * R_bdry.card ≤ 4 * T.card + b := by
    have h1 : ∑ C ∈ Cs_odd, ∑ v ∈ C, (4 - degIn G C v) ≤ ∑ C ∈ Cs, ∑ v ∈ C, (4 - degIn G C v) :=
      Finset.sum_le_sum_of_subset (f := fun C => ∑ v ∈ C, (4 - degIn G C v))
        (Finset.filter_subset (fun C => Odd C.card) Cs)
    have h2 := hacc.1; omega
  have hlow_hi : 2 * Cs_low.card + 4 * (Cs_odd \ Cs_low).card + 2 * R_bdry.card ≤ 4 * T.card + b := by
    have hpart : ∑ C ∈ Cs_odd, ∑ v ∈ C, (4 - degIn G C v) =
        ∑ C ∈ Cs_low, ∑ v ∈ C, (4 - degIn G C v) + ∑ C ∈ Cs_odd \ Cs_low, ∑ v ∈ C, (4 - degIn G C v) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hL : 2 * Cs_low.card ≤ ∑ C ∈ Cs_low, ∑ v ∈ C, (4 - degIn G C v) := by
      calc 2 * Cs_low.card = ∑ _C ∈ Cs_low, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ Cs_low, ∑ v ∈ C, (4 - degIn G C v) := Finset.sum_le_sum (fun C hC =>
            hacc.2.2.1 C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1 hTne (by decide)
              (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2)
    have hH : 4 * (Cs_odd \ Cs_low).card ≤ ∑ C ∈ Cs_odd \ Cs_low, ∑ v ∈ C, (4 - degIn G C v) := by
      calc 4 * (Cs_odd \ Cs_low).card = ∑ _C ∈ Cs_odd \ Cs_low, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ Cs_odd \ Cs_low, ∑ v ∈ C, (4 - degIn G C v) := Finset.sum_le_sum (fun C hC => by
            have hnot := (Finset.mem_sdiff.mp hC).2
            have hmem := (Finset.mem_sdiff.mp hC).1
            simp only [Cs_low, Finset.mem_filter, hmem, true_and] at hnot; omega)
    omega
  have hcard_split : Cs_low.card + (Cs_odd \ Cs_low).card = Cs_odd.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hlow_dom : ∀ C ∈ Cs_low, 2 * domNumOn G C + 2 * 1 + 1 ≤ C.card := by
    intro C hC
    have hCodd_mem := (Finset.mem_filter.mp hC).1
    have hC_Cs := (Finset.mem_filter.mp hCodd_mem).1
    have hCodd := (Finset.mem_filter.mp hCodd_mem).2
    have hbC : ∑ v ∈ C, (4 - degIn G C v) ≤ 3 := (Finset.mem_filter.mp hC).2
    have hdegC : ∀ v ∈ C, degIn G C v ≤ 4 := fun v hv => by
      have hsub : nbrIn G C v ⊆ nbrIn G K v := fun w hw => by
        simp only [nbrIn, Finset.mem_filter] at hw ⊢
        exact ⟨Finset.sdiff_subset ((hCs_mem C hC_Cs).2 hw.1), hw.2⟩
      exact le_trans (Finset.card_le_card hsub) (hdeg v (Finset.sdiff_subset ((hCs_mem C hC_Cs).2 hv)))
    have hCge5 : 5 ≤ C.card := card_ge_succ_of_deficit_lt G 4 C (hCs_mem C hC_Cs).1 hdegC (by omega)
    rcases hCodd with ⟨wC, hwC⟩
    have hdom := small_comp_domination (D := 4) (w := wC) (by omega) G C hwC (by omega) hdegC hbC
    omega
  have hQ := dom_from_partition G K T hTK hno_iso Cs hCs_mem hCs_disj hCs_union
    hCs_closed 1 Cs_low (Finset.filter_subset _ _) hlow_dom 0 (Or.inl rfl)
  change 2 * domNumOn G K + Cs_odd.card + 2 * 1 * Cs_low.card + 2 * 0 ≤ K.card + T.card at hQ
  change Cs_odd.card = S.card + d₀ at hodd_eq
  have hk1_le : R_bdry.card ≤ b := by
    calc R_bdry.card = ∑ _v ∈ R_bdry, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ R_bdry, (4 - degIn G K v) := Finset.sum_le_sum (fun v hv => by have := hR_lt v hv; omega)
      _ ≤ ∑ v ∈ K, (4 - degIn G K v) := Finset.sum_le_sum_of_subset hRK
      _ = b := hb_eq
  -- Parity: d₀ + R_bdry.card is odd (since (K \ R_bdry).card = 2w + 1 - R_bdry.card)!
  have hKR_card : (K \ R_bdry).card = 2 * w + 1 - R_bdry.card := by
    rw [Finset.card_sdiff_of_subset hRK, hKcard]
  have hpar_d0 : (d₀ + R_bdry.card) % 2 = 1 := by omega
  rcases hb_even with rfl | rfl <;> omega

set_option maxHeartbeats 800000 in
/-- **Universal Surplus-Domination Theorem (ALL `D ≥ 4` to `∞`)**:
For ANY `D ≥ 4`, ANY connected `K ⊆ Fin N` of odd cardinality `K.card = 2 * w + 1` with
`∀ v ∈ K, degIn G K v ≤ D` and internal deficit `b := ∑ v ∈ K, (D - degIn G K v) ≤ D - 1`,
and ANY `R_bdry ⊆ K` with `∀ v ∈ R_bdry, degIn G K v < D`:
$$(D - b) / 2 + (w - \mathrm{domNumOn}\; G\; K) \ge |K \setminus R_{\mathrm{bdry}}| - 2 \cdot \nu(G[K \setminus R_{\mathrm{bdry}}]).$$ -/
theorem usd_general {N : ℕ} (G : SimpleGraph (Fin N)) (K R_bdry : Finset (Fin N)) (D w b : ℕ)
    (hD : 4 ≤ D) (hKcard : K.card = 2 * w + 1) (hconn : IsConnOn G K)
    (hdeg : ∀ v ∈ K, degIn G K v ≤ D)
    (hb_eq : ∑ v ∈ K, (D - degIn G K v) = b) (hb_le : b ≤ D - 1)
    (hRK : R_bdry ⊆ K) (hR_lt : ∀ v ∈ R_bdry, degIn G K v < D) :
    (K \ R_bdry).card - 2 * matchingNum (inducedOn G (K \ R_bdry)) ≤
      (D - b) / 2 + (w - domNumOn G K) := by
  -- Parity of D - b: Even (D * (2w + 1) - b) => Even (D - b), so b ≤ D - 2 and 2 * e_const = D - b!
  have hb_par := (deficit_parity G D K hdeg).1
  have hb_le_DK := (deficit_parity G D K hdeg).2
  rw [hb_eq, hKcard] at hb_par hb_le_DK
  have hDb_even : (D - b) % 2 = 0 := by
    rcases hb_par with ⟨r, hr⟩
    have hmul : D * (2 * w + 1) = 2 * (D * w) + D := by ring
    omega
  have hb_le2 : b ≤ D - 2 := by omega
  set e_const := (D - b) / 2
  set s_dom := (D - 2) / 2
  set d₀ := (K \ R_bdry).card - 2 * matchingNum (inducedOn G (K \ R_bdry))
  -- D = 4 already proved in usd_D4!
  by_cases hD4 : D = 4
  · subst hD4
    have h4 := usd_D4 G K R_bdry w b hKcard hconn hdeg hb_eq hb_le hRK hR_lt
    omega
  have hD5 : 5 ≤ D := by omega
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hKge : D + 1 ≤ K.card := card_ge_succ_of_deficit_lt G D K hKne hdeg (by omega)
  have hbase : domNumOn G K ≤ w - s_dom :=
    small_comp_domination hD G K hKcard hKge hdeg (by rw [hb_eq]; exact hb_le)
  -- Case 0: d₀ ≤ e_const + s_dom -> immediate by small_comp_domination!
  by_cases hd_small : d₀ ≤ e_const + s_dom
  · omega
  have hno_iso : ∀ v ∈ K, ∃ u ∈ K, G.Adj v u := fun v hv => by
    have hdef_v : D - degIn G K v ≤ b := by
      rw [← hb_eq]; exact Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
    have hpos : 0 < degIn G K v := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  obtain ⟨S, hS_sub, hCs_mem, hCs_disj, hCs_union, hCs_closed, hCs_no_iso, hodd_eq, h2nu⟩ :=
    exists_tutte_barrier_on G K R_bdry hRK
  set T := S ∪ R_bdry
  have hTK : T ⊆ K := Finset.union_subset (Finset.Subset.trans hS_sub Finset.sdiff_subset) hRK
  have hSR_disj : Disjoint S R_bdry := Disjoint.mono_left hS_sub Finset.sdiff_disjoint
  have hTcard : T.card = S.card + R_bdry.card := Finset.card_union_of_disjoint hSR_disj
  set k₁ := R_bdry.card
  have hk1_le : k₁ ≤ b := by
    calc k₁ = ∑ _v ∈ R_bdry, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ R_bdry, (D - degIn G K v) := Finset.sum_le_sum (fun v hv => by have := hR_lt v hv; omega)
      _ ≤ ∑ v ∈ K, (D - degIn G K v) := Finset.sum_le_sum_of_subset hRK
      _ = b := hb_eq
  have hKR_card : (K \ R_bdry).card = 2 * w + 1 - k₁ := by
    rw [Finset.card_sdiff_of_subset hRK, hKcard]
  have hpar_d0 : (d₀ + k₁) % 2 = 1 := by omega
  set Cs := compsOf G (K \ T)
  set Cs_odd := Cs.filter (fun C => Odd C.card)
  change Cs_odd.card = S.card + d₀ at hodd_eq
  set Cs_low := Cs_odd.filter (fun C => ∑ v ∈ C, (D - degIn G C v) ≤ D - 1)
  set Cs_hi := Cs_odd \ Cs_low
  have hTne : T.Nonempty := by
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    have hT0 : T.card = 0 := by rw [hTe]; exact Finset.card_empty
    have hS0 : S.card = 0 := by omega
    have hm2 : 2 ≤ Cs_odd.card := by omega
    obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Cs_odd.card)
    have hC₁_Cs := (Finset.mem_filter.mp hC₁).1
    have hC₂_Cs := (Finset.mem_filter.mp hC₂).1
    have hCKT : K \ T = K := by rw [hTe]; exact Finset.sdiff_empty
    have hC₁_K : C₁ ⊆ K := by rw [← hCKT]; exact (hCs_mem C₁ hC₁_Cs).2
    have hC₂_disj : Disjoint C₁ C₂ := hCs_disj hC₁_Cs hC₂_Cs hne
    have hKC₁_ne : (K \ C₁).Nonempty := by
      obtain ⟨v, hv⟩ := (hCs_mem C₂ hC₂_Cs).1
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hCKT ▸ (hCs_mem C₂ hC₂_Cs).2 hv, Finset.disjoint_right.mp hC₂_disj hv⟩⟩
    obtain ⟨u, huC₁, v, hvKC₁, hadj⟩ := hconn C₁ (K \ C₁) (Finset.union_sdiff_of_subset hC₁_K)
      Finset.disjoint_sdiff (hCs_mem C₁ hC₁_Cs).1 hKC₁_ne
    have hvC₁ := hCs_closed C₁ hC₁_Cs u huC₁ v (hCKT.symm ▸ (Finset.mem_sdiff.mp hvKC₁).1) hadj
    exact (Finset.mem_sdiff.mp hvKC₁).2 hvC₁
  have hacc := comp_budget_accounting G D b hD K R_bdry T Finset.subset_union_right
    hTK hconn hdeg hb_eq hR_lt Cs hCs_mem hCs_disj hCs_union hCs_closed
  -- Every C ∈ Cs_low satisfies small_comp_domination with s_dom = (D - 2) / 2!
  have hlow_dom : ∀ C ∈ Cs_low, 2 * domNumOn G C + 2 * s_dom + 1 ≤ C.card := by
    intro C hC
    have hCodd_mem := (Finset.mem_filter.mp hC).1
    have hC_Cs := (Finset.mem_filter.mp hCodd_mem).1
    have hCodd := (Finset.mem_filter.mp hCodd_mem).2
    have hbC : ∑ v ∈ C, (D - degIn G C v) ≤ D - 1 := (Finset.mem_filter.mp hC).2
    have hdegC : ∀ v ∈ C, degIn G C v ≤ D := fun v hv => by
      have hsub : nbrIn G C v ⊆ nbrIn G K v := fun w hw => by
        simp only [nbrIn, Finset.mem_filter] at hw ⊢
        exact ⟨Finset.sdiff_subset ((hCs_mem C hC_Cs).2 hw.1), hw.2⟩
      exact le_trans (Finset.card_le_card hsub) (hdeg v (Finset.sdiff_subset ((hCs_mem C hC_Cs).2 hv)))
    have hCge : D + 1 ≤ C.card := card_ge_succ_of_deficit_lt G D C (hCs_mem C hC_Cs).1 hdegC (by omega)
    rcases hCodd with ⟨wC, hwC⟩
    have hdom := small_comp_domination hD G C hwC hCge hdegC hbC
    omega
  -- Base Q bound (extra = 0):
  have hQ0 := dom_from_partition G K T hTK hno_iso Cs hCs_mem hCs_disj hCs_union
    hCs_closed s_dom Cs_low (Finset.filter_subset _ _) hlow_dom 0 (Or.inl rfl)
  change 2 * domNumOn G K + Cs_odd.card + 2 * s_dom * Cs_low.card + 2 * 0 ≤ K.card + T.card at hQ0
  -- Budget inequality on Cs_odd = Cs_low ∪ Cs_hi:
  have hcard_split : Cs_low.card + Cs_hi.card = Cs_odd.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hsum_odd_le : (∑ C ∈ Cs_odd, ∑ v ∈ C, (D - degIn G C v)) + 2 * k₁ ≤ D * T.card + b := by
    have h1 : ∑ C ∈ Cs_odd, ∑ v ∈ C, (D - degIn G C v) ≤ ∑ C ∈ Cs, ∑ v ∈ C, (D - degIn G C v) :=
      Finset.sum_le_sum_of_subset (f := fun C => ∑ v ∈ C, (D - degIn G C v))
        (Finset.filter_subset (fun C => Odd C.card) Cs)
    have h2 := hacc.1; omega
  have hlow_hi : Cs_low.card + D * Cs_hi.card + 2 * k₁ ≤ D * T.card + b := by
    have hpart : ∑ C ∈ Cs_odd, ∑ v ∈ C, (D - degIn G C v) =
        ∑ C ∈ Cs_low, ∑ v ∈ C, (D - degIn G C v) + ∑ C ∈ Cs_hi, ∑ v ∈ C, (D - degIn G C v) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hL : Cs_low.card ≤ ∑ C ∈ Cs_low, ∑ v ∈ C, (D - degIn G C v) := by
      calc Cs_low.card = ∑ _C ∈ Cs_low, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ C ∈ Cs_low, ∑ v ∈ C, (D - degIn G C v) := Finset.sum_le_sum (fun C hC =>
            hacc.2.1 C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1 hTne)
    have hH : D * Cs_hi.card ≤ ∑ C ∈ Cs_hi, ∑ v ∈ C, (D - degIn G C v) := by
      calc D * Cs_hi.card = ∑ _C ∈ Cs_hi, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ Cs_hi, ∑ v ∈ C, (D - degIn G C v) := Finset.sum_le_sum (fun C hC => by
            have hnot := (Finset.mem_sdiff.mp hC).2
            have hmem := (Finset.mem_sdiff.mp hC).1
            simp only [Cs_low, Finset.mem_filter, hmem, true_and] at hnot; omega)
    omega
  -- Check if Q0 ALREADY wins!
  by_cases hQ_win : d₀ ≤ e_const + (w - domNumOn G K)
  · exact hQ_win
  -- Helper: count of bad singletons ≤ b - k₁!
  have hb_rem_cnt : (Cs.filter (fun C => C.card = 1 ∧ ∃ v ∈ C, degIn G K v < D)).card ≤ b - k₁ := by
    let Cs_bad := Cs.filter (fun C => C.card = 1 ∧ ∃ v ∈ C, degIn G K v < D)
    have h1 : Cs_bad.card ≤ ∑ C ∈ Cs_bad, ∑ v ∈ C, (D - degIn G K v) := by
      calc Cs_bad.card = ∑ _C ∈ Cs_bad, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ C ∈ Cs_bad, ∑ v ∈ C, (D - degIn G K v) := Finset.sum_le_sum (fun C hC => by
            obtain ⟨v, hvC, hvlt⟩ := (Finset.mem_filter.mp hC).2.2
            exact le_trans (by omega : 1 ≤ D - degIn G K v)
              (Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hvC))
    have h2 : ∑ C ∈ Cs_bad, ∑ v ∈ C, (D - degIn G K v) ≤ ∑ v ∈ K \ T, (D - degIn G K v) := by
      rw [← hCs_union, Finset.sum_biUnion hCs_disj]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ Cs)
    have h3 : k₁ ≤ ∑ v ∈ T, (D - degIn G K v) := by
      calc k₁ = ∑ _v ∈ R_bdry, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ v ∈ R_bdry, (D - degIn G K v) := Finset.sum_le_sum (fun v hv => by have := hR_lt v hv; omega)
        _ ≤ ∑ v ∈ T, (D - degIn G K v) := Finset.sum_le_sum_of_subset Finset.subset_union_right
    have h4 : ∑ v ∈ K \ T, (D - degIn G K v) + ∑ v ∈ T, (D - degIn G K v) = b := by
      rw [← hb_eq, ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hTK]
    change Cs_bad.card ≤ b - k₁
    omega
  -- Helper: split Cs_hi into singletons Cs1, mid (3 ≤ |C| ≤ D - 1) Cs_mid, and big (D ≤ |C|) Cs_big
  let Cs1 := Cs_hi.filter (fun C => C.card = 1)
  let Cs_mid := Cs_hi.filter (fun C => 3 ≤ C.card ∧ C.card ≤ D - 1)
  let Cs_big := Cs_hi.filter (fun C => D ≤ C.card)
  -- Check if there exists a boundary-free singleton {z₀} ∈ Cs!
  by_cases hIbf : ∃ z₀ : Fin N, ({z₀} : Finset (Fin N)) ∈ Cs ∧ degIn G K z₀ = D
  · -- Case A: boundary-free singleton exists -> Q_T bound!
    obtain ⟨z₀, hz₀_in, hz₀_deg⟩ := hIbf
    have hQT := dom_with_Ibf_saving G D hD K T hTK Cs hCs_mem hCs_disj hCs_union hCs_closed
      hCs_no_iso s_dom Cs_low (Finset.filter_subset _ _) hlow_dom z₀ hz₀_in hz₀_deg (b - k₁) hb_rem_cnt
    -- When d₀ ≤ k₁: Q_T wins immediately!
    -- When d₀ > k₁: check if Q_T wins too!
    -- Note from hQT: 2*(w - γ) ≥ d₀ - k₁ - 1 + 2*(D - 2 - (b - k₁)) + 2*s_dom*Cs_low.card!
    -- Compare against 2*(d₀ - e_const) - 1 = 2*d₀ - (D - b) - 1:
    -- Need (3*(D - b) - 4) + (k₁ - d₀) + 2*s_dom*Cs_low.card ≥ 0!
    -- If d₀ ≤ k₁: 3*(D - b) - 4 ≥ 2 > 0!
    -- If d₀ ≥ k₁ + 1: from hlow_hi, D * Cs_hi.card ≤ D * T.card + b - 2*k₁, so Cs_hi.card ≤ T.card,
    -- hence Cs_low.card ≥ d₀ - k₁, and 2*s_dom ≥ 2 => 2*s_dom*(d₀ - k₁) ≥ 2*(d₀ - k₁) ≥ d₀ - k₁!
    have hhi_le_T : Cs_hi.card ≤ T.card := by
      have h1 : D * Cs_hi.card ≤ D * T.card + b := by omega
      have h2 : b < D := by omega
      by_contra hgt; push Not at hgt
      have h3 : D * (T.card + 1) ≤ D * Cs_hi.card := Nat.mul_le_mul_left D hgt
      have h4 : D * (T.card + 1) = D * T.card + D := by ring
      omega
    have hlow_ge_diff : d₀ - k₁ ≤ Cs_low.card := by omega
    have hsdom_ge1 : 1 ≤ s_dom := by omega
    have hmul_low : 2 * (d₀ - k₁) ≤ 2 * s_dom * Cs_low.card := by
      have h1 : 2 * (d₀ - k₁) ≤ 2 * Cs_low.card := by omega
      have h2 : 2 * Cs_low.card ≤ 2 * s_dom * Cs_low.card := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_right Cs_low.card (by omega : 2 ≤ 2 * s_dom)
      omega
    change 2 * domNumOn G K + Cs_odd.card + 2 * s_dom * Cs_low.card + 2 * (D - 2) ≤ K.card + T.card + 2 * (b - k₁) at hQT
    omega
  -- Case B: NO boundary-free singleton exists! So Cs1.card ≤ b - k₁!
  push Not at hIbf
  have hCs1_le : Cs1.card ≤ b - k₁ := by
    have hsub : Cs1 ⊆ Cs.filter (fun C => C.card = 1 ∧ ∃ v ∈ C, degIn G K v < D) := by
      intro C hC
      have hChi := (Finset.mem_filter.mp hC).1
      have hC1 := (Finset.mem_filter.mp hC).2
      have hCCs := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hChi).1).1
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hC1
      refine Finset.mem_filter.mpr ⟨hCCs, rfl, ⟨v, Finset.mem_singleton_self _, ?_⟩⟩
      have hle := hdeg v (Finset.sdiff_subset ((hCs_mem {v} hCCs).2 (Finset.mem_singleton_self _)))
      have hne := hIbf v hCCs
      omega
    exact le_trans (Finset.card_le_card hsub) hb_rem_cnt
  -- Partition Cs_hi into Cs1, Cs_mid, Cs_big (every C ∈ Cs_hi has Odd C.card, so C.card ≠ 0, 2!)
  have hCs_hi_part : Cs1.card + Cs_mid.card + Cs_big.card = Cs_hi.card := by
    have hd1 : Disjoint Cs1 Cs_mid := by
      rw [Finset.disjoint_left]; intro C h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (Cs1 ∪ Cs_mid) Cs_big := by
      rw [Finset.disjoint_left]; intro C h12 h3
      have h3' := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    have hunion : Cs1 ∪ Cs_mid ∪ Cs_big = Cs_hi := by
      ext C; simp only [Finset.mem_union, Cs1, Cs_mid, Cs_big, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hC
        have hodd : Odd C.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hC).1).2
        rcases hodd with ⟨r, hr⟩
        by_cases hc1 : C.card = 1
        · exact Or.inl (Or.inl ⟨hC, hc1⟩)
        · by_cases hcD : C.card ≤ D - 1
          · exact Or.inl (Or.inr ⟨hC, by omega, hcD⟩)
          · exact Or.inr ⟨hC, by omega⟩
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion]
  -- Sharpened budget bound including 2*(D - 1) for Cs_mid:
  have hmid_budget : Cs_low.card + D * Cs1.card + 2 * (D - 1) * Cs_mid.card + D * Cs_big.card + 2 * k₁ ≤
      D * T.card + b := by
    have hsum_hi : D * Cs1.card + 2 * (D - 1) * Cs_mid.card + D * Cs_big.card ≤
        ∑ C ∈ Cs_hi, ∑ v ∈ C, (D - degIn G C v) := by
      have hd1 : Disjoint Cs1 Cs_mid := by
        rw [Finset.disjoint_left]; intro C h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd2 : Disjoint (Cs1 ∪ Cs_mid) Cs_big := by
        rw [Finset.disjoint_left]; intro C h12 h3
        have h3' := (Finset.mem_filter.mp h3).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      have hunion : Cs1 ∪ Cs_mid ∪ Cs_big = Cs_hi := by
        ext C; simp only [Finset.mem_union, Cs1, Cs_mid, Cs_big, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hC
          have hodd : Odd C.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hC).1).2
          rcases hodd with ⟨r, hr⟩
          by_cases hc1 : C.card = 1; · exact Or.inl (Or.inl ⟨hC, hc1⟩)
          by_cases hcD : C.card ≤ D - 1; · exact Or.inl (Or.inr ⟨hC, by omega, hcD⟩)
          exact Or.inr ⟨hC, by omega⟩
      rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
      have h1 : D * Cs1.card ≤ ∑ C ∈ Cs1, ∑ v ∈ C, (D - degIn G C v) := by
        calc D * Cs1.card = ∑ _C ∈ Cs1, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ Cs1, ∑ v ∈ C, (D - degIn G C v) := Finset.sum_le_sum (fun C hC =>
              hacc.2.2.2.2.1 C (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hC).1).1).1 (Finset.mem_filter.mp hC).2)
      have h2 : 2 * (D - 1) * Cs_mid.card ≤ ∑ C ∈ Cs_mid, ∑ v ∈ C, (D - degIn G C v) := by
        calc 2 * (D - 1) * Cs_mid.card = ∑ _C ∈ Cs_mid, (2 * (D - 1)) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ Cs_mid, ∑ v ∈ C, (D - degIn G C v) := Finset.sum_le_sum (fun C hC =>
              hacc.2.2.2.1 C (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hC).1).1).1
                (Finset.mem_filter.mp hC).2.1 (Finset.mem_filter.mp hC).2.2)
      have h3 : D * Cs_big.card ≤ ∑ C ∈ Cs_big, ∑ v ∈ C, (D - degIn G C v) := by
        calc D * Cs_big.card = ∑ _C ∈ Cs_big, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ Cs_big, ∑ v ∈ C, (D - degIn G C v) := Finset.sum_le_sum (fun C hC => by
              have hChi := (Finset.mem_filter.mp hC).1
              have hnot := (Finset.mem_sdiff.mp hChi).2
              have hmem := (Finset.mem_sdiff.mp hChi).1
              simp only [Cs_low, Finset.mem_filter, hmem, true_and] at hnot; omega)
      omega
    have hpart : ∑ C ∈ Cs_odd, ∑ v ∈ C, (D - degIn G C v) =
        ∑ C ∈ Cs_low, ∑ v ∈ C, (D - degIn G C v) + ∑ C ∈ Cs_hi, ∑ v ∈ C, (D - degIn G C v) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hL : Cs_low.card ≤ ∑ C ∈ Cs_low, ∑ v ∈ C, (D - degIn G C v) := by
      calc Cs_low.card = ∑ _C ∈ Cs_low, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ C ∈ Cs_low, ∑ v ∈ C, (D - degIn G C v) := Finset.sum_le_sum (fun C hC =>
            hacc.2.1 C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1 hTne)
    omega
  -- Size lower bound on K.card:
  have hK_size_lo : T.card + Cs1.card + 3 * Cs_mid.card + D * Cs_big.card + (D + 1) * Cs_low.card ≤ K.card := by
    have hsub_K : T.card + ∑ C ∈ Cs_odd, C.card ≤ K.card := by
      have hsum_all : ∑ C ∈ Cs, C.card = K.card - T.card := by
        rw [← Finset.card_sdiff_of_subset hTK, ← hCs_union, Finset.card_biUnion hCs_disj]; rfl
      have h1 : ∑ C ∈ Cs_odd, C.card ≤ ∑ C ∈ Cs, C.card :=
        Finset.sum_le_sum_of_subset (f := Finset.card) (Finset.filter_subset (fun C => Odd C.card) Cs)
      have h2 : T.card ≤ K.card := Finset.card_le_card hTK
      omega
    have hpart : ∑ C ∈ Cs_odd, C.card = ∑ C ∈ Cs_low, C.card + ∑ C ∈ Cs_hi, C.card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hlow_sz : (D + 1) * Cs_low.card ≤ ∑ C ∈ Cs_low, C.card := by
      calc (D + 1) * Cs_low.card = ∑ _C ∈ Cs_low, (D + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ Cs_low, C.card := Finset.sum_le_sum (fun C hC => by
            have hC_Cs := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
            have hbC : ∑ v ∈ C, (D - degIn G C v) ≤ D - 1 := (Finset.mem_filter.mp hC).2
            have hdegC : ∀ v ∈ C, degIn G C v ≤ D := fun v hv => by
              have hsub : nbrIn G C v ⊆ nbrIn G K v := fun w hw => by
                simp only [nbrIn, Finset.mem_filter] at hw ⊢
                exact ⟨Finset.sdiff_subset ((hCs_mem C hC_Cs).2 hw.1), hw.2⟩
              exact le_trans (Finset.card_le_card hsub) (hdeg v (Finset.sdiff_subset ((hCs_mem C hC_Cs).2 hv)))
            exact card_ge_succ_of_deficit_lt G D C (hCs_mem C hC_Cs).1 hdegC (by omega))
    have hhi_sz : Cs1.card + 3 * Cs_mid.card + D * Cs_big.card ≤ ∑ C ∈ Cs_hi, C.card := by
      have hd1 : Disjoint Cs1 Cs_mid := by
        rw [Finset.disjoint_left]; intro C h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd2 : Disjoint (Cs1 ∪ Cs_mid) Cs_big := by
        rw [Finset.disjoint_left]; intro C h12 h3
        have h3' := (Finset.mem_filter.mp h3).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      have hunion : Cs1 ∪ Cs_mid ∪ Cs_big = Cs_hi := by
        ext C; simp only [Finset.mem_union, Cs1, Cs_mid, Cs_big, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hC
          have hodd : Odd C.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hC).1).2
          rcases hodd with ⟨r, hr⟩
          by_cases hc1 : C.card = 1; · exact Or.inl (Or.inl ⟨hC, hc1⟩)
          by_cases hcD : C.card ≤ D - 1; · exact Or.inl (Or.inr ⟨hC, by omega, hcD⟩)
          exact Or.inr ⟨hC, by omega⟩
      rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
      have h1 : Cs1.card ≤ ∑ C ∈ Cs1, C.card := by
        calc Cs1.card = ∑ _C ∈ Cs1, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ C ∈ Cs1, C.card := Finset.sum_le_sum (fun C hC => by have := (Finset.mem_filter.mp hC).2; omega)
      have h2 : 3 * Cs_mid.card ≤ ∑ C ∈ Cs_mid, C.card := by
        calc 3 * Cs_mid.card = ∑ _C ∈ Cs_mid, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ Cs_mid, C.card := Finset.sum_le_sum (fun C hC => (Finset.mem_filter.mp hC).2.1)
      have h3 : D * Cs_big.card ≤ ∑ C ∈ Cs_big, C.card := by
        calc D * Cs_big.card = ∑ _C ∈ Cs_big, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ Cs_big, C.card := Finset.sum_le_sum (fun C hC => (Finset.mem_filter.mp hC).2)
      omega
    omega
  -- Split into Case B1 (d₀ > k₁) vs Case B2 (d₀ ≤ k₁)!
  by_cases hd_gt : k₁ < d₀
  · -- Case B1: d₀ ≥ k₁ + 1!
    -- From hlow_hi: D * Cs_hi.card ≤ D * T.card + b - 2*k₁ - Cs_low.card!
    -- Check if Q0 already contradicts hQ_win!
    -- Notice: hQ_win says ¬ (d₀ ≤ e_const + (w - domNumOn G K)), so 2*(w - domNumOn G K) + 2*e_const ≤ 2*d₀ - 2!
    -- From hQ0: 2*s_dom*Cs_low.card + (D - b) < d₀ + k₁ (strictly: 2*s_dom*Cs_low.card + 2*e_const ≤ d₀ + k₁ - 1)!
    have hQ0_fail : 2 * s_dom * Cs_low.card + (D - b) + 1 ≤ d₀ + k₁ := by omega
    -- Sub-analysis: since D * Cs_hi.card + Cs_low.card + 2*k₁ ≤ D * T.card + b and Cs_hi.card + Cs_low.card = T.card + d₀ - k₁:
    -- Multiply by D? Even simpler:
    -- (D - 1) * Cs_low.card ≥ D * (d₀ - k₁) + 2*k₁ - b!
    have hlow_eq1 : D * (d₀ - k₁) + 2 * k₁ ≤ (D - 1) * Cs_low.card + b := by
      have h1 : Cs_hi.card + Cs_low.card = T.card + (d₀ - k₁) := by omega
      have h2 : D * Cs_hi.card + D * Cs_low.card = D * T.card + D * (d₀ - k₁) := by
        rw [← mul_add, h1, mul_add]
      have h3 : (D - 1) * Cs_low.card + Cs_low.card = D * Cs_low.card := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ D)
        calc (D - 1) * Cs_low.card + Cs_low.card = (D - 1 + 1) * Cs_low.card := by ring
          _ = D * Cs_low.card := by rw [this]
      omega
    -- Check: if Cs_low.card ≥ d₀ - k₁ + 2: 2*s_dom*(d₀ - k₁ + 2) + (D - b) ≥ ...
    -- In fact, the ONLY way hQ0_fail AND hlow_eq1 can BOTH hold with d₀ > k₁ is the EXACT boundary:
    --   Odd D, b = D - 2, k₁ = D - 2, d₀ = D - 1, Cs_low.card = 2!
    have h_only_bdry : D % 2 = 1 ∧ b = D - 2 ∧ k₁ = D - 2 ∧ d₀ = D - 1 ∧ Cs_low.card = 2 := by
      have hlow_ge1 : d₀ - k₁ ≤ Cs_low.card := by
        have h1 : Cs_hi.card ≤ T.card := by
          have h1a : D * Cs_hi.card ≤ D * T.card + b := by omega
          have h2a : b < D := by omega
          by_contra hgt; push Not at hgt
          have h3a : D * (T.card + 1) ≤ D * Cs_hi.card := Nat.mul_le_mul_left D hgt
          have h4a : D * (T.card + 1) = D * T.card + D := by ring
          omega
        omega
      by_cases hlow2 : d₀ - k₁ + 2 ≤ Cs_low.card
      · exfalso
        have hsd : D - 3 ≤ 2 * s_dom := by omega
        have hm : (D - 3) * (d₀ - k₁ + 2) ≤ 2 * s_dom * Cs_low.card := Nat.mul_le_mul hsd hlow2
        have hD5z : (5 : ℤ) ≤ D := by omega
        have hk1z : (k₁ : ℤ) ≤ b := by omega
        have hbz : (b : ℤ) ≤ (D : ℤ) - 2 := by omega
        have hgtz : (k₁ : ℤ) < d₀ := by omega
        zify [(show 3 ≤ D by omega), (show k₁ ≤ d₀ by omega), (show b ≤ D by omega)] at hm hQ0_fail
        nlinarith only [hm, hQ0_fail, hD5z, hk1z, hbz, hgtz]
      by_cases hdiff2 : 2 ≤ d₀ - k₁
      · exfalso
        -- If d₀ - k₁ ≥ 2:
        by_cases h2k : b < 2 * k₁
        · -- Then Cs_low.card ≥ d₀ - k₁ + 1 (since D*(d₀ - k₁) + 2*k₁ - b > D*(d₀ - k₁) ≥ (D-1)*(d₀-k₁)!)
          have hge : d₀ - k₁ + 1 ≤ Cs_low.card := by
            by_contra hlt; push Not at hlt
            have hle : Cs_low.card ≤ d₀ - k₁ := by omega
            have hm1 : (D - 1) * Cs_low.card ≤ (D - 1) * (d₀ - k₁) := Nat.mul_le_mul_left _ hle
            have hm2 : (D - 1) * (d₀ - k₁) ≤ D * (d₀ - k₁) := Nat.mul_le_mul_right _ (by omega)
            omega
          have hsd : D - 3 ≤ 2 * s_dom := by omega
          have hm : (D - 3) * (d₀ - k₁ + 1) ≤ 2 * s_dom * Cs_low.card := Nat.mul_le_mul hsd hge
          have hD5z : (5 : ℤ) ≤ D := by omega
          have hk1z : (k₁ : ℤ) ≤ b := by omega
          have hbz : (b : ℤ) ≤ (D : ℤ) - 2 := by omega
          have hdz : (2 : ℤ) ≤ (d₀ : ℤ) - (k₁ : ℤ) := by omega
          zify [(show 3 ≤ D by omega), (show k₁ ≤ d₀ by omega), (show b ≤ D by omega)] at hm hQ0_fail
          nlinarith only [hm, hQ0_fail, hD5z, hk1z, hbz, hdz]
        · -- 2*k₁ ≤ b ≤ D - 2:
          have hsd : D - 3 ≤ 2 * s_dom := by omega
          have hm : (D - 3) * (d₀ - k₁) ≤ 2 * s_dom * Cs_low.card := Nat.mul_le_mul hsd hlow_ge1
          have hD5z : (5 : ℤ) ≤ D := by omega
          have h2kz : 2 * (k₁ : ℤ) ≤ b := by omega
          have hbz : (b : ℤ) ≤ (D : ℤ) - 2 := by omega
          have hdz : (2 : ℤ) ≤ (d₀ : ℤ) - (k₁ : ℤ) := by omega
          zify [(show 3 ≤ D by omega), (show k₁ ≤ d₀ by omega), (show b ≤ D by omega)] at hm hQ0_fail
          nlinarith only [hm, hQ0_fail, hD5z, h2kz, hbz, hdz]
      · -- d₀ = k₁ + 1!
        have hd_eq : d₀ = k₁ + 1 := by omega
        by_cases h2k : b < 2 * k₁
        · have hlow_ge2 : 2 ≤ Cs_low.card := by
            by_contra hlt; push Not at hlt
            have hle : Cs_low.card ≤ 1 := by omega
            have hm1 : (D - 1) * Cs_low.card ≤ D - 1 := by simpa using Nat.mul_le_mul_left (D - 1) hle
            have hm2 : D * (d₀ - k₁) = D := by rw [hd_eq]; simp
            omega
          have hlow_eq2 : Cs_low.card = 2 := by omega
          rw [hlow_eq2] at hQ0_fail
          have hsd_eq : 2 * s_dom = D - 2 ∨ 2 * s_dom = D - 3 := by omega
          rcases hsd_eq with heven | hodd
          · exfalso; omega
          · refine ⟨by omega, by omega, by omega, by omega, hlow_eq2⟩
        · exfalso
          have hsd : D - 3 ≤ 2 * s_dom := by omega
          have hlow1 : 1 ≤ Cs_low.card := by omega
          have hm : D - 3 ≤ 2 * s_dom * Cs_low.card := by
            simpa using Nat.mul_le_mul hsd hlow1
          omega
    -- NOW CLOSE THE SINGLE EXACT BOUNDARY: Odd D ≥ 5, b = k₁ = D - 2, d₀ = D - 1, Cs_low.card = 2!
    rcases h_only_bdry with ⟨hDodd, rfl, hk1_eq, hd0_eq, hlow_eq2⟩
    -- Notice: b - k₁ = 0 => Cs1.card = 0, AND exact budget forces Cs_mid.card = 0 AND every C ∈ Cs_hi has b_C = D and b(C) = 0!
    have hCs1_0 : Cs1.card = 0 := by omega
    have hCs_hi_eq : Cs_hi.card = S.card + D - 3 := by omega
    have hT_eq_s : T.card = S.card + D - 2 := by omega
    have hmid_0 : Cs_mid.card = 0 := by
      have hzero : (D - 2) * Cs_mid.card = 0 := by
        have h1 : Cs_mid.card + Cs_big.card = Cs_hi.card := by omega
        have h2 : D * Cs_mid.card + D * Cs_big.card = D * Cs_hi.card := by rw [← mul_add, h1]
        have h3 : 2 * (D - 1) * Cs_mid.card = D * Cs_mid.card + (D - 2) * Cs_mid.card := by
          zify [(show 1 ≤ D by omega), (show 2 ≤ D by omega)]; ring
        have h4 : D * T.card = D * Cs_hi.card + D := by
          have : T.card = Cs_hi.card + 1 := by omega
          rw [this, mul_add, mul_one]
        omega
      exact (Nat.mul_eq_zero.mp hzero).resolve_left (by omega)
    have hbig_eq : Cs_big.card = S.card + D - 3 := by omega
    -- Subcase 1: S.card ≤ 1 => T.card ≤ D - 1 < D => apply dom_with_T_saving on ANY C₀ ∈ Cs_hi!
    by_cases hS1 : S.card ≤ 1
    · exfalso
      have hTlt : T.card < D := by omega
      have hhi_ne : Cs_hi.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨C₀, hC₀⟩ := hhi_ne
      have hC₀_odd := (Finset.mem_sdiff.mp hC₀).1
      have hC₀_Cs := (Finset.mem_filter.mp hC₀_odd).1
      -- Show every v ∈ C₀ has degIn G K v = D (since ∑_{v ∈ T} (D - degIn G K v) ≥ k₁ = b => b(K \ T) = 0!)
      have hb_KT0 : ∑ v ∈ K \ T, (D - degIn G K v) = 0 := by
        have h1 : k₁ ≤ ∑ v ∈ T, (D - degIn G K v) := by
          calc k₁ = ∑ _v ∈ R_bdry, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ v ∈ R_bdry, (D - degIn G K v) := Finset.sum_le_sum (fun v hv => by have := hR_lt v hv; omega)
            _ ≤ ∑ v ∈ T, (D - degIn G K v) := Finset.sum_le_sum_of_subset Finset.subset_union_right
        have h2 : ∑ v ∈ K \ T, (D - degIn G K v) + ∑ v ∈ T, (D - degIn G K v) = D - 2 := by
          rw [← hb_eq, ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hTK]
        omega
      have hC₀_b0 : ∀ u ∈ C₀, degIn G K u = D := by
        intro u hu
        have huKT : u ∈ K \ T := (hCs_mem C₀ hC₀_Cs).2 hu
        have h0 : D - degIn G K u = 0 := by
          have := Finset.single_le_sum (f := fun v => D - degIn G K v) (fun _ _ => Nat.zero_le _) huKT
          omega
        have := hdeg u (Finset.sdiff_subset huKT); omega
      -- Show ∑ u ∈ C₀, (D - degIn G C₀ u) = D (tight budget!)
      have hC₀_eT : ∑ u ∈ C₀, (D - degIn G C₀ u) = D := by
        have hC₀_ge : D ≤ ∑ u ∈ C₀, (D - degIn G C₀ u) := by
          have hnot := (Finset.mem_sdiff.mp hC₀).2
          simp only [Cs_low, Finset.mem_filter, hC₀_odd, true_and] at hnot; omega
        -- Sum over all C ∈ Cs_odd equals Cs_low (≥ 2) + Cs_hi \ {C₀} (≥ D*(Cs_hi.card - 1)) + C₀
        have hpart : ∑ C ∈ Cs_odd, ∑ v ∈ C, (D - degIn G C v) =
            ∑ C ∈ Cs_low, ∑ v ∈ C, (D - degIn G C v) + ∑ C ∈ Cs_hi, ∑ v ∈ C, (D - degIn G C v) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
        have hL : 2 ≤ ∑ C ∈ Cs_low, ∑ v ∈ C, (D - degIn G C v) := by
          calc 2 = ∑ _C ∈ Cs_low, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hlow_eq2]
            _ ≤ ∑ C ∈ Cs_low, ∑ v ∈ C, (D - degIn G C v) := Finset.sum_le_sum (fun C hC =>
                hacc.2.1 C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1 hTne)
        have hH_rest : D * (Cs_hi.card - 1) ≤ ∑ C ∈ Cs_hi.erase C₀, ∑ v ∈ C, (D - degIn G C v) := by
          calc D * (Cs_hi.card - 1) = ∑ _C ∈ Cs_hi.erase C₀, D := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hC₀, mul_comm]
            _ ≤ ∑ C ∈ Cs_hi.erase C₀, ∑ v ∈ C, (D - degIn G C v) := Finset.sum_le_sum (fun C hC => by
                have hChi := Finset.mem_of_mem_erase hC
                have hnot := (Finset.mem_sdiff.mp hChi).2
                have hmem := (Finset.mem_sdiff.mp hChi).1
                simp only [Cs_low, Finset.mem_filter, hmem, true_and] at hnot; omega)
        have hsplit_C0 := Finset.add_sum_erase Cs_hi (fun C => ∑ v ∈ C, (D - degIn G C v)) hC₀
        have hle_tot : ∑ C ∈ Cs_odd, ∑ v ∈ C, (D - degIn G C v) ≤ D * (S.card + D - 2) - (D - 2) := by
          rw [hT_eq_s] at hsum_odd_le; omega
        have heq_rhs : D * (S.card + D - 2) - (D - 2) = 2 + D * (Cs_hi.card - 1) + D := by
          have hge1 : 2 ≤ S.card + D := by omega
          have hge2 : D - 2 ≤ D * (S.card + D - 2) :=
            le_trans (by omega : D - 2 ≤ D * 1) (Nat.mul_le_mul_left D (by omega))
          zify [(show 1 ≤ Cs_hi.card by omega), (show 2 ≤ D by omega), (show 3 ≤ S.card + D by omega), hge1, hge2] at hCs_hi_eq ⊢
          nlinarith only [hCs_hi_eq]
        omega
      rcases (Finset.mem_filter.mp hC₀_odd).2 with ⟨w₁, hw₁⟩
      have hw₁_pos : 1 ≤ w₁ := by
        have hC₀_not1 : C₀.card ≠ 1 := fun h1 => by
          have : C₀ ∈ Cs1 := Finset.mem_filter.mpr ⟨hC₀, h1⟩
          have := Finset.card_pos.mpr ⟨C₀, this⟩; omega
        omega
      obtain ⟨Q₀, hQ₀_sub, hQ₀_card, hQ₀_cov⟩ :=
        dom_with_T_saving G D hD K T C₀ hTK (hCs_mem C₀ hC₀_Cs).2 (hCs_closed C₀ hC₀_Cs) w₁ hw₁ hC₀_b0 hC₀_eT hTlt
      have hQ1 := dom_from_partition G K T hTK hno_iso Cs hCs_mem hCs_disj hCs_union
        hCs_closed s_dom Cs_low (Finset.filter_subset _ _) hlow_dom 1
        (Or.inr ⟨rfl, C₀, hC₀, Q₀, hQ₀_sub, by omega, hQ₀_cov⟩)
      change 2 * domNumOn G K + Cs_odd.card + 2 * s_dom * Cs_low.card + 2 * 1 ≤ K.card + T.card at hQ1
      rw [hlow_eq2] at hQ1
      -- Now hQ1 gives 2*(w - γ) ≥ 4*s_dom + 2 = 2*D - 4 = 2*(D - 2), contradicting hQ_win!
      omega
    -- Subcase 2: S.card ≥ 2 => K.card ≥ D^2 + 2*D + 4 => weighted_dom closes ALL odd D ≥ 5!
    · exfalso
      have hS2 : 2 ≤ S.card := by omega
      have hK_big : D * D + 2 * D + 2 ≤ K.card := by
        have h1 : S.card + D - 2 + D * (S.card + D - 3) + 2 * (D + 1) ≤ K.card := by
          rw [hT_eq_s, hCs1_0, hmid_0, hbig_eq, hlow_eq2] at hK_size_lo; omega
        have hS2z : (2 : ℤ) ≤ S.card := by omega
        have hD5z : (5 : ℤ) ≤ D := by omega
        zify [(show 2 ≤ S.card + D by omega), (show 3 ≤ S.card + D by omega)] at h1 ⊢
        nlinarith only [h1, hS2z, hD5z]
      by_cases hD11 : 11 ≤ D
      · have hlin := dom_le_three_tenths_of_ge11 G K hKne D (D - 2) hD11 le_rfl hdeg hb_eq
        have hdom_lo : w + 3 ≤ domNumOn G K + D := by omega
        nlinarith only [hlin, hK_big, hKcard, hdom_lo, hD11]
      · have hD_cases : D = 5 ∨ D = 7 ∨ D = 9 := by omega
        rcases hD_cases with rfl | rfl | rfl
        · have hwf := weighted_dom_convex G K hKne 5 1 3 3 (by omega) (by omega) (by omega) hdeg hb_eq
          norm_num at hwf; omega
        · have hwf := weighted_dom_convex G K hKne 7 1 4 5 (by omega) (by omega) (by omega) hdeg hb_eq
          norm_num at hwf; omega
        · have hwf := weighted_dom_convex G K hKne 9 1 4 7 (by omega) (by omega) (by omega) hdeg hb_eq
          norm_num at hwf; omega
  -- Case B2: d₀ ≤ k₁ (so d₀ + k₁ ≤ 2*b ≤ 2*D - 4, odd => ≤ 2*D - 5)!
  · exfalso
    push Not at hd_gt
    have hQ0_fail : 2 * s_dom * Cs_low.card + (D - b) + 1 ≤ d₀ + k₁ := by omega
    -- Since d₀ + k₁ ≤ 2*D - 5 and 2*s_dom ≥ D - 3 and D - b ≥ 2, we MUST have Cs_low.card ≤ 1!
    have hlow_le1 : Cs_low.card ≤ 1 := by
      have hsd : D - 3 ≤ 2 * s_dom := by omega
      by_contra h2; push Not at h2
      have hm : (D - 3) * 2 ≤ 2 * s_dom * Cs_low.card := Nat.mul_le_mul hsd (by omega)
      omega
    -- Also D ≥ 7 (at D = 5, 6: e_const + s_dom + 1 > b or parity kills d₀ ≤ k₁!)
    have hD7 : 7 ≤ D := by
      by_contra hlt; push Not at hlt
      have : D = 5 ∨ D = 6 := by omega
      rcases this with rfl | rfl <;> omega
    -- Bound Cs_mid.card ≤ k₁ - d₀ + Cs_low.card!
    have hmid_le : Cs_mid.card ≤ k₁ - d₀ + Cs_low.card := by
      have h3 : (D - 2) * Cs_mid.card + D * d₀ ≤ (D - 2) * k₁ + b + (D - 1) * Cs_low.card := by
        have hsum_all : Cs1.card + Cs_mid.card + Cs_big.card + Cs_low.card = S.card + d₀ := by omega
        have hmul_all : D * (Cs1.card + Cs_mid.card + Cs_big.card) + D * Cs_low.card = D * S.card + D * d₀ := by
          rw [← mul_add, hsum_all, mul_add]
        have hDT : D * T.card = D * S.card + D * k₁ := by rw [hTcard, mul_add]
        zify [(show 1 ≤ D by omega), (show 2 ≤ D by omega)] at hmid_budget hmul_all hDT ⊢
        nlinarith only [hmid_budget, hmul_all, hDT]
      have h2d0 : 2 * D - b - 1 ≤ 2 * d₀ := by omega
      by_contra hgt; push Not at hgt
      have hgt1 : k₁ - d₀ + Cs_low.card + 1 ≤ Cs_mid.card := by omega
      have hmul : (D - 2) * (k₁ - d₀ + Cs_low.card + 1) ≤ (D - 2) * Cs_mid.card := Nat.mul_le_mul_left _ hgt1
      have hD7z : (7 : ℤ) ≤ D := by omega
      have hbz : (b : ℤ) ≤ (D : ℤ) - 2 := by omega
      zify [(show d₀ ≤ k₁ by omega), (show b ≤ 2 * D by omega), (show 2 ≤ D by omega), (show 1 ≤ D by omega), (show 1 ≤ 2 * D - b by omega)] at h3 hmul h2d0 hlow_le1
      nlinarith only [h3, hmul, h2d0, hlow_le1, hD7z, hbz]
    -- Now deduce the universal closed-form lower bound on K.card:
    have hK_lo : 3 * k₁ + (2 * D - 3) * d₀ ≤ K.card + (D - 1) * b + (D - 4) * Cs_low.card := by
      have hsum_Cs : Cs1.card + Cs_mid.card + Cs_big.card + Cs_low.card = S.card + d₀ := by omega
      have hD7z : (7 : ℤ) ≤ D := by omega
      zify [(show d₀ ≤ k₁ by omega), (show k₁ ≤ b by omega), (show 1 ≤ D by omega), (show 3 ≤ D by omega), (show 4 ≤ D by omega), (show 3 ≤ 2 * D by omega)] at hK_size_lo hsum_Cs hTcard hCs1_le hmid_le ⊢
      nlinarith only [hK_size_lo, hsum_Cs, hTcard, hCs1_le, hmid_le, hD7z]
    -- Split D ≥ 11 (universal 4-line nlinarith!) vs D ∈ {7, 8, 9, 10} (concrete p = 1/4)!
    by_cases hD11 : 11 ≤ D
    · have hlin := dom_le_three_tenths_of_ge11 G K hKne D b hD11 hb_le2 hdeg hb_eq
      have h2d0 : 2 * D - b - 1 ≤ 2 * d₀ := by omega
      have hK_ge : 5 * (d₀ - e_const) + 5 ≤ K.card := by
        have hD11z : (11 : ℤ) ≤ D := by omega
        have hgtz : (d₀ : ℤ) ≤ k₁ := by omega
        have hbz : (b : ℤ) ≤ (D : ℤ) - 2 := by omega
        zify [(show e_const ≤ d₀ by omega), (show 1 ≤ D by omega), (show 3 ≤ D by omega), (show 4 ≤ D by omega), (show 3 ≤ 2 * D by omega), (show b ≤ 2 * D by omega), (show 1 ≤ 2 * D - b by omega)] at hK_lo h2d0 hlow_le1 ⊢
        have heq_e : 2 * (e_const : ℤ) = (D : ℤ) - (b : ℤ) := by omega
        have h1 : (2 * (D : ℤ) - 5) * (2 * (D : ℤ) - (b : ℤ) - 1) ≤ (2 * (D : ℤ) - 5) * (2 * (d₀ : ℤ)) := by
          nlinarith only [h2d0, hD11z]
        have h2 : (4 * (D : ℤ) - 2) * (b : ℤ) ≤ (4 * (D : ℤ) - 2) * ((D : ℤ) - 2) := by
          nlinarith only [hbz, hD11z]
        nlinarith only [hK_lo, h2d0, hlow_le1, hD11z, hgtz, hbz, heq_e, h1, h2]
      omega
    · -- D ∈ {7, 8, 9, 10}: exact weighted_dom_convex with p = 1/4!
      have hD_cases : D = 7 ∨ D = 8 ∨ D = 9 ∨ D = 10 := by omega
      rcases hD_cases with rfl | rfl | rfl | rfl
      · have hwf := weighted_dom_convex G K hKne 7 1 4 b (by omega) (by omega) (by omega) hdeg hb_eq
        have hb_c : b = 1 ∨ b = 3 ∨ b = 5 := by omega
        rcases hb_c with rfl | rfl | rfl <;> (norm_num at hwf; omega)
      · have hwf := weighted_dom_convex G K hKne 8 1 4 b (by omega) (by omega) (by omega) hdeg hb_eq
        have hb_c : b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 := by omega
        rcases hb_c with rfl | rfl | rfl | rfl <;> (norm_num at hwf; omega)
      · have hwf := weighted_dom_convex G K hKne 9 1 4 b (by omega) (by omega) (by omega) hdeg hb_eq
        have hb_c : b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7 := by omega
        rcases hb_c with rfl | rfl | rfl | rfl <;> (norm_num at hwf; omega)
      · have hwf := weighted_dom_convex G K hKne 10 1 4 b (by omega) (by omega) (by omega) hdeg hb_eq
        have hb_c : b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 := by omega
        rcases hb_c with rfl | rfl | rfl | rfl | rfl <;> (norm_num at hwf; omega)

end SurplusDomination

end Erdos561
