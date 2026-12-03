module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Erdos561.BaseCases.UniversalD2
public import Erdos561.Engine.Domination

@[expose] public section

/-!
# 2-Factor `2/5` Domination Theorem for `D = 4`

Using `hasABColoring_even_even` (`EdgeColoring.lean`) and `deg_le_two_comp_path_or_cycle`
(`UniversalD2.lean`), this module proves the **8-Line 2-Factor `2/5` Domination Theorem**:

- For any `K ⊆ Fin N` with `∀ v ∈ K, degIn G K v ≤ 4` and total internal deficit
  `b := ∑ v ∈ K, (4 - degIn G K v) ≤ 2`:
  $$5 \cdot \mathrm{domNumOn}\; G\; K \le 2 \cdot |K| + b.$$
  In particular:
  - `b = 0` (`4`-regular): `5 * domNumOn G K ≤ 2 * K.card`.
  - `b = 2` (`D = 4, b = 2` component): `5 * domNumOn G K ≤ 2 * K.card + 2`.
-/

namespace Erdos561

open SimpleGraph Finset

section DominationD4
open Classical

/-! ### Part 1: Finite Product Expectation Lemma (Pure Finite Sums over `ℚ`) -/

/-- A finite rational probability distribution on subsets of `C`. -/
structure SubsetDist (N : ℕ) (C : Finset (Fin N)) where
  outcomes : List (Finset (Fin N) × ℚ)
  sub_C : ∀ p ∈ outcomes, p.1 ⊆ C
  nonneg : ∀ p ∈ outcomes, 0 ≤ p.2
  sum_one : (outcomes.map Prod.snd).sum = 1

namespace SubsetDist

/-- Expected cardinality `E[|S|]` under `d`. -/
def expCard {N : ℕ} {C : Finset (Fin N)} (d : SubsetDist N C) : ℚ :=
  (d.outcomes.map (fun p => (p.1.card : ℚ) * p.2)).sum

/-- Probability `Pr[Disjoint S T]` under `d`. -/
def probDisjoint {N : ℕ} {C : Finset (Fin N)} (d : SubsetDist N C) (T : Finset (Fin N)) : ℚ :=
  (d.outcomes.map (fun p => if Disjoint p.1 T then p.2 else 0)).sum

lemma probDisjoint_nonneg {N : ℕ} {C : Finset (Fin N)} (d : SubsetDist N C) (T : Finset (Fin N)) :
    0 ≤ d.probDisjoint T := by
  unfold probDisjoint
  refine List.sum_nonneg ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  split_ifs
  · exact d.nonneg p hp
  · exact le_rfl

lemma probDisjoint_le_one {N : ℕ} {C : Finset (Fin N)} (d : SubsetDist N C) (T : Finset (Fin N)) :
    d.probDisjoint T ≤ 1 := by
  rw [← d.sum_one]
  unfold probDisjoint
  have hle : ∀ l : List (Finset (Fin N) × ℚ), (∀ p ∈ l, 0 ≤ p.2) →
      (l.map (fun p => if Disjoint p.1 T then p.2 else 0)).sum ≤ (l.map Prod.snd).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp0 := hl p (List.mem_cons_self ..)
      have hps := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
      split_ifs <;> linarith
  exact hle d.outcomes d.nonneg

lemma probDisjoint_empty {N : ℕ} {C : Finset (Fin N)} (d : SubsetDist N C) :
    d.probDisjoint ∅ = 1 := by
  unfold probDisjoint
  have h : d.outcomes.map (fun p => if Disjoint p.1 ∅ then p.2 else 0) = d.outcomes.map Prod.snd := by
    refine List.map_congr_left (fun p _ => by simp)
  rw [h, d.sum_one]

lemma probDisjoint_anti {N : ℕ} {C : Finset (Fin N)} (d : SubsetDist N C)
    {T₁ T₂ : Finset (Fin N)} (hsub : T₁ ⊆ T₂) :
    d.probDisjoint T₂ ≤ d.probDisjoint T₁ := by
  unfold probDisjoint
  have hle : ∀ l : List (Finset (Fin N) × ℚ), (∀ p ∈ l, 0 ≤ p.2) →
      (l.map (fun p => if Disjoint p.1 T₂ then p.2 else 0)).sum ≤
      (l.map (fun p => if Disjoint p.1 T₁ then p.2 else 0)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp0 := hl p (List.mem_cons_self ..)
      have hps := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
      by_cases h2 : Disjoint p.1 T₂
      · have h1 : Disjoint p.1 T₁ := Disjoint.mono_right hsub h2
        simp only [h2, h1, ↓reduceIte]; linarith
      · simp only [h2, ↓reduceIte]
        split_ifs <;> linarith
  exact hle d.outcomes d.nonneg

/-- Product of two independent distributions on disjoint Finsets `C₁, C₂`. -/
def prod {N : ℕ} {C₁ C₂ : Finset (Fin N)} (d₁ : SubsetDist N C₁) (d₂ : SubsetDist N C₂) :
    SubsetDist N (C₁ ∪ C₂) where
  outcomes := d₁.outcomes.flatMap (fun p => d₂.outcomes.map (fun q => (p.1 ∪ q.1, p.2 * q.2)))
  sub_C := by
    intro r hr
    rcases List.mem_flatMap.mp hr with ⟨p, hp, hq'⟩
    rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
    exact Finset.union_subset_union (d₁.sub_C p hp) (d₂.sub_C q hq)
  nonneg := by
    intro r hr
    rcases List.mem_flatMap.mp hr with ⟨p, hp, hq'⟩
    rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
    exact mul_nonneg (d₁.nonneg p hp) (d₂.nonneg q hq)
  sum_one := by
    have hsum : ∀ (l₁ l₂ : List (Finset (Fin N) × ℚ)),
        ((l₁.flatMap (fun p => l₂.map (fun q => (p.1 ∪ q.1, p.2 * q.2)))).map Prod.snd).sum =
        (l₁.map Prod.snd).sum * (l₂.map Prod.snd).sum := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp
      | cons p ps ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_map, Function.comp_def, ih]
        have hmul : (l₂.map (fun q => p.2 * q.2)).sum = p.2 * (l₂.map Prod.snd).sum := by
          clear ih; induction l₂ with
          | nil => simp
          | cons q qs ih2 => simp [ih2, mul_add]
        rw [hmul]; ring
    rw [hsum, d₁.sum_one, d₂.sum_one, mul_one]

lemma expCard_prod {N : ℕ} {C₁ C₂ : Finset (Fin N)} (hdisj : Disjoint C₁ C₂)
    (d₁ : SubsetDist N C₁) (d₂ : SubsetDist N C₂) :
    (d₁.prod d₂).expCard = d₁.expCard + d₂.expCard := by
  unfold expCard prod
  have hsum : ∀ (l₁ : List (Finset (Fin N) × ℚ)), (∀ p ∈ l₁, p.1 ⊆ C₁) →
      ((l₁.flatMap (fun p => d₂.outcomes.map (fun q => (p.1 ∪ q.1, p.2 * q.2)))).map
        (fun r => (r.1.card : ℚ) * r.2)).sum =
      (l₁.map (fun p => (p.1.card : ℚ) * p.2)).sum * (d₂.outcomes.map Prod.snd).sum +
      (l₁.map Prod.snd).sum * (d₂.outcomes.map (fun q => (q.1.card : ℚ) * q.2)).sum := by
    intro l₁ hl₁
    induction l₁ with
    | nil => simp
    | cons p ps ih =>
      have hpC : p.1 ⊆ C₁ := hl₁ p (List.mem_cons_self ..)
      have hps := ih (fun r hr => hl₁ r (List.mem_cons_of_mem p hr))
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def, hps]
      have hinner : (d₂.outcomes.map (fun q => ((p.1 ∪ q.1).card : ℚ) * (p.2 * q.2))).sum =
          (p.1.card : ℚ) * p.2 * (d₂.outcomes.map Prod.snd).sum +
          p.2 * (d₂.outcomes.map (fun q => (q.1.card : ℚ) * q.2)).sum := by
        have hgo : ∀ l₂ : List (Finset (Fin N) × ℚ), (∀ q ∈ l₂, q.1 ⊆ C₂) →
            (l₂.map (fun q => ((p.1 ∪ q.1).card : ℚ) * (p.2 * q.2))).sum =
            (p.1.card : ℚ) * p.2 * (l₂.map Prod.snd).sum +
            p.2 * (l₂.map (fun q => (q.1.card : ℚ) * q.2)).sum := by
          intro l₂ hl₂
          induction l₂ with
          | nil => simp
          | cons q qs ih2 =>
            have hqC : q.1 ⊆ C₂ := hl₂ q (List.mem_cons_self ..)
            have hdj : Disjoint p.1 q.1 := Disjoint.mono hpC hqC hdisj
            simp only [List.map_cons, List.sum_cons, Finset.card_union_of_disjoint hdj, Nat.cast_add,
              ih2 (fun r hr => hl₂ r (List.mem_cons_of_mem q hr))]
            ring
        exact hgo d₂.outcomes d₂.sub_C
      rw [hinner]; ring
  rw [hsum d₁.outcomes d₁.sub_C, d₁.sum_one, d₂.sum_one]; ring

lemma probDisjoint_prod {N : ℕ} {C₁ C₂ : Finset (Fin N)}
    (d₁ : SubsetDist N C₁) (d₂ : SubsetDist N C₂) (T : Finset (Fin N)) :
    (d₁.prod d₂).probDisjoint T = d₁.probDisjoint (T ∩ C₁) * d₂.probDisjoint (T ∩ C₂) := by
  unfold probDisjoint prod
  have h1 : ∀ l₁ : List (Finset (Fin N) × ℚ), (∀ p ∈ l₁, p.1 ⊆ C₁) →
      ((l₁.flatMap (fun p => d₂.outcomes.map (fun q => (p.1 ∪ q.1, p.2 * q.2)))).map
        (fun r => if Disjoint r.1 T then r.2 else 0)).sum =
      (l₁.map (fun p => if Disjoint p.1 (T ∩ C₁) then p.2 else 0)).sum *
      (d₂.outcomes.map (fun q => if Disjoint q.1 (T ∩ C₂) then q.2 else 0)).sum := by
    intro l₁ hl₁
    induction l₁ with
    | nil => simp
    | cons p ps ih =>
      have hpC : p.1 ⊆ C₁ := hl₁ p (List.mem_cons_self ..)
      have hps := ih (fun r hr => hl₁ r (List.mem_cons_of_mem p hr))
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def, hps]
      have hinner : (d₂.outcomes.map (fun q => if Disjoint (p.1 ∪ q.1) T then p.2 * q.2 else 0)).sum =
          (if Disjoint p.1 (T ∩ C₁) then p.2 else 0) *
          (d₂.outcomes.map (fun q => if Disjoint q.1 (T ∩ C₂) then q.2 else 0)).sum := by
        have hgo : ∀ l₂ : List (Finset (Fin N) × ℚ), (∀ q ∈ l₂, q.1 ⊆ C₂) →
            (l₂.map (fun q => if Disjoint (p.1 ∪ q.1) T then p.2 * q.2 else 0)).sum =
            (if Disjoint p.1 (T ∩ C₁) then p.2 else 0) *
            (l₂.map (fun q => if Disjoint q.1 (T ∩ C₂) then q.2 else 0)).sum := by
          intro l₂ hl₂
          induction l₂ with
          | nil => simp
          | cons q qs ih2 =>
            have hqC : q.1 ⊆ C₂ := hl₂ q (List.mem_cons_self ..)
            have hiff : Disjoint (p.1 ∪ q.1) T ↔ Disjoint p.1 (T ∩ C₁) ∧ Disjoint q.1 (T ∩ C₂) := by
              rw [Finset.disjoint_union_left]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨Disjoint.mono_right Finset.inter_subset_left h1, Disjoint.mono_right Finset.inter_subset_left h2⟩
              · rintro ⟨h1, h2⟩
                refine ⟨?_, ?_⟩
                · rw [Finset.disjoint_left]; intro x hxp hxT
                  exact Finset.disjoint_left.mp h1 hxp (Finset.mem_inter.mpr ⟨hxT, hpC hxp⟩)
                · rw [Finset.disjoint_left]; intro x hxq hxT
                  exact Finset.disjoint_left.mp h2 hxq (Finset.mem_inter.mpr ⟨hxT, hqC hxq⟩)
            simp only [List.map_cons, List.sum_cons, ih2 (fun r hr => hl₂ r (List.mem_cons_of_mem q hr))]
            by_cases h1 : Disjoint p.1 (T ∩ C₁) <;> by_cases h2 : Disjoint q.1 (T ∩ C₂)
            · have h12 : Disjoint (p.1 ∪ q.1) T := hiff.mpr ⟨h1, h2⟩
              simp [h1, h2, h12]; ring
            · have h12 : ¬ Disjoint (p.1 ∪ q.1) T := fun h => h2 (hiff.mp h).2
              simp [h1, h2, h12]
            · have h12 : ¬ Disjoint (p.1 ∪ q.1) T := fun h => h1 (hiff.mp h).1
              simp [h1, h2, h12]
            · have h12 : ¬ Disjoint (p.1 ∪ q.1) T := fun h => h1 (hiff.mp h).1
              simp [h1, h2, h12]
        exact hgo d₂.outcomes d₂.sub_C
      rw [hinner]; ring
  exact h1 d₁.outcomes d₁.sub_C

/-- **Fundamental First-Moment Domination Lemma**:
For ANY `SubsetDist N K` `d`,
`(domNumOn G K : ℚ) ≤ d.expCard + ∑ v ∈ K, d.probDisjoint (insert v (nbrIn G K v))`. -/
theorem domNumOn_le_exp {N : ℕ} (G : SimpleGraph (Fin N)) {K : Finset (Fin N)}
    (d : SubsetDist N K) :
    (domNumOn G K : ℚ) ≤ d.expCard + ∑ v ∈ K, d.probDisjoint (insert v (nbrIn G K v)) := by
  let Ncl : Fin N → Finset (Fin N) := fun v => insert v (nbrIn G K v)
  have hpoint : ∀ p ∈ d.outcomes,
      (domNumOn G K : ℚ) * p.2 ≤
        (p.1.card : ℚ) * p.2 + ∑ v ∈ K, (if Disjoint p.1 (Ncl v) then p.2 else 0) := by
    intro p hp
    have hpK := d.sub_C p hp
    have hp0 := d.nonneg p hp
    let U : Finset (Fin N) := K.filter (fun v => Disjoint p.1 (Ncl v))
    have hdom : IsDomSet G K (p.1 ∪ U) := by
      refine ⟨Finset.union_subset hpK (Finset.filter_subset _ _), fun v hvK => ?_⟩
      by_cases hdj : Disjoint p.1 (Ncl v)
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvK, hdj⟩))
      · rw [Finset.not_disjoint_iff] at hdj
        rcases hdj with ⟨u, huP, huN⟩
        rcases Finset.mem_insert.mp huN with rfl | huNbr
        · exact Or.inl (Finset.mem_union_left _ huP)
        · exact Or.inr ⟨u, Finset.mem_union_left _ huP, (Finset.mem_filter.mp huNbr).2.symm⟩
    have hle_nat : domNumOn G K ≤ p.1.card + U.card :=
      le_trans (domNumOn_le_of_isDomSet G hdom) (Finset.card_union_le p.1 U)
    have hle_q : (domNumOn G K : ℚ) ≤ (p.1.card : ℚ) + (U.card : ℚ) := by exact_mod_cast hle_nat
    have hsumU : ∑ v ∈ K, (if Disjoint p.1 (Ncl v) then p.2 else 0) = (U.card : ℚ) * p.2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsumU, ← add_mul]
    exact mul_le_mul_of_nonneg_right hle_q hp0
  have hsum_all : ∀ l : List (Finset (Fin N) × ℚ),
      (∀ p ∈ l, (domNumOn G K : ℚ) * p.2 ≤ (p.1.card : ℚ) * p.2 + ∑ v ∈ K, (if Disjoint p.1 (Ncl v) then p.2 else 0)) →
      (domNumOn G K : ℚ) * (l.map Prod.snd).sum ≤
        (l.map (fun p => (p.1.card : ℚ) * p.2)).sum +
        ∑ v ∈ K, (l.map (fun p => if Disjoint p.1 (Ncl v) then p.2 else 0)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      have hp := hl p (List.mem_cons_self ..)
      have hps := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
      rw [Finset.sum_add_distrib]
      linarith
  have hres := hsum_all d.outcomes hpoint
  rw [d.sum_one, mul_one] at hres
  exact hres

/-- Product over a finite list of disjoint Finsets `Cs` with distributions `ds`. -/
def prodList {N : ℕ} : (L : List (Σ C : Finset (Fin N), SubsetDist N C)) →
    SubsetDist N (L.foldr (fun x acc => x.1 ∪ acc) ∅)
  | [] => ⟨[(∅, 1)], by simp, by simp, by simp⟩
  | ⟨_, d⟩ :: rest => d.prod (prodList rest)

lemma expCard_prodList {N : ℕ} :
    ∀ (L : List (Σ C : Finset (Fin N), SubsetDist N C)),
      L.Pairwise (fun x y => Disjoint x.1 y.1) →
      (prodList L).expCard = (L.map (fun x => x.2.expCard)).sum
  | [], _ => by simp [prodList, expCard]
  | ⟨C, d⟩ :: rest, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
    have hdisj : Disjoint C (rest.foldr (fun x acc => x.1 ∪ acc) ∅) := by
      have hgo : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C)),
          (∀ y ∈ R, Disjoint C y.1) → Disjoint C (R.foldr (fun x acc => x.1 ∪ acc) ∅) := by
        intro R hR; induction R with
        | nil => simp
        | cons y ys ihR =>
          simp only [List.foldr_cons, Finset.disjoint_union_right]
          exact ⟨hR y (List.mem_cons_self ..), ihR (fun z hz => hR z (List.mem_cons_of_mem y hz))⟩
      exact hgo rest hhead
    simp only [prodList, List.map_cons, List.sum_cons]
    exact (expCard_prod hdisj d (prodList rest)).trans (by rw [expCard_prodList rest htail])

lemma probDisjoint_prodList {N : ℕ} :
    ∀ (L : List (Σ C : Finset (Fin N), SubsetDist N C)) (T : Finset (Fin N)),
      (prodList L).probDisjoint T = (L.map (fun x => x.2.probDisjoint (T ∩ x.1))).prod
  | [], T => by simp [prodList, probDisjoint]
  | ⟨C, d⟩ :: rest, T => by
    simp only [prodList, List.map_cons, List.prod_cons]
    refine (probDisjoint_prod d (prodList rest) T).trans ?_
    rw [probDisjoint_prodList rest]
    congr 1
    have hfold : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C)) (y : Σ C : Finset (Fin N), SubsetDist N C),
        y ∈ R → y.1 ⊆ R.foldr (fun x acc => x.1 ∪ acc) ∅ := by
      intro R y hy
      induction R with
      | nil => simp at hy
      | cons z zs ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Finset.subset_union_left
        · exact Finset.Subset.trans (ih hy') Finset.subset_union_right
    refine congrArg List.prod (List.map_congr_left (fun y hy => ?_))
    have hsub := hfold rest y hy
    have heq : (T ∩ rest.foldr (fun x acc => x.1 ∪ acc) ∅) ∩ y.1 = T ∩ y.1 := by
      ext v; simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨hT, _⟩, hy'⟩ => ⟨hT, hy'⟩, fun ⟨hT, hy'⟩ => ⟨⟨hT, hsub hy'⟩, hy'⟩⟩
    rw [heq]

end SubsetDist

/-! ### Part 2: Componentwise Distributions with Properties `(M1)` and `(M2)` -/

/-- A distribution `d` on `C` satisfies `(M1, M2)` with respect to the outside-facing set `Out ⊆ C` if:
- `(M1)`: every `u ∈ Out` has `Pr[u ∉ S] ≤ 3 / 4`,
- `(M2)`: every pair `u₁ ≠ u₂ ∈ Out` has `Pr[u₁ ∉ S ∧ u₂ ∉ S] ≤ 3 / 5`. -/
def HasM1M2 {N : ℕ} {C : Finset (Fin N)} (Out : Finset (Fin N)) (d : SubsetDist N C) : Prop :=
  (∀ u ∈ Out, d.probDisjoint {u} ≤ 3 / 4) ∧
  (∀ u₁ ∈ Out, ∀ u₂ ∈ Out, u₁ ≠ u₂ → d.probDisjoint {u₁, u₂} ≤ 3 / 5)

/-- Key consequence of `(M1, M2)` across all components:
If `v ∈ C_i` has `T_out := nbrIn G K v \ C_i` (its `G`-neighbors outside `C_i`), and every
other component `C_j` (`j ≠ i`) satisfies `HasM1M2 Out_j d_j` (where every vertex in `C_j`
with a neighbor outside `C_j` belongs to `Out_j`), then:
- If `|T_out| ≥ 1`: `∏_{j ≠ i} Pr[Disjoint S_j (T_out ∩ C_j)] ≤ 3 / 4`,
- If `|T_out| ≥ 2`: `∏_{j ≠ i} Pr[Disjoint S_j (T_out ∩ C_j)] ≤ 3 / 5`! -/
lemma prod_outside_probDisjoint_le {N : ℕ}
    (L : List (Σ C : Finset (Fin N), SubsetDist N C))
    (Out : Finset (Fin N) → Finset (Fin N))
    (hM : ∀ x ∈ L, HasM1M2 (Out x.1) x.2)
    (T_out : Finset (Fin N))
    (hT_sub : ∀ u ∈ T_out, ∃ x ∈ L, u ∈ Out x.1 ∧ u ∈ x.1) :
    (1 ≤ T_out.card → (L.map (fun x => x.2.probDisjoint (T_out ∩ x.1))).prod ≤ 3 / 4) ∧
    (2 ≤ T_out.card → (L.map (fun x => x.2.probDisjoint (T_out ∩ x.1))).prod ≤ 3 / 5) := by
  have hfac_bounds : ∀ x ∈ L, 0 ≤ x.2.probDisjoint (T_out ∩ x.1) ∧ x.2.probDisjoint (T_out ∩ x.1) ≤ 1 :=
    fun x _ => ⟨x.2.probDisjoint_nonneg _, x.2.probDisjoint_le_one _⟩
  -- Helper: product of list of elements in `[0, 1]` is `≤` any single element, and `≤` product of any 2 distinct elements!
  have hlist_prod_le_one : ∀ (ls : List ℚ), (∀ r ∈ ls, 0 ≤ r ∧ r ≤ 1) → ls.prod ≤ 1 := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons r rs ih =>
      simp only [List.prod_cons]
      have hr := hls r (List.mem_cons_self ..)
      have hrs := ih (fun x hx => hls x (List.mem_cons_of_mem r hx))
      exact mul_le_one₀ hr.2 (List.prod_nonneg (fun x hx => (hls x (List.mem_cons_of_mem r hx)).1)) hrs
  have hprod_le_one_elem : ∀ (l : List (Σ C : Finset (Fin N), SubsetDist N C)) (a : Σ C : Finset (Fin N), SubsetDist N C),
      (∀ x ∈ l, 0 ≤ x.2.probDisjoint (T_out ∩ x.1) ∧ x.2.probDisjoint (T_out ∩ x.1) ≤ 1) →
      a ∈ l → (l.map (fun x => x.2.probDisjoint (T_out ∩ x.1))).prod ≤ a.2.probDisjoint (T_out ∩ a.1) := by
    intro l a hb ha
    induction l with
    | nil => simp at ha
    | cons z zs ih =>
      simp only [List.map_cons, List.prod_cons]
      have hz := hb z (List.mem_cons_self ..)
      have hzs := fun x hx => hb x (List.mem_cons_of_mem z hx)
      have hzs_le1 : (zs.map (fun x => x.2.probDisjoint (T_out ∩ x.1))).prod ≤ 1 :=
        hlist_prod_le_one _ (fun r hr => by rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact hzs x hx)
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact mul_le_of_le_one_right hz.1 hzs_le1
      · exact le_trans (mul_le_of_le_one_left (List.prod_nonneg (fun r hr => by rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact (hzs x hx).1)) hz.2)
          (ih hzs ha')
  have hprod_le_two_elems : ∀ (l : List (Σ C : Finset (Fin N), SubsetDist N C)) (a b : Σ C : Finset (Fin N), SubsetDist N C),
      (∀ x ∈ l, 0 ≤ x.2.probDisjoint (T_out ∩ x.1) ∧ x.2.probDisjoint (T_out ∩ x.1) ≤ 1) →
      a ∈ l → b ∈ l → a.1 ≠ b.1 →
      (l.map (fun x => x.2.probDisjoint (T_out ∩ x.1))).prod ≤
        a.2.probDisjoint (T_out ∩ a.1) * b.2.probDisjoint (T_out ∩ b.1) := by
    intro l a b hb ha hb_m hne
    induction l with
    | nil => simp at ha
    | cons z zs ih =>
      simp only [List.map_cons, List.prod_cons]
      have hz := hb z (List.mem_cons_self ..)
      have hzs := fun x hx => hb x (List.mem_cons_of_mem z hx)
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb_m with hzb | hb'
        · exact absurd (congrArg Sigma.fst hzb).symm hne
        · exact mul_le_mul_of_nonneg_left (hprod_le_one_elem zs b hzs hb') hz.1
      · rcases List.mem_cons.mp hb_m with rfl | hb'
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hprod_le_one_elem zs a hzs ha') hz.1
        · exact le_trans (mul_le_of_le_one_left (List.prod_nonneg (fun r hr => by rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact (hzs x hx).1)) hz.2)
            (ih hzs ha' hb')
  constructor
  · intro h1
    obtain ⟨u, huT⟩ := Finset.card_pos.mp h1
    obtain ⟨x, hxL, huOut, huX⟩ := hT_sub u huT
    have hsub : {u} ⊆ T_out ∩ x.1 := Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨huT, huX⟩)
    exact le_trans (hprod_le_one_elem L x hfac_bounds hxL)
      (le_trans (x.2.probDisjoint_anti hsub) ((hM x hxL).1 u huOut))
  · intro h2
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T_out.card)
    obtain ⟨x₁, hx₁L, hu₁Out, hu₁X⟩ := hT_sub u₁ hu₁
    obtain ⟨x₂, hx₂L, hu₂Out, hu₂X⟩ := hT_sub u₂ hu₂
    by_cases hsame : x₁.1 = x₂.1
    · have hu₂X₁ : u₂ ∈ x₁.1 := by rw [hsame]; exact hu₂X
      have hu₂Out₁ : u₂ ∈ Out x₁.1 := by rw [hsame]; exact hu₂Out
      have hsub : ({u₁, u₂} : Finset (Fin N)) ⊆ T_out ∩ x₁.1 := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_inter.mpr ⟨hu₁, hu₁X⟩
        · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_inter.mpr ⟨hu₂, hu₂X₁⟩
      exact le_trans (hprod_le_one_elem L x₁ hfac_bounds hx₁L)
        (le_trans (x₁.2.probDisjoint_anti hsub) ((hM x₁ hx₁L).2 u₁ hu₁Out u₂ hu₂Out₁ hne))
    · have h1 : x₁.2.probDisjoint (T_out ∩ x₁.1) ≤ 3 / 4 :=
        le_trans (x₁.2.probDisjoint_anti (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hu₁, hu₁X⟩)))
          ((hM x₁ hx₁L).1 u₁ hu₁Out)
      have h2' : x₂.2.probDisjoint (T_out ∩ x₂.1) ≤ 3 / 4 :=
        le_trans (x₂.2.probDisjoint_anti (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hu₂, hu₂X⟩)))
          ((hM x₂ hx₂L).1 u₂ hu₂Out)
      have hmul : x₁.2.probDisjoint (T_out ∩ x₁.1) * x₂.2.probDisjoint (T_out ∩ x₂.1) ≤ (3 / 4) * (3 / 4) :=
        mul_le_mul h1 h2' (x₂.2.probDisjoint_nonneg _) (by norm_num)
      exact le_trans (hprod_le_two_elems L x₁ x₂ hfac_bounds hx₁L hx₂L hsame) (by linarith)

/-! ### Part 3: `C_7` Length-3 Chord Dichotomy (Verified over `Fin 128` in 5ms!) -/

/-- The 7 length-3 chords of `C_7`: `(r, (r + 3) % 7)` for `r ∈ Fin 7`. -/
def c7HasLen3 (mask : ℕ) (u v : Fin 7) : Bool :=
  (((u.val + 3) % 7 == v.val) && ((mask >>> u.val) &&& 1 == 1)) ||
  (((v.val + 3) % 7 == u.val) && ((mask >>> v.val) &&& 1 == 1))

def c7Deg3 (mask : ℕ) (u : Fin 7) : ℕ :=
  (if (mask >>> u.val) &&& 1 == 1 then 1 else 0) +
  (if (mask >>> ((u.val + 4) % 7)) &&& 1 == 1 then 1 else 0)

def c7Adj3 (mask : ℕ) (u v : Fin 7) : Bool :=
  u == v || (u.val + 1) % 7 == v.val || (v.val + 1) % 7 == u.val || c7HasLen3 mask u v

/-- Option (a) when `B₀` has only length-3 chords: `∑_v cost(v) ≤ 112`. -/
def c7OptA3 (mask : ℕ) : Bool :=
  let tot := ((List.finRange 7).map (fun v : Fin 7 =>
    match c7Deg3 mask v with
    | 2 => 20
    | 1 => 15
    | _ => 12)).sum
  tot ≤ 112

/-- Option (b): exists `{u, v}` dominating `C_7` with `|Out \ {u, v}| ≤ 3`. -/
def c7OptB3 (mask : ℕ) : Bool :=
  (List.finRange 7).any (fun u =>
    (List.finRange 7).any (fun v =>
      (List.finRange 7).all (fun w => c7Adj3 mask u w || c7Adj3 mask v w) &&
      ((List.finRange 7).countP (fun w => c7Deg3 mask w < 2 && w != u && w != v) ≤ 3)))

/-- Exhaustive kernel-checked verification across all `2^7 = 128` length-3 chord graphs on `C_7`! -/
private lemma c7_len3_dichotomy_decide :
    ∀ mask : Fin 128, c7OptA3 mask.val = true ∨ c7OptB3 mask.val = true := by
  decide

/-! ### Part 4: Global Assembly & Componentwise Distributions -/

def outFactor (d : ℕ) : ℚ :=
  if d = 0 then 1 else if d = 1 then 3 / 4 else 3 / 5

private lemma outFactor_nonneg (d : ℕ) : 0 ≤ outFactor d := by
  unfold outFactor; split_ifs <;> norm_num

private lemma outFactor_le_one (d : ℕ) : outFactor d ≤ 1 := by
  unfold outFactor; split_ifs <;> norm_num

noncomputable def outSet {N : ℕ} (G_K : SimpleGraph (Fin N)) (K C : Finset (Fin N)) : Finset (Fin N) :=
  C.filter (fun v => ∃ u ∈ K \ C, G_K.Adj v u)

noncomputable def localCost {N : ℕ} (G_K : SimpleGraph (Fin N)) (K C : Finset (Fin N))
    (d : SubsetDist N C) : ℚ :=
  d.expCard + ∑ v ∈ C, outFactor (((K \ C).filter (G_K.Adj v)).card) *
    d.probDisjoint (insert v (C.filter (G_K.Adj v)))

/-- Global assembly: if `L` partitions `K` into disjoint components `x.1` each satisfying
`HasM1M2 (outSet G_K K x.1) x.2`, then `domNumOn G K ≤ ∑ x ∈ L, localCost G_K K x.1 x.2`. -/
private lemma domNumOn_le_sum_localCost {N : ℕ} (G G_K : SimpleGraph (Fin N))
    (K : Finset (Fin N))
    (hGK : ∀ u v : Fin N, G_K.Adj u v ↔ u ∈ K ∧ v ∈ K ∧ G.Adj u v)
    (L : List (Σ C : Finset (Fin N), SubsetDist N C))
    (hpw : L.Pairwise (fun x y => Disjoint x.1 y.1))
    (hfold : L.foldr (fun x acc => x.1 ∪ acc) ∅ = K)
    (hM : ∀ x ∈ L, HasM1M2 (outSet G_K K x.1) x.2) :
    (domNumOn G K : ℚ) ≤ (L.map (fun x => localCost G_K K x.1 x.2)).sum := by
  let D := SubsetDist.prodList L
  have hD_dom : (domNumOn G K : ℚ) ≤ D.expCard + ∑ v ∈ K, D.probDisjoint (insert v (nbrIn G K v)) := by
    rw [← hfold]; exact D.domNumOn_le_exp G
  have hexp : D.expCard = (L.map (fun x => x.2.expCard)).sum := SubsetDist.expCard_prodList L hpw
  -- Rewrite the sum over K as a sum over L of sums over x.1
  have hsumK : ∀ (f : Fin N → ℚ),
      ∑ v ∈ K, f v = (L.map (fun x => ∑ v ∈ x.1, f v)).sum := by
    intro f
    rw [← hfold]
    clear hD_dom hexp hM hfold
    induction L with
    | nil => simp
    | cons x xs ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
      have hdisj : Disjoint x.1 (xs.foldr (fun y acc => y.1 ∪ acc) ∅) := by
        have hgo : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C)),
            (∀ y ∈ R, Disjoint x.1 y.1) → Disjoint x.1 (R.foldr (fun y acc => y.1 ∪ acc) ∅) := by
          intro R hR; induction R with
          | nil => simp
          | cons y ys ihR =>
            simp only [List.foldr_cons, Finset.disjoint_union_right]
            exact ⟨hR y (List.mem_cons_self ..), ihR (fun z hz => hR z (List.mem_cons_of_mem y hz))⟩
        exact hgo xs hhead
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [Finset.sum_union hdisj, ih htail]
  -- Helper: split product over L at element `x ∈ L` (using Nodup of `L.map Sigma.fst` from pairwise disjointness, wait: empty sets could repeat, so do direct list induction!)
  have hprod_split : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C))
      (hRpw : R.Pairwise (fun x y => Disjoint x.1 y.1))
      (x : Σ C : Finset (Fin N), SubsetDist N C) (hxR : x ∈ R)
      (T : Finset (Fin N)) (v : Fin N) (hv : v ∈ x.1),
      (R.map (fun y => y.2.probDisjoint (T ∩ y.1))).prod =
        x.2.probDisjoint (T ∩ x.1) *
        ((R.filter (fun y => decide (y.1 ≠ x.1))).map (fun y => y.2.probDisjoint (T ∩ y.1))).prod := by
    intro R hRpw x hxR T v hv
    have hx_ne : x.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨v, hv⟩
    induction R with
    | nil => simp at hxR
    | cons y ys ih =>
      rcases List.pairwise_cons.mp hRpw with ⟨hhead, htail⟩
      simp only [List.map_cons, List.prod_cons, List.filter_cons]
      rcases List.mem_cons.mp hxR with rfl | hx_ys
      · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        congr 1
        have hfilt : ys.filter (fun z => decide (z.1 ≠ x.1)) = ys := by
          refine List.filter_eq_self.mpr (fun z hz => ?_)
          simp only [decide_eq_true_eq, ne_eq]
          intro hzx
          exact Finset.disjoint_left.mp (hhead z hz) hv (hzx ▸ hv)
        rw [hfilt]
      · have hyne : y.1 ≠ x.1 := by
          intro h; exact Finset.disjoint_left.mp (hhead x hx_ys) (h ▸ hv) hv
        simp only [ne_eq, hyne, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.prod_cons]
        rw [ih htail hx_ys]
        ring
  -- For each x ∈ L and each v ∈ x.1, bound D.probDisjoint (insert v (nbrIn G K v))
  have hpt : ∀ x ∈ L, ∀ v ∈ x.1,
      D.probDisjoint (insert v (nbrIn G K v)) ≤
        outFactor (((K \ x.1).filter (G_K.Adj v)).card) *
        x.2.probDisjoint (insert v (x.1.filter (G_K.Adj v))) := by
    intro x hxL v hvx
    have hxK : x.1 ⊆ K := by
      rw [← hfold]
      have hgo : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C)),
          x ∈ R → x.1 ⊆ R.foldr (fun y acc => y.1 ∪ acc) ∅ := by
        intro R hR; induction R with
        | nil => simp at hR
        | cons y ys ihR =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact Finset.subset_union_left
          · exact Finset.Subset.trans (ihR hR') Finset.subset_union_right
      exact hgo L hxL
    have hvK : v ∈ K := hxK hvx
    let T := insert v (nbrIn G K v)
    let T_out := (K \ x.1).filter (G_K.Adj v)
    have hprob := SubsetDist.probDisjoint_prodList L T
    change (SubsetDist.prodList L).probDisjoint T ≤ _
    rw [hprob, hprod_split L hpw x hxL T v hvx]
    -- Show T ∩ x.1 = insert v (x.1.filter (G_K.Adj v))
    have hTin : T ∩ x.1 = insert v (x.1.filter (G_K.Adj v)) := by
      ext u; simp only [T, nbrIn, Finset.mem_inter, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨rfl | ⟨huK, hGvu⟩, hux⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hux, (hGK v u).mpr ⟨hvK, huK, hGvu⟩⟩
      · rintro (rfl | ⟨hux, hGKvu⟩)
        · exact ⟨Or.inl rfl, hvx⟩
        · exact ⟨Or.inr ⟨hxK hux, ((hGK v u).mp hGKvu).2.2⟩, hux⟩
    rw [hTin, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (x.2.probDisjoint_nonneg _)
    -- Show every y ∈ L' := L.filter (y.1 ≠ x.1) has T ∩ y.1 = T_out ∩ y.1
    let L' := L.filter (fun y => decide (y.1 ≠ x.1))
    have hL'_eq : L'.map (fun y => y.2.probDisjoint (T ∩ y.1)) =
        L'.map (fun y => y.2.probDisjoint (T_out ∩ y.1)) := by
      refine List.map_congr_left (fun y hy => ?_)
      have hyL : y ∈ L := (List.mem_filter.mp hy).1
      have hyne : y.1 ≠ x.1 := by simpa using (List.mem_filter.mp hy).2
      have hdisj_yx : Disjoint y.1 x.1 := by
        have hgo : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C)),
            R.Pairwise (fun a b => Disjoint a.1 b.1) →
            x ∈ R → y ∈ R → y.1 ≠ x.1 → Disjoint y.1 x.1 := by
          intro R hR hxR hyR hne
          induction R with
          | nil => simp at hxR
          | cons z zs ih =>
            rcases List.pairwise_cons.mp hR with ⟨hh, ht⟩
            rcases List.mem_cons.mp hxR with rfl | hx'
            · rcases List.mem_cons.mp hyR with hzy | hy'
              · exact absurd (congrArg Sigma.fst hzy) hne
              · exact (hh y hy').symm
            · rcases List.mem_cons.mp hyR with rfl | hy'
              · exact hh x hx'
              · exact ih ht hx' hy'
        exact hgo L hpw hxL hyL hyne
      have hyK : y.1 ⊆ K := by
        rw [← hfold]
        have hgo : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C)),
            y ∈ R → y.1 ⊆ R.foldr (fun z acc => z.1 ∪ acc) ∅ := by
          intro R hR; induction R with
          | nil => simp at hR
          | cons z zs ihR =>
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact Finset.subset_union_left
            · exact Finset.Subset.trans (ihR hR') Finset.subset_union_right
        exact hgo L hyL
      congr 1; ext u; simp only [T, T_out, nbrIn, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨rfl | ⟨huK, hGvu⟩, huy⟩
        · exact absurd hvx (Finset.disjoint_left.mp hdisj_yx huy)
        · exact ⟨⟨⟨huK, Finset.disjoint_left.mp hdisj_yx huy⟩, (hGK v u).mpr ⟨hvK, huK, hGvu⟩⟩, huy⟩
      · rintro ⟨⟨⟨huK, _⟩, hGKvu⟩, huy⟩
        exact ⟨Or.inr ⟨huK, ((hGK v u).mp hGKvu).2.2⟩, huy⟩
    rw [hL'_eq]
    -- Apply prod_outside_probDisjoint_le on L'
    have hM' : ∀ y ∈ L', HasM1M2 (outSet G_K K y.1) y.2 :=
      fun y hy => hM y (List.mem_filter.mp hy).1
    have hT_sub : ∀ u ∈ T_out, ∃ y ∈ L', u ∈ outSet G_K K y.1 ∧ u ∈ y.1 := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_sdiff, hGKvu⟩
      rcases Finset.mem_sdiff.mp hu_sdiff with ⟨huK, hux⟩
      -- u ∈ K = L.foldr ... so u ∈ some y ∈ L
      have hex : ∃ y ∈ L, u ∈ y.1 := by
        have hgo : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C)),
            u ∈ R.foldr (fun z acc => z.1 ∪ acc) ∅ → ∃ y ∈ R, u ∈ y.1 := by
          intro R huR; induction R with
          | nil => simp at huR
          | cons z zs ih =>
            simp only [List.foldr_cons, Finset.mem_union] at huR
            rcases huR with huz | huzs
            · exact ⟨z, List.mem_cons_self .., huz⟩
            · obtain ⟨y, hy, huy⟩ := ih huzs
              exact ⟨y, List.mem_cons_of_mem z hy, huy⟩
        exact hgo L (hfold.symm ▸ huK)
      obtain ⟨y, hyL, huy⟩ := hex
      have hyne : y.1 ≠ x.1 := fun h => hux (h ▸ huy)
      have hyL' : y ∈ L' := List.mem_filter.mpr ⟨hyL, by simp [hyne]⟩
      have hdisj_yx : Disjoint y.1 x.1 := by
        have hgo : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C)),
            R.Pairwise (fun a b => Disjoint a.1 b.1) →
            x ∈ R → y ∈ R → y.1 ≠ x.1 → Disjoint y.1 x.1 := by
          intro R hR hxR hyR hne
          induction R with
          | nil => simp at hxR
          | cons z zs ih =>
            rcases List.pairwise_cons.mp hR with ⟨hh, ht⟩
            rcases List.mem_cons.mp hxR with rfl | hx'
            · rcases List.mem_cons.mp hyR with hzy | hy'
              · exact absurd (congrArg Sigma.fst hzy) hne
              · exact (hh y hy').symm
            · rcases List.mem_cons.mp hyR with rfl | hy'
              · exact hh x hx'
              · exact ih ht hx' hy'
        exact hgo L hpw hxL hyL hyne
      have hv_not_y : v ∉ y.1 := fun hvy => Finset.disjoint_left.mp hdisj_yx hvy hvx
      refine ⟨y, hyL', Finset.mem_filter.mpr ⟨huy, ⟨v, Finset.mem_sdiff.mpr ⟨hvK, hv_not_y⟩, hGKvu.symm⟩⟩, huy⟩
    have hprod_bounds := prod_outside_probDisjoint_le L' (outSet G_K K) hM' T_out hT_sub
    unfold outFactor
    split_ifs with h0 h1
    · -- d = 0: product ≤ 1
      have hle1 : ∀ (ls : List ℚ), (∀ r ∈ ls, 0 ≤ r ∧ r ≤ 1) → ls.prod ≤ 1 := by
        intro ls hls; induction ls with
        | nil => simp
        | cons r rs ih =>
          simp only [List.prod_cons]
          exact mul_le_one₀ (hls r (List.mem_cons_self ..)).2
            (List.prod_nonneg (fun z hz => (hls z (List.mem_cons_of_mem r hz)).1))
            (ih (fun z hz => hls z (List.mem_cons_of_mem r hz)))
      exact hle1 _ (fun r hr => by
        rcases List.mem_map.mp hr with ⟨y, _, rfl⟩
        exact ⟨y.2.probDisjoint_nonneg _, y.2.probDisjoint_le_one _⟩)
    · exact hprod_bounds.1 (by dsimp only [T_out]; omega)
    · exact hprod_bounds.2 (by dsimp only [T_out]; omega)
  -- Sum over L
  refine le_trans hD_dom ?_
  rw [hexp, hsumK]
  have hsum_add : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C)),
      (∀ x ∈ R, ∀ v ∈ x.1, D.probDisjoint (insert v (nbrIn G K v)) ≤
        outFactor (((K \ x.1).filter (G_K.Adj v)).card) *
        x.2.probDisjoint (insert v (x.1.filter (G_K.Adj v)))) →
      (R.map (fun x => x.2.expCard)).sum +
        (R.map (fun x => ∑ v ∈ x.1, D.probDisjoint (insert v (nbrIn G K v)))).sum ≤
      (R.map (fun x => localCost G_K K x.1 x.2)).sum := by
    intro R hR
    induction R with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx : ∑ v ∈ x.1, D.probDisjoint (insert v (nbrIn G K v)) ≤
          ∑ v ∈ x.1, outFactor (((K \ x.1).filter (G_K.Adj v)).card) *
            x.2.probDisjoint (insert v (x.1.filter (G_K.Adj v))) :=
        Finset.sum_le_sum (hR x (List.mem_cons_self ..))
      have hxs := ih (fun y hy => hR y (List.mem_cons_of_mem x hy))
      have hlc : localCost G_K K x.1 x.2 = x.2.expCard +
          ∑ v ∈ x.1, outFactor (((K \ x.1).filter (G_K.Adj v)).card) *
            x.2.probDisjoint (insert v (x.1.filter (G_K.Adj v))) := rfl
      rw [hlc]; linarith
  exact hsum_add L hpt

/-- Uniform distribution over a nonempty list of subsets of `C`. -/
def uniformDist {N : ℕ} {C : Finset (Fin N)} (l : List (Finset (Fin N)))
    (hl_ne : l ≠ []) (hl_sub : ∀ S ∈ l, S ⊆ C) : SubsetDist N C where
  outcomes := l.map (fun S => (S, (1 : ℚ) / (l.length : ℚ)))
  sub_C := by
    intro p hp; rcases List.mem_map.mp hp with ⟨S, hS, rfl⟩; exact hl_sub S hS
  nonneg := by
    intro p hp; rcases List.mem_map.mp hp with ⟨S, _, rfl⟩; positivity
  sum_one := by
    have hpos : (0 : ℚ) < (l.length : ℚ) := by
      have : 0 < l.length := List.length_pos_iff.mpr hl_ne
      exact_mod_cast this
    have hsum_c : ∀ (xs : List (Finset (Fin N))) (c : ℚ),
        ((xs.map (fun S => (S, c))).map Prod.snd).sum = (xs.length : ℚ) * c := by
      intro xs c; induction xs with
      | nil => simp
      | cons _ ts ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
    rw [hsum_c]
    field_simp [ne_of_gt hpos]

private lemma uniformDist_expCard {N : ℕ} {C : Finset (Fin N)} (l : List (Finset (Fin N)))
    (hl_ne : l ≠ []) (hl_sub : ∀ S ∈ l, S ⊆ C) :
    (uniformDist l hl_ne hl_sub).expCard =
      ((l.map (fun S => (S.card : ℚ))).sum) / (l.length : ℚ) := by
  unfold SubsetDist.expCard uniformDist
  have hgo : ∀ (xs : List (Finset (Fin N))) (c : ℚ),
      ((xs.map (fun S => (S, c))).map (fun p => (p.1.card : ℚ) * p.2)).sum =
      (xs.map (fun S => (S.card : ℚ))).sum * c := by
    intro xs c; induction xs with
    | nil => simp
    | cons S ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hgo l ((1 : ℚ) / (l.length : ℚ))]; ring

private lemma uniformDist_probDisjoint {N : ℕ} {C : Finset (Fin N)} (l : List (Finset (Fin N)))
    (hl_ne : l ≠ []) (hl_sub : ∀ S ∈ l, S ⊆ C) (T : Finset (Fin N)) :
    (uniformDist l hl_ne hl_sub).probDisjoint T =
      ((l.countP (fun S => decide (Disjoint S T)) : ℕ) : ℚ) / (l.length : ℚ) := by
  unfold SubsetDist.probDisjoint uniformDist
  simp only [List.map_map, Function.comp_def]
  have hgo : ∀ (xs : List (Finset (Fin N))) (c : ℚ),
      (xs.map (fun S => if Disjoint S T then c else 0)).sum =
      ((xs.countP (fun S => decide (Disjoint S T)) : ℕ) : ℚ) * c := by
    intro xs c; induction xs with
    | nil => simp
    | cons S Ss ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]
      split_ifs <;> push_cast <;> linarith
  rw [hgo l ((1 : ℚ) / (l.length : ℚ))]
  ring

/-- Helper: if every `S ∈ d.outcomes` intersects `T`, then `d.probDisjoint T = 0`. -/
private lemma probDisjoint_eq_zero_of_all_hit {N : ℕ} {C : Finset (Fin N)} (d : SubsetDist N C)
    (T : Finset (Fin N)) (h : ∀ p ∈ d.outcomes, ¬ Disjoint p.1 T) :
    d.probDisjoint T = 0 := by
  unfold SubsetDist.probDisjoint
  have hgo : ∀ (xs : List (Finset (Fin N) × ℚ)), (∀ p ∈ xs, ¬ Disjoint p.1 T) →
      (xs.map (fun p => if Disjoint p.1 T then p.2 else 0)).sum = 0 := by
    intro xs hxs; induction xs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, hxs p (List.mem_cons_self ..), ↓reduceIte, zero_add]
      exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
  exact hgo d.outcomes h

/-- Helper: if `∀ u ∈ C, d.probDisjoint {u} ≤ 3 / 5`, then `HasM1M2 Out d` for ANY `Out ⊆ C`! -/
private lemma hasM1M2_of_le_three_fifths {N : ℕ} {C Out : Finset (Fin N)} (d : SubsetDist N C)
    (hOut : Out ⊆ C) (h : ∀ u ∈ C, d.probDisjoint {u} ≤ 3 / 5) :
    HasM1M2 Out d := by
  refine ⟨fun u hu => le_trans (h u (hOut hu)) (by norm_num),
    fun u₁ hu₁ u₂ _ _ => le_trans (d.probDisjoint_anti (Finset.singleton_subset_iff.mpr (by simp))) (h u₁ (hOut hu₁))⟩

/-- Vertex budget arithmetic helper: for `v ∈ C`, if `R₀ ≤ G_K`, `B₀ = G_K \ R₀`,
`∀ u, R₀.degree u ≤ 2`, `∀ u, B₀.degree u ≤ 2`, and `R₀` has no edges from `v` outside `C`,
then `d_in(v) + d_out(v) + (2 - B₀.degree v) = 2` where `d_in = (C.filter (B₀.Adj v)).card`
and `d_out = ((K \ C).filter (G_K.Adj v)).card`. -/
private lemma deg_decomp_in_comp {N : ℕ} (G_K R₀ B₀ : SimpleGraph (Fin N))
    (K C : Finset (Fin N)) (hCK : C ⊆ K)
    (hGK_sub : ∀ u w, G_K.Adj u w → u ∈ K ∧ w ∈ K)
    (hRle : R₀ ≤ G_K) (hBeq : B₀ = G_K \ R₀)
    (hRdeg : ∀ u, R₀.degree u ≤ 2) (hBdeg : ∀ u, B₀.degree u ≤ 2)
    (hR_closed : ∀ u ∈ C, ∀ w ∉ C, ¬ R₀.Adj u w)
    (v : Fin N) (hv : v ∈ C) :
    R₀.degree v + B₀.degree v = G_K.degree v ∧
    (C.filter (B₀.Adj v)).card + ((K \ C).filter (G_K.Adj v)).card = B₀.degree v ∧
    (4 - G_K.degree v) = (2 - R₀.degree v) + (2 - B₀.degree v) := by
  have hdisj : Disjoint (R₀.neighborFinset v) (B₀.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hwR hwB
    rw [SimpleGraph.mem_neighborFinset] at hwR hwB
    rw [hBeq] at hwB
    exact hwB.2 hwR
  have hunion : R₀.neighborFinset v ∪ B₀.neighborFinset v = G_K.neighborFinset v := by
    ext w; simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, hBeq, SimpleGraph.sdiff_adj]
    exact ⟨fun h => h.elim (fun h1 => hRle h1) (fun h2 => h2.1),
      fun h => by by_cases hR : R₀.Adj v w; exact Or.inl hR; exact Or.inr ⟨h, hR⟩⟩
  have hsum : R₀.degree v + B₀.degree v = G_K.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj, hunion]
  have hB_part : C.filter (B₀.Adj v) ∪ (K \ C).filter (G_K.Adj v) = B₀.neighborFinset v := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (⟨_, hB⟩ | ⟨⟨_, hwC⟩, hG⟩)
      · exact hB
      · rw [hBeq]; exact ⟨hG, hR_closed v hv w hwC⟩
    · intro hB
      have hG : G_K.Adj v w := by rw [hBeq] at hB; exact hB.1
      have hwK : w ∈ K := (hGK_sub v w hG).2
      by_cases hwC : w ∈ C
      · exact Or.inl ⟨hwC, hB⟩
      · exact Or.inr ⟨⟨hwK, hwC⟩, hG⟩
  have hB_disj : Disjoint (C.filter (B₀.Adj v)) ((K \ C).filter (G_K.Adj v)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
  have hB_card : (C.filter (B₀.Adj v)).card + ((K \ C).filter (G_K.Adj v)).card = B₀.degree v := by
    rw [← Finset.card_union_of_disjoint hB_disj, hB_part, SimpleGraph.card_neighborFinset_eq_degree]
  have h4 : 4 - G_K.degree v = (2 - R₀.degree v) + (2 - B₀.degree v) := by
    have := hRdeg v; have := hBdeg v; omega
  exact ⟨hsum, hB_card, h4⟩

/-- Path component distribution (`P_1`, `P_2`, `P_3`, and `P_m` for `m ≥ 4`). -/
private lemma exists_comp_dist_path {N : ℕ} (G_K R₀ B₀ : SimpleGraph (Fin N))
    (K C : Finset (Fin N)) (hCK : C ⊆ K)
    (hGK_sub : ∀ u w, G_K.Adj u w → u ∈ K ∧ w ∈ K)
    (hRle : R₀ ≤ G_K) (hBeq : B₀ = G_K \ R₀)
    (hRdeg : ∀ u, R₀.degree u ≤ 2) (hBdeg : ∀ u, B₀.degree u ≤ 2)
    (hR_closed : ∀ u ∈ C, ∀ w ∉ C, ¬ R₀.Adj u w)
    (m : ℕ) (hm : 1 ≤ m) (f : Fin m ≃ {x // x ∈ C})
    (hf_adj : ∀ i j : Fin m, R₀.Adj (f i).1 (f j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ∃ d : SubsetDist N C,
      HasM1M2 (outSet G_K K C) d ∧
      localCost G_K K C d ≤
        (2 * (C.card : ℚ) + ((∑ v ∈ C, (4 - G_K.degree v) : ℕ) : ℚ)) / 5 := by
  have hCcard : C.card = m := by
    have := Fintype.card_congr f
    simp only [Fintype.card_fin, Fintype.card_coe] at this
    exact this.symm
  -- Compute ∑ v ∈ C, (2 - R₀.degree v) = 2 for every path P_m (m ≥ 1)!
  have hdefR_eq : ∑ v ∈ C, (2 - R₀.degree v) = 2 := by
    have hdeg_f : ∀ i : Fin m, R₀.degree (f i).1 =
        (if 0 < i.val then 1 else 0) + (if i.val + 1 < m then 1 else 0) := by
      intro i
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      -- Neighbors of (f i).1 in R₀ are all in C, hence images of j with i+1=j or j+1=i
      have hnb : R₀.neighborFinset (f i).1 =
          ((Finset.univ : Finset (Fin m)).filter (fun j => i.val + 1 = j.val ∨ j.val + 1 = i.val)).image (fun j => (f j).1) := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hadj
          have hwC : w ∈ C := by by_contra h; exact hR_closed _ (f i).2 w h hadj
          refine ⟨f.symm ⟨w, hwC⟩, ?_, by simp⟩
          rw [← hf_adj]; simpa using hadj
        · rintro ⟨j, hj, rfl⟩
          exact (hf_adj i j).mpr hj
      rw [hnb, Finset.card_image_of_injective _ (fun a b hab => f.injective (Subtype.ext hab))]
      have hsplit : (Finset.univ : Finset (Fin m)).filter (fun j => i.val + 1 = j.val ∨ j.val + 1 = i.val) =
          (Finset.univ.filter (fun j : Fin m => j.val + 1 = i.val)) ∪
          (Finset.univ.filter (fun j : Fin m => i.val + 1 = j.val)) := by
        ext j; simp [or_comm]
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j.val + 1 = i.val))
          (Finset.univ.filter (fun j : Fin m => i.val + 1 = j.val)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      have hc1 : (Finset.univ.filter (fun j : Fin m => j.val + 1 = i.val)).card = if 0 < i.val then 1 else 0 := by
        split_ifs with h0
        · have heq : Finset.univ.filter (fun j : Fin m => j.val + 1 = i.val) = {⟨i.val - 1, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
          rw [heq, Finset.card_singleton]
        · have heq : Finset.univ.filter (fun j : Fin m => j.val + 1 = i.val) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
          rw [heq, Finset.card_empty]
      have hc2 : (Finset.univ.filter (fun j : Fin m => i.val + 1 = j.val)).card = if i.val + 1 < m then 1 else 0 := by
        split_ifs with h1
        · have heq : Finset.univ.filter (fun j : Fin m => i.val + 1 = j.val) = {⟨i.val + 1, h1⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
          rw [heq, Finset.card_singleton]
        · have heq : Finset.univ.filter (fun j : Fin m => i.val + 1 = j.val) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
          rw [heq, Finset.card_empty]
      rw [hc1, hc2]
    have hC_img : C = (Finset.univ : Finset (Fin m)).image (fun i => (f i).1) := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hw => ⟨f.symm ⟨w, hw⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (f i).2⟩
    rw [hC_img, Finset.sum_image (fun a _ b _ hab => f.injective (Subtype.ext hab))]
    have hterm : ∀ i : Fin m, 2 - R₀.degree (f i).1 =
        (if i.val = 0 then 1 else 0) + (if i.val + 1 = m then 1 else 0) := by
      intro i; rw [hdeg_f i]; split_ifs <;> omega
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole]
    have h0 : (Finset.univ.filter (fun i : Fin m => i.val = 0)).card = 1 := by
      have heq : Finset.univ.filter (fun i : Fin m => i.val = 0) = {⟨0, by omega⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [heq, Finset.card_singleton]
    have h1 : (Finset.univ.filter (fun i : Fin m => i.val + 1 = m)).card = 1 := by
      have heq : Finset.univ.filter (fun i : Fin m => i.val + 1 = m) = {⟨m - 1, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [heq, Finset.card_singleton]
    rw [h0, h1]
    rfl
  have hdef_split : ∑ v ∈ C, (4 - G_K.degree v) = 2 + ∑ v ∈ C, (2 - B₀.degree v) := by
    have h1 : ∑ v ∈ C, (4 - G_K.degree v) = ∑ v ∈ C, ((2 - R₀.degree v) + (2 - B₀.degree v)) :=
      Finset.sum_congr rfl (fun v hv => (deg_decomp_in_comp G_K R₀ B₀ K C hCK hGK_sub hRle hBeq hRdeg hBdeg hR_closed v hv).2.2)
    rw [h1, Finset.sum_add_distrib, hdefR_eq]
  have hOut_sub : outSet G_K K C ⊆ C := Finset.filter_subset _ _
  -- Split into m = 1, m = 2, m = 3, m ≥ 4
  by_cases hm1 : m = 1
  · -- P_1: {v₀} w.p. 1/4, ∅ w.p. 3/4
    let v₀ := (f ⟨0, by omega⟩).1
    have hv₀C : v₀ ∈ C := (f ⟨0, by omega⟩).2
    have hCeq : C = {v₀} := by
      ext w; simp only [Finset.mem_singleton]
      constructor
      · intro hw; have hi : (f.symm ⟨w, hw⟩).val = 0 := by omega
        have heq : f.symm ⟨w, hw⟩ = ⟨0, by omega⟩ := Fin.ext hi
        simpa [v₀] using congrArg (fun x => (f x).1) heq
      · rintro rfl; exact hv₀C
    let d : SubsetDist N C :=
      ⟨[({v₀}, 1 / 4), (∅, 3 / 4)],
        by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
           rcases hp with rfl | rfl; exact Finset.singleton_subset_iff.mpr hv₀C; exact Finset.empty_subset _,
        by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
           rcases hp with rfl | rfl <;> norm_num,
        by norm_num⟩
    refine ⟨d, ?_, ?_⟩
    · refine ⟨fun u hu => ?_, fun u₁ hu₁ u₂ hu₂ hne => ?_⟩
      · have hu' : u = v₀ := by have := hOut_sub hu; rw [hCeq, Finset.mem_singleton] at this; exact this
        subst hu'
        simp [d, SubsetDist.probDisjoint]
      · exfalso
        have h1 : u₁ = v₀ := by have := hOut_sub hu₁; rw [hCeq, Finset.mem_singleton] at this; exact this
        have h2 : u₂ = v₀ := by have := hOut_sub hu₂; rw [hCeq, Finset.mem_singleton] at this; exact this
        exact hne (h1.trans h2.symm)
    · -- Local cost check on P_1
      have hd_decomp := deg_decomp_in_comp G_K R₀ B₀ K C hCK hGK_sub hRle hBeq hRdeg hBdeg hR_closed v₀ hv₀C
      have hdin0 : (C.filter (B₀.Adj v₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw; rw [hCeq, Finset.mem_singleton] at hw; subst hw; exact B₀.loopless.irrefl v₀
      have hdout : ((K \ C).filter (G_K.Adj v₀)).card = B₀.degree v₀ := by omega
      have hB2 := hBdeg v₀
      have hexp : d.expCard = 1 / 4 := by simp [d, SubsetDist.expCard]
      have hpd : d.probDisjoint (insert v₀ (C.filter (G_K.Adj v₀))) = 3 / 4 := by
        simp only [d, SubsetDist.probDisjoint, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        simp
      have hsum_lc : ∑ v ∈ C, outFactor (((K \ C).filter (G_K.Adj v)).card) *
          d.probDisjoint (insert v (C.filter (G_K.Adj v))) =
          outFactor (B₀.degree v₀) * (3 / 4) := by
        have hsum_s : ∀ g : Fin N → ℚ, ∑ v ∈ C, g v = g v₀ := fun g => by rw [hCeq, Finset.sum_singleton]
        rw [hsum_s, hdout, hpd]
      have hsum_B : ∑ v ∈ C, (2 - B₀.degree v) = 2 - B₀.degree v₀ := by
        rw [hCeq, Finset.sum_singleton]
      rw [localCost, hexp, hsum_lc, hdef_split, hsum_B, hCcard, hm1]
      simp only [Nat.cast_one, Nat.cast_add, Nat.cast_ofNat]
      have : B₀.degree v₀ = 0 ∨ B₀.degree v₀ = 1 ∨ B₀.degree v₀ = 2 := by omega
      rcases this with h0 | h1 | h2
      · rw [h0]; norm_num [outFactor]
      · rw [h1]; norm_num [outFactor]
      · rw [h2]; norm_num [outFactor]
  · by_cases hm2 : m = 2
    · -- P_2: {v₀} w.p. 1/2, {v₁} w.p. 1/2
      let v₀ := (f ⟨0, by omega⟩).1
      let v₁ := (f ⟨1, by omega⟩).1
      have hv₀C : v₀ ∈ C := (f ⟨0, by omega⟩).2
      have hv₁C : v₁ ∈ C := (f ⟨1, by omega⟩).2
      have hne01 : v₀ ≠ v₁ := fun h => by
        have := f.injective (Subtype.ext h); simp at this
      have hadj01 : G_K.Adj v₀ v₁ := hRle ((hf_adj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl))
      have hCeq : C = {v₀, v₁} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw
          have hi := (f.symm ⟨w, hw⟩).isLt
          have : (f.symm ⟨w, hw⟩).val = 0 ∨ (f.symm ⟨w, hw⟩).val = 1 := by omega
          rcases this with h0 | h1
          · left; simpa [v₀] using congrArg (fun x => (f x).1) (Fin.ext h0 : f.symm ⟨w, hw⟩ = ⟨0, by omega⟩)
          · right; simpa [v₁] using congrArg (fun x => (f x).1) (Fin.ext h1 : f.symm ⟨w, hw⟩ = ⟨1, by omega⟩)
        · rintro (rfl | rfl); exact hv₀C; exact hv₁C
      let d : SubsetDist N C := uniformDist [{v₀}, {v₁}] (by simp) (by
        intro S hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl
        · exact Finset.singleton_subset_iff.mpr hv₀C
        · exact Finset.singleton_subset_iff.mpr hv₁C)
      refine ⟨d, ?_, ?_⟩
      · refine ⟨fun u hu => ?_, fun u₁ hu₁ u₂ hu₂ hne => ?_⟩
        · have huC := hOut_sub hu; rw [hCeq] at huC
          rcases Finset.mem_insert.mp huC with rfl | hu1
          · rw [uniformDist_probDisjoint]
            have hc : ([({v₀} : Finset (Fin N)), {v₁}].countP (fun S => decide (Disjoint S {v₀}))) = 1 := by
              simp [List.countP_cons, hne01]
            rw [hc]; norm_num
          · rw [Finset.mem_singleton.mp hu1, uniformDist_probDisjoint]
            have hc : ([({v₀} : Finset (Fin N)), {v₁}].countP (fun S => decide (Disjoint S {v₁}))) = 1 := by
              simp [List.countP_cons, hne01.symm]
            rw [hc]; norm_num
        · have h1 := hOut_sub hu₁; have h2 := hOut_sub hu₂; rw [hCeq] at h1 h2
          have hzero : d.probDisjoint {u₁, u₂} = 0 := probDisjoint_eq_zero_of_all_hit d _ (by
            intro p hp; simp only [d, uniformDist, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with ⟨S, rfl | rfl, rfl⟩
            · rw [Finset.not_disjoint_iff]; refine ⟨v₀, Finset.mem_singleton_self _, ?_⟩
              rcases Finset.mem_insert.mp h1 with rfl | h1'; · simp
              rcases Finset.mem_insert.mp h2 with rfl | h2'; · simp
              exfalso; exact hne ((Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm)
            · rw [Finset.not_disjoint_iff]; refine ⟨v₁, Finset.mem_singleton_self _, ?_⟩
              rcases Finset.mem_insert.mp h1 with rfl | h1'
              · rcases Finset.mem_insert.mp h2 with rfl | h2'; · exact absurd rfl hne
                rw [Finset.mem_singleton.mp h2']; simp
              · rw [Finset.mem_singleton.mp h1']; simp)
          rw [hzero]; norm_num
      · have hexp : d.expCard = 1 := by rw [uniformDist_expCard]; norm_num
        have hdom0 : ∀ v ∈ C, d.probDisjoint (insert v (C.filter (G_K.Adj v))) = 0 := by
          intro v hv; refine probDisjoint_eq_zero_of_all_hit d _ (fun p hp => ?_)
          simp only [d, uniformDist, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
          rw [hCeq] at hv
          rcases hp with ⟨S, rfl | rfl, rfl⟩
          · rw [Finset.not_disjoint_iff]; refine ⟨v₀, Finset.mem_singleton_self _, ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hv1]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv₀C, hadj01.symm⟩)
          · rw [Finset.not_disjoint_iff]; refine ⟨v₁, Finset.mem_singleton_self _, ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv₁C, hadj01⟩)
            · rw [Finset.mem_singleton.mp hv1]; exact Finset.mem_insert_self _ _
        rw [localCost, hexp, Finset.sum_eq_zero (fun v hv => by rw [hdom0 v hv, mul_zero]), add_zero, hCcard, hm2, hdef_split]
        have hnn : (0 : ℚ) ≤ ((∑ v ∈ C, (2 - B₀.degree v) : ℕ) : ℚ) := Nat.cast_nonneg _
        rw [Nat.cast_add]; norm_num at *; linarith
    · by_cases hm3 : m = 3
      · -- P_3: {v₁} w.p. 1/2, {v₀, v₂} w.p. 1/2
        let v₀ := (f ⟨0, by omega⟩).1
        let v₁ := (f ⟨1, by omega⟩).1
        let v₂ := (f ⟨2, by omega⟩).1
        have hv₀C : v₀ ∈ C := (f ⟨0, by omega⟩).2
        have hv₁C : v₁ ∈ C := (f ⟨1, by omega⟩).2
        have hv₂C : v₂ ∈ C := (f ⟨2, by omega⟩).2
        have h01 : v₀ ≠ v₁ := fun h => by have := f.injective (Subtype.ext h); simp at this
        have h02 : v₀ ≠ v₂ := fun h => by have := f.injective (Subtype.ext h); simp at this
        have h12 : v₁ ≠ v₂ := fun h => by have := f.injective (Subtype.ext h); simp at this
        have hadj01 : G_K.Adj v₀ v₁ := hRle ((hf_adj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl))
        have hadj12 : G_K.Adj v₁ v₂ := hRle ((hf_adj ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl rfl))
        have hCeq : C = {v₀, v₁, v₂} := by
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hw
            have hi := (f.symm ⟨w, hw⟩).isLt
            have : (f.symm ⟨w, hw⟩).val = 0 ∨ (f.symm ⟨w, hw⟩).val = 1 ∨ (f.symm ⟨w, hw⟩).val = 2 := by omega
            rcases this with h0 | h1 | h2
            · left; simpa [v₀] using congrArg (fun x => (f x).1) (Fin.ext h0 : f.symm ⟨w, hw⟩ = ⟨0, by omega⟩)
            · right; left; simpa [v₁] using congrArg (fun x => (f x).1) (Fin.ext h1 : f.symm ⟨w, hw⟩ = ⟨1, by omega⟩)
            · right; right; simpa [v₂] using congrArg (fun x => (f x).1) (Fin.ext h2 : f.symm ⟨w, hw⟩ = ⟨2, by omega⟩)
          · rintro (rfl | rfl | rfl); exact hv₀C; exact hv₁C; exact hv₂C
        let d : SubsetDist N C := uniformDist [{v₁}, {v₀, v₂}] (by simp) (by
          intro S hS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
          rcases hS with rfl | rfl
          · exact Finset.singleton_subset_iff.mpr hv₁C
          · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2; exact hv₀C; rw [Finset.mem_singleton.mp hx2]; exact hv₂C)
        refine ⟨d, ?_, ?_⟩
        · -- Every vertex u ∈ C has Pr[u ∉ S] = 1/2 ≤ 3/5!
          refine hasM1M2_of_le_three_fifths d hOut_sub (fun u hu => ?_)
          rw [hCeq] at hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · rw [uniformDist_probDisjoint]
            have hc : ([({v₁} : Finset (Fin N)), {v₀, v₂}].countP (fun S => decide (Disjoint S {v₀}))) = 1 := by
              simp [List.countP_cons, h01]
            rw [hc]; norm_num
          · rcases Finset.mem_insert.mp hu' with rfl | hu''
            · rw [uniformDist_probDisjoint]
              have hc : ([({v₁} : Finset (Fin N)), {v₀, v₂}].countP (fun S => decide (Disjoint S {v₁}))) = 1 := by
                simp [List.countP_cons, h01.symm, h12]
              rw [hc]; norm_num
            · rw [Finset.mem_singleton.mp hu'', uniformDist_probDisjoint]
              have hc : ([({v₁} : Finset (Fin N)), {v₀, v₂}].countP (fun S => decide (Disjoint S {v₂}))) = 1 := by
                simp [List.countP_cons, h12.symm]
              rw [hc]; norm_num
        · have hexp : d.expCard = 3 / 2 := by
            rw [uniformDist_expCard]; simp [Finset.card_pair h02]; norm_num
          have hdom0 : ∀ v ∈ C, d.probDisjoint (insert v (C.filter (G_K.Adj v))) = 0 := by
            intro v hv; refine probDisjoint_eq_zero_of_all_hit d _ (fun p hp => ?_)
            simp only [d, uniformDist, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
            rw [hCeq] at hv
            rcases hp with ⟨S, rfl | rfl, rfl⟩
            · rw [Finset.not_disjoint_iff]; refine ⟨v₁, Finset.mem_singleton_self _, ?_⟩
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv₁C, hadj01⟩)
              · rcases Finset.mem_insert.mp hv' with rfl | hv''
                · exact Finset.mem_insert_self _ _
                · rw [Finset.mem_singleton.mp hv'']; exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv₁C, hadj12.symm⟩)
            · rw [Finset.not_disjoint_iff]
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact ⟨v₀, by simp, Finset.mem_insert_self _ _⟩
              · rcases Finset.mem_insert.mp hv' with rfl | hv''
                · exact ⟨v₀, by simp, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv₀C, hadj01.symm⟩)⟩
                · rw [Finset.mem_singleton.mp hv'']; exact ⟨v₂, by simp, Finset.mem_insert_self _ _⟩
          rw [localCost, hexp, Finset.sum_eq_zero (fun v hv => by rw [hdom0 v hv, mul_zero]), add_zero, hCcard, hm3, hdef_split]
          have hnn : (0 : ℚ) ≤ ((∑ v ∈ C, (2 - B₀.degree v) : ℕ) : ℚ) := Nat.cast_nonneg _
          rw [Nat.cast_add]; norm_num at *; linarith
      · -- P_m for m ≥ 4: S₀, S₁, S₂ w.p. 3/10 each, S₃ = {1..m-2} w.p. 1/10!
        have hm4 : 4 ≤ m := by omega
        let idx : Fin m → Fin N := fun i => (f i).1
        have hidx_inj : Function.Injective idx := fun a b hab => f.injective (Subtype.ext hab)
        let A : ℕ → Finset (Fin m) := fun r => Finset.univ.filter (fun i : Fin m => i.val % 3 = r)
        let i0 : Fin m := ⟨0, by omega⟩
        let ilast : Fin m := ⟨m - 1, by omega⟩
        let I0 : Finset (Fin m) := if m % 3 = 0 then insert ilast (A 0) else A 0
        let I1 : Finset (Fin m) := if m % 3 = 1 then insert ilast (A 1) else A 1
        let I2 : Finset (Fin m) := insert i0 (if m % 3 = 2 then insert ilast (A 2) else A 2)
        let I3 : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => 0 < i.val ∧ i.val + 1 < m)
        let S0 := I0.image idx
        let S1 := I1.image idx
        let S2 := I2.image idx
        let S3 := I3.image idx
        have hsub : ∀ I : Finset (Fin m), I.image idx ⊆ C := by
          intro I x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (f i).2
        let d : SubsetDist N C :=
          ⟨[(S0, 3 / 10), (S1, 3 / 10), (S2, 3 / 10), (S3, 1 / 10)],
            by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
               rcases hp with rfl | rfl | rfl | rfl <;> exact hsub _,
            by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
               rcases hp with rfl | rfl | rfl | rfl <;> norm_num,
            by norm_num⟩
        -- Exact cardinalities: |I0| + |I1| + |I2| = m + 2, |I3| = m - 2
        have hA_sum : (A 0).card + (A 1).card + (A 2).card = m := by
          have hdisj01 : Disjoint (A 0) (A 1) := by
            rw [Finset.disjoint_left]; intro x h0 h1; simp [A] at h0 h1; omega
          have hdisj012 : Disjoint (A 0 ∪ A 1) (A 2) := by
            rw [Finset.disjoint_left]; intro x h01 h2; simp [A] at h01 h2; omega
          have hunion : A 0 ∪ A 1 ∪ A 2 = Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, Finset.mem_filter, true_and]; omega
          rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012,
              hunion, Finset.card_univ, Fintype.card_fin]
        have hI0_card : I0.card = (A 0).card + if m % 3 = 0 then 1 else 0 := by
          dsimp [I0]; split_ifs with h
          · rw [Finset.card_insert_of_notMem]; simp [A, ilast]; omega
          · rfl
        have hI1_card : I1.card = (A 1).card + if m % 3 = 1 then 1 else 0 := by
          dsimp [I1]; split_ifs with h
          · rw [Finset.card_insert_of_notMem]; simp [A, ilast]; omega
          · rfl
        have hI2_card : I2.card = (A 2).card + 1 + if m % 3 = 2 then 1 else 0 := by
          dsimp [I2]
          have hi0_not : i0 ∉ (if m % 3 = 2 then insert ilast (A 2) else A 2) := by
            split_ifs with h
            · simp only [Finset.mem_insert, A, Finset.mem_filter, Finset.mem_univ, true_and, i0, ilast, Fin.ext_iff]; omega
            · simp [A, i0]
          rw [Finset.card_insert_of_notMem hi0_not]
          split_ifs with h
          · rw [Finset.card_insert_of_notMem]; simp [A, ilast]; omega
          · omega
        have hI012 : I0.card + I1.card + I2.card = m + 2 := by
          rw [hI0_card, hI1_card, hI2_card]; split_ifs <;> omega
        have hI3_card : I3.card = m - 2 := by
          have hcomp : I3 ∪ {i0, ilast} = Finset.univ := by
            ext x; simp only [Finset.mem_union, I3, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, i0, ilast, Fin.ext_iff, iff_true]; omega
          have hdisj : Disjoint I3 {i0, ilast} := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [I3, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
            simp only [Finset.mem_insert, Finset.mem_singleton, i0, ilast, Fin.ext_iff] at hx2; omega
          have hne0l : i0 ≠ ilast := by simp [i0, ilast, Fin.ext_iff]; omega
          have hc := Finset.card_union_of_disjoint hdisj
          rw [hcomp, Finset.card_univ, Fintype.card_fin, Finset.card_pair hne0l] at hc; omega
        refine ⟨d, ?_, ?_⟩
        · -- Every vertex u ∈ C has Pr[u ∉ S] ≤ 3/5!
          refine hasM1M2_of_le_three_fifths d hOut_sub (fun u hu => ?_)
          set j := f.symm ⟨u, hu⟩
          have hj_eq : idx j = u := by simp [idx, j]
          have hmem : ∀ I : Finset (Fin m), Disjoint (I.image idx) {u} ↔ j ∉ I := by
            intro I; simp only [Finset.disjoint_singleton_right, Finset.mem_image, not_exists, not_and]
            exact ⟨fun h hjI => h j hjI hj_eq, fun h i hi heq => h (hidx_inj (heq.trans hj_eq.symm) ▸ hi)⟩
          simp only [d, SubsetDist.probDisjoint, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            S0, S1, S2, S3, hmem]
          by_cases hj0 : j.val = 0
          · have h0 : j ∈ I0 := by dsimp [I0]; split_ifs <;> simp [A, hj0]
            have h2 : j ∈ I2 := by
              have hje : j = i0 := Fin.ext hj0
              rw [hje]; exact Finset.mem_insert_self _ _
            simp only [h0, h2, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
          · by_cases hjl : j.val + 1 = m
            · have hj_last : j = ilast := Fin.ext (by dsimp [ilast]; omega)
              rw [hj_last]
              have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
              rcases this with hm0 | hm1' | hm2'
              · have h0 : ilast ∈ I0 := by simp [I0, hm0]
                have h2 : ilast ∈ I2 := by
                  dsimp [I2]; apply Finset.mem_insert_of_mem; split_ifs with h; · omega
                  simp [A, ilast]; omega
                simp only [h0, h2, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
              · have h0 : ilast ∈ I0 := by
                  dsimp [I0]; split_ifs with h; · omega
                  simp [A, ilast]; omega
                have h1 : ilast ∈ I1 := by simp [I1, hm1']
                simp only [h0, h1, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
              · have h1 : ilast ∈ I1 := by
                  dsimp [I1]; split_ifs with h; · omega
                  simp [A, ilast]; omega
                have h2 : ilast ∈ I2 := by dsimp [I2]; apply Finset.mem_insert_of_mem; simp [hm2']
                simp only [h1, h2, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
            · -- Interior vertex: j ∈ I3 AND j ∈ one of I0, I1, I2
              have h3 : j ∈ I3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
              have : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
              rcases this with h0 | h1 | h2
              · have hm0 : j ∈ I0 := by dsimp [I0]; split_ifs <;> simp [A, h0]
                simp only [hm0, h3, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
              · have hm1' : j ∈ I1 := by dsimp [I1]; split_ifs <;> simp [A, h1]
                simp only [hm1', h3, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
              · have hm2' : j ∈ I2 := by
                  dsimp [I2]; apply Finset.mem_insert_of_mem; split_ifs <;> simp [A, h2]
                simp only [hm2', h3, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
        · -- Every outcome dominates all of C, and E[|S|] = (2m + 2)/5!
          have hdom_all : ∀ v ∈ C, d.probDisjoint (insert v (C.filter (G_K.Adj v))) = 0 := by
            intro v hv
            let j := f.symm ⟨v, hv⟩
            have hj_eq : idx j = v := by simp [idx, j]
            have hhit : ∀ I : Finset (Fin m),
                (∃ k ∈ I, k = j ∨ j.val + 1 = k.val ∨ k.val + 1 = j.val) →
                ¬ Disjoint (I.image idx) (insert v (C.filter (G_K.Adj v))) := by
              intro I ⟨k, hkI, hk⟩
              rw [Finset.not_disjoint_iff]
              refine ⟨idx k, Finset.mem_image_of_mem idx hkI, ?_⟩
              rcases hk with rfl | hadj
              · rw [hj_eq]; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(f k).2, ?_⟩)
                rw [← hj_eq]; exact hRle ((hf_adj j k).mpr hadj)
            refine probDisjoint_eq_zero_of_all_hit d _ (fun p hp => ?_)
            simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · -- I0 dominates j
              refine hhit I0 ?_
              have : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
              rcases this with h0 | h1 | h2
              · exact ⟨j, by dsimp [I0]; split_ifs <;> simp [A, h0], Or.inl rfl⟩
              · exact ⟨⟨j.val - 1, by omega⟩, by dsimp [I0]; split_ifs <;> simp [A] <;> omega, Or.inr (Or.inr (by dsimp; omega))⟩
              · by_cases hjlast : j.val + 1 = m
                · have hm0 : m % 3 = 0 := by omega
                  exact ⟨ilast, by simp [I0, hm0], Or.inl (Fin.ext (by simp [ilast]; omega))⟩
                · exact ⟨⟨j.val + 1, by omega⟩, by dsimp [I0]; split_ifs <;> simp [A] <;> omega, Or.inr (Or.inl rfl)⟩
            · -- I1 dominates j
              refine hhit I1 ?_
              have : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
              rcases this with h0 | h1 | h2
              · by_cases hjlast : j.val + 1 = m
                · have hm1' : m % 3 = 1 := by omega
                  exact ⟨ilast, by simp [I1, hm1'], Or.inl (Fin.ext (by simp [ilast]; omega))⟩
                · exact ⟨⟨j.val + 1, by omega⟩, by dsimp [I1]; split_ifs <;> simp [A] <;> omega, Or.inr (Or.inl rfl)⟩
              · exact ⟨j, by dsimp [I1]; split_ifs <;> simp [A, h1], Or.inl rfl⟩
              · exact ⟨⟨j.val - 1, by omega⟩, by dsimp [I1]; split_ifs <;> simp [A] <;> omega, Or.inr (Or.inr (by dsimp; omega))⟩
            · -- I2 dominates j
              refine hhit I2 ?_
              by_cases hj0 : j.val = 0
              · exact ⟨i0, Finset.mem_insert_self _ _, Or.inl (Fin.ext hj0.symm)⟩
              · have : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
                rcases this with h0 | h1 | h2
                · exact ⟨⟨j.val - 1, by omega⟩, by dsimp [I2]; apply Finset.mem_insert_of_mem; split_ifs <;> simp [A] <;> omega, Or.inr (Or.inr (by dsimp; omega))⟩
                · by_cases hjlast : j.val + 1 = m
                  · have hm2' : m % 3 = 2 := by omega
                    exact ⟨ilast, by dsimp [I2]; apply Finset.mem_insert_of_mem; simp [hm2'], Or.inl (Fin.ext (by simp [ilast]; omega))⟩
                  · exact ⟨⟨j.val + 1, by omega⟩, by dsimp [I2]; apply Finset.mem_insert_of_mem; split_ifs <;> simp [A] <;> omega, Or.inr (Or.inl rfl)⟩
                · exact ⟨j, by dsimp [I2]; apply Finset.mem_insert_of_mem; split_ifs <;> simp [A, h2], Or.inl rfl⟩
            · -- I3 dominates j
              refine hhit I3 ?_
              by_cases hj0 : j.val = 0
              · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, Or.inr (Or.inl (by dsimp; omega))⟩
              · by_cases hjl : j.val + 1 = m
                · exact ⟨⟨m - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, Or.inr (Or.inr (by dsimp; omega))⟩
                · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, Or.inl rfl⟩
          rw [localCost, Finset.sum_eq_zero (fun v hv => by rw [hdom_all v hv, mul_zero]), add_zero, hCcard, hdef_split]
          have hexp : d.expCard = (2 * (m : ℚ) + 2) / 5 := by
            simp only [d, SubsetDist.expCard, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              S0, S1, S2, S3, Finset.card_image_of_injective _ hidx_inj]
            have h012q : (I0.card : ℚ) + (I1.card : ℚ) + (I2.card : ℚ) = (m : ℚ) + 2 := by exact_mod_cast hI012
            have h3q : (I3.card : ℚ) = (m : ℚ) - 2 := by
              have : I3.card + 2 = m := by omega
              have hq : (I3.card : ℚ) + 2 = (m : ℚ) := by exact_mod_cast this
              linarith
            linarith
          rw [hexp]
          have hnn : (0 : ℚ) ≤ ((∑ v ∈ C, (2 - B₀.degree v) : ℕ) : ℚ) := Nat.cast_nonneg _
          rw [Nat.cast_add]; norm_num at *; linarith

set_option maxHeartbeats 800000 in
/-- Cycle component distribution (`C_m` for `m ≥ 3`: general `m ∉ {4, 7}`, `C_4`, and `C_7`). -/
private lemma exists_comp_dist_cycle {N : ℕ} (G_K R₀ B₀ : SimpleGraph (Fin N))
    (K C : Finset (Fin N)) (hCK : C ⊆ K)
    (hGK_sub : ∀ u w, G_K.Adj u w → u ∈ K ∧ w ∈ K)
    (hRle : R₀ ≤ G_K) (hBeq : B₀ = G_K \ R₀)
    (hRdeg : ∀ u, R₀.degree u ≤ 2) (hBdeg : ∀ u, B₀.degree u ≤ 2)
    (hR_closed : ∀ u ∈ C, ∀ w ∉ C, ¬ R₀.Adj u w)
    (m : ℕ) (hm : 3 ≤ m) (f : Fin m ≃ {x // x ∈ C})
    (hf_adj : ∀ i j : Fin m, R₀.Adj (f i).1 (f j).1 ↔
      (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) :
    ∃ d : SubsetDist N C,
      HasM1M2 (outSet G_K K C) d ∧
      localCost G_K K C d ≤
        (2 * (C.card : ℚ) + ((∑ v ∈ C, (4 - G_K.degree v) : ℕ) : ℚ)) / 5 := by
  have hCcard : C.card = m := by
    have := Fintype.card_congr f
    simp only [Fintype.card_fin, Fintype.card_coe] at this
    exact this.symm
  have hdefB_le : ∑ v ∈ C, (2 - B₀.degree v) ≤ ∑ v ∈ C, (4 - G_K.degree v) := by
    refine Finset.sum_le_sum (fun v hv => ?_)
    have h := (deg_decomp_in_comp G_K R₀ B₀ K C hCK hGK_sub hRle hBeq hRdeg hBdeg hR_closed v hv).2.2
    omega
  have hdefB_le_q : ((∑ v ∈ C, (2 - B₀.degree v) : ℕ) : ℚ) ≤ ((∑ v ∈ C, (4 - G_K.degree v) : ℕ) : ℚ) := by
    exact_mod_cast hdefB_le
  have hOut_sub : outSet G_K K C ⊆ C := Finset.filter_subset _ _
  let idx : Fin m → Fin N := fun i => (f i).1
  have hidx_inj : Function.Injective idx := fun a b hab => f.injective (Subtype.ext hab)
  have hC_img : C = (Finset.univ : Finset (Fin m)).image idx := by
    ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, idx]
    exact ⟨fun hw => ⟨f.symm ⟨w, hw⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (f i).2⟩
  by_cases hm4 : m = 4
  · -- Case C_4
    subst hm4
    let v0 := idx ⟨0, by omega⟩
    let v1 := idx ⟨1, by omega⟩
    let v2 := idx ⟨2, by omega⟩
    let v3 := idx ⟨3, by omega⟩
    have hv0 : v0 ∈ C := (f ⟨0, by omega⟩).2
    have hv1 : v1 ∈ C := (f ⟨1, by omega⟩).2
    have hv2 : v2 ∈ C := (f ⟨2, by omega⟩).2
    have hv3 : v3 ∈ C := (f ⟨3, by omega⟩).2
    have hR01 : G_K.Adj v0 v1 := hRle ((hf_adj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl))
    have hR12 : G_K.Adj v1 v2 := hRle ((hf_adj ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl rfl))
    have hR23 : G_K.Adj v2 v3 := hRle ((hf_adj ⟨2, by omega⟩ ⟨3, by omega⟩).mpr (Or.inl rfl))
    have hR30 : G_K.Adj v3 v0 := hRle ((hf_adj ⟨3, by omega⟩ ⟨0, by omega⟩).mpr (Or.inl (by norm_num)))
    have hC4 : C = {v0, v1, v2, v3} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        have hlt := (f.symm ⟨w, hw⟩).isLt
        have : (f.symm ⟨w, hw⟩).val = 0 ∨ (f.symm ⟨w, hw⟩).val = 1 ∨
            (f.symm ⟨w, hw⟩).val = 2 ∨ (f.symm ⟨w, hw⟩).val = 3 := by omega
        rcases this with h0 | h1 | h2 | h3
        · left; simpa [v0, idx] using congrArg idx (Fin.ext h0 : f.symm ⟨w, hw⟩ = ⟨0, by omega⟩)
        · right; left; simpa [v1, idx] using congrArg idx (Fin.ext h1 : f.symm ⟨w, hw⟩ = ⟨1, by omega⟩)
        · right; right; left; simpa [v2, idx] using congrArg idx (Fin.ext h2 : f.symm ⟨w, hw⟩ = ⟨2, by omega⟩)
        · right; right; right; simpa [v3, idx] using congrArg idx (Fin.ext h3 : f.symm ⟨w, hw⟩ = ⟨3, by omega⟩)
      · rintro (rfl | rfl | rfl | rfl) <;> assumption
    by_cases hch : B₀.Adj v0 v2 ∨ B₀.Adj v1 v3
    · -- Subcase C_4 with a chord: WLOG (a, b, c, d') in cyclic order with G_K.Adj a c
      have hex_ord : ∃ a b c e : Fin N,
          C = {a, b, c, e} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
          G_K.Adj a b ∧ G_K.Adj b c ∧ G_K.Adj c e ∧ G_K.Adj e a ∧ G_K.Adj a c := by
        have hne : ∀ i j : Fin 4, i ≠ j → idx i ≠ idx j := fun i j h => fun heq => h (hidx_inj heq)
        rcases hch with h02 | h13
        · refine ⟨v0, v1, v2, v3, hC4, hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
            hne 1 2 (by decide), hne 1 3 (by decide), hne 2 3 (by decide),
            hR01, hR12, hR23, hR30, ?_⟩
          rw [hBeq] at h02; exact h02.1
        · refine ⟨v1, v2, v3, v0, ?_, hne 1 2 (by decide), hne 1 3 (by decide), hne 1 0 (by decide),
            hne 2 3 (by decide), hne 2 0 (by decide), hne 3 0 (by decide),
            hR12, hR23, hR30, hR01, ?_⟩
          · rw [hC4]; ext w; simp; tauto
          · rw [hBeq] at h13; exact h13.1
      obtain ⟨a, b, c, e, hCe, hab, hac, hae, hbc, hbe, hce, hGab, hGbc, hGce, hGea, hGac⟩ := hex_ord
      have haC : a ∈ C := by rw [hCe]; simp
      have hbC : b ∈ C := by rw [hCe]; simp
      have hcC : c ∈ C := by rw [hCe]; simp
      have heC : e ∈ C := by rw [hCe]; simp
      let L5 : List (Finset (Fin N)) := [{a}, {c}, {a, b}, {c, e}, {b, e}]
      let d : SubsetDist N C := uniformDist L5 (by simp [L5]) (by
        intro S hS; simp only [L5, List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl <;>
          (intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption))
      refine ⟨d, ?_, ?_⟩
      · refine hasM1M2_of_le_three_fifths d hOut_sub (fun u hu => ?_)
        rw [hCe] at hu
        rcases Finset.mem_insert.mp hu with hua | hu1
        · rw [hua, uniformDist_probDisjoint]
          have hc : L5.countP (fun S => decide (Disjoint S {a})) = 3 := by
            simp [L5, List.countP_cons, Finset.disjoint_singleton_right, hab, hac, hae]
          rw [hc]; norm_num [L5]
        · rcases Finset.mem_insert.mp hu1 with hub | hu2
          · rw [hub, uniformDist_probDisjoint]
            have hc : L5.countP (fun S => decide (Disjoint S {b})) = 3 := by
              simp [L5, List.countP_cons, Finset.disjoint_singleton_right, hab.symm, hbc, hbe]
            rw [hc]; norm_num [L5]
          · rcases Finset.mem_insert.mp hu2 with huc | hu3
            · rw [huc, uniformDist_probDisjoint]
              have hc : L5.countP (fun S => decide (Disjoint S {c})) = 3 := by
                simp [L5, List.countP_cons, Finset.disjoint_singleton_right, hac.symm, hbc.symm, hce]
              rw [hc]; norm_num [L5]
            · rw [Finset.mem_singleton.mp hu3, uniformDist_probDisjoint]
              have hc : L5.countP (fun S => decide (Disjoint S {e})) = 3 := by
                simp [L5, List.countP_cons, Finset.disjoint_singleton_right, hae.symm, hce.symm, hbe.symm]
              rw [hc]; norm_num [L5]
      · have hexp : d.expCard = 8 / 5 := by
          rw [uniformDist_expCard]
          simp [L5, Finset.card_pair hab, Finset.card_pair hce, Finset.card_pair hbe]
          norm_num
        have hdom0 : ∀ v ∈ C, d.probDisjoint (insert v (C.filter (G_K.Adj v))) = 0 := by
          intro v hv; refine probDisjoint_eq_zero_of_all_hit d _ (fun p hp => ?_)
          simp only [d, uniformDist, L5, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
          rw [hCe] at hv
          have ha_dom : a ∈ insert v (C.filter (G_K.Adj v)) := by
            rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact Finset.mem_insert_self _ _
            · rcases Finset.mem_insert.mp hv1 with rfl | hv2
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haC, hGab.symm⟩)
              · rcases Finset.mem_insert.mp hv2 with rfl | hv3
                · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haC, hGac.symm⟩)
                · rw [Finset.mem_singleton.mp hv3]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haC, hGea⟩)
          have hc_dom : c ∈ insert v (C.filter (G_K.Adj v)) := by
            rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hcC, hGac⟩)
            · rcases Finset.mem_insert.mp hv1 with rfl | hv2
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hcC, hGbc⟩)
              · rcases Finset.mem_insert.mp hv2 with rfl | hv3
                · exact Finset.mem_insert_self _ _
                · rw [Finset.mem_singleton.mp hv3]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hcC, hGce.symm⟩)
          rcases hp with ⟨S, rfl | rfl | rfl | rfl | rfl, rfl⟩
          · exact Finset.not_disjoint_iff.mpr ⟨a, by simp, ha_dom⟩
          · exact Finset.not_disjoint_iff.mpr ⟨c, by simp, hc_dom⟩
          · exact Finset.not_disjoint_iff.mpr ⟨a, by simp, ha_dom⟩
          · exact Finset.not_disjoint_iff.mpr ⟨c, by simp, hc_dom⟩
          · rw [Finset.not_disjoint_iff]
            rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact ⟨b, by simp, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbC, hGab⟩)⟩
            · rcases Finset.mem_insert.mp hv1 with rfl | hv2
              · exact ⟨v, by simp, Finset.mem_insert_self _ _⟩
              · rcases Finset.mem_insert.mp hv2 with rfl | hv3
                · exact ⟨b, by simp, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbC, hGbc.symm⟩)⟩
                · rw [Finset.mem_singleton.mp hv3]; exact ⟨e, by simp, Finset.mem_insert_self _ _⟩
        rw [localCost, hexp, Finset.sum_eq_zero (fun v hv => by rw [hdom0 v hv, mul_zero]), add_zero, hCcard]
        have hnn : (0 : ℚ) ≤ ((∑ v ∈ C, (4 - G_K.degree v) : ℕ) : ℚ) := Nat.cast_nonneg _
        norm_num at *; linarith
    · -- Subcase C_4 with NO chord: uniform singletons {v0}, {v1}, {v2}, {v3}
      push Not at hch
      have hne : ∀ i j : Fin 4, i ≠ j → idx i ≠ idx j := fun i j h => fun heq => h (hidx_inj heq)
      let L4 : List (Finset (Fin N)) := [{v0}, {v1}, {v2}, {v3}]
      let d : SubsetDist N C := uniformDist L4 (by simp [L4]) (by
        intro S hS; simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> exact Finset.singleton_subset_iff.mpr (by assumption))
      refine ⟨d, ?_, ?_⟩
      · refine ⟨fun u hu => ?_, fun u₁ hu₁ u₂ hu₂ hne12 => ?_⟩
        · have huC := hOut_sub hu
          rw [uniformDist_probDisjoint]
          have hle3 : L4.countP (fun S => decide (Disjoint S {u})) ≤ 3 := by
            rw [hC4] at huC
            have hself : ∀ x : Fin N, ¬ Disjoint ({x} : Finset (Fin N)) {x} := fun x => by simp
            rcases Finset.mem_insert.mp huC with h0 | h1
            · rw [h0]; simp only [L4, List.countP_cons, List.countP_nil, decide_eq_true_eq, hself, ↓reduceIte]; split_ifs <;> omega
            · rcases Finset.mem_insert.mp h1 with h1' | h2
              · rw [h1']; simp only [L4, List.countP_cons, List.countP_nil, decide_eq_true_eq, hself, ↓reduceIte]; split_ifs <;> omega
              · rcases Finset.mem_insert.mp h2 with h2' | h3
                · rw [h2']; simp only [L4, List.countP_cons, List.countP_nil, decide_eq_true_eq, hself, ↓reduceIte]; split_ifs <;> omega
                · rw [Finset.mem_singleton.mp h3]; simp only [L4, List.countP_cons, List.countP_nil, decide_eq_true_eq, hself, ↓reduceIte]; split_ifs <;> omega
          have hq : ((L4.countP (fun S => decide (Disjoint S {u})) : ℕ) : ℚ) ≤ 3 := by exact_mod_cast hle3
          have hlen : (L4.length : ℚ) = 4 := by norm_num [L4]
          rw [hlen]; linarith
        · have h1C := hOut_sub hu₁; have h2C := hOut_sub hu₂
          rw [uniformDist_probDisjoint]
          -- At least 2 of the 4 singletons intersect {u₁, u₂}
          have hle2 : L4.countP (fun S => decide (Disjoint S {u₁, u₂})) ≤ 2 := by
            have hlen4 : L4.length = 4 := rfl
            have hnodup : L4.Nodup := by
              have h01 : v0 ≠ v1 := hne ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
              have h02 : v0 ≠ v2 := hne ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
              have h03 : v0 ≠ v3 := hne ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp)
              have h12 : v1 ≠ v2 := hne ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp)
              have h13 : v1 ≠ v3 := hne ⟨1, by omega⟩ ⟨3, by omega⟩ (by simp)
              have h23 : v2 ≠ v3 := hne ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp)
              simp only [L4, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Finset.singleton_inj,
                not_or, List.nodup_nil, and_true]
              exact ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, ⟨h23, not_false⟩⟩
            have hhit1 : ({u₁} : Finset (Fin N)) ∈ L4 := by
              rw [hC4] at h1C; rcases Finset.mem_insert.mp h1C with rfl | h1; · simp [L4]
              rcases Finset.mem_insert.mp h1 with rfl | h2; · simp [L4]
              rcases Finset.mem_insert.mp h2 with rfl | h3; · simp [L4]
              rw [Finset.mem_singleton.mp h3]; simp [L4]
            have hhit2 : ({u₂} : Finset (Fin N)) ∈ L4 := by
              rw [hC4] at h2C; rcases Finset.mem_insert.mp h2C with rfl | h1; · simp [L4]
              rcases Finset.mem_insert.mp h1 with rfl | h2; · simp [L4]
              rcases Finset.mem_insert.mp h2 with rfl | h3; · simp [L4]
              rw [Finset.mem_singleton.mp h3]; simp [L4]
            have hfilt_sub : (L4.filter (fun S => decide (Disjoint S {u₁, u₂}))).toFinset ⊆
                L4.toFinset \ {{u₁}, {u₂}} := by
              intro S hS; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hS
              rw [Finset.mem_sdiff, List.mem_toFinset]
              refine ⟨hS.1, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl)
              · exact Finset.disjoint_left.mp hS.2 (Finset.mem_singleton_self _) (Finset.mem_insert_self _ _)
              · exact Finset.disjoint_left.mp hS.2 (Finset.mem_singleton_self _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hcard_f := Finset.card_le_card hfilt_sub
            rw [List.toFinset_card_of_nodup (hnodup.filter _), ← List.countP_eq_length_filter] at hcard_f
            have hsub2 : ({({u₁} : Finset (Fin N)), {u₂}} : Finset (Finset (Fin N))) ⊆ L4.toFinset := by
              intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
              rw [List.mem_toFinset]; rcases hS with rfl | rfl; exact hhit1; exact hhit2
            rw [Finset.card_sdiff_of_subset hsub2, List.toFinset_card_of_nodup hnodup,
                Finset.card_pair (by simp [Finset.singleton_inj, hne12]), hlen4] at hcard_f
            exact hcard_f
          have hq : ((L4.countP (fun S => decide (Disjoint S {u₁, u₂})) : ℕ) : ℚ) ≤ 2 := by exact_mod_cast hle2
          have hlen : (L4.length : ℚ) = 4 := by norm_num [L4]
          rw [hlen]; linarith
      · -- Local cost check on chordless C_4
        have hexp : d.expCard = 1 := by rw [uniformDist_expCard]; norm_num [L4]
        have hdin0 : ∀ v ∈ C, (C.filter (B₀.Adj v)).card = 0 := by
          intro v hv; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hw hBvw
          have hne_vw : v ≠ w := B₀.ne_of_adj hBvw
          have hnotR : ¬ R₀.Adj v w := by rw [hBeq] at hBvw; exact hBvw.2
          rw [hC4] at hv hw
          rcases Finset.mem_insert.mp hv with rfl | hv1
          · rcases Finset.mem_insert.mp hw with rfl | hw1; · exact hne_vw rfl
            rcases Finset.mem_insert.mp hw1 with rfl | hw2; · exact hnotR ((hf_adj 0 1).mpr (Or.inl rfl))
            rcases Finset.mem_insert.mp hw2 with rfl | hw3; · exact hch.1 hBvw
            rw [Finset.mem_singleton.mp hw3] at hnotR; exact hnotR ((hf_adj 0 3).mpr (Or.inr rfl))
          · rcases Finset.mem_insert.mp hv1 with rfl | hv2
            · rcases Finset.mem_insert.mp hw with rfl | hw1; · exact hnotR ((hf_adj 1 0).mpr (Or.inr rfl))
              rcases Finset.mem_insert.mp hw1 with rfl | hw2; · exact hne_vw rfl
              rcases Finset.mem_insert.mp hw2 with rfl | hw3; · exact hnotR ((hf_adj 1 2).mpr (Or.inl rfl))
              rw [Finset.mem_singleton.mp hw3] at hBvw; exact hch.2 hBvw
            · rcases Finset.mem_insert.mp hv2 with rfl | hv3
              · rcases Finset.mem_insert.mp hw with rfl | hw1; · exact hch.1 hBvw.symm
                rcases Finset.mem_insert.mp hw1 with rfl | hw2; · exact hnotR ((hf_adj 2 1).mpr (Or.inr rfl))
                rcases Finset.mem_insert.mp hw2 with rfl | hw3; · exact hne_vw rfl
                rw [Finset.mem_singleton.mp hw3] at hnotR; exact hnotR ((hf_adj 2 3).mpr (Or.inl rfl))
              · rw [Finset.mem_singleton.mp hv3] at hne_vw hnotR hBvw
                rcases Finset.mem_insert.mp hw with rfl | hw1; · exact hnotR ((hf_adj 3 0).mpr (Or.inl rfl))
                rcases Finset.mem_insert.mp hw1 with rfl | hw2; · exact hch.2 hBvw.symm
                rcases Finset.mem_insert.mp hw2 with rfl | hw3; · exact hnotR ((hf_adj 3 2).mpr (Or.inr rfl))
                rw [Finset.mem_singleton.mp hw3] at hne_vw; exact hne_vw rfl
        have hpd_le : ∀ v ∈ C, d.probDisjoint (insert v (C.filter (G_K.Adj v))) ≤ 1 / 4 := by
          intro v hv
          rw [uniformDist_probDisjoint]
          have hle1 : L4.countP (fun S => decide (Disjoint S (insert v (C.filter (G_K.Adj v))))) ≤ 1 := by
            -- At most 1 of {v0}, {v1}, {v2}, {v3} is disjoint from closed neighborhood of v in C_4
            rw [hC4] at hv
            have hhit : ∀ w x : Fin N, x ∈ insert w (C.filter (G_K.Adj w)) → ¬ Disjoint ({x} : Finset (Fin N)) (insert w (C.filter (G_K.Adj w))) :=
              fun w x hx => Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_singleton_self _, hx⟩
            rcases Finset.mem_insert.mp hv with rfl | hw1
            · have h0 := hhit v0 v0 (Finset.mem_insert_self _ _)
              have h1 := hhit v0 v1 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv1, hR01⟩))
              have h3 := hhit v0 v3 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv3, hR30.symm⟩))
              simp only [L4, List.countP_cons, List.countP_nil, decide_eq_true_eq, h0, h1, h3, ↓reduceIte]
              split_ifs <;> omega
            · rcases Finset.mem_insert.mp hw1 with rfl | hw2
              · have h0 := hhit v1 v0 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv0, hR01.symm⟩))
                have h1 := hhit v1 v1 (Finset.mem_insert_self _ _)
                have h2 := hhit v1 v2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv2, hR12⟩))
                simp only [L4, List.countP_cons, List.countP_nil, decide_eq_true_eq, h0, h1, h2, ↓reduceIte]
                split_ifs <;> omega
              · rcases Finset.mem_insert.mp hw2 with rfl | hw3
                · have h1 := hhit v2 v1 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv1, hR12.symm⟩))
                  have h2 := hhit v2 v2 (Finset.mem_insert_self _ _)
                  have h3 := hhit v2 v3 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv3, hR23⟩))
                  simp only [L4, List.countP_cons, List.countP_nil, decide_eq_true_eq, h1, h2, h3, ↓reduceIte]
                  split_ifs <;> omega
                · rw [Finset.mem_singleton.mp hw3]
                  have h0 := hhit v3 v0 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv0, hR30⟩))
                  have h2 := hhit v3 v2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv2, hR23.symm⟩))
                  have h3 := hhit v3 v3 (Finset.mem_insert_self _ _)
                  simp only [L4, List.countP_cons, List.countP_nil, decide_eq_true_eq, h0, h2, h3, ↓reduceIte]
                  split_ifs <;> omega
          have hq : ((L4.countP (fun S => decide (Disjoint S (insert v (C.filter (G_K.Adj v))))) : ℕ) : ℚ) ≤ 1 := by exact_mod_cast hle1
          have hlen : (L4.length : ℚ) = 4 := by norm_num [L4]
          rw [hlen]; linarith
        have hsum_le : ∑ v ∈ C, outFactor (((K \ C).filter (G_K.Adj v)).card) *
            d.probDisjoint (insert v (C.filter (G_K.Adj v))) ≤
            ∑ v ∈ C, ((3 : ℚ) / 20 + ((2 - B₀.degree v : ℕ) : ℚ) / 5) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hdec := (deg_decomp_in_comp G_K R₀ B₀ K C hCK hGK_sub hRle hBeq hRdeg hBdeg hR_closed v hv).2.1
          have hd0 := hdin0 v hv
          have hdout : ((K \ C).filter (G_K.Adj v)).card = B₀.degree v := by omega
          have hB2 := hBdeg v
          have hstep1 := mul_le_mul_of_nonneg_left (hpd_le v hv) (outFactor_nonneg (((K \ C).filter (G_K.Adj v)).card))
          refine le_trans hstep1 ?_
          rw [hdout]
          have : B₀.degree v = 0 ∨ B₀.degree v = 1 ∨ B₀.degree v = 2 := by omega
          rcases this with h0 | h1 | h2
          · rw [h0]; norm_num [outFactor]
          · rw [h1]; norm_num [outFactor]
          · rw [h2]; norm_num [outFactor]
        have hsum_rhs : ∑ v ∈ C, ((3 : ℚ) / 20 + ((2 - B₀.degree v : ℕ) : ℚ) / 5) =
            3 / 5 + ((∑ v ∈ C, (2 - B₀.degree v) : ℕ) : ℚ) / 5 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hCcard, ← Finset.sum_div, ← Nat.cast_sum]
          norm_num
        rw [localCost, hexp, hCcard]
        rw [hsum_rhs] at hsum_le
        have h4q : (4 : ℚ) = (4 : ℕ) := by norm_num
        linarith
  · by_cases hm7 : m = 7
    · -- Case C_7: length-2 chord fast path, else Fin 128 dichotomy!
      subst hm7
      -- Option A distribution: uniform over 7 distance-3 pairs {idx r, idx (r + 3 mod 7)}
      let pair7 : Fin 7 → Finset (Fin N) := fun r => {idx r, idx ⟨(r.val + 3) % 7, Nat.mod_lt _ (by omega)⟩}
      let LA : List (Finset (Fin N)) := (List.finRange 7).map pair7
      let dA : SubsetDist N C := uniformDist LA (by simp [LA]) (by
        intro S hS; rcases List.mem_map.mp hS with ⟨r, _, rfl⟩
        intro x hx; simp only [pair7, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact (f _).2)
      have hdA_exp : dA.expCard = 2 := by
        rw [uniformDist_expCard]
        have hcard2 : ∀ r : Fin 7, (pair7 r).card = 2 := by
          intro r; apply Finset.card_pair; intro heq
          have := hidx_inj heq; simp only [Fin.ext_iff] at this; omega
        have hmap : LA.map (fun S => (S.card : ℚ)) = (List.finRange 7).map (fun _ => (2 : ℚ)) := by
          simp only [LA, List.map_map, Function.comp_def]
          refine List.map_congr_left (fun r _ => by rw [hcard2 r]; norm_num)
        rw [hmap]
        have hlen : (LA.length : ℚ) = 7 := by simp [LA]
        rw [hlen]; norm_num [List.finRange]
      have hdA_M1M2 : HasM1M2 (outSet G_K K C) dA := by
        have hcount_iff : ∀ (T : Finset (Fin N)),
            LA.countP (fun S => decide (Disjoint S T)) =
            (List.finRange 7).countP (fun r => decide (Disjoint (pair7 r) T)) := by
          intro T; simp [LA, List.countP_map, Function.comp_def]
        refine ⟨fun u hu => ?_, fun u₁ hu₁ u₂ hu₂ hne => ?_⟩
        · have huC := hOut_sub hu
          let a := f.symm ⟨u, huC⟩
          have ha_eq : idx a = u := by simp [idx, a]
          rw [uniformDist_probDisjoint, hcount_iff]
          have hdisj_iff : ∀ r : Fin 7, Disjoint (pair7 r) {u} ↔ (r ≠ a ∧ (r.val + 3) % 7 ≠ a.val) := by
            intro r; simp only [pair7, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton, not_or]
            rw [← ha_eq]; constructor
            · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (congrArg idx h.symm), fun h => h2 (congrArg idx (Fin.ext h.symm))⟩
            · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (hidx_inj h.symm), fun h => h2 (congrArg Fin.val (hidx_inj h.symm))⟩
          have hle5 : (List.finRange 7).countP (fun r => decide (Disjoint (pair7 r) {u})) ≤ 5 := by
            have hconv : (List.finRange 7).countP (fun r => decide (Disjoint (pair7 r) {u})) =
                (List.finRange 7).countP (fun r => decide (r ≠ a ∧ (r.val + 3) % 7 ≠ a.val)) := by
              congr 1; funext r; exact propext (hdisj_iff r) |> fun h => by simp [h]
            rw [hconv]
            have hall : ∀ x : Fin 7, (List.finRange 7).countP (fun r => decide (r ≠ x ∧ (r.val + 3) % 7 ≠ x.val)) ≤ 5 := by decide
            exact hall a
          have hq : (((List.finRange 7).countP (fun r => decide (Disjoint (pair7 r) {u})) : ℕ) : ℚ) ≤ 5 := by exact_mod_cast hle5
          have hlen : (LA.length : ℚ) = 7 := by simp [LA]
          rw [hlen]; linarith
        · have h1C := hOut_sub hu₁; have h2C := hOut_sub hu₂
          let a := f.symm ⟨u₁, h1C⟩
          let b := f.symm ⟨u₂, h2C⟩
          have ha_eq : idx a = u₁ := by simp [idx, a]
          have hb_eq : idx b = u₂ := by simp [idx, b]
          have hab : a ≠ b := fun h => hne (by rw [← ha_eq, ← hb_eq, h])
          rw [uniformDist_probDisjoint, hcount_iff]
          have hdisj_iff : ∀ r : Fin 7, Disjoint (pair7 r) {u₁, u₂} ↔
              (r ≠ a ∧ (r.val + 3) % 7 ≠ a.val ∧ r ≠ b ∧ (r.val + 3) % 7 ≠ b.val) := by
            intro r
            simp only [pair7, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
              Finset.mem_insert, Finset.mem_singleton, not_or]
            rw [← ha_eq, ← hb_eq]
            constructor
            · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
              exact ⟨fun h => h1 (congrArg idx h), fun h => h3 (congrArg idx (Fin.ext h)),
                fun h => h2 (congrArg idx h), fun h => h4 (congrArg idx (Fin.ext h))⟩
            · rintro ⟨h1, h2, h3, h4⟩
              exact ⟨⟨fun h => h1 (hidx_inj h), fun h => h3 (hidx_inj h)⟩,
                ⟨fun h => h2 (congrArg Fin.val (hidx_inj h)), fun h => h4 (congrArg Fin.val (hidx_inj h))⟩⟩
          have hle4 : (List.finRange 7).countP (fun r => decide (Disjoint (pair7 r) {u₁, u₂})) ≤ 4 := by
            have hconv : (List.finRange 7).countP (fun r => decide (Disjoint (pair7 r) {u₁, u₂})) =
                (List.finRange 7).countP (fun r => decide (r ≠ a ∧ (r.val + 3) % 7 ≠ a.val ∧ r ≠ b ∧ (r.val + 3) % 7 ≠ b.val)) := by
              congr 1; funext r; exact propext (hdisj_iff r) |> fun h => by simp [h]
            rw [hconv]
            have hall : ∀ x y : Fin 7, x ≠ y →
                (List.finRange 7).countP (fun r => decide (r ≠ x ∧ (r.val + 3) % 7 ≠ x.val ∧ r ≠ y ∧ (r.val + 3) % 7 ≠ y.val)) ≤ 4 := by decide
            exact hall a b hab
          have hq : (((List.finRange 7).countP (fun r => decide (Disjoint (pair7 r) {u₁, u₂})) : ℕ) : ℚ) ≤ 4 := by exact_mod_cast hle4
          have hlen : (LA.length : ℚ) = 7 := by simp [LA]
          rw [hlen]; linarith
      -- Helper: on C_7, ONLY pair7 ⟨(i+2)%7, _⟩ can miss T_in (idx i)!
      have hdA_only_miss : ∀ (i r : Fin 7),
          r.val ≠ (i.val + 2) % 7 → ¬ Disjoint (pair7 r) (insert (idx i) (C.filter (G_K.Adj (idx i)))) := by
        intro i r hr
        have hhit_idx : ∀ j : Fin 7, (j = i ∨ (i.val + 1) % 7 = j.val ∨ (j.val + 1) % 7 = i.val) →
            idx j ∈ insert (idx i) (C.filter (G_K.Adj (idx i))) := by
          intro j hj
          rcases hj with rfl | hadj
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(f j).2, hRle ((hf_adj i j).mpr hadj)⟩)
        have hcase : ∀ a b : Fin 7, b.val ≠ (a.val + 2) % 7 →
            (b = a ∨ (a.val + 1) % 7 = b.val ∨ (b.val + 1) % 7 = a.val) ∨
            ((b.val + 3) % 7 = a.val ∨ (a.val + 1) % 7 = (b.val + 3) % 7 ∨ (((b.val + 3) % 7) + 1) % 7 = a.val) := by decide
        rcases hcase i r hr with h1 | h2
        · exact Finset.not_disjoint_iff.mpr ⟨idx r, by simp [pair7], hhit_idx r h1⟩
        · let r3 : Fin 7 := ⟨(r.val + 3) % 7, Nat.mod_lt _ (by omega)⟩
          have hr3 : r3 = i ∨ (i.val + 1) % 7 = r3.val ∨ (r3.val + 1) % 7 = i.val := by
            rcases h2 with h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          exact Finset.not_disjoint_iff.mpr ⟨idx r3, by simp [pair7, r3], hhit_idx r3 hr3⟩
      have hdA_pd_le : ∀ i : Fin 7,
          dA.probDisjoint (insert (idx i) (C.filter (G_K.Adj (idx i)))) ≤ 1 / 7 := by
        intro i
        rw [uniformDist_probDisjoint]
        have hcnt : LA.countP (fun S => decide (Disjoint S (insert (idx i) (C.filter (G_K.Adj (idx i)))))) ≤ 1 := by
          rw [show LA.countP _ = (List.finRange 7).countP (fun r => decide (Disjoint (pair7 r) (insert (idx i) (C.filter (G_K.Adj (idx i))))))
            by simp [LA, List.countP_map, Function.comp_def]]
          have hle : (List.finRange 7).countP (fun r => decide (Disjoint (pair7 r) (insert (idx i) (C.filter (G_K.Adj (idx i)))))) ≤
              (List.finRange 7).countP (fun r : Fin 7 => decide (r.val = (i.val + 2) % 7)) := by
            refine List.countP_mono_left (fun r _ hr => ?_)
            simp only [decide_eq_true_eq] at hr ⊢
            by_contra hne; exact hdA_only_miss i r hne hr
          have heq1 : ∀ x : Fin 7, (List.finRange 7).countP (fun r : Fin 7 => decide (r.val = (x.val + 2) % 7)) = 1 := by decide
          have := heq1 i; omega
        have hq : ((LA.countP (fun S => decide (Disjoint S (insert (idx i) (C.filter (G_K.Adj (idx i)))))) : ℕ) : ℚ) ≤ 1 := by
          exact_mod_cast hcnt
        have hlen : (LA.length : ℚ) = 7 := by simp [LA]
        rw [hlen]; linarith
      by_cases hlen2 : ∃ a : Fin 7, B₀.Adj (idx a) (idx ⟨(a.val + 2) % 7, Nat.mod_lt _ (by omega)⟩)
      · -- Subcase 7a: length-2 chord exists -> dA wins with cost ≤ 2 + 5/7 = 19/7 < 14/5!
        obtain ⟨a, haB⟩ := hlen2
        let b : Fin 7 := ⟨(a.val + 2) % 7, Nat.mod_lt _ (by omega)⟩
        have hab_ne : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
        have hzero_a : dA.probDisjoint (insert (idx a) (C.filter (G_K.Adj (idx a)))) = 0 := by
          refine probDisjoint_eq_zero_of_all_hit dA _ (fun p hp => ?_)
          simp only [dA, uniformDist, LA, List.mem_map] at hp
          rcases hp with ⟨S, ⟨r, _, rfl⟩, rfl⟩
          by_cases hr : r.val = (a.val + 2) % 7
          · refine Finset.not_disjoint_iff.mpr ⟨idx b, ?_, ?_⟩
            · have : r = b := Fin.ext hr; rw [this]; simp [pair7]
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(f b).2, by rw [hBeq] at haB; exact haB.1⟩)
          · exact hdA_only_miss a r hr
        have hzero_b : dA.probDisjoint (insert (idx b) (C.filter (G_K.Adj (idx b)))) = 0 := by
          refine probDisjoint_eq_zero_of_all_hit dA _ (fun p hp => ?_)
          simp only [dA, uniformDist, LA, List.mem_map] at hp
          rcases hp with ⟨S, ⟨r, _, rfl⟩, rfl⟩
          by_cases hr : r.val = (b.val + 2) % 7
          · refine Finset.not_disjoint_iff.mpr ⟨idx a, ?_, ?_⟩
            · have ha_eq_r3 : (r.val + 3) % 7 = a.val := by dsimp [b] at hr; omega
              have hmem : idx ⟨(r.val + 3) % 7, Nat.mod_lt _ (by omega)⟩ ∈ pair7 r := by simp [pair7]
              have ha_fin : (⟨(r.val + 3) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = a := Fin.ext ha_eq_r3
              rwa [ha_fin] at hmem
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(f a).2, by rw [hBeq] at haB; exact haB.1.symm⟩)
          · exact hdA_only_miss b r hr
        refine ⟨dA, hdA_M1M2, ?_⟩
        have hsum_img : ∀ g : Fin N → ℚ, ∑ v ∈ C, g v = ∑ i : Fin 7, g (idx i) :=
          fun g => by rw [hC_img, Finset.sum_image (fun x _ y _ h => hidx_inj h)]
        rw [localCost, hdA_exp, hsum_img, hCcard]
        have hsum_le : ∑ i : Fin 7, outFactor (((K \ C).filter (G_K.Adj (idx i))).card) *
            dA.probDisjoint (insert (idx i) (C.filter (G_K.Adj (idx i)))) ≤
            ∑ i : Fin 7, (if i = a ∨ i = b then (0 : ℚ) else 1 / 7) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          split_ifs with h
          · rcases h with rfl | rfl
            · rw [hzero_a, mul_zero]
            · rw [hzero_b, mul_zero]
          · exact le_trans (mul_le_mul_of_nonneg_right (outFactor_le_one _) (dA.probDisjoint_nonneg _))
              (by rw [one_mul]; exact hdA_pd_le i)
        have hsum_val : ∑ i : Fin 7, (if i = a ∨ i = b then (0 : ℚ) else 1 / 7) = 5 / 7 := by
          rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (fun i : Fin 7 => i = a ∨ i = b)]
          have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => i = a ∨ i = b), (if i = a ∨ i = b then (0 : ℚ) else 1 / 7) = 0 :=
            Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => ¬ (i = a ∨ i = b)), (if i = a ∨ i = b then (0 : ℚ) else 1 / 7) =
              ((Finset.univ.filter (fun i : Fin 7 => ¬ (i = a ∨ i = b))).card : ℚ) * (1 / 7) := by
            rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_filter.mp hi).2), Finset.sum_const, nsmul_eq_mul]
          have hcard_ab : (Finset.univ.filter (fun i : Fin 7 => i = a ∨ i = b)).card = 2 := by
            have heq : Finset.univ.filter (fun i : Fin 7 => i = a ∨ i = b) = {a, b} := by ext x; simp
            rw [heq, Finset.card_pair hab_ne]
          have hcard_compl : (Finset.univ.filter (fun i : Fin 7 => ¬ (i = a ∨ i = b))).card = 5 := by
            have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7))) (p := fun i => i = a ∨ i = b)
            simp only [Finset.card_univ, Fintype.card_fin] at htot; omega
          rw [h1, h2, hcard_compl]; norm_num
        have hnn : (0 : ℚ) ≤ ((∑ v ∈ C, (4 - G_K.degree v) : ℕ) : ℚ) := Nat.cast_nonneg _
        have h7q : ((7 : ℕ) : ℚ) = 7 := by norm_num
        rw [h7q]; linarith
      · -- Subcase 7b: NO length-2 chords! Only length-3 chords -> Fin 128 dichotomy!
        push Not at hlen2
        let bitOf : Fin 7 → ℕ := fun r =>
          if B₀.Adj (idx r) (idx ⟨(r.val + 3) % 7, Nat.mod_lt _ (by omega)⟩) then 2 ^ r.val else 0
        let maskVal : ℕ := ∑ r : Fin 7, bitOf r
        have hmask_lt : maskVal < 128 := by
          have hle : maskVal ≤ ∑ r : Fin 7, 2 ^ r.val :=
            Finset.sum_le_sum (fun r _ => by dsimp [bitOf]; split_ifs; exact le_rfl; exact Nat.zero_le _)
          have h127 : ∑ r : Fin 7, 2 ^ r.val = 127 := by decide
          omega
        let mask : Fin 128 := ⟨maskVal, hmask_lt⟩
        have hbit : ∀ r : Fin 7, ((mask.val >>> r.val) &&& 1 == 1) = true ↔
            B₀.Adj (idx r) (idx ⟨(r.val + 3) % 7, Nat.mod_lt _ (by omega)⟩) := by
          intro r
          have hdec : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (k : Fin 7),
              ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
                (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
                (if b6 then 64 else 0)) >>> k.val) &&& 1 == 1) =
              match k with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 := by
            decide
          have htest : ∀ (p : Fin 7 → Bool) (k : Fin 7),
              ((((∑ j : Fin 7, if p j then 2 ^ j.val else 0) >>> k.val) &&& 1) == 1) = p k := by
            intro p k
            have hsum_val : (∑ j : Fin 7, if p j then 2 ^ j.val else 0) =
                (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
                (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0) +
                (if p 6 then 64 else 0) := by
              rw [Fin.sum_univ_seven]; norm_num
            rw [hsum_val, hdec (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) k]
            fin_cases k <;> rfl
          have hmv : mask.val = ∑ j : Fin 7, if decide (B₀.Adj (idx j) (idx ⟨(j.val + 3) % 7, Nat.mod_lt _ (by omega)⟩)) then 2 ^ j.val else 0 := by
            dsimp [mask, maskVal, bitOf]; refine Finset.sum_congr rfl (fun j _ => by simp)
          rw [hmv, htest (fun j => decide (B₀.Adj (idx j) (idx ⟨(j.val + 3) % 7, Nat.mod_lt _ (by omega)⟩))) r, decide_eq_true_eq]
        have hB_iff : ∀ u v : Fin 7, B₀.Adj (idx u) (idx v) ↔ c7HasLen3 mask.val u v = true := by
          intro u v
          constructor
          · intro hBuv
            have hne : u ≠ v := fun h => B₀.loopless.irrefl (idx u) (h ▸ hBuv)
            have hnotR : ¬ R₀.Adj (idx u) (idx v) := by rw [hBeq] at hBuv; exact hBuv.2
            have hnot1 : (u.val + 1) % 7 ≠ v.val ∧ (v.val + 1) % 7 ≠ u.val := by
              have h := (hf_adj u v).not.mp hnotR; tauto
            have hnot2a : (u.val + 2) % 7 ≠ v.val := by
              intro h; have hfin : (⟨(u.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = v := Fin.ext h
              exact hlen2 u (hfin.symm ▸ hBuv)
            have hnot2b : (v.val + 2) % 7 ≠ u.val := by
              intro h; have hfin : (⟨(v.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = u := Fin.ext h
              exact hlen2 v (hfin.symm ▸ hBuv.symm)
            have hlen3 : (u.val + 3) % 7 = v.val ∨ (v.val + 3) % 7 = u.val := by
              have hu := u.isLt; have hv := v.isLt; have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h); omega
            unfold c7HasLen3
            rcases hlen3 with h | h
            · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
              left; refine ⟨h, ?_⟩
              have hfin : (⟨(u.val + 3) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = v := Fin.ext h
              have hb := (hbit u).mpr (hfin.symm ▸ hBuv)
              simpa using hb
            · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
              right; refine ⟨h, ?_⟩
              have hfin : (⟨(v.val + 3) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = u := Fin.ext h
              have hb := (hbit v).mpr (hfin.symm ▸ hBuv.symm)
              simpa using hb
          · intro h3
            unfold c7HasLen3 at h3
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3
            rcases h3 with ⟨heq, hb⟩ | ⟨heq, hb⟩
            · have hB := (hbit u).mp (by simpa using hb)
              have hfin : (⟨(u.val + 3) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = v := Fin.ext heq
              rwa [hfin] at hB
            · have hB := (hbit v).mp (by simpa using hb)
              have hfin : (⟨(v.val + 3) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = u := Fin.ext heq
              rw [hfin] at hB
              exact hB.symm
        have hdin_eq : ∀ u : Fin 7, (C.filter (B₀.Adj (idx u))).card = c7Deg3 mask.val u := by
          intro u
          have hfilt : C.filter (B₀.Adj (idx u)) =
              (Finset.univ.filter (fun v : Fin 7 => c7HasLen3 mask.val u v = true)).image idx := by
            ext w; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hwC, hB⟩; refine ⟨f.symm ⟨w, hwC⟩, ?_, by simp [idx]⟩
              exact (hB_iff u _).mp (by simpa [idx] using hB)
            · rintro ⟨v, hv, rfl⟩; exact ⟨(f v).2, (hB_iff u v).mpr hv⟩
          rw [hfilt, Finset.card_image_of_injective _ hidx_inj]
          -- Count of v with c7HasLen3 mask.val u v = true equals c7Deg3 mask.val u!
          have hcheck : ∀ (mk : Fin 128) (x : Fin 7),
              (Finset.univ.filter (fun v : Fin 7 => c7HasLen3 mk.val x v = true)).card = c7Deg3 mk.val x := by
            decide
          exact hcheck mask u
        rcases c7_len3_dichotomy_decide mask with hOptA | hOptB
        · -- Option A wins!
          refine ⟨dA, hdA_M1M2, ?_⟩
          have hsum_img : ∀ g : Fin N → ℚ, ∑ v ∈ C, g v = ∑ i : Fin 7, g (idx i) :=
            fun g => by rw [hC_img, Finset.sum_image (fun x _ y _ h => hidx_inj h)]
          rw [localCost, hdA_exp, hsum_img, hCcard]
          have hpt : ∀ u : Fin 7,
              outFactor (((K \ C).filter (G_K.Adj (idx u))).card) *
              dA.probDisjoint (insert (idx u) (C.filter (G_K.Adj (idx u)))) ≤
              ((match c7Deg3 mask.val u with | 2 => 20 | 1 => 15 | _ => 12 : ℕ) : ℚ) / 140 +
              ((2 - B₀.degree (idx u) : ℕ) : ℚ) / 5 := by
            intro u
            have hstep := mul_le_mul_of_nonneg_left (hdA_pd_le u) (outFactor_nonneg (((K \ C).filter (G_K.Adj (idx u))).card))
            refine le_trans hstep ?_
            have hdec := (deg_decomp_in_comp G_K R₀ B₀ K C hCK hGK_sub hRle hBeq hRdeg hBdeg hR_closed (idx u) (f u).2).2.1
            have hdin := hdin_eq u
            have hB2 := hBdeg (idx u)
            set din := c7Deg3 mask.val u
            set dout := ((K \ C).filter (G_K.Adj (idx u))).card
            set bdeg := B₀.degree (idx u)
            have hsum_d : din + dout = bdeg := by omega
            have hcases : (din = 0 ∧ bdeg = 0 ∧ dout = 0) ∨ (din = 0 ∧ bdeg = 1 ∧ dout = 1) ∨
                (din = 0 ∧ bdeg = 2 ∧ dout = 2) ∨ (din = 1 ∧ bdeg = 1 ∧ dout = 0) ∨
                (din = 1 ∧ bdeg = 2 ∧ dout = 1) ∨ (din = 2 ∧ bdeg = 2 ∧ dout = 0) := by omega
            rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
              (rw [h1, h2, h3]; norm_num [outFactor])
          have hsum_pt := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => hpt u)
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Nat.cast_sum, ← Nat.cast_sum] at hsum_pt
          -- Connect Finset.sum to List.sum in c7OptA3
          have htot112 : ∑ u : Fin 7, (match c7Deg3 mask.val u with | 2 => 20 | 1 => 15 | _ => 12) ≤ 112 := by
            unfold c7OptA3 at hOptA
            simp only [decide_eq_true_eq] at hOptA
            have heq_sum : (∑ u : Fin 7, (match c7Deg3 mask.val u with | 2 => 20 | 1 => 15 | _ => 12)) =
                ((List.finRange 7).map (fun v : Fin 7 => match c7Deg3 mask.val v with | 2 => 20 | 1 => 15 | _ => 12)).sum := by
              rw [Fin.sum_univ_seven]; simp [List.finRange]; omega
            omega
          have htot_q : ((∑ u : Fin 7, (match c7Deg3 mask.val u with | 2 => 20 | 1 => 15 | _ => 12) : ℕ) : ℚ) ≤ 112 := by
            exact_mod_cast htot112
          have hB_img : ∑ u : Fin 7, (2 - B₀.degree (idx u)) = ∑ v ∈ C, (2 - B₀.degree v) := by
            rw [hC_img, Finset.sum_image (fun x _ y _ h => hidx_inj h)]
          rw [hB_img] at hsum_pt
          norm_num at *; linarith
        · -- Option B wins!
          unfold c7OptB3 at hOptB
          simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, List.all_eq_true,
            Bool.or_eq_true, decide_eq_true_eq] at hOptB
          obtain ⟨u, v, hdom_uv, hcntW⟩ := hOptB
          let W : List (Fin 7) := (List.finRange 7).filter (fun w => c7Deg3 mask.val w < 2 && w != u && w != v)
          have hW_len : W.length ≤ 3 := by
            rw [← List.countP_eq_length_filter]; exact hcntW
          have hW_nodup : W.Nodup := (List.nodup_finRange 7).filter _
          let base : Finset (Fin N) := {idx u, idx v}
          have hbase_w : 0 ≤ 1 - (4 / 15 : ℚ) * (W.length : ℚ) := by
            have hq : (W.length : ℚ) ≤ 3 := by exact_mod_cast hW_len
            linarith
          let dB : SubsetDist N C :=
            ⟨(base, 1 - (4 / 15 : ℚ) * (W.length : ℚ)) :: W.map (fun w => (insert (idx w) base, (4 / 15 : ℚ))),
              by intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                 · intro x hx; simp only [base, Finset.mem_insert, Finset.mem_singleton] at hx
                   rcases hx with rfl | rfl <;> exact (f _).2
                 · rcases List.mem_map.mp hp' with ⟨w, _, rfl⟩
                   intro x hx; simp only [base, Finset.mem_insert, Finset.mem_singleton] at hx
                   rcases hx with rfl | rfl | rfl <;> exact (f _).2,
              by intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                 · exact hbase_w
                 · rcases List.mem_map.mp hp' with ⟨w, _, rfl⟩; norm_num,
              by simp only [List.map_cons, List.sum_cons]
                 have hsum_c : ∀ (xs : List (Fin 7)) (c : ℚ),
                     ((xs.map (fun w => (insert (idx w) base, c))).map Prod.snd).sum = (xs.length : ℚ) * c := by
                   intro xs c; induction xs with
                   | nil => simp
                   | cons _ ts ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
                 rw [hsum_c]; ring⟩
          refine ⟨dB, ?_, ?_⟩
          · -- HasM1M2 (outSet G_K K C) dB
            have hout_in : ∀ (x : Fin N) (hx : x ∈ outSet G_K K C),
                let a := f.symm ⟨x, hOut_sub hx⟩
                a = u ∨ a = v ∨ a ∈ W := by
              intro x hx
              let a := f.symm ⟨x, hOut_sub hx⟩
              by_cases hau : a = u; · exact Or.inl hau
              by_cases hav : a = v; · exact Or.inr (Or.inl hav)
              right; right
              refine List.mem_filter.mpr ⟨List.mem_finRange a, ?_⟩
              have hdout_pos : 1 ≤ ((K \ C).filter (G_K.Adj x)).card := by
                rcases (Finset.mem_filter.mp hx).2 with ⟨y, hy, hGxy⟩
                exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hGxy⟩⟩
              have hdec := (deg_decomp_in_comp G_K R₀ B₀ K C hCK hGK_sub hRle hBeq hRdeg hBdeg hR_closed x (hOut_sub hx)).2.1
              have hdin := hdin_eq a
              have ha_eq : idx a = x := by simp [idx, a]
              rw [ha_eq] at hdin
              have hB2 := hBdeg x
              have hlt2 : c7Deg3 mask.val a < 2 := by omega
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
              exact ⟨⟨hlt2, hau⟩, hav⟩
            have hbase_hit : ∀ a : Fin 7, a = u ∨ a = v → ∀ T : Finset (Fin N), idx a ∈ T →
                dB.probDisjoint T = 0 := by
              intro a ha T hT
              refine probDisjoint_eq_zero_of_all_hit dB T (fun p hp => ?_)
              have hin : idx a ∈ base := by rcases ha with rfl | rfl <;> simp [base]
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact Finset.not_disjoint_iff.mpr ⟨idx a, hin, hT⟩
              · rcases List.mem_map.mp hp' with ⟨w, _, rfl⟩
                exact Finset.not_disjoint_iff.mpr ⟨idx a, Finset.mem_insert_of_mem hin, hT⟩
            have hW_prob : ∀ T : Finset (Fin N), ∀ w ∈ W, idx w ∈ T →
                dB.probDisjoint T ≤ 1 - 4 / 15 := by
              intro T w hw hT
              have hle : dB.probDisjoint T + 4 / 15 ≤ 1 := by
                rw [← dB.sum_one]; unfold SubsetDist.probDisjoint
                simp only [dB, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
                have hgo : ∀ (xs : List (Fin 7)), w ∈ xs →
                    (xs.map (fun z => if Disjoint (insert (idx z) base) T then (4 / 15 : ℚ) else 0)).sum + 4 / 15 ≤
                    (xs.map (fun _ => (4 / 15 : ℚ))).sum := by
                  intro xs hxs; induction xs with
                  | nil => simp at hxs
                  | cons z zs ih =>
                    simp only [List.map_cons, List.sum_cons]
                    rcases List.mem_cons.mp hxs with rfl | hzs
                    · have hnd : ¬ Disjoint (insert (idx w) base) T :=
                        Finset.not_disjoint_iff.mpr ⟨idx w, Finset.mem_insert_self _ _, hT⟩
                      have hrest : (zs.map (fun y => if Disjoint (insert (idx y) base) T then (4 / 15 : ℚ) else 0)).sum ≤
                          (zs.map (fun _ => (4 / 15 : ℚ))).sum := by
                        clear ih hnd hxs; induction zs with
                        | nil => simp
                        | cons y ys ihy =>
                          simp only [List.map_cons, List.sum_cons]
                          refine add_le_add ?_ ihy
                          split_ifs <;> norm_num
                      simp only [hnd, ↓reduceIte, zero_add]; linarith
                    · have hih := ih hzs
                      have h1 : (if Disjoint (insert (idx z) base) T then (4 / 15 : ℚ) else 0) ≤ 4 / 15 := by split_ifs <;> norm_num
                      linarith
                have h1 := hgo W hw
                have h0 : (if Disjoint base T then 1 - 4 / 15 * (W.length : ℚ) else 0) ≤ 1 - 4 / 15 * (W.length : ℚ) := by
                  split_ifs; exact le_rfl; exact hbase_w
                linarith
              linarith
            have hW_prob2 : ∀ T : Finset (Fin N), ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → idx w₁ ∈ T → idx w₂ ∈ T →
                dB.probDisjoint T ≤ 1 - 8 / 15 := by
              intro T w₁ hw₁ w₂ hw₂ hne12 hT1 hT2
              have hle : dB.probDisjoint T + 8 / 15 ≤ 1 := by
                rw [← dB.sum_one]; unfold SubsetDist.probDisjoint
                simp only [dB, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
                have hgo1 : ∀ (xs : List (Fin 7)) (w : Fin 7), w ∈ xs → idx w ∈ T →
                    (xs.map (fun z => if Disjoint (insert (idx z) base) T then (4 / 15 : ℚ) else 0)).sum + 4 / 15 ≤
                    (xs.map (fun _ => (4 / 15 : ℚ))).sum := by
                  intro xs w hxs hTw; induction xs with
                  | nil => simp at hxs
                  | cons z zs ih =>
                    simp only [List.map_cons, List.sum_cons]
                    rcases List.mem_cons.mp hxs with rfl | hzs
                    · have hnd : ¬ Disjoint (insert (idx w) base) T :=
                        Finset.not_disjoint_iff.mpr ⟨idx w, Finset.mem_insert_self _ _, hTw⟩
                      have hrest : (zs.map (fun y => if Disjoint (insert (idx y) base) T then (4 / 15 : ℚ) else 0)).sum ≤
                          (zs.map (fun _ => (4 / 15 : ℚ))).sum := by
                        clear ih hnd hxs; induction zs with
                        | nil => simp
                        | cons y ys ihy =>
                          simp only [List.map_cons, List.sum_cons]
                          refine add_le_add ?_ ihy
                          split_ifs <;> norm_num
                      simp only [hnd, ↓reduceIte, zero_add]; linarith
                    · have hih := ih hzs
                      have h1 : (if Disjoint (insert (idx z) base) T then (4 / 15 : ℚ) else 0) ≤ 4 / 15 := by split_ifs <;> norm_num
                      linarith
                have hgo2 : ∀ (xs : List (Fin 7)), w₁ ∈ xs → w₂ ∈ xs →
                    (xs.map (fun z => if Disjoint (insert (idx z) base) T then (4 / 15 : ℚ) else 0)).sum + 8 / 15 ≤
                    (xs.map (fun _ => (4 / 15 : ℚ))).sum := by
                  intro xs h1 h2; induction xs with
                  | nil => simp at h1
                  | cons z zs ih =>
                    simp only [List.map_cons, List.sum_cons]
                    rcases List.mem_cons.mp h1 with rfl | h1'
                    · rcases List.mem_cons.mp h2 with hz2 | h2'
                      · exact absurd hz2.symm hne12
                      · have hnd : ¬ Disjoint (insert (idx w₁) base) T :=
                          Finset.not_disjoint_iff.mpr ⟨idx w₁, Finset.mem_insert_self _ _, hT1⟩
                        have hr := hgo1 zs w₂ h2' hT2
                        simp only [hnd, ↓reduceIte, zero_add]; linarith
                    · rcases List.mem_cons.mp h2 with rfl | h2'
                      · have hnd : ¬ Disjoint (insert (idx w₂) base) T :=
                          Finset.not_disjoint_iff.mpr ⟨idx w₂, Finset.mem_insert_self _ _, hT2⟩
                        have hr := hgo1 zs w₁ h1' hT1
                        simp only [hnd, ↓reduceIte, zero_add]; linarith
                      · have hih := ih h1' h2'
                        have hz1 : (if Disjoint (insert (idx z) base) T then (4 / 15 : ℚ) else 0) ≤ 4 / 15 := by split_ifs <;> norm_num
                        linarith
                have h2 := hgo2 W hw₁ hw₂
                have h0 : (if Disjoint base T then 1 - 4 / 15 * (W.length : ℚ) else 0) ≤ 1 - 4 / 15 * (W.length : ℚ) := by
                  split_ifs; exact le_rfl; exact hbase_w
                linarith
              linarith
            refine ⟨fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ hne => ?_⟩
            · let a := f.symm ⟨x, hOut_sub hx⟩
              have ha_eq : idx a = x := by simp [idx, a]
              rcases hout_in x hx with h | h | h
              · rw [hbase_hit a (Or.inl h) {x} (by rw [ha_eq]; simp)]; norm_num
              · rw [hbase_hit a (Or.inr h) {x} (by rw [ha_eq]; simp)]; norm_num
              · exact le_trans (hW_prob {x} a h (by rw [ha_eq]; simp)) (by norm_num)
            · let a₁ := f.symm ⟨x₁, hOut_sub hx₁⟩
              let a₂ := f.symm ⟨x₂, hOut_sub hx₂⟩
              have h1_eq : idx a₁ = x₁ := by simp [idx, a₁]
              have h2_eq : idx a₂ = x₂ := by simp [idx, a₂]
              have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [← h1_eq, ← h2_eq, h])
              rcases hout_in x₁ hx₁ with h1 | h1 | h1
              · rw [hbase_hit a₁ (Or.inl h1) {x₁, x₂} (by rw [h1_eq]; simp)]; norm_num
              · rw [hbase_hit a₁ (Or.inr h1) {x₁, x₂} (by rw [h1_eq]; simp)]; norm_num
              · rcases hout_in x₂ hx₂ with h2 | h2 | h2
                · rw [hbase_hit a₂ (Or.inl h2) {x₁, x₂} (by rw [h2_eq]; simp)]; norm_num
                · rw [hbase_hit a₂ (Or.inr h2) {x₁, x₂} (by rw [h2_eq]; simp)]; norm_num
                · exact le_trans (hW_prob2 {x₁, x₂} a₁ h1 a₂ h2 ha_ne (by rw [h1_eq]; simp) (by rw [h2_eq]; simp)) (by norm_num)
          · -- Local cost check for Option B: E[|S|] ≤ 14/5 and Pr[undom] = 0!
            have hdom0 : ∀ x ∈ C, dB.probDisjoint (insert x (C.filter (G_K.Adj x))) = 0 := by
              intro x hx
              let w := f.symm ⟨x, hx⟩
              have hw_eq : idx w = x := by simp [idx, w]
              have hc7_dom : ∀ z : Fin 7, c7Adj3 mask.val z w = true →
                  idx z ∈ insert x (C.filter (G_K.Adj x)) := by
                intro z hz
                unfold c7Adj3 at hz
                simp only [Bool.or_eq_true, beq_iff_eq] at hz
                rcases hz with ((hz1 | hz2) | hz3) | hz4
                · rw [hz1, hw_eq]; exact Finset.mem_insert_self _ _
                · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(f z).2, ?_⟩)
                  rw [← hw_eq]; exact hRle ((hf_adj w z).mpr (Or.inr hz2))
                · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(f z).2, ?_⟩)
                  rw [← hw_eq]; exact hRle ((hf_adj w z).mpr (Or.inl hz3))
                · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(f z).2, ?_⟩)
                  rw [← hw_eq]; have hB := (hB_iff z w).mpr hz4; rw [hBeq] at hB; exact hB.1.symm
              have hbase_dom : ¬ Disjoint base (insert x (C.filter (G_K.Adj x))) := by
                rcases hdom_uv w trivial with hu_w | hv_w
                · exact Finset.not_disjoint_iff.mpr ⟨idx u, by simp [base], hc7_dom u hu_w⟩
                · exact Finset.not_disjoint_iff.mpr ⟨idx v, by simp [base], hc7_dom v hv_w⟩
              refine probDisjoint_eq_zero_of_all_hit dB _ (fun p hp => ?_)
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hbase_dom
              · rcases List.mem_map.mp hp' with ⟨z, _, rfl⟩
                intro hdisj; exact hbase_dom (Disjoint.mono_left (Finset.subset_insert _ _) hdisj)
            have hexp_le : dB.expCard ≤ 14 / 5 := by
              unfold SubsetDist.expCard
              simp only [dB, List.map_cons, List.sum_cons]
              have hbase_card : (base.card : ℚ) ≤ 2 := by
                have : base.card ≤ 2 := Finset.card_le_two
                exact_mod_cast this
              have hrest_le : ((W.map (fun w => (insert (idx w) base, (4 / 15 : ℚ)))).map
                  (fun p => (p.1.card : ℚ) * p.2)).sum ≤ (W.length : ℚ) * (3 * (4 / 15 : ℚ)) := by
                have hgo : ∀ (xs : List (Fin 7)),
                    ((xs.map (fun w => (insert (idx w) base, (4 / 15 : ℚ)))).map
                      (fun p => (p.1.card : ℚ) * p.2)).sum ≤ (xs.length : ℚ) * (3 * (4 / 15 : ℚ)) := by
                  intro xs; induction xs with
                  | nil => simp
                  | cons w ws ih =>
                    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
                    have hc3 : ((insert (idx w) base).card : ℚ) ≤ 3 := by
                      have h2 : base.card ≤ 2 := Finset.card_le_two
                      have h3 : (insert (idx w) base).card ≤ base.card + 1 := Finset.card_insert_le _ _
                      have : (insert (idx w) base).card ≤ 3 := by omega
                      exact_mod_cast this
                    linarith
                exact hgo W
              have hW_q : (W.length : ℚ) ≤ 3 := by exact_mod_cast hW_len
              have h1 : (base.card : ℚ) * (1 - 4 / 15 * (W.length : ℚ)) ≤ 2 * (1 - 4 / 15 * (W.length : ℚ)) :=
                mul_le_mul_of_nonneg_right hbase_card hbase_w
              linarith
            rw [localCost, Finset.sum_eq_zero (fun v hv => by rw [hdom0 v hv, mul_zero]), add_zero, hCcard]
            have hnn : (0 : ℚ) ≤ ((∑ v ∈ C, (4 - G_K.degree v) : ℕ) : ℚ) := Nat.cast_nonneg _
            norm_num at *; linarith
    · -- General cycle C_m (m ≥ 3, m ≠ 4, m ≠ 7): mix rotations of {i % 3 = 0} with full C!
      let k : ℕ := (m + 2) / 3
      have hk_le : 5 * k ≤ 2 * m := by dsimp [k]; omega
      have hk_lt : k < m := by dsimp [k]; omega
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
      have hmk_pos : (0 : ℚ) < ((m : ℚ) - (k : ℚ)) := by
        have : (k : ℚ) < (m : ℚ) := by exact_mod_cast hk_lt
        linarith
      let α : ℚ := (2 * (m : ℚ) - 5 * (k : ℚ)) / (5 * ((m : ℚ) - (k : ℚ)))
      have hα_nonneg : 0 ≤ α := by
        have : 5 * (k : ℚ) ≤ 2 * (m : ℚ) := by exact_mod_cast hk_le
        exact div_nonneg (by linarith) (by linarith)
      have h1mα : 1 - α = (3 * (m : ℚ)) / (5 * ((m : ℚ) - (k : ℚ))) := by
        dsimp [α]; field_simp [ne_of_gt hmk_pos]; ring
      have h1mα_nonneg : 0 ≤ 1 - α := by rw [h1mα]; positivity
      let Trot : Fin m → Finset (Fin m) := fun r =>
        Finset.univ.filter (fun i : Fin m => ((i.val + m - r.val) % m) % 3 = 0)
      have hTrot_card : ∀ r : Fin m, (Trot r).card = k := by
        intro r
        -- Bijection x ↦ (x + r) % m from {x : x % 3 = 0} to Trot r
        let A0 : Finset (Fin m) := Finset.univ.filter (fun x : Fin m => x.val % 3 = 0)
        have hA0_card : A0.card = k := by
          have him : A0.image (fun x : Fin m => x.val / 3) = Finset.range k := by
            ext t; simp only [Finset.mem_image, A0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            constructor
            · rintro ⟨x, hx0, rfl⟩; dsimp [k]; omega
            · intro ht; refine ⟨⟨3 * t, by dsimp [k] at ht; omega⟩, by dsimp; omega, by dsimp; omega⟩
          have hinj : Set.InjOn (fun x : Fin m => x.val / 3) (A0 : Set (Fin m)) := by
            intro x hx y hy hxy
            simp only [Finset.mem_coe, A0, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            dsimp only at hxy
            exact Fin.ext (by omega)
          rw [← Finset.card_image_of_injOn hinj, him, Finset.card_range]
        let rot : Fin m → Fin m := fun x => ⟨(x.val + r.val) % m, Nat.mod_lt _ (by omega)⟩
        have hrot_inj : Function.Injective rot := by
          intro x y hxy; have h := congrArg Fin.val hxy; dsimp [rot] at h
          apply Fin.ext
          have hx := x.isLt; have hy := y.isLt; have hr := r.isLt
          by_cases h1 : x.val + r.val < m <;> by_cases h2 : y.val + r.val < m
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
        have him : A0.image rot = Trot r := by
          ext i; simp only [Finset.mem_image, A0, Trot, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx0, rfl⟩
            have hmod : (((x.val + r.val) % m + m - r.val) % m) = x.val := by
              have hx := x.isLt; have hr := r.isLt
              by_cases h1 : x.val + r.val < m
              · rw [Nat.mod_eq_of_lt h1]; have : x.val + r.val + m - r.val = x.val + m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
              · have hin : (x.val + r.val) % m = x.val + r.val - m := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hin]
                have : x.val + r.val - m + m - r.val = x.val := by omega
                rw [this, Nat.mod_eq_of_lt hx]
            dsimp [rot]; rw [hmod]; exact hx0
          · intro hi
            let x : Fin m := ⟨(i.val + m - r.val) % m, Nat.mod_lt _ (by omega)⟩
            refine ⟨x, hi, Fin.ext ?_⟩
            dsimp [rot, x]
            have hi' := i.isLt; have hr := r.isLt
            by_cases h1 : i.val < r.val
            · have hin : (i.val + m - r.val) % m = i.val + m - r.val := Nat.mod_eq_of_lt (by omega)
              rw [hin]
              have : i.val + m - r.val + r.val = i.val + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi']
            · have hin : (i.val + m - r.val) % m = i.val - r.val := by
                have e : i.val + m - r.val = (i.val - r.val) + m := by omega
                rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hin]
              have h2 : i.val - r.val + r.val = i.val := by omega
              rw [h2, Nat.mod_eq_of_lt hi']
        rw [← him, Finset.card_image_of_injective _ hrot_inj, hA0_card]
      have hcount_notmem : ∀ i : Fin m,
          (List.finRange m).countP (fun r => decide (i ∉ Trot r)) = m - k := by
        intro i
        have hcnt_eq : (List.finRange m).countP (fun r => decide (i ∉ Trot r)) =
            (Finset.univ.filter (fun r : Fin m => i ∉ Trot r)).card := by
          rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
          congr 1; ext r; simp
        rw [hcnt_eq]
        -- Bijection r ↦ (i + m - r) % m maps {r : i ∈ Trot r} to {x : x % 3 = 0} (size k)
        let f_inv : Fin m → Fin m := fun r => ⟨(i.val + m - r.val) % m, Nat.mod_lt _ (by omega)⟩
        have hfinv_inj : Function.Injective f_inv := by
          intro r₁ r₂ h; have hv := congrArg Fin.val h; dsimp [f_inv] at hv
          have hi := i.isLt; have h1 := r₁.isLt; have h2 := r₂.isLt
          apply Fin.ext
          by_cases c1 : i.val < r₁.val <;> by_cases c2 : i.val < r₂.val
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          · have e2 : i.val + m - r₂.val = (i.val - r₂.val) + m := by omega
            rw [Nat.mod_eq_of_lt (by omega), e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · have e1 : i.val + m - r₁.val = (i.val - r₁.val) + m := by omega
            rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          · have e1 : i.val + m - r₁.val = (i.val - r₁.val) + m := by omega
            have e2 : i.val + m - r₂.val = (i.val - r₂.val) + m := by omega
            rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        have him : (Finset.univ.filter (fun r : Fin m => i ∈ Trot r)).image f_inv =
            Finset.univ.filter (fun x : Fin m => x.val % 3 = 0) := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Trot]
          constructor
          · rintro ⟨r, hr, rfl⟩; exact hr
          · intro hx
            let r : Fin m := ⟨(i.val + m - x.val) % m, Nat.mod_lt _ (by omega)⟩
            have hr_eq : f_inv r = x := by
              apply Fin.ext; dsimp [f_inv, r]
              have hi := i.isLt; have hx' := x.isLt
              by_cases c : i.val < x.val
              · have hin : (i.val + m - x.val) % m = i.val + m - x.val := Nat.mod_eq_of_lt (by omega)
                rw [hin]
                have e : i.val + m - (i.val + m - x.val) = x.val := by omega
                rw [e, Nat.mod_eq_of_lt hx']
              · have hin : (i.val + m - x.val) % m = i.val - x.val := by
                  have e1 : i.val + m - x.val = (i.val - x.val) + m := by omega
                  rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hin]
                have e2 : i.val + m - (i.val - x.val) = x.val + m := by omega
                rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt hx']
            refine ⟨r, ?_, hr_eq⟩
            have hv : (i.val + m - r.val) % m = x.val := congrArg Fin.val hr_eq
            rw [hv]; exact hx
        have hmem_card : (Finset.univ.filter (fun r : Fin m => i ∈ Trot r)).card = k := by
          rw [← Finset.card_image_of_injective _ hfinv_inj, him]
          -- Reuse hTrot_card 0
          have h0 : Finset.univ.filter (fun x : Fin m => x.val % 3 = 0) = Trot ⟨0, by omega⟩ := by
            ext x; simp only [Trot, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
              Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
          rw [h0, hTrot_card ⟨0, by omega⟩]
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (p := fun r => i ∈ Trot r)
        simp only [Finset.card_univ, Fintype.card_fin] at htot; omega
      let d : SubsetDist N C :=
        ⟨(C, α) :: (List.finRange m).map (fun r => ((Trot r).image idx, (1 - α) / (m : ℚ))),
          by intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
             · exact Finset.Subset.refl _
             · rcases List.mem_map.mp hp' with ⟨r, _, rfl⟩
               intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (f j).2,
          by intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
             · exact hα_nonneg
             · rcases List.mem_map.mp hp' with ⟨r, _, rfl⟩; exact div_nonneg h1mα_nonneg (le_of_lt hm_pos),
          by simp only [List.map_cons, List.sum_cons]
             have hsum_c : ∀ (xs : List (Fin m)) (c : ℚ),
                 ((xs.map (fun r => ((Trot r).image idx, c))).map Prod.snd).sum = (xs.length : ℚ) * c := by
               intro xs c; induction xs with
               | nil => simp
               | cons _ ts ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
             rw [hsum_c, List.length_finRange]; field_simp [ne_of_gt hm_pos]; ring⟩
      refine ⟨d, ?_, ?_⟩
      · -- Every vertex u ∈ C has Pr[u ∉ S] = 3/5!
        refine hasM1M2_of_le_three_fifths d hOut_sub (fun u hu => ?_)
        let i := f.symm ⟨u, hu⟩
        have hi_eq : idx i = u := by simp [idx, i]
        unfold SubsetDist.probDisjoint
        simp only [d, List.map_cons, List.sum_cons]
        have hndC : ¬ Disjoint C {u} := Finset.not_disjoint_iff.mpr ⟨u, hu, Finset.mem_singleton_self _⟩
        simp only [hndC, ↓reduceIte, zero_add]
        have hgo : ∀ (xs : List (Fin m)) (c : ℚ),
            ((xs.map (fun r => ((Trot r).image idx, c))).map (fun p => if Disjoint p.1 {u} then p.2 else 0)).sum =
            ((xs.countP (fun r => decide (i ∉ Trot r)) : ℕ) : ℚ) * c := by
          intro xs c; induction xs with
          | nil => simp
          | cons r rs ih =>
            simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]
            have hiff : Disjoint ((Trot r).image idx) {u} ↔ i ∉ Trot r := by
              simp only [Finset.disjoint_singleton_right, Finset.mem_image, not_exists, not_and]
              exact ⟨fun h hi => h i hi hi_eq, fun h j hj heq => h (hidx_inj (heq.trans hi_eq.symm) ▸ hj)⟩
            simp only [hiff]; split_ifs <;> push_cast <;> linarith
        rw [hgo (List.finRange m) ((1 - α) / (m : ℚ)), hcount_notmem i, h1mα]
        have hmk_cast : ((m - k : ℕ) : ℚ) = (m : ℚ) - (k : ℚ) := by
          rw [Nat.cast_sub (le_of_lt hk_lt)]
        rw [hmk_cast]
        have hne_m : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
        have hne_mk : (m : ℚ) - (k : ℚ) ≠ 0 := ne_of_gt hmk_pos
        field_simp [hne_m, hne_mk]; ring_nf; exact le_rfl
      · -- Every outcome dominates C_m, and E[|S|] = 2m / 5!
        have hdom0 : ∀ v ∈ C, d.probDisjoint (insert v (C.filter (G_K.Adj v))) = 0 := by
          intro v hv
          let i := f.symm ⟨v, hv⟩
          have hi_eq : idx i = v := by simp [idx, i]
          refine probDisjoint_eq_zero_of_all_hit d _ (fun p hp => ?_)
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Finset.not_disjoint_iff.mpr ⟨v, hv, Finset.mem_insert_self _ _⟩
          · rcases List.mem_map.mp hp' with ⟨r, _, rfl⟩
            let x := (i.val + m - r.val) % m
            have hx_lt : x < m := Nat.mod_lt _ (by omega)
            have hrem : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
            rcases hrem with h0 | h1 | h2
            · exact Finset.not_disjoint_iff.mpr ⟨v, hi_eq ▸ Finset.mem_image_of_mem idx
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩), Finset.mem_insert_self _ _⟩
            · -- Take predecessor j = (i + m - 1) % m
              let j : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
              have hj_adj : (j.val + 1) % m = i.val := by
                dsimp [j]; have hi' := i.isLt
                by_cases h0i : i.val = 0
                · rw [h0i, zero_add]
                  have hin : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
                  rw [hin, show m - 1 + 1 = m by omega, Nat.mod_self]
                · have hin : (i.val + m - 1) % m = i.val - 1 := by
                    have : i.val + m - 1 = (i.val - 1) + m := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hin]
                  have e : i.val - 1 + 1 = i.val := by omega
                  rw [e, Nat.mod_eq_of_lt hi']
              have hj_in : j ∈ Trot r := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                -- Show (j.val + m - r.val) % m = x - 1
                have heq : (j.val + m - r.val) % m = x - 1 := by
                  have hx_pos : 1 ≤ x := by omega
                  have h1' : (j.val + m - r.val + 1) % m = x := by
                    have hsum : (j.val + 1 + m - r.val) % m = ((j.val + 1) % m + m - r.val) % m := by
                      have hj' := j.isLt; have hr := r.isLt
                      by_cases c : j.val + 1 < m
                      · rw [Nat.mod_eq_of_lt c]
                      · have hj_last : j.val + 1 = m := by omega
                        rw [hj_last, Nat.mod_self, zero_add]
                        have e : m + m - r.val = (m - r.val) + m := by omega
                        rw [e, Nat.add_mod_right]
                    have e0 : j.val + m - r.val + 1 = j.val + 1 + m - r.val := by omega
                    rw [e0, hsum, hj_adj]
                  have hlt : (j.val + m - r.val) % m < m := Nat.mod_lt _ (by omega)
                  have hstep : (((j.val + m - r.val) % m) + 1) % m = x := by
                    rw [← h1']; exact Nat.mod_add_mod _ _ _ |>.symm ▸ by simp [Nat.add_mod]
                  by_cases c : (j.val + m - r.val) % m + 1 < m
                  · rw [Nat.mod_eq_of_lt c] at hstep; omega
                  · have : (j.val + m - r.val) % m + 1 = m := by omega
                    rw [this, Nat.mod_self] at hstep; omega
                rw [heq]; omega
              exact Finset.not_disjoint_iff.mpr ⟨idx j, Finset.mem_image_of_mem idx hj_in,
                Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(f j).2, by rw [← hi_eq]; exact hRle ((hf_adj i j).mpr (Or.inr hj_adj))⟩)⟩
            · -- Take successor j = (i + 1) % m
              let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
              have hj_adj : (i.val + 1) % m = j.val := rfl
              have hj_in : j ∈ Trot r := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hstep : (j.val + m - r.val) % m = (x + 1) % m := by
                  have h1' : (j.val + m - r.val) % m = (i.val + 1 + m - r.val) % m := by
                    dsimp [j]; have hi' := i.isLt; have hr := r.isLt
                    by_cases c : i.val + 1 < m
                    · rw [Nat.mod_eq_of_lt c]
                    · have hi_last : i.val + 1 = m := by omega
                      rw [hi_last, Nat.mod_self, zero_add]
                      have e : m + m - r.val = (m - r.val) + m := by omega
                      rw [e, Nat.add_mod_right]
                  have e0 : i.val + 1 + m - r.val = (i.val + m - r.val) + 1 := by omega
                  rw [h1', e0]; dsimp [x]; simp [Nat.add_mod]
                rw [hstep]
                by_cases c : x + 1 < m
                · rw [Nat.mod_eq_of_lt c]; omega
                · have : x + 1 = m := by omega
                  rw [this, Nat.mod_self]
              exact Finset.not_disjoint_iff.mpr ⟨idx j, Finset.mem_image_of_mem idx hj_in,
                Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(f j).2, by rw [← hi_eq]; exact hRle ((hf_adj i j).mpr (Or.inl hj_adj))⟩)⟩
        have hexp : d.expCard = (2 * (m : ℚ)) / 5 := by
          unfold SubsetDist.expCard
          simp only [d, List.map_cons, List.sum_cons, hCcard]
          have hgo : ∀ (xs : List (Fin m)) (c : ℚ),
              ((xs.map (fun r => ((Trot r).image idx, c))).map (fun p => (p.1.card : ℚ) * p.2)).sum =
              (xs.length : ℚ) * ((k : ℚ) * c) := by
            intro xs c; induction xs with
            | nil => simp
            | cons r rs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
                Finset.card_image_of_injective _ hidx_inj, hTrot_card r, ih]
              ring
          rw [hgo (List.finRange m) ((1 - α) / (m : ℚ)), List.length_finRange]
          dsimp [α]
          have hne_m : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
          have hne_mk : (m : ℚ) - (k : ℚ) ≠ 0 := ne_of_gt hmk_pos
          field_simp [hne_m, hne_mk]; ring
        rw [localCost, hexp, Finset.sum_eq_zero (fun v hv => by rw [hdom0 v hv, mul_zero]), add_zero, hCcard]
        have hnn : (0 : ℚ) ≤ ((∑ v ∈ C, (4 - G_K.degree v) : ℕ) : ℚ) := Nat.cast_nonneg _
        linarith

/-! ### Part 5: Main Theorem — 2-Factor `2/5` Domination Theorem for `D = 4` -/

/-- Helper with opaque `G_K` to avoid `DecidableRel` unfolding during `isDefEq`. -/
private theorem two_factor_domination_D4_aux {N : ℕ} (G G_K : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hGK_iff : ∀ u v, G_K.Adj u v ↔ u ∈ K ∧ v ∈ K ∧ G.Adj u v)
    (hdeg : ∀ v ∈ K, degIn G K v ≤ 4) :
    5 * domNumOn G K ≤ 2 * K.card + ∑ v ∈ K, (4 - degIn G K v) := by
  have hGK_sub : ∀ u v, G_K.Adj u v → u ∈ K ∧ v ∈ K := fun u v h =>
    ⟨((hGK_iff u v).mp h).1, ((hGK_iff u v).mp h).2.1⟩
  have hGK_deg_in : ∀ v ∈ K, G_K.degree v = degIn G K v := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold degIn
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, hGK_iff]
    exact ⟨fun ⟨_, hw, h⟩ => ⟨hw, h⟩, fun ⟨hw, h⟩ => ⟨hv, hw, h⟩⟩
  have hGK_deg_le4 : ∀ v : Fin N, G_K.degree v ≤ 4 := by
    intro v; by_cases hv : v ∈ K
    · rw [hGK_deg_in v hv]; exact hdeg v hv
    · have h0 : G_K.degree v = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw; exact hv ((hGK_iff v w).mp hw).1
      omega
  -- Decompose G_K = R₀ ⊔ B₀ with Δ(R₀) ≤ 2 and Δ(B₀) ≤ 2 via hasABColoring_even_even
  obtain ⟨R₀, hRle, hRdeg0, hBdeg0⟩ := hasABColoring_even_even G_K 1 1 (by simpa using hGK_deg_le4)
  have hRdeg : ∀ u : Fin N, R₀.degree u ≤ 2 := fun u => by convert hRdeg0 u
  generalize hBeq : G_K \ R₀ = B₀
  have hBdeg : ∀ u : Fin N, B₀.degree u ≤ 2 := fun u => by subst hBeq; convert hBdeg0 u
  have hR_inK : ∀ u v, R₀.Adj u v → u ∈ K ∧ v ∈ K := fun u v h => hGK_sub u v (hRle h)
  -- Connected components of R₀ contained in K
  let compSet : R₀.ConnectedComponent → Finset (Fin N) :=
    fun c => Finset.univ.filter (fun v => R₀.connectedComponentMk v = c)
  have hcomp_inK : ∀ c : R₀.ConnectedComponent, (∃ v ∈ K, R₀.connectedComponentMk v = c) → compSet c ⊆ K := by
    intro c ⟨v, hvK, hvc⟩ u hu
    have huc : R₀.connectedComponentMk u = c := (Finset.mem_filter.mp hu).2
    have hreach : R₀.Reachable v u := SimpleGraph.ConnectedComponent.exact (hvc.trans huc.symm)
    obtain ⟨p⟩ := hreach
    clear hvc huc hu
    induction p with
    | nil => exact hvK
    | @cons x y z hxy _ ih => exact ih (hR_inK x y hxy).2
  have hcomp_closed : ∀ c : R₀.ConnectedComponent, ∀ u ∈ compSet c, ∀ w ∉ compSet c, ¬ R₀.Adj u w := by
    intro c u hu w hw hadj
    apply hw; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj.symm)).trans (Finset.mem_filter.mp hu).2
  -- For each component c with vertex in K, construct its componentwise distribution
  have hex_dist : ∀ c : R₀.ConnectedComponent, (∃ v ∈ K, R₀.connectedComponentMk v = c) →
      ∃ d : SubsetDist N (compSet c),
        HasM1M2 (outSet G_K K (compSet c)) d ∧
        localCost G_K K (compSet c) d ≤
          (2 * ((compSet c).card : ℚ) + ((∑ v ∈ compSet c, (4 - G_K.degree v) : ℕ) : ℚ)) / 5 := by
    intro c hc
    have hsubK := hcomp_inK c hc
    have hclosed := hcomp_closed c
    have hsupp_eq : ∀ x : Fin N, x ∈ c.supp ↔ x ∈ compSet c := by
      intro x; simp [compSet, SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hncard_eq : c.supp.ncard = (compSet c).card := by
      have hset : c.supp = (compSet c : Set (Fin N)) := Set.ext hsupp_eq
      rw [hset, Set.ncard_coe_finset]
    let hsupp_equiv : c.supp ≃ {x // x ∈ compSet c} :=
      Equiv.subtypeEquivRight hsupp_eq
    rcases deg_le_two_comp_path_or_cycle R₀ hRdeg c with hpath | hcyc
    · obtain ⟨f, hf⟩ := hpath
      have hm1 : 1 ≤ c.supp.ncard := by
        obtain ⟨v, _, hvc⟩ := hc
        rw [hncard_eq]; exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩⟩
      exact exists_comp_dist_path G_K R₀ B₀ K (compSet c) hsubK hGK_sub hRle hBeq.symm hRdeg hBdeg hclosed
        c.supp.ncard hm1 (f.trans hsupp_equiv) (fun i j => by simpa [Equiv.trans_apply, hsupp_equiv] using hf i j)
    · rcases hcyc with ⟨hm3, ⟨f, hf⟩⟩
      exact exists_comp_dist_cycle G_K R₀ B₀ K (compSet c) hsubK hGK_sub hRle hBeq.symm hRdeg hBdeg hclosed
        c.supp.ncard hm3 (f.trans hsupp_equiv) (fun i j => by simpa [Equiv.trans_apply, hsupp_equiv] using hf i j)
  -- Build the list L over all components intersecting K
  let compsFinset : Finset R₀.ConnectedComponent :=
    Finset.univ.filter (fun c => ∃ v ∈ K, R₀.connectedComponentMk v = c)
  let compsList : List R₀.ConnectedComponent := compsFinset.toList
  have hcomps_nodup : compsList.Nodup := Finset.nodup_toList compsFinset
  have hcomps_mem : ∀ c, c ∈ compsList ↔ ∃ v ∈ K, R₀.connectedComponentMk v = c := by
    intro c; simp [compsList, compsFinset]
  let mkEntry : R₀.ConnectedComponent → Σ C : Finset (Fin N), SubsetDist N C := fun c =>
    if h : ∃ v ∈ K, R₀.connectedComponentMk v = c then
      ⟨compSet c, Classical.choose (hex_dist c h)⟩
    else
      ⟨∅, ⟨[(∅, 1)], by simp, by simp, by simp⟩⟩
  let L : List (Σ C : Finset (Fin N), SubsetDist N C) := compsList.map mkEntry
  have hpw : L.Pairwise (fun x y => Disjoint x.1 y.1) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {c₁ c₂} h1 h2 hne => ?_) hcomps_nodup
    have hc1 := (hcomps_mem c₁).mp h1
    have hc2 := (hcomps_mem c₂).mp h2
    simp only [mkEntry, hc1, hc2, ↓reduceDIte]
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hfold : L.foldr (fun x acc => x.1 ∪ acc) ∅ = K := by
    ext v
    have hmem_fold : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C)),
        v ∈ R.foldr (fun x acc => x.1 ∪ acc) ∅ ↔ ∃ x ∈ R, v ∈ x.1 := by
      intro R; induction R with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]
    rw [hmem_fold L]
    constructor
    · rintro ⟨x, hxL, hvx⟩
      rcases List.mem_map.mp hxL with ⟨c, hc, rfl⟩
      have hc' := (hcomps_mem c).mp hc
      simp only [mkEntry, hc', ↓reduceDIte] at hvx
      exact hcomp_inK c hc' hvx
    · intro hvK
      let c := R₀.connectedComponentMk v
      have hc' : ∃ u ∈ K, R₀.connectedComponentMk u = c := ⟨v, hvK, rfl⟩
      refine ⟨mkEntry c, List.mem_map_of_mem ((hcomps_mem c).mpr hc'), ?_⟩
      simp only [mkEntry, hc', ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hM : ∀ x ∈ L, HasM1M2 (outSet G_K K x.1) x.2 := by
    intro x hxL; rcases List.mem_map.mp hxL with ⟨c, hc, rfl⟩
    have hc' := (hcomps_mem c).mp hc
    dsimp only [mkEntry]
    rw [dif_pos hc']
    exact (Classical.choose_spec (hex_dist c hc')).1
  have hloc_le : ∀ x ∈ L, localCost G_K K x.1 x.2 ≤
      (2 * (x.1.card : ℚ) + ((∑ v ∈ x.1, (4 - G_K.degree v) : ℕ) : ℚ)) / 5 := by
    intro x hxL; rcases List.mem_map.mp hxL with ⟨c, hc, rfl⟩
    have hc' := (hcomps_mem c).mp hc
    dsimp only [mkEntry]
    rw [dif_pos hc']
    exact (Classical.choose_spec (hex_dist c hc')).2
  have hmain := domNumOn_le_sum_localCost G G_K K hGK_iff L hpw hfold hM
  -- Sum the local bounds across L
  have hsum_L : (L.map (fun x => localCost G_K K x.1 x.2)).sum ≤
      (2 * (K.card : ℚ) + ((∑ v ∈ K, (4 - G_K.degree v) : ℕ) : ℚ)) / 5 := by
    have hgo : ∀ (R : List (Σ C : Finset (Fin N), SubsetDist N C)),
        R.Pairwise (fun x y => Disjoint x.1 y.1) →
        (∀ x ∈ R, localCost G_K K x.1 x.2 ≤
          (2 * (x.1.card : ℚ) + ((∑ v ∈ x.1, (4 - G_K.degree v) : ℕ) : ℚ)) / 5) →
        (R.map (fun x => localCost G_K K x.1 x.2)).sum ≤
          (2 * ((R.foldr (fun (x : Σ C : Finset (Fin N), SubsetDist N C) acc => x.1 ∪ acc) ∅).card : ℚ) +
            ((∑ v ∈ R.foldr (fun (x : Σ C : Finset (Fin N), SubsetDist N C) acc => x.1 ∪ acc) ∅, (4 - G_K.degree v) : ℕ) : ℚ)) / 5 := by
      intro R hRpw hRle'
      induction R with
      | nil => simp
      | cons x xs ih =>
        rcases List.pairwise_cons.mp hRpw with ⟨hhead, htail⟩
        have hdisj : Disjoint x.1 (xs.foldr (fun y acc => y.1 ∪ acc) ∅) := by
          have hd : ∀ (S : List (Σ C : Finset (Fin N), SubsetDist N C)),
              (∀ y ∈ S, Disjoint x.1 y.1) → Disjoint x.1 (S.foldr (fun y acc => y.1 ∪ acc) ∅) := by
            intro S hS; induction S with
            | nil => simp
            | cons y ys ihS =>
              simp only [List.foldr_cons, Finset.disjoint_union_right]
              exact ⟨hS y (List.mem_cons_self ..), ihS (fun z hz => hS z (List.mem_cons_of_mem y hz))⟩
          exact hd xs hhead
        simp only [List.map_cons, List.sum_cons, List.foldr_cons]
        rw [Finset.card_union_of_disjoint hdisj, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_add]
        have hx := hRle' x (List.mem_cons_self ..)
        have hxs := ih htail (fun y hy => hRle' y (List.mem_cons_of_mem x hy))
        linarith
    have hres := hgo L hpw hloc_le
    rwa [hfold] at hres
  have hq_final : (domNumOn G K : ℚ) ≤ (2 * (K.card : ℚ) + ((∑ v ∈ K, (4 - degIn G K v) : ℕ) : ℚ)) / 5 := by
    have hsum_eq : ∑ v ∈ K, (4 - G_K.degree v) = ∑ v ∈ K, (4 - degIn G K v) :=
      Finset.sum_congr rfl (fun v hv => by rw [hGK_deg_in v hv])
    rw [hsum_eq] at hsum_L
    exact le_trans hmain hsum_L
  have h5q : (5 * domNumOn G K : ℚ) ≤ (2 * K.card + ∑ v ∈ K, (4 - degIn G K v) : ℕ) := by
    rw [Nat.cast_add, Nat.cast_mul]; norm_num at *; linarith
  exact_mod_cast h5q

/-- **2-Factor `2/5` Domination Theorem (`D = 4`)**:
For ANY graph `G` on `Fin N` and ANY vertex subset `K ⊆ Fin N` whose internal induced subgraph
has maximum degree `≤ 4`:
$$5 \cdot \mathrm{domNumOn}\; G\; K \le 2 \cdot |K| + \sum_{v \in K} (4 - \mathrm{degIn}\; G\; K\; v).$$ -/
theorem two_factor_domination_D4 {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hdeg : ∀ v ∈ K, degIn G K v ≤ 4) :
    5 * domNumOn G K ≤ 2 * K.card + ∑ v ∈ K, (4 - degIn G K v) := by
  let G_K : SimpleGraph (Fin N) :=
    { Adj := fun u v => u ∈ K ∧ v ∈ K ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
      loopless := ⟨fun v ⟨_, _, h⟩ => G.loopless.irrefl v h⟩ }
  exact two_factor_domination_D4_aux G G_K K (fun _ _ => Iff.rfl) hdeg

end DominationD4

end Erdos561
