module

public import Mathlib.Combinatorics.Hall.Basic
public import Erdos561.Core.Reductions

@[expose] public section

/-!
# Even-Even `(2p, 2q)`-Edge-Coloring Decomposition

This file proves, completely from scratch with zero `sorry`s:
1. `exists_balanced_orientation`: every finite simple graph admits an orientation
   with `|outDeg v - inDeg v| ≤ 1` for all vertices `v` (via potential descent along
   a simple directed path).
2. `exists_deg2_peel`: every finite simple graph with `Δ(G) ≤ 2k` (`k ≥ 1`) has a
   subgraph `H ≤ G` with `Δ(H) ≤ 2` and `Δ(G \ H) ≤ 2(k - 1)` (via Hall's Marriage
   Theorem + Mendelsohn-Dulmage matching merge).
3. `hasABColoring_even_even`: every finite simple graph with `Δ(G) ≤ 2p + 2q` admits
   a `(2p, 2q)`-edge-coloring.
-/

namespace Erdos561

open SimpleGraph Finset

section BalancedOrientation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An orientation of a simple graph `G` is a Boolean relation `o : V → V → Bool`
that assigns exactly one direction to each edge of `G`. -/
structure Orientation (G : SimpleGraph V) where
  dir : V → V → Bool
  loopless : ∀ v, dir v v = false
  antisym : ∀ u v, dir u v = true → dir v u = false
  covers : ∀ u v, G.Adj u v ↔ dir u v = true ∨ dir v u = true

def Orientation.outDeg {G : SimpleGraph V} (o : Orientation G) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => o.dir v w = true)).card

def Orientation.inDeg {G : SimpleGraph V} (o : Orientation G) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => o.dir w v = true)).card

lemma Orientation.outDeg_add_inDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    (o : Orientation G) (v : V) :
    o.outDeg v + o.inDeg v = G.degree v := by
  unfold Orientation.outDeg Orientation.inDeg
  have hdisj : Disjoint (Finset.univ.filter (fun w => o.dir v w = true))
      (Finset.univ.filter (fun w => o.dir w v = true)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [Finset.mem_filter] at h1 h2
    have := o.antisym v w h1.2
    rw [h2.2] at this
    cases this
  rw [← Finset.card_union_of_disjoint hdisj, ← G.card_neighborFinset_eq_degree v]
  congr 1
  ext w
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
  exact (o.covers v w).symm

/-- Reversing all edges of an orientation. -/
def Orientation.rev {G : SimpleGraph V} (o : Orientation G) : Orientation G where
  dir u v := o.dir v u
  loopless v := o.loopless v
  antisym u v h := o.antisym v u h
  covers u v := by rw [o.covers u v, or_comm]

omit [DecidableEq V] in
lemma Orientation.rev_outDeg {G : SimpleGraph V} (o : Orientation G) (v : V) :
    o.rev.outDeg v = o.inDeg v := rfl

omit [DecidableEq V] in
lemma Orientation.rev_inDeg {G : SimpleGraph V} (o : Orientation G) (v : V) :
    o.rev.inDeg v = o.outDeg v := rfl

/-- Any simple graph on a `Fintype` admits an initial orientation via `Fintype.equivFin`. -/
noncomputable def Orientation.initial (G : SimpleGraph V) [DecidableRel G.Adj] : Orientation G := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine
    { dir := fun u v => decide (G.Adj u v ∧ e u < e v)
      loopless := fun v => by simp
      antisym := fun u v h => by
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
        intro h2
        exact lt_asymm h.2 h2.2
      covers := fun u v => by
        simp only [decide_eq_true_eq]
        constructor
        · intro huv
          have hne : e u ≠ e v := fun h => G.loopless.irrefl u (e.injective h ▸ huv)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨huv, hlt⟩
          · exact Or.inr ⟨huv.symm, hgt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact h
          · exact h.symm }

/-- Quadratic imbalance potential `∑ v, (outDeg v - inDeg v)^2`. -/
def Orientation.potential {G : SimpleGraph V} (o : Orientation G) : ℕ :=
  ∑ v : V, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ^ 2

omit [DecidableEq V] in
lemma Orientation.rev_potential {G : SimpleGraph V} (o : Orientation G) :
    o.rev.potential = o.potential := by
  unfold Orientation.potential
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [o.rev_outDeg, o.rev_inDeg, ← Int.natAbs_neg]
  congr 2
  ring

/-- Reversing a single directed edge `(a, b)` of `o`. -/
def Orientation.flipEdge {G : SimpleGraph V} (o : Orientation G) (a b : V)
    (hab : o.dir a b = true) : Orientation G where
  dir u v :=
    if u = a ∧ v = b then false
    else if u = b ∧ v = a then true
    else o.dir u v
  loopless v := by
    have hne : a ≠ b := by
      intro h; subst h; rw [o.loopless a] at hab; cases hab
    by_cases h1 : v = a ∧ v = b
    · exact absurd (h1.1.symm.trans h1.2) hne
    · by_cases h2 : v = b ∧ v = a
      · exact absurd (h2.2.symm.trans h2.1) hne
      · simp [h1, h2, o.loopless v]
  antisym u v h := by
    have hne : a ≠ b := by
      intro h0; subst h0; rw [o.loopless a] at hab; cases hab
    by_cases h1 : u = a ∧ v = b
    · simp [h1] at h
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩
        simp
      · simp [h1, h2] at h
        have h1' : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
        have h2' : ¬ (v = b ∧ u = a) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
        simp [h1', h2', o.antisym u v h]
  covers u v := by
    have hne : a ≠ b := by
      intro h0; subst h0; rw [o.loopless a] at hab; cases hab
    rw [o.covers u v]
    by_cases h1 : u = a ∧ v = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hab, hne.symm]
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hab, hne]
      · have h1' : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
        have h2' : ¬ (v = b ∧ u = a) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
        simp [h1, h2, h1', h2']

lemma Orientation.flipEdge_diff {G : SimpleGraph V} (o : Orientation G) (a b : V)
    (hab : o.dir a b = true) (v : V) :
    ((o.flipEdge a b hab).outDeg v : ℤ) - ((o.flipEdge a b hab).inDeg v : ℤ) =
      ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)) +
        (if v = b then 2 else 0) - (if v = a then 2 else 0) := by
  have hne : a ≠ b := by
    intro h0; subst h0; rw [o.loopless a] at hab; cases hab
  have hba : o.dir b a = false := o.antisym a b hab
  have hout : ∀ x : V, (o.flipEdge a b hab).outDeg x =
      if x = a then o.outDeg a - 1
      else if x = b then o.outDeg b + 1
      else o.outDeg x := by
    intro x
    unfold Orientation.outDeg Orientation.flipEdge
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, true_and, hne, false_and]
      have hsub : (Finset.univ.filter (fun w => (if w = b then false else o.dir x w) = true)) =
          (Finset.univ.filter (fun w => o.dir x w = true)).erase b := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hwb : w = b
        · subst hwb; simp
        · simp [hwb]
      rw [hsub]
      exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
    · by_cases hxb : x = b
      · subst hxb
        simp only [hxa, ↓reduceIte, false_and, true_and]
        have hins : (Finset.univ.filter (fun w => (if w = a then true else o.dir x w) = true)) =
            insert a (Finset.univ.filter (fun w => o.dir x w = true)) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hwa : w = a
          · subst hwa; simp
          · simp [hwa]
        rw [hins, Finset.card_insert_of_notMem (by simp [hba])]
      · simp only [hxa, hxb, ↓reduceIte, false_and]
  have hin : ∀ x : V, (o.flipEdge a b hab).inDeg x =
      if x = a then o.inDeg a + 1
      else if x = b then o.inDeg b - 1
      else o.inDeg x := by
    intro x
    unfold Orientation.inDeg Orientation.flipEdge
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, hne, and_false, and_true]
      have hins : (Finset.univ.filter (fun w => (if w = b then true else o.dir w x) = true)) =
          insert b (Finset.univ.filter (fun w => o.dir w x = true)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hwb : w = b
        · subst hwb; simp
        · simp [hwb]
      rw [hins, Finset.card_insert_of_notMem (by simp [hba])]
    · by_cases hxb : x = b
      · subst hxb
        simp only [hxa, ↓reduceIte, and_false, and_true]
        have hsub : (Finset.univ.filter (fun w => (if w = a then false else o.dir w x) = true)) =
            (Finset.univ.filter (fun w => o.dir w x = true)).erase a := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hwa : w = a
          · subst hwa; simp
          · simp [hwa]
        rw [hsub]
        exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
      · simp only [hxa, hxb, ↓reduceIte, and_false]
  have ha_pos : 1 ≤ o.outDeg a :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  have hb_pos : 1 ≤ o.inDeg b :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  rw [hout v, hin v]
  by_cases hva : v = a
  · subst hva; simp [hne]; omega
  · by_cases hvb : v = b
    · subst hvb; simp [hne.symm]; omega
    · simp [hva, hvb]

omit [Fintype V] in
/-- Extract a `Nodup` directed path from `u` to `w` out of `ReflTransGen`. -/
private lemma exists_nodup_path {R : V → V → Prop} {u w : V}
    (hreach : Relation.ReflTransGen R u w) :
    ∃ l : List V, l.Nodup ∧ l.IsChain R ∧ l.head? = some u ∧ l.getLast? = some w := by
  induction hreach with
  | refl =>
    exact ⟨[u], List.nodup_singleton u, List.isChain_singleton u, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, hnodup, hchain, hhead, hlast⟩ := ih
    by_cases hc : c ∈ l
    · -- Shortcut `l` at the first occurrence of `c`.
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hc
      refine ⟨l₁ ++ [c], ?_, ?_, ?_, ?_⟩
      · have hnd : (l₁ ++ c :: l₂).Nodup := hl ▸ hnodup
        rw [List.nodup_append] at hnd ⊢
        refine ⟨hnd.1, List.nodup_singleton c, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact hnd.2.2 x hx y List.mem_cons_self
      · have hch : (l₁ ++ c :: l₂).IsChain R := hl ▸ hchain
        cases l₁ with
        | nil => exact List.isChain_singleton c
        | cons x xs =>
          have hsub : (x :: xs ++ [c]) <+: (x :: xs ++ c :: l₂) := by
            refine ⟨l₂, ?_⟩
            simp [List.append_assoc]
          exact hch.prefix hsub
      · cases l₁ with
        | nil =>
          simp only [List.nil_append] at hl
          rw [hl] at hhead
          simpa using hhead
        | cons x xs =>
          rw [hl] at hhead
          simpa using hhead
      · simp
    · refine ⟨l ++ [c], ?_, ?_, ?_, by simp⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton c, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy
        exact fun h => hc (h ▸ hx)
      · cases l with
        | nil => simp at hhead
        | cons x xs =>
          rw [List.isChain_append]
          refine ⟨hchain, List.isChain_singleton c, fun y hy z hz => ?_⟩
          have hyb : y = b := by
            rw [hlast] at hy
            exact Option.some_injective _ hy.symm
          have hzc : z = c := by
            simp at hz; exact hz.symm
          rw [hyb, hzc]; exact hbc
      · cases l with
        | nil => simp at hhead
        | cons x xs => simpa using hhead

/-- Flipping all edges along a `Nodup` directed path `l` from `u` to `w` preserves edges
not incident to vertices of `l`, drops `outDeg - inDeg` by 2 at `u`, rises it by 2 at `w`,
and leaves it unchanged elsewhere. -/
private lemma Orientation.exists_flip_nodup_path {G : SimpleGraph V} :
    ∀ (l : List V) (o : Orientation G) (u w : V),
      l.Nodup → l.IsChain (fun x y => o.dir x y = true) →
      l.head? = some u → l.getLast? = some w →
      ∃ o' : Orientation G,
        (∀ x y, x ∉ l → o'.dir x y = o.dir x y) ∧
        (∀ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)) =
          ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)) +
            (if v = w then 2 else 0) - (if v = u then 2 else 0))
  | [], _, _, _, _, _, hhead, _ => by simp at hhead
  | [x], o, u, w, _, _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    refine ⟨o, fun _ _ _ => rfl, fun v => ?_⟩
    by_cases h : v = x <;> simp [h]
  | a :: b :: rest, o, u, w, hnodup, hchain, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.nodup_cons] at hnodup
    rw [List.isChain_cons_cons] at hchain
    have hlast' : (b :: rest).getLast? = some w := by simpa using hlast
    obtain ⟨o₁, ho₁_pres, ho₁_diff⟩ :=
      Orientation.exists_flip_nodup_path (b :: rest) o b w hnodup.2 hchain.2 rfl hlast'
    have hab₁ : o₁.dir a b = true := by
      rw [ho₁_pres a b hnodup.1]
      exact hchain.1
    refine ⟨o₁.flipEdge a b hab₁, ?_, ?_⟩
    · intro x y hx
      have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
      have hxrest : x ∉ b :: rest := fun h => hx (List.mem_cons_of_mem a h)
      have hxb : x ≠ b := fun h => hxrest (h ▸ List.mem_cons_self)
      dsimp only [Orientation.flipEdge]
      simp only [hxa, hxb, false_and, ↓reduceIte]
      exact ho₁_pres x y hxrest
    · intro v
      rw [o₁.flipEdge_diff a b hab₁ v, ho₁_diff v]
      by_cases hva : v = a <;> by_cases hvb : v = b <;> by_cases hvw : v = w <;>
        simp [hva, hvb, hvw]

/-- **Balanced Orientation Theorem**: Every finite simple graph `G` admits an orientation
such that `|outDeg v - inDeg v| ≤ 1` for every vertex `v`. -/
theorem exists_balanced_orientation (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ o : Orientation G, ∀ v : V, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ≤ 1 := by
  -- Strong induction on the quadratic potential `o.potential`.
  suffices h : ∀ (p : ℕ) (o : Orientation G), o.potential = p →
      ∃ o' : Orientation G, ∀ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)).natAbs ≤ 1 by
    exact h (Orientation.initial G).potential (Orientation.initial G) rfl
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro o hp
    by_cases hbal : ∀ v : V, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ≤ 1
    · exact ⟨o, hbal⟩
    · push Not at hbal
      obtain ⟨u, hu⟩ := hbal
      -- Ensure `outDeg u - inDeg u ≥ 2` (reversing `o` if needed).
      suffices hpos : ∀ (o₀ : Orientation G), o₀.potential = p →
          (∃ u₀ : V, (2 : ℤ) ≤ (o₀.outDeg u₀ : ℤ) - (o₀.inDeg u₀ : ℤ)) →
          ∃ o' : Orientation G, ∀ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)).natAbs ≤ 1 by
        by_cases hsign : (2 : ℤ) ≤ (o.outDeg u : ℤ) - (o.inDeg u : ℤ)
        · exact hpos o hp ⟨u, hsign⟩
        · apply hpos o.rev (o.rev_potential.trans hp)
          refine ⟨u, ?_⟩
          rw [o.rev_outDeg, o.rev_inDeg]
          omega
      intro o₀ hp₀ ⟨u₀, hu₀⟩
      classical
      let S : Finset V := Finset.univ.filter
        (fun x => Relation.ReflTransGen (fun a b => o₀.dir a b = true) u₀ x)
      have hu₀S : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hno_out : ∀ x ∈ S, ∀ y ∉ S, o₀.dir x y = false := by
        intro x hx y hy
        by_contra hdir
        have htrue : o₀.dir x y = true := by cases h : o₀.dir x y <;> simp_all
        have hrx := (Finset.mem_filter.mp hx).2
        exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx.tail htrue⟩)
      -- Sum of `(outDeg - inDeg)` over `S` is ≤ 0 because no edge leaves `S`.
      have hsum_le : ∑ v ∈ S, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) ≤ 0 := by
        have hout_eq : ∑ v ∈ S, o₀.outDeg v = ((S ×ˢ S).filter (fun q => o₀.dir q.1 q.2 = true)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun q : V × V => o₀.dir q.1 q.2 = true),
            Finset.sum_product]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          unfold Orientation.outDeg
          rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun w => o₀.dir x w = true)]
          symm
          rw [Finset.sum_subset (Finset.subset_univ S)]
          intro y _ hyS
          simp [hno_out x hx y hyS]
        have hin_ge : ((S ×ˢ S).filter (fun q => o₀.dir q.1 q.2 = true)).card ≤ ∑ v ∈ S, o₀.inDeg v := by
          have h1 : ((S ×ˢ S).filter (fun q => o₀.dir q.1 q.2 = true)).card =
              ∑ y ∈ S, (S.filter (fun x => o₀.dir x y = true)).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun q : V × V => o₀.dir q.1 q.2 = true),
              Finset.sum_product_right]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun x => o₀.dir x y = true)]
          rw [h1]
          apply Finset.sum_le_sum
          intro y _
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
        rw [Finset.sum_sub_distrib]
        have hle : (∑ v ∈ S, o₀.outDeg v : ℤ) ≤ (∑ v ∈ S, o₀.inDeg v : ℤ) := by
          exact_mod_cast (hout_eq ▸ hin_ge)
        simpa using sub_nonpos.mpr hle
      -- Therefore there exists `w ∈ S` with `outDeg w - inDeg w ≤ -1`.
      have hw_ex : ∃ w ∈ S, (o₀.outDeg w : ℤ) - (o₀.inDeg w : ℤ) ≤ -1 := by
        by_contra hall
        push Not at hall
        have hge : (2 : ℤ) ≤ ∑ v ∈ S, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) := by
          rw [← Finset.add_sum_erase _ _ hu₀S]
          have hrest : (0 : ℤ) ≤ ∑ v ∈ S.erase u₀, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) := by
            apply Finset.sum_nonneg
            intro v hv
            have := hall v (Finset.mem_of_mem_erase hv)
            omega
          linarith
        linarith
      obtain ⟨w, hwS, hw_neg⟩ := hw_ex
      have hne_uw : u₀ ≠ w := by intro h; subst h; omega
      have hreach : Relation.ReflTransGen (fun a b => o₀.dir a b = true) u₀ w :=
        (Finset.mem_filter.mp hwS).2
      obtain ⟨l, hnodup, hchain, hhead, hlast⟩ := exists_nodup_path hreach
      obtain ⟨o₁, _, ho₁_diff⟩ := o₀.exists_flip_nodup_path l u₀ w hnodup hchain hhead hlast
      -- Show `o₁.potential < o₀.potential`.
      have hpot_lt : o₁.potential < o₀.potential := by
        have hsq : ∀ v : V, ((o₁.outDeg v : ℤ) - (o₁.inDeg v : ℤ)) ^ 2 ≤
            ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) ^ 2 := by
          intro v
          rw [ho₁_diff v]
          by_cases hvu : v = u₀
          · subst hvu; simp [hne_uw]; nlinarith
          · by_cases hvw : v = w
            · subst hvw; simp [hne_uw.symm]; nlinarith
            · simp [hvu, hvw]
        have hsq_u : ((o₁.outDeg u₀ : ℤ) - (o₁.inDeg u₀ : ℤ)) ^ 2 <
            ((o₀.outDeg u₀ : ℤ) - (o₀.inDeg u₀ : ℤ)) ^ 2 := by
          rw [ho₁_diff u₀]; simp [hne_uw]; nlinarith
        have hsum_lt : ∑ v : V, ((o₁.outDeg v : ℤ) - (o₁.inDeg v : ℤ)) ^ 2 <
            ∑ v : V, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) ^ 2 :=
          Finset.sum_lt_sum (fun v _ => hsq v) ⟨u₀, Finset.mem_univ _, hsq_u⟩
        have hcast : ∀ (o' : Orientation G), (o'.potential : ℤ) =
            ∑ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)) ^ 2 := by
          intro o'
          unfold Orientation.potential
          push_cast
          refine Finset.sum_congr rfl (fun v _ => ?_)
          exact sq_abs _
        rw [← hcast o₁, ← hcast o₀] at hsum_lt
        exact_mod_cast hsum_lt
      exact ih o₁.potential (hp₀ ▸ hpot_lt) o₁ rfl

end BalancedOrientation

section Deg2Peel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Degree-2 Peeling Lemma**: Every finite simple graph `G` with `Δ(G) ≤ 2k` (`k ≥ 1`)
contains a subgraph `H ≤ G` with `Δ(H) ≤ 2` and `Δ(G \ H) ≤ 2(k - 1)`. -/
theorem exists_deg2_peel (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v : V, G.degree v ≤ 2 * k) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ [DecidableRel H.Adj] (v : V), H.degree v ≤ 2) ∧
      (∀ [DecidableRel (G \ H).Adj] (v : V), (G \ H).degree v ≤ 2 * (k - 1)) := by
  classical
  obtain ⟨o, hbal⟩ := exists_balanced_orientation G
  have hout_le : ∀ v : V, o.outDeg v ≤ k := by
    intro v
    have hsum := o.outDeg_add_inDeg v
    have hd := hdeg v
    have hb := hbal v
    omega
  have hin_le : ∀ v : V, o.inDeg v ≤ k := by
    intro v
    have hsum := o.outDeg_add_inDeg v
    have hd := hdeg v
    have hb := hbal v
    omega
  let L : Finset V := Finset.univ.filter (fun v => o.outDeg v = k)
  let R : Finset V := Finset.univ.filter (fun v => o.inDeg v = k)
  -- Hall's theorem for `L` (outgoing edges).
  have hHallL : ∀ A : Finset L, A.card ≤ (A.biUnion (fun u => Finset.univ.filter (fun w => o.dir u.1 w = true))).card := by
    intro A
    set N := A.biUnion (fun u => Finset.univ.filter (fun w => o.dir u.1 w = true))
    have h1 : k * A.card = ∑ u ∈ A, o.outDeg u.1 := by
      calc k * A.card = ∑ _u ∈ A, k := by simp [mul_comm]
        _ = ∑ u ∈ A, o.outDeg u.1 := Finset.sum_congr rfl (fun u _ => (Finset.mem_filter.mp u.2).2.symm)
    have h2 : ∑ u ∈ A, o.outDeg u.1 ≤ ∑ w ∈ N, o.inDeg w := by
      have hpair : ∑ u ∈ A, o.outDeg u.1 =
          ((A ×ˢ N).filter (fun p => o.dir p.1.1 p.2 = true)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        unfold Orientation.outDeg
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        symm
        rw [Finset.sum_subset (Finset.subset_univ N)]
        intro w _ hwN
        have hfalse : o.dir u.1 w ≠ true := by
          intro ht
          exact hwN (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩)
        simp [hfalse]
      rw [hpair, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      apply Finset.sum_le_sum
      intro w _
      unfold Orientation.inDeg
      have hsub : (A.filter (fun u => o.dir u.1 w = true)).image Subtype.val ⊆
          Finset.univ.filter (fun x => o.dir x w = true) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      calc ∑ x ∈ A, (if o.dir x.1 w = true then 1 else 0)
          = (A.filter (fun u => o.dir u.1 w = true)).card := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ((A.filter (fun u => o.dir u.1 w = true)).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (Finset.univ.filter (fun x => o.dir x w = true)).card := Finset.card_le_card hsub
    have h3 : ∑ w ∈ N, o.inDeg w ≤ k * N.card := by
      calc ∑ w ∈ N, o.inDeg w ≤ ∑ _w ∈ N, k := Finset.sum_le_sum (fun w _ => hin_le w)
        _ = k * N.card := by simp [mul_comm]
    have h4 : k * A.card ≤ k * N.card := by omega
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  obtain ⟨fL, hfL_inj, hfL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun u : L => Finset.univ.filter (fun w => o.dir u.1 w = true))).mp hHallL
  -- Hall's theorem for `R` (incoming edges).
  have hHallR : ∀ B : Finset R, B.card ≤ (B.biUnion (fun w => Finset.univ.filter (fun u => o.dir u w.1 = true))).card := by
    intro B
    set N := B.biUnion (fun w => Finset.univ.filter (fun u => o.dir u w.1 = true))
    have h1 : k * B.card = ∑ w ∈ B, o.inDeg w.1 := by
      calc k * B.card = ∑ _w ∈ B, k := by simp [mul_comm]
        _ = ∑ w ∈ B, o.inDeg w.1 := Finset.sum_congr rfl (fun w _ => (Finset.mem_filter.mp w.2).2.symm)
    have h2 : ∑ w ∈ B, o.inDeg w.1 ≤ ∑ u ∈ N, o.outDeg u := by
      have hpair : ∑ w ∈ B, o.inDeg w.1 =
          ((B ×ˢ N).filter (fun p => o.dir p.2 p.1.1 = true)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun w hw => ?_)
        unfold Orientation.inDeg
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        symm
        rw [Finset.sum_subset (Finset.subset_univ N)]
        intro u _ huN
        have hfalse : o.dir u w.1 ≠ true := by
          intro ht
          exact huN (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩)
        simp [hfalse]
      rw [hpair, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      apply Finset.sum_le_sum
      intro u _
      unfold Orientation.outDeg
      have hsub : (B.filter (fun w => o.dir u w.1 = true)).image Subtype.val ⊆
          Finset.univ.filter (fun y => o.dir u y = true) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      calc ∑ w ∈ B, (if o.dir u w.1 = true then 1 else 0)
          = (B.filter (fun w => o.dir u w.1 = true)).card := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ((B.filter (fun w => o.dir u w.1 = true)).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (Finset.univ.filter (fun y => o.dir u y = true)).card := Finset.card_le_card hsub
    have h3 : ∑ u ∈ N, o.outDeg u ≤ k * N.card := by
      calc ∑ u ∈ N, o.outDeg u ≤ ∑ _u ∈ N, k := Finset.sum_le_sum (fun u _ => hout_le u)
        _ = k * N.card := by simp [mul_comm]
    have h4 : k * B.card ≤ k * N.card := by omega
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  obtain ⟨gR, hgR_inj, hgR_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun w : R => Finset.univ.filter (fun u => o.dir u w.1 = true))).mp hHallR
  -- Define the two directed matchings `M1` (covering `L`) and `M2` (covering `R`).
  let M1 : V → V → Prop := fun u w => ∃ hu : u ∈ L, fL ⟨u, hu⟩ = w
  let M2 : V → V → Prop := fun u w => ∃ hw : w ∈ R, gR ⟨w, hw⟩ = u
  have hM1_dir : ∀ u w, M1 u w → o.dir u w = true := by
    rintro u w ⟨hu, rfl⟩
    exact (Finset.mem_filter.mp (hfL_mem ⟨u, hu⟩)).2
  have hM2_dir : ∀ u w, M2 u w → o.dir u w = true := by
    rintro u w ⟨hw, rfl⟩
    exact (Finset.mem_filter.mp (hgR_mem ⟨w, hw⟩)).2
  have hM1_out : ∀ u w₁ w₂, M1 u w₁ → M1 u w₂ → w₁ = w₂ := by
    rintro u w₁ w₂ ⟨hu, rfl⟩ ⟨_, rfl⟩; rfl
  have hM1_in : ∀ u₁ u₂ w, M1 u₁ w → M1 u₂ w → u₁ = u₂ := by
    rintro u₁ u₂ w ⟨h1, rfl⟩ ⟨h2, h⟩
    exact congrArg Subtype.val (hfL_inj h.symm)
  have hM2_out : ∀ u w₁ w₂, M2 u w₁ → M2 u w₂ → w₁ = w₂ := by
    rintro u w₁ w₂ ⟨h1, h1'⟩ ⟨h2, h2'⟩
    exact congrArg Subtype.val (hgR_inj (h1'.trans h2'.symm))
  have hM2_in : ∀ u₁ u₂ w, M2 u₁ w → M2 u₂ w → u₁ = u₂ := by
    rintro u₁ u₂ w ⟨hw, rfl⟩ ⟨_, rfl⟩; rfl
  -- Mendelsohn-Dulmage merge via alternating reachability `Z`.
  let step : V → V → Prop := fun u₁ u₂ => ∃ w : V, M1 u₁ w ∧ M2 u₂ w
  let Z : V → Prop := fun u =>
    ∃ u₀ ∈ L, (∀ w, ¬ M2 u₀ w) ∧ Relation.ReflTransGen step u₀ u
  let M : V → V → Prop := fun u w => (Z u ∧ M1 u w) ∨ (¬ Z u ∧ M2 u w)
  have hM_dir : ∀ u w, M u w → o.dir u w = true := by
    rintro u w (⟨_, h⟩ | ⟨_, h⟩)
    · exact hM1_dir u w h
    · exact hM2_dir u w h
  have hM_out : ∀ u w₁ w₂, M u w₁ → M u w₂ → w₁ = w₂ := by
    rintro u w₁ w₂ (⟨hZ, h1⟩ | ⟨hnZ, h1⟩) (⟨hZ', h2⟩ | ⟨hnZ', h2⟩)
    · exact hM1_out u w₁ w₂ h1 h2
    · exact absurd hZ hnZ'
    · exact absurd hZ' hnZ
    · exact hM2_out u w₁ w₂ h1 h2
  have hM_in : ∀ u₁ u₂ w, M u₁ w → M u₂ w → u₁ = u₂ := by
    rintro u₁ u₂ w (⟨hZ1, h1⟩ | ⟨hnZ1, h1⟩) (⟨hZ2, h2⟩ | ⟨hnZ2, h2⟩)
    · exact hM1_in u₁ u₂ w h1 h2
    · exfalso
      rcases hZ1 with ⟨u₀, hu₀L, hu₀M2, hreach⟩
      exact hnZ2 ⟨u₀, hu₀L, hu₀M2, hreach.tail ⟨w, h1, h2⟩⟩
    · exfalso
      rcases hZ2 with ⟨u₀, hu₀L, hu₀M2, hreach⟩
      exact hnZ1 ⟨u₀, hu₀L, hu₀M2, hreach.tail ⟨w, h2, h1⟩⟩
    · exact hM2_in u₁ u₂ w h1 h2
  have hM_covL : ∀ u ∈ L, ∃ w, M u w := by
    intro u huL
    by_cases hZu : Z u
    · exact ⟨fL ⟨u, huL⟩, Or.inl ⟨hZu, ⟨huL, rfl⟩⟩⟩
    · have hex : ∃ w, M2 u w := by
        by_contra hno
        push Not at hno
        exact hZu ⟨u, huL, hno, Relation.ReflTransGen.refl⟩
      obtain ⟨w, hw⟩ := hex
      exact ⟨w, Or.inr ⟨hZu, hw⟩⟩
  have hM_covR : ∀ w ∈ R, ∃ u, M u w := by
    intro w hwR
    let u₂ := gR ⟨w, hwR⟩
    have hM2_u2w : M2 u₂ w := ⟨hwR, rfl⟩
    by_cases hZu2 : Z u₂
    · rcases hZu2 with ⟨u₀, hu₀L, hu₀M2, hreach⟩
      cases hreach with
      | refl => exact absurd hM2_u2w (hu₀M2 w)
      | @tail u₁ _ hreach1 hstep =>
        rcases hstep with ⟨w', hM1_u1w', hM2_u2w'⟩
        have hww' : w' = w := hM2_out u₂ w' w hM2_u2w' hM2_u2w
        subst hww'
        exact ⟨u₁, Or.inl ⟨⟨u₀, hu₀L, hu₀M2, hreach1⟩, hM1_u1w'⟩⟩
    · exact ⟨u₂, Or.inr ⟨hZu2, hM2_u2w⟩⟩
  -- Build undirected subgraph `H ≤ G` from `M`.
  let H : SimpleGraph V :=
    { Adj := fun x y => M x y ∨ M y x
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        rcases h with h | h <;> (have hd := hM_dir x x h; rw [o.loopless x] at hd; cases hd)⟩ }
  have hHG : H ≤ G := by
    intro x y hxy
    rw [o.covers x y]
    rcases hxy with h | h
    · exact Or.inl (hM_dir x y h)
    · exact Or.inr (hM_dir y x h)
  have hH_deg : ∀ v : V, H.degree v ≤ 2 := by
    intro v
    let Sout := Finset.univ.filter (fun w => M v w)
    let Sin := Finset.univ.filter (fun w => M w v)
    have hSout : Sout.card ≤ 1 := Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ =>
      hM_out v w₁ w₂ (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2)
    have hSin : Sin.card ≤ 1 := Finset.card_le_one.mpr (fun u₁ hu₁ u₂ hu₂ =>
      hM_in u₁ u₂ v (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2)
    have hsub : H.neighborFinset v ⊆ Sout ∪ Sin := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hw with h | h
      · left; exact ⟨Finset.mem_univ _, h⟩
      · right; exact ⟨Finset.mem_univ _, h⟩
    calc H.degree v = (H.neighborFinset v).card := rfl
      _ ≤ (Sout ∪ Sin).card := Finset.card_le_card hsub
      _ ≤ Sout.card + Sin.card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  have hGH_deg : ∀ v : V, (G \ H).degree v ≤ 2 * (k - 1) := by
    intro v
    have hpart : (G \ H).degree v + H.degree v = G.degree v := by
      have hdisj : Disjoint ((G \ H).neighborFinset v) (H.neighborFinset v) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        rw [mem_neighborFinset] at h1 h2
        exact h1.2 h2
      have hunion : (G \ H).neighborFinset v ∪ H.neighborFinset v = G.neighborFinset v := by
        ext w
        simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
        constructor
        · rintro (⟨hG, _⟩ | hH)
          · exact hG
          · exact hHG hH
        · intro hG
          by_cases hH : H.Adj v w
          · exact Or.inr hH
          · exact Or.inl ⟨hG, hH⟩
      rw [← G.card_neighborFinset_eq_degree v, ← hunion, Finset.card_union_of_disjoint hdisj]
      rfl
    have hd := hdeg v
    have hsum := o.outDeg_add_inDeg v
    have hout := hout_le v
    have hin := hin_le v
    by_cases h2k : G.degree v = 2 * k
    · have hvL : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      obtain ⟨w₁, hw₁⟩ := hM_covL v hvL
      obtain ⟨w₂, hw₂⟩ := hM_covR v hvR
      have hne : w₁ ≠ w₂ := by
        intro h; subst h
        have h1 := hM_dir v w₁ hw₁
        have h2 := hM_dir w₁ v hw₂
        have := o.antisym v w₁ h1
        rw [h2] at this; cases this
      have hH2 : 2 ≤ H.degree v := by
        have hsub : ({w₁, w₂} : Finset V) ⊆ H.neighborFinset v := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [mem_neighborFinset]
          rcases hx with rfl | rfl
          · exact Or.inl hw₁
          · exact Or.inr hw₂
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hc
        exact hc
      omega
    · by_cases h2k1 : G.degree v = 2 * k - 1
      · have hH1 : 1 ≤ H.degree v := by
          by_cases hL : o.outDeg v = k
          · obtain ⟨w, hw⟩ := hM_covL v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
            exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset H v w).mpr (Or.inl hw)⟩
          · have hR : o.inDeg v = k := by omega
            obtain ⟨u, hu⟩ := hM_covR v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩)
            exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset H v u).mpr (Or.inr hu)⟩
        omega
      · omega
  refine ⟨H, hHG, ?_, ?_⟩
  · intro _ v; convert hH_deg v
  · intro _ v; convert hGH_deg v

/-- **Even-Even `(2p, 2q)`-Edge-Coloring Theorem**: Every finite simple graph `G` with
`Δ(G) ≤ 2p + 2q` admits a `(2p, 2q)`-edge-coloring. -/
theorem hasABColoring_even_even (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℕ)
    (hdeg : ∀ v : V, G.degree v ≤ 2 * p + 2 * q) :
    HasABColoring G (2 * p) (2 * q) := by
  classical
  induction p generalizing G with
  | zero =>
    refine ⟨⊥, bot_le, ?_, ?_⟩
    · intro _ v; simp
    · intro _ v
      have h1 : (G \ ⊥).degree v = G.degree v := by
        rw [← (G \ ⊥).card_neighborFinset_eq_degree v, ← G.card_neighborFinset_eq_degree v]
        congr 1; ext w; simp [mem_neighborFinset]
      rw [h1]
      have := hdeg v
      omega
  | succ p ih =>
    have hdeg' : ∀ v : V, G.degree v ≤ 2 * (p + q + 1) := by
      intro v; have := hdeg v; omega
    obtain ⟨H, hHG, hH, hGH⟩ := exists_deg2_peel G (p + q + 1) (by omega) hdeg'
    have hGH' : ∀ v : V, (G \ H).degree v ≤ 2 * p + 2 * q := by
      intro v; have := hGH v; omega
    obtain ⟨R', hR'le, hR'deg, hB'deg⟩ := ih (G \ H) hGH'
    let R : SimpleGraph V := R' ⊔ H
    have hRle : R ≤ G := sup_le (le_trans hR'le sdiff_le) hHG
    have hdiff : G \ R = (G \ H) \ R' := by
      ext x y; simp only [sdiff_adj, sup_adj, R]; tauto
    refine ⟨R, hRle, ?_, ?_⟩
    · intro _ v
      have hsub : R.neighborFinset v ⊆ R'.neighborFinset v ∪ H.neighborFinset v := by
        intro w hw
        rw [mem_neighborFinset] at hw
        rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
        exact hw
      calc R.degree v = (R.neighborFinset v).card := rfl
        _ ≤ (R'.neighborFinset v ∪ H.neighborFinset v).card := Finset.card_le_card hsub
        _ ≤ (R'.neighborFinset v).card + (H.neighborFinset v).card := Finset.card_union_le _ _
        _ = R'.degree v + H.degree v := rfl
        _ ≤ 2 * p + 2 := Nat.add_le_add (hR'deg v) (hH v)
        _ = 2 * (p + 1) := by omega
    · intro _ v
      have h1 : (G \ R).degree v = ((G \ H) \ R').degree v := by
        rw [← (G \ R).card_neighborFinset_eq_degree v, ← ((G \ H) \ R').card_neighborFinset_eq_degree v]
        congr 1; ext w; simp only [mem_neighborFinset, sdiff_adj, sup_adj, R]; tauto
      rw [h1]
      exact hB'deg v

end Deg2Peel

end Erdos561
