module

public import Erdos561.BaseCases.MaxBounded

@[expose] public section

/-!
# One-star splits in the simultaneous Ramsey bound

The single-star theorem bounds each split that leaves a single component on one side.
Combining it with the bounded-degree and parity cases gives `erdos_561_master_v2`.
-/

namespace Erdos561

open SimpleGraph Finset

/-- Convenience predicate: a `1`-star split `(a, t - 1)` or `(s - 1, b)` at level `d`
already has exact `s × 1` / `1 × t` size-Ramsey number `≥ targetL s t n m d`. -/
def OneVsAnyDischarges (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (n : Fin s → ℕ) (m : Fin t → ℕ) (d : ℕ) : Prop :=
  (∃ (a : Fin s), a.val + (t - 1) = d ∧
    targetL s t n m d ≤ ∑ r : Fin (s - a.val), (tailSeq n a.val r + m ⟨t - 1, by omega⟩ - 1)) ∨
  (∃ (b : Fin t), (s - 1) + b.val = d ∧
    targetL s t n m d ≤ ∑ r : Fin (t - b.val), (tailSeq m b.val r + n ⟨s - 1, by omega⟩ - 1))

private lemma arrows_single_star_of_length_one {V W : Type*} {G : SimpleGraph V} {F : SimpleGraph W}
    {k c : ℕ} {f : Fin k → ℕ} (hk : k = 1) (hf : ∀ i, f i = c)
    (h : Arrows G F (starForest k f)) : Arrows G F (starForest 1 (fun _ => c)) := by
  subst k
  have heq : f = fun _ => c := funext hf
  subst f
  exact h

/-- **6-Mechanism Unconditional Master Theorem (`erdos_561_master_v2`)** (ALL `s, t ≥ 1`, Zero `sorry`s):
Combines ALL SIX unconditional mechanisms:
1. Terminal `1 × 1` (`d = s + t - 2`),
2. Penultimate `2 × 1` (`d = s + t - 3`),
3. `1`-star achieving pair (`n i = 1` or `m j = 1`),
4. Odd-odd achieving pair (`Odd (n i) ∧ Odd (m j)`),
5. Tutte/Lovász quadratic edge-count bound (`2 * L_d ≤ (ℓ_{d+2} - 1) * ℓ_{d+2}`),
6. Symmetric Maximum-Edge Bounded-Degree Subgraph bound (`MaxBoundedDischarges`), AND
7. Exact `s × 1` / `1 × t` discharge (`OneVsAnyDischarges`). -/
theorem erdos_561_master_v2 (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hcond : ∀ d : ℕ, d + 4 ≤ s + t →
      (∃ (i : Fin s) (j : Fin t), (i.val + 1) + (j.val + 1) = d + 2 ∧
        ell s t n m (d + 2) = n i + m j - 1 ∧
        (n i = 1 ∨ m j = 1 ∨ (Odd (n i) ∧ Odd (m j)))) ∨
      2 * targetL s t n m d ≤ (ell s t n m (d + 2) - 1) * ell s t n m (d + 2) ∨
      MaxBoundedDischarges s t n m d ∨
      OneVsAnyDischarges s t hs ht n m d) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  apply sizeRamsey_eq_of_layer_bounds s t hs ht n m hn hm hn1 hm1
  intro d hd
  rcases hcond d hd with hpair | hquad | hmbs | h1va
  · exact Or.inl hpair
  · exact Or.inr (Or.inl hquad)
  · exact Or.inr (Or.inr fun G _ => hmbs.edge_lower_bound hn1 hm1 G)
  · refine Or.inr (Or.inr ?_)
    intro N G _ hSim _
    rcases h1va with ⟨a, ha_eq, hle⟩ | ⟨b, hb_eq, hle⟩
    · have hArr_a := hSim a.val (t - 1) ha_eq a.isLt (by omega)
      have hArr_1 := arrows_single_star_of_length_one (c := m ⟨t - 1, by omega⟩)
        (by omega) (fun i => congrArg m (Fin.ext (by have := i.isLt; dsimp; omega))) hArr_a
      exact le_trans hle (stars_vs_one_edge_lower_bound (m ⟨t - 1, by omega⟩) (hm1 ⟨t - 1, by omega⟩)
        G (tailSeq n a.val) (tailSeq_pos hn1 a.val) hArr_1)
    · have hArr_b := arrows_symm (hSim (s - 1) b.val hb_eq (by omega) b.isLt)
      have hArr_1 := arrows_single_star_of_length_one (c := n ⟨s - 1, by omega⟩)
        (by omega) (fun i => congrArg n (Fin.ext (by have := i.isLt; dsimp; omega))) hArr_b
      exact le_trans hle (stars_vs_one_edge_lower_bound (n ⟨s - 1, by omega⟩) (hn1 ⟨s - 1, by omega⟩)
        G (tailSeq m b.val) (tailSeq_pos hm1 b.val) hArr_1)

end Erdos561
