module

public import Erdos561.Engine.ShiftFamExtract

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- For `Ks = [K_star]` (`Δ = w* + r`), if `1 ≤ A`, `1 ≤ B`, `Δ < A + B - 1`, and NO
`y ∈ achievableSet [K_star] X` satisfies `y < A ∧ Δ - y < B`, then
`r < A ∧ A ≤ w* ∧ r < B ∧ B ≤ w*`. -/
theorem single_K_trapped_bounds {N : ℕ} {K_star X : Finset (Fin N)}
    {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hgt : K_star.card / 2 + X.card < A + B - 1)
    (hno : ∀ y ∈ achievableSet [K_star] X, y < A → K_star.card / 2 + X.card - y < B → False) :
    X.card < A ∧ A ≤ K_star.card / 2 ∧ X.card < B ∧ B ≤ K_star.card / 2 := by
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  have hmem_low : ∀ z, z ≤ r → z ∈ achievableSet [K_star] X := fun z hz => by
    unfold achievableSet
    refine Finset.mem_biUnion.mpr ⟨0, ?_, Finset.mem_image.mpr ⟨z, Finset.mem_range.mpr (by omega), by omega⟩⟩
    exact Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
  have hmem_hi : ∀ z, z ≤ r → w_star + z ∈ achievableSet [K_star] X := fun z hz => by
    unfold achievableSet
    refine Finset.mem_biUnion.mpr ⟨w_star, ?_, Finset.mem_image.mpr ⟨z, Finset.mem_range.mpr (by omega), rfl⟩⟩
    refine Finset.mem_image.mpr ⟨({K_star} : Finset (Finset (Fin N))),
      Finset.mem_powerset.mpr (fun K hK => by simp at hK ⊢; exact hK), by simp [w_star]⟩
  have hrA : r < A := by
    by_contra hle; push Not at hle
    exact hno (A - 1) (hmem_low (A - 1) (by omega)) (by omega) (by omega)
  have hrB : r < B := by
    by_contra hle; push Not at hle
    exact hno (w_star + (r + 1 - B)) (hmem_hi (r + 1 - B) (by omega)) (by omega) (by omega)
  have hAw : A ≤ w_star := by
    by_contra hgt'; push Not at hgt'
    exact hno w_star (by simpa using hmem_hi 0 (Nat.zero_le r)) (by omega) (by omega)
  have hBw : B ≤ w_star := by
    by_contra hgt'; push Not at hgt'
    exact hno r (hmem_low r le_rfl) (by omega) (by omega)
  exact ⟨hrA, hAw, hrB, hBw⟩

end Erdos561
