module

public import Erdos561.Gap2.CaseII.Gap2CaseIIDegPeel

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- **Zero-Offset Max-Degree Inductive Peel (`degree_peel_sum_zeroOffset`)**:
For any `H` arrowing `F' = shiftFam n m d' S' k` with `targetLFam F' < L_bound` and
`IH_shift L_bound`, any `1 ≤ M ≤ D`, and any `αf βf : ℕ → ℕ` such that for every
`h ∈ Icc (M + 1) D`: `αf h + βf h = h - 1` and `(αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))`:
`(∑ h ∈ Icc 1 M, layerW F' h) + ∑ h ∈ Icc (M + 1) D, tauAB H (αf h) (βf h) ≤ H.edgeSet.ncard`. -/
theorem degree_peel_sum_zeroOffset {N D M L_bound : ℕ}
    (hM1 : 1 ≤ M) (_hMD : M ≤ D)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hspec : ∀ h ∈ Finset.Icc (M + 1) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
      ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) ≤ H.edgeSet.ncard := by
  have bound := degree_peel_sum_skip_one (D := D + 1) (s := D + 1) hM1 (by omega) le_rfl
    hn hm hS' hH hIH hLlt αf βf (by simpa using hspec) (by simp)
  simpa using bound

/-- `countGe (dropSeqIter l c) u = countGe l (u + c)` for `1 ≤ u`. -/
lemma caseII_countGe_dropSeqIter (l : List ℕ) (c u : ℕ) (hu : 1 ≤ u) :
    countGe (dropSeqIter l c) u = countGe l (u + c) :=
  countGe_dropSeqIter l c u hu

/-- Exact `k`-shift layer identity:
`layerW (shiftFam n m d S k) h = layerW (shiftFam n m d S 0) (h + k)` for every `1 ≤ h`. -/
lemma layerW_shiftFam_k_eq {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} {h : ℕ} (hh : 1 ≤ h) :
    layerW (shiftFam n m d S k) h = layerW (shiftFam n m d S 0) (h + k) := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    rw [← step2Fam_shiftFam, layerW_step2Fam (isValidFam_shiftFam hn hm d S k) hh,
      ih (by omega : 1 ≤ h + 1)]
    congr 1
    omega

end Erdos561
