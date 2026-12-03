module

public import Erdos561.Gap3.Core.Gap3CaseII

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- If the multi-component case does not give the edge bound, a trapped layer remains
for the full list and after erasing any component that preserves the top-width bound. -/
theorem gap3_caseII_multi_K_dispatch {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hlen : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S k) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hres : ∀ (h_trap : ℕ), h_trap ∈ Finset.Icc 1 D →
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) k) h_trap <
        layerW (shiftFam n m d S k) h_trap →
      (∀ K ∈ Ks, layerW (shiftFam n m d S k) (D + 1) ≤
          ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
        ∃ h' ∈ Finset.Icc 1 D,
          (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
            layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet (Ks.erase K) X)) k) h' <
            layerW (shiftFam n m d S k) h') →
      targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S k
  have hKne : Ks ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hWtop_le : layerW F (D + 1) ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
    have h3 : 3 * layerW F (D + 1) ≤ D * layerW F (D + 1) := Nat.mul_le_mul_right _ hD
    omega
  by_cases hT0 : ∀ h ∈ Finset.Icc 1 D,
      layerW F h ≤ ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) k) h
  · exact gap3_case0_close hD hn hm hS hG hell hIH Ks hnd hdisj hKne hcomp X he_X hWtop_le hT0
  · push Not at hT0
    obtain ⟨h_trap, htrap_mem, htrap_gt⟩ := hT0
    by_cases hErase : ∃ K ∈ Ks,
        layerW F (D + 1) ≤ ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum ∧
        ∀ h' ∈ Finset.Icc 1 D,
          layerW F h' ≤ (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
            layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet (Ks.erase K) X)) k) h'
    · obtain ⟨K, hKmem, hKWtop, hKT0⟩ := hErase
      have hΔ'_pos : 1 ≤ ((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card := by
        have her_len : 1 ≤ (Ks.erase K).length := by have := List.length_erase_of_mem hKmem; omega
        obtain ⟨K2, hK2⟩ : ∃ K2, K2 ∈ Ks.erase K := List.exists_mem_of_length_pos (by omega)
        have hge2 := (hcomp K2 (List.mem_of_mem_erase hK2)).hge
        have hle2 : (K2.card - 1) / 2 ≤ ((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨K2, hK2, rfl⟩)
        omega
      exact gap3_caseII_erase_Kstar_close hD hn hm hS hG hell hIH Ks hnd hdisj hcomp X he_X K
        hΔ'_pos hKWtop hKT0
    · push Not at hErase
      exact hres h_trap htrap_mem htrap_gt hErase

end Erdos561
