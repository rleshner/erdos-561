module

public import Erdos561.Gap2.Core.Gap2Tools
public import Erdos561.Gap2.CaseII.Gap2CaseIIPeelCore

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma excessAbove_drop_le_sum {b : List ℕ} (hb_anti : List.Pairwise (· ≥ ·) b)
    (W M : ℕ) (J : Finset (Fin b.length)) (hJ : (b.drop W).length ≤ J.card) :
    excessAbove (b.drop W) M ≤ ∑ i ∈ J, (b[i] - M) := by
  let D := b.headD 0
  have hmax_b : ∀ x ∈ b, x ≤ D := by
    cases b with
    | nil => intro x hx; cases hx
    | cons hd tl =>
      intro x hx; simp only [D, List.headD_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_rfl
      · exact (List.pairwise_cons.mp hb_anti).1 x hmem
  have hmax_drop : ∀ x ∈ b.drop W, x ≤ D := fun x hx => hmax_b x (List.mem_of_mem_drop hx)
  rw [excessAbove_eq_sum_countGe (b.drop W) M D hmax_drop]
  have hrhs : ∑ i ∈ J, (b[i] - M) =
      ∑ h ∈ Finset.Icc (M + 1) D, (J.filter (fun i : Fin b.length => h ≤ b[i])).card := by
    have hper : ∀ i ∈ J, b[i] - M =
        ∑ h ∈ Finset.Icc (M + 1) D, (if h ≤ b[i] then 1 else 0) := fun i _ => by
      have hiD : b[i] ≤ D := hmax_b _ (List.getElem_mem _)
      rw [Finset.sum_boole, Nat.cast_id]
      have heq : (Finset.Icc (M + 1) D).filter (fun h => h ≤ b[i]) = Finset.Icc (M + 1) b[i] := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [heq, Nat.card_Icc]; omega
    calc ∑ i ∈ J, (b[i] - M)
        = ∑ i ∈ J, ∑ h ∈ Finset.Icc (M + 1) D, (if h ≤ b[i] then 1 else 0) :=
            Finset.sum_congr rfl hper
      _ = ∑ h ∈ Finset.Icc (M + 1) D, ∑ i ∈ J, (if h ≤ b[i] then 1 else 0) := Finset.sum_comm
      _ = ∑ h ∈ Finset.Icc (M + 1) D, (J.filter (fun i : Fin b.length => h ≤ b[i])).card := by
            refine Finset.sum_congr rfl (fun h _ => ?_); rw [Finset.sum_boole, Nat.cast_id]
  rw [hrhs]
  refine Finset.sum_le_sum (fun h _ => ?_)
  rw [ns_countGe_drop_antitone hb_anti W h, countGe_eq_card_fin]
  have hpart : (Finset.univ.filter (fun i : Fin b.length => h ≤ b[i])).card ≤
      (J.filter (fun i : Fin b.length => h ≤ b[i])).card + (Finset.univ \ J).card := by
    have hsub : Finset.univ.filter (fun i : Fin b.length => h ≤ b[i]) ⊆
        (J.filter (fun i : Fin b.length => h ≤ b[i])) ∪ (Finset.univ \ J) := by
      intro i hi
      by_cases hiJ : i ∈ J
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiJ, (Finset.mem_filter.mp hi).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiJ⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
  have hcompl : (Finset.univ \ J).card + J.card = b.length := by
    simpa [Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
  rw [List.length_drop] at hJ
  omega

end Erdos561
