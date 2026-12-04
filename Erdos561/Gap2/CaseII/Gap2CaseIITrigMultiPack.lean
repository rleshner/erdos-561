module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiStage1Core

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

lemma tauAB_ge_of_UV_F' (c : CaseIICtx) (hk0 : c.k = 0)
    {z U V : ℕ} (hzS' : z ∈ c.S') (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hAn : z < countGe c.n U) (hBm : c.d + c.Δ - z < countGe c.m V) :
    countGe c.n U + countGe c.m V - (c.d + c.Δ) - 1 ≤ tauAB c.H (U - 1) (V - 1) := by
  let a0 := c.n.drop z; let b0 := c.m.drop (c.d + c.Δ - z)
  have hca : countGe a0 U = countGe c.n U - z := ns_countGe_drop_antitone c.hn.2.2 z U
  have hcb : countGe b0 V = countGe c.m V - (c.d + c.Δ - z) := ns_countGe_drop_antitone c.hm.2.2 _ V
  have ha0_ne : a0 ≠ [] := fun ha => by rw [ha] at hca; rw [show countGe [] U = 0 from rfl] at hca; omega
  have hb0_ne : b0 ≠ [] := fun hb => by rw [hb] at hcb; rw [show countGe [] V = 0 from rfl] at hcb; omega
  have hmem : (a0, b0) ∈ c.F' := by
    rw [CaseIICtx.F', mem_shiftFam_iff]
    refine ⟨⟨ha0_ne, hb0_ne⟩, z, hzS', 0, Nat.zero_le _,
      (dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))).symm, ?_⟩
    rw [hk0]; exact (dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))).symm
  have hz_le : z ≤ c.d + c.Δ := c.hS' z hzS'
  have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (c.hH_arr _ hmem) hU1 hV1 (by rw [hca]; omega) (by rw [hcb]; omega)
  rw [hca, hcb] at htau; omega

lemma le_headD_of_countGe_pos {s : List ℕ} (hs : IsValidSeq s) {u : ℕ} (h : 0 < countGe s u) :
    u ≤ s.headD 0 := by
  by_contra hgt; push Not at hgt
  cases hs_eq : s with
  | nil => exact hs.1 hs_eq
  | cons x xs =>
    rw [hs_eq, List.headD_cons] at hgt
    have h0 : countGe (x :: xs) u = 0 := by
      unfold countGe
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro y hy
      simp only [decide_eq_true_eq]
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · have hle : y ≤ x := by
          have ha := hs.2.2; rw [hs_eq, List.pairwise_cons] at ha; exact ha.1 y hy'
        omega
    rw [hs_eq] at h; omega

end

end Erdos561
