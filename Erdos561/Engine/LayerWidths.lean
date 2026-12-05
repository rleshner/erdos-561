module
public import Erdos561.Engine.SimFamily

public section

open SimpleGraph Finset
open scoped Classical
namespace Erdos561

lemma isValidFam_singleton {p : List ℕ × List ℕ} (hp : IsValidSeq p.1 ∧ IsValidSeq p.2) :
    IsValidFam {p} := by
  simpa [IsValidFam] using hp

/-- A layer contains at least `i` rows precisely when row `i + 1` reaches its height. -/
lemma le_layerW_iff {F : Finset (List ℕ × List ℕ)} (valid : IsValidFam F) {h i : ℕ}
    (hh : 1 ≤ h) (hi : 1 ≤ i) : i ≤ layerW F h ↔ h ≤ ellFam F (i + 1) := by
  let rows := (Icc 2 (lenFam F + 1)).filter (fun j => h ≤ ellFam F j)
  change i ≤ rows.card ↔ _
  constructor
  · intro width
    by_contra! short
    have sub : rows ⊆ Icc 2 i := by
      intro j hj
      obtain ⟨range, hj⟩ := mem_filter.mp hj
      refine mem_Icc.mpr ⟨(mem_Icc.mp range).1, ?_⟩
      by_contra! gt
      have := ellFam_antitone valid (by omega : 2 ≤ i + 1) (show i + 1 ≤ j from gt)
      omega
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    omega
  · intro reaches
    have limit : i + 1 ≤ lenFam F + 1 := by
      by_contra! out
      have := ellFam_eq_zero_of_gt out
      omega
    have sub : Icc 2 (i + 1) ⊆ rows := fun j hj =>
      let ⟨lo, hi'⟩ := mem_Icc.mp hj
      mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, hi'.trans limit⟩, reaches.trans (ellFam_antitone valid lo hi')⟩
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    omega

/-- A family's width at a positive height is the largest width of any of its pairs. -/
lemma layerW_eq_sup_singleton {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (h : ℕ) (hh : 1 ≤ h) :
    layerW F h = F.sup (fun p => layerW ({p} : Finset (List ℕ × List ℕ)) h) := by
  apply eq_of_forall_le_iff
  intro i
  cases i with
  | zero => simp
  | succ i =>
    rw [le_layerW_iff hF hh (Nat.succ_pos i), Finset.le_sup_iff (Nat.succ_pos i)]
    unfold ellFam
    rw [Finset.le_sup_iff hh]
    apply exists_congr
    intro p
    apply and_congr_right
    intro hp
    rw [le_layerW_iff (isValidFam_singleton (hF p hp)) hh (Nat.succ_pos i)]
    simp [ellFam]

/-- Removing one from each row moves every positive layer up by one. -/
lemma layerW_step2Fam {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) {h : ℕ} (hh : 1 ≤ h) :
    layerW (step2Fam F) h = layerW F (h + 1) := by
  apply eq_of_forall_le_iff
  intro i
  cases i with
  | zero => simp
  | succ i =>
    rw [le_layerW_iff (isValidFam_step2Fam hF) hh (Nat.succ_pos i),
      le_layerW_iff hF (Nat.succ_pos h) (Nat.succ_pos i),
      ellFam_step2Fam_eq_sub_one hF (by omega)]
    omega

/-- Translating all row indices by `t` removes exactly the first `t` units of each layer width. -/
lemma layerW_of_shifted_rows {F F' : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hF' : IsValidFam F')
    {t : ℕ} (rows : ∀ i, 2 ≤ i → ellFam F' i = ellFam F (i + t)) {h : ℕ} (hh : 1 ≤ h) :
    layerW F' h = layerW F h - t := by
  apply eq_of_forall_le_iff
  intro i
  cases i with
  | zero => simp
  | succ i =>
    have test := le_layerW_iff hF (i := i + 1 + t) hh (by omega)
    rw [le_layerW_iff hF' hh (Nat.succ_pos i), rows _ (by omega),
      show i + 1 + 1 + t = i + 1 + t + 1 by omega, ← test]
    omega

lemma layerW_eq_zero_of_ellFam_lt {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) {h : ℕ}
    (hlt : ellFam F 2 < h) : layerW F h = 0 := by
  have := le_layerW_iff hF (i := 1) (by omega : 1 ≤ h) le_rfl
  change (1 ≤ layerW F h ↔ h ≤ ellFam F 2) at this
  omega

/-- The shifted target is the sum of the remaining widths at the original layer heights. -/
theorem targetLFam_of_shifted_rows {F F' : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hF' : IsValidFam F')
    {t : ℕ} (rows : ∀ i, 2 ≤ i → ellFam F' i = ellFam F (i + t)) :
    targetLFam F' = ∑ h ∈ Icc 1 (ellFam F 2), (layerW F h - t) := by
  have cap : ellFam F' 2 ≤ ellFam F 2 := by
    rw [rows 2 le_rfl]
    exact ellFam_antitone hF le_rfl (Nat.le_add_right ..)
  rw [targetLFam_eq_sum_layerW hF']
  calc ∑ h ∈ Icc 1 (ellFam F' 2), layerW F' h = ∑ h ∈ Icc 1 (ellFam F 2), layerW F' h :=
        Finset.sum_subset (Finset.Icc_subset_Icc le_rfl cap) (fun h hh out =>
          layerW_eq_zero_of_ellFam_lt hF' (by
            by_contra! le
            exact out (mem_Icc.mpr ⟨(mem_Icc.mp hh).1, le⟩)))
    _ = _ := sum_congr rfl (fun h hh => layerW_of_shifted_rows hF hF' rows (mem_Icc.mp hh).1)

/-- A prefix of the layer widths is bounded by the full target. -/
lemma sum_layerW_Icc_le_targetLFam {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (D : ℕ) :
    ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ targetLFam F := by
  rw [targetLFam_eq_sum_layerW hF]
  rcases le_total D (ellFam F 2) with inside | beyond
  · exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl inside)
  · apply le_of_eq (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl beyond) ?_).symm
    intro h hh outside
    apply layerW_eq_zero_of_ellFam_lt hF
    by_contra! le
    exact outside (mem_Icc.mpr ⟨(mem_Icc.mp hh).1, le⟩)

end Erdos561
