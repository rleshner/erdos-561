module

public import Erdos561.Gap3.Core.Gap3GlobalBounds
public import Erdos561.Gap3.Core.Gap3CaseIHelpers

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- For any `k` and any `Ks_sub` with `1 ≤ Δ_sub := w_sub + X.card`, the extracted family
`F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) k` has strictly smaller
`targetLFam` than `F := shiftFam n m d S k` (assuming `ellFam F 2 = D + 1`). -/
lemma targetLFam_shiftFam_extract_lt {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    {Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup)
    (hcomp_sub : ∀ K ∈ Ks_sub, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (hΔ_pos : 1 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) :
    targetLFam (shiftFam n m
      (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
      (finsetAdd S (achievableSet Ks_sub X)) k) <
    targetLFam (shiftFam n m d S k) := by
  set F := shiftFam n m d S k
  set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_sub + X.card
  set F_sub := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks_sub X)) k
  set F_full := shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k
  have hw_eq : (Ks_sub.map (fun K => K.card / 2)).sum = w_sub := by
    congr 1; refine List.map_congr_left (fun K hK => by
      have := oddDegDComp_card_eq (hcomp_sub K hK); omega)
  have hsub_full : F_sub ⊆ F_full := by
    apply shiftFam_mono_S
    intro z hz
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    refine mem_finsetAdd_iff.mpr ⟨x, hx, w, Finset.mem_range.mpr ?_, rfl⟩
    have := achievableSet_le_delta hnd_sub hw; rw [hw_eq] at this; omega
  have hle_full : targetLFam F_sub ≤ targetLFam F_full := by
    unfold targetLFam
    have hlen : lenFam F_sub ≤ lenFam F_full := Finset.sup_mono hsub_full
    calc ∑ j ∈ Finset.Icc 2 (lenFam F_sub + 1), ellFam F_sub j
        ≤ ∑ j ∈ Finset.Icc 2 (lenFam F_sub + 1), ellFam F_full j :=
          Finset.sum_le_sum (fun j _ => Finset.sup_mono hsub_full)
      _ ≤ ∑ j ∈ Finset.Icc 2 (lenFam F_full + 1), ellFam F_full j :=
          Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
            have := (Finset.mem_Icc.mp hj).2; omega⟩)
  have hL_full : targetLFam F_full = ∑ h ∈ Finset.Icc 1 (D + 1), (layerW F h - Δ) := by
    have h := targetLFam_shiftFam_full_shift hn hm d k hS Δ
    change targetLFam F_full = ∑ h ∈ Finset.Icc 1 (ellFam F 2), (layerW F h - Δ) at h
    rw [hell] at h; exact h
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ellFam F 2 = 0 := by simp [hemp, ellFam]
    omega
  have hW1_pos : 1 ≤ layerW F 1 := by
    obtain ⟨p, hp⟩ := hFne
    have hF := isValidFam_shiftFam hn hm d S k
    have h1 := isValidSeq_length_pos (hF p hp).1
    have h2 := isValidSeq_length_pos (hF p hp).2
    have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
    change p.1.length + p.2.length - 1 ≤ lenFam F at hle
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
  have hsum_add : (∑ h ∈ Finset.Icc 1 (D + 1), (layerW F h - Δ)) +
      (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ) = targetLFam F := by
    rw [← Finset.sum_add_distrib, targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S k) hell]
    exact Finset.sum_congr rfl (fun _ _ => by dsimp only [F]; omega)
  have hmin1_pos : 1 ≤ ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ := by
    have hmem : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun h => min (layerW F h) Δ) (fun _ _ => Nat.zero_le _) hmem
    omega
  omega

/-- **Case 0 (`T = ∅` on `Icc 1 D`)**: Whenever every layer `h ∈ Icc 1 D` drops by `Δ := w_tot + X.card`
and `layerW F (D + 1) ≤ e_const`, `hIH` closes immediately! -/
theorem gap3_case0_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_le : layerW (shiftFam n m d S k) (D + 1) ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hW_drop : ∀ h ∈ Finset.Icc 1 D,
      layerW (shiftFam n m d S k) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) k) h) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  have hw_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    cases Ks with
    | nil => exact absurd rfl hKne
    | cons K L =>
      simp only [List.map_cons, List.sum_cons]
      have := (hcomp K (List.mem_cons_self ..)).hge; omega
  exact selective_drop_IH_close hD hn hm hS hG hell hIH hnd hdisj (fun _ h => h) hcomp he_X
    hWtop_le hW_drop (targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd hcomp (by omega))

/-- **Selective-drop closure via `Ks.erase K_star`**: When `Ks' := Ks.erase K_star` still has
`1 ≤ w' + X.card`, `W_{D+1}(F) ≤ e_const'`, and every layer `1..D` drops by `Δ'`, `hIH` closes! -/
theorem gap3_caseII_erase_Kstar_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (K_star : Finset (Fin N))
    (hΔ'_pos : 1 ≤ ((Ks.erase K_star).map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hWtop_le : layerW (shiftFam n m d S k) (D + 1) ≤
      ((Ks.erase K_star).map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hW_drop : ∀ h ∈ Finset.Icc 1 D,
      layerW (shiftFam n m d S k) h ≤
        (((Ks.erase K_star).map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + (((Ks.erase K_star).map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet (Ks.erase K_star) X)) k) h) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  have hsub : (Ks.erase K_star).Sublist Ks := List.erase_sublist
  have hnd' : (Ks.erase K_star).Nodup := hnd.sublist hsub
  have hdisj' : (Ks.erase K_star).Pairwise Disjoint := hdisj.sublist hsub
  have hmem' : ∀ K ∈ Ks.erase K_star, K ∈ Ks := fun K hK => hsub.subset hK
  exact selective_drop_IH_close hD hn hm hS hG hell hIH hnd' hdisj' hmem' hcomp he_X
    hWtop_le hW_drop
    (targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd' (fun K hK => hcomp K (hmem' K hK)) hΔ'_pos)

/-- The set of trapped layers `h ∈ Icc 2 D` where `Δ + layerW F' h < layerW F h`. -/
noncomputable def trappedLayers (D Δ : ℕ) (F F' : Finset (List ℕ × List ℕ)) : Finset ℕ :=
  (Finset.Icc 2 D).filter (fun h => Δ + layerW F' h < layerW F h)

lemma mem_trappedLayers_iff {D Δ : ℕ} {F F' : Finset (List ℕ × List ℕ)} {h : ℕ} :
    h ∈ trappedLayers D Δ F F' ↔ h ∈ Finset.Icc 2 D ∧ Δ + layerW F' h < layerW F h := by
  simp [trappedLayers]

end Erdos561
