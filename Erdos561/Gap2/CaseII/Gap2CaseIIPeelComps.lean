module

public import Erdos561.Gap2.Arith.Gap2CaseIIPeelCompsArith
public import Erdos561.Gap2.Core.Gap2SymmGrid
public import Erdos561.Gap2.CaseII.Gap2CaseIIRemW

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma layerW_drop_single_comp_le {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (K : Finset (Fin N)) {h : ℕ} (hh : 1 ≤ h)
    (hge : 2 * (K.card / 2) ≤ layerW (shiftFam n m d S k) h) :
    layerW (shiftFam n m d S k) h ≤ (K.card / 2) +
      layerW (shiftFam n m (d + K.card / 2) (finsetAdd S (achievableSet [K] ∅)) k) h := by
  set w := K.card / 2
  by_cases hpos : layerW (shiftFam n m d S k) h = 0
  · omega
  obtain ⟨x, hxS, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV hn hm hS hh (by omega : 1 ≤ layerW (shiftFam n m d S k) h)
  have hx_le := hS x hxS
  have hS1 : ∀ z ∈ finsetAdd S (achievableSet [K] ∅), z ≤ d + w := by
    intro z hz
    rcases (mem_finsetAdd_iff ..).mp hz with ⟨a, ha, b, hb, rfl⟩
    have ha_le := hS a ha
    have hb_le := achievableSet_le_delta (Ks := [K]) (List.nodup_singleton K) (X := ∅) hb
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.card_empty] at hb_le
    omega
  have h0_ach : 0 ∈ achievableSet [K] (∅ : Finset (Fin N)) :=
    (mem_achievableSet_iff ..).mpr ⟨∅, Finset.empty_subset _, 0, le_rfl, by simp⟩
  have hw_ach : w ∈ achievableSet [K] (∅ : Finset (Fin N)) :=
    (mem_achievableSet_iff ..).mpr ⟨{K}, by simp, 0, le_rfl, by simp [w]⟩
  by_cases hred : x + w < countGe n U
  · have hmem : x + w ∈ finsetAdd S (achievableSet [K] ∅) :=
      (mem_finsetAdd_iff ..).mpr ⟨x, hxS, w, hw_ach, rfl⟩
    have hge1 := layerW_shiftFam_ge_of_UV hn hm hS1 hmem hh hU1 hV1 hUV hred (by omega)
    omega
  · have hblue : d + w - x < countGe m V := by omega
    have hmem : x ∈ finsetAdd S (achievableSet [K] ∅) :=
      (mem_finsetAdd_iff ..).mpr ⟨x, hxS, 0, h0_ach, add_zero x⟩
    have hge1 := layerW_shiftFam_ge_of_UV hn hm hS1 hmem hh hU1 hV1 hUV hAn hblue
    omega

private lemma targetLFam_shiftFam_single_comp_le {N : ℕ} {n m : List ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (K : Finset (Fin N)) :
    targetLFam (shiftFam n m (d + K.card / 2) (finsetAdd S (achievableSet [K] ∅)) k) ≤
      targetLFam (shiftFam n m d S k) := by
  have hsub : finsetAdd S (achievableSet [K] ∅) ⊆ finsetAdd S (Finset.range (K.card / 2 + 1)) := by
    intro z hz
    rcases (mem_finsetAdd_iff ..).mp hz with ⟨a, ha, b, hb, rfl⟩
    have hb_le := achievableSet_le_delta (Ks := [K]) (List.nodup_singleton K) (X := ∅) hb
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.card_empty] at hb_le
    exact (mem_finsetAdd_iff ..).mpr ⟨a, ha, b, Finset.mem_range.mpr (by omega), rfl⟩
  have hmono : shiftFam n m (d + K.card / 2) (finsetAdd S (achievableSet [K] ∅)) k ⊆
      shiftFam n m (d + K.card / 2) (finsetAdd S (Finset.range (K.card / 2 + 1))) k :=
    shiftFam_mono_S hsub
  have hle_full : targetLFam (shiftFam n m (d + K.card / 2) (finsetAdd S (achievableSet [K] ∅)) k) ≤
      targetLFam (shiftFam n m (d + K.card / 2) (finsetAdd S (Finset.range (K.card / 2 + 1))) k) := by
    set F1 := shiftFam n m (d + K.card / 2) (finsetAdd S (achievableSet [K] ∅)) k
    set F2 := shiftFam n m (d + K.card / 2) (finsetAdd S (Finset.range (K.card / 2 + 1))) k
    have hlen : lenFam F1 ≤ lenFam F2 := Finset.sup_mono hmono
    rw [targetLFam_eq_sum_of_ge (M := lenFam F2 + 1) (by omega),
        targetLFam_eq_sum_of_ge (M := lenFam F2 + 1) le_rfl]
    exact Finset.sum_le_sum (fun r _ => Finset.sup_mono hmono)
  exact le_trans hle_full (targetLFam_shiftFam_full_shift_le hn hm hS (K.card / 2))

lemma sum_range_getD_eq_map_sum {α : Type*} (l : List α) (dflt : α) (f : α → ℕ) :
    ∑ i ∈ Finset.range l.length, f (l.getD i dflt) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih]

private lemma greedy_comp_peel_exists {N M L_bound : ℕ}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {k : ℕ}
    (hIH : IH_shift_le k L_bound) (eF : Finset (Fin N) → ℕ) :
    ∀ (t r_top : ℕ) (Ks : List (Finset (Fin N))),
      Ks.length + r_top = t → r_top ≤ M → Ks.Nodup → Ks.Pairwise Disjoint →
      ∀ (H₀ : SimpleGraph (Fin N)) (d₀ : ℕ) (S₀ : Finset ℕ),
        (∀ x ∈ S₀, x ≤ d₀) → ArrowsFam H₀ (shiftFam n m d₀ S₀ k) →
        targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
        (∀ K ∈ Ks, (inducedOn H₀ K).edgeSet.ncard = M * (K.card / 2) + eF K) →
        ∃ (c : ℕ → ℕ), (∑ j ∈ Finset.range Ks.length, c j) ≤ r_top ∧
          ∀ m' ≤ Ks.length,
            (∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h) +
              (∑ i ∈ Finset.range m',
                ((M - r_top + ∑ j ∈ Finset.range (i + 1), c j) * ((Ks.getD i ∅).card / 2) +
                  eF (Ks.getD i ∅))) ≤
            (∑ j ∈ Finset.range m', c j * (2 * ((Ks.getD j ∅).card / 2) - 1)) + H₀.edgeSet.ncard := by
  intro t
  induction t with
  | zero =>
    intro r_top Ks ht _ _ _ H₀ d₀ S₀ _ _ _ _
    have hK0 : Ks = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hr0 : r_top = 0 := by omega
    subst hK0 hr0
    exact ⟨fun _ => 0, by simp, fun m' hm' => by
      have hm0 : m' = 0 := by simp at hm'; omega
      subst hm0; simp⟩
  | succ t ih =>
    intro r_top Ks ht hr_le hnd hdisj H₀ d₀ S₀ hS₀ hH₀ hLlt hKedges
    cases Ks with
    | nil =>
      refine ⟨fun _ => 0, by simp, fun m' hm' => ?_⟩
      have hm0 : m' = 0 := by simp at hm'; omega
      subst hm0
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add]
      exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) r_top)
        (hIH le_rfl hn hm hS₀ hH₀ hLlt)
    | cons K L =>
      by_cases hr0 : r_top = 0
      · subst hr0
        refine ⟨fun _ => 0, by simp, fun m' hm' => ?_⟩
        simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, zero_add,
          Nat.sub_zero, Finset.sum_const_zero, add_zero, zero_mul]
        have hdel := delIntEdgesList_edges_sum H₀ (K :: L) hdisj
        have hsum_le : ∑ i ∈ Finset.range m',
              (M * (((K :: L).getD i ∅).card / 2) + eF ((K :: L).getD i ∅)) ≤
            ((K :: L).map (fun C => (inducedOn H₀ C).edgeSet.ncard)).sum := by
          calc ∑ i ∈ Finset.range m',
                (M * (((K :: L).getD i ∅).card / 2) + eF ((K :: L).getD i ∅))
              ≤ ∑ i ∈ Finset.range (K :: L).length,
                  (M * (((K :: L).getD i ∅).card / 2) + eF ((K :: L).getD i ∅)) :=
                Finset.sum_le_sum_of_subset (Finset.range_mono hm')
            _ = ∑ i ∈ Finset.range (K :: L).length, (inducedOn H₀ ((K :: L).getD i ∅)).edgeSet.ncard := by
                refine Finset.sum_congr rfl (fun i hi => ?_)
                have hilt : i < (K :: L).length := Finset.mem_range.mp hi
                have hget : (K :: L).getD i ∅ = (K :: L)[i]'hilt := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]; rfl
                rw [hget]; exact (hKedges _ (List.getElem_mem hilt)).symm
            _ = ((K :: L).map (fun C => (inducedOn H₀ C).edgeSet.ncard)).sum :=
                sum_range_getD_eq_map_sum (K :: L) ∅ (fun C => (inducedOn H₀ C).edgeSet.ncard)
        omega
      · set wK := K.card / 2
        by_cases hpeel : 2 * wK ≤ layerW (shiftFam n m d₀ S₀ k) r_top
        · have hndL : L.Nodup := (List.nodup_cons.mp hnd).2
          have hdisjK : ∀ C ∈ L, Disjoint K C := (List.pairwise_cons.mp hdisj).1
          have hdisjL : L.Pairwise Disjoint := (List.pairwise_cons.mp hdisj).2
          set H₁ := delIntEdges H₀ K
          set d₁ := d₀ + wK
          set S₁ := finsetAdd S₀ (achievableSet [K] ∅)
          have hS₁ : ∀ x ∈ S₁, x ≤ d₁ := fun x hx => by
            rcases (mem_finsetAdd_iff ..).mp hx with ⟨a, ha, b, hb, rfl⟩
            have ha_le := hS₀ a ha
            have hb_le := achievableSet_le_delta (Ks := [K]) (List.nodup_singleton K) (X := ∅) hb
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.card_empty] at hb_le
            omega
          have hH₁_arr : ArrowsFam H₁ (shiftFam n m d₁ S₁ k) := by
            have hraw := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS₀ hH₀ [K]
              (List.nodup_singleton K) (List.pairwise_singleton _ _) ∅
            dsimp only at hraw
            have hH1_eq : deleteVertsEdges (delIntEdgesList H₀ [K]) ∅ = H₁ := by
              ext x y; simp [H₁, deleteVertsEdges, delIntEdgesList]
            simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Finset.card_empty, hH1_eq] using hraw
          have hL₁_lt : targetLFam (shiftFam n m d₁ S₁ k) < L_bound :=
            lt_of_le_of_lt (targetLFam_shiftFam_single_comp_le hn hm hS₀ K) hLlt
          have hKedges₁ : ∀ C ∈ L, (inducedOn H₁ C).edgeSet.ncard = M * (C.card / 2) + eF C := fun C hC => by
            dsimp only [H₁]
            rw [inducedOn_delIntEdges_of_disjoint H₀ (hdisjK C hC)]
            exact hKedges C (List.mem_cons_of_mem _ hC)
          have he_split : H₀.edgeSet.ncard = M * wK + eF K + H₁.edgeSet.ncard := by
            have h1 := delIntEdgesList_edges_sum H₀ [K] (List.pairwise_singleton _ _)
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, delIntEdgesList] at h1
            rw [hKedges K (List.mem_cons_self ..)] at h1; exact h1
          have hdrop : ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h ≤
              r_top * wK + ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₁ S₁ k) h := by
            calc ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h
                ≤ ∑ h ∈ Finset.Icc 1 r_top, (wK + layerW (shiftFam n m d₁ S₁ k) h) := by
                  refine Finset.sum_le_sum (fun h hh => ?_)
                  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
                  have hhr : h ≤ r_top := (Finset.mem_Icc.mp hh).2
                  have hant := layerW_shiftFam_antitone (k := k) hn hm hS₀ hh1 hhr
                  exact layerW_drop_single_comp_le hn hm hS₀ K hh1 (le_trans hpeel hant)
              _ = r_top * wK + ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₁ S₁ k) h := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
                  have : r_top + 1 - 1 = r_top := by omega
                  rw [this]
          obtain ⟨c', hc'_sum, hc'_pre⟩ := ih r_top L (by simp at ht; omega) hr_le hndL hdisjL
            H₁ d₁ S₁ hS₁ hH₁_arr hL₁_lt hKedges₁
          let c : ℕ → ℕ := fun j => if j = 0 then 0 else c' (j - 1)
          have hc_sum_eq : ∀ a : ℕ, ∑ j ∈ Finset.range (a + 1), c j = ∑ j ∈ Finset.range a, c' j := by
            intro a; induction a with
            | zero => simp [c]
            | succ a iha => rw [Finset.sum_range_succ, iha, Finset.sum_range_succ]; simp [c]
          refine ⟨c, by rw [List.length_cons, hc_sum_eq]; exact hc'_sum, fun m' hm' => ?_⟩
          cases m' with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add]
            exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) r_top)
              (hIH le_rfl hn hm hS₀ hH₀ hLlt)
          | succ m₁ =>
            have hih_m₁ := hc'_pre m₁ (by simp at hm'; omega)
            have hsum_lhs : ∑ i ∈ Finset.range (m₁ + 1),
                  ((M - r_top + ∑ j ∈ Finset.range (i + 1), c j) * (((K :: L).getD i ∅).card / 2) +
                    eF ((K :: L).getD i ∅)) =
                ((M - r_top) * wK + eF K) +
                ∑ i ∈ Finset.range m₁,
                  ((M - r_top + ∑ j ∈ Finset.range (i + 1), c' j) * ((L.getD i ∅).card / 2) +
                    eF (L.getD i ∅)) := by
              rw [Finset.sum_range_succ']
              simp only [List.getD_cons_zero, List.getD_cons_succ, c, wK]
              have h0 : ∑ j ∈ Finset.range 1, (if j = 0 then 0 else c' (j - 1)) = 0 := by simp
              rw [h0, add_zero, add_comm]; congr 1
              refine Finset.sum_congr rfl (fun i _ => ?_); rw [hc_sum_eq (i + 1)]
            have hsum_rhs : ∑ j ∈ Finset.range (m₁ + 1), c j * (2 * (((K :: L).getD j ∅).card / 2) - 1) =
                ∑ j ∈ Finset.range m₁, c' j * (2 * ((L.getD j ∅).card / 2) - 1) := by
              rw [Finset.sum_range_succ']
              simp only [c, ↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel, List.getD_cons_succ]
              refine Finset.sum_congr rfl (fun j _ => by simp)
            rw [hsum_lhs, hsum_rhs]
            have hMmul : r_top * wK + (M - r_top) * wK = M * wK := by
              rw [← add_mul, Nat.add_sub_of_le hr_le]
            omega
        · obtain ⟨c', hc'_sum, hc'_pre⟩ := ih (r_top - 1) (K :: L) (by omega) (by omega) hnd hdisj
            H₀ d₀ S₀ hS₀ hH₀ hLlt hKedges
          let c : ℕ → ℕ := fun j => if j = 0 then c' 0 + 1 else c' j
          have hc_sum_pos : ∀ a : ℕ, 1 ≤ a →
              ∑ j ∈ Finset.range a, c j = (∑ j ∈ Finset.range a, c' j) + 1 := by
            intro a ha
            cases a with
            | zero => omega
            | succ a' =>
              rw [Finset.sum_range_succ', Finset.sum_range_succ']
              have hrest : ∑ x ∈ Finset.range a', c (x + 1) = ∑ x ∈ Finset.range a', c' (x + 1) :=
                Finset.sum_congr rfl (fun x _ => by simp [c])
              rw [hrest]; simp [c]; omega
          refine ⟨c, by rw [List.length_cons, hc_sum_pos _ (by omega)]; rw [List.length_cons] at hc'_sum; omega,
            fun m' hm' => ?_⟩
          cases m' with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add]
            exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) r_top)
              (hIH le_rfl hn hm hS₀ hH₀ hLlt)
          | succ m₁ =>
            have hih_m₁ := hc'_pre (m₁ + 1) hm'
            have hsplit_W : ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h =
                (∑ h ∈ Finset.Icc 1 (r_top - 1), layerW (shiftFam n m d₀ S₀ k) h) +
                  layerW (shiftFam n m d₀ S₀ k) r_top := by
              have hu : Finset.Icc 1 r_top = insert r_top (Finset.Icc 1 (r_top - 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hu, Finset.sum_insert (by simp; omega), add_comm]
            have hsum_lhs : ∑ i ∈ Finset.range (m₁ + 1),
                  ((M - r_top + ∑ j ∈ Finset.range (i + 1), c j) * (((K :: L).getD i ∅).card / 2) +
                    eF ((K :: L).getD i ∅)) =
                ∑ i ∈ Finset.range (m₁ + 1),
                  ((M - (r_top - 1) + ∑ j ∈ Finset.range (i + 1), c' j) * (((K :: L).getD i ∅).card / 2) +
                    eF ((K :: L).getD i ∅)) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [hc_sum_pos (i + 1) (by omega)]
              have hcoeff : M - r_top + ((∑ j ∈ Finset.range (i + 1), c' j) + 1) =
                  M - (r_top - 1) + ∑ j ∈ Finset.range (i + 1), c' j := by omega
              rw [hcoeff]
            have hsum_rhs : ∑ j ∈ Finset.range (m₁ + 1), c j * (2 * (((K :: L).getD j ∅).card / 2) - 1) =
                (∑ j ∈ Finset.range (m₁ + 1), c' j * (2 * (((K :: L).getD j ∅).card / 2) - 1)) +
                  (2 * wK - 1) := by
              rw [Finset.sum_range_succ', Finset.sum_range_succ']
              have hrest : ∑ x ∈ Finset.range m₁, c (x + 1) * (2 * (((K :: L).getD (x + 1) ∅).card / 2) - 1) =
                  ∑ x ∈ Finset.range m₁, c' (x + 1) * (2 * (((K :: L).getD (x + 1) ∅).card / 2) - 1) :=
                Finset.sum_congr rfl (fun x _ => by simp [c])
              rw [hrest]; simp only [c, ↓reduceIte, List.getD_cons_zero, wK]; ring
            rw [hsplit_W, hsum_lhs, hsum_rhs]; omega

private lemma sort_comps_by_halfCard {N : ℕ} (Ks : List (Finset (Fin N))) :
    ∃ Ks' : List (Finset (Fin N)),
      Ks'.Perm Ks ∧ Ks'.Pairwise (fun K₁ K₂ => K₁.card / 2 ≤ K₂.card / 2) := by
  let r : Finset (Fin N) → Finset (Fin N) → Bool := fun K₁ K₂ => decide (K₁.card / 2 ≤ K₂.card / 2)
  refine ⟨Ks.mergeSort r, List.mergeSort_perm Ks r, ?_⟩
  have hp := List.pairwise_mergeSort (le := r)
    (fun a b c hab hbc => by simp only [r, decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by simp only [r, Bool.or_eq_true, decide_eq_true_eq]; omega) Ks
  exact hp.imp (fun h => by simpa [r] using h)

/-- Sort the disjoint components by weight and peel at a cutoff `r ≤ M`.
One choice of counts `c` certifies the inequality for every prefix of the sorted list. -/
theorem sorted_component_peel {N M r L_bound : ℕ} {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hH : ArrowsFam H (shiftFam n m d S k))
    (hIH : IH_shift_le k L_bound) (hL : targetLFam (shiftFam n m d S k) < L_bound)
    (hr : r ≤ M) {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (eF : Finset (Fin N) → ℕ)
    (hedges : ∀ K ∈ Ks, (inducedOn H K).edgeSet.ncard = M * (K.card / 2) + eF K) :
    ∃ (L : List (Finset (Fin N))) (c : ℕ → ℕ), L.Perm Ks ∧
      (∀ i j : ℕ, i ≤ j → j < L.length → (L.getD i ∅).card / 2 ≤ (L.getD j ∅).card / 2) ∧
      (∑ j ∈ range L.length, c j) ≤ r ∧
      ∀ p ≤ L.length,
        (∑ h ∈ Icc 1 r, layerW (shiftFam n m d S k) h) +
          (∑ i ∈ range p, ((M - r + ∑ j ∈ range (i + 1), c j) * ((L.getD i ∅).card / 2) +
            eF (L.getD i ∅))) ≤
          (∑ j ∈ range p, c j * (2 * ((L.getD j ∅).card / 2) - 1)) + H.edgeSet.ncard := by
  obtain ⟨L, perm, sorted⟩ := sort_comps_by_halfCard Ks
  obtain ⟨c, hc, hprefix⟩ := greedy_comp_peel_exists hn hm hIH eF (L.length + r) r L rfl hr
    (perm.nodup_iff.mpr hnd) ((perm.pairwise_iff (fun {_ _} h => Disjoint.symm h)).mpr hdisj)
    H d S hS hH hL (fun K hK => hedges K (perm.mem_iff.mp hK))
  refine ⟨L, c, perm, ?_, hc, hprefix⟩
  intro i j hij hj
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hi := hlt.trans hj
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] using
      (List.pairwise_iff_getElem.mp sorted i j hi hj hlt)

/-- Base `M ≥ 3`, `α₀ = 1`:
`(∑ h ∈ Icc 1 M, layerW F₀ h) + tauAB H₀ 1 (M - 1) ≤ e(H₀) + (if M = 3 then 1 else M / 2 + 1)`. -/
theorem peel_to_M_base_alpha1 {N M L_bound : ℕ} (hM3 : 3 ≤ M)
    {H₀ : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, H₀.degree v ≤ M)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d₀ k : ℕ}
    {S₀ : Finset ℕ} (hS₀ : ∀ x ∈ S₀, x ≤ d₀)
    (hH₀ : ArrowsFam H₀ (shiftFam n m d₀ S₀ k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d₀ S₀ k) < L_bound) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB H₀ 1 (M - 1) ≤
      H₀.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) := by
  by_cases htau0 : tauAB H₀ 1 (M - 1) = 0
  · rw [htau0, add_zero]
    exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) M)
      (le_trans (hIH le_rfl hn hm hS₀ hH₀ hLlt) (Nat.le_add_right _ _))
  obtain ⟨Ks, hnd, hdisj, _, hcomp, _, _, _, htau_ub⟩ :=
    exists_vd_small_comps_nu hM3 hdeg (by omega : 1 ≤ tauAB H₀ 1 (M - 1))
  let eF : Finset (Fin N) → ℕ := fun K => (M - bdryDef H₀ M K) / 2
  have hKedges : ∀ K ∈ Ks, (inducedOn H₀ K).edgeSet.ncard = M * (K.card / 2) + eF K := fun K hK => by
    have hKc := hcomp K hK
    have h1 := oddDegDComp_edges hKc
    have hcard := oddDegDComp_card_eq hKc
    have hdiv : (K.card - 1) / 2 = K.card / 2 := by omega
    rw [hdiv] at h1; exact h1
  obtain ⟨Ks', c, hperm, hmono, hc_sum, hc_pre⟩ :=
    sorted_component_peel hn hm hS₀ hH₀ hIH hLlt (le_refl M) hnd hdisj eF hKedges
  have hpre' : ∀ m' ≤ Ks'.length,
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) +
        (∑ i ∈ Finset.range m',
          ((∑ j ∈ Finset.range (i + 1), c j) * ((Ks'.getD i ∅).card / 2) + eF (Ks'.getD i ∅))) ≤
      (∑ j ∈ Finset.range m', c j * (2 * ((Ks'.getD j ∅).card / 2) - 1)) + H₀.edgeSet.ncard := by
    intro m' hm'
    have h := hc_pre m' hm'
    simpa only [Nat.sub_self, zero_add] using h
  have habel := greedy_peel_abel_arith (by omega : 2 ≤ M)
    (fun i => (Ks'.getD i ∅).card / 2) (fun i => eF (Ks'.getD i ∅)) c hmono hc_sum hpre'
  have hsum_e : ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) = (Ks.map eF).sum := by
    rw [sum_range_getD_eq_map_sum, (hperm.map eF).sum_eq]
  have htau' : M * tauAB H₀ 1 (M - 1) ≤ 2 * ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) := by
    rw [hsum_e]; exact htau_ub
  exact greedy_peel_alpha1_close hM3 (fun i => eF (Ks'.getD i ∅))
    (fun i _ => by dsimp only [eF]; omega) htau' habel

/-- Base `M ∈ {5, 6, 7}`, `3 ≤ α₀`, `2 ≤ β₀`, `α₀ + β₀ = M`, `¬ (Even α₀ ∧ Even β₀)`:
`(∑ h ∈ Icc 1 M, layerW F₀ h) + tauAB H₀ α₀ β₀ ≤ e(H₀) + 4`. -/
theorem peel_to_M_base_alpha_ge3 {N M α₀ β₀ L_bound : ℕ}
    (hM5 : 5 ≤ M) (hM7 : M ≤ 7) (hα3 : 3 ≤ α₀) (hβ2 : 2 ≤ β₀) (hsum : α₀ + β₀ = M)
    {H₀ : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, H₀.degree v ≤ M)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d₀ k : ℕ}
    {S₀ : Finset ℕ} (hS₀ : ∀ x ∈ S₀, x ≤ d₀)
    (hH₀ : ArrowsFam H₀ (shiftFam n m d₀ S₀ k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d₀ S₀ k) < L_bound) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB H₀ α₀ β₀ ≤
      H₀.edgeSet.ncard + 4 := by
  by_cases hcol : HasABColoring H₀ α₀ β₀
  · rw [tauAB_eq_zero_of_hasABColoring hcol, add_zero]
    exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) M)
      (le_trans (hIH le_rfl hn hm hS₀ hH₀ hLlt) (Nat.le_add_right _ _))
  -- Orient `(α', β')` to satisfy `iterated_lovasz_extraction` parity requirements!
  have hnotEE := not_even_even_of_not_hasABColoring hsum hdeg hcol
  have horient : ∃ α' β' : ℕ, 2 ≤ α' ∧ 2 ≤ β' ∧ α' + β' = M ∧
      tauAB H₀ α' β' = tauAB H₀ α₀ β₀ ∧ ¬ HasABColoring H₀ α' β' ∧
      ((Odd M → Odd α' ∧ Even β') ∧ (Even M → Odd α' ∧ Odd β' ∧ α' ≤ β')) := by
    by_cases hM_odd : Odd M
    · by_cases hα_odd : Odd α₀
      · refine ⟨α₀, β₀, by omega, hβ2, hsum, rfl, hcol, ⟨fun _ => ⟨hα_odd, ?_⟩, fun he => absurd hM_odd (Nat.not_odd_iff_even.mpr he)⟩⟩
        rcases hM_odd with ⟨p, hp⟩; rcases hα_odd with ⟨q, hq⟩; exact ⟨p - q, by omega⟩
      · refine ⟨β₀, α₀, hβ2, by omega, by omega, tauAB_swap H₀ β₀ α₀,
          fun hc => hcol (hasABColoring_swap hc),
          ⟨fun _ => ⟨?_, Nat.not_odd_iff_even.mp hα_odd⟩, fun he => absurd hM_odd (Nat.not_odd_iff_even.mpr he)⟩⟩
        have hαe := Nat.not_odd_iff_even.mp hα_odd
        rcases hM_odd with ⟨p, hp⟩; rcases hαe with ⟨q, hq⟩; exact ⟨p - q, by omega⟩
    · have hM_even : Even M := Nat.not_odd_iff_even.mp hM_odd
      have hα_odd : Odd α₀ := by
        by_contra h; apply hnotEE
        have hαe := Nat.not_odd_iff_even.mp h
        rcases hM_even with ⟨p, hp⟩; rcases hαe with ⟨q, hq⟩
        exact ⟨⟨q, hq⟩, ⟨p - q, by omega⟩⟩
      have hβ_odd : Odd β₀ := by
        rcases hM_even with ⟨p, hp⟩; rcases hα_odd with ⟨q, hq⟩
        exact ⟨p - q - 1, by omega⟩
      by_cases hle : α₀ ≤ β₀
      · exact ⟨α₀, β₀, by omega, hβ2, hsum, rfl, hcol, ⟨fun ho => absurd ho hM_odd, fun _ => ⟨hα_odd, hβ_odd, hle⟩⟩⟩
      · exact ⟨β₀, α₀, hβ2, by omega, by omega, tauAB_swap H₀ β₀ α₀,
          fun hc => hcol (hasABColoring_swap hc),
          ⟨fun ho => absurd ho hM_odd, fun _ => ⟨hβ_odd, hα_odd, by omega⟩⟩⟩
  obtain ⟨α', β', hα'2, hβ'2, hsum', htau_eq, hnoCol', hpar⟩ := horient
  rw [← htau_eq]
  obtain ⟨Ks, hnd, hdisj, _, hcomp, hrem_col, _, _, _, _, _, _, _⟩ :=
    iterated_lovasz_extraction H₀ M α' β' (by omega) (by omega) (by omega) hsum' hdeg hnoCol' hpar
  have hα'3 : 3 ≤ α' := by
    by_cases hM_odd : Odd M
    · have := (hpar.1 hM_odd).1; rcases this with ⟨q, hq⟩; omega
    · have := (hpar.2 (Nat.not_odd_iff_even.mp hM_odd)).1; rcases this with ⟨q, hq⟩; omega
  have htau_ub1 := tauAB_le_sum_max_one_bdry Ks hdisj hcomp hrem_col
  have hbdry_le1 : ∀ K ∈ Ks, bdryDef H₀ M K ≤ 1 := fun K hK => by
    have hKc := hcomp K hK
    have h3b : 3 * bdryDef H₀ M K < M := lt_of_le_of_lt (Nat.mul_le_mul_right _ hα'3) hKc.hab_lt
    have hparb := hKc.hb_par
    omega
  have htau_le_len : tauAB H₀ α' β' ≤ Ks.length := by
    refine le_trans htau_ub1 ?_
    have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, bdryDef H₀ M K ≤ 1) →
        (L.map (fun K => max 1 (bdryDef H₀ M K))).sum ≤ L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K t iht =>
        intro hL; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hL K (List.mem_cons_self ..)
        have h2 := iht (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        omega
    exact haux Ks hbdry_le1
  let eF : Finset (Fin N) → ℕ := fun K => (M - bdryDef H₀ M K) / 2
  have hKedges : ∀ K ∈ Ks, (inducedOn H₀ K).edgeSet.ncard = M * (K.card / 2) + eF K := fun K hK => by
    have hKc := hcomp K hK
    have h1 := lovaszComp_edges hKc
    have hcard := lovaszComp_card_eq hKc
    have hdiv : (K.card - 1) / 2 = K.card / 2 := by omega
    rw [hdiv] at h1; exact h1
  obtain ⟨Ks', c, hperm, hmono, hc_sum, hc_pre⟩ :=
    sorted_component_peel hn hm hS₀ hH₀ hIH hLlt (le_refl M) hnd hdisj eF hKedges
  have hpre' : ∀ m' ≤ Ks'.length,
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) +
        (∑ i ∈ Finset.range m',
          ((∑ j ∈ Finset.range (i + 1), c j) * ((Ks'.getD i ∅).card / 2) + eF (Ks'.getD i ∅))) ≤
      (∑ j ∈ Finset.range m', c j * (2 * ((Ks'.getD j ∅).card / 2) - 1)) + H₀.edgeSet.ncard := by
    intro m' hm'
    have h := hc_pre m' hm'
    simpa only [Nat.sub_self, zero_add] using h
  have habel := greedy_peel_abel_arith (by omega : 2 ≤ M)
    (fun i => (Ks'.getD i ∅).card / 2) (fun i => eF (Ks'.getD i ∅)) c hmono hc_sum hpre'
  have he_pos : ∀ i < Ks'.length, 1 ≤ eF (Ks'.getD i ∅) := fun i hi => by
    have hget : Ks'.getD i ∅ = Ks'[i]'hi := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    have hmem : Ks'[i]'hi ∈ Ks := hperm.mem_iff.mp (List.getElem_mem hi)
    have h1 := hbdry_le1 _ hmem
    dsimp only [eF]; omega
  rw [← hperm.length_eq] at htau_le_len
  exact greedy_peel_alpha_ge3_close hM5 hM7 (fun i => eF (Ks'.getD i ∅)) he_pos htau_le_len habel

/-! ### 4. Lift to Arbitrary `H` with Zero-Offset Tail `Icc (M + 2) D` -/

/-- Generic max-degree peeling lift from a base `Δ(H₀) ≤ M` bound
`(∑ h ∈ Icc 1 M, layerW F₀ h) + tauAB H₀ α₀ β₀ ≤ e(H₀) + slack` to arbitrary `H` with
zero-offset tail `Icc (M + 2) D`. -/
private theorem degree_peel_lift_topTau_zero {N D M α₀ β₀ slack L_bound : ℕ}
    (hM1 : 1 ≤ M) (hsum0 : α₀ + β₀ = M)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (hbase : ∀ (G : SimpleGraph (Fin N)) (d₀ : ℕ) (S₀ : Finset ℕ),
      (∀ v : Fin N, G.degree v ≤ M) → (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) → targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB G α₀ β₀ ≤
        G.edgeSet.ncard + slack) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + slack := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) → targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB G α₀ β₀ +
        (∑ h ∈ Finset.Icc (M + 2) D, tauAB G (αf h) (βf h)) ≤ G.edgeSet.ncard + slack by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH hLlt
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG hL
    by_cases hdeg : ∀ v : Fin N, G.degree v ≤ M
    · have htail0 : ∑ h ∈ Finset.Icc (M + 2) D, tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have h1 := hzo h hh
          have hhM : M + 2 ≤ h := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun v => by have := hdeg v; omega) h1.2))
      rw [htail0, add_zero]
      exact hbase G d₀ S₀ hdeg hS₀ hG hL
    · push Not at hdeg
      obtain ⟨v₁, hv₁⟩ := hdeg
      have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨v₁, Finset.mem_univ v₁⟩
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) hne
      set dv := G.degree v
      have hdv_gt : M + 1 ≤ dv := by have := hv_max v₁ (Finset.mem_univ v₁); omega
      have hG_deg : ∀ u : Fin N, G.degree u ≤ dv := fun u => hv_max u (Finset.mem_univ u)
      set G' := deleteVertexEdges G v
      have he_eq : G'.edgeSet.ncard + dv = G.edgeSet.ncard := by
        have h1 := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
        dsimp only [G', dv]; omega
      have hG'_arr : ArrowsFam G' (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) := by
        have h1 := arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hG {v}
        have hGe : deleteVertsEdges G {v} = G' := by
          ext x y; simp [G', deleteVertsEdges, deleteVertexEdges]
        simpa only [Finset.card_singleton, hGe] using h1
      have hS₁ : ∀ x ∈ finsetAdd S₀ (Finset.range 2), x ≤ d₀ + 1 := fun x hx => by
        rcases (mem_finsetAdd_iff ..).mp hx with ⟨a, ha, b, hb, rfl⟩
        have := hS₀ a ha; have := Finset.mem_range.mp hb; omega
      have hL₁ : targetLFam (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) < L_bound :=
        lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS₀ 1) hL
      have hih := ih G'.edgeSet.ncard (by omega) G' rfl (d₀ + 1) _ hS₁ hG'_arr hL₁
      have hdrop_W : ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h ≤
          M + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h := by
        calc ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h
            ≤ ∑ h ∈ Finset.Icc 1 M, (1 + layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h) :=
              Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop1_le hn hm hS₀ h (Finset.mem_Icc.mp hh).1)
          _ = M + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
      have hdrop_tau0 : tauAB G α₀ β₀ ≤ tauAB G' α₀ β₀ + 1 := tauAB_le_deleteVertexEdges_succ G v α₀ β₀
      have hdrop_tail : ∑ h ∈ Finset.Icc (M + 2) D, tauAB G (αf h) (βf h) ≤
          (dv - (M + 1)) + ∑ h ∈ Finset.Icc (M + 2) D, tauAB G' (αf h) (βf h) := by
        have hstep : ∀ h ∈ Finset.Icc (M + 2) D,
            tauAB G (αf h) (βf h) ≤ tauAB G' (αf h) (βf h) + if h ≤ dv then 1 else 0 := by
          intro h hh
          by_cases hle : h ≤ dv
          · rw [if_pos hle]; exact tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
          · rw [if_neg hle, add_zero]
            have h1 := hzo h hh
            have h0 : tauAB G (αf h) (βf h) = 0 :=
              tauAB_eq_zero_of_hasABColoring
                (hasABColoring_zeroOffset (fun u => by have := hG_deg u; omega) h1.2)
            omega
        have hsum1 := Finset.sum_le_sum hstep
        rw [Finset.sum_add_distrib] at hsum1
        have hcnt : ∑ h ∈ Finset.Icc (M + 2) D, (if h ≤ dv then (1 : ℕ) else 0) ≤ dv - (M + 1) := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : (Finset.Icc (M + 2) D).filter (fun h => h ≤ dv) ⊆ Finset.Icc (M + 2) dv := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega
          have hle := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hle; omega
        omega
      omega

/-- Lifted `M ≥ 3, α₀ = 1` top-tau + zero-offset tail degree peel:
`(∑_{1..M} W_h(F')) + tauAB H α₀ β₀ + ∑_{M+2..D} tauAB H (αf h) (βf h) ≤ e(H) + (if M = 3 then 1 else M / 2 + 1)`. -/
theorem degree_peel_sum_topTau_zero_alpha1 {N D M α₀ β₀ L_bound : ℕ}
    (hM3 : 3 ≤ M) (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) D, tauAB H (αf h) (βf h)) ≤
      H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) := by
  refine degree_peel_lift_topTau_zero (by omega) hsum0 hn hm hS' hH αf βf hzo hLlt
    (fun G d₀ S₀ hdeg hS₀ hG hL => ?_)
  rcases hone with rfl | rfl
  · have hβ : β₀ = M - 1 := by omega
    rw [hβ]; exact peel_to_M_base_alpha1 hM3 hdeg hn hm hS₀ hG hIH hL
  · have hα : α₀ = M - 1 := by omega
    rw [hα, tauAB_swap]; exact peel_to_M_base_alpha1 hM3 hdeg hn hm hS₀ hG hIH hL

/-- Lifted `M ∈ {5, 6, 7}, 3 ≤ α₀, 2 ≤ β₀` (or swapped) top-tau + zero-offset tail degree peel:
`(∑_{1..M} W_h(F')) + tauAB H α₀ β₀ + ∑_{M+2..D} tauAB H (αf h) (βf h) ≤ e(H) + 4`. -/
theorem degree_peel_sum_topTau_zero_alpha_ge3 {N D M α₀ β₀ L_bound : ℕ}
    (hM5 : 5 ≤ M) (hM7 : M ≤ 7) (hα2 : 2 ≤ α₀) (hβ2 : 2 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + 4 := by
  refine degree_peel_lift_topTau_zero (by omega) hsum0 hn hm hS' hH αf βf hzo hLlt
    (fun G d₀ S₀ hdeg hS₀ hG hL => ?_)
  by_cases hα3 : 3 ≤ α₀
  · exact peel_to_M_base_alpha_ge3 hM5 hM7 hα3 hβ2 hsum0 hdeg hn hm hS₀ hG hIH hL
  · rw [tauAB_swap]
    exact peel_to_M_base_alpha_ge3 hM5 hM7 (by omega) hα2 (by omega) hdeg hn hm hS₀ hG hIH hL

/-- Generic max-degree peeling lift with 1 skip at `s ≥ M + 2`:
zero-offset on `Icc (M + 2) (s - 1)` and arbitrary `αf h + βf h = h - 1` on `Icc (s + 1) D`. -/
private theorem degree_peel_lift_topTau_skip {N D M s α₀ β₀ slack L_bound : ℕ}
    (hM1 : 1 ≤ M) (hs : M + 2 ≤ s) (hsum0 : α₀ + β₀ = M)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (hbase : ∀ (G : SimpleGraph (Fin N)) (d₀ : ℕ) (S₀ : Finset ℕ),
      (∀ v : Fin N, G.degree v ≤ M) → (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) → targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB G α₀ β₀ ≤
        G.edgeSet.ncard + slack) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + slack := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      ∀ (d₀ : ℕ) (S₀ : Finset ℕ), (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) → targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB G α₀ β₀ +
        (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G (αf h) (βf h)) +
        (∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h)) ≤ G.edgeSet.ncard + slack by
    exact hmain H.edgeSet.ncard H rfl d' S' hS' hH hLlt
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he d₀ S₀ hS₀ hG hL
    by_cases hdeg : ∀ v : Fin N, G.degree v ≤ M
    · have hmid0 : ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have h1 := hzo h hh; have hhM : M + 2 ≤ h := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun v => by have := hdeg v; omega) h1.2))
      have hhi0 : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) = 0 :=
        Finset.sum_eq_zero (fun h hh => by
          have h1 := hhi h hh; have hhs : s + 1 ≤ h := (Finset.mem_Icc.mp hh).1
          exact tauAB_eq_zero_of_hasABColoring
            (hasABColoring_of_deg_lt_add (fun v => by have := hdeg v; omega)))
      rw [hmid0, hhi0, add_zero, add_zero]
      exact hbase G d₀ S₀ hdeg hS₀ hG hL
    · push Not at hdeg
      obtain ⟨v₁, hv₁⟩ := hdeg
      have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨v₁, Finset.mem_univ v₁⟩
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) hne
      set dv := G.degree v
      have hdv_gt : M + 1 ≤ dv := by have := hv_max v₁ (Finset.mem_univ v₁); omega
      have hG_deg : ∀ u : Fin N, G.degree u ≤ dv := fun u => hv_max u (Finset.mem_univ u)
      set G' := deleteVertexEdges G v
      have he_eq : G'.edgeSet.ncard + dv = G.edgeSet.ncard := by
        have h1 := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
        dsimp only [G', dv]; omega
      have hG'_arr : ArrowsFam G' (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) := by
        have h1 := arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hG {v}
        have hGe : deleteVertsEdges G {v} = G' := by
          ext x y; simp [G', deleteVertsEdges, deleteVertexEdges]
        simpa only [Finset.card_singleton, hGe] using h1
      have hS₁ : ∀ x ∈ finsetAdd S₀ (Finset.range 2), x ≤ d₀ + 1 := fun x hx => by
        rcases (mem_finsetAdd_iff ..).mp hx with ⟨a, ha, b, hb, rfl⟩
        have := hS₀ a ha; have := Finset.mem_range.mp hb; omega
      have hL₁ : targetLFam (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) < L_bound :=
        lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS₀ 1) hL
      have hih := ih G'.edgeSet.ncard (by omega) G' rfl (d₀ + 1) _ hS₁ hG'_arr hL₁
      have hdrop_W : ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h ≤
          M + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h := by
        calc ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h
            ≤ ∑ h ∈ Finset.Icc 1 M, (1 + layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h) :=
              Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop1_le hn hm hS₀ h (Finset.mem_Icc.mp hh).1)
          _ = M + ∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m (d₀ + 1) (finsetAdd S₀ (Finset.range 2)) k) h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
      have hdrop_tau0 : tauAB G α₀ β₀ ≤ tauAB G' α₀ β₀ + 1 := tauAB_le_deleteVertexEdges_succ G v α₀ β₀
      have hdrop_mid : ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G (αf h) (βf h) ≤
          (min dv (s - 1) - (M + 1)) + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB G' (αf h) (βf h) := by
        have hstep : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
            tauAB G (αf h) (βf h) ≤ tauAB G' (αf h) (βf h) + if h ≤ dv then 1 else 0 := by
          intro h hh
          by_cases hle : h ≤ dv
          · rw [if_pos hle]; exact tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
          · rw [if_neg hle, add_zero]
            have h1 := hzo h hh
            have h0 : tauAB G (αf h) (βf h) = 0 :=
              tauAB_eq_zero_of_hasABColoring
                (hasABColoring_zeroOffset (fun u => by have := hG_deg u; omega) h1.2)
            omega
        have hsum1 := Finset.sum_le_sum hstep
        rw [Finset.sum_add_distrib] at hsum1
        have hcnt : ∑ h ∈ Finset.Icc (M + 2) (s - 1), (if h ≤ dv then (1 : ℕ) else 0) ≤
            min dv (s - 1) - (M + 1) := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : (Finset.Icc (M + 2) (s - 1)).filter (fun h => h ≤ dv) ⊆
              Finset.Icc (M + 2) (min dv (s - 1)) := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega
          have hle := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hle; omega
        omega
      have hdrop_hi : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) ≤
          (dv + 1 - s) + ∑ h ∈ Finset.Icc (s + 1) D, tauAB G' (αf h) (βf h) := by
        have hstep : ∀ h ∈ Finset.Icc (s + 1) D,
            tauAB G (αf h) (βf h) ≤ tauAB G' (αf h) (βf h) + if h ≤ dv + 1 then 1 else 0 := by
          intro h hh
          by_cases hle : h ≤ dv + 1
          · rw [if_pos hle]; exact tauAB_le_deleteVertexEdges_succ G v (αf h) (βf h)
          · rw [if_neg hle, add_zero]
            have h1 := hhi h hh
            have h0 : tauAB G (αf h) (βf h) = 0 :=
              tauAB_eq_zero_of_hasABColoring
                (hasABColoring_of_deg_lt_add (fun u => by have := hG_deg u; omega))
            omega
        have hsum1 := Finset.sum_le_sum hstep
        rw [Finset.sum_add_distrib] at hsum1
        have hcnt : ∑ h ∈ Finset.Icc (s + 1) D, (if h ≤ dv + 1 then (1 : ℕ) else 0) ≤ dv + 1 - s := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hsub : (Finset.Icc (s + 1) D).filter (fun h => h ≤ dv + 1) ⊆ Finset.Icc (s + 1) (dv + 1) := by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega
          have hle := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hle; omega
        omega
      by_cases hdvs : dv < s
      · have hhi_zero : ∑ h ∈ Finset.Icc (s + 1) D, tauAB G (αf h) (βf h) = 0 :=
          Finset.sum_eq_zero (fun h hh => by
            have h1 := hhi h hh; have hhs : s + 1 ≤ h := (Finset.mem_Icc.mp hh).1
            exact tauAB_eq_zero_of_hasABColoring
              (hasABColoring_of_deg_lt_add (fun u => by have := hG_deg u; omega)))
        rw [hhi_zero] at *; omega
      · omega

/-- Lifted `M ≥ 3, α₀ = 1` top-tau + 1-skip at `s ≥ M + 2` degree peel. -/
theorem degree_peel_sum_topTau_skip_alpha1 {N D M s α₀ β₀ L_bound : ℕ}
    (hM3 : 3 ≤ M) (hs : M + 2 ≤ s) (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤
      H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) := by
  refine degree_peel_lift_topTau_skip (by omega) hs hsum0 hn hm hS' hH αf βf hzo hhi hLlt
    (fun G d₀ S₀ hdeg hS₀ hG hL => ?_)
  rcases hone with rfl | rfl
  · have hβ : β₀ = M - 1 := by omega
    rw [hβ]; exact peel_to_M_base_alpha1 hM3 hdeg hn hm hS₀ hG hIH hL
  · have hα : α₀ = M - 1 := by omega
    rw [hα, tauAB_swap]; exact peel_to_M_base_alpha1 hM3 hdeg hn hm hS₀ hG hIH hL

/-- Lifted `M ∈ {5, 6, 7}, α₀ ≥ 2, β₀ ≥ 2` top-tau + 1-skip at `s ≥ M + 2` degree peel. -/
theorem degree_peel_sum_topTau_skip_alpha_ge3 {N D M s α₀ β₀ L_bound : ℕ}
    (hM5 : 5 ≤ M) (hM7 : M ≤ 7) (hs : M + 2 ≤ s) (hα2 : 2 ≤ α₀) (hβ2 : 2 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + 4 := by
  refine degree_peel_lift_topTau_skip (by omega) hs hsum0 hn hm hS' hH αf βf hzo hhi hLlt
    (fun G d₀ S₀ hdeg hS₀ hG hL => ?_)
  by_cases hα3 : 3 ≤ α₀
  · exact peel_to_M_base_alpha_ge3 hM5 hM7 hα3 hβ2 hsum0 hdeg hn hm hS₀ hG hIH hL
  · rw [tauAB_swap]
    exact peel_to_M_base_alpha_ge3 hM5 hM7 (by omega) hα2 (by omega) hdeg hn hm hS₀ hG hIH hL

end Erdos561
