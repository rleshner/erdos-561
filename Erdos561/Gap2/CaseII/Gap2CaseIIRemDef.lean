module

public import Erdos561.Gap2.Core.Gap2LPDual
public import Erdos561.Gap2.Core.Gap2Tools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 4. Upper-Envelope `exactRemQ` Engine (Single-Pair & Full `shiftFam` Lift) -/

/-- Upper-envelope surviving count after `K*` absorbs at most `min w (gap2Q w bstar j)` stars of size `≥ j`. -/
def exactRemQCount (b : List ℕ) (w bstar v : ℕ) : ℕ :=
  (Finset.Icc v (b.headD 0)).sup (fun j => countGe b j - min w (gap2Q w bstar j))

/-- Antitone positive surviving star-size sequence after `K*`-absorption. -/
def exactRemQ (b : List ℕ) (w bstar : ℕ) : List ℕ :=
  seqOfCounts (b.headD 0) (exactRemQCount b w bstar)

lemma exactRemQCount_antitone (b : List ℕ) (w bstar : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    exactRemQCount b w bstar y ≤ exactRemQCount b w bstar x :=
  Finset.sup_mono (Finset.Icc_subset_Icc hxy le_rfl)

lemma exactRemQCount_gt_head (b : List ℕ) (w bstar : ℕ) {x : ℕ} (hx : b.headD 0 < x) :
    exactRemQCount b w bstar x = 0 := by
  unfold exactRemQCount
  rw [Finset.Icc_eq_empty (by omega), Finset.sup_empty]; rfl

lemma countGe_exactRemQ (b : List ℕ) (w bstar : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    countGe (exactRemQ b w bstar) v = exactRemQCount b w bstar v :=
  countGe_seqOfCounts (fun _ _ _ hxy => exactRemQCount_antitone b w bstar hxy)
    (fun _ hx => exactRemQCount_gt_head b w bstar hx) v hv

lemma isValidSeq_exactRemQ (b : List ℕ) (w bstar : ℕ)
    (hpos : 1 ≤ exactRemQCount b w bstar 1) :
    IsValidSeq (exactRemQ b w bstar) :=
  isValidSeq_seqOfCounts (fun _ _ _ hxy => exactRemQCount_antitone b w bstar hxy)
    (fun _ hx => exactRemQCount_gt_head b w bstar hx) hpos

lemma exactRemQCount_ge_sub (b : List ℕ) (w bstar : ℕ) {v j : ℕ}
    (hvj : v ≤ j) (hj : j ≤ b.headD 0) :
    countGe b j - min w (gap2Q w bstar j) ≤ exactRemQCount b w bstar v :=
  Finset.le_sup (f := fun j => countGe b j - min w (gap2Q w bstar j))
    (Finset.mem_Icc.mpr ⟨hvj, hj⟩)

lemma exactRemQCount_ge_drop (b : List ℕ) (hb : IsValidSeq b) (w bstar : ℕ) {v : ℕ} (_hv : 1 ≤ v) :
    countGe (b.drop w) v ≤ exactRemQCount b w bstar v := by
  rw [ns_countGe_drop_antitone hb.2.2 w v]
  by_cases hvhead : v ≤ b.headD 0
  · have h1 := exactRemQCount_ge_sub b w bstar le_rfl hvhead
    have h2 : min w (gap2Q w bstar v) ≤ w := Nat.min_le_left ..
    omega
  · have h0 : countGe b v = 0 := by
      rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hi0 : b[i] ≤ b[0]'(isValidSeq_length_pos hb) :=
        isValidSeq_antitone hb (show (⟨0, isValidSeq_length_pos hb⟩ : Fin b.length) ≤ i from
          Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hhd : b.headD 0 = b[0]'(isValidSeq_length_pos hb) := by
        cases b with
        | nil => exact absurd rfl hb.1
        | cons x xs => rfl
      omega
    omega

lemma exactRemQCount_le_countGe (b : List ℕ) (_hb : IsValidSeq b) (w bstar : ℕ) {v : ℕ} :
    exactRemQCount b w bstar v ≤ countGe b v := by
  unfold exactRemQCount
  refine Finset.sup_le (fun j hj => ?_)
  have hvj : v ≤ j := (Finset.mem_Icc.mp hj).1
  have hmono : countGe b j ≤ countGe b v := by
    rw [countGe_eq_card_fin, countGe_eq_card_fin]
    exact Finset.card_le_card (fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hvj (Finset.mem_filter.mp hi).2⟩)
  omega

lemma exactRemQCount_one_lt_length (b : List ℕ) (hb : IsValidSeq b) {w bstar : ℕ}
    (hw : 1 ≤ w) (hhead : b.headD 0 ≤ 2 * w + bstar) :
    exactRemQCount b w bstar 1 < b.length := by
  have hb_pos := isValidSeq_length_pos hb
  have h1 : countGe b 1 = b.length := ns_countGe_one_eq_length hb
  unfold exactRemQCount
  by_cases hemp : (Finset.Icc 1 (b.headD 0)).Nonempty
  · rw [Finset.sup_lt_iff (by omega : 0 < b.length)]
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjh : j ≤ b.headD 0 := (Finset.mem_Icc.mp hj).2
    have hq_pos : 1 ≤ min w (gap2Q w bstar j) := by
      refine le_min hw ?_
      unfold gap2Q
      exact Nat.div_pos (by omega) (by omega)
    have hle : countGe b j ≤ b.length := by
      rw [← h1, countGe_eq_card_fin, countGe_eq_card_fin]
      exact Finset.card_le_card (fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hj1 (Finset.mem_filter.mp hi).2⟩)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty]; exact hb_pos

set_option maxHeartbeats 400000 in
/-- Core star absorption inside `K*`: in any copy of `starForestL b` in `B` whose edges are covered
by `Ks₂ ∪ X ∪ K* ∪ H`, for every `j ≥ 1`, the number of stars of size `≥ j` NOT lying completely in `H`
is at most `(∑ K ∈ Ks₂, K.card / 2) + X.card + min (K*.card / 2) (gap2Q (K*.card / 2) bstar j)`. -/
lemma stars_bad_le_exactRemQ {N : ℕ} {G B : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)}
    {Ks₂ : Finset (Finset (Fin N))} {X : Finset (Fin N)} {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (_hB_le : B ≤ G)
    (hB_cov : ∀ x y, B.Adj x y →
      (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ X ∨ y ∈ X) ∨
      (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges (delIntEdgesList G Ks) X).Adj x y)
    {b : List ℕ} (_hb : IsValidSeq b) (c : (starForestL b).Copy B)
    {j : ℕ} (_hj1 : 1 ≤ j) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let W₂ := ∑ K ∈ Ks₂, K.card / 2
    let J_good := Finset.univ.filter (fun i : Fin b.length =>
      j ≤ b[i] ∧ ∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    countGe b j ≤ W₂ + X.card + min (K_star.card / 2) (gap2Q (K_star.card / 2) bstar j) + J_good.card := by
  intro H W₂ J_good
  set J_j := Finset.univ.filter (fun i : Fin b.length => j ≤ b[i])
  set J_bad := J_j \ J_good
  have hsub : J_good ⊆ J_j := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
  have hsplit : countGe b j = J_bad.card + J_good.card := by
    rw [countGe_eq_card_fin]
    change J_j.card = J_bad.card + J_good.card
    have hs := Finset.card_sdiff_of_subset hsub
    have hle := Finset.card_le_card hsub
    dsimp only [J_bad]; omega
  rw [hsplit]; gcongr
  -- Partition `J_bad` into stars touching `Ks₂`, touching `X`, and remaining stars `J_K`!
  set J_Ks₂ := J_bad.filter (fun i => ∃ K ∈ Ks₂, ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  set J_X := (J_bad \ J_Ks₂).filter (fun i => ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ X ∨ c ⟨i, l.succ⟩ ∈ X)
  set J_K := (J_bad \ J_Ks₂) \ J_X
  have hbad_card : J_bad.card = J_Ks₂.card + J_X.card + J_K.card := by
    have h1 : J_Ks₂ ⊆ J_bad := Finset.filter_subset ..
    have h2 : J_X ⊆ J_bad \ J_Ks₂ := Finset.filter_subset ..
    have hc1 : (J_bad \ J_Ks₂).card = J_bad.card - J_Ks₂.card := Finset.card_sdiff_of_subset h1
    have hc2 : J_K.card = (J_bad \ J_Ks₂).card - J_X.card := Finset.card_sdiff_of_subset h2
    have hle1 := Finset.card_le_card h1
    have hle2 := Finset.card_le_card h2
    omega
  -- 1. `J_Ks₂.card ≤ W₂`: each `i ∈ J_Ks₂` uses an edge inside some `K ∈ Ks₂`, disjoint endpoints!
  have hKs₂_le : J_Ks₂.card ≤ W₂ := by
    have hsum_le : J_Ks₂.card ≤ ∑ K ∈ Ks₂, (J_Ks₂.filter (fun i =>
        ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)).card := by
      have hbi : J_Ks₂ ⊆ Ks₂.biUnion (fun K => J_Ks₂.filter (fun i =>
          ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)) := fun i hi => by
        rcases (Finset.mem_filter.mp hi).2 with ⟨K, hK, l, h0, hl⟩
        exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hi, l, h0, hl⟩⟩
      exact le_trans (Finset.card_le_card hbi) Finset.card_biUnion_le
    refine le_trans hsum_le (Finset.sum_le_sum (fun K _ => ?_))
    set JK' := J_Ks₂.filter (fun i => ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    -- Two distinct vertices per `i ∈ JK'` inside `K`!
    have h2 : 2 * JK'.card ≤ K.card := by
      let f0 : JK' → Fin N := fun i => c ⟨i.1, 0⟩
      let f1 : JK' → Fin N := fun i => c ⟨i.1, (Classical.choose (Finset.mem_filter.mp i.2).2).succ⟩
      have h0_inj : Function.Injective f0 := fun a b hab =>
        Subtype.ext (Sigma.mk.inj (c.injective hab)).1
      have h1_inj : Function.Injective f1 := fun a b hab =>
        Subtype.ext (Sigma.mk.inj (c.injective hab)).1
      have hdisj_img : Disjoint (Finset.univ.image f0) (Finset.univ.image f1) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rcases Finset.mem_image.mp hx0 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hx1 with ⟨b, _, hEq⟩
        have hsig := c.injective hEq
        have hab : b = a := Subtype.ext (Sigma.mk.inj hsig).1
        subst hab
        have h2' := eq_of_heq (Sigma.mk.inj hsig).2
        have hval := congrArg Fin.val h2'
        simp [Fin.succ] at hval
      have hsubK : Finset.univ.image f0 ∪ Finset.univ.image f1 ⊆ K := by
        intro x hx
        rcases Finset.mem_union.mp hx with h0 | h1
        · rcases Finset.mem_image.mp h0 with ⟨a, _, rfl⟩
          exact (Classical.choose_spec (Finset.mem_filter.mp a.2).2).1
        · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          exact (Classical.choose_spec (Finset.mem_filter.mp a.2).2).2
      have hc := Finset.card_le_card hsubK
      rw [Finset.card_union_of_disjoint hdisj_img, Finset.card_image_of_injective _ h0_inj,
          Finset.card_image_of_injective _ h1_inj, Finset.card_univ, Fintype.card_coe] at hc
      omega
    omega
  -- 2. `J_X.card ≤ X.card`: each `i ∈ J_X` touches a vertex in `X`, disjoint across `i`!
  have hX_le : J_X.card ≤ X.card := by
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card c X)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp hi).2 with ⟨l, h0 | hl⟩
    · exact ⟨0, h0⟩
    · exact ⟨l.succ, hl⟩
  -- 3. `J_K.card ≤ min (K*.card / 2) (gap2Q (K*.card / 2) bstar j)`!
  have hJK_inK : ∀ i ∈ J_K, ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star := by
    intro i hi
    have hbad : i ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
    have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
    have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp hi).2
    have hnotgood : i ∉ J_good := (Finset.mem_sdiff.mp hbad).2
    have hji : j ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hbad).1).2
    have hex : ∃ l : Fin b[i], ¬ H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      by_contra hall; push Not at hall
      exact hnotgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hall⟩)
    obtain ⟨l, hnotH⟩ := hex
    have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := c.toHom.map_rel (by
      unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    rcases hB_cov _ _ hBadj with ⟨K, hK, h0, hl⟩ | hX | hKstar | hH
    · exact absurd (Finset.mem_filter.mpr ⟨hbad, K, hK, l, h0, hl⟩) hnotKs₂
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbad, hnotKs₂⟩, l, hX⟩) hnotX
    · exact ⟨l, hKstar⟩
    · exact absurd hH hnotH
  have hJK_le_w : J_K.card ≤ K_star.card / 2 := by
    have h2 : 2 * J_K.card ≤ K_star.card := by
      let f0 : J_K → Fin N := fun i => c ⟨i.1, 0⟩
      let f1 : J_K → Fin N := fun i => c ⟨i.1, (Classical.choose (hJK_inK i.1 i.2)).succ⟩
      have h0_inj : Function.Injective f0 := fun a b hab =>
        Subtype.ext (Sigma.mk.inj (c.injective hab)).1
      have h1_inj : Function.Injective f1 := fun a b hab =>
        Subtype.ext (Sigma.mk.inj (c.injective hab)).1
      have hdisj_img : Disjoint (Finset.univ.image f0) (Finset.univ.image f1) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rcases Finset.mem_image.mp hx0 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hx1 with ⟨b, _, hEq⟩
        have hsig := c.injective hEq
        have hab : b = a := Subtype.ext (Sigma.mk.inj hsig).1
        subst hab
        have h2' := eq_of_heq (Sigma.mk.inj hsig).2
        have hval := congrArg Fin.val h2'
        simp [Fin.succ] at hval
      have hsubK : Finset.univ.image f0 ∪ Finset.univ.image f1 ⊆ K_star := by
        intro x hx
        rcases Finset.mem_union.mp hx with h0 | h1
        · rcases Finset.mem_image.mp h0 with ⟨a, _, rfl⟩
          exact (Classical.choose_spec (hJK_inK a.1 a.2)).1
        · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          exact (Classical.choose_spec (hJK_inK a.1 a.2)).2
      have hc := Finset.card_le_card hsubK
      rw [Finset.card_union_of_disjoint hdisj_img, Finset.card_image_of_injective _ h0_inj,
          Finset.card_image_of_injective _ h1_inj, Finset.card_univ, Fintype.card_coe] at hc
      omega
    omega
  have hJK_le_q : J_K.card ≤ gap2Q (K_star.card / 2) bstar j := by
    unfold gap2Q
    rw [Nat.le_div_iff_mul_le (by omega : 0 < j + 1), ← hodd]
    -- Each `i ∈ J_K` has center `c ⟨i, 0⟩ ∈ K*` and `b[i] ≥ j` leaves:
    -- every leaf `l` is EITHER in `K*` (distinct vertex of `K*`) OR outside `K*` (an edge of `delIntEdgesList G Ks` incident to `c ⟨i, 0⟩ ∈ K*`)!
    have hper : ∀ i ∈ J_K, j + 1 ≤
        1 + (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).card +
            (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
      intro i hi
      have hji : j ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).1).2
      have hcenter : c ⟨i, 0⟩ ∈ K_star := (Classical.choose_spec (hJK_inK i hi)).1
      set Lin := Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)
      set Lout := Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∉ K_star)
      have hpart : b[i] = Lin.card + Lout.card := by
        have hdisj : Disjoint Lin Lout := by
          rw [Finset.disjoint_left]; intro l h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : Lin ∪ Lout = Finset.univ := by
          ext l; simp only [Lin, Lout, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Classical.em _
        have hc := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      -- Every `l ∈ Lout` maps injectively to a neighbor of `c ⟨i, 0⟩` in `delIntEdgesList G Ks`!
      have hout_le : Lout.card ≤ (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
        rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
        let g : Fin b[i] → Fin N := fun l => c ⟨i, l.succ⟩
        have hginj : Function.Injective g := fun l₁ l₂ heq => by
          have h2' := eq_of_heq (Sigma.mk.inj (c.injective heq)).2
          exact Fin.ext (by have := congrArg Fin.val h2'; simp [Fin.succ] at this; omega)
        have hgsub : Lout.image g ⊆ (delIntEdgesList G Ks).neighborFinset (c ⟨i, 0⟩) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
          have hnotK : c ⟨i, l.succ⟩ ∉ K_star := (Finset.mem_filter.mp hl).2
          have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := c.toHom.map_rel (by
            unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
          rw [mem_neighborFinset]
          have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
          have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp hi).2
          have hbad : i ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
          rcases hB_cov _ _ hBadj with ⟨K, hK, h0, hll⟩ | hX | ⟨_, hll⟩ | hH
          · exact absurd (Finset.mem_filter.mpr ⟨hbad, K, hK, l, h0, hll⟩) hnotKs₂
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbad, hnotKs₂⟩, l, hX⟩) hnotX
          · exact absurd hll hnotK
          · exact hH.1
        have hc := Finset.card_le_card hgsub
        rwa [Finset.card_image_of_injective _ hginj] at hc
      omega
    have hsum1 : J_K.card * (j + 1) ≤
        ∑ i ∈ J_K, (1 + (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).card +
          (delIntEdgesList G Ks).degree (c ⟨i, 0⟩)) := by
      calc J_K.card * (j + 1) = ∑ _i ∈ J_K, (j + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib] at hsum1
    -- Sum of vertex usages in `K*` across `i ∈ J_K` is `≤ K_star.card`!
    have hverts_le : ∑ i ∈ J_K, (1 + (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).card) ≤
        K_star.card := by
      let S_i : Fin b.length → Finset (Fin N) := fun i =>
        insert (c ⟨i, 0⟩) ((Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).image
          (fun l => c ⟨i, l.succ⟩))
      have hcard_Si : ∀ i ∈ J_K, (S_i i).card =
          1 + (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).card := fun i _ => by
        dsimp only [S_i]
        have hnot : c ⟨i, 0⟩ ∉ (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).image
            (fun l => c ⟨i, l.succ⟩) := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
          have h2' := eq_of_heq (Sigma.mk.inj (c.injective heq)).2
          have hval := congrArg Fin.val h2'; simp [Fin.succ] at hval
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
        · omega
        · intro l₁ l₂ heq
          have h2' := eq_of_heq (Sigma.mk.inj (c.injective heq)).2
          exact Fin.ext (by have := congrArg Fin.val h2'; simp [Fin.succ] at this; omega)
      have hpw : (J_K : Set (Fin b.length)).PairwiseDisjoint S_i := by
        intro i₁ _ i₂ _ hne
        change Disjoint (S_i i₁) (S_i i₂)
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        have hmem_v : ∀ i, v ∈ S_i i → ∃ idx : Fin (b[i] + 1), c ⟨i, idx⟩ = v := fun i hv => by
          rcases Finset.mem_insert.mp hv with rfl | himg
          · exact ⟨0, rfl⟩
          · rcases Finset.mem_image.mp himg with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
        obtain ⟨idx₁, h₁⟩ := hmem_v i₁ hv₁
        obtain ⟨idx₂, h₂⟩ := hmem_v i₂ hv₂
        exact hne (Sigma.mk.inj (c.injective (h₁.trans h₂.symm))).1
      have hbi_sub : J_K.biUnion S_i ⊆ K_star := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
        rcases Finset.mem_insert.mp hvi with rfl | himg
        · exact (Classical.choose_spec (hJK_inK i hi)).1
        · rcases Finset.mem_image.mp himg with ⟨l, hl, rfl⟩
          exact (Finset.mem_filter.mp hl).2
      calc ∑ i ∈ J_K, (1 + (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).card)
          = ∑ i ∈ J_K, (S_i i).card := Finset.sum_congr rfl (fun i hi => (hcard_Si i hi).symm)
        _ = (J_K.biUnion S_i).card := (Finset.card_biUnion hpw).symm
        _ ≤ K_star.card := Finset.card_le_card hbi_sub
    -- Sum of boundary degrees at `c ⟨i, 0⟩` across `i ∈ J_K` is `≤ bstar`!
    have hdeg_le : ∑ i ∈ J_K, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) ≤ bstar := by
      have hinj : Set.InjOn (fun i : Fin b.length => c ⟨i, 0⟩) (J_K : Set (Fin b.length)) :=
        fun i₁ _ i₂ _ h => (Sigma.mk.inj (c.injective h)).1
      have hsub : J_K.image (fun i : Fin b.length => c ⟨i, 0⟩) ⊆ K_star := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact (Classical.choose_spec (hJK_inK i hi)).1
      calc ∑ i ∈ J_K, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩)
          = ∑ x ∈ J_K.image (fun i : Fin b.length => c ⟨i, 0⟩), (delIntEdgesList G Ks).degree x :=
            (Finset.sum_image (f := fun x => (delIntEdgesList G Ks).degree x) hinj).symm
        _ ≤ ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x := Finset.sum_le_sum_of_subset hsub
        _ ≤ bstar := hbstar
    omega
  have hJK_min : J_K.card ≤ min (K_star.card / 2) (gap2Q (K_star.card / 2) bstar j) :=
    le_min hJK_le_w hJK_le_q
  rw [hbad_card]; omega

end Erdos561
