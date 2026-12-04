module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrig

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Two-Tier Star-Packing Bound (`starPackCapGe_two_tier`) -/

private lemma list_sum_two_tier (l : List ℕ) {v v' : ℕ} (hvv' : v ≤ v')
    (hall : ∀ x ∈ l, v ≤ x) :
    (v' + 1) * l.length ≤ l.sum + l.length + (v' - v) * (l.countP (fun x => decide (x < v'))) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hall x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.sum_cons, List.countP_cons]
    have hmul : (v' + 1) * (xs.length + 1) = (v' + 1) * xs.length + (v' + 1) := by ring
    rw [hmul]
    by_cases hlt : x < v'
    · simp only [decide_eq_true hlt, ↓reduceIte]
      have hm2 : (v' - v) * (List.countP (fun x => decide (x < v')) xs + 1) =
          (v' - v) * List.countP (fun x => decide (x < v')) xs + (v' - v) := by ring
      rw [hm2]; omega
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, add_zero]; omega

private lemma countP_lt_drop_le (l : List ℕ) (k v' : ℕ) :
    (l.drop k).countP (fun x => decide (x < v')) ≤ l.countP (fun x => decide (x < v')) := by
  have h1 : l.countP (fun x => decide (x < v')) =
      (l.take k).countP (fun x => decide (x < v')) + (l.drop k).countP (fun x => decide (x < v')) := by
    rw [← List.countP_append, List.take_append_drop]
  omega

private lemma countP_lt_filter_ge_eq (l : List ℕ) {v v' : ℕ} (hvv' : v ≤ v') :
    (l.filter (fun x => decide (v ≤ x))).countP (fun x => decide (x < v')) =
      countGe l v - countGe l v' := by
  have h1 : ∀ a : List ℕ, (a.filter (fun x => decide (v ≤ x))).countP (fun x => decide (x < v')) +
      countGe a v' = countGe a v := by
    intro a; induction a with
    | nil => simp [countGe]
    | cons x xs ih =>
      have hcg : ∀ t : ℕ, countGe (x :: xs) t = (if t ≤ x then 1 else 0) + countGe xs t := fun t => by
        simp only [countGe, List.filter_cons]
        by_cases ht : t ≤ x
        · simp [ht]; omega
        · simp [ht]
      rw [hcg v, hcg v', List.filter_cons]
      by_cases hv : v ≤ x
      · rw [if_pos (decide_eq_true hv), if_pos hv, List.countP_cons]
        by_cases hv' : v' ≤ x
        · have hnlt : ¬ x < v' := by omega
          rw [if_pos hv', if_neg (by simp [hnlt])]; omega
        · have hlt : x < v' := by omega
          rw [if_neg hv', if_pos (decide_eq_true hlt)]; omega
      · have hnv' : ¬ v' ≤ x := by omega
        rw [if_neg (by simp [hv]), if_neg hv, if_neg hnv']; omega
  have := h1 l; omega

/-- Two-tier star-packing upper bound: for any `v ≤ v'`,
`(v' + 1) * starPackCapGe l v V ≤ V + (v' - v) * (countGe l v - countGe l v')`. -/
lemma starPackCapGe_two_tier (l : List ℕ) {v v' : ℕ} (hvv' : v ≤ v') (V : ℕ) :
    (v' + 1) * starPackCapGe l v V ≤ V + (v' - v) * (countGe l v - countGe l v') := by
  let fl := l.filter (fun x => decide (v ≤ x))
  let m := starPackCap fl V
  have ⟨hmle, hmsum⟩ := starPackCap_mem_spec fl V
  have hlen : (fl.drop (fl.length - m)).length = m := by simp; omega
  have hge_v : ∀ x ∈ fl.drop (fl.length - m), v ≤ x := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_drop hx)).2
  have htier := list_sum_two_tier (fl.drop (fl.length - m)) hvv' hge_v
  rw [hlen] at htier
  have hcp := le_trans (countP_lt_drop_le fl (fl.length - m) v')
    (le_of_eq (countP_lt_filter_ge_eq l hvv'))
  have hmul := Nat.mul_le_mul_left (v' - v) hcp
  have hmsum' : (fl.drop (fl.length - m)).sum + m ≤ V := hmsum
  change (v' + 1) * m ≤ V + (v' - v) * (countGe l v - countGe l v')
  omega

/-- Special case `v = 1, v' = 2` for `starPackCap` on valid sequences. -/
lemma starPackCap_two_tier_one_two {a : List ℕ} (ha : IsValidSeq a) (V : ℕ) :
    3 * starPackCap a V ≤ V + (a.length - countGe a 2) := by
  have hfl : a.filter (fun x => decide (1 ≤ x)) = a :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (ha.2.1 x hx))
  have h1 := starPackCapGe_two_tier a (v := 1) (v' := 2) (by omega) V
  rw [starPackCapGe, hfl, ns_countGe_one_eq_length ha] at h1
  simpa using h1

/-! ### 2. Per-Component `gap2Q` Absorption for `Ks₁` / `Ks₂` -/

private lemma card_stars_internal_Ks_ge_le {N u : ℕ} {G H_sub : SimpleGraph (Fin N)}
    (hH_le : H_sub ≤ G) {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {Ks_sub : Finset (Finset (Fin N))} (hsub : Ks_sub ⊆ Ks.toFinset)
    {b : Finset (Fin N) → ℕ}
    (hb : ∀ K ∈ Ks_sub, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ b K)
    {a : List ℕ} (c : (starForestL a).Copy H_sub) :
    (Finset.univ.filter (fun i : Fin a.length =>
      u ≤ a[i] ∧ ∃ K ∈ Ks_sub, ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)).card ≤
      ∑ K ∈ Ks_sub, (K.card + b K) / (u + 1) := by
  set I := Finset.univ.filter (fun i : Fin a.length =>
    u ≤ a[i] ∧ ∃ K ∈ Ks_sub, ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  have hcov : I ⊆ Ks_sub.biUnion (fun K =>
      Finset.univ.filter (fun i : Fin a.length => u ≤ a[i] ∧ c ⟨i, 0⟩ ∈ K)) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hu, K, hK, _, h0, _⟩
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, h0⟩⟩
  refine le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le ?_)
  refine Finset.sum_le_sum (fun K hK => ?_)
  set J := Finset.univ.filter (fun i : Fin a.length => u ≤ a[i] ∧ c ⟨i, 0⟩ ∈ K)
  have hK_mem : K ∈ Ks := List.mem_toFinset.mp (hsub hK)
  have hleaf_inj : ∀ i : Fin a.length, Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) :=
    fun i _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
  let V_in : Fin a.length → Finset (Fin N) := fun i =>
    insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).image (fun l => c ⟨i, l.succ⟩))
  let E_out : Fin a.length → Finset (Fin N) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)).image (fun l => c ⟨i, l.succ⟩)
  have hVin_sub : J.biUnion V_in ⊆ K := by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
    rcases Finset.mem_insert.mp hxi with rfl | h2
    · exact (Finset.mem_filter.mp hiJ).2.2
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
  have hVin_disj : (J : Set (Fin a.length)).PairwiseDisjoint V_in := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂)
    rw [Finset.disjoint_left]; intro x h1 h2
    have hg : ∀ i, x ∈ V_in i → ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
      rcases Finset.mem_insert.mp hx with rfl | h'
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
    exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
  have hsum_in : ∑ i ∈ J, (V_in i).card ≤ K.card := by
    rw [← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
  have hEout_le : ∀ i ∈ J, (E_out i).card ≤ (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
    intro i hiJ
    have h0K : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hiJ).2.2
    rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
    rw [mem_neighborFinset, delIntEdgesList_adj_iff]
    refine ⟨hH_le (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)), ?_⟩
    rintro K' hK' ⟨h0K', hlK'⟩
    by_cases heq : K' = K
    · subst heq; exact (Finset.mem_filter.mp hl).2 hlK'
    · exact Finset.disjoint_left.mp (hdisj.forall hK' hK_mem heq) h0K' h0K
  have hsum_out : ∑ i ∈ J, (E_out i).card ≤ b K := by
    calc ∑ i ∈ J, (E_out i).card
        ≤ ∑ i ∈ J, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
      _ = ∑ x ∈ J.image (fun i => c ⟨i, 0⟩), (delIntEdgesList G Ks).degree x := by
          rw [Finset.sum_image (f := fun x => (delIntEdgesList G Ks).degree x)
            (g := fun i : Fin a.length => c ⟨i, 0⟩) (fun _ _ _ _ h => congrArg Sigma.fst (c.injective h))]
      _ ≤ ∑ x ∈ K, (delIntEdgesList G Ks).degree x :=
          Finset.sum_le_sum_of_subset (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
            exact (Finset.mem_filter.mp hi).2.2)
      _ ≤ b K := hb K hK
  have hper : ∀ i ∈ J, u + 1 ≤ (V_in i).card + (E_out i).card := fun i hi => by
    have hu : u ≤ a[i] := (Finset.mem_filter.mp hi).2.1
    have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).image
        (fun l => c ⟨i, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
    dsimp only [V_in, E_out]
    rw [Finset.card_insert_of_notMem hnot0,
        Finset.card_image_of_injective _ (hleaf_inj i),
        Finset.card_image_of_injective _ (hleaf_inj i)]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l : Fin a[i] => c ⟨i, l.succ⟩ ∈ K)
    rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
  have hmul : (u + 1) * J.card ≤ K.card + b K := by
    calc (u + 1) * J.card = ∑ _i ∈ J, (u + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ J, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper
      _ = (∑ i ∈ J, (V_in i).card) + ∑ i ∈ J, (E_out i).card := Finset.sum_add_distrib
      _ ≤ K.card + b K := Nat.add_le_add hsum_in hsum_out
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)

/-! ### 3. Multi-Component Smart-`U_K` Obstruction (`lemma43_multi_smart`) -/

/-- The red component count for a fixed coloring is controlled by any upper bound on its red boundary degree. -/
theorem multi_smart_of_coloring {N u v t : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U : Finset (Fin N)} {bf : Finset (Fin N) → ℕ}
    (hbf : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ bf K)
    {R₀ : SimpleGraph (Fin N)} {b_R : ℕ}
    (hR₀deg : ∀ x, R₀.degree x ≤ u - 1)
    (hB₀deg : ∀ x, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U \ R₀).degree x ≤ v - 1)
    (hboundary : ∑ x ∈ K_star, R₀.degree x ≤ b_R)
    (hu2 : 2 ≤ u) (hv1 : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe a u (K_star.card - t + (b_R - t)) +
        (∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)) < countGe a u)
    (hgt_b : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, (K.card + bf K) / (v + 1)) +
        X.card + t < countGe b v) :
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)
    let mR := starPackCapGe a u (K_star.card - t + (b_R - t))
    countGe a u + countGe b v ≤ mR + Q₁ + Q₂ + X.card + t + 1 + U.card := by
  intro Ks₂ Q₁ Q₂ mR
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  obtain ⟨U_K, hUK_sub, hUK_card, hUK_rem⟩ :=
    exists_subset_rem_sum_le K_star (fun x => R₀.degree x) ht_le
  set K_red := K_star \ U_K
  have hKred_card : K_red.card = K_star.card - t := by
    rw [Finset.card_sdiff_of_subset hUK_sub, hUK_card]
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left U.card (countGe a u - 1 - mR - Q₁))
  set U_B := U \ U_R
  have hUB_card : U_B.card = U.card - U_R.card := Finset.card_sdiff_of_subset hUR_sub
  let R : SimpleGraph (Fin N) := {
    Adj := fun x y => G.Adj x y ∧
      ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨
       (x ∈ K_red ∧ y ∈ K_red) ∨
       ((delIntEdgesList G Ks).Adj x y ∧ (x ∈ U_R ∨ y ∈ U_R)) ∨
       R₀.Adj x y)
    symm := ⟨fun _ _ ⟨hG, h⟩ => ⟨hG.symm, by
      rcases h with ⟨K, hK', hx, hy⟩ | ⟨hx, hy⟩ | ⟨hd, hx⟩ | hR
      · exact Or.inl ⟨K, hK', hy, hx⟩
      · exact Or.inr (Or.inl ⟨hy, hx⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hd.symm, hx.symm⟩))
      · exact Or.inr (Or.inr (Or.inr hR.symm))⟩⟩
    loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ G := fun _ _ h => h.1
  rcases hArr R hR_le with hred | hblue
  · exfalso
    obtain ⟨c⟩ := hred
    have hleaf_inj : ∀ i : Fin a.length, Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) :=
      fun i _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
    let Big := Finset.univ.filter (fun i : Fin a.length => u ≤ a[i])
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length =>
      u ≤ a[i] ∧ ∃ K ∈ Ks₁, ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    let I_UR := Finset.univ.filter (fun i : Fin a.length =>
      ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ Q₁ :=
      card_stars_internal_Ks_ge_le hR_le hdisj
        (Subset.trans hKs₁ (Finset.erase_subset ..))
        (fun K hK' => hbf K (List.mem_toFinset.mp ((Finset.erase_subset ..) (hKs₁ hK')))) c
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    let J := Big \ (I_K₁ ∪ I_UR)
    have hJ_ctr : ∀ i ∈ J, c ⟨i, 0⟩ ∈ K_red := by
      intro i hi
      have hbi : u ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      by_contra hnotK
      have hsub : ((Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩)) ⊆
          R₀.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hRadj.2 with ⟨K, hK', h0, hl⟩ | hKr | ⟨_, hUR⟩ | hR0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi, K, hK', l, h0, hl⟩) hnotK₁
        · exact absurd hKr.1 hnotK
        · rcases hUR with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
        · exact hR0
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (hleaf_inj i),
          Finset.card_univ, Fintype.card_fin, R₀.card_neighborFinset_eq_degree] at hc
      have := hR₀deg (c ⟨i, 0⟩); omega
    let V_in : Fin a.length → Finset (Fin N) := fun i =>
      insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_red)).image (fun l => c ⟨i, l.succ⟩))
    let E_out : Fin a.length → Finset (Fin N) := fun i =>
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_red)).image (fun l => c ⟨i, l.succ⟩)
    have hVin_sub : J.biUnion V_in ⊆ K_red := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
      rcases Finset.mem_insert.mp hxi with rfl | h2
      · exact hJ_ctr i hiJ
      · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
    have hVin_disj : (J : Set (Fin a.length)).PairwiseDisjoint V_in := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      have hg : ∀ i, x ∈ V_in i → ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
        rcases Finset.mem_insert.mp hx with rfl | h'
        · exact ⟨0, rfl⟩
        · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
      obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
      exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
    have hEout_le : ∀ i ∈ J, (E_out i).card ≤ R₀.degree (c ⟨i, 0⟩) := by
      intro i hiJ
      have hbi : u ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiJ).1).2
      have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_right _ h1)
      rw [← R₀.card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun w hw => ?_)
      rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      rw [mem_neighborFinset]
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hRadj.2 with ⟨K, hK', h0, hl'⟩ | hKr | ⟨_, hUR⟩ | hR0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi, K, hK', l, h0, hl'⟩) hnotK₁
      · exact absurd hKr.2 (Finset.mem_filter.mp hl).2
      · rcases hUR with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
      · exact hR0
    have hsum_in : ∑ i ∈ J, (V_in i).card ≤ K_star.card - t := by
      rw [← hKred_card, ← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
    have hsum_out : ∑ i ∈ J, (E_out i).card ≤ b_R - t := by
      calc ∑ i ∈ J, (E_out i).card
          ≤ ∑ i ∈ J, R₀.degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
        _ = ∑ x ∈ J.image (fun i => c ⟨i, 0⟩), R₀.degree x := by
            rw [Finset.sum_image (f := fun x => R₀.degree x)
              (g := fun i : Fin a.length => c ⟨i, 0⟩) (fun _ _ _ _ h => congrArg Sigma.fst (c.injective h))]
        _ ≤ ∑ x ∈ K_red, R₀.degree x :=
            Finset.sum_le_sum_of_subset (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hJ_ctr i hi)
        _ ≤ b_R - t := hUK_rem.trans (Nat.sub_le_sub_right hboundary t)
    have hper_star : ∀ i ∈ J, a[i] + 1 ≤ (V_in i).card + (E_out i).card := fun i _ => by
      have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_red)).image
          (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
      dsimp only [V_in, E_out]
      rw [Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (hleaf_inj i),
          Finset.card_image_of_injective _ (hleaf_inj i)]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
        (p := fun l : Fin a[i] => c ⟨i, l.succ⟩ ∈ K_red)
      rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
    have hsum_J : ∑ i ∈ J, (a[i] + 1) ≤ K_star.card - t + (b_R - t) :=
      le_trans (Finset.sum_le_sum hper_star) (by rw [Finset.sum_add_distrib]; exact Nat.add_le_add hsum_in hsum_out)
    have hBig_card : Big.card = countGe a u := (countGe_eq_card_fin a u).symm
    have hJ_ge : countGe a u - Q₁ - U_R.card ≤ J.card := by
      have h1 : Big.card ≤ J.card + (I_K₁ ∪ I_UR).card := by
        have hsub' : Big ⊆ J ∪ (I_K₁ ∪ I_UR) := fun x hx => by
          by_cases h : x ∈ I_K₁ ∪ I_UR
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        exact le_trans (Finset.card_le_card hsub') (Finset.card_union_le ..)
      have h2 : (I_K₁ ∪ I_UR).card ≤ I_K₁.card + I_UR.card := Finset.card_union_le ..
      omega
    have hJ_pack : J.card ≤ mR :=
      card_le_starPackCapGe_of_sum_le ha.2.2
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2) hsum_J
    have hUR_le : U_R.card ≤ countGe a u - 1 - mR - Q₁ := by rw [hUR_card]; exact Nat.min_le_right ..
    dsimp only [mR, Q₁] at *; omega
  · obtain ⟨c⟩ := hblue
    have hleaf_inj : ∀ i : Fin b.length, Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) :=
      fun i _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
    have hGR_le : G \ R ≤ G := fun _ _ h => h.1
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length =>
      v ≤ b[i] ∧ ∃ K ∈ Ks₂, ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    let I_UK := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_K)
    let I_UB := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_B)
    have hKs₂_sub : Ks₂ ⊆ Ks.toFinset := Subset.trans Finset.sdiff_subset (Finset.erase_subset ..)
    have hIK₂_le : I_K₂.card ≤ Q₂ :=
      card_stars_internal_Ks_ge_le hGR_le hdisj hKs₂_sub
        (fun K hK' => hbf K (List.mem_toFinset.mp (hKs₂_sub hK'))) c
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIUK_le : I_UK.card ≤ U_K.card := stars_touching_le_card c U_K
    have hIUB_le : I_UB.card ≤ U_B.card := stars_touching_le_card c U_B
    let BigB := Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])
    have hBigB_sub : BigB ⊆ I_K₂ ∪ I_X ∪ I_UK ∪ I_UB := by
      intro i hi; by_contra hnot
      have hbi : v ≤ b[i] := (Finset.mem_filter.mp hi).2
      have hnotK₂ : i ∉ I_K₂ := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hnotUK : i ∉ I_UK := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotUB : i ∉ I_UB := fun h => hnot (Finset.mem_union_right _ h)
      have hsub : ((Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩)) ⊆
          (deleteVertsEdges H U \ R₀).neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        have hGadj : G.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := hBadj.1
        have hnotR : ¬ R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := hBadj.2
        have hdel : (delIntEdgesList G Ks).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
          rw [delIntEdgesList_adj_iff]; refine ⟨hGadj, ?_⟩
          rintro K hKm ⟨h0K, hlK⟩
          by_cases hKe : K = K_star
          · subst hKe
            have h0nUK : c ⟨i, 0⟩ ∉ U_K := fun h => hnotUK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
            have hlnUK : c ⟨i, l.succ⟩ ∉ U_K := fun h => hnotUK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
            exact hnotR ⟨hGadj, Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨h0K, h0nUK⟩, Finset.mem_sdiff.mpr ⟨hlK, hlnUK⟩⟩)⟩
          · by_cases hK1 : K ∈ Ks₁
            · exact hnotR ⟨hGadj, Or.inl ⟨K, hK1, h0K, hlK⟩⟩
            · have hK2 : K ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩
              exact hnotK₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi, K, hK2, l, h0K, hlK⟩)
        have h0nX : c ⟨i, 0⟩ ∉ X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
        have hlnX : c ⟨i, l.succ⟩ ∉ X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
        have h0nU : c ⟨i, 0⟩ ∉ U := fun h => by
          by_cases hUR : c ⟨i, 0⟩ ∈ U_R
          · exact hnotR ⟨hGadj, Or.inr (Or.inr (Or.inl ⟨hdel, Or.inl hUR⟩))⟩
          · exact hnotUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_sdiff.mpr ⟨h, hUR⟩⟩)
        have hlnU : c ⟨i, l.succ⟩ ∉ U := fun h => by
          by_cases hUR : c ⟨i, l.succ⟩ ∈ U_R
          · exact hnotR ⟨hGadj, Or.inr (Or.inr (Or.inl ⟨hdel, Or.inr hUR⟩))⟩
          · exact hnotUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_sdiff.mpr ⟨h, hUR⟩⟩)
        exact ⟨⟨⟨hdel, h0nX, hlnX⟩, h0nU, hlnU⟩, fun hR0 => hnotR ⟨hGadj, Or.inr (Or.inr (Or.inr hR0))⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (hleaf_inj i),
          Finset.card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hBdeg' := hB₀deg (c ⟨i, 0⟩)
      change (deleteVertsEdges H U \ R₀).degree (c ⟨i, 0⟩) ≤ v - 1 at hBdeg'
      omega
    have hBigB_card : BigB.card = countGe b v := (countGe_eq_card_fin b v).symm
    have hcard_le : countGe b v ≤ Q₂ + X.card + t + U_B.card := by
      have h1 := Finset.card_le_card hBigB_sub
      have h2 := Finset.card_union_le (I_K₂ ∪ I_X ∪ I_UK) I_UB
      have h3 := Finset.card_union_le (I_K₂ ∪ I_X) I_UK
      have h4 := Finset.card_union_le I_K₂ I_X
      omega
    have hmin_ge : countGe a u - 1 - mR - Q₁ ≤ U.card := by
      by_contra hlt; push Not at hlt
      have hUR_eq : U_R.card = U.card := by rw [hUR_card]; omega
      dsimp only [Q₂, Ks₂] at *; omega
    have hUR_eq : U_R.card = countGe a u - 1 - mR - Q₁ := by rw [hUR_card]; omega
    dsimp only [mR, Q₁, Q₂, Ks₂] at *; omega

/-- Multi-component smart-`U_K` obstruction (Red side): adds per-component `gap2Q` gains from
ALL `K ∈ Ks₁` and ALL `K ∈ Ks₂` directly onto `tauAB H (u - 1) (v - 1)`. -/
theorem lemma43_multi_smart {N u v t : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (_hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bf : Finset (Fin N) → ℕ}
    (hbf : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ bf K)
    (hu2 : 2 ≤ u) (hv1 : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe a u (K_star.card - t + (noTrigBCap (bf K_star) u v - t)) +
        (∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)) < countGe a u)
    (hgt_b : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, (K.card + bf K) / (v + 1)) +
        X.card + t < countGe b v) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)
    let mR := starPackCapGe a u (K_star.card - t + (noTrigBCap (bf K_star) u v - t))
    countGe a u + countGe b v ≤ mR + Q₁ + Q₂ + X.card + t + 1 + tauAB H (u - 1) (v - 1) := by
  intro H Ks₂ Q₁ Q₂ mR
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (u - 1) (v - 1)
  have hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bf K_star := hbf K_star hK
  obtain ⟨R₀, _, hR₀deg, hB₀deg, hR₀_bdry⟩ := exists_ab_coloring_bdry_le hbstar hUcol
  rw [← hUcard]
  exact multi_smart_of_coloring ha hArr hdisj hK hKs₁ hbf hR₀deg hB₀deg
    hR₀_bdry hu2 hv1 ht_le hgt_a hgt_b

/-- Symmetric Blue-side multi-component smart-`U_K` obstruction. -/
theorem lemma43_multi_smart_symm {N u v t : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bf : Finset (Fin N) → ℕ}
    (hbf : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ bf K)
    (hu1 : 1 ≤ u) (hv2 : 2 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_b : starPackCapGe (b.drop X.card) v (K_star.card - t + (noTrigBCap (bf K_star) u v - t)) +
        (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, (K.card + bf K) / (v + 1)) < countGe (b.drop X.card) v)
    (hgt_a : (∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)) + t < countGe a u) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)
    let mB := starPackCapGe (b.drop X.card) v (K_star.card - t + (noTrigBCap (bf K_star) u v - t))
    countGe a u + countGe (b.drop X.card) v ≤ mB + Q₁ + Q₂ + t + 1 + tauAB H (u - 1) (v - 1) := by
  intro H Ks₂ Q₁ Q₂ mB
  set G₁ := deleteVertsEdges G X
  have hX_lt : X.card < b.length := by
    by_contra hge; push Not at hge
    have h0 : countGe (b.drop X.card) v = 0 := by rw [List.drop_eq_nil_of_le hge]; simp [countGe]
    omega
  have hb1 : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hX_lt
  have hG1_arr : Arrows G₁ (starForestL a) (starForestL (b.drop X.card)) :=
    arrows_deleteVertsEdges_right ha hb hArr X hX_lt
  have hG1_sw : Arrows G₁ (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_symm hG1_arr
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hbf1 : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G₁ Ks).degree x ≤ bf K := fun K hKm => by
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (hbf K hKm)
    rw [← (delIntEdgesList G₁ Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
    exact ⟨(deleteVertsEdges_le G X) hw.1, hw.2⟩
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    ext x y; simp only [H, G₁, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
      not_false_eq_true, and_true]; tauto
  have hgt_b' : starPackCapGe (b.drop X.card) v (K_star.card - t + (noTrigBCap (bf K_star) v u - t)) +
      (∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)) < countGe (b.drop X.card) v := by
    rw [← noTrigBCap_comm]; exact hgt_b
  have hgt_a' : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, (K.card + bf K) / (u + 1)) +
      (∅ : Finset (Fin N)).card + t < countGe a u := by
    rw [hdiff_eq, Finset.card_empty, add_zero]; exact hgt_a
  have hres := lemma43_multi_smart hb1 ha hG1_sw hdisj hK hKs₂_sub (X := ∅) hbf1 hv2 hu1 ht_le hgt_b' hgt_a'
  dsimp only at hres
  rw [hH_eq, hdiff_eq, Finset.card_empty, add_zero, tauAB_comm, ← noTrigBCap_comm] at hres
  change countGe (b.drop X.card) v + countGe a u ≤ mB + Q₂ + Q₁ + t + 1 + tauAB H (u - 1) (v - 1) at hres
  omega

end Erdos561
