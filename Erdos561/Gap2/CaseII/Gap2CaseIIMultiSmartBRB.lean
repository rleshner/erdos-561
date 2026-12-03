module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigTools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma card_stars_internal_Ks_ge_le_brb {N u : ℕ} {G H_sub : SimpleGraph (Fin N)}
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
    intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨hu, K, hK, _, h0, _⟩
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

private lemma degree_add_sdiff_le_super_brb {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)}
    (hle : G₁ ≤ G₂) (x : Fin N) :
    G₁.degree x + (G₂ \ G₁).degree x ≤ G₂.degree x := by
  rw [← G₁.card_neighborFinset_eq_degree, ← (G₂ \ G₁).card_neighborFinset_eq_degree,
      ← G₂.card_neighborFinset_eq_degree]
  have hd : Disjoint (G₁.neighborFinset x) ((G₂ \ G₁).neighborFinset x) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    exact ((mem_neighborFinset ..).mp h2).2 ((mem_neighborFinset ..).mp h1)
  rw [← Finset.card_union_of_disjoint hd]
  refine Finset.card_le_card (fun y hy => ?_)
  rw [mem_neighborFinset]
  rcases Finset.mem_union.mp hy with h1 | h2
  · exact hle ((mem_neighborFinset ..).mp h1)
  · exact ((mem_neighborFinset ..).mp h2).1

/-- Red-side core of `lemma43_multi_smart_bRB` for a fixed `(U, R₀)` `(u - 1, v - 1)`-coloring of `H`. -/
private theorem lemma43_multi_smart_bRB_core {N u v t : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (_hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U : Finset (Fin N)} {bf : Finset (Fin N) → ℕ}
    (hbf : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ bf K)
    {R₀ : SimpleGraph (Fin N)}
    (_hR₀le : R₀ ≤ deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U)
    (hR₀deg : ∀ x, R₀.degree x ≤ u - 1)
    (hB₀deg : ∀ x, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U \ R₀).degree x ≤ v - 1)
    (hu2 : 2 ≤ u) (_hv1 : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe a u (K_star.card - t + ((∑ x ∈ K_star, R₀.degree x) - t)) +
        (∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)) < countGe a u)
    (hgt_b : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, (K.card + bf K) / (v + 1)) +
        X.card + t < countGe b v) :
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)
    let mR := starPackCapGe a u (K_star.card - t + ((∑ x ∈ K_star, R₀.degree x) - t))
    countGe a u + countGe b v ≤ mR + Q₁ + Q₂ + X.card + t + 1 + U.card := by
  intro Ks₂ Q₁ Q₂ mR
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set b_R := ∑ x ∈ K_star, R₀.degree x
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
      card_stars_internal_Ks_ge_le_brb hR_le hdisj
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
        _ ≤ b_R - t := hUK_rem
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
    dsimp only [mR, Q₁, b_R] at *; omega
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
      card_stars_internal_Ks_ge_le_brb hGR_le hdisj hKs₂_sub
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
    dsimp only [mR, Q₁, Q₂, Ks₂, b_R] at *; omega

/-- Simultaneous Red (`b_R`) and Blue (`b_B`) multi-component smart-`U_K` obstruction with
`b_R + b_B ≤ bf K_star`! -/
theorem lemma43_multi_smart_bRB {N u v : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bf : Finset (Fin N) → ℕ}
    (hbf : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ bf K)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)
    ∃ b_R b_B : ℕ, b_R + b_B ≤ bf K_star ∧
      (∀ t : ℕ, 2 ≤ u → t ≤ K_star.card →
        starPackCapGe a u (K_star.card - t + (b_R - t)) + Q₁ < countGe a u →
        Q₂ + X.card + t < countGe b v →
        countGe a u + countGe b v ≤
          starPackCapGe a u (K_star.card - t + (b_R - t)) + Q₁ + Q₂ + X.card + t + 1 + tauAB H (u - 1) (v - 1)) ∧
      (∀ t : ℕ, 2 ≤ v → t ≤ K_star.card →
        starPackCapGe (b.drop X.card) v (K_star.card - t + (b_B - t)) + Q₂ < countGe (b.drop X.card) v →
        Q₁ + t < countGe a u →
        countGe a u + countGe (b.drop X.card) v ≤
          starPackCapGe (b.drop X.card) v (K_star.card - t + (b_B - t)) + Q₁ + Q₂ + t + 1 + tauAB H (u - 1) (v - 1)) := by
  intro H Ks₂ Q₁ Q₂
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (u - 1) (v - 1)
  rcases hUcol with ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩
  set B₀ := deleteVertsEdges H U \ R₀
  set b_R := ∑ x ∈ K_star, R₀.degree x
  set b_B := ∑ x ∈ K_star, B₀.degree x
  have hbRB : b_R + b_B ≤ bf K_star := by
    refine le_trans ?_ (hbf K_star hK)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun x _ => ?_)
    have h1 := degree_add_sdiff_le_super_brb hR₀le x
    have h2 : (deleteVertsEdges H U).degree x ≤ (delIntEdgesList G Ks).degree x := by
      rw [← (deleteVertsEdges H U).card_neighborFinset_eq_degree,
          ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr
        ((mem_neighborFinset ..).mp hw).1.1)
    have hB_eq : B₀.degree x = (deleteVertsEdges H U \ R₀).degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
    omega
  refine ⟨b_R, b_B, hbRB, ?_, ?_⟩
  · intro t hu2 ht_le hgt_a hgt_b
    rw [← hUcard]
    exact lemma43_multi_smart_bRB_core ha hb hArr hdisj hK hKs₁ hbf hR₀le hR₀deg hB₀deg hu2 hv1 ht_le hgt_a hgt_b
  · intro t hv2 ht_le hgt_b hgt_a
    have hXb : X.card < b.length := by
      by_contra hge; push Not at hge
      have h0 : countGe (b.drop X.card) v = 0 := by rw [List.drop_eq_nil_of_le hge]; simp [countGe]
      omega
    set G₁ := deleteVertsEdges G X
    set b₁ := b.drop X.card
    have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
    have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
      arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
    have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
    have hKs₂_compl : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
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
    have hB₀le : B₀ ≤ deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U := by
      rw [hH_eq]; exact fun _ _ h => h.1
    have hR₀_eq : deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀ = R₀ := by
      rw [hH_eq]; ext x y; simp only [B₀, SimpleGraph.sdiff_adj]
      constructor
      · rintro ⟨h1, h2⟩; by_contra h3; exact h2 ⟨h1, h3⟩
      · intro h; exact ⟨hR₀le h, fun h2 => h2.2 h⟩
    have hB₀deg' : ∀ x, B₀.degree x ≤ v - 1 := hB₀deg
    have hR₀deg' : ∀ x, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x ≤ u - 1 := fun x => by
      have heq : (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x = R₀.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext y; rw [mem_neighborFinset, mem_neighborFinset, hR₀_eq]
      rw [heq]; exact hR₀deg x
    have hgt_a' : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, (K.card + bf K) / (u + 1)) +
        (∅ : Finset (Fin N)).card + t < countGe a u := by
      rw [hKs₂_compl, Finset.card_empty, add_zero]; exact hgt_a
    have hgt_b' : starPackCapGe b₁ v (K_star.card - t + ((∑ x ∈ K_star, B₀.degree x) - t)) +
        (∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)) < countGe b₁ v := by
      convert hgt_b using 1
    have hres := lemma43_multi_smart_bRB_core hb₁_val ha hArr1 hdisj hK hKs₂_sub (X := ∅) (U := U)
      hbf1 hB₀le (by convert hB₀deg') (by convert hR₀deg') hv2 hu1 ht_le (by convert hgt_b') hgt_a'
    dsimp only at hres
    rw [hKs₂_compl, Finset.card_empty, add_zero, hUcard] at hres
    have hres' : countGe b₁ v + countGe a u ≤
        starPackCapGe b₁ v (K_star.card - t + (b_B - t)) + Q₂ + Q₁ + t + 1 + tauAB H (u - 1) (v - 1) := by
      dsimp only [b_B, Q₁, Q₂]; convert hres using 7
      congr 2; exact Finset.sum_congr rfl (fun x _ => by convert rfl)
    omega

/-- Unified `TrappedWitness` wrapper combining split `b_R + b_B ≤ w.b_star` AND multi-component
`G_R, G_B` gains (for both `|Ks| = 1` and `|Ks| ≥ 2`)! -/
lemma witness_multi_smart_bRB_full {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    ∃ G_R G_B b_R b_B : ℕ, b_R + b_B ≤ w.b_star ∧
      (w.b_star = 0 ∨ w.b_star ≤ 6 * (G_R + G_B) + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
        (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R →
        layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
        (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B →
        layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hbase := noTrig_layerW_le_add_tauAB ctx w.hhT w hu2 hv2
  by_cases hKs2 : 2 ≤ ctx.Ks.length
  · let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
    let Q₁ := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)
    have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
      intro K hKm d hd
      have hKb := ctx.hK_bounds hKm; have hodd := ctx.hodd K hKm
      have h1 : (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
        rw [← hodd]; exact Nat.div_le_div_left (by omega) (by omega)
      have h3 := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3; omega
    have hQ₁_le : Q₁ ≤ w.W₁ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))) w.u hu2)
    have hQ₂_le : Q₂ ≤ w.W₂ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)) w.v hv2)
    let G_R := w.W₁ - Q₁
    let G_B := w.W₂ - Q₂
    have hK₂_gap : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B := by
      intro K₂ hK₂m hne
      have hK₂e : K₂ ∈ ctx.Ks.toFinset.erase w.K_star := Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hK₂m⟩
      have hodd2 := ctx.hodd K₂ hK₂m
      by_cases hK₂1 : K₂ ∈ w.Ks₁
      · have he1 := Finset.add_sum_erase w.Ks₁ (fun K => K.card / 2) hK₂1
        have he2 := Finset.add_sum_erase w.Ks₁ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)) hK₂1
        have hrest := Finset.sum_le_sum (s := w.Ks₁.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)) (g := fun K => K.card / 2)
          (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ (Finset.mem_of_mem_erase hK)))) w.u hu2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (w.u + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G_R, TrappedWitness.W₁, Q₁]; omega
      · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
        have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
        have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)) hK₂2
        have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
          (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)) (g := fun K => K.card / 2)
          (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hK)).1)) w.v hv2)
        have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (w.v + 1) ≤ (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
          rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
        dsimp only [G_B, TrappedWitness.W₂, Q₂, Ks₂] at he1 he2 hrest ⊢; omega
    have hb_G : w.b_star ≤ 6 * (G_R + G_B) + 1 := by
      have hcard_er : 1 ≤ (ctx.Ks.toFinset.erase w.K_star).card := by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr w.hK), List.toFinset_card_of_nodup ctx.hnd]; omega
      obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (ctx.Ks.toFinset.erase w.K_star).card)
      have hK₂m : K₂ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
      have hne : K₂ ≠ w.K_star := (Finset.mem_erase.mp hK₂e).1
      have hKb1 := ctx.hK_bounds w.hK; have hKb2 := ctx.hK_bounds hK₂m
      have hwb := (w_sub_q2_of_b ctx.hD5 hKb1.1 hKb2.2.2.2 hKb2.1).2
      have hgap := hK₂_gap K₂ hK₂m hne
      dsimp only [TrappedWitness.b_star] at *; omega
    have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
      fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
    have hca : countGe w.a w.u = w.W₁ + w.x_u := by
      have h1 := ns_countGe_drop_antitone w.ha.2.2 w.W₁ w.u
      have h2 : 2 ≤ w.x_u := by have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
      change w.x_u = countGe w.a w.u - w.W₁ at h1; omega
    have hcb : countGe w.b w.v = w.W₂ + ctx.X.card + w.y_v := by
      have h1 := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) w.v
      have h2 : 2 ≤ w.y_v := w.hyv_lo
      change w.y_v = countGe w.b w.v - (w.W₂ + ctx.X.card) at h1; omega
    have hcbX : countGe (w.b.drop ctx.X.card) w.v = w.W₂ + w.y_v := by
      rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card w.v, hcb]; omega
    obtain ⟨b_R, b_B, hbRB, hRed, hBlue⟩ :=
      lemma43_multi_smart_bRB w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf w.hu1 w.hv1
    refine ⟨G_R, G_B, b_R, b_B, hbRB, Or.inr hb_G, hK₂_gap, ?_, ?_⟩
    · intro t ht hty hlt
      have hcap_le : starPackCapGe w.a w.u (w.K_star.card - t + (b_R - t)) ≤
          (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div w.a w.u _
      have hobs := hRed t hu2 (by omega)
        (by change starPackCapGe w.a w.u _ + Q₁ < countGe w.a w.u; dsimp only [G_R] at hlt; omega)
        (by change Q₂ + ctx.X.card + t < countGe w.b w.v; dsimp only [G_B] at hty; omega)
      change countGe w.a w.u + countGe w.b w.v ≤
        starPackCapGe w.a w.u _ + Q₁ + Q₂ + ctx.X.card + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      dsimp only [G_R, G_B] at *; omega
    · intro t ht htx hlt
      have hcap_le : starPackCapGe (w.b.drop ctx.X.card) w.v (w.K_star.card - t + (b_B - t)) ≤
          (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div (w.b.drop ctx.X.card) w.v _
      have hobs := hBlue t hv2 (by omega)
        (by change starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₂ < countGe (w.b.drop ctx.X.card) w.v; dsimp only [G_B] at hlt; omega)
        (by change Q₁ + t < countGe w.a w.u; dsimp only [G_R] at htx; omega)
      change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
        starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₁ + Q₂ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      dsimp only [G_R, G_B] at *; omega
  · have hb0 : w.b_star = 0 := by
      by_contra hne
      have h1 : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
        le_trans (by dsimp only [TrappedWitness.b_star] at hne; omega : 1 ≤ bdryDef ctx.G ctx.D w.K_star)
          (List.le_sum_of_mem (List.mem_map_of_mem w.hK))
      exact hKs2 (htop.hb_pos_Ks2 h1)
    have hK_uniq : ∀ K₂ ∈ ctx.Ks, K₂ = w.K_star := by
      intro K₂ hK₂; by_contra hne
      have hsub2 : ({K₂, w.K_star} : Finset (Finset (Fin ctx.N))) ⊆ ctx.Ks.toFinset := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact List.mem_toFinset.mpr hK₂
        · rw [Finset.mem_singleton.mp hx2]; exact List.mem_toFinset.mpr w.hK
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup ctx.hnd] at hc; omega
    obtain ⟨b_R, b_B, hbRB, hRed, hBlue, _, _⟩ := witness_smart_bRB w hu2 hv2
    refine ⟨0, 0, b_R, b_B, hbRB, Or.inl hb0, fun K₂ hK₂ hne => absurd (hK_uniq K₂ hK₂) hne, ?_, ?_⟩
    · intro t ht hty hlt; simpa only [add_zero] using hRed t ht (by omega) (by omega)
    · intro t ht htx hlt; simpa only [add_zero] using hBlue t ht (by omega) (by omega)

end Erdos561
