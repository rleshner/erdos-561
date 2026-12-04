module

public import Erdos561.Gap2.CaseII.Gap2CaseIISymm
public import Erdos561.Gap2.CaseII.Gap2CaseIIPackAPI

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

def subGraphK_p {N : ℕ} (R : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N))) :
    SimpleGraph (Fin N) where
  Adj x y := R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
  loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩

private lemma copy_leaf_inj_p {N : ℕ} {G : SimpleGraph (Fin N)} {a : List ℕ}
    (c : (starForestL a).Copy G) (i : Fin a.length) :
    Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun _ _ heq =>
  Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)

/-- Smart `U_K` selection: for any `K : Finset α`, `f : α → ℕ`, and `t ≤ K.card`, there exists
`U ⊆ K` of cardinality `t` such that `∑ x ∈ K \ U, f x ≤ (∑ x ∈ K, f x) - t`. -/
lemma exists_subset_rem_sum_le {α : Type*} [DecidableEq α] (K : Finset α) (f : α → ℕ)
    {t : ℕ} (ht : t ≤ K.card) :
    ∃ U ⊆ K, U.card = t ∧ ∑ x ∈ K \ U, f x ≤ (∑ x ∈ K, f x) - t := by
  have hne : (K.powersetCard t).Nonempty := by
    obtain ⟨U₀, hsub, hcard⟩ := Finset.exists_subset_card_eq ht
    exact ⟨U₀, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩⟩
  obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_max_image (K.powersetCard t) (fun S => ∑ x ∈ S, f x) hne
  rcases Finset.mem_powersetCard.mp hUmem with ⟨hUK, hUcard⟩
  refine ⟨U, hUK, hUcard, ?_⟩
  by_cases hall0 : ∀ y ∈ K \ U, f y = 0
  · rw [Finset.sum_eq_zero hall0]; exact Nat.zero_le _
  · push Not at hall0
    obtain ⟨y₀, hy₀mem, hy₀ne⟩ := hall0
    have hy₀K : y₀ ∈ K := (Finset.mem_sdiff.mp hy₀mem).1
    have hy₀notU : y₀ ∉ U := (Finset.mem_sdiff.mp hy₀mem).2
    have hUpos : ∀ x ∈ U, 1 ≤ f x := by
      intro x hx
      by_contra hlt; push Not at hlt
      let U' := insert y₀ (U.erase x)
      have hy₀notEr : y₀ ∉ U.erase x := fun h => hy₀notU (Finset.mem_of_mem_erase h)
      have hU'mem : U' ∈ K.powersetCard t := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hy₀K (Subset.trans (Finset.erase_subset ..) hUK), ?_⟩
        rw [Finset.card_insert_of_notMem hy₀notEr, Finset.card_erase_of_mem hx]
        have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have hle := hUmax U' hU'mem
      have hsum_U' : ∑ z ∈ U', f z = f y₀ + ∑ z ∈ U.erase x, f z :=
        Finset.sum_insert hy₀notEr
      have hsum_U : f x + ∑ z ∈ U.erase x, f z = ∑ z ∈ U, f z :=
        Finset.add_sum_erase U f hx
      omega
    have ht_le_sum : t ≤ ∑ x ∈ U, f x := by
      calc t = ∑ _x ∈ U, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hUcard]
        _ ≤ ∑ x ∈ U, f x := Finset.sum_le_sum hUpos
    have hsplit : (∑ x ∈ K \ U, f x) + ∑ x ∈ U, f x = ∑ x ∈ K, f x := Finset.sum_sdiff hUK
    omega

set_option maxHeartbeats 400000 in
/-- A fixed coloring bounds the number of stars after deleting `t` vertices. The upper bound
on the remaining red degree can be chosen independently of the coloring. -/
theorem split_pack_of_coloring {N u v t : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U : Finset (Fin N)} {R₀ : SimpleGraph (Fin N)} {B_rem : ℕ}
    (hR₀deg : ∀ x, R₀.degree x ≤ u - 1)
    (hB₀deg : ∀ x, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U \ R₀).degree x ≤ v - 1)
    (remaining : (∑ x ∈ K_star, R₀.degree x) - t ≤ B_rem)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u
        (K_star.card - t + B_rem) <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hgt_b : t < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    countGe a' u + countGe b' v ≤
      starPackCapGe a' u (K_star.card - t + B_rem) + t + 1 + U.card := by
  intro W₁ W₂ a' b'
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let mR := starPackCapGe a' u (K_star.card - t + B_rem)
  by_contra hbig; push Not at hbig
  set B₀ := deleteVertsEdges H U \ R₀
  obtain ⟨U_K, hUK_sub, hUK_card, hKred_deg⟩ :=
    exists_subset_rem_sum_le K_star (fun x => R₀.degree x) ht_le
  set K_red := K_star \ U_K
  have hKred_card : K_red.card = K_star.card - t := by
    rw [Finset.card_sdiff_of_subset hUK_sub, hUK_card]
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left U.card (countGe a' u - 1 - mR))
  set U_B := U \ U_R
  have hUB_card : U_B.card ≤ countGe b' v - 1 - t := by
    rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]; dsimp only [mR] at hbig ⊢; omega
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_red ∧ y ∈ K_red) ∨
         (H.Adj x y ∧ (x ∈ U_R ∨ y ∈ U_R)) ∨ R₀.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨C, hC, hx, hy⟩ | ⟨hx, hy⟩ | ⟨hH, hU⟩ | hR
        · exact Or.inl ⟨C, hC, hy, hx⟩
        · exact Or.inr (Or.inl ⟨hy, hx⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hH.symm, hU.symm⟩))
        · exact Or.inr (Or.inr (Or.inr hR.symm))⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    let RK₁ := subGraphK_p R Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := by
      convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    let Big := Finset.univ.filter (fun i : Fin a.length => u ≤ a[i])
    let J := Big \ (I_K₁ ∪ I_UR)
    have hJ_ctr : ∀ i ∈ J, c ⟨i, 0⟩ ∈ K_red := by
      intro i hi
      have hBig := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      by_contra hnotK
      have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          R₀.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hRadj.2 with hK1 | hKr | ⟨_, hUR⟩ | hR0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
        · exact absurd hKr.1 hnotK
        · rcases hUR with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
        · exact hR0
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj_p c i),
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
      have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_right _ h1)
      rw [← R₀.card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun w hw => ?_)
      rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      rw [mem_neighborFinset]
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hRadj.2 with hK1 | hKr | ⟨_, hUR⟩ | hR0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
      · exact absurd hKr.2 (Finset.mem_filter.mp hl).2
      · rcases hUR with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
      · exact hR0
    have hsum_in : ∑ i ∈ J, (V_in i).card ≤ K_star.card - t := by
      rw [← hKred_card, ← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
    have hsum_out : ∑ i ∈ J, (E_out i).card ≤ B_rem := by
      calc ∑ i ∈ J, (E_out i).card
          ≤ ∑ i ∈ J, R₀.degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
        _ = ∑ x ∈ J.image (fun i => c ⟨i, 0⟩), R₀.degree x := by
            rw [Finset.sum_image (f := fun x => R₀.degree x)
              (g := fun i : Fin a.length => c ⟨i, 0⟩) (fun _ _ _ _ h => congrArg Sigma.fst (c.injective h))]
        _ ≤ ∑ x ∈ K_red, R₀.degree x :=
            Finset.sum_le_sum_of_subset (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hJ_ctr i hi)
        _ ≤ B_rem := hKred_deg.trans remaining
    have hper_star : ∀ i ∈ J, a[i] + 1 ≤ (V_in i).card + (E_out i).card := by
      intro i _
      have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_red)).image
          (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
      dsimp only [V_in, E_out]
      rw [Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (copy_leaf_inj_p c i),
          Finset.card_image_of_injective _ (copy_leaf_inj_p c i)]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
        (p := fun l : Fin a[i] => c ⟨i, l.succ⟩ ∈ K_red)
      rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
    have hsum_J : ∑ i ∈ J, (a[i] + 1) ≤ K_star.card - t + B_rem := by
      calc ∑ i ∈ J, (a[i] + 1)
          ≤ ∑ i ∈ J, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper_star
        _ = (∑ i ∈ J, (V_in i).card) + ∑ i ∈ J, (E_out i).card := Finset.sum_add_distrib
        _ ≤ K_star.card - t + B_rem := Nat.add_le_add hsum_in hsum_out
    have hBig_card : Big.card = countGe a u := (countGe_eq_card_fin a u).symm
    have hcg_a' : countGe a' u = countGe a u - W₁ := ns_countGe_drop_antitone ha.2.2 W₁ u
    have hJ_ge : countGe a' u - U_R.card ≤ J.card := by
      have h1 : Big.card ≤ J.card + (I_K₁ ∪ I_UR).card := by
        have hsub : Big ⊆ J ∪ (I_K₁ ∪ I_UR) := fun x hx => by
          by_cases h : x ∈ I_K₁ ∪ I_UR
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have h2 : (I_K₁ ∪ I_UR).card ≤ I_K₁.card + I_UR.card := Finset.card_union_le ..
      omega
    have hJ_pack_a : J.card ≤ starPackCapGe a u (K_star.card - t + B_rem) :=
      card_le_starPackCapGe_of_sum_le ha.2.2
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2) hsum_J
    have hUR_le : U_R.card ≤ countGe a' u - 1 - mR := by rw [hUR_card]; exact Nat.min_le_right ..
    have hgt_a' : mR < countGe a' u := hgt_a
    have hpack_le : starPackCapGe a u (K_star.card - t + B_rem) ≤ mR :=
      starPackCapGe_le_of_drop ha.2.2 hgt_a'
    omega
  · obtain ⟨c⟩ := hblue
    let BK₂ := subGraphK_p (G \ R) Ks₂
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    let I_UK := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_K)
    let I_UB := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_B)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIUK_le : I_UK.card ≤ U_K.card := stars_touching_le_card c U_K
    have hIUB_le : I_UB.card ≤ U_B.card := stars_touching_le_card c U_B
    let BigB := Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])
    have hBigB_sub : BigB ⊆ I_K₂ ∪ I_X ∪ I_UK ∪ I_UB := by
      intro i hi; by_contra hnot
      have hnotK₂ : i ∉ I_K₂ := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hnotUK : i ∉ I_UK := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotUB : i ∉ I_UB := fun h => hnot (Finset.mem_union_right _ h)
      have hBig := (Finset.mem_filter.mp hi).2
      have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          B₀.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        have hGadj := hBadj.1; have hnotR := hBadj.2
        have hnotK : ∀ K ∈ Ks, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) := by
          intro K hKmem ⟨h0K, hlK⟩
          by_cases hKeq : K = K_star
          · subst hKeq
            have h0notUK : c ⟨i, 0⟩ ∉ U_K := fun h => hnotUK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
            have hlnotUK : c ⟨i, l.succ⟩ ∉ U_K := fun h => hnotUK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
            exact hnotR ⟨hGadj, Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨h0K, h0notUK⟩, Finset.mem_sdiff.mpr ⟨hlK, hlnotUK⟩⟩)⟩
          · have hKer : K ∈ Ks.toFinset.erase K_star := Finset.mem_erase.mpr ⟨hKeq, List.mem_toFinset.mpr hKmem⟩
            by_cases hK1 : K ∈ Ks₁
            · exact hnotR ⟨hGadj, Or.inl ⟨K, hK1, h0K, hlK⟩⟩
            · exact hnotK₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, K, Finset.mem_sdiff.mpr ⟨hKer, hK1⟩, h0K, hlK⟩)
        have hHadj : H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
          simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff]
          exact ⟨⟨hGadj, hnotK⟩, fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩),
            fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)⟩
        have h0notU : c ⟨i, 0⟩ ∉ U := by
          intro h0U
          by_cases h0R : c ⟨i, 0⟩ ∈ U_R
          · exact hnotR ⟨hGadj, Or.inr (Or.inr (Or.inl ⟨hHadj, Or.inl h0R⟩))⟩
          · exact hnotUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_sdiff.mpr ⟨h0U, h0R⟩⟩)
        have hlnotU : c ⟨i, l.succ⟩ ∉ U := by
          intro hlU
          by_cases hlR : c ⟨i, l.succ⟩ ∈ U_R
          · exact hnotR ⟨hGadj, Or.inr (Or.inr (Or.inl ⟨hHadj, Or.inr hlR⟩))⟩
          · exact hnotUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_sdiff.mpr ⟨hlU, hlR⟩⟩)
        exact ⟨⟨hHadj, h0notU, hlnotU⟩, fun hR0 => hnotR ⟨hGadj, Or.inr (Or.inr (Or.inr hR0))⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj_p c i),
          Finset.card_univ, Fintype.card_fin, B₀.card_neighborFinset_eq_degree] at hc
      have hdegB : B₀.degree (c ⟨i, 0⟩) ≤ v - 1 := by convert hB₀deg (c ⟨i, 0⟩)
      omega
    have hc := Finset.card_le_card hBigB_sub
    have hBigB_eq : BigB.card = countGe b v := (countGe_eq_card_fin b v).symm
    have hcg_b' : countGe b' v = countGe b v - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) v
    have h1 := Finset.card_union_le (I_K₂ ∪ I_X ∪ I_UK) I_UB
    have h2 := Finset.card_union_le (I_K₂ ∪ I_X) I_UK
    have h3 := Finset.card_union_le I_K₂ I_X
    have hgt_b' : t < countGe b' v := hgt_b
    omega

/-- **Split-Component Star-Packing Obstruction (`lemma43_split_pack_obstruction`)**:
Under gap split `(K*, Ks₁, Ks₂, X)` with `H = deleteVertsEdges (delIntEdgesList G Ks) X` and
`∑ x ∈ K*, (delIntEdgesList G Ks).degree x ≤ b*`:
for any `u ≥ 2, v ≥ 1` and any `t ≤ K*.card`, if
`starPackCapGe a' u (K*.card - t + b*) < countGe a' u` and `t < countGe b' v`, then
`countGe a' u + countGe b' v ≤ starPackCapGe a' u (K*.card - t + b*) + t + 1 + tauAB H (u - 1) (v - 1)`. -/
theorem lemma43_split_pack_obstruction {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v t : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u (K_star.card - t + bstar) <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hgt_b : t < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤
      starPackCapGe a' u (K_star.card - t + bstar) + t + 1 + tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  obtain ⟨U, ⟨R₀, le, red, blue⟩, card⟩ := exists_min_tauAB H (u - 1) (v - 1)
  have boundary : ∑ x ∈ K_star, R₀.degree x ≤ bstar := by
    apply le_trans (Finset.sum_le_sum fun x _ => degree_le_of_le (v := x)
      (le.trans ((deleteVertsEdges_le ..).trans (deleteVertsEdges_le ..)))) hbstar
  rw [← card]
  exact split_pack_of_coloring ha hb hArr hK hKs₁ red blue ((Nat.sub_le ..).trans boundary)
    hu hv ht_le hgt_a hgt_b

/-- Symmetric version of `lemma43_split_pack_obstruction` (swapping Red and Blue while keeping
`a' = a.drop W₁` and `b' = b.drop (W₂ + X.card)`). -/
theorem lemma43_split_pack_obstruction_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v t : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_b : starPackCapGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v (K_star.card - t + bstar) <
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v)
    (hgt_a : t < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤
      starPackCapGe b' v (K_star.card - t + bstar) + t + 1 + tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hcg_b0 : countGe b' v = countGe b v - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) v
  have hX_lt : X.card < b.length := by
    have hpos : 1 ≤ countGe b' v := by dsimp only [b', W₂] at hgt_b ⊢; omega
    have hle : countGe b v ≤ b.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b.length => v ≤ b[i]))
    omega
  have hG1_arr : Arrows (deleteVertsEdges G X) (starForestL a) (starForestL (b.drop X.card)) :=
    arrows_deleteVertsEdges_right ha hb hArr X hX_lt
  have hG1_sw : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_symm hG1_arr
  have hb1 : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hX_lt
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hbstar1 : ∑ x ∈ K_star, (delIntEdgesList (deleteVertsEdges G X) Ks).degree x ≤ bstar := by
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) hbstar
    rw [← (delIntEdgesList (deleteVertsEdges G X) Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
    exact ⟨(deleteVertsEdges_le G X) hw.1, hw.2⟩
  have hdrop_eq : (b.drop X.card).drop W₂ = b' := by
    change (b.drop X.card).drop W₂ = b.drop (W₂ + X.card)
    rw [List.drop_drop, Nat.add_comm]
  have hH_eq : deleteVertsEdges (delIntEdgesList (deleteVertsEdges G X) Ks) ∅ = H := by
    ext x y; simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
      not_false_eq_true, and_true]; tauto
  have hgt_b' : starPackCapGe ((b.drop X.card).drop W₂) v (K_star.card - t + bstar) <
      countGe ((b.drop X.card).drop W₂) v := by rw [hdrop_eq]; exact hgt_b
  have hgt_a' : t < countGe (a.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2 + (∅ : Finset (Fin N)).card)) u := by
    rw [hdiff_eq, Finset.card_empty, add_zero]; exact hgt_a
  have hres := lemma43_split_pack_obstruction hb1 ha hG1_sw hK hKs₂_sub (X := ∅) hbstar1 hv hu ht_le hgt_b' hgt_a'
  dsimp only at hres
  rw [hH_eq, hdrop_eq, hdiff_eq, Finset.card_empty, add_zero, tauAB_comm] at hres
  change countGe b' v + countGe a' u ≤
      starPackCapGe b' v (K_star.card - t + bstar) + t + 1 + tauAB H (u - 1) (v - 1) at hres
  omega

end Erdos561
