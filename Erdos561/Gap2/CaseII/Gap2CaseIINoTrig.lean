module

public import Erdos561.Gap2.Arith.Gap2CaseIINoTrigArith
public import Erdos561.Gap2.CaseII.Gap2CaseIIClassify

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. General Packing Division Bound, Smart `U_K` Selection, and Symmetric `(R₀, B₀)` Split -/

/-- General upper bound: `starPackCapGe a u V ≤ V / (u + 1)` for any `a`, `u`, `V`. -/
lemma starPackCapGe_le_div (a : List ℕ) (u V : ℕ) :
    starPackCapGe a u V ≤ V / (u + 1) := by
  let fl := a.filter (fun x => decide (u ≤ x))
  let m := starPackCap fl V
  have ⟨hmle, hmsum⟩ := starPackCap_mem_spec fl V
  have hge_u : ∀ x ∈ fl.drop (fl.length - m), u ≤ x := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_drop hx)).2
  have hlen : (fl.drop (fl.length - m)).length = m := by simp; omega
  have hsum_ge : u * m ≤ (fl.drop (fl.length - m)).sum := by
    have h1 : ∀ l : List ℕ, (∀ x ∈ l, u ≤ x) → u * l.length ≤ l.sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        intro h
        have hx := h x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        simp [Nat.mul_succ]; omega
    have h2 := h1 (fl.drop (fl.length - m)) hge_u
    rwa [hlen] at h2
  change m ≤ V / (u + 1)
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hmul : m * (u + 1) = u * m + m := by ring
  have hmsum' : (fl.drop (fl.length - m)).sum + m ≤ V := hmsum
  omega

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

/-- Symmetric `(R₀, B₀)` degree-sum split on `K*`: when `u = v`, swapping `(R₀, B₀)` ensures
`∑ x ∈ K*, R₀.degree x ≤ bstar / 2`; otherwise `≤ bstar`. -/
lemma exists_ab_coloring_bdry_le {N u v bstar : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} {X U : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hUcol : HasABColoring (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U) (u - 1) (v - 1)) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∃ R₀ : SimpleGraph (Fin N),
      R₀ ≤ deleteVertsEdges H U ∧
      (∀ x, R₀.degree x ≤ u - 1) ∧
      (∀ x, (deleteVertsEdges H U \ R₀).degree x ≤ v - 1) ∧
      ∑ x ∈ K_star, R₀.degree x ≤ noTrigBCap bstar u v := by
  intro H
  obtain ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩ := hUcol
  set H_U := deleteVertsEdges H U
  set B₀ := H_U \ R₀
  have hdeg_add : ∀ x : Fin N, R₀.degree x + B₀.degree x ≤ (delIntEdgesList G Ks).degree x := by
    intro x
    rw [← R₀.card_neighborFinset_eq_degree, ← B₀.card_neighborFinset_eq_degree,
        ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    have hdisj : Disjoint (R₀.neighborFinset x) (B₀.neighborFinset x) := by
      rw [Finset.disjoint_left]; intro w hwR hwB
      exact ((mem_neighborFinset ..).mp hwB).2 ((mem_neighborFinset ..).mp hwR)
    have hsub : R₀.neighborFinset x ∪ B₀.neighborFinset x ⊆ (delIntEdgesList G Ks).neighborFinset x := by
      intro w hw; rw [mem_neighborFinset]
      rcases Finset.mem_union.mp hw with hR | hB
      · exact (deleteVertsEdges_le _ _) ((deleteVertsEdges_le _ _) (hR₀le ((mem_neighborFinset ..).mp hR)))
      · exact (deleteVertsEdges_le _ _) ((deleteVertsEdges_le _ _) (((mem_neighborFinset ..).mp hB).1))
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hsum_add : (∑ x ∈ K_star, R₀.degree x) + ∑ x ∈ K_star, B₀.degree x ≤ bstar := by
    rw [← Finset.sum_add_distrib]
    exact le_trans (Finset.sum_le_sum (fun x _ => hdeg_add x)) hbstar
  by_cases huv : u = v
  · unfold noTrigBCap; rw [if_pos huv]
    by_cases hRle : ∑ x ∈ K_star, R₀.degree x ≤ bstar / 2
    · exact ⟨R₀, hR₀le, hR₀deg, hB₀deg, hRle⟩
    · have hB₀le : B₀ ≤ H_U := fun _ _ h => h.1
      have hdiff_eq : H_U \ B₀ = R₀ := by
        ext x y; simp only [B₀, sdiff_adj]
        exact ⟨fun ⟨h1, h2⟩ => by by_contra h'; exact h2 ⟨h1, h'⟩, fun h => ⟨hR₀le h, fun h' => h'.2 h⟩⟩
      refine ⟨B₀, hB₀le, fun x => ?_, fun x => ?_, ?_⟩
      · rw [huv]; convert hB₀deg x
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine le_trans (Finset.card_le_card (t := R₀.neighborFinset x) (fun w hw => ?_)) ?_
        · rw [mem_neighborFinset] at hw ⊢
          rcases hw with ⟨h1, h2⟩
          by_contra h'; exact h2 ⟨h1, h'⟩
        · rw [SimpleGraph.card_neighborFinset_eq_degree, ← huv]; exact hR₀deg x
      · have hsum_le : ∑ x ∈ K_star, B₀.degree x ≤ bstar / 2 := by omega
        convert hsum_le
  · unfold noTrigBCap; rw [if_neg huv]
    exact ⟨R₀, hR₀le, hR₀deg, hB₀deg, by omega⟩

lemma noTrigBCap_comm (b u v : ℕ) : noTrigBCap b u v = noTrigBCap b v u := by
  unfold noTrigBCap
  by_cases huv : u = v
  · rw [if_pos huv, if_pos huv.symm]
  · rw [if_neg huv, if_neg (Ne.symm huv)]

/-! ### 2. Upgraded Smart-`U_K` Split-Component Star-Packing Obstruction -/

def subGraphK_nt {N : ℕ} (R : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N))) :
    SimpleGraph (Fin N) where
  Adj x y := R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
  loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩

private lemma copy_leaf_inj_nt {N : ℕ} {G : SimpleGraph (Fin N)} {a : List ℕ}
    (c : (starForestL a).Copy G) (i : Fin a.length) :
    Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun _ _ heq =>
  Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)

set_option maxHeartbeats 400000 in
/-- **Smart-`U_K` Split-Component Star-Packing Obstruction (`lemma43_split_pack_obstruction_smart`)**:
Same setup as `lemma43_split_pack_obstruction`, but shrinks the Red boundary budget from `bstar`
down to `noTrigBCap bstar u v - t` by choosing `(R₀, B₀)` symmetrically when `u = v` and choosing
`U_K ⊆ K*` of size `t` to maximize `∑ x ∈ U_K, R₀.degree x`. -/
theorem lemma43_split_pack_obstruction_smart {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v t : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u
        (K_star.card - t + (noTrigBCap bstar u v - t)) <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hgt_b : t < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤
      starPackCapGe a' u (K_star.card - t + (noTrigBCap bstar u v - t)) + t + 1 +
        tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set B_rem := noTrigBCap bstar u v - t
  let mR := starPackCapGe a' u (K_star.card - t + B_rem)
  by_contra hbig; push Not at hbig
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (u - 1) (v - 1)
  obtain ⟨R₀, hR₀le, hR₀deg, hB₀deg, hR₀_sum⟩ := exists_ab_coloring_bdry_le hbstar hUcol
  set B₀ := deleteVertsEdges H U \ R₀
  obtain ⟨U_K, hUK_sub, hUK_card, hKred_deg⟩ :=
    exists_subset_rem_sum_le K_star (fun x => R₀.degree x) ht_le
  set K_red := K_star \ U_K
  have hKred_card : K_red.card = K_star.card - t := by
    rw [Finset.card_sdiff_of_subset hUK_sub, hUK_card]
  have hKred_deg_le : ∑ x ∈ K_red, R₀.degree x ≤ B_rem := le_trans hKred_deg (Nat.sub_le_sub_right hR₀_sum t)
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
    let RK₁ := subGraphK_nt R Ks₁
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
      rw [Finset.card_image_of_injective _ (copy_leaf_inj_nt c i),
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
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              exact hJ_ctr i hi)
        _ ≤ B_rem := hKred_deg_le
    have hper_star : ∀ i ∈ J, a[i] + 1 ≤ (V_in i).card + (E_out i).card := by
      intro i _
      have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_red)).image
          (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
      dsimp only [V_in, E_out]
      rw [Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (copy_leaf_inj_nt c i),
          Finset.card_image_of_injective _ (copy_leaf_inj_nt c i)]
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
    have hUR_le : U_R.card ≤ countGe a' u - 1 - mR := by
      rw [hUR_card]; exact Nat.min_le_right ..
    have hgt_a' : mR < countGe a' u := hgt_a
    have hpack_le : starPackCapGe a u (K_star.card - t + B_rem) ≤ mR :=
      starPackCapGe_le_of_drop ha.2.2 hgt_a'
    omega
  · obtain ⟨c⟩ := hblue
    let BK₂ := subGraphK_nt (G \ R) Ks₂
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
      intro i hi
      by_contra hnot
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
      rw [Finset.card_image_of_injective _ (copy_leaf_inj_nt c i),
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

/-- Symmetric Blue-side version of `lemma43_split_pack_obstruction_smart` (keeping
`a' = a.drop W₁` and `b' = b.drop (W₂ + X.card)`). -/
theorem lemma43_split_pack_obstruction_smart_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v t : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_b : starPackCapGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v
        (K_star.card - t + (noTrigBCap bstar u v - t)) <
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v)
    (hgt_a : t < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤
      starPackCapGe b' v (K_star.card - t + (noTrigBCap bstar u v - t)) + t + 1 +
        tauAB H (u - 1) (v - 1) := by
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
  have hgt_b' : starPackCapGe ((b.drop X.card).drop W₂) v
      (K_star.card - t + (noTrigBCap bstar v u - t)) <
      countGe ((b.drop X.card).drop W₂) v := by
    rw [hdrop_eq, ← noTrigBCap_comm]; exact hgt_b
  have hgt_a' : t < countGe (a.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2 + (∅ : Finset (Fin N)).card)) u := by
    rw [hdiff_eq, Finset.card_empty, add_zero]; exact hgt_a
  have hres := lemma43_split_pack_obstruction_smart hb1 ha hG1_sw hK hKs₂_sub (X := ∅) hbstar1 hv hu ht_le hgt_b' hgt_a'
  dsimp only at hres
  rw [hH_eq, hdrop_eq, hdiff_eq, Finset.card_empty, add_zero, tauAB_comm, ← noTrigBCap_comm] at hres
  change countGe b' v + countGe a' u ≤
      starPackCapGe b' v (K_star.card - t + (noTrigBCap bstar u v - t)) + t + 1 + tauAB H (u - 1) (v - 1) at hres
  omega

/-! ### 3. Master Branch B (`NoTrig`) Theorems & Branch C Handoff -/

/-- **Unconditional Interior `tauAB` Lower Bound (`noTrig_tauAB_ge`)**:
For EVERY `ctx : CaseIICtx`, EVERY `h ∈ ctx.T`, and EVERY interior witness `w : TrappedWitness ctx h`
with `2 ≤ w.u` and `2 ≤ w.v` (even without `hx_le`/`hy_le`!), proves:
`layerW ctx.F h - ctx.Δ ≤ tauAB ctx.H (w.u - 1) (w.v - 1)`. -/
theorem noTrig_tauAB_ge (ctx : CaseIICtx) {h : ℕ} (_hhT : h ∈ ctx.T)
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    layerW ctx.F h - ctx.Δ ≤ tauAB ctx.H (w.u - 1) (w.v - 1) := by
  have hKb := ctx.hK_bounds w.hK
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hw3 : 3 ≤ w.w_star := hKb.2.2.1
  have hb_lt : 3 * w.b_star < 2 * w.w_star := by
    dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hx_le : w.x_u ≤ w.w_star := w.hxu_hi
  have hy_le : w.y_v ≤ w.w_star := by have := w.hyv_hi; dsimp only [TrappedWitness.y_v, TrappedWitness.w_star, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hsum : w.w_star + 2 ≤ w.x_u + w.y_v := by
    have := w.hW'_lt; dsimp only [TrappedWitness.x_u, TrappedWitness.y_v, TrappedWitness.w_star, TrappedWitness.a', TrappedWitness.b', TrappedWitness.W₁, TrappedWitness.W₂]; omega
  have htrig := noTrig_trigger_zero_surplus hw3 hb_lt hu2 hv2 hx_le hy_le hsum
  dsimp only at htrig
  rcases htrig with hR | hB
  · set t := w.w_star + 1 - w.x_u
    have hcap : starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) < w.x_u := by
      rw [hKcard]
      exact lt_of_le_of_lt (starPackCapGe_le_div w.a' w.u _) hR
    have hcap' : starPackCapGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u
        (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) <
        countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u := hcap
    have ht_lt : t < countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v := by
      change t < w.y_v; omega
    have hobs := lemma43_split_pack_obstruction_smart w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
      w.hbstar_deg hu2 w.hv1 (by rw [hKcard]; omega) hcap' ht_lt
    change w.x_u + w.y_v ≤
      starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) + t + 1 +
        tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  · set t := w.w_star + 1 - w.y_v
    have hcap : starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) < w.y_v := by
      rw [hKcard]
      exact lt_of_le_of_lt (starPackCapGe_le_div w.b' w.v _) hB
    have hcap' : starPackCapGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v
        (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) <
        countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v := hcap
    have ht_lt : t < countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u := by
      change t < w.x_u; omega
    have hobs := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
      w.hbstar_deg w.hu1 hv2 (by rw [hKcard]; omega) hcap' ht_lt
    change w.x_u + w.y_v ≤
      starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) + t + 1 +
        tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega

/-- Corollary in additive form: `layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)`. -/
lemma noTrig_layerW_le_add_tauAB (ctx : CaseIICtx) {h : ℕ} (hhT : h ∈ ctx.T)
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) := by
  have := noTrig_tauAB_ge ctx hhT w hu2 hv2
  omega

/-- Helper: every `h ∈ Icc 1 M` with `h < h_min` (where `h_min = ctx.T.min' ctx.hT_ne`) satisfies
`layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h`. -/
lemma untrapped_below_min_T (ctx : CaseIICtx) {h : ℕ}
    (hh1 : 1 ≤ h) (hh_lt : h < ctx.T.min' ctx.hT_ne) :
    layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := by
  by_cases h1 : h = 1
  · subst h1; exact ctx.h1_untrapped
  · have hmin_le : ctx.T.min' ctx.hT_ne ≤ ctx.D :=
      (Finset.mem_Icc.mp (mem_trappedLayers_iff.mp (Finset.min'_mem ctx.T ctx.hT_ne)).1).2
    have hnotT : h ∉ ctx.T := fun hmem =>
      not_lt_of_ge (Finset.min'_le ctx.T h hmem) hh_lt
    by_contra hgt; push Not at hgt
    exact hnotT (mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩)

end Erdos561
