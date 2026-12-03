module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3Blue

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Matching lower bound from stars in a star forest hitting edges of `H'`. -/
private lemma starForest_hit_matchingNum_le {N : ℕ} {G' H' : SimpleGraph (Fin N)}
    {b : List ℕ} (c : (starForestL b).Copy G') :
    ((Finset.univ : Finset (Fin b.length)).filter
      (fun i => ∃ l : Fin b[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ matchingNum H' := by
  let starV : Fin b.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin b.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun u hu1 hu2 => by
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (c.injective hEq)).symm)
  let I_m := (Finset.univ : Finset (Fin b.length)).filter
    (fun i => ∃ l : Fin b[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  choose l_m hl_m using fun (i : Fin b.length) (hi : i ∈ I_m) => (Finset.mem_filter.mp hi).2
  let M : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet
    ((I_m.attach.image (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_m p.1 p.2).succ⟩)) : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))
  have hMle : M ≤ H' := fun x y ⟨hmem, _⟩ => by
    rcases Finset.mem_image.mp hmem with ⟨⟨i, hi⟩, _, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hl_m i hi
    · exact (hl_m i hi).symm
  have hMdeg : ∀ v, M.degree v ≤ 1 := fun v => by
    rw [← M.card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
    have h1 := (mem_neighborFinset ..).mp hw₁; have h2 := (mem_neighborFinset ..).mp hw₂
    rcases Finset.mem_image.mp h1.1 with ⟨⟨i₁, hi₁⟩, _, hEq₁⟩
    rcases Finset.mem_image.mp h2.1 with ⟨⟨i₂, hi₂⟩, _, hEq₂⟩
    have hv1 : v ∈ starV i₁ := by
      rcases Sym2.eq_iff.mp hEq₁ with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨(l_m i₁ hi₁).succ, Finset.mem_univ _, rfl⟩
    have hv2 : v ∈ starV i₂ := by
      rcases Sym2.eq_iff.mp hEq₂ with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨(l_m i₂ hi₂).succ, Finset.mem_univ _, rfl⟩
    have hi12 : i₁ = i₂ := by by_contra hne; exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) hv1 hv2
    subst hi12
    rcases Sym2.eq_iff.mp (hEq₁.symm.trans hEq₂) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (H'.ne_of_adj (hMle h2))
  have hinjM : Set.InjOn (fun p : { i // i ∈ I_m } => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_m p.1 p.2).succ⟩))
      (I_m.attach : Set { i // i ∈ I_m }) := fun p₁ _ p₂ _ hEq => by
    have hm1 : c ⟨p₁.1, 0⟩ ∈ starV p₁.1 := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hm2 : c ⟨p₁.1, 0⟩ ∈ starV p₂.1 := by
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (rw [h1]; first | exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩ |
          exact Finset.mem_image.mpr ⟨(l_m p₂.1 p₂.2).succ, Finset.mem_univ _, rfl⟩)
    exact Subtype.ext (by by_contra hne; exact Finset.disjoint_left.mp (hSV_disj p₁.1 p₂.1 hne) hm1 hm2)
  have hMcard : I_m.card ≤ M.edgeSet.ncard := by
    have hsub : I_m.attach.image (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_m p.1 p.2).succ⟩)) ⊆ M.edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨⟨i, hi⟩, _, rfl⟩
      exact mem_edgeFinset.mpr ⟨Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩, H'.ne_of_adj (hl_m i hi)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinjM, Finset.card_attach] at hc
    rwa [← M.coe_edgeFinset, Set.ncard_coe_finset]
  exact le_trans hMcard (le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun w => by convert hMdeg w, rfl⟩)

/-- Counting stars of degree `≥ h` disjoint from `W` via pairwise disjoint vertex sets `starV`. -/
private lemma starForest_layer_disj_lb {N : ℕ} {b : List ℕ}
    (starV : Fin b.length → Finset (Fin N))
    (hSV_disj : ∀ i j : Fin b.length, i ≠ j → Disjoint (starV i) (starV j))
    (h : ℕ) (W : Finset (Fin N)) :
    countGe b h - W.card ≤
      ((Finset.univ : Finset (Fin b.length)).filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) W)).card := by
  let A := (Finset.univ : Finset (Fin b.length)).filter (fun i => h ≤ b[i])
  let A_disj := A.filter (fun i => Disjoint (starV i) W)
  let A_hit := A.filter (fun i => ¬ Disjoint (starV i) W)
  have hA_card : A.card = countGe b h := (countGe_eq_card_fin b h).symm
  have hA_part : A_disj.card + A_hit.card = A.card := Finset.card_filter_add_card_filter_not _
  have hdisj_inter : ∑ i : Fin b.length, (starV i ∩ W).card ≤ W.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hhit_le : A_hit.card ≤ W.card := by
    have h1 : A_hit.card ≤ ∑ i ∈ A_hit, (starV i ∩ W).card := by
      calc A_hit.card = ∑ _i ∈ A_hit, 1 := by simp
        _ ≤ ∑ i ∈ A_hit, (starV i ∩ W).card := Finset.sum_le_sum (fun i hi => by
            rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2 with ⟨v, hv1, hv2⟩
            exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩)
    exact le_trans h1 (le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) hdisj_inter)
  have hA_disj_eq : A_disj =
      (Finset.univ : Finset (Fin b.length)).filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) W) := by
    ext i; simp only [A_disj, A, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hA_disj_eq]; clear * - hA_card hA_part hhit_le; omega

/-- Star cover graph of edges in `G` incident to `S`. -/
def starCoverG {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj x y := G.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/-- Pointwise bound for a single star `i` in `starForest_Kstar_H2_nu_bound`. -/
private lemma starForest_Kstar_H2_pt {N D : ℕ} (hD : 4 ≤ D)
    {G R_H : SimpleGraph (Fin N)} {K_star X S_X S_U : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {b : List ℕ} (hb : IsValidSeq b)
    (c : (starForestL b).Copy (G \ (starCoverG G (S_X ∪ S_U) ⊔ R_H)))
    (i : Fin b.length) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let H' := H_2 \ R_H
    let X' := X \ S_X; let U' := Us 3 \ S_U; let XU' := X' ∪ U'
    let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h \ S_U else ∅
    let starV : Finset (Fin N) := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
    2 + (if 3 ≤ b[i] ∧ Disjoint starV XU' then 1 else 0) +
      ((Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint starV (X' ∪ Us' h))).card ≤
    (starV ∩ K_star).card + 2 * (starV ∩ XU').card +
      2 * (if ∃ l : Fin b[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) then 1 else 0) := by
  intro H_2 H' X' U' XU' Us' starV
  let S_tot := S_X ∪ S_U
  set k_i := (starV ∩ K_star).card
  set u_i := (starV ∩ XU').card
  set m_i := if ∃ l : Fin b[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) then 1 else 0
  set c3_i := if 3 ≤ b[i] ∧ Disjoint starV XU' then 1 else 0
  set t_set := (Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint starV (X' ∪ Us' h))
  set t_i := t_set.card
  have hH'_deg2 : ∀ v : Fin N, H'.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩) v
    rw [if_pos (by clear * - hD; omega : 3 ≤ D - 1)] at h1
    exact le_trans (degree_le_of_le (fun _ _ h => h.1)) h1
  have hGR_cov : ∀ x y, (G \ (starCoverG G S_tot ⊔ R_H)).Adj x y →
      (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ XU' ∨ y ∈ XU' ∨ H'.Adj x y := by
    intro x y ⟨hGxy, hnotR⟩
    have hxS : x ∉ S_tot := fun h => hnotR (Or.inl ⟨hGxy, Or.inl h⟩)
    have hyS : y ∉ S_tot := fun h => hnotR (Or.inl ⟨hGxy, Or.inr h⟩)
    by_cases hK' : x ∈ K_star ∧ y ∈ K_star; exact Or.inl hK'
    by_cases hxX : x ∈ X; exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxX, fun h => hxS (Finset.mem_union_left _ h)⟩)))
    by_cases hyX : y ∈ X; exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyX, fun h => hyS (Finset.mem_union_left _ h)⟩))))
    by_cases hxU : x ∈ Us 3; exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxU, fun h => hxS (Finset.mem_union_right _ h)⟩)))
    by_cases hyU : y ∈ Us 3; exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyU, fun h => hyS (Finset.mem_union_right _ h)⟩))))
    exact Or.inr (Or.inr (Or.inr ⟨⟨⟨⟨hGxy, fun h => hK' ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU, hyU⟩, fun h => hnotR (Or.inr h)⟩))
  have hbi_pos : 1 ≤ b[i] := isValidSeq_pos hb i
  have hinj_l : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
    Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  by_cases hti0 : t_i = 0
  · have hc3_0 : c3_i = 0 := by
      dsimp only [c3_i]; split_ifs with h
      · exfalso
        have hmem3 : 3 ∈ t_set := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩, h.1,
          Disjoint.mono_right (fun v hv => by dsimp only [Us'] at hv; rwa [if_pos (by clear * - hD; omega)] at hv) h.2⟩
        have := Finset.card_pos.mpr ⟨3, hmem3⟩; change 0 < t_i at this; linarith only [hti0, this]
      · rfl
    rw [hti0, hc3_0]
    let l0 : Fin b[i] := ⟨0, hbi_pos⟩
    have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l0)
    rcases hGR_cov _ _ hadj with ⟨h1, h2⟩ | h1 | h2 | hH
    · have hne : c ⟨i, 0⟩ ≠ c ⟨i, l0.succ⟩ := fun h =>
        Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (c.injective h.symm)).2)
      have hsub : ({c ⟨i, 0⟩, c ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV ∩ K_star := fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h1⟩
        · rw [Finset.mem_singleton.mp hv2]
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, h2⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
      change 2 ≤ k_i at hc; linarith only [hc]
    · have : 1 ≤ u_i := Finset.card_pos.mpr ⟨c ⟨i, 0⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h1⟩⟩
      linarith only [this]
    · have : 1 ≤ u_i := Finset.card_pos.mpr ⟨c ⟨i, l0.succ⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, h2⟩⟩
      linarith only [this]
    · have : m_i = 1 := if_pos ⟨l0, hH⟩; linarith only [this]
  · have ht_ne : t_set.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hti0)
    let h1 := t_set.min' ht_ne
    have hh1 : h1 ∈ t_set := Finset.min'_mem t_set ht_ne
    rcases Finset.mem_filter.mp hh1 with ⟨hh1I, hh1_le, hdisj_h1⟩
    have hh1_ge3 : 3 ≤ h1 := (Finset.mem_Icc.mp hh1I).1
    have hti_le_h1 : t_i ≤ b[i] + 1 - h1 := by
      have hsub : t_set ⊆ Finset.Icc h1 b[i] := fun h hh =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le t_set h hh, (Finset.mem_filter.mp hh).2.1⟩
      have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; exact hc
    set H_h1 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h1 ≤ D - 1 then Us h1 else ∅)
    have hleaf_Hh1 : ∀ l : Fin b[i], ¬ (c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star) →
        H_h1.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun l hnotKK => by
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      have hGxy : G.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := hadj.1
      have hxS : c ⟨i, 0⟩ ∉ S_tot := fun h => hadj.2 (Or.inl ⟨hGxy, Or.inl h⟩)
      have hyS : c ⟨i, l.succ⟩ ∉ S_tot := fun h => hadj.2 (Or.inl ⟨hGxy, Or.inr h⟩)
      have h0m : c ⟨i, 0⟩ ∈ starV := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      have hlm : c ⟨i, l.succ⟩ ∈ starV := Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩
      have hxX : c ⟨i, 0⟩ ∉ X := fun h =>
        Finset.disjoint_left.mp hdisj_h1 h0m (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, fun hs => hxS (Finset.mem_union_left _ hs)⟩))
      have hyX : c ⟨i, l.succ⟩ ∉ X := fun h =>
        Finset.disjoint_left.mp hdisj_h1 hlm (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, fun hs => hyS (Finset.mem_union_left _ hs)⟩))
      refine ⟨⟨⟨hGxy, fun h => hnotKK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, ?_, ?_⟩
      · intro hU; by_cases hD1 : h1 ≤ D - 1
        · rw [if_pos hD1] at hU
          exact Finset.disjoint_left.mp hdisj_h1 h0m (Finset.mem_union_right _ (by
            dsimp only [Us']; rw [if_pos hD1]
            exact Finset.mem_sdiff.mpr ⟨hU, fun hs => hxS (Finset.mem_union_right _ hs)⟩))
        · rw [if_neg hD1] at hU; exact (Finset.notMem_empty _ hU).elim
      · intro hU; by_cases hD1 : h1 ≤ D - 1
        · rw [if_pos hD1] at hU
          exact Finset.disjoint_left.mp hdisj_h1 hlm (Finset.mem_union_right _ (by
            dsimp only [Us']; rw [if_pos hD1]
            exact Finset.mem_sdiff.mpr ⟨hU, fun hs => hyS (Finset.mem_union_right _ hs)⟩))
        · rw [if_neg hD1] at hU; exact (Finset.notMem_empty _ hU).elim
    have hc0K : c ⟨i, 0⟩ ∈ K_star := by
      by_contra hnotK
      have hsubN : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          H_h1.neighborFinset (c ⟨i, 0⟩) := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩
        exact (mem_neighborFinset ..).mpr (hleaf_Hh1 l (fun h => hnotK h.1))
      have hc := Finset.card_le_card hsubN
      rw [Finset.card_image_of_injective _ hinj_l, Finset.card_univ, Fintype.card_fin,
        SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hdeg : H_h1.degree (c ⟨i, 0⟩) ≤ h1 - 1 := hUs_deg h1 hh1I (c ⟨i, 0⟩)
      clear * - hc hdeg hh1_le hh1_ge3; omega
    let L_K := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)
    have hLK_le : L_K.card + 1 ≤ k_i := by
      have hsub : insert (c ⟨i, 0⟩) (L_K.image (fun l => c ⟨i, l.succ⟩)) ⊆ starV ∩ K_star := fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
        · rcases Finset.mem_image.mp hv2 with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
      have hnot0 : c ⟨i, 0⟩ ∉ L_K.image (fun l => c ⟨i, l.succ⟩) := fun hm => by
        rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
        exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj_l] at hc; exact hc
    by_cases hc0U : c ⟨i, 0⟩ ∈ XU'
    · have hu1 : 1 ≤ u_i := Finset.card_pos.mpr ⟨c ⟨i, 0⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0U⟩⟩
      have hc3_0 : c3_i = 0 := if_neg (fun h =>
        Finset.disjoint_left.mp h.2 (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) hc0U)
      let L_notK := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
      have hLnK_le : L_notK.card ≤ h1 - 1 := by
        have hsub : L_notK.image (fun l => c ⟨i, l.succ⟩) ⊆ H_h1.neighborFinset (c ⟨i, 0⟩) := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
          exact (mem_neighborFinset ..).mpr (hleaf_Hh1 l (fun h => (Finset.mem_filter.mp hl).2 h.2))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj_l, SimpleGraph.card_neighborFinset_eq_degree] at hc
        have hdeg : H_h1.degree (c ⟨i, 0⟩) ≤ h1 - 1 := hUs_deg h1 hh1I (c ⟨i, 0⟩)
        exact le_trans hc hdeg
      have hpart : L_K.card + L_notK.card = b[i] := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[i])))
          (p := fun l => c ⟨i, l.succ⟩ ∈ K_star)
        rw [Finset.card_univ, Fintype.card_fin] at h1; exact h1
      clear * - hc3_0 hu1 hLK_le hLnK_le hpart hti_le_h1 hh1_ge3 hh1_le; omega
    · let L_U := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ XU')
      let L_H := (Finset.univ : Finset (Fin b[i])).filter (fun l => H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
      have hLU_le : L_U.card ≤ u_i := by
        have hsub : L_U.image (fun l => c ⟨i, l.succ⟩) ⊆ starV ∩ XU' := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
        have hc := Finset.card_le_card hsub; rwa [Finset.card_image_of_injective _ hinj_l] at hc
      have hLH_le : L_H.card ≤ 2 * m_i := by
        by_cases hLH0 : L_H.card = 0
        · rw [hLH0]; exact Nat.zero_le _
        · obtain ⟨l, hl⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hLH0)
          have hm1 : m_i = 1 := if_pos ⟨l, (Finset.mem_filter.mp hl).2⟩
          have hsub : L_H.image (fun l => c ⟨i, l.succ⟩) ⊆ H'.neighborFinset (c ⟨i, 0⟩) := fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨l', hl', rfl⟩
            exact (H'.mem_neighborFinset (c ⟨i, 0⟩) (c ⟨i, l'.succ⟩)).mpr (Finset.mem_filter.mp hl').2
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj_l, SimpleGraph.card_neighborFinset_eq_degree] at hc
          have hdeg2 := hH'_deg2 (c ⟨i, 0⟩); linarith only [hc, hdeg2, hm1]
      have hcov_l : (Finset.univ : Finset (Fin b[i])) ⊆ L_K ∪ L_U ∪ L_H := fun l _ => by
        have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        rcases hGR_cov _ _ hadj with ⟨_, h2⟩ | h1 | h2 | hH
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        · exact absurd h1 hc0U
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩)
      have hcu := le_trans (Finset.card_le_card hcov_l) (le_trans (Finset.card_union_le ..)
        (Nat.add_le_add_right (Finset.card_union_le ..) _))
      rw [Finset.card_univ, Fintype.card_fin] at hcu
      have hc3_le1 : c3_i ≤ 1 := by dsimp only [c3_i]; split_ifs <;> decide
      clear * - hcu hLK_le hLU_le hLH_le hti_le_h1 hc3_le1 hh1_ge3 hh1_le; omega

/-- **Master `K* ∪ H_2` `2 * matchingNum (H_2 \ R_H)` Star-Forest Bound**. -/
theorem starForest_Kstar_H2_nu_bound {N D : ℕ} (hD : 4 ≤ D)
    {G R_H : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hG_ab : Arrows G (starForestL a) (starForestL b))
    {S_X S_U : Finset (Fin N)} (hSX : S_X ⊆ X) (hSU : S_U ⊆ Us 3)
    (hRH_le : R_H ≤ deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3))
    (hcap : S_X.card + S_U.card + matchingNum R_H ≤ a.length - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    2 * b.length +
      (countGe b 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) +
      (∑ h ∈ Finset.Icc 3 D,
        (countGe b h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0))) ≤
      K_star.card + 2 * (X.card - S_X.card) + 2 * ((Us 3).card - S_U.card) + 2 * matchingNum (H_2 \ R_H) := by
  intro H_2
  let R := starCoverG G (S_X ∪ S_U) ⊔ R_H
  have hR_le_G : R ≤ G := sup_le (fun _ _ h => h.1) (fun _ _ h => (hRH_le h).1.1.1)
  have hR_nu : matchingNum R < a.length := by
    have h1 : matchingNum R ≤ (S_X ∪ S_U).card + matchingNum R_H := matchingNum_starCover_sup_le G R_H (S_X ∪ S_U)
    have h2 : (S_X ∪ S_U).card ≤ S_X.card + S_U.card := Finset.card_union_le S_X S_U
    have hap := isValidSeq_length_pos ha
    clear * - h1 h2 hcap hap; omega
  obtain ⟨c⟩ : Nonempty ((starForestL b).Copy (G \ R)) := by
    rcases hG_ab R hR_le_G with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha hR_nu)
    · exact hblue
  set X' := X \ S_X; set U' := Us 3 \ S_U; set XU' := X' ∪ U'
  set H' := H_2 \ R_H
  let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h \ S_U else ∅
  let starV : Fin b.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin b.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun u hu1 hu2 => by
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (c.injective hEq)).symm)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b.length)))
    (fun i _ => starForest_Kstar_H2_pt hD hUs_deg hb c i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hdisj_inter : ∀ W : Finset (Fin N), ∑ i : Fin b.length, (starV i ∩ W).card ≤ W.card := fun W => by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hSk : ∑ i : Fin b.length, (starV i ∩ K_star).card ≤ K_star.card := hdisj_inter K_star
  have hSu : ∑ i : Fin b.length, (starV i ∩ XU').card ≤ (X.card - S_X.card) + ((Us 3).card - S_U.card) := by
    have h1 := hdisj_inter XU'
    have h2 : XU'.card ≤ X'.card + U'.card := Finset.card_union_le X' U'
    rw [Finset.card_sdiff_of_subset hSX, Finset.card_sdiff_of_subset hSU] at h2
    linarith only [h1, h2]
  have hSm : ∑ i : Fin b.length, (if ∃ l : Fin b[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) then 1 else 0) ≤ matchingNum H' := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    convert starForest_hit_matchingNum_le (H' := H') c
  have hSc3 : countGe b 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card) ≤
      ∑ i : Fin b.length, (if 3 ≤ b[i] ∧ Disjoint (starV i) XU' then 1 else 0) := by
    have h1 := starForest_layer_disj_lb starV hSV_disj 3 XU'
    have h2 : XU'.card ≤ (X.card - S_X.card) + ((Us 3).card - S_U.card) := by
      have := Finset.card_union_le X' U'
      rwa [Finset.card_sdiff_of_subset hSX, Finset.card_sdiff_of_subset hSU] at this
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    clear * - h1 h2; omega
  have hSt : ∑ h ∈ Finset.Icc 3 D, (countGe b h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) ≤
      ∑ i : Fin b.length, ((Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint (starV i) (X' ∪ Us' h))).card := by
    have hswap : ∑ i : Fin b.length, ((Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint (starV i) (X' ∪ Us' h))).card =
        ∑ h ∈ Finset.Icc 3 D, ((Finset.univ : Finset (Fin b.length)).filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) (X' ∪ Us' h))).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum (fun h _ => ?_)
    have h1 := starForest_layer_disj_lb starV hSV_disj h (X' ∪ Us' h)
    have h2 : (X' ∪ Us' h).card ≤ (X.card - S_X.card) + (if h ≤ D - 1 then (Us h \ S_U).card else 0) := by
      have := Finset.card_union_le X' (Us' h)
      rw [Finset.card_sdiff_of_subset hSX] at this
      have hu : (Us' h).card = if h ≤ D - 1 then (Us h \ S_U).card else 0 := by dsimp only [Us']; split_ifs <;> simp
      linarith only [this, hu]
    clear * - h1 h2; omega
  change (b.length * 2 + ∑ i : Fin b.length, if 3 ≤ b[i] ∧ Disjoint (starV i) XU' then 1 else 0) +
      ∑ i : Fin b.length, ((Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint (starV i) (X' ∪ Us' h))).card ≤
      (∑ i : Fin b.length, (starV i ∩ K_star).card) + 2 * (∑ i : Fin b.length, (starV i ∩ XU').card) +
      2 * (∑ i : Fin b.length, if ∃ l : Fin b[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) then 1 else 0) at hsum
  linarith only [hsum, hSk, hSu, hSm, hSc3, hSt]

end Erdos561
