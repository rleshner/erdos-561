module

public import Erdos561.Gap3.Leaf2.Gap3Leaf2Sub3Blue

@[expose] public section

open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def starCoverLU {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj x y := G.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩
private lemma arrows_swap_lu {N : ℕ} {α β : Type*} {G : SimpleGraph (Fin N)}
    {F₁ : SimpleGraph α} {F₂ : SimpleGraph β}
    (h : Arrows G F₁ F₂) : Arrows G F₂ F₁ := fun R hR => by
  rcases h (G \ R) sdiff_le with h1 | h2
  · exact Or.inr h1
  · left
    have hEq : G \ (G \ R) = R := by
      ext x y; simp only [sdiff_adj]
      exact ⟨fun ⟨h1, h2⟩ => by by_contra hn; exact h2 ⟨h1, hn⟩, fun hr => ⟨hR hr, fun ⟨_, hn⟩ => hn hr⟩⟩
    rwa [hEq] at h2
private lemma lu_edge_cov {N : ℕ} {G : SimpleGraph (Fin N)} {K_star X U' : Finset (Fin N)}
    (x y : Fin N) (h : (G \ starCoverLU G (X ∪ U')).Adj x y) :
    (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U').Adj x y := by
  rcases h with ⟨hGxy, hnotR⟩
  by_cases hKK : x ∈ K_star ∧ y ∈ K_star; exact Or.inl hKK
  exact Or.inr ⟨⟨⟨hGxy, fun h => hKK ⟨h.1, h.2.1⟩⟩,
    fun h => hnotR ⟨hGxy, Or.inl (Finset.mem_union_left _ h)⟩,
    fun h => hnotR ⟨hGxy, Or.inr (Finset.mem_union_left _ h)⟩⟩,
    fun h => hnotR ⟨hGxy, Or.inl (Finset.mem_union_right _ h)⟩,
    fun h => hnotR ⟨hGxy, Or.inr (Finset.mem_union_right _ h)⟩⟩

private lemma star_deg_le_of_adj {N : ℕ} {G' H' : SimpleGraph (Fin N)}
    {a : List ℕ} (c : (starForestL a).Copy G') (i : Fin a.length)
    (hadj : ∀ l : Fin a[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) :
    a[i] ≤ H'.degree (c ⟨i, 0⟩) := by
  have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
      H'.neighborFinset (c ⟨i, 0⟩) := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩; exact (H'.mem_neighborFinset ..).mpr (hadj l)
  have hinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
    Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    SimpleGraph.card_neighborFinset_eq_degree] at hc

private lemma starForest_inter_sum_le {N : ℕ} {G' : SimpleGraph (Fin N)}
    {a : List ℕ} (c : (starForestL a).Copy G') (W : Finset (Fin N)) :
    ∑ i : Fin a.length, (((Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ W).card ≤ W.card := by
  have hdisj : ∀ i j : Fin a.length, i ≠ j →
      Disjoint ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩))
        ((Finset.univ : Finset (Fin (a[j] + 1))).image (fun l => c ⟨j, l⟩)) := fun i j hij =>
    Finset.disjoint_left.mpr (fun u hu1 hu2 => by
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (c.injective hEq)).symm)
  rw [← Finset.card_biUnion (fun i _ j _ hij =>
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj i j hij))]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))

private lemma starForest_bdry_sum_le {N : ℕ} {G' H' : SimpleGraph (Fin N)}
    {K_star : Finset (Fin N)} {a : List ℕ} (c : (starForestL a).Copy G') :
    ∑ i : Fin a.length,
      (((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
        (fun e => e ∈ H'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)).card ≤
      bdryEdgeCount H' K_star := by
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun u hu1 hu2 => by
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (c.injective hEq)).symm)
  let E_b : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
  have hdisj : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint E_b := fun i _ j _ hij => by
    rw [Function.onFun, Finset.disjoint_left]; intro e hei hej
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hei).1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hej).1 with ⟨lj, _, hEq⟩
    have hm1 : c ⟨i, 0⟩ ∈ starV i := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hm2 : c ⟨i, 0⟩ ∈ starV j := by
      rcases Sym2.eq_iff.mp hEq.symm with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · rw [h1]; exact Finset.mem_image.mpr ⟨lj.succ, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp (hSV_disj i j hij) hm1 hm2
  rw [← Finset.card_biUnion hdisj]; unfold bdryEdgeCount
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ e he => by
    have h2 := (Finset.mem_filter.mp he).2; exact Finset.mem_filter.mpr ⟨H'.mem_edgeFinset.mpr h2.1, h2.2⟩)

private lemma star_center_K_pt {N : ℕ} {G G' : SimpleGraph (Fin N)} (hG'le : G' ≤ G)
    {K_star : Finset (Fin N)} {a : List ℕ} (c : (starForestL a).Copy G')
    (i : Fin a.length) (hc0K : c ⟨i, 0⟩ ∈ K_star) :
    a[i] + 1 ≤ (((Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ K_star).card +
      (((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
        (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)).card := by
  let L_K := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)
  let L_nK := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
  have hinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
    Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hLK : L_K.card + 1 ≤ (((Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ K_star).card := by
    have hsub : insert (c ⟨i, 0⟩) (L_K.image (fun l => c ⟨i, l.succ⟩)) ⊆
        ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ K_star := fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
      · rcases Finset.mem_image.mp hv2 with ⟨l, hl, rfl⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
    have hnot0 : c ⟨i, 0⟩ ∉ L_K.image (fun l => c ⟨i, l.succ⟩) := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
      exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
  let E_b := ((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
    (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
  have hLnK : L_nK.card ≤ E_b.card := by
    have hsub : L_nK.image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) ⊆ E_b := fun e he => by
      rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
      have hadj := hG'le (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l))
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
        ⟨hadj, fun h => (Finset.mem_filter.mp hl).2 h.2.1⟩, c ⟨i, 0⟩, hc0K, Sym2.mem_mk_left ..⟩
    have hinjE : Function.Injective (fun l : Fin a[i] => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) := fun l₁ l₂ hEq => by
      rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hinj h2
      · exact absurd (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2).symm (Fin.succ_ne_zero l₂)
    have hc := Finset.card_le_card hsub; rwa [Finset.card_image_of_injective _ hinjE] at hc
  have hpart : L_K.card + L_nK.card = a[i] := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l => c ⟨i, l.succ⟩ ∈ K_star)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  change L_nK.card ≤ _ at hLnK
  linarith only [hLK, hLnK, hpart]

private lemma lu_IK3_sum_lb {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {K_star X U' : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a : List ℕ} (ha : IsValidSeq a) (haD : a[0]'(isValidSeq_length_pos ha) = D)
    (c : (starForestL a).Copy (G \ starCoverLU G (X ∪ U')))
    {T_A : Finset ℕ} (hTA_sub : T_A ⊆ Finset.Icc 3 (D - 1)) (hTA_ne : T_A.Nonempty)
    (hTA_gt : ∀ h ∈ T_A, 1 + X.card + (Us h).card < countGe a h) :
    let I_K := (Finset.univ : Finset (Fin a.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)
    let I_K3 := I_K.filter (fun i => 3 ≤ a[i])
    (X.card + 2 ≤ I_K3.card) ∧
    ((∑ h ∈ T_A, (countGe a h - 1 - X.card - (Us h).card)) + X.card + (D - 2) ≤
      ∑ i ∈ I_K3, (a[i] - 2)) := by
  intro I_K I_K3
  set H := deleteVertsEdges (delIntEdges G K_star) X
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hR_cov := @lu_edge_cov N G K_star X U'
  have ha_leD : ∀ i : Fin a.length, a[i] ≤ D := fun i => by
    have h1 := isValidSeq_antitone ha (show (⟨0, isValidSeq_length_pos ha⟩ : Fin a.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    change a[i] ≤ a[0]'(isValidSeq_length_pos ha) at h1; linarith only [h1, haD]
  have h0_IK : (⟨0, isValidSeq_length_pos ha⟩ : Fin a.length) ∈ I_K := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hnotK
    let i0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    have hc := star_deg_le_of_adj (H' := H) c i0 (fun l => by
      rcases hR_cov _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l)) with hKK | hHU
      · exact absurd hKK.1 hnotK
      · exact hHU.1)
    have hdeg := hHdeg (c ⟨i0, 0⟩); have hai0 : a[i0] = D := haD; clear * - hc hdeg hai0 hD; omega
  have hlayer_IK : ∀ h ∈ Finset.Icc 3 (D - 1), countGe a h - (Us h).card ≤ (I_K.filter (fun i => h ≤ a[i])).card := by
    intro h hh
    let A := (Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i])
    let A_in := A.filter (fun i => c ⟨i, 0⟩ ∈ K_star)
    let A_out := A.filter (fun i => c ⟨i, 0⟩ ∉ K_star)
    have hA_card : A.card = countGe a h := (countGe_eq_card_fin a h).symm
    have hA_part : A_in.card + A_out.card = A.card := Finset.card_filter_add_card_filter_not _
    have hA_in_eq : A_in = I_K.filter (fun i => h ≤ a[i]) := by ext i; simp [A_in, A, I_K, and_comm]
    have hA_out_le : A_out.card ≤ (Us h).card := by
      have hhit : ∀ i ∈ A_out, 1 ≤ (starV i ∩ Us h).card := fun i hi => by
        rcases Finset.mem_filter.mp hi with ⟨hiA, hnotK⟩
        have hhi : h ≤ a[i] := (Finset.mem_filter.mp hiA).2
        by_contra hlt; push Not at hlt
        have hdisj : Disjoint (starV i) (Us h) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by clear * - hlt; omega))
        have hc := star_deg_le_of_adj (H' := deleteVertsEdges H (Us h)) c i (fun l => by
          rcases hR_cov _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)) with hKK | hHU
          · exact absurd hKK.1 hnotK
          · exact ⟨hHU.1, Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩),
              Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)⟩)
        have hdeg := hUs_deg h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; clear * - this; omega⟩) (c ⟨i, 0⟩)
        rw [if_pos (Finset.mem_Icc.mp hh).2] at hdeg
        have hh3 : 3 ≤ h := (Finset.mem_Icc.mp hh).1; clear * - hc hdeg hhi hh3; omega
      have h1 : A_out.card ≤ ∑ i ∈ A_out, (starV i ∩ Us h).card := by
        calc A_out.card = ∑ _i ∈ A_out, 1 := by simp
          _ ≤ ∑ i ∈ A_out, (starV i ∩ Us h).card := Finset.sum_le_sum hhit
      exact le_trans h1 (le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c (Us h)))
    rw [← hA_in_eq]; clear * - hA_card hA_part hA_out_le; omega
  constructor
  · obtain ⟨h0, hh0⟩ := hTA_ne
    have h1 := hlayer_IK h0 (hTA_sub hh0); have h2 := hTA_gt h0 hh0
    have h3 := Finset.card_le_card (show I_K.filter (fun i => h0 ≤ a[i]) ⊆ I_K3 from fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨hiK, hhi⟩
      exact Finset.mem_filter.mpr ⟨hiK, le_trans (Finset.mem_Icc.mp (hTA_sub hh0)).1 hhi⟩)
    clear * - h1 h2 h3; omega
  · have hswap : ∑ i ∈ I_K3, (a[i] - 2) = ∑ h ∈ Finset.Icc 3 D, (I_K.filter (fun i => h ≤ a[i])).card := by
      have h1 : ∀ i ∈ I_K3, a[i] - 2 = ((Finset.Icc 3 D).filter (fun h => h ≤ a[i])).card := fun i hi => by
        have h3 : 3 ≤ a[i] := (Finset.mem_filter.mp hi).2; have hle := ha_leD i
        have hfeq : (Finset.Icc 3 D).filter (fun h => h ≤ a[i]) = Finset.Icc 3 a[i] := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; clear * - hle; omega
        rw [hfeq, Nat.card_Icc]; clear * - h3; omega
      rw [Finset.sum_congr rfl h1]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h hh => ?_)
      have h3 : 3 ≤ h := (Finset.mem_Icc.mp hh).1
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, I_K3]
      exact ⟨fun ⟨⟨hi, _⟩, hhi⟩ => ⟨hi, hhi⟩, fun ⟨hi, hhi⟩ => ⟨⟨hi, le_trans h3 hhi⟩, hhi⟩⟩
    rw [hswap]
    have hTA_Icc : T_A ⊆ Finset.Icc 3 D := fun h hh =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hTA_sub hh)).1, by have := (Finset.mem_Icc.mp (hTA_sub hh)).2; clear * - this; omega⟩
    rw [← Finset.sum_sdiff hTA_Icc]
    have hpart1 : (∑ h ∈ T_A, (countGe a h - 1 - X.card - (Us h).card)) + T_A.card * (1 + X.card) ≤
        ∑ h ∈ T_A, (I_K.filter (fun i => h ≤ a[i])).card := by
      have h1 : (∑ h ∈ T_A, (countGe a h - 1 - X.card - (Us h).card)) + T_A.card * (1 + X.card) =
          ∑ h ∈ T_A, ((countGe a h - 1 - X.card - (Us h).card) + (1 + X.card)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      rw [h1]
      exact Finset.sum_le_sum (fun h hh => by have hlb := hlayer_IK h (hTA_sub hh); have hgt := hTA_gt h hh; clear * - hlb hgt; omega)
    have hpart2 : (Finset.Icc 3 D \ T_A).card ≤ ∑ h ∈ Finset.Icc 3 D \ T_A, (I_K.filter (fun i => h ≤ a[i])).card := by
      calc (Finset.Icc 3 D \ T_A).card = ∑ _h ∈ Finset.Icc 3 D \ T_A, 1 := by simp
        _ ≤ ∑ h ∈ Finset.Icc 3 D \ T_A, (I_K.filter (fun i => h ≤ a[i])).card := Finset.sum_le_sum (fun h hh => by
            refine Finset.card_pos.mpr ⟨⟨0, isValidSeq_length_pos ha⟩, Finset.mem_filter.mpr ⟨h0_IK, ?_⟩⟩
            have hleD : h ≤ D := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2
            change h ≤ a[0]'(isValidSeq_length_pos ha); linarith only [hleD, haD])
    have hsdiff : (Finset.Icc 3 D \ T_A).card + T_A.card = D - 2 := by
      rw [Finset.card_sdiff_of_subset hTA_Icc, Nat.card_Icc]
      have hTA_le : T_A.card ≤ D + 1 - 3 := by have := Finset.card_le_card hTA_Icc; rwa [Nat.card_Icc] at this
      clear * - hTA_le hD; omega
    have hmul : T_A.card + X.card ≤ T_A.card * (1 + X.card) := by
      have : T_A.card * (1 + X.card) = T_A.card + T_A.card * X.card := by ring
      have hr : X.card ≤ T_A.card * X.card := Nat.le_mul_of_pos_left X.card (Finset.card_pos.mpr hTA_ne)
      linarith only [this, hr]
    clear * - hpart1 hpart2 hsdiff hmul; omega

/-- Helper: `3 * c2 + ∑_{I_K3} (a[i] - 2) ≤ |K*| + 3 * |U_rem| + 3 * tau1_out + b2 + bdef`. -/
private lemma lu_3c2_bound {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U' U3 : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {a : List ℕ} (c : (starForestL a).Copy (G \ starCoverLU G (X ∪ U'))) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U3
    let H_out := deleteVertsEdges H_2 K_star
    let I_K3 := ((Finset.univ : Finset (Fin a.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)).filter (fun i => 3 ≤ a[i])
    3 * countGe a 2 + ∑ i ∈ I_K3, (a[i] - 2) ≤
      K_star.card + 3 * (U3 \ U').card + 3 * tauK H_out 1 + bdryEdgeCount H_2 K_star + bdryDef G D K_star := by
  intro H_2 H_out I_K3
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U_rem := U3 \ U'
  have hR_cov := @lu_edge_cov N G K_star X U'
  have htau_ne : {k : ℕ | ∃ W : Finset (Fin N), W.card = k ∧ HasABColoring (deleteVertsEdges H_out W) 1 0}.Nonempty := by
    refine ⟨N, Finset.univ, by simp, (hasABColoring_zero_iff _ 1).mpr (fun v => ?_)⟩
    have h0 : (deleteVertsEdges H_out Finset.univ).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu; exact hu.2.1 (Finset.mem_univ v)
    linarith only [h0]
  obtain ⟨V_1, hV1_card, hV1_col⟩ := Nat.sInf_mem htau_ne
  have hV1_deg1 : ∀ v : Fin N, (deleteVertsEdges H_out V_1).degree v ≤ 1 :=
    (hasABColoring_zero_iff (deleteVertsEdges H_out V_1) 1).mp hV1_col
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  let I_K := (Finset.univ : Finset (Fin a.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)
  let I_2 := (Finset.univ : Finset (Fin a.length)).filter (fun i => 2 ≤ a[i])
  let E_bdef : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
  let E_b2 : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H_2.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
  have hpt2 : ∀ i ∈ I_2, 3 + (if i ∈ I_K ∧ 3 ≤ a[i] then a[i] - 2 else 0) ≤
      (starV i ∩ K_star).card + 3 * (starV i ∩ U_rem).card + 3 * (starV i ∩ V_1).card +
        (E_b2 i).card + (E_bdef i).card := fun i hi => by
    have h2 : 2 ≤ a[i] := (Finset.mem_filter.mp hi).2
    by_cases hiK : i ∈ I_K
    · have h1 := star_center_K_pt sdiff_le c i (Finset.mem_filter.mp hiK).2
      change a[i] + 1 ≤ (starV i ∩ K_star).card + (E_bdef i).card at h1
      by_cases h3 : 3 ≤ a[i]
      · rw [if_pos ⟨hiK, h3⟩]; clear * - h1 h3; omega
      · rw [if_neg (fun h => h3 h.2)]; clear * - h1 h2; omega
    · rw [if_neg (fun h => hiK h.1), add_zero]
      by_cases hu : 1 ≤ (starV i ∩ U_rem).card; · clear * - hu; omega
      by_cases hv : 1 ≤ (starV i ∩ V_1).card; · clear * - hv; omega
      push Not at hu hv
      have hdisjU : Disjoint (starV i) U_rem := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by clear * - hu; omega))
      have hdisjV : Disjoint (starV i) V_1 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by clear * - hv; omega))
      have hnotK : c ⟨i, 0⟩ ∉ K_star := fun h => hiK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hexK : ∃ l : Fin a[i], c ⟨i, l.succ⟩ ∈ K_star := by
        by_contra hno; push Not at hno
        have hc := star_deg_le_of_adj (H' := deleteVertsEdges H_out V_1) c i (fun l => by
          rcases hR_cov _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)) with hKK | hHU
          · exact absurd hKK.1 hnotK
          · exact ⟨⟨⟨hHU.1,
              fun h => Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.1⟩),
              fun h => Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.2⟩)⟩,
              hnotK, hno l⟩,
              Finset.disjoint_left.mp hdisjV (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩),
              Finset.disjoint_left.mp hdisjV (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)⟩)
        have hdeg1 := hV1_deg1 (c ⟨i, 0⟩); clear * - hc hdeg1 h2; omega
      obtain ⟨l, hlK⟩ := hexK
      have hk1 : 1 ≤ (starV i ∩ K_star).card := Finset.card_pos.mpr ⟨c ⟨i, l.succ⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩⟩
      rcases hR_cov _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)) with hKK | hHU
      · exact absurd hKK.1 hnotK
      · have hH2adj : H_2.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := ⟨hHU.1,
          fun h => Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.1⟩),
          fun h => Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.2⟩)⟩
        have hb2_1 : 1 ≤ (E_b2 i).card := Finset.card_pos.mpr ⟨s(c ⟨i, 0⟩, c ⟨i, l.succ⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hH2adj, c ⟨i, l.succ⟩, hlK, Sym2.mem_mk_right ..⟩⟩
        have hbdef_1 : 1 ≤ (E_bdef i).card := Finset.card_pos.mpr ⟨s(c ⟨i, 0⟩, c ⟨i, l.succ⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hH2adj.1.1, c ⟨i, l.succ⟩, hlK, Sym2.mem_mk_right ..⟩⟩
        clear * - hk1 hb2_1 hbdef_1; omega
  have hsum := Finset.sum_le_sum hpt2
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum
  have hI2_card : I_2.card = countGe a 2 := (countGe_eq_card_fin a 2).symm
  have hIK3_eq : ∑ i ∈ I_2, (if i ∈ I_K ∧ 3 ≤ a[i] then a[i] - 2 else 0) = ∑ i ∈ I_K3, (a[i] - 2) := by
    rw [← Finset.sum_filter]; congr 1; ext i
    simp only [Finset.mem_filter, I_2, I_K3, I_K, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hK', h3⟩ => ⟨hK', h3⟩, fun ⟨hK', h3⟩ => ⟨by clear * - h3; omega, hK', h3⟩⟩
  rw [hI2_card, hIK3_eq] at hsum
  have hK_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_2) (f := fun i => (starV i ∩ K_star).card) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c K_star)
  have hU_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_2) (f := fun i => (starV i ∩ U_rem).card) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c U_rem)
  have hV_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_2) (f := fun i => (starV i ∩ V_1).card) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c V_1)
  have hB2_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_2) (f := fun i => (E_b2 i).card) (fun _ => Nat.zero_le _)) (starForest_bdry_sum_le (H' := H_2) (K_star := K_star) c)
  have hBd_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_2) (f := fun i => (E_bdef i).card) (fun _ => Nat.zero_le _)) (starForest_bdry_sum_le (H' := delIntEdges G K_star) (K_star := K_star) c)
  have hbd_eq := oddDegDComp_bdryEdgeCount_eq hK
  change V_1.card = tauK H_out 1 at hV1_card
  linarith only [hsum, hK_le, hU_le, hV_le, hB2_le, hBd_le, hV1_card, hbd_eq]

/-- Helper: `3 * c3 + ∑_{I_K3} (a[i] - 2) ≤ |K*| + 3 * |U_rem| + bdef`. -/
private lemma lu_3c3_bound {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U' U3 : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hH2_deg2 : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U3).degree v ≤ 2)
    {a : List ℕ} (c : (starForestL a).Copy (G \ starCoverLU G (X ∪ U'))) :
    let I_K3 := ((Finset.univ : Finset (Fin a.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)).filter (fun i => 3 ≤ a[i])
    3 * countGe a 3 + ∑ i ∈ I_K3, (a[i] - 2) ≤ K_star.card + 3 * (U3 \ U').card + bdryDef G D K_star := by
  intro I_K3
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set H_2 := deleteVertsEdges H U3; set U_rem := U3 \ U'
  have hR_cov := @lu_edge_cov N G K_star X U'
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  let I_K := (Finset.univ : Finset (Fin a.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)
  let I_3 := (Finset.univ : Finset (Fin a.length)).filter (fun i => 3 ≤ a[i])
  have hpt3 : ∀ i ∈ I_3, 3 + (if i ∈ I_K then a[i] - 2 else 0) ≤
      (starV i ∩ K_star).card + 3 * (starV i ∩ U_rem).card +
        (((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
          (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)).card := fun i hi => by
    have h3 : 3 ≤ a[i] := (Finset.mem_filter.mp hi).2
    by_cases hiK : i ∈ I_K
    · rw [if_pos hiK]
      have h1 := star_center_K_pt sdiff_le c i (Finset.mem_filter.mp hiK).2
      change a[i] + 1 ≤ (starV i ∩ K_star).card + _ at h1; clear * - h1 h3; omega
    · rw [if_neg hiK, add_zero]
      have hu1 : 1 ≤ (starV i ∩ U_rem).card := by
        by_contra hlt; push Not at hlt
        have hdisj : Disjoint (starV i) U_rem := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by clear * - hlt; omega))
        have hnotK : c ⟨i, 0⟩ ∉ K_star := fun h => hiK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hc := star_deg_le_of_adj (H' := H_2) c i (fun l => by
          rcases hR_cov _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)) with hKK | hHU
          · exact absurd hKK.1 hnotK
          · exact ⟨hHU.1,
              fun h => Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.1⟩),
              fun h => Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.2⟩)⟩)
        have hdeg := hH2_deg2 (c ⟨i, 0⟩); clear * - hc hdeg h3; omega
      clear * - hu1; omega
  have hsum := Finset.sum_le_sum hpt3
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum
  have hI3_card : I_3.card = countGe a 3 := (countGe_eq_card_fin a 3).symm
  have hIK3_eq : ∑ i ∈ I_3, (if i ∈ I_K then a[i] - 2 else 0) = ∑ i ∈ I_K3, (a[i] - 2) := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp [I_3, I_K3, I_K, and_comm]
  rw [hI3_card, hIK3_eq] at hsum
  have hK_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_3) (f := fun i => (starV i ∩ K_star).card) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c K_star)
  have hU_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_3) (f := fun i => (starV i ∩ U_rem).card) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c U_rem)
  have hB_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_3) (fun _ => Nat.zero_le _)) (starForest_bdry_sum_le (H' := delIntEdges G K_star) (K_star := K_star) c)
  have hbd_eq := oddDegDComp_bdryEdgeCount_eq hK
  linarith only [hsum, hK_le, hU_le, hB_le, hbd_eq]

/-- **All 4 Large-`U` (`t ≤ r + U`) Inequalities** from a single `c : (starForestL a_top).Copy R_U'`. -/
theorem sub3b_largeU_bounds {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top : List ℕ} (ha : IsValidSeq a_top) (hb : IsValidSeq b_top)
    (haD : a_top[0]'(isValidSeq_length_pos ha) = D)
    (hG_ab : Arrows G (starForestL a_top) (starForestL b_top))
    (hsp_pos : K_star.card / 2 + X.card < a_top.length)
    (ht_gt_r : X.card < b_top.length) (hlargeU : b_top.length ≤ X.card + (Us 3).card)
    {T_A : Finset ℕ} (hTA_sub : T_A ⊆ Finset.Icc 3 (D - 1)) (hTA_ne : T_A.Nonempty)
    (hTA_gt : ∀ h ∈ T_A, 1 + X.card + (Us h).card < countGe a_top h) :
    let w := K_star.card / 2; let r := X.card; let U := (Us 3).card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let H_out := deleteVertsEdges H_2 K_star
    let e := H_2.edgeSet.ncard; let tau1_out := tauK H_out 1
    let b2 := bdryEdgeCount H_2 K_star; let bdef := bdryDef G D K_star; let Dm2 := D - 2
    let sp := a_top.length - (w + r); let t := b_top.length
    let c2 := countGe a_top 2; let c3 := countGe a_top 3
    let ET := ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card)
    (sp + c2 + 2 * t + ET ≤ w + 2 * U + e + 1) ∧
    (ET + 4 * r + Dm2 + 5 ≤ 2 * w + bdef) ∧
    (3 * c3 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + bdef + 4) ∧
    (3 * c2 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + 3 * tau1_out + b2 + bdef + 4) := by
  intro w r U H_2 H_out e tau1_out b2 bdef Dm2 sp t c2 c3 ET
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hKcard : K_star.card = 2 * w + 1 := by
    rcases hK.hodd with ⟨k, hk⟩; change K_star.card = 2 * k + 1 at hk; clear * - hk; omega
  have hsp_eq : sp + w + r = a_top.length := by
    have : sp + (w + r) = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this]
  obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq (show t - 1 - r ≤ (Us 3).card by clear * - hlargeU ht_gt_r; omega)
  have hUrem_card : (Us 3 \ U').card = U + r + 1 - t := by
    rw [Finset.card_sdiff_of_subset hU'sub, hU'card]; clear * - hlargeU ht_gt_r; omega
  have hRS_nu : matchingNum (starCoverLU G (X ∪ U')) < b_top.length := by
    have h1 := matchingNum_starCover_sup_le G ⊥ (X ∪ U'); dsimp only at h1
    have hbot : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
      simp at this; linarith only [hMc, this]
    rw [sup_bot_eq, hbot, add_zero] at h1
    have h2 : (X ∪ U').card ≤ r + U'.card := Finset.card_union_le X U'
    change matchingNum (starCoverLU G (X ∪ U')) ≤ (X ∪ U').card at h1; clear * - h1 h2 hU'card ht_gt_r; omega
  obtain ⟨c⟩ : Nonempty ((starForestL a_top).Copy (G \ starCoverLU G (X ∪ U'))) := by
    rcases arrows_swap_lu hG_ab (starCoverLU G (X ∪ U')) (fun _ _ h => h.1) with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt hb hRS_nu)
    · exact hblue
  have hR_cov := @lu_edge_cov N G K_star X U'
  have hbd1 : sp + c2 + 2 * t + ET ≤ w + 2 * U + e + 1 := by
    let Us0 : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
    have hTA_Icc : T_A ⊆ Finset.Icc 3 D := fun h hh =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hTA_sub hh)).1, by have := (Finset.mem_Icc.mp (hTA_sub hh)).2; clear * - this; omega⟩
    have h1 := single_K_2inT_large_U_bound (H := H) (Us := Us0) hD hK hHdeg hUs_deg
      hR_cov ha haD c hTA_Icc
    have hU3 : Us0 3 = Us 3 := if_pos (by clear * - hD; omega)
    have hfilt : T_A.filter (fun h => h ≤ D - 1) = T_A :=
      Finset.filter_true_of_mem (fun h hh => (Finset.mem_Icc.mp (hTA_sub hh)).2)
    have hsum_Us : ∑ h ∈ T_A, (Us0 h).card = ∑ h ∈ T_A, (Us h).card :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [Us0]; rw [if_pos (Finset.mem_Icc.mp (hTA_sub hh)).2])
    rw [hU3, hfilt, hUrem_card, hsum_Us] at h1
    have hET_sum : ET + (∑ h ∈ T_A, (Us h).card) + T_A.card * (1 + r) = ∑ h ∈ T_A, countGe a_top h := by
      have h1' : ∑ h ∈ T_A, ((countGe a_top h - 1 - r - (Us h).card) + (Us h).card + (1 + r)) =
          ∑ h ∈ T_A, countGe a_top h :=
        Finset.sum_congr rfl (fun h hh => by have := hTA_gt h hh; clear * - this; omega)
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1'
      change ET + (∑ h ∈ T_A, (Us h).card) + (T_A.card * 1 + T_A.card * r) = _ at h1'
      have hmul : T_A.card * (1 + r) = T_A.card * 1 + T_A.card * r := by ring
      linarith only [h1', hmul]
    have hmul_ge : 1 + r ≤ T_A.card * (1 + r) := Nat.le_mul_of_pos_left (1 + r) (Finset.card_pos.mpr hTA_ne)
    change a_top.length + c2 + ∑ h ∈ T_A, countGe a_top h ≤ 2 * w + 2 * (U + r + 1 - t) + (∑ h ∈ T_A, (Us h).card) + e at h1
    clear * - h1 hET_sum hmul_ge hsp_eq hlargeU ht_gt_r; omega
  obtain ⟨hIK3_ge, hIK3_sum⟩ := lu_IK3_sum_lb hD hHdeg hUs_deg ha haD c hTA_sub hTA_ne hTA_gt
  let I_K := (Finset.univ : Finset (Fin a_top.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)
  let I_K3 := I_K.filter (fun i => 3 ≤ a_top[i])
  change r + 2 ≤ I_K3.card at hIK3_ge
  change ET + r + Dm2 ≤ ∑ i ∈ I_K3, (a_top[i] - 2) at hIK3_sum
  have hSbdef : ∑ i : Fin a_top.length,
      (((Finset.univ : Finset (Fin a_top[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
        (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)).card ≤ bdef := by
    have h1 := starForest_bdry_sum_le (H' := delIntEdges G K_star) (K_star := K_star) c
    have h2 := oddDegDComp_bdryEdgeCount_eq hK
    change _ ≤ bdryEdgeCount (delIntEdges G K_star) K_star at h1; linarith only [h1, h2]
  have hbd2 : ET + 4 * r + Dm2 + 5 ≤ 2 * w + bdef := by
    have hsum := Finset.sum_le_sum (s := I_K3) (fun i hi => by
      have h1 := star_center_K_pt sdiff_le c i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have h3 : 3 ≤ a_top[i] := (Finset.mem_filter.mp hi).2
      show 3 + (a_top[i] - 2) ≤ (((Finset.univ : Finset (Fin (a_top[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ K_star).card +
        (((Finset.univ : Finset (Fin a_top[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
          (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)).card
      clear * - h1 h3; omega)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hK_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_K3) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c K_star)
    have hB_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_K3) (fun _ => Nat.zero_le _)) hSbdef
    clear * - hsum hIK3_ge hIK3_sum hK_le hB_le hKcard; omega
  have hbd3 : 3 * c3 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + bdef + 4 := by
    have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
      have h1 := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩) v
      rwa [if_pos (by clear * - hD; omega : 3 ≤ D - 1)] at h1
    have h3 := lu_3c3_bound (U3 := Us 3) hK hH2_deg2 c
    dsimp only at h3
    change 3 * c3 + ∑ i ∈ I_K3, (a_top[i] - 2) ≤ K_star.card + 3 * (Us 3 \ U').card + bdef at h3
    clear * - h3 hIK3_sum hKcard hUrem_card hlargeU ht_gt_r; omega
  have hbd4 : 3 * c2 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + 3 * tau1_out + b2 + bdef + 4 := by
    have h4 := lu_3c2_bound (U3 := Us 3) hK c
    dsimp only at h4
    change 3 * c2 + ∑ i ∈ I_K3, (a_top[i] - 2) ≤ K_star.card + 3 * (Us 3 \ U').card + 3 * tau1_out + b2 + bdef at h4
    clear * - h4 hIK3_sum hKcard hUrem_card hlargeU ht_gt_r; omega
  exact ⟨hbd1, hbd2, hbd3, hbd4⟩

end Erdos561
