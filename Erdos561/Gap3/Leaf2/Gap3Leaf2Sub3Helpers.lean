module

public import Erdos561.Gap3.Core.Gap3GlobalBounds
public import Erdos561.Gap3.Leaf2.Gap3Leaf2RegimeI

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- For any `Δ(H) ≤ 2` graph, `e(H) ≤ ν(H) + 2 * τ₁(H)`. -/
lemma deg_le_two_e_le_nu_add_two_tau1 {N : ℕ} {H : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) :
    H.edgeSet.ncard ≤ matchingNum H + 2 * tauK H 1 := by
  obtain ⟨W, hWcol, card⟩ := exists_min_tauAB H 1 0
  have hHW_deg : ∀ v : Fin N, (deleteVertsEdges H W).degree v ≤ 1 :=
    (hasABColoring_zero_iff _ 1).mp hWcol
  have hHW_nu : (deleteVertsEdges H W).edgeSet.ncard ≤ matchingNum H :=
    le_matchingNum_of_hasMatchingOfSize ⟨deleteVertsEdges H W, deleteVertsEdges_le H W,
      fun v => by convert hHW_deg v, rfl⟩
  have lost := edge_count_le_deg_mul_card_add_delete H hdeg W
  change W.card = tauK H 1 at card
  omega

lemma Hout_edges_add_bdry {N : ℕ} {G : SimpleGraph (Fin N)} {K_star X U : Finset (Fin N)} :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    (deleteVertsEdges H_2 K_star).edgeSet.ncard + bdryEdgeCount H_2 K_star = H_2.edgeSet.ncard := by
  intro H_2
  have hsub : (deleteVertsEdges H_2 K_star).edgeFinset ⊆ H_2.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hsdiff : H_2.edgeFinset \ (deleteVertsEdges H_2 K_star).edgeFinset =
      H_2.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_edgeFinset]
    constructor
    · rintro ⟨hH, hnot⟩
      by_cases ha : a ∈ K_star
      · exact ⟨hH, a, ha, Sym2.mem_mk_left a b⟩
      · have hb : b ∈ K_star := by by_contra hb; exact hnot ⟨hH, ha, hb⟩
        exact ⟨hH, b, hb, Sym2.mem_mk_right a b⟩
    · rintro ⟨hH, v, hv, hve⟩
      refine ⟨hH, fun hdel => ?_⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact hdel.2.1 hv
      · exact hdel.2.2 hv
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff] at hc
  have h1 : H_2.edgeFinset.card = H_2.edgeSet.ncard := by rw [← H_2.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : (deleteVertsEdges H_2 K_star).edgeFinset.card = (deleteVertsEdges H_2 K_star).edgeSet.ncard := by
    rw [← (deleteVertsEdges H_2 K_star).coe_edgeFinset, Set.ncard_coe_finset]
  unfold bdryEdgeCount; omega

lemma bdryEdgeCount_le_bdryDef_H2 {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)} (hK : OddDegDComp G D K_star) :
    bdryEdgeCount (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) K_star ≤
      bdryDef G D K_star := by
  have hbd := oddDegDComp_bdryEdgeCount_eq hK
  rw [← hbd]
  unfold bdryEdgeCount
  refine Finset.card_le_card (fun e he => ?_)
  rcases Finset.mem_filter.mp he with ⟨heH, hex⟩
  revert heH hex; induction e using Sym2.ind with | _ a b =>
  intro heH hex
  exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (mem_edgeFinset.mp heH).1.1, hex⟩

lemma wstar_add_matchingNum_Hout_le {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2) :
    K_star.card / 2 +
      matchingNum (deleteVertsEdges (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) K_star) ≤
      matchingNum G := by
  set H_out := deleteVertsEdges (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) K_star
  have hdisj : ∀ x y z, (inducedOn G K_star).Adj x y → ¬ H_out.Adj x z := fun x y z h1 h2 => h2.2.1 h1.1
  have hle : inducedOn G K_star ⊔ H_out ≤ G :=
    sup_le (fun _ _ h => h.2.2) (fun _ _ h => h.1.1.1.1)
  have hadd := matchingNum_disj_add (inducedOn G K_star) H_out hdisj
  have hmono := matchingNum_mono hle
  omega

lemma matchingNum_H2_le_Hout_add_bdry {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)} :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    matchingNum H_2 ≤ matchingNum (deleteVertsEdges H_2 K_star) + bdryEdgeCount H_2 K_star := by
  intro H_2
  obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum H_2
  let M_out := deleteVertsEdges M K_star
  have hMout_le : M_out ≤ deleteVertsEdges H_2 K_star := fun _ _ ⟨h1, h2, h3⟩ => ⟨hMle h1, h2, h3⟩
  have hMout_nu : M_out.edgeSet.ncard ≤ matchingNum (deleteVertsEdges H_2 K_star) :=
    le_matchingNum_of_hasMatchingOfSize ⟨M_out, hMout_le,
      fun w => by convert le_trans (degree_le_of_le (v := w) (deleteVertsEdges_le M K_star)) (hMdeg w), rfl⟩
  have hsub : M_out.edgeFinset ⊆ M.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hdiff : M.edgeFinset \ M_out.edgeFinset ⊆
      H_2.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heM, heMo⟩
    revert heM heMo; induction e using Sym2.ind with | _ a b =>
    intro heM heMo
    have hab : M.Adj a b := mem_edgeFinset.mp heM
    have hH : H_2.Adj a b := hMle hab
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hH, ?_⟩
    by_cases ha : a ∈ K_star
    · exact ⟨a, ha, Sym2.mem_mk_left a b⟩
    · have hb : b ∈ K_star := by by_contra hb; exact heMo (mem_edgeFinset.mpr ⟨hab, ha, hb⟩)
      exact ⟨b, hb, Sym2.mem_mk_right a b⟩
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hd := Finset.card_le_card hdiff
  have h1 : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : M_out.edgeFinset.card = M_out.edgeSet.ncard := by rw [← M_out.coe_edgeFinset, Set.ncard_coe_finset]
  unfold bdryEdgeCount at *; omega

lemma tauK_mono_subgraph {N : ℕ} {H₁ H₂ : SimpleGraph (Fin N)} (hle : H₁ ≤ H₂) (k : ℕ) :
    tauK H₁ k ≤ tauK H₂ k := tauAB_mono hle k 0

private lemma blue_bx_Hout_per_star_inK_hitU {N D : ℕ}
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {b : List ℕ} (c : (starForestL b).Copy (G \ R))
    (i : Fin b.length)
    (hdisjX : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) X)
    (hc0K : c ⟨i, 0⟩ ∈ K_star) :
    let starV := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
    let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
    (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
      (starV ∩ K_star).card := by
  intro starV Us'
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hnotX : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ X := fun k =>
    Finset.disjoint_left.mp hdisjX (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hstar_adj : ∀ l : Fin b[i], (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun l =>
    c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
  let S_ex := (Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint starV (Us' h))
  have hsum_eq : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) = S_ex.card := by
    rw [← Finset.sum_filter]; simp [S_ex]
  rw [hsum_eq]
  by_cases hSne : S_ex.Nonempty
  · obtain ⟨h₀, hh₀_mem, hh₀_min⟩ : ∃ h₀ ∈ S_ex, ∀ h ∈ S_ex, h₀ ≤ h :=
      ⟨S_ex.min' hSne, Finset.min'_mem S_ex hSne, fun h hh => Finset.min'_le S_ex h hh⟩
    have hh₀_f := Finset.mem_filter.mp hh₀_mem
    have hh₀_icc : h₀ ∈ Finset.Icc 3 D := hh₀_f.1
    have hh₀_disj : Disjoint starV (Us' h₀) := hh₀_f.2.2
    have hSex_le : S_ex.card ≤ b[i] - h₀ + 1 := by
      have hsub : S_ex ⊆ Finset.Icc h₀ b[i] := fun h hh =>
        Finset.mem_Icc.mpr ⟨hh₀_min h hh, (Finset.mem_filter.mp hh).2.1⟩
      have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
    let L_out := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
    have hLout_le : L_out.card ≤ h₀ - 1 := by
      have hsub : L_out.image (fun l : Fin b[i] => c ⟨i, l.succ⟩) ⊆
          (deleteVertsEdges H (Us' h₀)).neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        have hadj := hstar_adj l
        have h0U : c ⟨i, 0⟩ ∉ Us' h₀ :=
          Finset.disjoint_left.mp hh₀_disj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
        have hlU : c ⟨i, l.succ⟩ ∉ Us' h₀ :=
          Finset.disjoint_left.mp hh₀_disj (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)
        exact (mem_neighborFinset ..).mpr
          ⟨⟨⟨hadj.1, fun hint => (Finset.mem_filter.mp hl).2 hint.2.1⟩, hnotX 0, hnotX l.succ⟩, h0U, hlU⟩
      have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj,
          (deleteVertsEdges H (Us' h₀)).card_neighborFinset_eq_degree] at hc
      have hdeg := hUs_deg h₀ hh₀_icc (c ⟨i, 0⟩); exact le_trans hc hdeg
    let L_in := (Finset.univ : Finset (Fin b[i])) \ L_out
    have hLin_sub : insert (c ⟨i, 0⟩) (L_in.image (fun l : Fin b[i] => c ⟨i, l.succ⟩)) ⊆ starV ∩ K_star := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
      · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
        have hlK : c ⟨i, l.succ⟩ ∈ K_star := by
          by_contra hno; exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩
    have hnot0 : c ⟨i, 0⟩ ∉ L_in.image (fun l : Fin b[i] => c ⟨i, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
      exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
    have hK_ge : b[i] - (h₀ - 1) + 1 ≤ (starV ∩ K_star).card := by
      have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hLin_sub
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
      have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L_out)
      change L_in.card + L_out.card = (Finset.univ : Finset (Fin b[i])).card at hpart
      simp only [Finset.card_univ, Fintype.card_fin] at hpart; omega
    have hh₀_ge3 : 3 ≤ h₀ := (Finset.mem_Icc.mp hh₀_icc).1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne; rw [hSne, Finset.card_empty]; omega

private lemma blue_bx_Hout_per_star_inK_disjU {N D : ℕ}
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    {b : List ℕ} (hb : IsValidSeq b) (c : (starForestL b).Copy (G \ R))
    (i : Fin b.length)
    (hdisjX : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) X)
    (hdisjU : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) (Us 3))
    (hc0K : c ⟨i, 0⟩ ∈ K_star) :
    let H_2' := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3) \ R
    let starV := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
    let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
    let E_bdry := ((Finset.univ : Finset (Fin b[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H_2'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
    2 + (if 3 ≤ b[i] ∧ Disjoint starV (Us 3) then 1 else 0) +
      (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
    (starV ∩ K_star).card + E_bdry.card := by
  intro H_2' starV Us' E_bdry
  have hpos_bi : 1 ≤ b[i] := isValidSeq_pos hb i
  have hSV_card : starV.card = b[i] + 1 := by
    have hinj : Function.Injective (fun l : Fin (b[i] + 1) => c ⟨i, l⟩) := fun l₁ l₂ h =>
      eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
    dsimp only [starV]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hstar_adj : ∀ l : Fin b[i], (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun l =>
    c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
  have hnotX : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ X := fun k =>
    Finset.disjoint_left.mp hdisjX (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hnotU : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ Us 3 := fun k =>
    Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  let L_out := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
  have hL_inj : Set.InjOn (fun l : Fin b[i] => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) (L_out : Set (Fin b[i])) := by
    intro l₁ _ l₂ _ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
    · exact absurd (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2).symm (Fin.succ_ne_zero l₂)
  have hL_maps : ∀ l ∈ L_out, s(c ⟨i, 0⟩, c ⟨i, l.succ⟩) ∈ E_bdry := fun l hl => by
    have hlnK : c ⟨i, l.succ⟩ ∉ K_star := (Finset.mem_filter.mp hl).2
    have hadj := hstar_adj l
    have hH2' : H_2'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      ⟨⟨⟨⟨hadj.1, fun hint => hlnK hint.2.1⟩, hnotX 0, hnotX l.succ⟩, hnotU 0, hnotU l.succ⟩, hadj.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
      hH2', c ⟨i, 0⟩, hc0K, Sym2.mem_mk_left ..⟩
  have hL_le_bdry : L_out.card ≤ E_bdry.card :=
    Finset.card_le_card_of_injOn _ (fun l hl => Finset.mem_coe.mpr (hL_maps l (Finset.mem_coe.mp hl))) hL_inj
  have hV_sdiff : (starV \ K_star).card ≤ L_out.card := by
    have hsub : starV \ K_star ⊆ L_out.image (fun l => c ⟨i, l.succ⟩) := by
      intro w hw; rcases Finset.mem_sdiff.mp hw with ⟨hwV, hwnK⟩
      rcases Finset.mem_image.mp hwV with ⟨k, _, rfl⟩
      revert hwnK; refine Fin.cases (fun hwnK => absurd hc0K hwnK) (fun l hwnK => ?_) k
      exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnK⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hsplit := Finset.card_sdiff_add_card_inter starV K_star
  have htot_v : b[i] + 1 ≤ (starV ∩ K_star).card + E_bdry.card := by omega
  by_cases hbi3 : 3 ≤ b[i]
  · have hsum_le : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤ b[i] - 2 := by
      calc (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0)
          ≤ ∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] then 1 else 0 :=
            Finset.sum_le_sum (fun h _ => by split_ifs <;> omega)
        _ = ((Finset.Icc 3 D).filter (fun h => h ≤ b[i])).card := by rw [← Finset.sum_filter]; simp
        _ ≤ (Finset.Icc 3 b[i]).card := Finset.card_le_card (fun h hh =>
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩)
        _ = b[i] - 2 := by rw [Nat.card_Icc]; omega
    rw [if_pos ⟨hbi3, hdisjU⟩]; omega
  · have hz1 : (if 3 ≤ b[i] ∧ Disjoint starV (Us 3) then (1 : ℕ) else 0) = 0 := if_neg (fun h => hbi3 h.1)
    have hz2 : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) = 0 :=
      Finset.sum_eq_zero (fun h hh => if_neg (fun h' => by have := (Finset.mem_Icc.mp hh).1; omega))
    rw [hz1, hz2]; omega

private lemma blue_bx_Hout_per_star {N D : ℕ} (hD : 4 ≤ D)
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {b : List ℕ} (hb : IsValidSeq b)
    (c : (starForestL b).Copy (G \ R))
    (i : Fin b.length)
    (hdisjX : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) X) :
    let H_2' := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3) \ R
    let H_out' := deleteVertsEdges H_2' K_star
    let starV := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
    let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
    let E_bdry := ((Finset.univ : Finset (Fin b[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H_2'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
    (if Disjoint starV (Us 3) then 2 else 0) +
      (if 3 ≤ b[i] ∧ Disjoint starV (Us 3) then 1 else 0) +
      (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
    (starV ∩ K_star).card + E_bdry.card +
      (if Disjoint starV (Us 3) ∧ ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) then 2 else 0) := by
  intro H_2' H_out' starV Us' E_bdry
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U := Us 3
  have hUs'3 : Us' 3 = U := if_pos (by omega)
  have hstar_adj : ∀ l : Fin b[i], (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun l =>
    c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
  have hnotX : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ X := fun k =>
    Finset.disjoint_left.mp hdisjX (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hpos_bi : 1 ≤ b[i] := isValidSeq_pos hb i
  have hUs'_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N, (deleteVertsEdges H (Us' h)).degree w ≤ h - 1 :=
    fun h hh w => hUs_deg h hh w
  have hnotK_hits : c ⟨i, 0⟩ ∉ K_star → ∀ h ∈ Finset.Icc 3 D, h ≤ b[i] → ¬ Disjoint starV (Us' h) := by
    intro hc0 h hh hbi hdisjU
    have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
        (deleteVertsEdges H (Us' h)).neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      have hadj := hstar_adj l
      have h0U : c ⟨i, 0⟩ ∉ Us' h :=
        Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      have hlU : c ⟨i, l.succ⟩ ∉ Us' h :=
        Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)
      exact (mem_neighborFinset ..).mpr ⟨⟨⟨hadj.1, fun hint => hc0 hint.1⟩, hnotX 0, hnotX l.succ⟩, h0U, hlU⟩
    have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        (deleteVertsEdges H (Us' h)).card_neighborFinset_eq_degree] at hc
    have := hUs'_deg h hh (c ⟨i, 0⟩); omega
  by_cases hc0K : c ⟨i, 0⟩ ∈ K_star
  · by_cases hdisjU : Disjoint starV U
    · rw [if_pos hdisjU]
      have hle : 2 + (if 3 ≤ b[i] ∧ Disjoint starV U then 1 else 0) +
          (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
          (starV ∩ K_star).card + E_bdry.card :=
        blue_bx_Hout_per_star_inK_disjU hb c i hdisjX hdisjU hc0K
      exact le_trans hle (Nat.le_add_right ..)
    · rw [if_neg hdisjU, if_neg (fun h => hdisjU h.2), zero_add, zero_add]
      have hle : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
          (starV ∩ K_star).card :=
        blue_bx_Hout_per_star_inK_hitU hUs_deg c i hdisjX hc0K
      exact le_trans hle (le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  · have hz1 : (if 3 ≤ b[i] ∧ Disjoint starV U then (1 : ℕ) else 0) = 0 :=
      if_neg (fun ⟨h3, hdu⟩ => hnotK_hits hc0K 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h3 (hUs'3 ▸ hdu))
    have hz2 : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) = 0 :=
      Finset.sum_eq_zero (fun h hh => if_neg (fun ⟨hbi, hdu⟩ => hnotK_hits hc0K h hh hbi hdu))
    rw [hz1, hz2, add_zero, add_zero]
    by_cases hdisjU : Disjoint starV U
    · rw [if_pos hdisjU]
      by_cases hexOut : ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)
      · rw [if_pos ⟨hdisjU, hexOut⟩]; exact Nat.le_add_left ..
      · rw [if_neg (fun h => hexOut h.2), add_zero]
        have hnotU : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ U := fun k =>
          Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        let l0 : Fin b[i] := ⟨0, hpos_bi⟩
        have hadj := hstar_adj l0
        have hH2' : H_2'.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩) :=
          ⟨⟨⟨⟨hadj.1, fun hint => hc0K hint.1⟩, hnotX 0, hnotX l0.succ⟩, hnotU 0, hnotU l0.succ⟩, hadj.2⟩
        have hl0K : c ⟨i, l0.succ⟩ ∈ K_star := by
          by_contra hlnK; exact hexOut ⟨l0, ⟨hH2', hc0K, hlnK⟩⟩
        have h1 : 1 ≤ (starV ∩ K_star).card := Finset.card_pos.mpr
          ⟨c ⟨i, l0.succ⟩, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hl0K⟩⟩
        have h2 : 1 ≤ E_bdry.card := Finset.card_pos.mpr ⟨s(c ⟨i, 0⟩, c ⟨i, l0.succ⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l0, Finset.mem_univ _, rfl⟩,
            hH2', c ⟨i, l0.succ⟩, hl0K, Sym2.mem_mk_right ..⟩⟩
        omega
    · rw [if_neg hdisjU]; exact Nat.zero_le _

/-- **Sharp `H_out + b_2` Blue `b_x` Bound**:
Refines `blue_bx_zero_b_matching_bound` by separating boundary edges `b_2'` of `H_2 \ R` touching `K*`
(which add `+1` each, NOT `+2`) from outside edges `H_out \ R` (which add `2 * ν(H_out \ R)`). -/
theorem blue_bx_Hout_bound {N D : ℕ} (hD : 4 ≤ D)
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {b : List ℕ} (hb : IsValidSeq b)
    (c : (starForestL b).Copy (G \ R)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    2 * (b.length - X.card - (Us 3).card) +
      (countGe b 3 - X.card - (Us 3).card) +
      (∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (if h ≤ D - 1 then (Us h).card else 0))) ≤
      K_star.card + bdryEdgeCount (H_2 \ R) K_star +
        2 * matchingNum (deleteVertsEdges (H_2 \ R) K_star) := by
  intro H_2
  set U := Us 3
  set H_2' := H_2 \ R
  set H_out' := deleteVertsEdges H_2' K_star
  let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
  let starV : Fin b.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin b.length, i ≠ j → Disjoint (starV i) (starV j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro w hwi hwj
    rcases Finset.mem_image.mp hwi with ⟨li, _, rfl⟩
    rcases Finset.mem_image.mp hwj with ⟨lj, _, hEq⟩
    exact hij (Sigma.ext_iff.mp (c.injective hEq.symm)).1
  let I_X := (Finset.univ : Finset (Fin b.length)).filter (fun i => ¬ Disjoint (starV i) X)
  let I_notX := (Finset.univ : Finset (Fin b.length)) \ I_X
  have hIX_le : I_X.card ≤ X.card := by
    have hex : ∀ i ∈ I_X, ∃ w ∈ X, w ∈ starV i := fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨w, hw2, hw1⟩
    choose f hfX hfS using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_X then f i h else c ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfX i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
  have hInotX_ge : b.length - X.card ≤ I_notX.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_X)
    change I_notX.card + I_X.card = (Finset.univ : Finset (Fin b.length)).card at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
  let I_U := I_notX.filter (fun i => ¬ Disjoint (starV i) U)
  have hIU_le : I_U.card ≤ U.card := by
    have hex : ∀ i ∈ I_U, ∃ w ∈ U, w ∈ starV i := fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨w, hw2, hw1⟩
    choose f hfU hfS using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_U then f i h else c ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfU i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
  let E_bdry : Fin b.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin b[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H_2'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
  let I_out : Finset (Fin b.length) := I_notX.filter
    (fun i => i ∉ I_U ∧ ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hper : ∀ i ∈ I_notX,
      (if i ∉ I_U then 2 else 0) + (if 3 ≤ b[i] ∧ Disjoint (starV i) U then 1 else 0) +
        (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0) ≤
      (starV i ∩ K_star).card + (E_bdry i).card + (if i ∈ I_out then 2 else 0) := by
    intro i hi
    have hdisjX : Disjoint (starV i) X := by
      by_contra hnd; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
    have hpt := blue_bx_Hout_per_star hD hUs_deg hb c i hdisjX
    have hiffU : i ∉ I_U ↔ Disjoint (starV i) U := by
      simp only [I_U, Finset.mem_filter, not_and, not_not]; exact ⟨fun h => h hi, fun h _ => h⟩
    have hiffO : i ∈ I_out ↔ Disjoint (starV i) U ∧ ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      simp only [I_out, Finset.mem_filter, hiffU]; exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
    simpa only [hiffU, hiffO] using hpt
  -- Sum `hper` over `i ∈ I_notX`:
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hS_notU : ∑ i ∈ I_notX, (if i ∉ I_U then (2 : ℕ) else 0) = 2 * (I_notX \ I_U).card := by
    rw [← Finset.sum_filter, show I_notX.filter (fun i => i ∉ I_U) = I_notX \ I_U by
      ext i; simp only [Finset.mem_filter, Finset.mem_sdiff], Finset.sum_const, smul_eq_mul, mul_comm]
  have hnotU_ge : b.length - X.card - U.card ≤ (I_notX \ I_U).card := by
    have h1 := Finset.le_card_sdiff I_U I_notX; omega
  have hS_K : ∑ i ∈ I_notX, (starV i ∩ K_star).card ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hS_bdry : ∑ i ∈ I_notX, (E_bdry i).card ≤ bdryEdgeCount H_2' K_star := by
    have hdisjE : (I_notX : Set (Fin b.length)).PairwiseDisjoint E_bdry := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro e hei hej
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hei).1 with ⟨li, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hej).1 with ⟨lj, _, hEq⟩
      have hm1 : c ⟨i, 0⟩ ∈ starV i := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      have hm2 : c ⟨i, 0⟩ ∈ starV j := by
        rcases Sym2.eq_iff.mp hEq.symm with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨lj.succ, Finset.mem_univ _, rfl⟩
      exact Finset.disjoint_left.mp (hSV_disj i j hij) hm1 hm2
    rw [← Finset.card_biUnion hdisjE]
    unfold bdryEdgeCount
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ e he => by
      have h2 := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨by convert H_2'.mem_edgeFinset.mpr h2.1, h2.2⟩)
  have hS_out : ∑ i ∈ I_notX, (if i ∈ I_out then 2 else 0) = 2 * I_out.card := by
    rw [← Finset.sum_filter, show I_notX.filter (fun i => i ∈ I_out) = I_out by
      ext i; simp only [Finset.mem_filter, I_out]; tauto, Finset.sum_const, smul_eq_mul, mul_comm]
  have hIout_le : I_out.card ≤ matchingNum H_out' := by
    choose l_out hl_out using fun (i : Fin b.length) (hi : i ∈ I_out) => (Finset.mem_filter.mp hi).2.2
    let M : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet
      ((I_out.attach.image (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_out p.1 p.2).succ⟩)) : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))
    have hMle : M ≤ H_out' := by
      intro x y ⟨hmem, _⟩
      rcases Finset.mem_image.mp hmem with ⟨⟨i, hi⟩, _, hEq⟩
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl_out i hi
      · exact (hl_out i hi).symm
    have hMdeg : ∀ v, M.degree v ≤ 1 := fun v => by
      rw [← M.card_neighborFinset_eq_degree]
      refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
      have h1 := (mem_neighborFinset ..).mp hw₁; have h2 := (mem_neighborFinset ..).mp hw₂
      rcases Finset.mem_image.mp h1.1 with ⟨⟨i₁, hi₁⟩, _, hEq₁⟩
      rcases Finset.mem_image.mp h2.1 with ⟨⟨i₂, hi₂⟩, _, hEq₂⟩
      have hvi₁ : v ∈ starV i₁ := by
        rcases Sym2.eq_iff.mp hEq₁ with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(l_out i₁ hi₁).succ, Finset.mem_univ _, rfl⟩
      have hvi₂ : v ∈ starV i₂ := by
        rcases Sym2.eq_iff.mp hEq₂ with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(l_out i₂ hi₂).succ, Finset.mem_univ _, rfl⟩
      have hi12 : i₁ = i₂ := by
        by_contra hne; exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) hvi₁ hvi₂
      subst hi12
      have hEq12 := hEq₁.symm.trans hEq₂
      rcases Sym2.eq_iff.mp hEq12 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (H_out'.ne_of_adj (hMle h2))
    have hinj : Set.InjOn (fun p : { i // i ∈ I_out } => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_out p.1 p.2).succ⟩))
        (I_out.attach : Set { i // i ∈ I_out }) := by
      intro p₁ _ p₂ _ hEq
      have hm1 : c ⟨p₁.1, 0⟩ ∈ starV p₁.1 := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      have hm2 : c ⟨p₁.1, 0⟩ ∈ starV p₂.1 := by
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨(l_out p₂.1 p₂.2).succ, Finset.mem_univ _, rfl⟩
      have h12 : p₁.1 = p₂.1 := by
        by_contra hne; exact Finset.disjoint_left.mp (hSV_disj p₁.1 p₂.1 hne) hm1 hm2
      exact Subtype.ext h12
    have hMcard : I_out.card ≤ M.edgeSet.ncard := by
      have hsub : I_out.attach.image (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_out p.1 p.2).succ⟩)) ⊆ M.edgeFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨⟨i, hi⟩, _, rfl⟩
        exact mem_edgeFinset.mpr ⟨Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩,
          H_out'.ne_of_adj (hl_out i hi)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach] at hc
      have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hle := le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun w => by convert hMdeg w, rfl⟩
    omega
  have hge_layer : ∀ h : ℕ, ∀ W : Finset (Fin N),
      countGe b h - X.card - W.card ≤
        ∑ i ∈ I_notX, if h ≤ b[i] ∧ Disjoint (starV i) W then 1 else 0 := by
    intro h W
    let I_h := (Finset.univ : Finset (Fin b.length)).filter (fun i => h ≤ b[i])
    let I_W := (Finset.univ : Finset (Fin b.length)).filter (fun i => ¬ Disjoint (starV i) W)
    have hIh_card : I_h.card = countGe b h := (countGe_eq_card_fin b h).symm
    have hIW_le : I_W.card ≤ W.card := by
      have hex : ∀ i ∈ I_W, ∃ w ∈ W, w ∈ starV i := fun i hi => by
        obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
        exact ⟨w, hw2, hw1⟩
      choose f hfW hfS using hex
      refine Finset.card_le_card_of_injOn (fun i => if hi : i ∈ I_W then f i hi else c ⟨i, 0⟩)
        (fun i hi => by
          have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
          exact Finset.mem_coe.mpr (hfW i hi')) ?_
      intro i₁ hi₁ i₂ hi₂ hEq
      have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
      dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
      by_contra hne
      exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
    have hsub : I_h \ (I_X ∪ I_W) ⊆ I_notX.filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) W) := by
      intro i hi; rcases Finset.mem_sdiff.mp hi with ⟨hih, hnot⟩
      rw [Finset.mem_union, not_or] at hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot.1⟩,
        (Finset.mem_filter.mp hih).2, ?_⟩
      by_contra hnd; exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
    have hc := Finset.card_le_card hsub
    have hsum_eq : (∑ i ∈ I_notX, if h ≤ b[i] ∧ Disjoint (starV i) W then 1 else 0) =
        (I_notX.filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) W)).card := by
      rw [← Finset.sum_filter]; simp
    have hsdiff := Finset.le_card_sdiff (I_X ∪ I_W) I_h
    have hun := Finset.card_union_le I_X I_W
    rw [hsum_eq]; omega
  have hS_3 := hge_layer 3 U
  have hS_icc : ∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (Us' h).card) ≤
      ∑ i ∈ I_notX, ∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun h _ => hge_layer h (Us' h))
  have hS_icc' : ∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (if h ≤ D - 1 then (Us h).card else 0)) =
      ∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (Us' h).card) :=
    Finset.sum_congr rfl (fun h _ => by simp only [Us']; split_ifs <;> simp)
  rw [hS_notU, hS_out] at hsum
  omega

private lemma countGe_sum_le_of_residual_degree {N D k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2)
    {R H_R : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hRsub : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    (hdeg : ∀ v : Fin N, H_R.degree v ≤ k)
    {a : List ℕ} (c : (starForestL a).Copy R) :
    (3 - k) * countGe a (k + 1) + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ K_star.card := by
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro w hwi hwj
    rcases Finset.mem_image.mp hwi with ⟨li, _, rfl⟩
    rcases Finset.mem_image.mp hwj with ⟨lj, _, hEq⟩
    exact hij (Sigma.ext_iff.mp (c.injective hEq.symm)).1
  have hper : ∀ i : Fin a.length,
      (if k + 1 ≤ a[i] then 3 - k else 0) + (∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) ≤
        (starV i ∩ K_star).card := by
    intro i
    by_cases h3 : k + 1 ≤ a[i]
    · have hc0K : c ⟨i, 0⟩ ∈ K_star := by
        by_contra hnot
        have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          exact (mem_neighborFinset ..).mpr ((hRsub _ _ hadj).resolve_left (fun h => hnot h.1))
        have hinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            H_R.card_neighborFinset_eq_degree] at hc
        have := hdeg (c ⟨i, 0⟩); omega
      let L_out := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
      have hLout_le : L_out.card ≤ k := by
        have hsub : L_out.image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          exact (mem_neighborFinset ..).mpr ((hRsub _ _ hadj).resolve_left (fun h => (Finset.mem_filter.mp hl).2 h.2))
        have hinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, H_R.card_neighborFinset_eq_degree] at hc
        exact le_trans hc (hdeg (c ⟨i, 0⟩))
      have hSV_card : (starV i).card = a[i] + 1 := by
        have hinj : Function.Injective (fun l : Fin (a[i] + 1) => c ⟨i, l⟩) := fun l₁ l₂ h =>
          eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
        dsimp only [starV]
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsdiff : (starV i \ K_star).card ≤ L_out.card := by
        have hsub : starV i \ K_star ⊆ L_out.image (fun l => c ⟨i, l.succ⟩) := by
          intro w hw; rcases Finset.mem_sdiff.mp hw with ⟨hwV, hwnK⟩
          rcases Finset.mem_image.mp hwV with ⟨k, _, rfl⟩
          revert hwnK; refine Fin.cases (fun hwnK => absurd hc0K hwnK) (fun l hwnK => ?_) k
          exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnK⟩, rfl⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hpart := Finset.card_sdiff_add_card_inter (starV i) K_star
      have hsum_le : (∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) ≤ a[i] - 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hsub : (Finset.Icc 3 D).filter (fun h => h ≤ a[i]) ⊆ Finset.Icc 3 a[i] := fun h hh =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      rw [if_pos h3]; omega
    · have hz : (∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun h hh => if_neg (fun h' => by have := (Finset.mem_Icc.mp hh).1; omega))
      rw [if_neg h3, hz]; omega
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper i)
  rw [Finset.sum_add_distrib] at hsum
  have h1 : (∑ i : Fin a.length, if k + 1 ≤ a[i] then 3 - k else 0) =
      (3 - k) * countGe a (k + 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    exact (countGe_eq_card_fin a (k + 1)).symm
  have h2 : (∑ i : Fin a.length, ∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) =
      ∑ h ∈ Finset.Icc 3 D, countGe a h := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun h _ => by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact (countGe_eq_card_fin a h).symm)
  have hK : ∑ i : Fin a.length, (starV i ∩ K_star).card ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  omega

lemma a_top_deg2_c3_add_sum_le {N D : ℕ}
    {R H_R : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hRsub : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    (hdeg : ∀ v : Fin N, H_R.degree v ≤ 2)
    {a : List ℕ} (c : (starForestL a).Copy R) :
    countGe a 3 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ K_star.card := by
  simpa only [Nat.reduceSub, Nat.reduceAdd, one_mul] using
    countGe_sum_le_of_residual_degree (k := 2) (D := D) (by decide) le_rfl hRsub hdeg c

lemma a_top_deg1_two_c2_add_sum_le {N D : ℕ}
    {R H_R : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hRsub : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    (hdeg : ∀ v : Fin N, H_R.degree v ≤ 1)
    {a : List ℕ} (c : (starForestL a).Copy R) :
    2 * countGe a 2 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ K_star.card := by
  simpa only [Nat.reduceSub, Nat.reduceAdd] using
    countGe_sum_le_of_residual_degree (k := 1) (D := D) le_rfl (by decide) hRsub hdeg c

/-- **`a_top` Dichotomy when `|U| ≤ t' - 1` (`t' = b.length - X.card`)**:
Produces either the `full` branch (greedy deg-2 peel of `H_2` exhausts all `t' - 1 - |U|` vertices)
or the `match` branch (hits `Δ(H_mid) ≤ 1` and finishes with `smart_u1_matching_bound_allKs`). -/
theorem leaf2_c2_inT_a_top_dichotomy {N D : ℕ}
    {G : SimpleGraph (Fin N)} {K_star X U : Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hUdeg : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hnu_ab : matchingNum G ≤ a.length + b.length - 2)
    (hs_gt : K_star.card / 2 + X.card < a.length)
    (hr_lt : X.card < b.length)
    (hU_le : U.card ≤ b.length - X.card - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    let w_star := K_star.card / 2
    let t' := b.length - X.card
    (excessSum a + a.length + 2 * (t' - 1) ≤ 2 * w_star + 2 * U.card + H_2.edgeSet.ncard ∧
      excessSum a + 2 * a.length + 4 * (t' - 1) ≤ 2 * w_star + 1 + 4 * U.card + 2 * H_2.edgeSet.ncard ∧
      2 * (t' - 1) ≤ 2 * U.card + H_2.edgeSet.ncard ∧
      matchingNum H_2 + (t' - 1) ≤ U.card + H_2.edgeSet.ncard ∧
      countGe a 3 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ 2 * w_star + 1) ∨
    (excessSum a + a.length + (t' - 1) ≤ w_star + X.card + 2 * U.card + H_2.edgeSet.ncard ∧
      tauK H_2 1 + (t' - 1) ≤ U.card + H_2.edgeSet.ncard ∧
      2 * countGe a 2 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ 2 * w_star + 1) := by
  intro H_2 w_star t'
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hKcard : K_star.card = 2 * w_star + 1 := by
    have hodd := hK.hodd; rcases hodd with ⟨k, hk⟩; omega
  have hred_of : ∀ (W_B : Finset (Fin N)), W_B.card ≤ t' - 1 →
      ∃ (R : SimpleGraph (Fin N)),
        (∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H W_B).Adj x y) ∧
        Nonempty ((starForestL a).Copy R) := by
    intro W_B hWc
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H W_B).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with hred | hblue
    · exact ⟨R, fun _ _ h => h.2, hred⟩
    · obtain ⟨cB⟩ := hblue; exfalso
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
          x ∈ X ∨ y ∈ X ∨ x ∈ W_B ∨ y ∈ W_B ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        by_contra hno; push Not at hno
        rcases hno with ⟨_, hxX, hyX, hxW, hyW, _⟩
        by_cases hKxy : x ∈ K_star ∧ y ∈ K_star
        · exact hnotR ⟨hGxy, Or.inl hKxy⟩
        · exact hnotR ⟨hGxy, Or.inr ⟨⟨⟨hGxy, fun h => hKxy ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxW, hyW⟩⟩
      have hle := blue_starForest_le_starCover hb hB_cov cB
      simp only [Finset.sum_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty] at hle
      omega
  have hdel_union : ∀ (G0 : SimpleGraph (Fin N)) (S1 S2 : Finset (Fin N)),
      deleteVertsEdges G0 (S1 ∪ S2) = deleteVertsEdges (deleteVertsEdges G0 S1) S2 := by
    intro G0 S1 S2; ext x y
    simp only [deleteVertsEdges, Finset.mem_union, not_or]; tauto
  obtain ⟨U_2, hU2_le, _, hU2_e, hU2_end⟩ := greedy_peel_deg_ge H_2 (d_min := 2) (by omega) ((t' - 1) - U.card)
  set H_mid := deleteVertsEdges H_2 U_2
  have hU2_tot : (U ∪ U_2).card ≤ t' - 1 := le_trans (Finset.card_union_le ..) (by omega)
  have hHmid_eq : deleteVertsEdges H (U ∪ U_2) = H_mid := hdel_union H U U_2
  rcases hU2_end with hfull | hdeg1
  · left
    obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of (U ∪ U_2) hU2_tot
    have h1 := (red_Kstar_HR_edge_bounds (Ks₁ := ∅) (K_star := K_star)
      (H_R := deleteVertsEdges H (U ∪ U_2))
      (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).1
    simp only [Finset.sum_empty, List.drop_zero, hHmid_eq] at h1
    have h1ex := (red_Kstar_HR_extra_bounds (Ks₁ := ∅) (K_star := K_star)
      (H_R := deleteVertsEdges H (U ∪ U_2))
      (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).1
    simp only [Finset.sum_empty, List.drop_zero, hHmid_eq] at h1ex
    have hnu_split : matchingNum H_2 ≤ U_2.card + H_mid.edgeSet.ncard :=
      matchingNum_le_card_add_residual_edges H_2 U_2
    have hc3 := a_top_deg2_c3_add_sum_le (D := D) (R := R) (H_R := H_mid)
      (fun x y h => by rw [← hHmid_eq]; exact hRsub x y h)
      (fun v => le_trans (degree_le_of_le (deleteVertsEdges_le H_2 U_2)) (hUdeg v)) c
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · right
    set k₁ := (t' - 1) - U.card - U_2.card
    have hHmid_le_G : H_mid ≤ G := fun _ _ h => h.1.1.1.1
    have htau_le : tauK H_2 1 ≤ U_2.card :=
      Nat.sInf_le ⟨U_2, rfl, (hasABColoring_zero_iff _ 1).mpr hdeg1⟩
    by_cases hk₁_gt : H_mid.edgeSet.ncard < k₁
    · exfalso
      let R_K : SimpleGraph (Fin N) := inducedOn G K_star
      rcases hArr R_K (fun _ _ h => h.2.2) with hred | hblue
      · obtain ⟨c⟩ := hred
        have h1 := (red_Kstar_HR_extra_bounds (Ks₁ := ∅) (K_star := K_star)
          (H_R := (⊥ : SimpleGraph (Fin N)))
          (fun _ _ (h : R_K.Adj _ _) => Or.inr (Or.inl ⟨h.1, h.2.1⟩)) ha c).1
        simp only [Finset.sum_empty, List.drop_zero, SimpleGraph.edgeSet_bot, Set.ncard_empty, mul_zero, add_zero] at h1
        omega
      · obtain ⟨cB⟩ := hblue
        have hB_cov : ∀ x y, (G \ R_K).Adj x y →
            (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
            x ∈ X ∨ y ∈ X ∨ x ∈ U ∪ U_2 ∨ y ∈ U ∪ U_2 ∨ H_mid.Adj x y := by
          intro x y ⟨hGxy, hnotRK⟩
          by_contra hno; push Not at hno
          rcases hno with ⟨_, hxX, hyX, hxU, hyU, hnotM⟩
          have hKxy : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun ⟨hx, hy⟩ => hnotRK ⟨hx, hy, hGxy⟩
          exact hnotM ⟨⟨⟨⟨hGxy, fun h => hKxy ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩,
            fun h => hxU (Finset.mem_union_left _ h), fun h => hyU (Finset.mem_union_left _ h)⟩,
            fun h => hxU (Finset.mem_union_right _ h), fun h => hyU (Finset.mem_union_right _ h)⟩
        have hle := blue_starForest_le_starCover hb hB_cov cB
        simp only [Finset.sum_empty] at hle
        have hcU := Finset.card_union_le U U_2
        omega
    · push Not at hk₁_gt
      obtain ⟨U₁, hU₁_card, hHR_sum, hsmart⟩ := smart_u1_matching_bound_allKs hHmid_le_G hdeg1
        (Ks := [K_star]) (List.nodup_singleton K_star) (List.pairwise_singleton ..)
        (fun K hK => by rw [List.mem_singleton.mp hK]; exact hnuK) hk₁_gt
      set H_R := deleteVertsEdges H_mid U₁
      have hVall : ([K_star] : List (Finset (Fin N))).toFinset.biUnion id = K_star := by simp
      rw [hVall] at hsmart
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsmart
      have hHR_eq : deleteVertsEdges H (U ∪ U_2 ∪ U₁) = H_R := by rw [hdel_union, hdel_union]
      have hUc : (U ∪ U_2 ∪ U₁).card ≤ t' - 1 :=
        le_trans (Finset.card_union_le ..) (le_trans (Nat.add_le_add_right (Finset.card_union_le ..) _) (by omega))
      obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of (U ∪ U_2 ∪ U₁) hUc
      have hHR_deg1 : ∀ v, H_R.degree v ≤ 1 := fun v =>
        le_trans (degree_le_of_le (deleteVertsEdges_le H_mid U₁)) (hdeg1 v)
      have h2 := (red_Kstar_HR_edge_bounds (Ks₁ := ∅) (K_star := K_star)
        (H_R := deleteVertsEdges H (U ∪ U_2 ∪ U₁))
        (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).2
        (fun v => by rw [hHR_eq]; exact hHR_deg1 v)
      simp only [Finset.sum_empty, List.drop_zero, hHR_eq] at h2
      have hbdry_le : bdryEdgeCount H_R K_star ≤ H_R.edgeSet.ncard := by
        unfold bdryEdgeCount
        rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
        exact Finset.card_le_card (Finset.filter_subset ..)
      have h2' : excessSum a + 2 * a.length + bdryEdgeCount H_R K_star ≤ 2 * w_star + 1 + 2 * H_R.edgeSet.ncard := by
        omega
      have hc2 := a_top_deg1_two_c2_add_sum_le (D := D) (R := R) (H_R := H_R)
        (fun x y h => by rw [← hHR_eq]; exact hRsub x y h) hHR_deg1 c
      have hmain_eq : excessSum a + a.length + (t' - 1) ≤ w_star + X.card + 2 * U.card + H_2.edgeSet.ncard := by
        rcases hsmart with hmatch | hbdry_eq
        · have hmatch' : w_star + k₁ + H_R.edgeSet.ncard ≤ a.length + (b.length - 1) - 1 + bdryEdgeCount H_R K_star := by
            have : a.length + b.length - 2 = a.length + (b.length - 1) - 1 := by omega
            have hsub : w_star + k₁ + H_R.edgeSet.ncard - bdryEdgeCount H_R K_star ≤ matchingNum G := hmatch
            omega
          omega
        · omega
      exact ⟨hmain_eq, by omega, by omega⟩

end Erdos561
