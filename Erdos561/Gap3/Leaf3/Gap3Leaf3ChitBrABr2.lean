module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitBrAGraph
public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitNo2TMixedClose

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma brA_ks_er_ebudget_ge_two_W_sub_one {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) :
    2 * W - 1 ≤ ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum := by
  have hperm : Ks.Perm (K_max :: Ks.erase K_max) := List.perm_cons_erase hKm
  have hsum := (hperm.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hsum
  set e_er := ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum
  set e_max := (D - bdryDef G D K_max) / 2
  have hemax : 2 * e_max ≤ D := by dsimp only [e_max]; omega
  by_cases hD5 : D = 5
  · subst hD5
    omega
  · have hD6 : 6 ≤ D := by omega
    have h6Wm1 : 6 * (W - 1) ≤ D * (W - 1) := Nat.mul_le_mul_right (W - 1) hD6
    have hDW_split : D * W = D * (W - 1) + D := by
      zify [show 1 ≤ W by omega]; ring
    omega

lemma brA_ks_er_close {N D : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hFne : (shiftFam n m d S 0).Nonempty)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    {K_max K₂ : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hK₂_mem : K₂ ∈ Ks.erase K_max)
    {W : ℕ}
    (hLF_sum : targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + W)
    (hsum_lt : ∑ h ∈ (Finset.Icc 1 D).filter
        (fun h => layerW (shiftFam n m d S 0) h <
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card),
        (layerW (shiftFam n m d S 0) h -
          (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
            layerW (shiftFam n m (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h)) + W ≤
      ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set Ks_er := Ks.erase K_max
  set Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
  set e_er := (Ks_er.map (fun K => (D - bdryDef G D K) / 2)).sum
  have hnd_er : Ks_er.Nodup := hnd.erase K_max
  have hdisj_er : Ks_er.Pairwise Disjoint := hdisj.erase K_max
  have hK₂_Ks : K₂ ∈ Ks := List.mem_of_mem_erase hK₂_mem
  have hK₂_w : 1 ≤ (K₂.card - 1) / 2 := by
    have h1 := oddDegDComp_two_mul_w_ge_D (hcomp K₂ hK₂_Ks)
    have h2 := oddDegDComp_card_eq (hcomp K₂ hK₂_Ks)
    omega
  have hK₂_le_wer : (K₂.card - 1) / 2 ≤ (Ks_er.map (fun K => (K.card - 1) / 2)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨K₂, hK₂_mem, rfl⟩)
  have hΔer_pos : 1 ≤ Δ_er := by dsimp only [Δ_er]; omega
  refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd_er hdisj_er
    (fun K hK => List.mem_of_mem_erase hK) hcomp he_X hΔer_pos ?_
  change targetLFam F ≤ D * Δ_er + e_er + targetLFam F_er
  have hFer_sum : ∑ h ∈ Finset.Icc 1 D, layerW F_er h ≤ targetLFam F_er :=
    sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ_er) _ 0) D
  set J_lt := (Finset.Icc 1 D).filter (fun h => layerW F h < Δ)
  have hper : ∀ h ∈ Finset.Icc 1 D,
      layerW F h ≤ Δ_er + layerW F_er h +
        (if h ∈ J_lt then layerW F h - (Δ_er + layerW F_er h) else 0) := by
    intro h hh
    by_cases hlt : layerW F h < Δ
    · have hhJ : h ∈ J_lt := Finset.mem_filter.mpr ⟨hh, hlt⟩
      rw [if_pos hhJ]; omega
    · have hhJ : h ∉ J_lt := fun hmem => hlt (Finset.mem_filter.mp hmem).2
      rw [if_neg hhJ, add_zero]
      exact chit_ge_delta_drop_er hn hm hS hFne hnd hcomp hKm hKmax (Finset.mem_Icc.mp hh).1 (not_lt.mp hlt)
  have hsum_per := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show D + 1 - 1 = D by omega, smul_eq_mul, ← Finset.sum_filter] at hsum_per
  have hfilt : (Finset.Icc 1 D).filter (fun h => h ∈ J_lt) = J_lt := by
    ext h; simp only [Finset.mem_filter, J_lt]; tauto
  rw [hfilt] at hsum_per
  linarith only [hLF_sum, hFer_sum, hsum_per, hsum_lt]

lemma brA_Jlt_not_close_er_lb {N D : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (_hn : IsValidSeq n) (_hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (_hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (_hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hs_gt : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 < a_top.length)
    (hW2r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (h2_gt_Δ : (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) 2)
    {W : ℕ} (hW2 : 2 ≤ W)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hnot_close_er : ¬ (∑ h ∈ (Finset.Icc 1 D).filter
        (fun h => layerW (shiftFam n m d S 0) h <
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card),
        (layerW (shiftFam n m d S 0) h -
          (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
            layerW (shiftFam n m (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h)) + W ≤
      ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum)) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    let e_er := (Ks_er.map (fun K => (D - bdryDef G D K) / 2)).sum
    let J_lt := (Finset.Icc 1 D).filter (fun h => layerW F h < Δ)
    2 * W - 1 ≤ e_er ∧
    J_lt ⊆ Finset.Icc 3 D ∧
    e_er + 1 ≤ (∑ h ∈ J_lt, (layerW F h - (Δ_er + layerW F_er h))) + W ∧
    ∃ h₁ ∈ J_lt, Δ_er + layerW F_er h₁ < layerW F h₁ := by
  intro F Δ Ks_er Δ_er F_er e_er J_lt
  have heer : 2 * W - 1 ≤ e_er :=
    brA_ks_er_ebudget_ge_two_W_sub_one hD hW2 hKm hWtop_2e
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    rw [List.sum_toFinset _ hnd, hw_eq]
  have herase := Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
  have hpart := Finset.sum_sdiff hKs₁_sub (f := fun K : Finset (Fin N) => K.card / 2)
  have h1_gt_Δ : Δ < layerW F 1 := by rw [hW1_eq]; dsimp only [Δ]; omega
  have hJlt_sub : J_lt ⊆ Finset.Icc 3 D := fun h hh => by
    rcases Finset.mem_filter.mp hh with ⟨hhI, hhlt⟩
    have hhI' := Finset.mem_Icc.mp hhI
    have hne1 : h ≠ 1 := by intro rfl; omega
    have hne2 : h ≠ 2 := by intro rfl; dsimp only [F, Δ] at hhlt; omega
    exact Finset.mem_Icc.mpr ⟨by omega, hhI'.2⟩
  have hgt_er : e_er + 1 ≤ (∑ h ∈ J_lt, (layerW F h - (Δ_er + layerW F_er h))) + W := by
    change ¬ ((∑ h ∈ J_lt, (layerW F h - (Δ_er + layerW F_er h))) + W ≤ e_er) at hnot_close_er; omega
  refine ⟨heer, hJlt_sub, hgt_er, ?_⟩
  by_contra hall; push Not at hall
  have hz : ∑ h ∈ J_lt, (layerW F h - (Δ_er + layerW F_er h)) = 0 :=
    Finset.sum_eq_zero fun h hh => Nat.sub_eq_zero_of_le (hall h hh)
  omega

lemma brA_fractional_Kmax_split {N D v : ℕ} (hv : 2 ≤ v) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    {X U_v : Finset (Fin N)}
    (hdeg_v : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v).degree w ≤ v - 1)
    {a b : List ℕ} (ha : IsValidSeq a) (_hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hcb_pos : 1 ≤ countGe b v) (hcb_le : countGe b v ≤ K_max.card) :
    a.length ≤ ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + U_v.card -
      (countGe b v - 1) / 2 := by
  set cb := countGe b v
  set k_Y := cb - 1
  have hKm_odd := oddDegDComp_card_eq (hcomp K_max hKm)
  have hkY_le : k_Y ≤ K_max.card := by omega
  obtain ⟨Y, hYK, hYcard⟩ := Finset.exists_subset_card_eq hkY_le
  set Z := K_max \ Y
  have hZcard : Z.card = K_max.card - k_Y := by rw [Finset.card_sdiff_of_subset hYK, hYcard]
  have hZpos : 1 ≤ Z.card := by omega
  set Ks_er := Ks.erase K_max
  set X_U := X ∪ U_v
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks_er, x ∈ K ∧ y ∈ K) ∨ (x ∈ Z ∧ y ∈ Z) ∨ x ∈ X_U ∨ y ∈ X_U)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK, hx, hy⟩ | ⟨hx, hy⟩ | hx | hy
        · exact Or.inl ⟨K, hK, hy, hx⟩
        · exact Or.inr (Or.inl ⟨hy, hx⟩)
        · exact Or.inr (Or.inr (Or.inr hx))
        · exact Or.inr (Or.inr (Or.inl hy))⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · have hR_cov : ∀ x y, R.Adj x y →
        (∃ K ∈ insert Z Ks_er.toFinset, x ∈ K ∧ y ∈ K) ∨
        x ∈ X ∨ y ∈ X ∨ x ∈ U_v ∨ y ∈ U_v ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
      rcases h.2 with ⟨K, hK, hx, hy⟩ | ⟨hx, hy⟩ | hx | hy
      · exact Or.inl ⟨K, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hK), hx, hy⟩
      · exact Or.inl ⟨Z, Finset.mem_insert_self Z _, hx, hy⟩
      · rcases Finset.mem_union.mp hx with hx' | hx'
        · exact Or.inr (Or.inl hx')
        · exact Or.inr (Or.inr (Or.inr (Or.inl hx')))
      · rcases Finset.mem_union.mp hy with hy' | hy'
        · exact Or.inr (Or.inr (Or.inl hy'))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy'))))
    have hla := blue_starForest_le_starCover (Ks₂ := insert Z Ks_er.toFinset)
      (X := X) (U₂ := U_v) (H₂ := ⊥) ha hR_cov cA
    simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hla
    have hZnot : Z ∉ Ks_er.toFinset := by
      intro hmem
      have hZ_in : Z ∈ Ks_er := List.mem_toFinset.mp hmem
      by_cases hEq : Z = K_max
      · rw [hEq] at hZ_in; exact ((List.Nodup.mem_erase_iff hnd).mp hZ_in).1 rfl
      · have hd := hdisj.forall (List.mem_of_mem_erase hZ_in) hKm hEq
        obtain ⟨w, hwZ⟩ := Finset.card_pos.mp hZpos
        exact Finset.disjoint_left.mp hd hwZ (Finset.sdiff_subset hwZ)
    rw [Finset.sum_insert hZnot, List.sum_toFinset _ (hnd.erase K_max)] at hla
    have hw_er : (Ks_er.map (fun K => K.card / 2)).sum =
        (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
      congr 1; exact List.map_congr_left fun K hK => by
        have := oddDegDComp_card_eq (hcomp K (List.mem_of_mem_erase hK)); omega
    have hsum_er : (Ks.map (fun K => (K.card - 1) / 2)).sum =
        (K_max.card - 1) / 2 + (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
      simpa [List.map_cons, List.sum_cons] using
        ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
    have hZ_half : Z.card / 2 = (K_max.card - 1) / 2 - k_Y / 2 := by
      rw [hZcard, hKm_odd]; omega
    rw [hw_er, hZ_half] at hla
    omega
  · exfalso
    set H_v := deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v
    let I_v := Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])
    have hIv_card : I_v.card = cb := (countGe_eq_card_fin b v).symm
    let I_Y := I_v.filter (fun i : Fin b.length => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ Y)
    have hIY_le : I_Y.card ≤ Y.card := by
      choose fj hfj using (fun i : {i // i ∈ I_Y} => (Finset.mem_filter.mp i.2).2)
      have hginj : Function.Injective (fun i : {i // i ∈ I_Y} => cB ⟨i.1, fj i⟩) :=
        fun _ _ h => Subtype.ext (congrArg Sigma.fst (cB.injective h))
      calc I_Y.card = Fintype.card {i // i ∈ I_Y} := (Fintype.card_coe _).symm
        _ = (Finset.univ.image (fun i : {i // i ∈ I_Y} => cB ⟨i.1, fj i⟩)).card := by
            rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
        _ ≤ Y.card := Finset.card_le_card fun _ hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfj i
    have hIY_lt : I_Y.card < I_v.card := by rw [hIv_card]; omega
    obtain ⟨i₀, hi₀_v, hi₀_notY⟩ := Finset.exists_mem_notMem_of_card_lt_card hIY_lt
    have hnotY : ∀ j : Fin (b[i₀] + 1), cB ⟨i₀, j⟩ ∉ Y := fun j hjY =>
      hi₀_notY (Finset.mem_filter.mpr ⟨hi₀_v, j, hjY⟩)
    have hvi₀ : v ≤ b[i₀] := (Finset.mem_filter.mp hi₀_v).2
    have hsub_nbr : (Finset.univ : Finset (Fin v)).image
        (fun l => cB ⟨i₀, ⟨l.1 + 1, by omega⟩⟩) ⊆ H_v.neighborFinset (cB ⟨i₀, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      have hadj : (G \ R).Adj (cB ⟨i₀, 0⟩) (cB ⟨i₀, ⟨l.1 + 1, by omega⟩⟩) := by
        refine cB.toHom.map_rel ?_
        simp only [starForestL, starForest_adj]
        exact ⟨fun h => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this,
          trivial, Or.inl rfl⟩
      have hGxy := hadj.1; have hnotR := hadj.2
      have hx0_XU := not_or.mp (mt Finset.mem_union.mpr fun hx => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl hx))⟩)
      have hxl_XU := not_or.mp (mt Finset.mem_union.mpr fun hy => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr hy))⟩)
      refine (mem_neighborFinset ..).mpr ⟨⟨(delIntEdgesList_adj_iff_l3 G Ks _ _).mpr
        ⟨hGxy, fun K hKm' ⟨hx0, hxl⟩ => ?_⟩, hx0_XU.1, hxl_XU.1⟩, hx0_XU.2, hxl_XU.2⟩
      by_cases hKm_eq : K = K_max
      · subst hKm_eq
        exact hnotR ⟨hGxy, Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx0, hnotY 0⟩,
          Finset.mem_sdiff.mpr ⟨hxl, hnotY ⟨l.1 + 1, by omega⟩⟩⟩)⟩
      · exact hnotR ⟨hGxy, Or.inl ⟨K, (List.mem_erase_of_ne hKm_eq).mpr hKm', hx0, hxl⟩⟩
    have hinj : Function.Injective (fun l : Fin v => cB ⟨i₀, ⟨l.1 + 1, by omega⟩⟩) := fun l₁ l₂ h => by
      have h2 := eq_of_heq (Sigma.mk.inj (cB.injective h)).2
      exact Fin.ext (by have := congrArg Fin.val h2; simp at this; exact this)
    have hc := Finset.card_le_card hsub_nbr
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        H_v.card_neighborFinset_eq_degree] at hc
    have := hdeg_v (cB ⟨i₀, 0⟩); omega

lemma brA_Jlt_AB_err_ub {N D : ℕ} (_hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X K_max : Finset (Fin N)} (_hKm : K_max ∈ Ks) {B C : Finset ℕ}
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C), layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW (shiftFam n m d S 0) h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1) :
    let F := shiftFam n m d S 0; let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    (∀ h ∈ Finset.Icc 3 D \ (B ∪ C),
      (Δ_er < b_top.length → layerW F h ≤ Δ_er + layerW F_er h) ∧
      (Δ_er < countGe a_top h → layerW F h ≤ Δ_er + layerW F_er h) ∧
      layerW F h - (Δ_er + layerW F_er h) ≤ countGe a_top h - 1 ∧
      layerW F h - (Δ_er + layerW F_er h) ≤ b_top.length - 1) ∧
    (∀ h ∈ B ∩ Finset.Icc 3 D,
      layerW F h - (Δ_er + layerW F_er h) ≤ countGe b_top 2 - 1 ∧
      (Δ_er < b_top.length → layerW F h - (Δ_er + layerW F_er h) ≤
        (countGe a_top (h - 1) + countGe b_top 2 - 1) - (countGe a_top h + b_top.length - 1))) := by
  intro F Ks_er Δ_er F_er
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hnd_er : Ks_er.Nodup := hnd.erase K_max
  have hcomp_er : ∀ K ∈ Ks_er, OddDegDComp G D K := fun K hK => hcomp K (List.mem_of_mem_erase hK)
  have hw_er : (Ks_er.map (fun K => K.card / 2)).sum = (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_er K hK); omega
  have h0_mem : 0 ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
  have hΔ_mem : Δ_er ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨Ks_er.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_er, hw_er]⟩
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 ht_pos 2).mp (by omega))
  have hca_pos : ∀ u, u ≤ D → 1 ≤ countGe a_top u := fun u hu =>
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) u).mp (by omega))
  constructor
  · intro h hh
    rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotBC⟩
    have hhI' := Finset.mem_Icc.mp hhI
    have hWh : layerW F h ≤ countGe a_top h + b_top.length - 1 :=
      hWh_A h (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhI'.2⟩, hnotBC⟩)
    have hca_h := hca_pos h hhI'.2
    have hdrop_t : Δ_er < b_top.length → layerW F h ≤ Δ_er + layerW F_er h := fun hgt => by
      have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_er
        (fun K hK => (hcomp_er K hK).hodd) h0_mem (h := h) (u := h) (v := 1)
        (by omega) (by omega) hca_h (by rw [ns_countGe_one_eq_length hb_v]; dsimp only [Δ_er] at hgt; omega)
      rw [ns_countGe_one_eq_length hb_v] at hd; exact le_trans hWh hd
    have hdrop_a : Δ_er < countGe a_top h → layerW F h ≤ Δ_er + layerW F_er h := fun hgt => by
      have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_er
        (fun K hK => (hcomp_er K hK).hodd) hΔ_mem (h := h) (u := h) (v := 1)
        (by omega) (by omega) hgt (by rw [ns_countGe_one_eq_length hb_v]; dsimp only [Δ_er]; omega)
      rw [ns_countGe_one_eq_length hb_v] at hd; exact le_trans hWh hd
    refine ⟨hdrop_t, hdrop_a, ?_, ?_⟩
    · by_cases hgt : Δ_er < b_top.length
      · have := hdrop_t hgt; omega
      · omega
    · by_cases hgt : Δ_er < countGe a_top h
      · have := hdrop_a hgt; omega
      · omega
  · intro h hh
    rcases Finset.mem_inter.mp hh with ⟨hhB, hhI⟩
    have hhI' := Finset.mem_Icc.mp hhI
    have hWh : layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1 := hWh_B h hhB
    have hdrop_a : Δ_er < countGe a_top (h - 1) → layerW F h ≤ Δ_er + layerW F_er h := fun hgt => by
      have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_er
        (fun K hK => (hcomp_er K hK).hodd) hΔ_mem (h := h) (u := h - 1) (v := 2)
        (by omega) (by omega) hgt (by dsimp only [Δ_er]; omega)
      exact le_trans hWh hd
    constructor
    · by_cases hgt : Δ_er < countGe a_top (h - 1)
      · have := hdrop_a hgt; omega
      · omega
    · intro hgt_t
      have hca_h := hca_pos h hhI'.2
      have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_er
        (fun K hK => (hcomp_er K hK).hodd) h0_mem (h := h) (u := h) (v := 1)
        (by omega) (by omega) hca_h (by rw [ns_countGe_one_eq_length hb_v]; dsimp only [Δ_er] at hgt_t; omega)
      rw [ns_countGe_one_eq_length hb_v] at hd
      change countGe a_top h + b_top.length - 1 ≤ Δ_er + layerW F_er h at hd
      omega

end Erdos561
