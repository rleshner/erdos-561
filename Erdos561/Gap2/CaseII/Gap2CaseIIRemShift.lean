module

public import Erdos561.Gap3.Core.Gap3CaseITools
public import Erdos561.Gap2.CaseII.Gap2CaseIIRem

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 5. Full `shiftFam` `exactRemQ` Lift (All `k ≥ 0`, Any `c ≤ k`, Any `K* ∈ Ks`) -/

/-- Drop commutes with `exactRemQ` cleanly: `(exactRemQ m w bstar).drop Z` has `countGe`
at `v ≥ 1` equal to `exactRemQCount (m.drop Z) w bstar v`! -/
lemma countGe_drop_exactRemQ_le (m : List ℕ) (hm : IsValidSeq m) (w bstar Z : ℕ)
    {v : ℕ} (hv : 1 ≤ v) :
    countGe ((exactRemQ m w bstar).drop Z) v ≤ exactRemQCount (m.drop Z) w bstar v := by
  by_cases hpos : 1 ≤ exactRemQCount m w bstar 1
  · have hval := isValidSeq_exactRemQ m w bstar hpos
    rw [ns_countGe_drop_antitone hval.2.2 Z v, countGe_exactRemQ m w bstar hv]
    unfold exactRemQCount
    -- `sup_j (countGe m j - q_j) - Z ≤ sup_j (countGe (m.drop Z) j - q_j)`
    by_cases hne : (Finset.Icc v (m.headD 0)).Nonempty
    · obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup (Finset.Icc v (m.headD 0)) hne
        (fun j => countGe m j - min w (gap2Q w bstar j))
      rw [hjmax]
      by_cases hgt : countGe m j - min w (gap2Q w bstar j) ≤ Z
      · omega
      · -- Since `countGe m j > Z`, `j ≤ (m.drop Z).headD 0`!
        have hcg_drop : countGe (m.drop Z) j = countGe m j - Z :=
          ns_countGe_drop_antitone hm.2.2 Z j
        have hpos_drop : 0 < countGe (m.drop Z) j := by omega
        have hlen_drop : 0 < (m.drop Z).length := by
          have : countGe (m.drop Z) j ≤ (m.drop Z).length := by
            unfold countGe; exact List.length_filter_le ..
          omega
        have hmZ_val : IsValidSeq (m.drop Z) := isValidSeq_drop hm Z (by
          rw [List.length_drop] at hlen_drop; omega)
        have hj_le_head : j ≤ (m.drop Z).headD 0 := by
          have h0 := (getElem_ge_iff_lt_countGe hmZ_val.2.2 hlen_drop j).mpr hpos_drop
          cases hmd : m.drop Z with
          | nil => rw [hmd] at hlen_drop; simp at hlen_drop
          | cons y ys =>
            simp only [List.headD_cons]
            simp only [hmd, List.getElem_cons_zero] at h0; exact h0
        have hle := Finset.le_sup (f := fun t => countGe (m.drop Z) t - min w (gap2Q w bstar t))
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hj_le_head⟩)
        change countGe (m.drop Z) j - min w (gap2Q w bstar j) ≤
          (Finset.Icc v ((m.drop Z).headD 0)).sup (fun t => countGe (m.drop Z) t - min w (gap2Q w bstar t)) at hle
        rw [hcg_drop] at hle
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; simp
  · have hnil : exactRemQ m w bstar = [] := by
      have h0 : countGe (exactRemQ m w bstar) 1 = 0 := by
        rw [countGe_exactRemQ m w bstar le_rfl]; omega
      by_contra hne
      have hmem : ∀ x ∈ exactRemQ m w bstar, 1 ≤ x := fun x hx => (mem_seqOfCounts_bounds _ _ hx).1
      cases hq : exactRemQ m w bstar with
      | nil => exact hne hq
      | cons x xs =>
        rw [hq] at h0 hmem
        have hx1 := hmem x (List.mem_cons_self ..)
        simp [countGe, hx1] at h0
    rw [hnil, List.drop_nil]; simp [countGe]

/-- **`shiftFam` Blue `exactRemQ` Lift**: For any `K* ∈ Ks` and any `c ≤ k`, setting
`Ks_rest := Ks.erase K*`, `Δ_rest := (Ks_rest.map (·.card / 2)).sum + X.card`,
`nc := dropSeqIter n c`, `mc := dropSeqIter m (k - c)`, and `mt := exactRemQ mc (K*.card / 2) bstar`:
`ArrowsFam H (shiftFam nc mt (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) 0)`! -/
theorem arrowsFam_exactRemQ_shiftFam_blue {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (X : Finset (Fin N)) {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    {c : ℕ} (hc : c ≤ k) :
    let Ks_rest := Ks.erase K_star
    let Δ_rest := (Ks_rest.map (fun K => K.card / 2)).sum + X.card
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let nc := dropSeqIter n c
    let mc := dropSeqIter m (k - c)
    let mt := exactRemQ mc (K_star.card / 2) bstar
    ArrowsFam H (shiftFam nc mt (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) 0) := by
  intro Ks_rest Δ_rest H nc mc mt p hp
  rcases mem_shiftFam_iff.mp hp with ⟨⟨hne1, hne2⟩, x', hx', c', hc', hp1, hp2⟩
  have hc'0 : c' = 0 := by omega
  subst hc'0
  rcases mem_finsetAdd_iff.mp hx' with ⟨x₀, hx₀S, y, hyA, rfl⟩
  rcases mem_achievableSet_iff.mp hyA with ⟨Ks₁, hKs₁_sub, r₁, hr₁X, rfl⟩
  have hx₀d := hS x₀ hx₀S
  have hnd_rest : Ks_rest.Nodup := hnd.erase K_star
  have htoFin_rest : Ks_rest.toFinset = Ks.toFinset.erase K_star := by
    ext K; simp only [Ks_rest, List.mem_toFinset, Finset.mem_erase, List.Nodup.mem_erase_iff hnd]
  rw [htoFin_rest] at hKs₁_sub
  have hsum_rest : ∑ K ∈ Ks₁, K.card / 2 + ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2 =
      (Ks_rest.map (fun K => K.card / 2)).sum := by
    rw [add_comm, Finset.sum_sdiff hKs₁_sub, ← htoFin_rest, List.sum_toFinset _ hnd_rest]
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  obtain ⟨X₁, hX₁_sub, hX₁_card⟩ := Finset.exists_subset_card_eq hr₁X
  set X₂ := X \ X₁
  have hX₂_card : X₂.card = X.card - r₁ := by rw [Finset.card_sdiff_of_subset hX₁_sub, hX₁_card]
  -- `p.1 = nc.drop (x₀ + W₁ + r₁)` and `p.2 = mt.drop ((d - x₀) + W₂ + (X.card - r₁))`
  have hp1_eq : p.1 = (dropSeqIter (n.drop x₀) c).drop (W₁ + r₁) := by
    have hpos_nc : ∀ z ∈ nc.drop (x₀ + (W₁ + r₁)), 1 ≤ z := fun z hz =>
      dropSeqIter_pos n c z (List.mem_of_mem_drop hz)
    rw [hp1, dropSeqIter_zero hpos_nc]
    dsimp only [nc]
    rw [← dropSeqIter_drop_comm hn.2.2 x₀ c, List.drop_drop, add_comm]
  have hp2_eq : p.2 = mt.drop ((d - x₀) + (W₂ + (X.card - r₁))) := by
    have hpos_mt : ∀ z ∈ mt.drop (d + Δ_rest - (x₀ + (W₁ + r₁))), 1 ≤ z := fun z hz =>
      (mem_seqOfCounts_bounds _ _ (List.mem_of_mem_drop hz)).1
    rw [hp2, Nat.sub_zero, dropSeqIter_zero hpos_mt]
    congr 1; dsimp only [Δ_rest]; omega
  set a₀ := dropSeqIter (n.drop x₀) c
  set b₀ := dropSeqIter (m.drop (d - x₀)) (k - c)
  have ha₀_ne : a₀ ≠ [] := by
    intro h; rw [h, List.drop_nil] at hp1_eq; exact hne1 hp1_eq
  have hmt_pos : 1 ≤ exactRemQCount mc (K_star.card / 2) bstar 1 := by
    by_contra h0; push Not at h0
    have hnil : mt = [] := by
      have hcnt0 : countGe mt 1 = 0 := by rw [countGe_exactRemQ mc _ _ le_rfl]; omega
      by_contra hne
      cases hq : mt with
      | nil => exact hne hq
      | cons z zs =>
        have hz1 : 1 ≤ z := (mem_seqOfCounts_bounds _ _ (by
          change z ∈ mt; rw [hq]; exact List.mem_cons_self ..)).1
        rw [hq] at hcnt0; simp [countGe, hz1] at hcnt0
    rw [hnil, List.drop_nil] at hp2_eq; exact hne2 hp2_eq
  have hmc_val : IsValidSeq mc := by
    have hne_mc : mc ≠ [] := by
      intro h; rw [h] at hmt_pos; unfold exactRemQCount at hmt_pos; simp at hmt_pos
    exact ⟨hne_mc, fun z hz => dropSeqIter_pos m (k - c) z hz, dropSeqIter_pairwise hm.2.2 (k - c)⟩
  have hb₀_eq : b₀ = mc.drop (d - x₀) := (dropSeqIter_drop_comm hm.2.2 (d - x₀) (k - c)).symm
  have hmt_val : IsValidSeq mt := isValidSeq_exactRemQ mc (K_star.card / 2) bstar hmt_pos
  have hp2_val : IsValidSeq p.2 := by
    rw [hp2_eq]; exact isValidSeq_drop hmt_val _ (by
      have := List.length_pos_iff.mpr hne2; rw [hp2_eq, List.length_drop] at this; omega)
  have hcnt_le : ∀ v, 1 ≤ v → countGe p.2 v ≤
      exactRemQCount (b₀.drop (W₂ + X₂.card)) (K_star.card / 2) bstar v := fun v hv => by
    rw [hp2_eq]
    have h1 := countGe_drop_exactRemQ_le mc hmc_val (K_star.card / 2) bstar ((d - x₀) + (W₂ + (X.card - r₁))) hv
    have h2 : mc.drop ((d - x₀) + (W₂ + (X.card - r₁))) = b₀.drop (W₂ + X₂.card) := by
      rw [hb₀_eq, List.drop_drop, hX₂_card]
    rwa [h2] at h1
  have hrem_b0_pos : 1 ≤ exactRemQCount (b₀.drop (W₂ + X₂.card)) (K_star.card / 2) bstar 1 := by
    have h1 := hcnt_le 1 le_rfl
    have h2 : countGe p.2 1 = p.2.length := ns_countGe_one_eq_length hp2_val
    have h3 := isValidSeq_length_pos hp2_val
    omega
  have hb₀'_pos : 1 ≤ (b₀.drop (W₂ + X₂.card)).length := by
    by_contra h0; push Not at h0
    have hnil : b₀.drop (W₂ + X₂.card) = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hrem_b0_pos; unfold exactRemQCount at hrem_b0_pos; simp at hrem_b0_pos
  have hb₀_ne : b₀ ≠ [] := by
    intro h; rw [h, List.drop_nil] at hb₀'_pos; simp at hb₀'_pos
  have hmem₀ : (a₀, b₀) ∈ shiftFam n m d S k :=
    mem_shiftFam_iff.mpr ⟨⟨ha₀_ne, hb₀_ne⟩, x₀, hx₀S, c, hc, rfl, rfl⟩
  have ha₀_val : IsValidSeq a₀ := (isValidFam_shiftFam hn hm d S k _ hmem₀).1
  have hb₀_val : IsValidSeq b₀ := (isValidFam_shiftFam hn hm d S k _ hmem₀).2
  -- First peel `X₁` on Red from `G`? Even cleaner: apply `arrows_exactRemQ_single` on `deleteVertsEdges G X₁`?
  -- Actually we directly color `E(Ks₁) ∪ E(X₁)` Red and `E(Ks₂) ∪ E(X₂) ∪ E(K*)` Blue!
  -- Wait: `arrows_exactRemQ_single` puts ALL of `X` into Blue! To put `X₁` into Red and `X₂` into Blue:
  -- First apply `arrows_deleteVertsEdges_left` on `X₁` to `G` (wait: `X₁` might touch `K*`? No, `X₁ ⊆ X`
  -- and we only need `G₁ := deleteVertsEdges G X₁` to have `Arrows G₁ (a₀.drop r₁) b₀` — wait, `K*` could intersect `X₁`!).
  -- In `H = deleteVertsEdges (delIntEdgesList G Ks) X`, EVERY edge of `H` avoids `X₁ ∪ X₂ = X`!
  -- So `arrows_exactRemQ_single` applied to `G' := deleteVertsEdges G X₁`? Wait: `K*` edges in `G'` could be fewer,
  -- which ONLY DECREASES `(delIntEdgesList G' Ks).degree x ≤ (delIntEdgesList G Ks).degree x ≤ bstar`!!
  set G₁ := deleteVertsEdges G X₁
  have ha₀_r1_pos : 1 ≤ (a₀.drop r₁).length := by
    have h1 := List.length_pos_iff.mpr hne1
    rw [hp1_eq, List.length_drop] at h1; rw [List.length_drop]; omega
  have hArr_G1 : Arrows G₁ (starForestL (a₀.drop r₁)) (starForestL b₀) := by
    intro R₁ hR₁
    let R : SimpleGraph (Fin N) :=
      { Adj := fun u v => G.Adj u v ∧ (R₁.Adj u v ∨ (u ∈ X₁ ∨ v ∈ X₁))
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
        loopless := ⟨fun u ⟨h1, _⟩ => G.loopless.irrefl u h1⟩ }
    rcases hG (a₀, b₀) hmem₀ R (fun _ _ h => h.1) with ⟨⟨cR⟩⟩ | ⟨⟨cB⟩⟩
    · left
      set J_good := Finset.univ.filter (fun i : Fin a₀.length =>
        ∀ l : Fin a₀[i], R₁.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩))
      have hbad : (Finset.univ \ J_good).card ≤ X₁.card := by
        refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card cR X₁)
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hnot : i ∉ J_good := (Finset.mem_sdiff.mp hi).2
        have hex : ∃ l : Fin a₀[i], ¬ R₁.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
          by_contra hall; push Not at hall; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        obtain ⟨l, hnl⟩ := hex
        have hRadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := cR.toHom.map_rel (by
          unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases hRadj.2 with h1 | (h0 | hl)
        · exact absurd h1 hnl
        · exact ⟨0, h0⟩
        · exact ⟨l.succ, hl⟩
      have hJg_card : (a₀.drop r₁).length ≤ J_good.card := by
        have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ J_good)
        rw [Finset.card_univ, Fintype.card_fin] at h1
        rw [List.length_drop]; omega
      exact isContained_drop_of_good_stars ha₀_val cR r₁ J_good hJg_card
        (fun i hi l => (Finset.mem_filter.mp hi).2 l)
    · right
      have hle_B : G \ R ≤ G₁ \ R₁ := fun u v ⟨hGuv, hnotR⟩ => by
        have hnotX₁ : u ∉ X₁ ∧ v ∉ X₁ := ⟨fun hu => hnotR ⟨hGuv, Or.inr (Or.inl hu)⟩,
          fun hv => hnotR ⟨hGuv, Or.inr (Or.inr hv)⟩⟩
        exact ⟨⟨hGuv, hnotX₁.1, hnotX₁.2⟩, fun hR₁uv => hnotR ⟨hGuv, Or.inl hR₁uv⟩⟩
      exact ⟨⟨⟨cB.toHom.toFun, fun hadj => hle_B (cB.toHom.map_rel hadj)⟩, cB.injective⟩⟩
  have hbstar_G1 : ∑ x ∈ K_star, (delIntEdgesList G₁ Ks).degree x ≤ bstar := by
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) hbstar
    rw [← (delIntEdgesList G₁ Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun y hy => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) X₂ = H := by
    ext u v
    simp only [H, G₁, X₂, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hGuv, hu1, hv1⟩, hnotK⟩, hu2, hv2⟩
      exact ⟨⟨hGuv, hnotK⟩, fun huX => hu2 ⟨huX, hu1⟩, fun hvX => hv2 ⟨hvX, hv1⟩⟩
    · rintro ⟨⟨hGuv, hnotK⟩, huX, hvX⟩
      exact ⟨⟨⟨hGuv, fun h => huX (hX₁_sub h), fun h => hvX (hX₁_sub h)⟩, hnotK⟩,
        fun h => huX h.1, fun h => hvX h.1⟩
  have ha₀_r1_val : IsValidSeq (a₀.drop r₁) := isValidSeq_drop ha₀_val r₁ (by
    rw [List.length_drop] at ha₀_r1_pos; omega)
  have hp1_eq' : p.1 = (a₀.drop r₁).drop W₁ := by
    rw [hp1_eq, List.drop_drop]; congr 1; omega
  have ha'_pos' : 1 ≤ ((a₀.drop r₁).drop W₁).length := by
    rw [← hp1_eq']; exact List.length_pos_iff.mpr hne1
  have hres := arrows_exactRemQ_single ha₀_r1_val hb₀_val hArr_G1 hK hKs₁_sub hodd hbstar_G1
    ha'_pos' hb₀'_pos hrem_b0_pos
  rw [hH_eq] at hres
  intro R_H hRH_le
  rcases hres R_H hRH_le with hred | hblue
  · left; rw [← hp1_eq'] at hred; exact hred
  · right
    have hbt_b0_val : IsValidSeq (exactRemQ (b₀.drop (W₂ + X₂.card)) (K_star.card / 2) bstar) :=
      isValidSeq_exactRemQ _ _ _ hrem_b0_pos
    exact starForestL_isContained_of_countGe_le hp2_val hbt_b0_val (fun v hv => by
      rw [countGe_exactRemQ _ _ _ hv]; exact hcnt_le v hv) hblue

/-- Symmetric **`shiftFam` Red `exactRemQ` Lift**! -/
theorem arrowsFam_exactRemQ_shiftFam_red {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (X : Finset (Fin N)) {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    {c : ℕ} (hc : c ≤ k) :
    let Ks_rest := Ks.erase K_star
    let Δ_rest := (Ks_rest.map (fun K => K.card / 2)).sum + X.card
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let nc := dropSeqIter n c
    let mc := dropSeqIter m (k - c)
    let nt := exactRemQ nc (K_star.card / 2) bstar
    ArrowsFam H (shiftFam nt mc (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) 0) := by
  intro Ks_rest Δ_rest H nc mc nt
  have hS_sw : ∀ x ∈ S.image (fun y => d - y), x ≤ d := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
  have hG_sw : ArrowsFam G (shiftFam m n d (S.image (fun y => d - y)) k) := by
    rw [shiftFam_swap hS]; exact arrowsFam_image_swap hG
  have hres := arrowsFam_exactRemQ_shiftFam_blue hm hn hS_sw hG_sw Ks hnd hK X hodd hbstar
    (c := k - c) (by omega)
  have hsub : k - (k - c) = c := by omega
  rw [hsub] at hres
  have hS_rest_le : ∀ z ∈ finsetAdd S (achievableSet Ks_rest X), z ≤ d + Δ_rest := by
    intro z hz
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx
    have hw_le : w ≤ Δ_rest := achievableSet_le_delta (hnd.erase K_star) hw
    omega
  have hS_sw_eq : (finsetAdd S (achievableSet Ks_rest X)).image (fun z => d + Δ_rest - z) =
      finsetAdd (S.image (fun y => d - y)) (achievableSet Ks_rest X) := by
    ext z
    simp only [Finset.mem_image, mem_finsetAdd_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, w, hw, rfl⟩, rfl⟩
      have hx_le := hS x hx
      have hw_le : w ≤ Δ_rest := achievableSet_le_delta (hnd.erase K_star) hw
      refine ⟨d - x, ⟨x, hx, rfl⟩, Δ_rest - w, ?_, by omega⟩
      rcases mem_achievableSet_iff.mp hw with ⟨Ks₁, hsub₁, r₁, hr₁, rfl⟩
      rw [mem_achievableSet_iff]
      refine ⟨Ks_rest.toFinset \ Ks₁, Finset.sdiff_subset, X.card - r₁, by omega, ?_⟩
      have hsum : ∑ K ∈ Ks₁, K.card / 2 + ∑ K ∈ Ks_rest.toFinset \ Ks₁, K.card / 2 =
          (Ks_rest.map (fun K => K.card / 2)).sum := by
        rw [add_comm, Finset.sum_sdiff hsub₁, List.sum_toFinset _ (hnd.erase K_star)]
      dsimp only [Δ_rest]; omega
    · rintro ⟨_, ⟨x, hx, rfl⟩, w, hw, rfl⟩
      have hx_le := hS x hx
      have hw_le : w ≤ Δ_rest := achievableSet_le_delta (hnd.erase K_star) hw
      rcases mem_achievableSet_iff.mp hw with ⟨Ks₁, hsub₁, r₁, hr₁, rfl⟩
      refine ⟨x + (Δ_rest - ((∑ K ∈ Ks₁, K.card / 2) + r₁)), ⟨x, hx, Δ_rest - ((∑ K ∈ Ks₁, K.card / 2) + r₁), ?_, rfl⟩, by omega⟩
      rw [mem_achievableSet_iff]
      refine ⟨Ks_rest.toFinset \ Ks₁, Finset.sdiff_subset, X.card - r₁, by omega, ?_⟩
      have hsum : ∑ K ∈ Ks₁, K.card / 2 + ∑ K ∈ Ks_rest.toFinset \ Ks₁, K.card / 2 =
          (Ks_rest.map (fun K => K.card / 2)).sum := by
        rw [add_comm, Finset.sum_sdiff hsub₁, List.sum_toFinset _ (hnd.erase K_star)]
      dsimp only [Δ_rest]; omega
  have hswap := arrowsFam_image_swap hres
  have hsw2 := shiftFam_swap (n := nt) (m := mc) (d := d + Δ_rest) (k := 0) hS_rest_le
  rw [hS_sw_eq] at hsw2
  rw [hsw2] at hswap
  have hinv : ((shiftFam nt mc (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) 0).image Prod.swap).image Prod.swap =
      shiftFam nt mc (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) 0 := by
    ext ⟨p1, p2⟩; simp
  rwa [hinv] at hswap


end Erdos561
