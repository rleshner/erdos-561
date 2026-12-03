module

public import Erdos561.Step3.Step3Branch1
public import Erdos561.Gap2.CaseII.Gap2CaseIIRemShift
public import Erdos561.Gap2.CaseII.Gap2CaseIIZeroPeel

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma gap2Q_antitone (w bstar : ℕ) {u₁ u₂ : ℕ} (hle : u₁ ≤ u₂) :
    gap2Q w bstar u₂ ≤ gap2Q w bstar u₁ := by
  unfold gap2Q
  exact Nat.div_le_div_left (by omega) (by omega)

/-- `k`-lifted upper-envelope surviving count for `shiftFam ... k`. -/
def exactRemQKCount (b : List ℕ) (w bstar k v : ℕ) : ℕ :=
  (Finset.Icc v (b.headD 0)).sup
    (fun j => countGe b j - if j ≤ k then w else min w (gap2Q w bstar (j - k)))

/-- `k`-lifted antitone positive surviving star-size sequence. -/
def exactRemQK (b : List ℕ) (w bstar k : ℕ) : List ℕ :=
  seqOfCounts (b.headD 0) (exactRemQKCount b w bstar k)

lemma exactRemQKCount_antitone (b : List ℕ) (w bstar k : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    exactRemQKCount b w bstar k y ≤ exactRemQKCount b w bstar k x :=
  Finset.sup_mono (Finset.Icc_subset_Icc hxy le_rfl)

lemma exactRemQKCount_gt_head (b : List ℕ) (w bstar k : ℕ) {x : ℕ} (hx : b.headD 0 < x) :
    exactRemQKCount b w bstar k x = 0 := by
  unfold exactRemQKCount
  rw [Finset.Icc_eq_empty (by omega), Finset.sup_empty]; rfl

lemma countGe_exactRemQK (b : List ℕ) (w bstar k : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    countGe (exactRemQK b w bstar k) v = exactRemQKCount b w bstar k v :=
  countGe_seqOfCounts (fun _ _ _ hxy => exactRemQKCount_antitone b w bstar k hxy)
    (fun _ hx => exactRemQKCount_gt_head b w bstar k hx) v hv

lemma isValidSeq_exactRemQK (b : List ℕ) (w bstar k : ℕ)
    (hpos : 1 ≤ exactRemQKCount b w bstar k 1) :
    IsValidSeq (exactRemQK b w bstar k) :=
  isValidSeq_seqOfCounts (fun _ _ _ hxy => exactRemQKCount_antitone b w bstar k hxy)
    (fun _ hx => exactRemQKCount_gt_head b w bstar k hx) hpos

lemma exactRemQKCount_le_countGe (b : List ℕ) (w bstar k v : ℕ) :
    exactRemQKCount b w bstar k v ≤ countGe b v := by
  unfold exactRemQKCount
  refine Finset.sup_le (fun j hj => ?_)
  have hvj : v ≤ j := (Finset.mem_Icc.mp hj).1
  have hmono : countGe b j ≤ countGe b v := by
    rw [countGe_eq_card_fin, countGe_eq_card_fin]
    exact Finset.card_le_card (fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hvj (Finset.mem_filter.mp hi).2⟩)
  omega

lemma exactRemQKCount_ge_sub (b : List ℕ) (w bstar k : ℕ) {v j : ℕ}
    (hvj : v ≤ j) (hj : j ≤ b.headD 0) :
    countGe b j - (if j ≤ k then w else min w (gap2Q w bstar (j - k))) ≤
      exactRemQKCount b w bstar k v :=
  Finset.le_sup (f := fun j => countGe b j - if j ≤ k then w else min w (gap2Q w bstar (j - k)))
    (Finset.mem_Icc.mpr ⟨hvj, hj⟩)

lemma exactRemQKCount_ge_drop (b : List ℕ) (hb : IsValidSeq b) (w bstar k : ℕ) {v : ℕ} :
    countGe (b.drop w) v ≤ exactRemQKCount b w bstar k v := by
  rw [ns_countGe_drop_antitone hb.2.2 w v]
  by_cases hvhead : v ≤ b.headD 0
  · have h1 := exactRemQKCount_ge_sub b w bstar k le_rfl hvhead
    split_ifs at h1
    · exact h1
    · have : min w (gap2Q w bstar (v - k)) ≤ w := Nat.min_le_left ..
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

/-- Key bridge: `countGe (dropSeqIter (exactRemQK m w bstar k) r) v ≤ exactRemQCount (dropSeqIter m r) w bstar v`
for any `r ≤ k` and `1 ≤ v`! -/
lemma countGe_dropSeqIter_exactRemQK_le (m : List ℕ) (hm : IsValidSeq m)
    (w bstar k r : ℕ) (hr : r ≤ k) {v : ℕ} (hv : 1 ≤ v) :
    countGe (dropSeqIter (exactRemQK m w bstar k) r) v ≤
      exactRemQCount (dropSeqIter m r) w bstar v := by
  rw [caseII_countGe_dropSeqIter _ r v hv, countGe_exactRemQK m w bstar k (by omega)]
  unfold exactRemQKCount
  refine Finset.sup_le (fun j hj => ?_)
  have hj_lo : v + r ≤ j := (Finset.mem_Icc.mp hj).1
  set j' := j - r
  have hj'1 : 1 ≤ j' := by omega
  have hj'_ge : v ≤ j' := by omega
  have hcg_eq : countGe (dropSeqIter m r) j' = countGe m j := by
    rw [caseII_countGe_dropSeqIter m r j' hj'1]; congr 1; omega
  by_cases hj'_head : j' ≤ (dropSeqIter m r).headD 0
  · have hsub := exactRemQCount_ge_sub (dropSeqIter m r) w bstar hj'_ge hj'_head
    rw [hcg_eq] at hsub
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte]
      have : min w (gap2Q w bstar j') ≤ w := Nat.min_le_left ..
      omega
    · simp only [hjk, ↓reduceIte]
      have hq : gap2Q w bstar j' ≤ gap2Q w bstar (j - k) := gap2Q_antitone w bstar (by omega)
      have hmin : min w (gap2Q w bstar j') ≤ min w (gap2Q w bstar (j - k)) :=
        min_le_min_left w hq
      omega
  · have h0 : countGe (dropSeqIter m r) j' = 0 := by
      cases hmr : dropSeqIter m r with
      | nil => simp [countGe]
      | cons hd tl =>
        rw [hmr] at hj'_head
        simp only [List.headD_cons] at hj'_head
        have hanti : (hd :: tl).Pairwise (· ≥ ·) := hmr ▸ dropSeqIter_pairwise hm.2.2 r
        rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have hle : (hd :: tl)[i] ≤ hd := by
          rcases i with ⟨idx, hidx⟩
          cases idx with
          | zero => simp
          | succ p => exact (List.pairwise_cons.mp hanti).1 _ (List.getElem_mem _)
        omega
    rw [← hcg_eq, h0]; omega

/-- **Full `k`-Lifted `shiftFam` Blue `exactRemQK` Theorem**:
`H` arrows `shiftFam n (exactRemQK m w* b* k) (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) k`! -/
theorem arrowsFam_exactRemQK_shiftFam_blue {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (X : Finset (Fin N)) {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar) :
    let Ks_rest := Ks.erase K_star
    let Δ_rest := (Ks_rest.map (fun K => K.card / 2)).sum + X.card
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let mt := exactRemQK m (K_star.card / 2) bstar k
    ArrowsFam H (shiftFam n mt (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) k) := by
  intro Ks_rest Δ_rest H mt p hp
  obtain ⟨⟨hne1, hne2⟩, z, hz, c, hc, hp1, hp2⟩ := mem_shiftFam_iff.mp hp
  have hmt_pos : 1 ≤ exactRemQKCount m (K_star.card / 2) bstar k 1 := by
    by_contra h0; push Not at h0
    have hnil : mt = [] := by
      unfold mt exactRemQK seqOfCounts
      rw [List.flatMap_eq_nil_iff]
      intro i _
      have hi0 : exactRemQKCount m (K_star.card / 2) bstar k (i + 1) = 0 := by
        have := exactRemQKCount_antitone m (K_star.card / 2) bstar k (show 1 ≤ i + 1 by omega)
        omega
      simp [hi0]
    rw [hnil, List.drop_nil] at hp2
    simp [dropSeqIter] at hp2
    exact hne2 hp2
  have hmt_val : IsValidSeq mt := isValidSeq_exactRemQK m (K_star.card / 2) bstar k hmt_pos
  have hp1_val : IsValidSeq p.1 := (isValidFam_shiftFam hn hmt_val (d + Δ_rest) _ k p hp).1
  have hp2_val : IsValidSeq p.2 := (isValidFam_shiftFam hn hmt_val (d + Δ_rest) _ k p hp).2
  have hbase := arrowsFam_exactRemQ_shiftFam_blue hn hm hS hG Ks hnd hK X hodd hbstar hc
  set nc := dropSeqIter n c
  set mc := dropSeqIter m (k - c)
  set bt := exactRemQ mc (K_star.card / 2) bstar
  set q1 := nc.drop z
  set q2 := bt.drop (d + Δ_rest - z)
  have hq1_eq : q1 = p.1 := by
    dsimp only [q1, nc]; rw [hp1, dropSeqIter_drop_comm hn.2.2 z c]
  have hbt_pos : 1 ≤ exactRemQCount mc (K_star.card / 2) bstar 1 := by
    have h1p : 1 ≤ countGe p.2 1 := by
      rw [ns_countGe_one_eq_length hp2_val]; exact isValidSeq_length_pos hp2_val
    have hp2_comm : p.2 = (dropSeqIter mt (k - c)).drop (d + Δ_rest - z) := by
      rw [hp2, dropSeqIter_drop_comm hmt_val.2.2 (d + Δ_rest - z) (k - c)]
    have h1 : countGe p.2 1 ≤ countGe (dropSeqIter mt (k - c)) 1 := by
      rw [hp2_comm, ns_countGe_drop_antitone (dropSeqIter_pairwise hmt_val.2.2 (k - c))]; omega
    have h2 := countGe_dropSeqIter_exactRemQK_le m hm (K_star.card / 2) bstar k (k - c) (by omega) le_rfl
    dsimp only [mt, mc] at h1 ⊢; omega
  have hbt_val : IsValidSeq bt := isValidSeq_exactRemQ mc (K_star.card / 2) bstar hbt_pos
  have hcnt_le : ∀ v, 1 ≤ v → countGe p.2 v ≤ countGe q2 v := by
    intro v hv
    have hp2_comm : p.2 = (dropSeqIter mt (k - c)).drop (d + Δ_rest - z) := by
      rw [hp2, dropSeqIter_drop_comm hmt_val.2.2 (d + Δ_rest - z) (k - c)]
    rw [hp2_comm, ns_countGe_drop_antitone (dropSeqIter_pairwise hmt_val.2.2 (k - c)),
        ns_countGe_drop_antitone hbt_val.2.2]
    rw [countGe_exactRemQ mc (K_star.card / 2) bstar hv]
    have hstep := countGe_dropSeqIter_exactRemQK_le m hm (K_star.card / 2) bstar k (k - c) (by omega) hv
    dsimp only [mt, mc] at hstep ⊢; omega
  have hq2_ne : q2 ≠ [] := by
    intro hnil
    have h1 : 1 ≤ countGe p.2 1 := by rw [ns_countGe_one_eq_length hp2_val]; exact isValidSeq_length_pos hp2_val
    have h2 := hcnt_le 1 le_rfl
    have h3 : countGe q2 1 = 0 := by rw [hnil]; simp [countGe]
    omega
  have hq2_val : IsValidSeq q2 := isValidSeq_drop hbt_val (d + Δ_rest - z) (by
    have hlen : 1 ≤ q2.length := List.length_pos_iff.mpr hq2_ne
    dsimp only [q2] at hlen; rw [List.length_drop] at hlen; omega)
  have hq_mem : (q1, q2) ∈ shiftFam nc bt (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) 0 := by
    rw [mem_shiftFam_iff]
    refine ⟨⟨hq1_eq ▸ hne1, hq2_ne⟩, z, hz, 0, le_rfl, ?_, ?_⟩
    · exact (dropSeqIter_zero (fun y hy => by
        rw [hq1_eq] at hy; exact hp1_val.2.1 y hy)).symm
    · exact (dropSeqIter_zero (fun y hy => hq2_val.2.1 y hy)).symm
  intro R_H hRH_le
  rcases hbase (q1, q2) hq_mem R_H hRH_le with hred | hblue
  · left; rwa [hq1_eq] at hred
  · right; exact starForestL_isContained_of_countGe_le hp2_val hq2_val hcnt_le hblue

/-- Symmetric **Full `k`-Lifted `shiftFam` Red `exactRemQK` Theorem**! -/
theorem arrowsFam_exactRemQK_shiftFam_red {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (X : Finset (Fin N)) {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar) :
    let Ks_rest := Ks.erase K_star
    let Δ_rest := (Ks_rest.map (fun K => K.card / 2)).sum + X.card
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let nt := exactRemQK n (K_star.card / 2) bstar k
    ArrowsFam H (shiftFam nt m (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) k) := by
  intro Ks_rest Δ_rest H nt
  have hS_sw : ∀ x ∈ S.image (fun y => d - y), x ≤ d := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
  have hG_sw : ArrowsFam G (shiftFam m n d (S.image (fun y => d - y)) k) := by
    rw [shiftFam_swap hS]; exact arrowsFam_image_swap hG
  have hres := arrowsFam_exactRemQK_shiftFam_blue hm hn hS_sw hG_sw Ks hnd hK X hodd hbstar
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
      refine ⟨x + (Δ_rest - ((∑ K ∈ Ks₁, K.card / 2) + r₁)),
        ⟨x, hx, Δ_rest - ((∑ K ∈ Ks₁, K.card / 2) + r₁), ?_, rfl⟩, by omega⟩
      rw [mem_achievableSet_iff]
      refine ⟨Ks_rest.toFinset \ Ks₁, Finset.sdiff_subset, X.card - r₁, by omega, ?_⟩
      have hsum : ∑ K ∈ Ks₁, K.card / 2 + ∑ K ∈ Ks_rest.toFinset \ Ks₁, K.card / 2 =
          (Ks_rest.map (fun K => K.card / 2)).sum := by
        rw [add_comm, Finset.sum_sdiff hsub₁, List.sum_toFinset _ (hnd.erase K_star)]
      dsimp only [Δ_rest]; omega
  have hswap := arrowsFam_image_swap hres
  have hsw2 := shiftFam_swap (n := nt) (m := m) (d := d + Δ_rest) (k := k) hS_rest_le
  rw [hS_sw_eq] at hsw2
  rw [hsw2] at hswap
  have hinv : ((shiftFam nt m (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) k).image
      Prod.swap).image Prod.swap =
      shiftFam nt m (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) k := by
    ext ⟨p1, p2⟩; simp
  rwa [hinv] at hswap

/-- **Universal Strict Target-Drop Lemma (`targetLFam_lt_of_deg_lt_ell`)**:
If `Δ(H) ≤ D - 1`, `ArrowsFam H F_sub`, `∀ h ≥ 1, layerW F_sub h ≤ layerW F h`,
and `ellFam F 2 = D + 1`, then `targetLFam F_sub < targetLFam F`! -/
lemma targetLFam_lt_of_deg_lt_ell {N D : ℕ} (hD : 2 ≤ D) {H : SimpleGraph (Fin N)}
    (hH_deg : ∀ v : Fin N, H.degree v ≤ D - 1)
    {F F_sub : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hFsub : IsValidFam F_sub)
    (hH : ArrowsFam H F_sub) (hell : ellFam F 2 = D + 1)
    (hle : ∀ h, 1 ≤ h → layerW F_sub h ≤ layerW F h) :
    targetLFam F_sub < targetLFam F := by
  have hell_sub : ellFam F_sub 2 ≤ D := by
    by_contra hgt; push Not at hgt
    have hne : F_sub.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : ellFam F_sub 2 = 0 := by rw [hemp]; simp [ellFam]
      omega
    obtain ⟨⟨a, b⟩, hmem, hpmax⟩ := Finset.exists_mem_eq_sup F_sub hne (fun p => ellPair p.1 p.2 2)
    have h2 : D + 1 ≤ ellPair a b 2 := by
      have : ellFam F_sub 2 = ellPair a b 2 := by unfold ellFam; exact hpmax
      omega
    have ha : IsValidSeq a := (hFsub (a, b) hmem).1
    have hb : IsValidSeq b := (hFsub (a, b) hmem).2
    have ha0 := isValidSeq_length_pos ha; have hb0 := isValidSeq_length_pos hb
    have hsum_ge : D + 2 ≤ a[0]'ha0 + b[0]'hb0 := by
      have hle_ep : ellPair a b 2 ≤ a[0]'ha0 + b[0]'hb0 - 1 := by
        unfold ellPair
        refine Finset.sup_le (fun q _ => ?_)
        have haq : a[q.1] ≤ a[0]'ha0 :=
          isValidSeq_antitone ha (show (⟨0, ha0⟩ : Fin a.length) ≤ q.1 from Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hbq : b[q.2] ≤ b[0]'hb0 :=
          isValidSeq_antitone hb (show (⟨0, hb0⟩ : Fin b.length) ≤ q.2 from Fin.mk_le_mk.mpr (Nat.zero_le _))
        dsimp only; omega
      omega
    have ha1 : 1 ≤ a[0]'ha0 := isValidSeq_pos ha ⟨0, ha0⟩
    have hb1 : 1 ≤ b[0]'hb0 := isValidSeq_pos hb ⟨0, hb0⟩
    have hnoCol := not_hasABColoring_of_arrows_heads (α := a[0]'ha0 - 1) (β := b[0]'hb0 - 1)
      ha hb (hH (a, b) hmem) (by omega) (by omega)
    have hcol : HasABColoring H (a[0]'ha0 - 1) (b[0]'hb0 - 1) :=
      hasABColoring_of_deg_lt_add (fun v => by have := hH_deg v; omega)
    exact hnoCol hcol
  rw [targetLFam_eq_sum_layerW hFsub, targetLFam_eq_sum_layerW hF, hell]
  have hsub_le : ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2), layerW F_sub h ≤
      ∑ h ∈ Finset.Icc 1 D, layerW F h := by
    calc ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2), layerW F_sub h
        ≤ ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2), layerW F h :=
          Finset.sum_le_sum (fun h hh => hle h (Finset.mem_Icc.mp hh).1)
      _ ≤ ∑ h ∈ Finset.Icc 1 D, layerW F h :=
          Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hell_sub)
  have hsplit : ∑ h ∈ Finset.Icc 1 (D + 1), layerW F h =
      (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    have hI : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp), add_comm]
  have hW_pos : 1 ≤ layerW F (D + 1) := by
    have hne : F.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : ellFam F 2 = 0 := by rw [hemp]; simp [ellFam]
      omega
    have hlen2 : 2 ≤ lenFam F + 1 := by
      obtain ⟨p, hp⟩ := hne
      have h1 := isValidSeq_length_pos (hF p hp).1
      have h2 := isValidSeq_length_pos (hF p hp).2
      have hle_l : p.1.length + p.2.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
      omega
    unfold layerW
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hlen2⟩, by omega⟩⟩
  omega

end Erdos561
