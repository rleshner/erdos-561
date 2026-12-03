module

public import Erdos561.Gap2.Core.Gap2Tools2
public import Erdos561.Gap2.CaseII.Gap2CaseIIRemK

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Deleting `X` from `G` drops at most `|X|` stars from the Blue side `b`:
`G → (a, b)` and `X.card < b.length` implies `deleteVertsEdges G X → (a, b.drop X.card)`. -/
lemma arrows_deleteVertsEdges_right {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (_ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (X : Finset (Fin N)) (hXb : X.card < b.length) :
    Arrows (deleteVertsEdges G X) (starForestL a) (starForestL (b.drop X.card)) := by
  intro R₁ hR₁_le
  -- Color `R₁` Red, and everything in `G \ R₁` (including `Inc(X)`) Blue!
  have hR₁_leG : R₁ ≤ G := fun u v h => (hR₁_le h).1
  rcases hArr R₁ hR₁_leG with hred | hblue
  · exact Or.inl hred
  · right
    obtain ⟨cB⟩ := hblue
    let B := G \ R₁
    let J_good := Finset.univ.filter (fun i : Fin b.length =>
      ∀ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∉ X)
    let J_bad := Finset.univ \ J_good
    have hJbad_sub : J_bad ⊆ Finset.univ.filter (fun i : Fin b.length =>
        ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ X) := by
      intro i hi
      have hnot := (Finset.mem_sdiff.mp hi).2
      have hex : ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ X := by
        by_contra hall; push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩
    have hJbad_le : J_bad.card ≤ X.card :=
      le_trans (Finset.card_le_card hJbad_sub) (stars_touching_le_card cB X)
    have hJg_card : (b.drop X.card).length ≤ J_good.card := by
      have h1 : J_bad.card + J_good.card = b.length := by
        simpa [J_bad] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_good)
      rw [List.length_drop]; omega
    exact isContained_drop_of_good_stars hb cB X.card J_good hJg_card (fun i hi l => by
      have hBadj : B.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      have h0X : cB ⟨i, 0⟩ ∉ X := (Finset.mem_filter.mp hi).2 0
      have hlX : cB ⟨i, l.succ⟩ ∉ X := (Finset.mem_filter.mp hi).2 l.succ
      exact ⟨⟨hBadj.1, h0X, hlX⟩, hBadj.2⟩)

private lemma delIntEdgesList_deleteVertsEdges_eq {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) :
    delIntEdgesList (deleteVertsEdges G X) Ks = deleteVertsEdges (delIntEdgesList G Ks) X := by
  ext u v
  simp only [delIntEdgesList_adj_iff, deleteVertsEdges]
  tauto

private lemma degree_delIntEdgesList_deleteVertsEdges_le {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) (v : Fin N) :
    (delIntEdgesList (deleteVertsEdges G X) Ks).degree v ≤ (delIntEdgesList G Ks).degree v := by
  rw [← (delIntEdgesList (deleteVertsEdges G X) Ks).card_neighborFinset_eq_degree,
      ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
  refine Finset.card_le_card (fun w hw => ?_)
  rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
  exact ⟨hw.1.1, hw.2⟩

/-- Symmetric `U-4.3`: if `a'` does NOT fit in `K*` and `2 ≤ h`, `1 ≤ countGe b' h`, then
`a'.length + countGe b' h ≤ starPackCap a' K*.card + 1 + tauAB H 0 (h - 1)`. -/
theorem caseII_u43_m_obstruction_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (hb'_h : 1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) h)
    (hnot : K_star.card < excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) +
      2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    a'.length + countGe b' h ≤ starPackCap a' K_star.card + 1 + tauAB H 0 (h - 1) := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hb'_pos : 1 ≤ b'.length := by
    have h1 : countGe b' h ≤ b'.length := by
      rw [countGe_eq_card_fin]
      simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => h ≤ b'[i]))
    have h2 : 1 ≤ countGe b' h := hb'_h
    omega
  have hXb : X.card < b.length := by
    dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega
  set G₁ := deleteVertsEdges G X
  set b₁ := b.drop X.card
  have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
  have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
    arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
  have hsdiff : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
    dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, add_comm]
  have hres := u43_m_obstruction hb₁_val ha hArr1 hK (Ks₁ := Ks₂) Finset.sdiff_subset
    (X := ∅) hh (by rw [hb₁_drop]; exact hb'_h) (by rw [hsdiff]; simpa using hnot)
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    rw [delIntEdgesList_deleteVertsEdges_eq]
    ext u v; simp [H, deleteVertsEdges]
  dsimp only at hres
  rw [hsdiff, hb₁_drop, hH_eq, Finset.card_empty, add_zero, tauAB_comm] at hres
  change a'.length + countGe b' h ≤ starPackCap a' K_star.card + 1 + tauAB H 0 (h - 1)
  change countGe b' h + a'.length ≤ starPackCap a' K_star.card + 1 + tauAB H 0 (h - 1) at hres
  omega

/-- Symmetric Lemma 4.3 `(u - 1, v - 1)` obstruction (Blue side `v ≥ 2, y_v > q_v`). -/
theorem caseII_lemma43_q_obstruction_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 1 ≤ u) (hv : 2 ≤ v)
    (ha'_u : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hgt : gap2Q (K_star.card / 2) bstar v <
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤ gap2Q (K_star.card / 2) bstar v + 1 + tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hb'_pos : 1 ≤ b'.length := by
    have h1 : countGe b' v ≤ b'.length := by
      rw [countGe_eq_card_fin]
      simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => v ≤ b'[i]))
    have h2 : gap2Q (K_star.card / 2) bstar v < countGe b' v := hgt
    omega
  have hXb : X.card < b.length := by
    dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega
  set G₁ := deleteVertsEdges G X
  set b₁ := b.drop X.card
  have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
  have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
    arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
  have hsdiff : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
    dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, add_comm]
  have hbstar1 : ∑ x ∈ K_star, (delIntEdgesList G₁ Ks).degree x ≤ bstar :=
    le_trans (Finset.sum_le_sum (fun x _ => degree_delIntEdgesList_deleteVertsEdges_le G Ks X x)) hbstar
  have hres := lemma43_q_obstruction hb₁_val ha hArr1 hK (Ks₁ := Ks₂) Finset.sdiff_subset
    (X := ∅) hbstar1 hv hu (by rw [hb₁_drop]; exact hgt) (by rw [hsdiff]; simpa using ha'_u)
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    rw [delIntEdgesList_deleteVertsEdges_eq]
    ext x y; simp [H, deleteVertsEdges]
  dsimp only at hres
  rw [hsdiff, hb₁_drop, hH_eq, Finset.card_empty, add_zero, tauAB_comm] at hres
  change countGe b' v + countGe a' u ≤ gap2Q (K_star.card / 2) bstar v + 1 + tauAB H (u - 1) (v - 1) at hres
  omega

/-- Symmetric `ISO-TAU`: if `b'` fits in `K*` and `2 ≤ h`, then
`countGe a' h ≤ p_b + tauAB H (h - 1) 0`. -/
theorem caseII_iso_tau_bound_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hfit : excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let p_b := K_star.card + 1 - (excessSum b' + 2 * b'.length)
    countGe a' h ≤ p_b + tauAB H (h - 1) 0 := by
  intro W₁ W₂ a' b' H p_b
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hXb : X.card < b.length := by
    have h1 : 1 ≤ b'.length := hb'_pos
    dsimp only [b'] at h1; rw [List.length_drop] at h1; omega
  set G₁ := deleteVertsEdges G X
  set b₁ := b.drop X.card
  have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
  have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
    arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
  have hsdiff : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
    dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, add_comm]
  have hres := iso_tau_bound hb₁_val ha hArr1 hK (Ks₁ := Ks₂) Finset.sdiff_subset
    (X := ∅) hh (by rw [hb₁_drop]; exact hb'_pos) (by rw [hb₁_drop]; exact hfit)
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    rw [delIntEdgesList_deleteVertsEdges_eq]
    ext x y; simp [H, deleteVertsEdges]
  dsimp only at hres
  rw [hsdiff, hb₁_drop, hH_eq, Finset.card_empty, add_zero, tauAB_comm] at hres
  exact hres

/-! ### `gap2Q` Arithmetic Helpers & `exactRemQK` Layer Monotonicity -/

/-- For every `LovaszComp` with `3 ≤ w`, `3 * bstar < 2 * w`, and `2 ≤ u`,
`gap2Q w bstar u + 1 ≤ w` (strictly less than `w`!). -/
lemma gap2Q_lt_w {w bstar u : ℕ} (hw : 3 ≤ w) (hb : 3 * bstar < 2 * w) (hu : 2 ≤ u) :
    gap2Q w bstar u + 1 ≤ w := by
  have h1 : (u + 1) * gap2Q w bstar u ≤ 2 * w + 1 + bstar := by
    unfold gap2Q; rw [mul_comm]; exact Nat.div_mul_le_self (2 * w + 1 + bstar) (u + 1)
  have h2 : 3 * gap2Q w bstar u ≤ (u + 1) * gap2Q w bstar u :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Every layer of `shiftFam n (exactRemQK m w* b* k) (d + Δ_rest) S_rest k` is `≤ layerW F h`. -/
lemma layerW_exactRemQK_blue_le {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k Δ_rest w bstar : ℕ} {S S_rest : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hS_rest : ∀ z ∈ S_rest, ∃ x ∈ S, x ≤ z ∧ z - x ≤ Δ_rest)
    (hmt_pos : 1 ≤ exactRemQKCount m w bstar k 1)
    {h : ℕ} (hh : 1 ≤ h) :
    layerW (shiftFam n (exactRemQK m w bstar k) (d + Δ_rest) S_rest k) h ≤
      layerW (shiftFam n m d S k) h := by
  set mt := exactRemQK m w bstar k
  have hmt_val : IsValidSeq mt := isValidSeq_exactRemQK m w bstar k hmt_pos
  have hF_val := isValidFam_shiftFam hn hm d S k
  have hFrem_val := isValidFam_shiftFam hn hmt_val (d + Δ_rest) S_rest k
  rw [layerW_eq_sup_singleton hFrem_val h hh]
  refine Finset.sup_le (fun ⟨p1, p2⟩ hp => ?_)
  by_cases h0 : layerW ({(p1, p2)} : Finset (List ℕ × List ℕ)) h = 0
  · omega
  have hp_pos : 1 ≤ layerW ({(p1, p2)} : Finset (List ℕ × List ℕ)) h := by omega
  obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved (hFrem_val (p1, p2) hp).1 (hFrem_val (p1, p2) hp).2 (h := h) hh hp_pos
  dsimp only at hAu hBv hWeq
  obtain ⟨_, z, hz, c, hc, hp1, hp2⟩ := mem_shiftFam_iff.mp hp
  dsimp only at hp1 hp2
  obtain ⟨x, hxS, hxz, hzx⟩ := hS_rest z hz
  have hxd := hS x hxS
  set a0 := dropSeqIter (n.drop x) c
  set b0 := dropSeqIter (m.drop (d - x)) (k - c)
  have hle_a : countGe p1 u ≤ countGe a0 u := by
    rw [hp1, caseII_countGe_dropSeqIter _ c u hu1, caseII_countGe_dropSeqIter _ c u hu1,
        ns_countGe_drop_antitone hn.2.2, ns_countGe_drop_antitone hn.2.2]
    omega
  have hle_b : countGe p2 v ≤ countGe b0 v := by
    rw [hp2, caseII_countGe_dropSeqIter _ (k - c) v hv1, caseII_countGe_dropSeqIter _ (k - c) v hv1,
        ns_countGe_drop_antitone hmt_val.2.2, ns_countGe_drop_antitone hm.2.2,
        countGe_exactRemQK m w bstar k (by omega)]
    have hle1 := exactRemQKCount_le_countGe m w bstar k (v + (k - c))
    omega
  have ha0_ne : a0 ≠ [] := by
    intro hnil; have : countGe a0 u = 0 := by rw [hnil]; simp [countGe]
    omega
  have hb0_ne : b0 ≠ [] := by
    intro hnil; have : countGe b0 v = 0 := by rw [hnil]; simp [countGe]
    omega
  have hmem0 : (a0, b0) ∈ shiftFam n m d S k := by
    rw [mem_shiftFam_iff]; exact ⟨⟨ha0_ne, hb0_ne⟩, x, hxS, c, hc, rfl, rfl⟩
  rw [hWeq, layerW_eq_sup_singleton hF_val h hh]
  refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h) hmem0)
  have hge := layerW_singleton_ge_of_countGe (hF_val (a0, b0) hmem0).1 (hF_val (a0, b0) hmem0).2
    (show 1 ≤ countGe a0 u by omega) (show 1 ≤ countGe b0 v by omega)
  dsimp only at hge
  have huv' : u + v - 1 = h := by omega
  rw [huv'] at hge; omega

end Erdos561
