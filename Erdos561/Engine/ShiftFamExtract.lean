module

public import Erdos561.Step3.Step3Closure
public import Erdos561.Engine.ShiftFam

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Top-Layer Achiever, Mixed `k ≥ 1` Lift, & Theorem 5.2 (`k` Collapse in Gap 3) -/

/-- General valid-family `D ∈ {3, 4}` no-`(3+, 3+)` lemma. -/
theorem no_b1_D3_D4_of_arrows_fam {N D : ℕ} (hD : D = 3 ∨ D = 4) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hG : ArrowsFam G F)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) :
    ∀ p ∈ F, ∀ (h1 : 0 < p.1.length) (h2 : 0 < p.2.length),
      p.1[0]'h1 + p.2[0]'h2 = D + 2 → ¬ (3 ≤ p.1[0]'h1 ∧ 3 ≤ p.2[0]'h2) := by
  intro p hp h1 h2 hsum ⟨hx, hy⟩
  have h4 : D = 4 ∧ p.1[0]'h1 = 3 ∧ p.2[0]'h2 = 3 := by omega
  rcases h4 with ⟨rfl, hx3, hy3⟩
  have hAu : 1 ≤ countGe p.1 3 := by
    rw [countGe_eq_card_fin]
    exact Finset.card_pos.mpr ⟨⟨0, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  have hBv : 1 ≤ countGe p.2 3 := by
    rw [countGe_eq_card_fin]
    exact Finset.card_pos.mpr ⟨⟨0, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  have htau := tauAB_ge_of_arrows (hG p hp) (u := 3) (v := 3) (by omega) (by omega) hAu hBv
  have hcol : HasABColoring G 2 2 :=
    hasABColoring_even_even G 1 1 (fun v => by have := hdeg v; linarith)
  have h0 : tauAB G 2 2 = 0 := by
    have hle : tauAB G 2 2 ≤ (∅ : Finset (Fin N)).card := by
      apply tauAB_le_of_coloring; simpa [deleteVertsEdges] using hcol
    simp at hle; exact hle
  change countGe p.1 3 + countGe p.2 3 - 1 ≤ tauAB G 2 2 at htau
  omega

/-- General valid-family top-layer achiever extraction. -/
theorem exists_top_layer_achiever_fam {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (hell : ellFam F 2 = D + 1) (hdeg : ∀ v : Fin N, G.degree v ≤ D) :
    ∃ (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ F),
      let ha := isValidSeq_length_pos (hF _ hmem).1
      let hb := isValidSeq_length_pos (hF _ hmem).2
      a_top[0]'ha + b_top[0]'hb = D + 2 ∧
      2 ≤ a_top[0]'ha ∧ a_top[0]'ha ≤ D ∧
      2 ≤ b_top[0]'hb ∧ b_top[0]'hb ≤ D ∧
      layerW F (D + 1) ≤ countGe a_top (a_top[0]'ha) + countGe b_top (b_top[0]'hb) - 1 ∧
      layerW F (D + 1) ≤ tauAB G (a_top[0]'ha - 1) (b_top[0]'hb - 1) := by
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ellFam F 2 = 0 := by simp [hemp, ellFam]
    omega
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup F hFne (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (D + 1))
  rcases p with ⟨a_top, b_top⟩
  have hW_eq : layerW F (D + 1) = layerW ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) (D + 1) := by
    rw [layerW_eq_sup_singleton hF (D + 1) (by omega), hpmax]
  have hW_pos : 1 ≤ layerW F (D + 1) := by
    obtain ⟨q, hq⟩ := hFne
    have h1 := isValidSeq_length_pos (hF q hq).1; have h2 := isValidSeq_length_pos (hF q hq).2
    have hle := Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hq
    change q.1.length + q.2.length - 1 ≤ lenFam F at hle
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
  have ha_v : IsValidSeq a_top := (hF (a_top, b_top) hp).1
  have hb_v : IsValidSeq b_top := (hF (a_top, b_top) hp).2
  have ha := isValidSeq_length_pos ha_v; have hb := isValidSeq_length_pos hb_v
  obtain ⟨haD, hbD⟩ := head_le_of_arrows_deg_le ha_v hb_v hdeg (hG (a_top, b_top) hp)
  have hsum_le : a_top[0]'ha + b_top[0]'hb ≤ D + 2 := by
    have hle : ellPair a_top b_top 2 ≤ ellFam F 2 :=
      Finset.le_sup (f := fun r : List ℕ × List ℕ => ellPair r.1 r.2 2) hp
    have hge : a_top[0]'ha + b_top[0]'hb - 1 ≤ ellPair a_top b_top 2 :=
      le_ell_of_add (n := fun i => a_top[i]) (m := fun j => b_top[j]) ⟨0, ha⟩ ⟨0, hb⟩ rfl
    omega
  obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved ha_v hb_v (by omega) (hW_eq ▸ hW_pos)
  have hu_le : u ≤ a_top[0]'ha := by
    have hAu' := countGe_eq_card_fin a_top u ▸ hAu
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hAu'
    exact le_trans (Finset.mem_filter.mp hi).2
      (isValidSeq_antitone ha_v (show (⟨0, ha⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hv_le : v ≤ b_top[0]'hb := by
    have hBv' := countGe_eq_card_fin b_top v ▸ hBv
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hBv'
    exact le_trans (Finset.mem_filter.mp hj).2
      (isValidSeq_antitone hb_v (show (⟨0, hb⟩ : Fin b_top.length) ≤ j from Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hsum : a_top[0]'ha + b_top[0]'hb = D + 2 := by omega
  have hu_eq : u = a_top[0]'ha := by omega
  have hv_eq : v = b_top[0]'hb := by omega
  subst hu_eq; subst hv_eq
  have htau := tauAB_ge_of_arrows (hG (a_top, b_top) hp) (by omega) (by omega) hAu hBv
  have hW_cg : layerW F (D + 1) ≤ countGe a_top (a_top[0]'ha) + countGe b_top (b_top[0]'hb) - 1 := by
    rw [hW_eq, hWeq]
  exact ⟨a_top, b_top, hp, hsum, by omega, haD, by omega, hbD, hW_cg, le_trans hW_cg htau⟩

private lemma sf_dropSeqIter_head {L : List ℕ} (hL : IsValidSeq L) (r : ℕ)
    (hne : dropSeqIter L r ≠ []) :
    (dropSeqIter L r)[0]'(List.length_pos_iff.mpr hne) = L[0]'(isValidSeq_length_pos hL) - r :=
  (dropSeqIter_getElem_eq hL.2.2 r 0 (List.length_pos_iff.mpr hne)).1

private lemma sf_dropSeqIter_ne_nil {L : List ℕ} (hL : IsValidSeq L) (r : ℕ)
    (hgt : r + 1 ≤ L[0]'(isValidSeq_length_pos hL)) : dropSeqIter L r ≠ [] :=
  List.length_pos_iff.mp (dropSeqIter_getElem_of_ge hL.2.2 r 0 (isValidSeq_length_pos hL) hgt)

private lemma sf_countGe_dropSeqIter (L : List ℕ) (r u : ℕ) (hu : 1 ≤ u) :
    countGe (dropSeqIter L r) u = countGe L (u + r) := by
  induction L with
  | nil => simp [dropSeqIter, countGe]
  | cons y ys ih =>
    unfold dropSeqIter countGe at ih ⊢
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases hy : r + 1 ≤ y
    · simp only [hy, ↓reduceIte, List.filter_cons]
      by_cases huy : u + r ≤ y
      · simp only [show u ≤ y - r by omega, huy, decide_true]; exact congrArg (· + 1) ih
      · simp only [show ¬ (u ≤ y - r) by omega, huy, decide_false]; exact ih
    · simp only [hy, ↓reduceIte, show ¬ (u + r ≤ y) by omega, decide_false]; exact ih

/-- **Mixed Branch I Elimination for `shiftFam` (`5 ≤ D, 1 ≤ k`)**:
From any `(2, D)` top-layer achiever in `shiftFam n m d S k`, produces a `(3, D - 1)` achiever
at the SAME `x ∈ S`! -/
theorem exists_b1_top_achiever_of_k_pos_shiftFam {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ} (hk : 1 ≤ k)
    {S : Finset ℕ} (hG : ArrowsFam G (shiftFam n m d S k))
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (a_star b_star : List ℕ) (hmem : (a_star, b_star) ∈ shiftFam n m d S k)
    (ha2 : a_star[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S k _ hmem).1) = 2)
    (hbD : b_star[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S k _ hmem).2) = D)
    (hW_le : layerW (shiftFam n m d S k) (D + 1) ≤ countGe a_star 2 + countGe b_star D - 1) :
    ∃ (a' b' : List ℕ) (hmem' : (a', b') ∈ shiftFam n m d S k),
      let ha' := isValidSeq_length_pos (isValidFam_shiftFam hn hm d S k _ hmem').1
      let hb' := isValidSeq_length_pos (isValidFam_shiftFam hn hm d S k _ hmem').2
      3 ≤ a'[0]'ha' ∧ 3 ≤ b'[0]'hb' ∧ a'[0]'ha' + b'[0]'hb' = D + 2 ∧
      layerW (shiftFam n m d S k) (D + 1) ≤ tauAB G (a'[0]'ha' - 1) (b'[0]'hb' - 1) := by
  set F := shiftFam n m d S k
  have hF := isValidFam_shiftFam hn hm d S k
  rcases mem_shiftFam_iff.mp hmem with ⟨⟨ha_ne, hb_ne⟩, x, hxS, c, hck, ha_eq, hb_eq⟩
  have hx_lt : x < n.length := by
    by_contra hge; push Not at hge
    exact ha_ne (by rw [ha_eq, List.drop_eq_nil_iff.mpr (by omega)]; rfl)
  have hdx_lt : d - x < m.length := by
    by_contra hge; push Not at hge
    exact hb_ne (by rw [hb_eq, List.drop_eq_nil_iff.mpr (by omega)]; rfl)
  have hn_d := isValidSeq_drop hn x hx_lt; have hm_d := isValidSeq_drop hm (d - x) hdx_lt
  have hnd_eq : (n.drop x)[0]'(isValidSeq_length_pos hn_d) = 2 + c := by
    have h1 := sf_dropSeqIter_head hn_d c (by rw [← ha_eq]; exact ha_ne)
    have h2 : a_star[0]'(isValidSeq_length_pos (hF _ hmem).1) =
        (dropSeqIter (n.drop x) c)[0]'(List.length_pos_iff.mpr (by rw [← ha_eq]; exact ha_ne)) := by congr 1
    omega
  have hmd_eq : (m.drop (d - x))[0]'(isValidSeq_length_pos hm_d) = D + (k - c) := by
    have h1 := sf_dropSeqIter_head hm_d (k - c) (by rw [← hb_eq]; exact hb_ne)
    have h2 : b_star[0]'(isValidSeq_length_pos (hF _ hmem).2) =
        (dropSeqIter (m.drop (d - x)) (k - c))[0]'(List.length_pos_iff.mpr (by rw [← hb_eq]; exact hb_ne)) := by congr 1
    omega
  have hc_eq : c = k := by
    by_contra hne
    have ha1_ne := sf_dropSeqIter_ne_nil hn_d (c + 1) (by omega)
    have hb1_ne := sf_dropSeqIter_ne_nil hm_d (k - (c + 1)) (by omega)
    let p1 := (dropSeqIter (n.drop x) (c + 1), dropSeqIter (m.drop (d - x)) (k - (c + 1)))
    have hp1 : p1 ∈ F := mem_shiftFam_iff.mpr ⟨⟨ha1_ne, hb1_ne⟩, x, hxS, c + 1, by omega, rfl, rfl⟩
    have hhd := (head_le_of_arrows_deg_le (hF p1 hp1).1 (hF p1 hp1).2 hdeg (hG p1 hp1)).2
    have h2 := sf_dropSeqIter_head hm_d (k - (c + 1)) hb1_ne
    change (dropSeqIter (m.drop (d - x)) (k - (c + 1)))[0]'_ ≤ D at hhd; omega
  rw [hc_eq] at hnd_eq hmd_eq ha_eq hb_eq
  have ha'_ne := sf_dropSeqIter_ne_nil hn_d (k - 1) (by omega)
  have hb'_ne := sf_dropSeqIter_ne_nil hm_d (k - (k - 1)) (by omega)
  let a' := dropSeqIter (n.drop x) (k - 1)
  let b' := dropSeqIter (m.drop (d - x)) (k - (k - 1))
  have hmem' : (a', b') ∈ F := mem_shiftFam_iff.mpr ⟨⟨ha'_ne, hb'_ne⟩, x, hxS, k - 1, by omega, rfl, rfl⟩
  have ha'0 : a'[0]'(isValidSeq_length_pos (hF _ hmem').1) = 3 := by
    have h1 := sf_dropSeqIter_head hn_d (k - 1) ha'_ne
    dsimp only [a'] at *; omega
  have hb'0 : b'[0]'(isValidSeq_length_pos (hF _ hmem').2) = D - 1 := by
    have h1 := sf_dropSeqIter_head hm_d (k - (k - 1)) hb'_ne
    dsimp only [b'] at *; omega
  have hca : countGe a' 3 = countGe a_star 2 := by
    dsimp only [a']
    change countGe (dropSeqIter (n.drop x) (k - 1)) 3 = countGe (a_star, b_star).1 2
    rw [ha_eq, sf_countGe_dropSeqIter _ _ _ (by omega), sf_countGe_dropSeqIter _ _ _ (by omega)]
    congr 1; omega
  have hcb : countGe b' (D - 1) = countGe b_star D := by
    dsimp only [b']
    change countGe (dropSeqIter (m.drop (d - x)) (k - (k - 1))) (D - 1) = countGe (a_star, b_star).2 D
    rw [hb_eq, sf_countGe_dropSeqIter _ _ _ (by omega), sf_countGe_dropSeqIter _ _ _ (by omega)]
    congr 1; omega
  have hAu : 1 ≤ countGe a' 3 := by
    rw [countGe_eq_card_fin]
    exact Finset.card_pos.mpr ⟨⟨0, isValidSeq_length_pos (hF _ hmem').1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 3 ≤ a'[0]'_; omega⟩⟩
  have hBv : 1 ≤ countGe b' (D - 1) := by
    rw [countGe_eq_card_fin]
    exact Finset.card_pos.mpr ⟨⟨0, isValidSeq_length_pos (hF _ hmem').2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change D - 1 ≤ b'[0]'_; omega⟩⟩
  have htau := tauAB_ge_of_arrows (hG (a', b') hmem') (u := 3) (v := D - 1) (by omega) (by omega) hAu hBv
  refine ⟨a', b', hmem', by omega, by omega, by omega, ?_⟩
  rw [ha'0, hb'0]
  have hsub1 : (3 : ℕ) - 1 = 2 := rfl
  have hsub2 : D - 1 - 1 = D - 2 := rfl
  rw [hsub1, hsub2]
  change layerW F (D + 1) ≤ tauAB G 2 (D - 2)
  change countGe a' 3 + countGe b' (D - 1) - 1 ≤ tauAB G (3 - 1) (D - 1 - 1) at htau
  rw [hsub1, hsub2] at htau
  omega

/-- **Theorem 5.2 (4-Line Automatic `k = 0` Collapse in Gap 3)**:
Under `hno_b1 ∨ k = 0` and a `(2, D)` top-layer achiever in `shiftFam n m d S k`:
- For ALL `D ≥ 4`: **`k = 0` ALWAYS!**
- For `D = 3`: **`k ≤ 1`**! -/
theorem shiftFam_gap3_k_collapse {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ} {S : Finset ℕ}
    (hG : ArrowsFam G (shiftFam n m d S k)) (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hno_or_k0 : (∀ p ∈ shiftFam n m d S k, ∀ (h1 : 0 < p.1.length) (h2 : 0 < p.2.length),
      p.1[0]'h1 + p.2[0]'h2 = D + 2 → ¬ (3 ≤ p.1[0]'h1 ∧ 3 ≤ p.2[0]'h2)) ∨ k = 0)
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S k)
    (ha2 : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S k _ hmem).1) = 2)
    (hbD : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S k _ hmem).2) = D) :
    (4 ≤ D → k = 0) ∧ (D = 3 → k ≤ 1) := by
  set F := shiftFam n m d S k
  have hF := isValidFam_shiftFam hn hm d S k
  rcases hno_or_k0 with hno_b1 | rfl
  · rcases mem_shiftFam_iff.mp hmem with ⟨⟨ha_ne, hb_ne⟩, x, hxS, c, hck, ha_eq, hb_eq⟩
    have hx_lt : x < n.length := by
      by_contra hge; push Not at hge
      exact ha_ne (by rw [ha_eq, List.drop_eq_nil_iff.mpr (by omega)]; rfl)
    have hdx_lt : d - x < m.length := by
      by_contra hge; push Not at hge
      exact hb_ne (by rw [hb_eq, List.drop_eq_nil_iff.mpr (by omega)]; rfl)
    have hn_d := isValidSeq_drop hn x hx_lt; have hm_d := isValidSeq_drop hm (d - x) hdx_lt
    have hnd_eq : (n.drop x)[0]'(isValidSeq_length_pos hn_d) = 2 + c := by
      have h1 := sf_dropSeqIter_head hn_d c (by rw [← ha_eq]; exact ha_ne)
      have h2 : a_top[0]'(isValidSeq_length_pos (hF _ hmem).1) =
          (dropSeqIter (n.drop x) c)[0]'(List.length_pos_iff.mpr (by rw [← ha_eq]; exact ha_ne)) := by congr 1
      omega
    have hmd_eq : (m.drop (d - x))[0]'(isValidSeq_length_pos hm_d) = D + (k - c) := by
      have h1 := sf_dropSeqIter_head hm_d (k - c) (by rw [← hb_eq]; exact hb_ne)
      have h2 : b_top[0]'(isValidSeq_length_pos (hF _ hmem).2) =
          (dropSeqIter (m.drop (d - x)) (k - c))[0]'(List.length_pos_iff.mpr (by rw [← hb_eq]; exact hb_ne)) := by congr 1
      omega
    have hc_eq : c = k := by
      by_contra hne
      have ha1_ne := sf_dropSeqIter_ne_nil hn_d (c + 1) (by omega)
      have hb1_ne := sf_dropSeqIter_ne_nil hm_d (k - (c + 1)) (by omega)
      let p1 := (dropSeqIter (n.drop x) (c + 1), dropSeqIter (m.drop (d - x)) (k - (c + 1)))
      have hp1 : p1 ∈ F := mem_shiftFam_iff.mpr ⟨⟨ha1_ne, hb1_ne⟩, x, hxS, c + 1, by omega, rfl, rfl⟩
      have hhd := (head_le_of_arrows_deg_le (hF p1 hp1).1 (hF p1 hp1).2 hdeg (hG p1 hp1)).2
      have h2 := sf_dropSeqIter_head hm_d (k - (c + 1)) hb1_ne
      change (dropSeqIter (m.drop (d - x)) (k - (c + 1)))[0]'_ ≤ D at hhd; omega
    constructor
    · intro hD4; by_contra hk0
      have ha'_ne := sf_dropSeqIter_ne_nil hn_d (k - 1) (by omega)
      have hb'_ne := sf_dropSeqIter_ne_nil hm_d (k - (k - 1)) (by omega)
      let p' := (dropSeqIter (n.drop x) (k - 1), dropSeqIter (m.drop (d - x)) (k - (k - 1)))
      have hp' : p' ∈ F := mem_shiftFam_iff.mpr ⟨⟨ha'_ne, hb'_ne⟩, x, hxS, k - 1, by omega, rfl, rfl⟩
      have h1' := sf_dropSeqIter_head hn_d (k - 1) ha'_ne
      have h2' := sf_dropSeqIter_head hm_d (k - (k - 1)) hb'_ne
      exact hno_b1 p' hp' (isValidSeq_length_pos (hF _ hp').1) (isValidSeq_length_pos (hF _ hp').2)
        (by dsimp [p']; omega) ⟨by dsimp [p']; omega, by dsimp [p']; omega⟩
    · intro hD3; subst hD3; by_contra hk2
      have ha'_ne := sf_dropSeqIter_ne_nil hn_d (k - 2) (by omega)
      have hb'_ne := sf_dropSeqIter_ne_nil hm_d (k - (k - 2)) (by omega)
      let p' := (dropSeqIter (n.drop x) (k - 2), dropSeqIter (m.drop (d - x)) (k - (k - 2)))
      have hp' : p' ∈ F := mem_shiftFam_iff.mpr ⟨⟨ha'_ne, hb'_ne⟩, x, hxS, k - 2, by omega, rfl, rfl⟩
      have hhd := (head_le_of_arrows_deg_le (hF p' hp').1 (hF p' hp').2 hdeg (hG p' hp')).1
      have h1' := sf_dropSeqIter_head hn_d (k - 2) ha'_ne
      change (dropSeqIter (n.drop x) (k - 2))[0]'_ ≤ 3 at hhd; omega
  · exact ⟨fun _ => rfl, fun _ => Nat.zero_le 1⟩

/-! ### 2. Achievable Shift Set, Extraction, Gap 1 Closure, & Gap Partition -/

/-- Exact achievable subset-sum set `A(Ks, X) = {∑_{K ∈ Ks_R} (K.card / 2) + r₁ | Ks_R ⊆ Ks, r₁ ≤ |X|}`. -/
def achievableSet {N : ℕ} (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) : Finset ℕ :=
  finsetAdd (Ks.toFinset.powerset.image (fun Ks_R => ∑ K ∈ Ks_R, K.card / 2))
    (Finset.range (X.card + 1))

lemma mem_achievableSet_iff {N : ℕ} {Ks : List (Finset (Fin N))} {X : Finset (Fin N)} {w : ℕ} :
    w ∈ achievableSet Ks X ↔
      ∃ Ks_R ⊆ Ks.toFinset, ∃ r₁ ≤ X.card, (∑ K ∈ Ks_R, K.card / 2) + r₁ = w := by
  unfold achievableSet
  simp only [mem_finsetAdd_iff, Finset.mem_image, Finset.mem_powerset, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨Ks_R, hsub, rfl⟩, r₁, hr₁, rfl⟩; exact ⟨Ks_R, hsub, r₁, by omega, rfl⟩
  · rintro ⟨Ks_R, hsub, r₁, hr₁, rfl⟩; exact ⟨_, ⟨Ks_R, hsub, rfl⟩, r₁, by omega, rfl⟩

lemma achievableSet_le_delta {N : ℕ} {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    {X : Finset (Fin N)} {w : ℕ} (hw : w ∈ achievableSet Ks X) :
    w ≤ (Ks.map (fun K => K.card / 2)).sum + X.card := by
  rcases mem_achievableSet_iff.mp hw with ⟨Ks_R, hsub, r₁, hr₁, rfl⟩
  have hle : ∑ K ∈ Ks_R, K.card / 2 ≤ ∑ K ∈ Ks.toFinset, K.card / 2 :=
    Finset.sum_le_sum_of_subset hsub
  rw [List.sum_toFinset _ hnd] at hle; omega

/-- **Universal `shiftFam` Extraction**: Deleting `(Ks, X)` from `G` leaves
`H := deleteVertsEdges (delIntEdgesList G Ks) X` arrowing
`shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) k`! -/
theorem arrowsFam_shiftFam_of_oddDegD_extract {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (X : Finset (Fin N)) :
    let Δ := (Ks.map (fun K => K.card / 2)).sum + X.card
    ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X)
      (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) k) := by
  intro Δ p hp
  rcases mem_shiftFam_iff.mp hp with ⟨⟨hne1, hne2⟩, x', hx', c, hc, hp1, hp2⟩
  rcases mem_finsetAdd_iff.mp hx' with ⟨x₀, hx₀S, w, hwA, rfl⟩
  rcases mem_achievableSet_iff.mp hwA with ⟨Ks_R, hKsR_sub, r₁, hr₁X, rfl⟩
  have hx₀d := hS x₀ hx₀S
  have hsum_all : ∑ K ∈ Ks_R, K.card / 2 + ∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2 =
      (Ks.map (fun K => K.card / 2)).sum := by
    rw [add_comm, Finset.sum_sdiff hKsR_sub, List.sum_toFinset _ hnd]
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq hr₁X
  have hXB_card : (X \ X_R).card = X.card - r₁ := by rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
  set rR := (∑ K ∈ Ks_R, K.card / 2) + X_R.card
  set rB := (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) + (X \ X_R).card
  set a := dropSeqIter (n.drop x₀) c
  set b := dropSeqIter (m.drop (d - x₀)) (k - c)
  have hp1_eq : p.1 = a.drop rR := by
    dsimp only [a, rR]
    rw [hp1, ← dropSeqIter_drop_comm hn.2.2, ← dropSeqIter_drop_comm hn.2.2 (x := x₀), List.drop_drop]
    congr 2; omega
  have hp2_eq : p.2 = b.drop rB := by
    dsimp only [b, rB]
    rw [hp2, ← dropSeqIter_drop_comm hm.2.2, ← dropSeqIter_drop_comm hm.2.2 (x := d - x₀), List.drop_drop]
    congr 2; omega
  have hrR_lt : rR < a.length := by
    by_contra hge; push Not at hge
    exact hne1 (by rw [hp1_eq, List.drop_eq_nil_iff]; omega)
  have hrB_lt : rB < b.length := by
    by_contra hge; push Not at hge
    exact hne2 (by rw [hp2_eq, List.drop_eq_nil_iff]; omega)
  have ha_ne : a ≠ [] := List.length_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hrR_lt)
  have hb_ne : b ≠ [] := List.length_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hrB_lt)
  have hq_mem : (a, b) ∈ shiftFam n m d S k :=
    mem_shiftFam_iff.mpr ⟨⟨ha_ne, hb_ne⟩, x₀, hx₀S, c, hc, rfl, rfl⟩
  have hqa : IsValidSeq a := (isValidFam_shiftFam hn hm d S k (a, b) hq_mem).1
  have hqb : IsValidSeq b := (isValidFam_shiftFam hn hm d S k (a, b) hq_mem).2
  have hres := arrows_of_comp_bipartition hqa hqb (hG (a, b) hq_mem) Ks hdisj X Ks_R hKsR_sub X_R hXR_sub hrR_lt hrB_lt
  rcases p with ⟨p1, p2⟩
  dsimp only at hp1_eq hp2_eq ⊢
  rw [hp1_eq, hp2_eq]; exact hres

private lemma sf_greedy_pack_finset {α : Type*} [DecidableEq α] (f : α → ℕ)
    (T : Finset α) (r : ℕ) (target : ℕ)
    (hmax : ∀ x ∈ T, f x ≤ r + 1) (htarget : target ≤ (∑ x ∈ T, f x) + r) :
    ∃ A ⊆ T, ∑ x ∈ A, f x ≤ target ∧ target ≤ (∑ x ∈ A, f x) + r := by
  induction T using Finset.induction_on generalizing target with
  | empty => exact ⟨∅, Finset.Subset.refl _, Nat.zero_le _, by simpa using htarget⟩
  | @insert a s ha ih =>
    have hsum_ins : ∑ x ∈ insert a s, f x = f a + ∑ x ∈ s, f x := Finset.sum_insert ha
    have hmax_s : ∀ x ∈ s, f x ≤ r + 1 := fun x hx => hmax x (Finset.mem_insert_of_mem hx)
    by_cases hfa : f a ≤ target
    · obtain ⟨A, hAs, hle, hge⟩ := ih (target - f a) hmax_s (by omega)
      have ha_notA : a ∉ A := fun h => ha (hAs h)
      exact ⟨insert a A, Finset.insert_subset_insert a hAs,
        by rw [Finset.sum_insert ha_notA]; omega, by rw [Finset.sum_insert ha_notA]; omega⟩
    · have hfa_le := hmax a (Finset.mem_insert_self a s)
      exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp; omega⟩

lemma achievableSet_eq_range_of_hshift {N : ℕ} (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (X : Finset (Fin N))
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    achievableSet Ks X = Finset.range ((Ks.map (fun K => K.card / 2)).sum + X.card + 1) := by
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set r := X.card
  have hsum_finset : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := List.sum_toFinset _ hnd
  ext w; rw [mem_achievableSet_iff, Finset.mem_range]
  constructor
  · rintro ⟨Ks_R, hsub, r₁, hr₁, rfl⟩
    have := achievableSet_le_delta hnd (mem_achievableSet_iff.mpr ⟨Ks_R, hsub, r₁, hr₁, rfl⟩); omega
  · intro hw
    have hex : ∃ Ks_R ⊆ Ks.toFinset, ∑ K ∈ Ks_R, K.card / 2 ≤ w ∧ w ≤ (∑ K ∈ Ks_R, K.card / 2) + r := by
      rcases hshift with hw1 | ⟨K₁, hK₁, h2w1, hw2⟩
      · exact sf_greedy_pack_finset (fun K => K.card / 2) Ks.toFinset r w
          (fun K hK => hw1 K (List.mem_toFinset.mp hK)) (by rw [hsum_finset]; omega)
      · have hK₁_mem : K₁ ∈ Ks.toFinset := List.mem_toFinset.mpr hK₁
        have hrest_sum : K₁.card / 2 + ∑ K ∈ Ks.toFinset.erase K₁, K.card / 2 = w_tot := by
          rw [Finset.add_sum_erase _ (fun K : Finset (Fin N) => K.card / 2) hK₁_mem, hsum_finset]
        by_cases hw_ge : K₁.card / 2 ≤ w
        · obtain ⟨S₁, hS₁, hle, hge⟩ := sf_greedy_pack_finset (fun K => K.card / 2) (Ks.toFinset.erase K₁)
            r (w - K₁.card / 2)
            (fun K hK => hw2 K (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK)) (Finset.ne_of_mem_erase hK))
            (by omega)
          have hnot : K₁ ∉ S₁ := fun h => (Finset.notMem_erase K₁ Ks.toFinset) (hS₁ h)
          exact ⟨insert K₁ S₁, Finset.insert_subset hK₁_mem (Subset.trans hS₁ (Finset.erase_subset _ _)),
            by rw [Finset.sum_insert hnot]; omega, by rw [Finset.sum_insert hnot]; omega⟩
        · set w2 := w_tot + r - w
          obtain ⟨S₂, hS₂, hle, hge⟩ := sf_greedy_pack_finset (fun K => K.card / 2) (Ks.toFinset.erase K₁)
            r (w2 - K₁.card / 2)
            (fun K hK => hw2 K (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK)) (Finset.ne_of_mem_erase hK))
            (by omega)
          have hnot : K₁ ∉ S₂ := fun h => (Finset.notMem_erase K₁ Ks.toFinset) (hS₂ h)
          set Ks_B := insert K₁ S₂
          have hKsB : Ks_B ⊆ Ks.toFinset := Finset.insert_subset hK₁_mem (Subset.trans hS₂ (Finset.erase_subset _ _))
          have hsum_B : ∑ K ∈ Ks_B, K.card / 2 = K₁.card / 2 + ∑ K ∈ S₂, K.card / 2 := Finset.sum_insert hnot
          have hsum_R : ∑ K ∈ Ks.toFinset \ Ks_B, K.card / 2 + ∑ K ∈ Ks_B, K.card / 2 = w_tot := by
            rw [Finset.sum_sdiff hKsB, hsum_finset]
          exact ⟨Ks.toFinset \ Ks_B, Finset.sdiff_subset, by omega, by omega⟩
    obtain ⟨Ks_R, hsub, hle, hge⟩ := hex
    exact ⟨Ks_R, hsub, w - ∑ K ∈ Ks_R, K.card / 2, by omega, by omega⟩

/-- Bounded-offset strong induction hypothesis for `shiftFam n m d S k` (`k ≤ k_max`).
At `k_max = 0` (`IH_shift_k0`), this requires ONLY `k = 0`, while seamlessly supporting
both same-`k` recursive shifts (`le_rfl`) and singleton shifts (`Nat.zero_le k_max`). -/
def IH_shift_le (k_max L_bound : ℕ) : Prop :=
  ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d k : ℕ} {S : Finset ℕ},
    k ≤ k_max →
    IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
    ArrowsFam G (shiftFam n m d S k) →
    targetLFam (shiftFam n m d S k) < L_bound →
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard

/-- If the source offsets already fill the holes in the achievable component
shifts, the residual family has the same target as the full shift. -/
theorem shiftFam_close_of_full_effective_shifts {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_le : layerW (shiftFam n m d S k) (D + 1) ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (full : let Δ := (Ks.map (fun K => K.card/2)).sum+X.card
      shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) k =
        shiftFam n m (d+Δ) (finsetAdd S (range (Δ+1))) k) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S k
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  have hw_pos : 1 ≤ w_tot := by
    cases Ks with
    | nil => exact absurd rfl hKne
    | cons K L => simp only [w_tot, List.map_cons, List.sum_cons]; have := (hcomp K (List.mem_cons_self ..)).hge; omega
  have hArrH : ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X)
      (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) := by
    have h := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
    dsimp only at h
    dsimp only at full
    rw [full, hw_eq] at h
    exact h
  have hS' : ∀ z ∈ finsetAdd S (Finset.range (Δ + 1)), z ≤ d + Δ := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := Finset.mem_range.mp hw; omega
  have hL_shift : targetLFam (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) =
      ∑ h ∈ Finset.Icc 1 (D + 1), (layerW F h - Δ) := by
    have h := targetLFam_shiftFam_full_shift hn hm d k hS Δ
    change targetLFam (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) =
      ∑ h ∈ Finset.Icc 1 (ellFam F 2), (layerW F h - Δ) at h
    rw [hell] at h; exact h
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ellFam F 2 = 0 := by simp [hemp, ellFam]
    omega
  have hW1_pos : 1 ≤ layerW F 1 := by
    obtain ⟨p, hp⟩ := hFne
    have hF := isValidFam_shiftFam hn hm d S k
    have h1 := isValidSeq_length_pos (hF p hp).1; have h2 := isValidSeq_length_pos (hF p hp).2
    have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
    change p.1.length + p.2.length - 1 ≤ lenFam F at hle
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
  have hsum_add : (∑ h ∈ Finset.Icc 1 (D + 1), (layerW F h - Δ)) +
      (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ) = targetLFam F := by
    rw [← Finset.sum_add_distrib, targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S k) hell]
    exact Finset.sum_congr rfl (fun _ _ => by dsimp only [F]; omega)
  have hmin1_pos : 1 ≤ ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ := by
    have hmem : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun h => min (layerW F h) Δ) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hlt : targetLFam (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) < targetLFam F := by omega
  have hH_lb := hIH le_rfl hn hm hS' hArrH hlt
  have hsum_le : ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ ≤ D * Δ + e_const := by
    have h1 := (sum_layerW_min_bounds (F := F) (D := D) (Δ := Δ) (by omega)).2
    have h2 : min (layerW F (D + 1)) Δ ≤ layerW F (D + 1) := min_le_left _ _
    omega
  have hDmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
  omega

/-- **Gap 1 Unconditional Closure for ALL `shiftFam`**:
Whenever `W_{D+1}(F) ≤ tauAB G 1 (D - 1)` and `hshift Ks X` holds, `targetLFam F ≤ G.edgeSet.ncard`! -/
theorem shiftFam_vd_shift_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift (targetLFam (shiftFam n m d S k)))
    (hW_tau : layerW (shiftFam n m d S k) (D + 1) ≤ tauAB G 1 (D - 1))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_tau : D * tauAB G 1 (D - 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  apply shiftFam_close_of_full_effective_shifts hD hn hm hS hG hell (fun _ => hIH) Ks hnd hdisj
    hKne hcomp he_del _ X he_X (by dsimp only; rw [achievableSet_eq_range_of_hshift Ks hnd X hshift])
  have upper := (Nat.mul_le_mul_left D hW_tau).trans he_tau
  have lower := Nat.mul_le_mul_right (layerW (shiftFam n m d S k) (D+1)) (show 2 ≤ D by omega)
  omega

/-- **Exact Gap Structure Lemma (Theorem 2.3)**:
If `¬ hshift Ks X`, then the maximum component `K* ∈ Ks` satisfies `X.card + 2 ≤ K*.card / 2`. -/
theorem exact_gap_structure {N : ℕ} (Ks : List (Finset (Fin N))) (hKne : Ks ≠ [])
    (X : Finset (Fin N))
    (hnonshift : ¬ ((∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1))) :
    ∃ K_star ∈ Ks, X.card + 2 ≤ K_star.card / 2 ∧
      ∀ K ∈ Ks, K.card / 2 ≤ K_star.card / 2 := by
  have hne : Ks.toFinset.Nonempty := by
    cases Ks with
    | nil => exact absurd rfl hKne
    | cons K _ => exact ⟨K, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
  obtain ⟨K_star, hK_mem, hK_max⟩ := Finset.exists_max_image Ks.toFinset (fun K => K.card / 2) hne
  refine ⟨K_star, List.mem_toFinset.mp hK_mem, ?_, fun K hK => hK_max K (List.mem_toFinset.mpr hK)⟩
  by_contra hlt; push Not at hlt
  apply hnonshift; left
  intro K hK; exact le_trans (hK_max K (List.mem_toFinset.mpr hK)) (by omega)

/-- **Gap Partition Extraction**: Given ANY missing value `t_val ∉ achievableSet Ks X` with
`t_val ≤ w_tot + X.card`, there exist `K* ∈ Ks` (`w* ≥ r + 2`) and `Ks₁ ⊆ Ks.toFinset.erase K*`
such that `W₁ + r < t_val < W₁ + w*`! -/
theorem exists_gap_partition_of_not_achievable {N : ℕ} (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (X : Finset (Fin N)) {t_val : ℕ}
    (hle : t_val ≤ (Ks.map (fun K => K.card / 2)).sum + X.card)
    (hnot : t_val ∉ achievableSet Ks X) :
    ∃ K_star ∈ Ks, ∃ Ks₁ ⊆ Ks.toFinset.erase K_star,
      let w_star := K_star.card / 2
      let W₁ := ∑ K ∈ Ks₁, K.card / 2
      X.card + 2 ≤ w_star ∧ W₁ + X.card < t_val ∧ t_val < W₁ + w_star := by
  set S_all := Ks.toFinset
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set cands := S_all.powerset.filter (fun A => ∑ K ∈ A, K.card / 2 ≤ t_val)
  have hcne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨Ks₁, hKs₁_mem, hKs₁_max⟩ := Finset.exists_max_image cands (fun A => ∑ K ∈ A, K.card / 2) hcne
  have hKs₁_sub : Ks₁ ⊆ S_all := Finset.mem_powerset.mp (Finset.mem_filter.mp hKs₁_mem).1
  have hW1_le : ∑ K ∈ Ks₁, K.card / 2 ≤ t_val := (Finset.mem_filter.mp hKs₁_mem).2
  have hW1_lt : (∑ K ∈ Ks₁, K.card / 2) + X.card < t_val := by
    by_contra hge; push Not at hge
    exact hnot (mem_achievableSet_iff.mpr ⟨Ks₁, hKs₁_sub, t_val - ∑ K ∈ Ks₁, K.card / 2, by omega, by omega⟩)
  have hsum_all : ∑ K ∈ S_all, K.card / 2 = w_tot := List.sum_toFinset _ hnd
  have hrem_ne : ((S_all \ Ks₁).filter (fun K => 1 ≤ K.card / 2)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∑ K ∈ S_all \ Ks₁, K.card / 2 = 0 := Finset.sum_eq_zero (fun K hK => by
      by_contra hne
      have hmem : K ∈ (S_all \ Ks₁).filter (fun K => 1 ≤ K.card / 2) :=
        Finset.mem_filter.mpr ⟨hK, by omega⟩
      rw [hemp] at hmem; simp at hmem)
    have hsplit : ∑ K ∈ S_all \ Ks₁, K.card / 2 + ∑ K ∈ Ks₁, K.card / 2 = w_tot := by
      rw [Finset.sum_sdiff hKs₁_sub, hsum_all]
    omega
  obtain ⟨K_star, hK_flt⟩ := hrem_ne
  have hK_rem := (Finset.mem_filter.mp hK_flt).1
  have hK_pos : 1 ≤ K_star.card / 2 := (Finset.mem_filter.mp hK_flt).2
  have hK_all : K_star ∈ S_all := (Finset.mem_sdiff.mp hK_rem).1
  have hK_not1 : K_star ∉ Ks₁ := (Finset.mem_sdiff.mp hK_rem).2
  have hgt : t_val < (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 := by
    by_contra hle'; push Not at hle'
    have hins_mem : insert K_star Ks₁ ∈ cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hK_all hKs₁_sub),
        by rw [Finset.sum_insert hK_not1]; omega⟩
    have hmax := hKs₁_max (insert K_star Ks₁) hins_mem
    rw [Finset.sum_insert hK_not1] at hmax
    omega
  exact ⟨K_star, List.mem_toFinset.mp hK_all, Ks₁,
    fun K hK => Finset.mem_erase.mpr ⟨fun hEq => hK_not1 (hEq ▸ hK), hKs₁_sub hK⟩,
    by omega, hW1_lt, hgt⟩

end Erdos561
