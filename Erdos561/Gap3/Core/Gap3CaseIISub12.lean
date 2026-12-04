module

public import Erdos561.Step3.NonShiftTools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma capped_greedy_peel_supported {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ d_hi) (M : ℕ) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (Us h_min).card ≤ M ∧
      (∀ v ∈ Us h_min, 1 ≤ H.degree v) ∧
      (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1),
        (Us h).card = M ∨ ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
      (∀ h₀ ∈ Finset.Icc h_min (d_hi + 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card) +
          (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) := by
  suffices ∀ k : ℕ, ∀ hm : ℕ, 2 ≤ hm → hm + k = d_hi + 1 →
      ∃ Us : ℕ → Finset (Fin N),
        Us (d_hi + 1) = ∅ ∧
        (Us hm).card ≤ M ∧
        (∀ v ∈ Us hm, 1 ≤ H.degree v) ∧
        (∀ h ∈ Finset.Icc hm d_hi, Us (h + 1) ⊆ Us h) ∧
        (∀ h ∈ Finset.Icc hm (d_hi + 1),
          (Us h).card = M ∨ ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
        (∀ h₀ ∈ Finset.Icc hm (d_hi + 1), (h₀ - 1) * (Us h₀).card +
          (∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card) + (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) by
    exact this (d_hi + 1 - h_min) h_min h1 (by omega)
  intro k
  induction k with
  | zero =>
    intro hm _ heq
    have hhm : hm = d_hi + 1 := by omega
    subst hhm
    refine ⟨fun _ => ∅, rfl, Nat.zero_le _, fun _ h => by simp at h, fun _ _ => Finset.Subset.rfl, fun h hh => Or.inr (fun v => ?_), ?_⟩
    · have hh_eq : h = d_hi + 1 := by have := Finset.mem_Icc.mp hh; omega
      subst hh_eq; rw [deleteVertsEdges_empty]; have := hHdeg v; omega
    · intro h₀ hh₀
      have hh₀_eq : h₀ = d_hi + 1 := by have := Finset.mem_Icc.mp hh₀; omega
      subst hh₀_eq
      rw [Finset.Icc_eq_empty (by omega : ¬ d_hi + 1 ≤ d_hi)]; simp [deleteVertsEdges_empty]
  | succ k ih =>
    intro hm h1 heq
    obtain ⟨Us', hUtop, hUleM, hUpos, hUmono, hUdeg, hUe⟩ := ih (hm + 1) (by omega) (by omega)
    set H_cur := deleteVertsEdges H (Us' (hm + 1))
    obtain ⟨U_step, hstep_le, hstep_pos, hstep_e, hstep_end⟩ :=
      greedy_peel_deg_ge H_cur (d_min := hm) (by omega) (M - (Us' (hm + 1)).card)
    have hdisj_step : Disjoint U_step (Us' (hm + 1)) := by
      refine Finset.disjoint_left.mpr (fun v hv1 hv2 => ?_)
      have hpos := hstep_pos v hv1
      have h0 : H_cur.degree v = 0 := by
        rw [← H_cur.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 hv2
      omega
    let Us : ℕ → Finset (Fin N) := fun h => if h = hm then U_step ∪ Us' (hm + 1) else Us' h
    have hdel_eq : deleteVertsEdges H (U_step ∪ Us' (hm + 1)) = deleteVertsEdges H_cur U_step := by
      ext x y; simp only [H_cur, deleteVertsEdges, Finset.mem_union, not_or]; tauto
    have hcard_hm : (Us hm).card = U_step.card + (Us' (hm + 1)).card := by
      simp only [Us, ↓reduceIte, Finset.card_union_of_disjoint hdisj_step]
    refine ⟨Us, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Us]; rw [if_neg (by omega)]; exact hUtop
    · omega
    · intro v hv
      simp only [Us, ↓reduceIte, Finset.mem_union] at hv
      exact hv.elim (fun h => (hstep_pos v h).trans (degree_le_of_le (deleteVertsEdges_le H _)))
        (hUpos v)
    · intro h hh
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = hm
      · subst hheq; dsimp only [Us]; rw [if_pos rfl, if_neg (by omega)]; exact Finset.subset_union_right
      · dsimp only [Us]; rw [if_neg hheq, if_neg (by omega)]
        exact hUmono h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩)
    · intro h hh
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = hm
      · subst hheq
        rcases hstep_end with hcard | hdeg
        · exact Or.inl (by omega)
        · refine Or.inr (fun v => ?_)
          have hEqG : deleteVertsEdges H (Us h) = deleteVertsEdges H_cur U_step := by
            simp only [Us, ↓reduceIte]; exact hdel_eq
          exact hEqG ▸ hdeg v
      · have hEqU : Us h = Us' h := by simp only [Us, hheq, ↓reduceIte]
        rw [hEqU]
        exact hUdeg h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩)
    · intro h₀ hh₀; have hh₀I := Finset.mem_Icc.mp hh₀
      by_cases hheq : h₀ = hm
      · subst hheq
        have hUe1 := hUe (h₀ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hsum_split : ∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card =
            (Us h₀).card + ∑ v ∈ Finset.Icc (h₀ + 1) d_hi, (Us' v).card := by
          rw [show Finset.Icc h₀ d_hi = insert h₀ (Finset.Icc (h₀ + 1) d_hi) by ext v; simp; omega,
              Finset.sum_insert (by simp)]
          congr 1; exact Finset.sum_congr rfl fun v hv => by
            have := (Finset.mem_Icc.mp hv).1; simp only [Us, show v ≠ h₀ by omega, ↓reduceIte]
        have hEqG : deleteVertsEdges H (Us h₀) = deleteVertsEdges H_cur U_step := by
          simp only [Us, ↓reduceIte]; exact hdel_eq
        rw [hsum_split, hEqG, hcard_hm]
        have hmul1 : (h₀ - 1) * (U_step.card + (Us' (h₀ + 1)).card) + (U_step.card + (Us' (h₀ + 1)).card) =
            h₀ * U_step.card + h₀ * (Us' (h₀ + 1)).card := by
          rw [← Nat.add_one_mul, show h₀ - 1 + 1 = h₀ by omega, Nat.mul_add]
        rw [show h₀ + 1 - 1 = h₀ by omega] at hUe1
        linarith only [hUe1, hstep_e, hmul1]
      · have hsum_eq : ∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card = ∑ v ∈ Finset.Icc h₀ d_hi, (Us' v).card :=
          Finset.sum_congr rfl fun v hv => by
            have := (Finset.mem_Icc.mp hv).1; simp only [Us, show v ≠ hm by omega, ↓reduceIte]
        simpa only [Us, hheq, ↓reduceIte, hsum_eq] using hUe h₀ (Finset.mem_Icc.mpr ⟨by omega, hh₀I.2⟩)

theorem capped_greedy_peel_all_cutoffs {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ d_hi) (M : ℕ) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (Us h_min).card ≤ M ∧
      (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1),
        (Us h).card = M ∨ ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
      (∀ h₀ ∈ Finset.Icc h_min (d_hi + 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card) +
          (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) := by
  obtain ⟨Us, top, cap, _, mono, deg, edges⟩ := capped_greedy_peel_supported H h1 hle hHdeg M
  exact ⟨Us, top, cap, mono, deg, edges⟩

lemma uncapped_greedy_peel_downwards {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1) (hHdeg : ∀ w : Fin N, H.degree w ≤ d_hi) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (∀ v ∈ Us h_min, 1 ≤ H.degree v) ∧
      (∀ v ∈ Finset.Icc h_min d_hi, Us (v + 1) ⊆ Us v) ∧
      (∀ v ∈ Finset.Icc h_min (d_hi + 1), ∀ w : Fin N, (deleteVertsEdges H (Us v)).degree w ≤ v - 1) ∧
      (∀ h₀ ∈ Finset.Icc h_min (d_hi + 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card) +
          (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) := by
  obtain ⟨Us, top, _, pos, mono, deg, bound⟩ := capped_greedy_peel_supported H h1 hle hHdeg (N + 1)
  refine ⟨Us, top, pos, mono, ?_, bound⟩
  intro v hv
  exact (deg v hv).resolve_left (by
    have le : (Us v).card ≤ N := (Finset.card_le_univ _).trans_eq (by simp)
    omega)

/-- Greedy downward degree peeling from `d_hi` down to `h_min`:
produces nested vertex sets `Us h` (`h_min ≤ h ≤ d_hi + 1`) with `Us (d_hi + 1) = ∅`,
every `u ∈ Us h_min` has `1 ≤ H.degree u`, `Δ(H - Us h) ≤ h - 1`, and
`(h_min - 1) * (Us h_min).card + ∑ h ∈ Icc h_min d_hi, (Us h).card + e(H - Us h_min) ≤ e(H)`. -/
lemma greedy_peel_downwards {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ d_hi) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (∀ u ∈ Us h_min, 1 ≤ H.degree u) ∧
      (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1), ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
      (h_min - 1) * (Us h_min).card + (∑ h ∈ Finset.Icc h_min d_hi, (Us h).card) +
        (deleteVertsEdges H (Us h_min)).edgeSet.ncard ≤ H.edgeSet.ncard := by
  obtain ⟨Us, top, pos, mono, deg, edges⟩ := uncapped_greedy_peel_downwards H h1 hle hHdeg
  exact ⟨Us, top, pos, mono, deg, edges h_min (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)⟩

private lemma bdry_pairs_le_bdryDef {N D : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) (K_star : Finset (Fin N)) :
    (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K_star ∧ p.2 ∉ K_star ∧ G.Adj p.1 p.2)).card ≤
      bdryDef G D K_star := by
  have hfib : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K_star ∧ p.2 ∉ K_star ∧ G.Adj p.1 p.2)).card =
      ∑ v ∈ K_star, (G.neighborFinset v \ K_star).card := by
    have hbi : Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K_star ∧ p.2 ∉ K_star ∧ G.Adj p.1 p.2) =
        K_star.biUnion (fun v => (G.neighborFinset v \ K_star).image (fun w => (v, w))) := by
      ext ⟨v, w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_sdiff, mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨hv, hw, hadj⟩; exact ⟨v, hv, w, ⟨hadj, hw⟩, rfl, rfl⟩
      · rintro ⟨v', hv', w', ⟨hadj, hw'⟩, rfl, rfl⟩; exact ⟨hv', hw', hadj⟩
    rw [hbi, Finset.card_biUnion (fun u _ v _ huv => Finset.disjoint_left.mpr (fun p hp1 hp2 => by
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact huv (congrArg Prod.fst hEq).symm))]
    refine Finset.sum_congr rfl (fun v _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h))
  rw [hfib]; unfold bdryDef degIn
  refine Finset.sum_le_sum (fun v _ => ?_)
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) K_star
  rw [G.card_neighborFinset_eq_degree] at hpart
  have heq : (K_star.filter (fun w => G.Adj v w)).card = (G.neighborFinset v ∩ K_star).card := by
    congr 1; ext w; simp [mem_neighborFinset, and_comm]
  have := hdeg v; omega

lemma kstar_forced_absorb_bound {N D h_min : ℕ}
    {G R : SimpleGraph (Fin N)} (hRG : R ≤ G) (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ h ∈ Finset.Icc h_min D,
      ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h)).degree v ≤ h - 1)
    {S_R : Finset (Fin N)}
    (hR_cov : ∀ x y, R.Adj x y →
      (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S_R ∩ X ∨ y ∈ S_R ∩ X ∨
      (deleteVertsEdges (delIntEdges G K_star) X).Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (ha_leD : ∀ i : Fin a.length, a[i] ≤ D)
    (c : (starForestL a).Copy R) :
    let starVerts : Fin a.length → Finset (Fin N) := fun i =>
      (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
    let I_K := (Finset.univ : Finset (Fin a.length)).filter
      (fun i => ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star)
    let I_S := (Finset.univ \ I_K).filter (fun i => ¬ Disjoint (starVerts i) S_R)
    let k_h : ℕ → ℕ := fun h => (I_K.filter (fun i => h ≤ a[i])).card
    I_S.card ≤ S_R.card ∧
    I_K.card ≤ K_star.card / 2 ∧
    2 * I_K.card + (∑ h ∈ Finset.Icc 2 D, k_h h) ≤ K_star.card + bdryDef G D K_star ∧
    (∀ h ∈ Finset.Icc h_min D, countGe a h ≤ k_h h + (S_R ∩ X).card + (Us h).card) := by
  intro starVerts I_K I_S k_h
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starVerts i) (starVerts j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun v hv1 hv2 => by
      rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨_, _, hEq⟩
      exact hij (Sigma.ext_iff.mp (c.injective hEq)).1.symm)
  have hhit_le : ∀ (T : Finset (Fin N)),
      ((Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T)).card ≤ T.card := fun T => by
    have hex : ∀ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T),
        ∃ v ∈ T, v ∈ starVerts i := fun i hi => by
      have hnd := (Finset.mem_filter.mp hi).2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨v, hv1, hv2⟩; exact ⟨v, hv2, hv1⟩
    choose f hfT hfSV using hex
    refine Finset.card_le_card_of_injOn
      (fun i => if hi : i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T)
        then f i hi else c ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi
        dsimp only; rw [dif_pos hi']; exact Finset.mem_coe.mpr (hfT i hi')) ?_
    intro i hi j hj hEq
    have hi' := Finset.mem_coe.mp hi; have hj' := Finset.mem_coe.mp hj
    dsimp only at hEq; rw [dif_pos hi', dif_pos hj'] at hEq
    by_contra hij
    exact Finset.disjoint_left.mp (hSV_disj i j hij) (hfSV i hi') (hEq ▸ hfSV j hj')
  have hIS_le : I_S.card ≤ S_R.card :=
    le_trans (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
      (hhit_le S_R)
  have hIK_card2 : 2 * I_K.card ≤ K_star.card := by
    have hdisj_bi : (I_K.biUnion (fun i => starVerts i ∩ K_star)).card = ∑ i ∈ I_K, (starVerts i ∩ K_star).card :=
      Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))
    have hsub_K : I_K.biUnion (fun i => starVerts i ∩ K_star) ⊆ K_star :=
      Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right)
    have hge2 : ∀ i ∈ I_K, 2 ≤ (starVerts i ∩ K_star).card := fun i hi => by
      rcases (Finset.mem_filter.mp hi).2 with ⟨l, hcK, hlK⟩
      have hne : c ⟨i, 0⟩ ≠ c ⟨i, l.succ⟩ := fun h => by
        have := eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2; exact Fin.succ_ne_zero l this.symm
      have hsub2 : ({c ⟨i, 0⟩, c ⟨i, l.succ⟩} : Finset (Fin N)) ⊆ starVerts i ∩ K_star := by
        intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcK⟩
        · rw [Finset.mem_singleton.mp hv']
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩
      have hc2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hne] at hc2; exact hc2
    have hle := Finset.card_le_card hsub_K
    rw [hdisj_bi] at hle
    have hsum2 : 2 * I_K.card ≤ ∑ i ∈ I_K, (starVerts i ∩ K_star).card := by
      calc 2 * I_K.card = ∑ _i ∈ I_K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ I_K, (starVerts i ∩ K_star).card := Finset.sum_le_sum hge2
    omega
  have hbudget : 2 * I_K.card + (∑ h ∈ Finset.Icc 2 D, k_h h) ≤ K_star.card + bdryDef G D K_star := by
    have hsum_kh : ∑ h ∈ Finset.Icc 2 D, k_h h = ∑ i ∈ I_K, (a[i] - 1) := by
      calc ∑ h ∈ Finset.Icc 2 D, (I_K.filter (fun i => h ≤ a[i])).card
          = ∑ h ∈ Finset.Icc 2 D, ∑ i ∈ I_K, (if h ≤ a[i] then 1 else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter ..)
        _ = ∑ i ∈ I_K, ∑ h ∈ Finset.Icc 2 D, (if h ≤ a[i] then 1 else 0) := Finset.sum_comm
        _ = ∑ i ∈ I_K, (a[i] - 1) := Finset.sum_congr rfl (fun i _ => by
            rw [← Finset.card_filter]
            have hfilt : (Finset.Icc 2 D).filter (fun h => h ≤ a[i]) = Finset.Icc 2 a[i] := by
              ext h; simp only [Finset.mem_filter, Finset.mem_Icc]
              have := ha_leD i; omega
            rw [hfilt, Nat.card_Icc]; have := isValidSeq_pos ha i; omega)
    have hsum_ai : 2 * I_K.card + ∑ i ∈ I_K, (a[i] - 1) = ∑ i ∈ I_K, (a[i] + 1) := by
      rw [show 2 * I_K.card = ∑ _i ∈ I_K, 2 by rw [Finset.sum_const, smul_eq_mul, mul_comm],
          ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by have := isValidSeq_pos ha i; omega)
    rw [hsum_kh, hsum_ai]
    have hSV_card : ∀ i : Fin a.length, (starVerts i).card = a[i] + 1 := fun i => by
      dsimp only [starVerts]
      rw [Finset.card_image_of_injective _ (f := fun l : Fin (a[i] + 1) => c ⟨i, l⟩)
            (fun l1 l2 h => eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2),
          Finset.card_univ, Fintype.card_fin]
    have hsplit_i : ∀ i ∈ I_K, (a[i] + 1) = (starVerts i ∩ K_star).card + (starVerts i \ K_star).card := fun i _ => by
      rw [← hSV_card i, add_comm]; exact (Finset.card_sdiff_add_card_inter ..).symm
    rw [Finset.sum_congr rfl hsplit_i, Finset.sum_add_distrib]
    have hIn : ∑ i ∈ I_K, (starVerts i ∩ K_star).card ≤ K_star.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hOut : ∑ i ∈ I_K, (starVerts i \ K_star).card ≤ bdryDef G D K_star := by
      let bdryPairs := Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K_star ∧ p.2 ∉ K_star ∧ G.Adj p.1 p.2)
      let f_i : Fin a.length → Finset (Fin N × Fin N) := fun i =>
        (starVerts i \ K_star).image (fun w => (c ⟨i, 0⟩, w))
      have hf_card : ∀ i, (f_i i).card = (starVerts i \ K_star).card := fun i =>
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
      have hf_disj : ∀ i ∈ I_K, ∀ j ∈ I_K, i ≠ j → Disjoint (f_i i) (f_i j) := fun i _ j _ hij =>
        Finset.disjoint_left.mpr (fun p hp1 hp2 => by
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
          exact hij (Sigma.ext_iff.mp (c.injective (congrArg Prod.fst hEq))).1.symm)
      have hf_sub : I_K.biUnion f_i ⊆ bdryPairs := by
        refine Finset.biUnion_subset.mpr (fun i hi p hp => ?_)
        rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
        rcases Finset.mem_sdiff.mp hw with ⟨hwSV, hwNotK⟩
        rcases Finset.mem_image.mp hwSV with ⟨l, _, rfl⟩
        rcases (Finset.mem_filter.mp hi).2 with ⟨_, hcK, _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcK, hwNotK, ?_⟩
        cases l using Fin.cases with
        | zero => exact absurd hcK hwNotK
        | succ l' => exact hRG (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l'))
      have hle := Finset.card_le_card hf_sub
      rw [Finset.card_biUnion hf_disj] at hle
      have heq_sum : ∑ i ∈ I_K, (f_i i).card = ∑ i ∈ I_K, (starVerts i \ K_star).card :=
        Finset.sum_congr rfl (fun i _ => hf_card i)
      exact le_trans (heq_sum ▸ hle) (bdry_pairs_le_bdryDef hdeg K_star)
    omega
  have hkh_lb : ∀ h ∈ Finset.Icc h_min D, countGe a h ≤ k_h h + (S_R ∩ X).card + (Us h).card := by
    intro h hh
    have hhI := Finset.mem_Icc.mp hh
    let T_h := (S_R ∩ X) ∪ Us h
    have hTh_card : T_h.card ≤ (S_R ∩ X).card + (Us h).card := Finset.card_union_le ..
    have hcount_sub : (Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i]) ⊆
        (I_K.filter (fun i => h ≤ a[i])) ∪
        (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T_h) := by
      intro i hi
      have hai : h ≤ a[i] := (Finset.mem_filter.mp hi).2
      by_cases hhit : ¬ Disjoint (starVerts i) T_h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩)
      · push Not at hhit
        have hdisj_SRX : Disjoint (starVerts i) (S_R ∩ X) := Finset.disjoint_of_subset_right Finset.subset_union_left hhit
        have hdisj_Uh : Disjoint (starVerts i) (Us h) := Finset.disjoint_of_subset_right Finset.subset_union_right hhit
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hai⟩)
        by_contra hnotK
        push Not at hnotK
        set H_h := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h)
        have hsub_nbr : (Finset.univ : Finset (Fin a[i])).image (fun l : Fin a[i] => c ⟨i, l.succ⟩) ⊆
            H_h.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          have h0_SV : c ⟨i, 0⟩ ∈ starVerts i := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
          have hl_SV : c ⟨i, l.succ⟩ ∈ starVerts i := Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩
          have h0_notX : c ⟨i, 0⟩ ∉ S_R ∩ X := Finset.disjoint_left.mp hdisj_SRX h0_SV
          have hl_notX : c ⟨i, l.succ⟩ ∉ S_R ∩ X := Finset.disjoint_left.mp hdisj_SRX hl_SV
          have h0_notU : c ⟨i, 0⟩ ∉ Us h := Finset.disjoint_left.mp hdisj_Uh h0_SV
          have hl_notU : c ⟨i, l.succ⟩ ∉ Us h := Finset.disjoint_left.mp hdisj_Uh hl_SV
          rcases hR_cov _ _ hRadj with ⟨hK0, hKl⟩ | hx | hy | hH
          · exact absurd hKl (hnotK l hK0)
          · exact absurd hx h0_notX
          · exact absurd hy hl_notX
          · exact (mem_neighborFinset ..).mpr ⟨hH, h0_notU, hl_notU⟩
        have hinj_l : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l1 l2 hEq =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
        have hcard_l := Finset.card_le_card hsub_nbr
        rw [Finset.card_image_of_injective _ hinj_l, Finset.card_univ, Fintype.card_fin,
            H_h.card_neighborFinset_eq_degree] at hcard_l
        have hdeg_h := hUdeg h hh (c ⟨i, 0⟩)
        change H_h.degree (c ⟨i, 0⟩) ≤ h - 1 at hdeg_h
        have := isValidSeq_pos ha i
        omega
    rw [countGe_eq_card_fin]
    have hle_u := le_trans (Finset.card_le_card hcount_sub) (Finset.card_union_le ..)
    have hhit_Th := hhit_le T_h
    dsimp only [k_h]; omega
  exact ⟨hIS_le, by omega, hbudget, hkh_lb⟩

/-- Pure arithmetic Forced-Absorption deduction for `|I_K| ≤ k_K` (both `r = 0` and `r ≥ 1`). -/
lemma kstar_IK_le_kK {D h_min w_star r b_star I_K_card : ℕ}
    (hD : 4 ≤ D) (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hb_le : b_star ≤ D - 2)
    (ca M k_h : ℕ → ℕ)
    (hcD_pos : 1 ≤ ca D) (hMD0 : M D = 0)
    (hkh_anti : ∀ {h1 h2 : ℕ}, h1 ≤ h2 → k_h h2 ≤ k_h h1)
    (hIK_ge_kD : k_h D ≤ I_K_card)
    (hIK_w : I_K_card ≤ w_star)
    (hbud : 2 * I_K_card + (∑ h ∈ Finset.Icc 2 D, k_h h) ≤ 2 * w_star + 1 + b_star)
    (hkh_lb : ∀ h ∈ Finset.Icc h_min D, ca h ≤ k_h h + r + M h) :
    let Q := (Finset.Icc h_min (D - 1)).filter (fun h => ca h ≤ M h + r)
    let E_val := ∑ h ∈ Finset.Icc h_min (D - 1), (ca h - 1 - r - M h)
    let k_K := if E_val = 0 then w_star
      else if r = 0 then (2 * w_star - (E_val + 1)) / 2
      else min w_star ((2 * w_star + Q.card - E_val) / 2)
    I_K_card ≤ k_K ∧ (r = 0 → 1 ≤ I_K_card) ∧
      E_val ≤ 2 * (w_star - k_K) + (if 1 ≤ r then Q.card + 1 else 0) := by
  intro Q E_val k_K
  have hD_ge1 : r = 0 → 1 ≤ k_h D := fun hr0 => by
    have h1 := hkh_lb D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [hMD0] at h1; omega
  have h1_res : I_K_card ≤ k_K ∧ E_val ≤ 2 * (w_star - k_K) + (if 1 ≤ r then Q.card + 1 else 0) := by
    dsimp only [k_K]
    by_cases hE0 : E_val = 0
    · rw [if_pos hE0]; exact ⟨hIK_w, by omega⟩
    · rw [if_neg hE0]
      by_cases hr0 : r = 0
      · rw [if_pos hr0, if_neg (by omega)]
        have h1_kD : 1 ≤ k_h D := hD_ge1 hr0
        have hex_ge2 : ∃ h0 ∈ Finset.Icc h_min (D - 1), 2 ≤ k_h h0 := by
          by_contra hall; push Not at hall
          have hEzero : E_val = 0 := Finset.sum_eq_zero (fun h hh => by
            have h1 := hkh_lb h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            have hlt := hall h hh; omega)
          omega
        obtain ⟨h0, hh0, hk0_ge2⟩ := hex_ge2
        have hkh_lo : ∀ h ∈ Finset.Icc 2 (h_min - 1), 2 ≤ k_h h := fun h hh =>
          le_trans hk0_ge2 (hkh_anti (show h ≤ h0 by have := (Finset.mem_Icc.mp hh).2; have := (Finset.mem_Icc.mp hh0).1; omega))
        have hkh_mid : ∀ h ∈ Finset.Icc h_min (D - 1), 1 + (ca h - 1 - r - M h) ≤ k_h h := fun h hh => by
          have h1 := hkh_lb h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
          have hge1 : 1 ≤ k_h h := le_trans h1_kD (hkh_anti (show h ≤ D by have := (Finset.mem_Icc.mp hh).2; omega))
          omega
        have hsum_split : ∑ h ∈ Finset.Icc 2 D, k_h h =
            (∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h) + (∑ h ∈ Finset.Icc h_min (D - 1), k_h h) + k_h D := by
          rw [show Finset.Icc 2 D = insert D (Finset.Icc 2 (D - 1)) by ext x; simp; omega,
              Finset.sum_insert (by simp; omega), add_comm (k_h D)]
          congr 1
          rw [show Finset.Icc 2 (D - 1) = Finset.Icc 2 (h_min - 1) ∪ Finset.Icc h_min (D - 1) by ext x; simp; omega,
              Finset.sum_union (Finset.disjoint_left.mpr (fun x h1 h2 => by
                have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega))]
        have hsum_lo : 2 * (h_min - 2) ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h := by
          calc 2 * (h_min - 2) = ∑ _h ∈ Finset.Icc 2 (h_min - 1), 2 := by
                rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]; congr 1
            _ ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h := Finset.sum_le_sum hkh_lo
        have hsum_mid : (D - h_min) + E_val ≤ ∑ h ∈ Finset.Icc h_min (D - 1), k_h h := by
          calc (D - h_min) + E_val
              = (∑ _h ∈ Finset.Icc h_min (D - 1), 1) + E_val := by
                rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; congr 1; omega
            _ = ∑ h ∈ Finset.Icc h_min (D - 1), (1 + (ca h - 1 - r - M h)) := (Finset.sum_add_distrib).symm
            _ ≤ ∑ h ∈ Finset.Icc h_min (D - 1), k_h h := Finset.sum_le_sum hkh_mid
        exact ⟨by omega, by omega⟩
      · rw [if_neg hr0, if_pos (by omega)]
        have hex_ge2 : ∃ h0 ∈ Finset.Icc h_min (D - 1), 2 ≤ k_h h0 := by
          by_contra hall; push Not at hall
          have hEzero : E_val = 0 := Finset.sum_eq_zero (fun h hh => by
            have h1 := hkh_lb h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            have hlt := hall h hh; omega)
          omega
        obtain ⟨h0, hh0, hk0_ge2⟩ := hex_ge2
        have hkh_lo : ∀ h ∈ Finset.Icc 2 (h_min - 1), 2 ≤ k_h h := fun h hh =>
          le_trans hk0_ge2 (hkh_anti (show h ≤ h0 by have := (Finset.mem_Icc.mp hh).2; have := (Finset.mem_Icc.mp hh0).1; omega))
        have hQ_sub : Q ⊆ Finset.Icc h_min (D - 1) := Finset.filter_subset ..
        have hkh_notQ : ∀ h ∈ (Finset.Icc h_min (D - 1)) \ Q, 1 + (ca h - 1 - r - M h) ≤ k_h h := fun h hh => by
          rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotQ⟩
          have hgt : M h + r < ca h := by
            by_contra hle; push Not at hle; exact hnotQ (Finset.mem_filter.mpr ⟨hI, hle⟩)
          have h1 := hkh_lb h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, by have := (Finset.mem_Icc.mp hI).2; omega⟩)
          omega
        have hEQ0 : ∑ h ∈ Q, (ca h - 1 - r - M h) = 0 :=
          Finset.sum_eq_zero (fun h hQ => by have := (Finset.mem_filter.mp hQ).2; omega)
        have hE_notQ : E_val = ∑ h ∈ (Finset.Icc h_min (D - 1)) \ Q, (ca h - 1 - r - M h) := by
          have h1 := Finset.sum_sdiff (f := fun h => ca h - 1 - r - M h) hQ_sub
          rw [hEQ0, add_zero] at h1; exact h1.symm
        have hcard_notQ : ((Finset.Icc h_min (D - 1)) \ Q).card + Q.card = D - h_min := by
          have h1 := Finset.card_sdiff_add_card_eq_card hQ_sub
          rw [Nat.card_Icc] at h1; omega
        have hsum_lo : 2 * (h_min - 2) ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h := by
          calc 2 * (h_min - 2) = ∑ _h ∈ Finset.Icc 2 (h_min - 1), 2 := by
                rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]; congr 1
            _ ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h := Finset.sum_le_sum hkh_lo
        have hsum_mid : ((Finset.Icc h_min (D - 1)) \ Q).card + E_val ≤ ∑ h ∈ Finset.Icc h_min (D - 1), k_h h := by
          calc ((Finset.Icc h_min (D - 1)) \ Q).card + E_val
              = (∑ _h ∈ (Finset.Icc h_min (D - 1)) \ Q, 1) +
                  ∑ h ∈ (Finset.Icc h_min (D - 1)) \ Q, (ca h - 1 - r - M h) := by
                rw [hE_notQ, Finset.sum_const, smul_eq_mul, mul_one]
            _ = ∑ h ∈ (Finset.Icc h_min (D - 1)) \ Q, (1 + (ca h - 1 - r - M h)) := (Finset.sum_add_distrib).symm
            _ ≤ ∑ h ∈ (Finset.Icc h_min (D - 1)) \ Q, k_h h := Finset.sum_le_sum hkh_notQ
            _ ≤ ∑ h ∈ Finset.Icc h_min (D - 1), k_h h := Finset.sum_le_sum_of_subset Finset.sdiff_subset
        have hsum_le : (∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h) + (∑ h ∈ Finset.Icc h_min (D - 1), k_h h) ≤
            ∑ h ∈ Finset.Icc 2 D, k_h h := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun x h1 h2 => by
                have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega))]
          exact Finset.sum_le_sum_of_subset (fun x hx => by
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, by have := (Finset.mem_Icc.mp h1).2; omega⟩
            · exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h2).1; omega, by have := (Finset.mem_Icc.mp h2).2; omega⟩)
        exact ⟨le_min hIK_w (by omega), by omega⟩
  exact ⟨h1_res.1, fun hr0 => le_trans (hD_ge1 hr0) hIK_ge_kD, h1_res.2⟩

end Erdos561
