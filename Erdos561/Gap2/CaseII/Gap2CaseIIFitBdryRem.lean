module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryMbZero
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryPeelM

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Parameterized `b'` / `b` Helpers for `fitBdry_k0_bothFit_Ma_rem_close` -/

lemma fitBdry_U_bound_b'_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    (hfitA : excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length ≤ w.K_star.card)
    {h : ℕ} (hh2 : 2 ≤ h) :
    countGe (b.drop (w.W₂ + ctx.X.card)) h ≤
      (2 * (w.w_star + 1 - (a.drop w.W₁).length) - excessSum (a.drop w.W₁)) +
      tauAB ctx.H 0 (h - 1) := by
  have hKcard := w.hK_card
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  have hiso := iso_tau_bound ha_val hb_val hArr w.hK w.hKs₁ (X := ctx.X) hh2 hs_pos hfitA
  change countGe (b.drop (w.W₂ + ctx.X.card)) h ≤
    (w.K_star.card + 1 - (excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length)) +
    tauAB ctx.H 0 (h - 1) at hiso
  omega

/-- Red-avoidance helper on `(a, b) ∈ ctx.F`: putting `E(w.Ks₁)` and any subgraph covered by `U_R`
(`U_R.card ≤ s - 1`) into Red `R` prevents `a` from embedding in `R` and yields a Blue copy `cB` of `b`
in `ctx.G \ R`. -/
lemma fitBdry_red_vc_gives_blue_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    {R : SimpleGraph (Fin ctx.N)} (hR_le : R ≤ ctx.G)
    {U_R : Finset (Fin ctx.N)} (hUR_le : U_R.card ≤ (a.drop w.W₁).length - 1)
    (hcov : ∀ u v, R.Adj u v → (∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ U_R ∨ v ∈ U_R) :
    (starForestL b).IsContained (ctx.G \ R) := by
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  rcases hArr R hR_le with ⟨⟨cR⟩⟩ | hB
  · exfalso
    let J_K1 := Finset.univ.filter (fun i : Fin a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    let J_U := Finset.univ.filter (fun i : Fin a.length =>
      ∃ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∈ U_R)
    have hJK1 : J_K1.card ≤ w.W₁ := card_stars_using_Ks_le_fb cR w.Ks₁
    have hJU : J_U.card ≤ U_R.card :=
      card_stars_hitting_set_le_fb hNpos cR J_U U_R (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hsub : (Finset.univ : Finset (Fin a.length)) ⊆ J_K1 ∪ J_U := fun i _ => by
      let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha_val i⟩
      have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      rcases hcov _ _ hadj with ⟨K, hK, h0, hl⟩ | h0 | hl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hlen : (a.drop w.W₁).length = a.length - w.W₁ := List.length_drop ..
    omega
  · exact hB

private lemma disjoint_h_stars_in_H_le_tau_blue_rem {N h : ℕ} (hN : 0 < N) (hh : 2 ≤ h)
    {H G' : SimpleGraph (Fin N)} {b : List ℕ} (cB : (starForestL b).Copy G')
    (J : Finset (Fin b.length)) (hge : ∀ i ∈ J, h ≤ b[i])
    (hinH : ∀ i ∈ J, ∀ j : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩)) :
    J.card ≤ tauAB H 0 (h - 1) := by
  obtain ⟨U, ⟨R₀, _, hR₀deg, hB₀deg⟩, hUcard⟩ := exists_min_tauAB H 0 (h - 1)
  have hhit : ∀ i ∈ J, ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ U := fun i hi => by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin b[i])).image (fun j => cB ⟨i, j.succ⟩) ⊆
        (deleteVertsEdges H U \ R₀).neighborFinset (cB ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [mem_neighborFinset]
      refine ⟨⟨hinH i hi j, hall 0, hall j.succ⟩, fun hR => ?_⟩
      have hdeg0 := hR₀deg (cB ⟨i, 0⟩)
      have hpos : 0 < R₀.degree (cB ⟨i, 0⟩) := by
        rw [← R₀.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset ..).mpr hR⟩
      omega
    have hc := Finset.card_le_card hsub
    have hinj_l : Function.Injective (fun j : Fin b[i] => cB ⟨i, j.succ⟩) := fun _ _ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
    rw [Finset.card_image_of_injective _ hinj_l,
      Finset.card_univ, Fintype.card_fin, (deleteVertsEdges H U \ R₀).card_neighborFinset_eq_degree] at hc
    have hdegB := hB₀deg (cB ⟨i, 0⟩); have hbi := hge i hi; omega
  exact le_trans (card_stars_hitting_set_le_fb hN cB J U hhit) (le_of_eq hUcard)

private lemma cut_score_symm_rem {N : ℕ} (G : SimpleGraph (Fin N)) (K A : Finset (Fin N)) :
    ∑ u ∈ K \ A, (A.filter (fun v => G.Adj u v)).card =
      ∑ u ∈ A, ((K \ A).filter (fun v => G.Adj u v)).card := by
  calc ∑ u ∈ K \ A, (A.filter (fun v => G.Adj u v)).card
      = ∑ u ∈ K \ A, ∑ v ∈ A, if G.Adj u v then 1 else 0 :=
        Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_boole, Nat.cast_id])
    _ = ∑ v ∈ A, ∑ u ∈ K \ A, if G.Adj v u then 1 else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => by
          by_cases h : G.Adj u v
          · simp [h, h.symm]
          · have h' : ¬ G.Adj v u := fun h2 => h h2.symm
            simp [h, h']))
    _ = ∑ v ∈ A, ((K \ A).filter (fun u => G.Adj v u)).card :=
        Finset.sum_congr rfl (fun v _ => by rw [Finset.sum_boole, Nat.cast_id])

private lemma maxcut_same_le_half_rem {N : ℕ} (G : SimpleGraph (Fin N)) (K A : Finset (Fin N))
    (hAK : A ⊆ K)
    (hmax : ∀ B ⊆ K, ∑ u ∈ B, ((K \ B).filter (fun w => G.Adj u w)).card ≤
      ∑ u ∈ A, ((K \ A).filter (fun w => G.Adj u w)).card)
    {v : Fin N} (hvA : v ∈ A) :
    2 * (A.filter (fun u => G.Adj v u)).card ≤ (K.filter (fun u => G.Adj v u)).card := by
  have hvK : v ∈ K := hAK hvA
  let A' := A.erase v
  have hA'K : A' ⊆ K := Finset.Subset.trans (Finset.erase_subset ..) hAK
  have hle := hmax A' hA'K
  have hKA'_eq : K \ A' = insert v (K \ A) := by
    ext x; simp only [A', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxK, hnot⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨hxK, fun hxA => hnot ⟨hxv, hxA⟩⟩
    · rintro (rfl | ⟨hxK, hxA⟩)
      · exact ⟨hvK, fun h => h.1 rfl⟩
      · exact ⟨hxK, fun h => hxA h.2⟩
  have hv_notKA : v ∉ K \ A := fun h => (Finset.mem_sdiff.mp h).2 hvA
  have hsum_A : ∑ u ∈ A, ((K \ A).filter (fun w => G.Adj u w)).card =
      ((K \ A).filter (fun w => G.Adj v w)).card +
      ∑ u ∈ A', ((K \ A).filter (fun w => G.Adj u w)).card := (Finset.add_sum_erase A _ hvA).symm
  have hsum_A' : ∑ u ∈ A', ((K \ A').filter (fun w => G.Adj u w)).card =
      (A.filter (fun u => G.Adj v u)).card +
      ∑ u ∈ A', ((K \ A).filter (fun w => G.Adj u w)).card := by
    have hper : ∀ u ∈ A', ((K \ A').filter (fun w => G.Adj u w)).card =
        (if G.Adj v u then 1 else 0) + ((K \ A).filter (fun w => G.Adj u w)).card := fun u _ => by
      rw [hKA'_eq, Finset.filter_insert]
      by_cases hvu : G.Adj v u
      · rw [if_pos hvu.symm, if_pos hvu,
            Finset.card_insert_of_notMem (fun hm => hv_notKA (Finset.mem_filter.mp hm).1)]; omega
      · rw [if_neg (fun h => hvu h.symm), if_neg hvu]; omega
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    congr 1
    have hfilt : A'.filter (fun u => G.Adj v u) = A.filter (fun u => G.Adj v u) := by
      ext u; simp only [Finset.mem_filter, A', Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hA⟩, hadj⟩ => ⟨hA, hadj⟩,
        fun ⟨hA, hadj⟩ => ⟨⟨fun heq => G.loopless.irrefl v (heq ▸ hadj), hA⟩, hadj⟩⟩
    rw [hfilt]
  have hsplit : (A.filter (fun u => G.Adj v u)).card + ((K \ A).filter (fun u => G.Adj v u)).card =
      (K.filter (fun u => G.Adj v u)).card := by
    rw [← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)]
    congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨by rintro (⟨hA, h⟩ | ⟨⟨hK, _⟩, h⟩); exact ⟨hAK hA, h⟩; exact ⟨hK, h⟩,
      fun ⟨hK, h⟩ => by by_cases hA : u ∈ A; exact Or.inl ⟨hA, h⟩; exact Or.inr ⟨⟨hK, hA⟩, h⟩⟩
  omega

/-- Truncated max-cut sum bound on `b' = b.drop (w.W₂ + ctx.X.card)` over `Icc (ctx.D / 2 + 1) M`
for any `(a, b) ∈ ctx.F` and `M ∈ Icc (ctx.D / 2 + 1) (ctx.D - 1)`. -/
lemma fitBdry_maxcut_b'_M_sum_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    (hs_le : (a.drop w.W₁).length ≤ w.w_star)
    {M : ℕ} (hM_lo : ctx.D / 2 + 1 ≤ M) (hM_hi : M ≤ ctx.D - 1)
    (z : ℕ → ℕ) (htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) ≤ z h) :
    ∃ B_hi : ℕ, 2 * B_hi ≤ (w.b_star + 1) * w.b_star ∧
      ∑ h ∈ Finset.Icc (ctx.D / 2 + 1) M, countGe (b.drop (w.W₂ + ctx.X.card)) h ≤
        (M - ctx.D / 2) * (w.w_star + 1 - (a.drop w.W₁).length) + B_hi +
          ∑ h ∈ Finset.Icc (ctx.D / 2 + 1) M, z h := by
  have hD5 := ctx.hD5
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  set s := (a.drop w.W₁).length
  set c := w.w_star + 1 - s
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let cutScore : Finset (Fin ctx.N) → ℕ := fun B =>
    ∑ u ∈ B, ((w.K_star \ B).filter (fun v => ctx.G.Adj u v)).card
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := Finset.exists_max_image w.K_star.powerset cutScore
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hA₀_sub : A₀ ⊆ w.K_star := Finset.mem_powerset.mp hA₀_mem
  let A : Finset (Fin ctx.N) := if A₀.card ≤ w.w_star then A₀ else w.K_star \ A₀
  have hA_sub : A ⊆ w.K_star := by dsimp only [A]; split_ifs; exact hA₀_sub; exact Finset.sdiff_subset
  have hA_card : A.card ≤ w.w_star := by
    have := w.hK_card; have := Finset.card_sdiff_add_card_eq_card hA₀_sub
    dsimp only [A]; split_ifs <;> omega
  have hA_max : ∀ B ⊆ w.K_star, cutScore B ≤ cutScore A := fun B hB => by
    have hle := hA₀_max B (Finset.mem_powerset.mpr hB)
    dsimp only [A]; split_ifs
    · exact hle
    · change cutScore B ≤ cutScore (w.K_star \ A₀)
      have hs' := cut_score_symm_rem ctx.G w.K_star A₀
      have hss : w.K_star \ (w.K_star \ A₀) = A₀ := Finset.sdiff_sdiff_eq_self hA₀_sub
      dsimp only [cutScore]; rw [hss, hs']; exact hle
  have hdeg_same : ∀ v ∈ w.K_star,
      2 * ((if v ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj v u)).card ≤
      (w.K_star.filter (fun u => ctx.G.Adj v u)).card := fun v hv => by
    by_cases hvA : v ∈ A
    · simp only [hvA, ↓reduceIte]; exact maxcut_same_le_half_rem ctx.G w.K_star A hA_sub hA_max hvA
    · simp only [hvA, ↓reduceIte]
      exact maxcut_same_le_half_rem ctx.G w.K_star (w.K_star \ A) Finset.sdiff_subset (fun B hB => by
        have hs' := cut_score_symm_rem ctx.G w.K_star A
        have hss : w.K_star \ (w.K_star \ A) = A := Finset.sdiff_sdiff_eq_self hA_sub
        rw [hss, hs']; exact hA_max B hB) (Finset.mem_sdiff.mpr ⟨hv, hvA⟩)
  obtain ⟨S, hSA, hS_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left A.card (s - 1))
  let T₀ := A \ S
  have hT₀_card : T₀.card ≤ c := by
    have := Finset.card_sdiff_add_card_eq_card hSA
    dsimp only [c, T₀]; omega
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ (
      (∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨
      (u ∈ S ∧ v ∈ w.K_star \ A) ∨ (v ∈ S ∧ u ∈ w.K_star \ A))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inr ⟨h1', h2'⟩)
      · exact Or.inr (Or.inl ⟨h1', h2'⟩)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1)
    (U_R := S) (by rw [hS_card]; exact Nat.min_le_right ..)
    (fun _ _ ⟨_, h⟩ => by
      rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1))
  let J_K2 := Finset.univ.filter (fun i : Fin b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_X := Finset.univ.filter (fun i : Fin b.length => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le_fb cB Ks₂
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le_fb hNpos cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
  let B_verts := w.K_star.filter (fun v => 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree v)
  have hBv_card : B_verts.card ≤ w.b_star := by
    calc B_verts.card = ∑ _v ∈ B_verts, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ B_verts, (delIntEdgesList ctx.G ctx.Ks).degree v :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
      _ ≤ ∑ v ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree v :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ ≤ w.b_star := w.hbstar_deg
  obtain ⟨hdeg_eq_K, _, _, _⟩ := fitBdry_K_deg_props ctx w.hK
  set I_M := Finset.Icc (ctx.D / 2 + 1) M
  set I_bad := I_M.filter (fun h => 2 * h ≤ ctx.D + w.b_star)
  have hper : ∀ h ∈ I_M,
      countGe (b.drop (w.W₂ + ctx.X.card)) h ≤ c + (if 2 * h ≤ ctx.D + w.b_star then w.b_star else 0) + z h := by
    intro h hh
    have hh_Icc : h ∈ Finset.Icc 2 ctx.D := Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩
    have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh_Icc).1
    have h2h : ctx.D < 2 * h := by have := (Finset.mem_Icc.mp hh).1; omega
    have htz := htau h hh_Icc
    let J_all := Finset.univ.filter (fun i : Fin b.length => h ≤ b[i])
    let J_good := J_all \ (J_X ∪ J_K2)
    have hJg_ge : countGe (b.drop (w.W₂ + ctx.X.card)) h ≤ J_good.card := by
      have h1 := Finset.card_sdiff_add_card_inter J_all (J_X ∪ J_K2)
      have h2 : (J_all ∩ (J_X ∪ J_K2)).card ≤ (J_X ∪ J_K2).card := Finset.card_le_card Finset.inter_subset_right
      have h3 := Finset.card_union_le J_X J_K2
      have hall : J_all.card = countGe b h := (countGe_eq_card_fin b h).symm
      have hdrop : countGe (b.drop (w.W₂ + ctx.X.card)) h = countGe b h - (w.W₂ + ctx.X.card) :=
        ns_countGe_drop_antitone hb_val.2.2 (w.W₂ + ctx.X.card) h
      dsimp only [J_good]; omega
    let HitSet : Finset (Fin ctx.N) := if 2 * h ≤ ctx.D + w.b_star then T₀ ∪ B_verts else T₀
    let J_T := J_good.filter (fun i => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ HitSet)
    let J_H := J_good \ J_T
    have hJT_card : J_T.card ≤ c + (if 2 * h ≤ ctx.D + w.b_star then w.b_star else 0) := by
      have h1 := card_stars_hitting_set_le_fb hNpos cB J_T HitSet (fun _ hi => (Finset.mem_filter.mp hi).2)
      dsimp only [HitSet] at h1
      split_ifs at h1 ⊢
      · have hu := Finset.card_union_le T₀ B_verts; omega
      · omega
    have hJH_out : ∀ i ∈ J_H, cB ⟨i, 0⟩ ∉ w.K_star := by
      intro i hi h0K
      have hig := (Finset.mem_sdiff.mp hi).1
      have hbi_ge : h ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hig).1).2
      have hnotHit : ∀ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∉ HitSet := fun j hj =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hig, j, hj⟩)
      have hnotT : ∀ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∉ T₀ := fun j hj => by
        apply hnotHit j; dsimp only [HitSet]; split_ifs
        · exact Finset.mem_union_left _ hj
        · exact hj
      let x := cB ⟨i, 0⟩
      let L := (Finset.univ : Finset (Fin b[i])).image (fun j : Fin b[i] => cB ⟨i, j.succ⟩)
      have hL_card : h ≤ L.card := by
        have hinj : Function.Injective (fun j : Fin b[i] => cB ⟨i, j.succ⟩) := fun _ _ heq =>
          Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        exact hbi_ge
      have hsame_mem : ∀ j : Fin b[i], cB ⟨i, j.succ⟩ ∈ w.K_star →
          cB ⟨i, j.succ⟩ ∈ (if x ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj x u) := by
        intro j hyK
        have hBadj : (ctx.G \ R).Adj x (cB ⟨i, j.succ⟩) :=
          cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        refine Finset.mem_filter.mpr ⟨?_, hBadj.1⟩
        by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]
          have hxS : x ∈ S := by by_contra hnot; exact hnotT 0 (Finset.mem_sdiff.mpr ⟨hxA, hnot⟩)
          by_contra hyA
          exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inl ⟨hxS, Finset.mem_sdiff.mpr ⟨hyK, hyA⟩⟩)⟩
        · simp only [hxA, ↓reduceIte]
          have hxB : x ∈ w.K_star \ A := Finset.mem_sdiff.mpr ⟨h0K, hxA⟩
          refine Finset.mem_sdiff.mpr ⟨hyK, fun hyA => ?_⟩
          have hyS : cB ⟨i, j.succ⟩ ∈ S := by
            by_contra hnot; exact hnotT j.succ (Finset.mem_sdiff.mpr ⟨hyA, hnot⟩)
          exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inr ⟨hyS, hxB⟩)⟩
      have hout_mem : ∀ j : Fin b[i], cB ⟨i, j.succ⟩ ∉ w.K_star →
          cB ⟨i, j.succ⟩ ∈ (delIntEdgesList ctx.G ctx.Ks).neighborFinset x := by
        intro j hnotK
        have hBadj : (ctx.G \ R).Adj x (cB ⟨i, j.succ⟩) :=
          cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hBadj.1, fun K hKm hboth => ?_⟩)
        by_cases hKe : K = w.K_star
        · exact hnotK (hKe ▸ hboth.2)
        · exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm w.hK hKe) hboth.1 h0K
      have hL_sub : L ⊆ ((if x ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj x u)) ∪
          (delIntEdgesList ctx.G ctx.Ks).neighborFinset x := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        by_cases hyK : cB ⟨i, j.succ⟩ ∈ w.K_star
        · exact Finset.mem_union_left _ (hsame_mem j hyK)
        · exact Finset.mem_union_right _ (hout_mem j hyK)
      have hL_le := le_trans (Finset.card_le_card hL_sub) (Finset.card_union_le ..)
      rw [(delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree] at hL_le
      have hdin := hdeg_eq_K x h0K
      have hds := hdeg_same x h0K
      change degIn ctx.G w.K_star x + (delIntEdgesList ctx.G ctx.Ks).degree x = ctx.D at hdin
      have hdin_eq : (w.K_star.filter (fun u => ctx.G.Adj x u)).card = degIn ctx.G w.K_star x := rfl
      rw [hdin_eq] at hds
      by_cases hbad : 2 * h ≤ ctx.D + w.b_star
      · have hx_bd0 : (delIntEdgesList ctx.G ctx.Ks).degree x = 0 := by
          by_contra hne
          have hpos : 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree x := by omega
          have hm : x ∈ HitSet := by
            dsimp only [HitSet]; rw [if_pos hbad]
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h0K, hpos⟩)
          exact hnotHit 0 hm
        omega
      · have hdb_le : (delIntEdgesList ctx.G ctx.Ks).degree x ≤ w.b_star :=
          le_trans (Finset.single_le_sum (f := fun v => (delIntEdgesList ctx.G ctx.Ks).degree v)
            (fun _ _ => Nat.zero_le _) h0K) w.hbstar_deg
        omega
    have hJH_H : ∀ i ∈ J_H, ∀ j : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩) := by
      intro i hi j
      have hig := (Finset.mem_sdiff.mp hi).1
      have hnoX : ¬ ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ ctx.X := fun hex =>
        (Finset.mem_sdiff.mp hig).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
      have hnoK2 : ¬ ∃ K ∈ Ks₂, ∃ l : Fin b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K := fun hex =>
        (Finset.mem_sdiff.mp hig).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hBadj.1, fun K hKm hboth => ?_⟩,
        fun h0 => hnoX ⟨0, h0⟩, fun hj => hnoX ⟨j.succ, hj⟩⟩
      by_cases hKe : K = w.K_star
      · exact hJH_out i hi (hKe ▸ hboth.1)
      · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
          Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, h1, hboth.1, hboth.2⟩⟩
        · exact hnoK2 ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, j, hboth.1, hboth.2⟩
    have hJH_tau : J_H.card ≤ tauAB ctx.H 0 (h - 1) :=
      disjoint_h_stars_in_H_le_tau_blue_rem hNpos hh2 cB J_H
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).2) hJH_H
    have hsp : J_H.card + J_T.card = J_good.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J_good)
    omega
  have hbad_card : 2 * I_bad.card ≤ w.b_star + 1 := by
    have hsub : I_bad ⊆ Finset.Icc (ctx.D / 2 + 1) ((ctx.D + w.b_star) / 2) := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hh1, hh2⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh1).1, by omega⟩
    have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
  refine ⟨I_bad.card * w.b_star, ?_, ?_⟩
  · calc 2 * (I_bad.card * w.b_star) = (2 * I_bad.card) * w.b_star := by ring
      _ ≤ (w.b_star + 1) * w.b_star := Nat.mul_le_mul_right _ hbad_card
  · have hsum := Finset.sum_le_sum hper
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hIM_card : I_M.card = M - ctx.D / 2 := by
      dsimp only [I_M]; rw [Nat.card_Icc]; omega
    have hite : ∑ h ∈ I_M, (if 2 * h ≤ ctx.D + w.b_star then w.b_star else 0) = I_bad.card * w.b_star := by
      rw [← Finset.sum_filter]; simp [I_bad]
    rw [hIM_card, hite] at hsum; exact hsum

set_option maxHeartbeats 400000 in
/-- Unified `b' = b.drop (w.W₂ + ctx.X.card)` packing + max-cut bundle for any `(a, b) ∈ ctx.F`. -/
lemma fitBdry_pack_b'_combined_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    (hs_le : (a.drop w.W₁).length ≤ w.w_star)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hz2 : z 2 = Z.card)
    (htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) ≤ z h)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin ctx.N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ l0 : Fin l[i], ctx.H.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩)) →
      (∀ i ∈ J, ∃ l0 : Fin (l[i] + 1), c ⟨i, l0⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ l[i])).card ≤ z h) :
    ∃ (S_lo_in S_hi_in z2_eff Z_hi_eff S_H_extra B_hi : ℕ),
      (∑ h ∈ Finset.Icc 2 ctx.D, countGe (b.drop (w.W₂ + ctx.X.card)) h) =
        S_lo_in + S_hi_in + countGe (b.drop (w.W₂ + ctx.X.card)) ctx.D + S_H_extra ∧
      z2_eff + Z_hi_eff + S_H_extra ≤ ∑ h ∈ Finset.Icc 2 ctx.D, z h ∧
      (ctx.D / 2 + 1) * S_lo_in + (ctx.D / 2 - 1) * (S_hi_in + countGe (b.drop (w.W₂ + ctx.X.card)) ctx.D) ≤
        (ctx.D / 2 - 1) * (w.w_star + 1 + (w.w_star + 1 - (a.drop w.W₁).length) + w.b_star + z2_eff) ∧
      S_hi_in ≤ (ctx.D - 1 - ctx.D / 2) * (w.w_star + 1 - (a.drop w.W₁).length) + B_hi + Z_hi_eff ∧
      2 * B_hi ≤ (w.b_star + 1) * w.b_star := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hNpos : 0 < ctx.N := by
    have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  have hb_le_D : ∀ y ∈ b, y ≤ ctx.D := (caseII_seq_le_D ctx hmem).2
  set b' := b.drop (w.W₂ + ctx.X.card)
  set s := (a.drop w.W₁).length
  set m := ctx.D / 2
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  obtain ⟨B_hi, hBhi, hmax⟩ := fitBdry_maxcut_b'_M_sum_ab w hmem hs_pos hs_le (by omega : m + 1 ≤ ctx.D - 1) le_rfl z htau
  obtain ⟨Z_used, hZu_sub, hZu_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left Z.card (s - 1))
  obtain ⟨U_K, hUK_sub, hUK_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := s - 1 - Z_used.card) (by omega)
  let U_R := Z_used ∪ U_K
  have hUR_le : U_R.card ≤ s - 1 := le_trans (Finset.card_union_le ..) (by omega)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ U_R ∨ v ∈ U_R)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inr hu)
      · exact Or.inr (Or.inl hv)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1) hUR_le
    (fun _ _ ⟨_, h⟩ => h)
  let J_K2 := Finset.univ.filter (fun i : Fin b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_X := Finset.univ.filter (fun i : Fin b.length => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le_fb cB Ks₂
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le_fb hNpos cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
  let J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJrem_card : b.length - (w.W₂ + ctx.X.card) ≤ J_rem.card := by
    have hs' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    rw [Finset.card_univ, Fintype.card_fin] at hs'
    have hu := Finset.card_union_le J_X J_K2
    dsimp only [J_rem]; omega
  let J_K := J_rem.filter (fun i => 2 ≤ b[i] ∧ ∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, j.succ⟩ ∈ w.K_star)
  let J_ZH := J_rem.filter (fun i => 2 ≤ b[i] ∧ ¬ (∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, j.succ⟩ ∈ w.K_star))
  have hBadj_notU : ∀ i : Fin b.length, ∀ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∉ U_R := fun i j hj => by
    by_cases hj0 : j.val = 0
    · have h0 : j = 0 := Fin.ext hj0; rw [h0] at hj
      let l0 : Fin b[i] := ⟨0, isValidSeq_pos hb_val i⟩
      have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      exact hB.2 ⟨hB.1, Or.inr (Or.inl hj)⟩
    · let l' : Fin b[i] := ⟨j.val - 1, by omega⟩
      have hl' : j = l'.succ := Fin.ext (by dsimp [l']; omega)
      rw [hl'] at hj
      have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      exact hB.2 ⟨hB.1, Or.inr (Or.inr hj)⟩
  have hJZH_adj : ∀ i ∈ J_ZH, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
    intro i hi l
    rcases Finset.mem_filter.mp hi with ⟨hi_rem, _, hnoK⟩
    have hnoX : ¬ ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X := fun hex =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
    have hnoK2 : ¬ ∃ K ∈ Ks₂, ∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K := fun hex =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
    have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hB.1, fun K hKm hboth => ?_⟩,
      fun h0 => hnoX ⟨0, h0⟩, fun hl => hnoX ⟨l.succ, hl⟩⟩
    by_cases hKe : K = w.K_star
    · exact hnoK ⟨l, hKe ▸ hboth.1, hKe ▸ hboth.2⟩
    · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
        Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
      by_cases h1 : K ∈ w.Ks₁
      · exact hB.2 ⟨hB.1, Or.inl ⟨K, h1, hboth.1, hboth.2⟩⟩
      · exact hnoK2 ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, hboth.1, hboth.2⟩
  have hJZH_hit : ∀ i ∈ J_ZH, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z \ Z_used := by
    intro i hi
    have hdeg2 : 2 ≤ b[i] := (Finset.mem_filter.mp hi).2.1
    by_contra hno; push Not at hno
    have hnoZ : ∀ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∉ Z := fun l hl =>
      hno l (Finset.mem_sdiff.mpr ⟨hl, fun hzu => hBadj_notU i l (Finset.mem_union_left _ hzu)⟩)
    have hdegH0 : 2 ≤ (deleteVertsEdges ctx.H Z).degree (cB ⟨i, 0⟩) := by
      rw [← (deleteVertsEdges ctx.H Z).card_neighborFinset_eq_degree]
      have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      calc 2 ≤ b[i] := hdeg2
        _ = ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ ((deleteVertsEdges ctx.H Z).neighborFinset (cB ⟨i, 0⟩)).card :=
            Finset.card_le_card (fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
              exact (mem_neighborFinset ..).mpr ⟨hJZH_adj i hi l, hnoZ 0, hnoZ l.succ⟩)
    have := hH₀_deg (cB ⟨i, 0⟩); omega
  have hJZH_hitZ : ∀ i ∈ J_ZH, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z := fun i hi => by
    obtain ⟨l, hl⟩ := hJZH_hit i hi; exact ⟨l, (Finset.mem_sdiff.mp hl).1⟩
  have hJZH_card : J_ZH.card ≤ Z.card - Z_used.card := by
    have h1 := card_stars_hitting_set_le_fb hNpos cB J_ZH (Z \ Z_used) hJZH_hit
    rw [Finset.card_sdiff_of_subset hZu_sub] at h1; exact h1
  have hJZH_D : (J_ZH.filter (fun i => ctx.D ≤ b[i])).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiZH, hDbi⟩
    have hdeg_ci : b[i] ≤ ctx.H.degree (cB ⟨i, 0⟩) := by
      rw [← ctx.H.card_neighborFinset_eq_degree]
      have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      calc b[i] = ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (ctx.H.neighborFinset (cB ⟨i, 0⟩)).card := Finset.card_le_card (fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
              exact (mem_neighborFinset ..).mpr (hJZH_adj i hiZH l))
    have hdeg_H : ctx.H.degree (cB ⟨i, 0⟩) ≤ ctx.D - 1 := ctx.hdegH (cB ⟨i, 0⟩)
    omega
  have hJK_pack : ∑ i ∈ J_K, (b[i] + 1) ≤ (w.K_star.card - U_K.card) + w.b_star := by
    let V_in : Fin b.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)).filter (· ∈ w.K_star \ U_K)
    let L_out : Fin b.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).filter (· ∉ w.K_star)
    have hper : ∀ i ∈ J_K, b[i] + 1 ≤ (V_in i).card + (L_out i).card := fun i hi => by
      obtain ⟨_, hc0K, _⟩ := (Finset.mem_filter.mp hi).2.2
      have hinj : Function.Injective (fun j : Fin (b[i] + 1) => cB ⟨i, j⟩) :=
        fun _ _ heq => eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
      let S_all := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)
      have hcard_all : S_all.card = b[i] + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsub : S_all ⊆ V_in i ∪ L_out i := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        by_cases hxK : cB ⟨i, j⟩ ∈ w.K_star
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
             Finset.mem_sdiff.mpr ⟨hxK, fun hu => hBadj_notU i j (Finset.mem_union_right _ hu)⟩⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hxK⟩)
          have hj0 : j.val ≠ 0 := fun h0 => by
            have hj_eq0 : j = 0 := Fin.ext h0; rw [hj_eq0] at hxK; exact hxK hc0K
          let l : Fin b[i] := ⟨j.val - 1, by omega⟩
          have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
          exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hj_eq]⟩
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      rw [hcard_all] at hle; exact hle
    have hV_disj : (J_K : Set (Fin b.length)).PairwiseDisjoint V_in := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cB.injective heq)).1.symm
    have hsum_V : ∑ i ∈ J_K, (V_in i).card ≤ w.K_star.card - U_K.card := by
      rw [← Finset.card_biUnion hV_disj, ← Finset.card_sdiff_of_subset hUK_sub]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact (Finset.mem_filter.mp hxi).2)
    have hL_le_deg : ∀ i ∈ J_K, (L_out i).card ≤ (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := fun i hi => by
      obtain ⟨_, hc0K, _⟩ := (Finset.mem_filter.mp hi).2.2
      rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun y hy => ?_)
      rcases Finset.mem_filter.mp hy with ⟨hyim, hnotK⟩
      rcases Finset.mem_image.mp hyim with ⟨l, _, rfl⟩
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hBadj.1, fun K hKm hboth => ?_⟩)
      by_cases hKe : K = w.K_star
      · exact hnotK (hKe ▸ hboth.2)
      · exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm w.hK hKe) hboth.1 hc0K
    have hinj_c : Set.InjOn (fun i : Fin b.length => cB ⟨i, 0⟩) (J_K : Set (Fin b.length)) :=
      fun _ _ _ _ h => congrArg Sigma.fst (cB.injective h)
    have hsum_L : ∑ i ∈ J_K, (L_out i).card ≤ w.b_star := by
      calc ∑ i ∈ J_K, (L_out i).card
          ≤ ∑ i ∈ J_K, (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := Finset.sum_le_sum hL_le_deg
        _ = ∑ x ∈ J_K.image (fun i => cB ⟨i, 0⟩), (delIntEdgesList ctx.G ctx.Ks).degree x :=
            (Finset.sum_image (f := fun x => (delIntEdgesList ctx.G ctx.Ks).degree x) hinj_c).symm
        _ ≤ ∑ x ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree x := Finset.sum_le_sum_of_subset (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.2.choose_spec.1)
        _ ≤ w.b_star := w.hbstar_deg
    have htot : ∑ i ∈ J_K, (b[i] + 1) ≤ (∑ i ∈ J_K, (V_in i).card) + ∑ i ∈ J_K, (L_out i).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper
    omega
  set f_in : ℕ → ℕ := fun h => (J_K.filter (fun i => h ≤ b[i])).card
  set f_H : ℕ → ℕ := fun h => (J_ZH.filter (fun i => h ≤ b[i])).card
  have hf_in_anti : ∀ h₁ h₂, h₁ ≤ h₂ → f_in h₂ ≤ f_in h₁ := fun _ _ hle =>
    Finset.card_le_card (fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨h1, h2⟩; exact Finset.mem_filter.mpr ⟨h1, le_trans hle h2⟩)
  have hcov_b' : ∀ h, 2 ≤ h → countGe b' h ≤ f_in h + f_H h := fun h hh2 => by
    have h1 : countGe b' h ≤ (J_rem.filter (fun i => h ≤ b[i])).card :=
      countGe_drop_le_filter_card (w.W₂ + ctx.X.card) h J_rem hJrem_card hb_val.2.2
    have hsub : J_rem.filter (fun i => h ≤ b[i]) ⊆
        J_K.filter (fun i => h ≤ b[i]) ∪ J_ZH.filter (fun i => h ≤ b[i]) := by
      intro i hi; rcases Finset.mem_filter.mp hi with ⟨hir, hbi⟩
      by_cases hK : ∃ j : Fin b[i], cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, j.succ⟩ ∈ w.K_star
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hir, le_trans hh2 hbi, hK⟩, hbi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hir, le_trans hh2 hbi, hK⟩, hbi⟩)
    exact le_trans h1 (le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..))
  have hf_in_pack : 3 * f_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, f_in h ≤
      w.w_star + 1 + (w.w_star + 1 - s) + w.b_star + Z_used.card := by
    have hf2 : f_in 2 = J_K.card := by
      dsimp only [f_in]; congr 1
      exact Finset.filter_eq_self.mpr (fun i hi => (Finset.mem_filter.mp hi).2.1)
    have hsum3 : ∑ h ∈ Finset.Icc 3 ctx.D, f_in h ≤ ∑ i ∈ J_K, (b[i] - 2) := by
      have hcomm : ∑ h ∈ Finset.Icc 3 ctx.D, (J_K.filter (fun i => h ≤ b[i])).card =
          ∑ i ∈ J_K, ((Finset.Icc 3 ctx.D).filter (fun h => h ≤ b[i])).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hsub : (Finset.Icc 3 ctx.D).filter (fun h => h ≤ b[i]) ⊆ Finset.Icc 3 b[i] := fun h hh =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
    have h3 : 3 * J_K.card + ∑ i ∈ J_K, (b[i] - 2) = ∑ i ∈ J_K, (b[i] + 1) := by
      have h1 : 3 * J_K.card = ∑ _ ∈ J_K, 3 := by simp [mul_comm]
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by have := (Finset.mem_filter.mp hi).2.1; omega)
    rw [hf2]; omega
  set Y_in : ℕ → ℕ := fun h => min (countGe b' h) (f_in h)
  set Y_H : ℕ → ℕ := fun h => countGe b' h - Y_in h
  have hYin_anti : ∀ h₁ h₂, 2 ≤ h₁ → h₁ ≤ h₂ → Y_in h₂ ≤ Y_in h₁ := fun h₁ h₂ _ h12 =>
    min_le_min (countGe_antitone_val b' h12) (hf_in_anti h₁ h₂ h12)
  have hYHD0 : Y_H ctx.D = 0 := by
    have hc := hcov_b' ctx.D (by omega)
    dsimp only [Y_in, Y_H, f_H] at *; omega
  have hYH_le_z : ∀ h ∈ Finset.Icc 2 ctx.D, Y_H h ≤ z h := fun h hh => by
    have hc := hcov_b' h (Finset.mem_Icc.mp hh).1
    have hfz := hhit_le_z b (ctx.G \ R) cB J_ZH hJZH_adj hJZH_hitZ h hh
    dsimp only [Y_in, Y_H, f_H] at *; omega
  have hYH2_le : Y_H 2 ≤ Z.card - Z_used.card := by
    have h2 := hcov_b' 2 le_rfl
    have hfH2 : f_H 2 ≤ J_ZH.card := Finset.card_le_card (Finset.filter_subset ..)
    dsimp only [Y_in, Y_H]; omega
  have hpack3 : 3 * Y_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h ≤
      w.w_star + 1 + (w.w_star + 1 - s) + w.b_star + Z_used.card := by
    have hYle : ∀ h, Y_in h ≤ f_in h := fun _ => min_le_right ..
    have hsum_le : ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h ≤ ∑ h ∈ Finset.Icc 3 ctx.D, f_in h :=
      Finset.sum_le_sum (fun h _ => hYle h)
    have h2_le := hYle 2
    omega
  set S_lo_in := ∑ h ∈ Finset.Icc 2 m, Y_in h
  set S_hi_in := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_in h
  set S_lo_H := ∑ h ∈ Finset.Icc 2 m, Y_H h
  set S_hi_H := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_H h
  set Z_hi := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), z h
  have hsplit_2D : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 ctx.D, f h =
      (∑ h ∈ Finset.Icc 2 m, f h) + (∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), f h) + f ctx.D := by
    intro f
    have hu1 : Finset.Icc 2 ctx.D = Finset.Icc 2 m ∪ Finset.Icc (m + 1) ctx.D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) ctx.D) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hu2 : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu1, Finset.sum_union hd1, hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
  have hSlo_eq : ∑ h ∈ Finset.Icc 2 m, countGe b' h = S_lo_in + S_lo_H := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => by dsimp only [Y_in, Y_H]; omega)
  have hShi_eq : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b' h = S_hi_in + S_hi_H := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => by dsimp only [Y_in, Y_H]; omega)
  have hb'D_eq : countGe b' ctx.D = Y_in ctx.D := by
    dsimp only [Y_H, Y_in] at hYHD0 ⊢
    omega
  have hShi_H_le : S_hi_H ≤ Z_hi := Finset.sum_le_sum (fun h hh => hYH_le_z h (Finset.mem_Icc.mpr
    ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
  have hanti : (m + 1) * S_lo_in + (m - 1) * (S_hi_in + countGe b' ctx.D) ≤
      (m - 1) * (3 * Y_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h) := by
    have h1 := antitone_pack_weight_le hD5 Y_in hYin_anti
    have hm1D : ∑ h ∈ Finset.Icc (m + 1) ctx.D, Y_in h = S_hi_in + countGe b' ctx.D := by
      have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← hb'D_eq]; omega
    rw [hm1D] at h1; exact h1
  have hz_lo_bound : Z_used.card + S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h := by
    have hu : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 m := by simp only [Finset.mem_Icc]; omega
    have h3m : ∑ h ∈ Finset.Icc 3 m, Y_H h ≤ ∑ h ∈ Finset.Icc 3 m, z h :=
      Finset.sum_le_sum (fun h hh => hYH_le_z h (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
    have hZu_le_Z : Z_used.card ≤ Z.card := Finset.card_le_card hZu_sub
    dsimp only [S_lo_H]
    rw [hu, Finset.sum_insert hnot2, Finset.sum_insert hnot2]; omega
  refine ⟨S_lo_in, S_hi_in, Z_used.card, Z_hi - S_hi_H, S_lo_H + S_hi_H, B_hi, ?_, ?_, ?_, ?_, hBhi⟩
  · rw [hsplit_2D, hSlo_eq, hShi_eq]; omega
  · rw [hsplit_2D z]; omega
  · exact le_trans hanti (Nat.mul_le_mul_left _ hpack3)
  · rw [hShi_eq] at hmax; dsimp only [m, b', s] at hmax ⊢; omega

/-- Parameterized `1 ≤ countGe b' ctx.D` `Ma` closure for any `(a, b) ∈ ctx.F`. -/
theorem fitBdry_k0_bothFit_Ma_yD_pos_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (_hfitA : excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length ≤ w.K_star.card)
    (hfitB : excessSum (b.drop (w.W₂ + ctx.X.card)) + 2 * (b.drop (w.W₂ + ctx.X.card)).length ≤ w.K_star.card)
    (hMa : ∀ h ∈ Finset.Icc 2 ctx.D,
      layerW ctx.F h + (w.w_star + 1 - (a.drop w.W₁).length) ≤
        ctx.Δ + countGe (b.drop (w.W₂ + ctx.X.card)) h)
    (hyD1 : 1 ≤ countGe (b.drop (w.W₂ + ctx.X.card)) ctx.D) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hKb := ctx.hK_bounds w.hK
  have hDb_par := (ctx.hcomp w.K_star w.hK).hb_par
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  set a' := a.drop w.W₁
  set b' := b.drop (w.W₂ + ctx.X.card)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val (w.W₂ + ctx.X.card) (by rw [List.length_drop] at ht_pos; omega)
  have hs_le : a'.length ≤ w.w_star := by omega
  have h6yD : 6 * countGe b' ctx.D ≤ 2 * w.w_star + 1 := by
    rw [← hKcard]
    have hsum : b'.sum = b'.length + excessSum b' := list_sum_eq_len_add_excessSum hb'_val
    have hge : ctx.D * countGe b' ctx.D ≤ b'.sum := by
      have h1 : ∀ l : List ℕ, ctx.D * countGe l ctx.D ≤ l.sum := by
        intro l; induction l with
        | nil => simp [countGe]
        | cons x xs ih =>
          unfold countGe at ih ⊢; rw [List.filter_cons, List.sum_cons]
          by_cases hx : ctx.D ≤ x
          · simp only [decide_eq_true hx, ↓reduceIte, List.length_cons, Nat.mul_add, mul_one]; omega
          · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]; omega
      exact h1 b'
    have hlen : countGe b' ctx.D ≤ b'.length := by unfold countGe; exact List.length_filter_le ..
    have h5 : 5 * countGe b' ctx.D ≤ ctx.D * countGe b' ctx.D := Nat.mul_le_mul_right _ hD5
    omega
  obtain ⟨_, hdeg4, hdef, hsum_deg⟩ := fitBdry_K_deg_props ctx w.hK
  obtain ⟨U_dom, hUdom_sub, hUdom_dom, hUdom_card⟩ :=
    exists_dom_set_deg5 ctx.G w.K_star w.b_star hdeg4 hdef
  have hs_le_Udom : a'.length ≤ U_dom.card := by
    by_contra hlt; push Not at hlt
    have h0 := dominating_kills_top_star (by omega) ctx.hdegG ha_val hb_val hArr
      w.hK w.hKs₁ ctx.hdegH hUdom_sub hUdom_dom hlt
    change countGe b' ctx.D = 0 at h0; omega
  have hdom : 1000000 * a'.length ≤ 417649 * (2 * w.w_star + 1) + 50421 * w.b_star := by
    rw [← hKcard]; exact le_trans (Nat.mul_le_mul_left _ hs_le_Udom) hUdom_card
  obtain ⟨U_pdom, hUp_sub, hUp_unc, hUp_card⟩ :=
    exists_partial_dom_set_deg5 ctx.G w.K_star w.b_star hsum_deg hyD1 (by rw [hKcard]; exact h6yD)
  have hs_le_Up : a'.length ≤ U_pdom.card := by
    by_contra hlt; push Not at hlt
    exact partial_dom_kills_top_star_blue (by omega) ctx.hdegG ha_val hb_val hArr
      ctx.hdegH hUp_sub hlt hUp_unc
  have hpdom : 360 * a'.length + 360 * countGe b' ctx.D ≤
      149 * (2 * w.w_star + 1) + 48 * w.b_star + 360 := by
    rw [← hKcard]; have := Nat.mul_le_mul_left 360 hs_le_Up; omega
  obtain ⟨Z, z, hH₀_deg, _, hz2, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) ≤ z h := fun h hh =>
    htau_all h hh 0 (h - 1) (by omega) (Or.inl rfl)
  obtain ⟨S_lo_in, S_hi_in, z2_eff, Z_hi_eff, S_H_extra, B_hi,
      hsum_b', hz_sum, hpack, hmax, hBhi⟩ :=
    fitBdry_pack_b'_combined_ab w hmem hs_pos hs_le Z z hH₀_deg hz2 htau hhit_le_z
  change (∑ h ∈ Finset.Icc 2 ctx.D, countGe b' h) =
    S_lo_in + S_hi_in + countGe b' ctx.D + S_H_extra at hsum_b'
  change (ctx.D / 2 + 1) * S_lo_in + (ctx.D / 2 - 1) * (S_hi_in + countGe b' ctx.D) ≤
    (ctx.D / 2 - 1) * (w.w_star + 1 + (w.w_star + 1 - a'.length) + w.b_star + z2_eff) at hpack
  change S_hi_in ≤ (ctx.D - 1 - ctx.D / 2) * (w.w_star + 1 - a'.length) + B_hi + Z_hi_eff at hmax
  have harith := fitBdry_k0_bothFit_yD_pos_arith hD5 (by omega) hKb.1 hDb_par (by omega)
    hs_pos hs_le hyD1 h6yD hdom hpdom hpack hmax hBhi
  clear hUdom_card hdom hpdom hpack hmax
  have hsum_2D : ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h ≤
      (ctx.D - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
    have h1 := Finset.sum_le_sum hMa
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h1
    have hcard : ctx.D + 1 - 2 = ctx.D - 1 := by omega
    rw [hcard] at h1; omega
  have hW1 := fitBdry_W1_le_add_Z_eH0 ctx Z
  have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
    have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu, Finset.sum_insert (by simp)]
  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
    have hDmul : ctx.Δ + (ctx.D - 1) * ctx.Δ = ctx.D * ctx.Δ := by
      calc ctx.Δ + (ctx.D - 1) * ctx.Δ = (1 + (ctx.D - 1)) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
    rw [hsplit1D]; omega
  have hneed := ctx.hneed
  have he_tot := ctx.he_tot
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
  omega

/-! ### 2. `fitBdry_k0_bothFit_Ma_yD_zero_ab` & `fitBdry_k0_bothFit_Ma_rem_close_pub` -/

/-- Unconditional degree-`≥ 2` vertex packing of `b` inside `Ks₂ ∪ (w.K_star \ U_R)` for any
`(a, b) ∈ ctx.F` with `ctx.X.card + 1 ≤ (a.drop w.W₁).length ≤ w.w_star`. -/
lemma fitBdry_deg2_pack_b_uncond_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hX_s : ctx.X.card + 1 ≤ (a.drop w.W₁).length)
    (hs_le : (a.drop w.W₁).length ≤ w.w_star)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin ctx.N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ l0 : Fin l[i], ctx.H.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩)) →
      (∀ i ∈ J, ∃ l0 : Fin (l[i] + 1), c ⟨i, l0⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ l[i])).card ≤ z h) :
    ∃ (Y_in Y_H : ℕ → ℕ),
      (∀ h ∈ Finset.Icc 2 ctx.D, countGe b h = Y_in h + Y_H h) ∧
      (∀ h ∈ Finset.Icc 2 ctx.D, Y_H h ≤ z h) ∧
      (∀ h₁ h₂, 2 ≤ h₁ → h₁ ≤ h₂ → Y_in h₂ ≤ Y_in h₁) ∧
      3 * Y_in 2 + (∑ h ∈ Finset.Icc 3 ctx.D, Y_in h) ≤
        (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)) +
          (w.w_star + 1 + (w.w_star + 1 - (a.drop w.W₁).length) + ctx.X.card + w.b_star) := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hb_le_D : ∀ y ∈ b, y ≤ ctx.D := (caseII_seq_le_D ctx hmem).2
  set s := (a.drop w.W₁).length
  have hs_pos : 1 ≤ s := by omega
  set r := s - 1 - ctx.X.card
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := r) (by omega)
  let S_vc := ctx.X ∪ U_R
  have hSvc_le : S_vc.card ≤ s - 1 := le_trans (Finset.card_union_le ..) (by omega)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ S_vc ∨ v ∈ S_vc)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inr hu)
      · exact Or.inr (Or.inl hv)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1) hSvc_le
    (fun _ _ ⟨_, h⟩ => h)
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let V_avail : Finset (Fin ctx.N) := Ks₂.biUnion id ∪ (w.K_star \ U_R)
  have hV_avail_card : V_avail.card ≤ (∑ K ∈ Ks₂, K.card) + (w.K_star.card - r) := by
    have h1 := Finset.card_union_le (Ks₂.biUnion id) (w.K_star \ U_R)
    have h2 : (Ks₂.biUnion id).card ≤ ∑ K ∈ Ks₂, K.card := Finset.card_biUnion_le
    have h3 := Finset.card_sdiff_add_card_eq_card hUR_sub
    dsimp only [V_avail]; omega
  let J2 := Finset.univ.filter (fun i : Fin b.length => 2 ≤ b[i])
  let J2_in := J2.filter (fun i => cB ⟨i, 0⟩ ∈ V_avail)
  let J2_H := J2 \ J2_in
  let Y_in : ℕ → ℕ := fun h => (J2_in.filter (fun i => h ≤ b[i])).card
  let Y_H : ℕ → ℕ := fun h => (J2_H.filter (fun i => h ≤ b[i])).card
  have hJ2H_adj : ∀ i ∈ J2_H, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
    intro i hi l
    have hnotV : cB ⟨i, 0⟩ ∉ V_avail := fun hV =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hV⟩)
    have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    have h0notS : cB ⟨i, 0⟩ ∉ S_vc := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inl h)⟩
    have hlnotS : cB ⟨i, l.succ⟩ ∉ S_vc := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inr h)⟩
    refine ⟨(delIntEdgesList_adj_iff ..).mpr ⟨hBadj.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩,
      fun h => h0notS (Finset.mem_union_left _ h), fun h => hlnotS (Finset.mem_union_left _ h)⟩
    by_cases hKe : K = w.K_star
    · subst hKe
      exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h0K, fun h => h0notS (Finset.mem_union_right _ h)⟩))
    · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
      by_cases h1 : K ∈ w.Ks₁
      · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, h1, h0K, hlK⟩⟩
      · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, h0K⟩))
  refine ⟨Y_in, Y_H, ?_, ?_, ?_, ?_⟩
  · intro h hh
    have hh2 := (Finset.mem_Icc.mp hh).1
    rw [countGe_eq_card_fin]
    have hdisj : Disjoint (J2_in.filter (fun i => h ≤ b[i])) (J2_H.filter (fun i => h ≤ b[i])) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, J2, J2_in, J2_H]
    constructor
    · intro hle
      by_cases hV : cB ⟨i, 0⟩ ∈ V_avail
      · exact Or.inl ⟨⟨by omega, hV⟩, hle⟩
      · exact Or.inr ⟨⟨by omega, fun h' => hV h'.2⟩, hle⟩
    · rintro (⟨_, hle⟩ | ⟨_, hle⟩) <;> exact hle
  · intro h hh
    refine hhit_le_z b (ctx.G \ R) cB J2_H hJ2H_adj (fun i hi => ?_) h hh
    by_contra hnoZ; push Not at hnoZ
    have hbi2 : 2 ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    let L : Finset (Fin ctx.N) := (Finset.univ : Finset (Fin b[i])).image (fun l : Fin b[i] => cB ⟨i, l.succ⟩)
    have hL_card : 2 ≤ L.card := by
      have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) := fun _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
    have hL_sub : L ⊆ (deleteVertsEdges ctx.H Z).neighborFinset (cB ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      exact (mem_neighborFinset ..).mpr ⟨hJ2H_adj i hi l, hnoZ 0, hnoZ l.succ⟩
    have hle := Finset.card_le_card hL_sub
    rw [(deleteVertsEdges ctx.H Z).card_neighborFinset_eq_degree] at hle
    have := hH₀_deg (cB ⟨i, 0⟩); omega
  · intro h₁ h₂ _ hle
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, le_trans hle (Finset.mem_filter.mp hi).2⟩)
  · have hsum_J2in : 3 * Y_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, (b[i] + 1) := by
      have hswap : ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, (b[i] - 2) := by
        have h1 : ∀ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, if h ≤ b[i] then 1 else 0 := fun _ _ => by
          dsimp only [Y_in]; rw [Finset.sum_boole, Nat.cast_id]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        have hbi_le : b[i] ≤ ctx.D := hb_le_D b[i] (List.getElem_mem i.isLt)
        have hbi_ge : 2 ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have heq : (Finset.Icc 3 ctx.D).filter (fun h => h ≤ b[i]) = Finset.Icc 3 b[i] := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      have hY2 : Y_in 2 = J2_in.card := by
        dsimp only [Y_in]; congr 1; ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact fun hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      rw [hY2, hswap]
      have h3 : 3 * J2_in.card = ∑ _ ∈ J2_in, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h3, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; omega)
    rw [hsum_J2in]
    let V_i : Fin b.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)).filter (· ∈ V_avail)
    let L_out : Fin b.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).filter (· ∉ V_avail)
    have hper_i : ∀ i ∈ J2_in, b[i] + 1 ≤ (V_i i).card + (L_out i).card := fun i hi => by
      have hc0V : cB ⟨i, 0⟩ ∈ V_avail := (Finset.mem_filter.mp hi).2
      have hinj : Function.Injective (fun j : Fin (b[i] + 1) => cB ⟨i, j⟩) :=
        fun _ _ heq => eq_of_heq (Sigma.mk.inj (cB.injective heq)).2
      let S_all := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)
      have hcard_all : S_all.card = b[i] + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsub : S_all ⊆ V_i i ∪ L_out i := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        by_cases hxV : cB ⟨i, j⟩ ∈ V_avail
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hxV⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hxV⟩)
          have hj0 : j.val ≠ 0 := fun h0 => by
            have hj_eq0 : j = 0 := Fin.ext h0; rw [hj_eq0] at hxV; exact hxV hc0V
          let l : Fin b[i] := ⟨j.val - 1, by omega⟩
          have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
          exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hj_eq]⟩
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      rw [hcard_all] at hle; exact hle
    have hV_disj : (J2_in : Set (Fin b.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cB.injective heq)).1.symm
    have hsum_V : ∑ i ∈ J2_in, (V_i i).card ≤ V_avail.card := by
      rw [← Finset.card_biUnion hV_disj]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact (Finset.mem_filter.mp hxi).2)
    let K_blue := insert w.K_star Ks₂
    have hKstar_not_Ks2 : w.K_star ∉ Ks₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    have hL_le_deg : ∀ i ∈ J2_in, (L_out i).card ≤ (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := fun i hi => by
      have hc0V : cB ⟨i, 0⟩ ∈ V_avail := (Finset.mem_filter.mp hi).2
      have h0_K : ∃ K ∈ K_blue, cB ⟨i, 0⟩ ∈ K := by
        rcases Finset.mem_union.mp hc0V with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK2, h0K⟩
          exact ⟨K, Finset.mem_insert_of_mem hK2, h0K⟩
        · exact ⟨w.K_star, Finset.mem_insert_self .., (Finset.mem_sdiff.mp h2).1⟩
      rcases h0_K with ⟨K0, hK0_blue, h0K0⟩
      have hK0_m : K0 ∈ ctx.Ks := by
        rcases Finset.mem_insert.mp hK0_blue with rfl | hK2
        · exact w.hK
        · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK2).1)
      rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun y hy => ?_)
      rcases Finset.mem_filter.mp hy with ⟨hyim, hnotV⟩
      rcases Finset.mem_image.mp hyim with ⟨l, _, rfl⟩
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr
        ⟨hBadj.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩)
      have hKe : K = K0 := by
        by_contra hne
        exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm hK0_m hne) h0K h0K0
      subst hKe
      rcases Finset.mem_insert.mp hK0_blue with rfl | hK2
      · have hlnotU : cB ⟨i, l.succ⟩ ∉ U_R := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inr (Finset.mem_union_right _ h))⟩
        exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hlK, hlnotU⟩))
      · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK2, hlK⟩))
    have hinj_c : Set.InjOn (fun i : Fin b.length => cB ⟨i, 0⟩) (J2_in : Set (Fin b.length)) :=
      fun _ _ _ _ h => congrArg Sigma.fst (cB.injective h)
    have hsum_L : ∑ i ∈ J2_in, (L_out i).card ≤ (∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K) + w.b_star := by
      calc ∑ i ∈ J2_in, (L_out i).card
          ≤ ∑ i ∈ J2_in, (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := Finset.sum_le_sum hL_le_deg
        _ = ∑ x ∈ J2_in.image (fun i => cB ⟨i, 0⟩), (delIntEdgesList ctx.G ctx.Ks).degree x :=
            (Finset.sum_image (f := fun x => (delIntEdgesList ctx.G ctx.Ks).degree x) hinj_c).symm
        _ ≤ ∑ x ∈ K_blue.biUnion id, (delIntEdgesList ctx.G ctx.Ks).degree x :=
            Finset.sum_le_sum_of_subset (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              rcases Finset.mem_union.mp (Finset.mem_filter.mp hi).2 with h1 | h2
              · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK2, h0K⟩
                exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_insert_of_mem hK2, h0K⟩
              · exact Finset.mem_biUnion.mpr ⟨w.K_star, Finset.mem_insert_self .., (Finset.mem_sdiff.mp h2).1⟩)
        _ = ∑ K ∈ K_blue, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x := by
            refine Finset.sum_biUnion (fun K₁ hK₁ K₂ hK₂ hne => ?_)
            have hm1 : K₁ ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK₁ with rfl | h2
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h2).1)
            have hm2 : K₂ ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK₂ with rfl | h2
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h2).1)
            exact ctx.hdisj.forall hm1 hm2 hne
        _ ≤ ∑ K ∈ K_blue, bdryDef ctx.G ctx.D K := Finset.sum_le_sum (fun K hK => by
            have hKm : K ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK with rfl | h2
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h2).1)
            exact sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm))
        _ = (∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K) + w.b_star := by
            rw [Finset.sum_insert hKstar_not_Ks2, add_comm]; rfl
    have hsum_add : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) =
        (∑ K ∈ Ks₂, K.card) + ∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K := Finset.sum_add_distrib
    have htot : ∑ i ∈ J2_in, (b[i] + 1) ≤ (∑ i ∈ J2_in, (V_i i).card) + ∑ i ∈ J2_in, (L_out i).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper_i
    change ∑ i ∈ J2_in, (b[i] + 1) ≤ (∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K)) +
        (w.w_star + 1 + (w.w_star + 1 - s) + ctx.X.card + w.b_star)
    omega

private lemma blue_D_star_center_mem_rem {ctx : CaseIICtx} {b : List ℕ}
    {Ks_R : Finset (Finset (Fin ctx.N))} {U_R : Finset (Fin ctx.N)}
    {R : SimpleGraph (Fin ctx.N)}
    (hR_K : ∀ K ∈ Ks_R, ∀ u v, ctx.G.Adj u v → u ∈ K → v ∈ K → R.Adj u v)
    (hR_U : ∀ u v, ctx.G.Adj u v → (u ∈ U_R ∨ v ∈ U_R) → R.Adj u v)
    (cB : (starForestL b).Copy (ctx.G \ R))
    (i : Fin b.length) (hDi : ctx.D ≤ b[i])
    (hnoX : ¬ ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ U_R) :
    ∃ K ∈ ctx.Ks.toFinset \ Ks_R,
      cB ⟨i, 0⟩ ∈ K ∧ ¬ (∀ x ∈ K, x ∈ U_R ∨ ∃ v ∈ U_R, ctx.G.Adj v x) := by
  have hD5 := ctx.hD5
  have hleaf_inj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) :=
    fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
  have hBadj : ∀ l : Fin b[i], (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := fun l =>
    cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
  have hnotU : ∀ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∉ U_R := fun j hj => by
    by_cases hj0 : j.val = 0
    · have h0 : j = 0 := Fin.ext hj0; rw [h0] at hj
      let l0 : Fin b[i] := ⟨0, by omega⟩
      exact (hBadj l0).2 (hR_U _ _ (hBadj l0).1 (Or.inl hj))
    · let l : Fin b[i] := ⟨j.val - 1, by omega⟩
      have hl : j = l.succ := Fin.ext (by dsimp [l]; omega)
      rw [hl] at hj
      exact (hBadj l).2 (hR_U _ _ (hBadj l).1 (Or.inr hj))
  have hnotX_all : ∀ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∉ ctx.X := fun j hj =>
    hnoX ⟨j, Finset.mem_sdiff.mpr ⟨hj, hnotU j⟩⟩
  have hnot_dom : ¬ (∃ v ∈ U_R, ctx.G.Adj v (cB ⟨i, 0⟩)) := by
    rintro ⟨v, hvU, hvadj⟩
    let L := (Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)
    have hv_notL : v ∉ L := by
      intro hvL; rcases Finset.mem_image.mp hvL with ⟨l, _, rfl⟩; exact hnotU l.succ hvU
    have hsub : insert v L ⊆ ctx.G.neighborFinset (cB ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyL
      · exact (mem_neighborFinset ..).mpr hvadj.symm
      · rcases Finset.mem_image.mp hyL with ⟨l, _, rfl⟩; exact (mem_neighborFinset ..).mpr (hBadj l).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_notL, Finset.card_image_of_injective _ hleaf_inj,
        Finset.card_univ, Fintype.card_fin, ctx.G.card_neighborFinset_eq_degree] at hc
    have := ctx.hdegG (cB ⟨i, 0⟩); omega
  by_cases hexK : ∃ K ∈ ctx.Ks.toFinset \ Ks_R, cB ⟨i, 0⟩ ∈ K
  · rcases hexK with ⟨K, hKm, h0K⟩
    refine ⟨K, hKm, h0K, fun hdom => ?_⟩
    rcases hdom (cB ⟨i, 0⟩) h0K with h0U | hnbU
    · exact hnotU 0 h0U
    · exact hnot_dom hnbU
  · exfalso
    have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
        ctx.H.neighborFinset (cB ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      refine (mem_neighborFinset ..).mpr ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨(hBadj l).1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩,
        hnotX_all 0, hnotX_all l.succ⟩
      by_cases hKR : K ∈ Ks_R
      · exact (hBadj l).2 (hR_K K hKR _ _ (hBadj l).1 h0K hlK)
      · exact hexK ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, hKR⟩, h0K⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
        ctx.H.card_neighborFinset_eq_degree] at hc
    have hdeg_H : ctx.H.degree (cB ⟨i, 0⟩) ≤ ctx.D - 1 := ctx.hdegH (cB ⟨i, 0⟩)
    omega

/-- When `w.W₁ < a₁.length ≤ w.W₁ + ctx.X.card`, putting `E(w.Ks₁)` and `X_R ⊆ ctx.X` of size
`a₁.length - 1 - w.W₁` in Red forces `a₁.length + countGe b₁ ctx.D - 1 ≤ w.W₁ + cap* + capK2 + ctx.X.card`! -/
lemma fitBdry_k0_bothFit_Ma_WD_small_cap_X {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a₁ b₁ : List ℕ} (hmem₁ : (a₁, b₁) ∈ ctx.F)
    (ha₁_gt : w.W₁ < a₁.length) (ha₁_le : a₁.length ≤ w.W₁ + ctx.X.card) :
    a₁.length + countGe b₁ ctx.D - 1 ≤
      w.W₁ + (w.K_star.card + w.b_star) / (ctx.D + 1) +
        (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
        ctx.X.card := by
  have hD5 := ctx.hD5
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set cap_s := (w.K_star.card + w.b_star) / (ctx.D + 1)
  set capK2 := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)
  set r_X := a₁.length - 1 - w.W₁
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq (s := ctx.X) (n := r_X) (by omega)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ X_R ∨ v ∈ X_R)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inr hu)
      · exact Or.inr (Or.inl hv)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hs1_pos : 1 ≤ (a₁.drop w.W₁).length := by rw [List.length_drop]; omega
  obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem₁ hs1_pos (R := R) (fun _ _ h => h.1)
    (by rw [List.length_drop, hXR_card]; omega) (fun _ _ ⟨_, h⟩ => h)
  let BigB := Finset.univ.filter (fun i : Fin b₁.length => ctx.D ≤ b₁[i])
  let J_X := BigB.filter (fun i => ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R)
  let J_K := fun K : Finset (Fin ctx.N) => BigB.filter (fun i => cB ⟨i, 0⟩ ∈ K)
  have hJX : J_X.card ≤ ctx.X.card - r_X := by
    have h1 := card_stars_hitting_set_le_fb hNpos cB J_X (ctx.X \ X_R) (fun _ hi => (Finset.mem_filter.mp hi).2)
    rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card] at h1; exact h1
  have hJK_cap : ∀ K ∈ ctx.Ks, (J_K K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
    (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [mul_comm]
      exact card_D_stars_centered_in_K_le_mb sdiff_le cB hK (J_K K)
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
        (fun i hi => (Finset.mem_filter.mp hi).2))
  have hBig_sub : BigB ⊆ J_X ∪ (J_K w.K_star ∪ Ks₂.biUnion J_K) := by
    intro i hi
    by_cases hhitX : ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hhitX⟩)
    · refine Finset.mem_union_right _ ?_
      obtain ⟨K, hKm, h0K, _⟩ := blue_D_star_center_mem_rem (Ks_R := w.Ks₁) (U_R := X_R) (R := R)
        (fun K hK _ _ hG hu hv => ⟨hG, Or.inl ⟨K, hK, hu, hv⟩⟩)
        (fun _ _ hG hU => ⟨hG, Or.inr hU⟩) cB i (Finset.mem_filter.mp hi).2 hhitX
      rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotK1⟩
      by_cases hKs : K = w.K_star
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hKs ▸ h0K⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKs, hK_all⟩, hnotK1⟩,
           Finset.mem_filter.mpr ⟨hi, h0K⟩⟩)
  have hKs2_le : (Ks₂.biUnion J_K).card ≤ capK2 :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K hK =>
      hJK_cap K (List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK).1).2)))
  have hKs_le : (J_K w.K_star).card ≤ cap_s := hJK_cap w.K_star w.hK
  have hBigB : countGe b₁ ctx.D = BigB.card := countGe_eq_card_filter_fin_mb b₁ ctx.D
  have h1 := Finset.card_le_card hBig_sub
  have h2 := Finset.card_union_le J_X (J_K w.K_star ∪ Ks₂.biUnion J_K)
  have h3 := Finset.card_union_le (J_K w.K_star) (Ks₂.biUnion J_K)
  have ha1_eq : a₁.length - 1 = w.W₁ + r_X := by omega
  omega

set_option maxHeartbeats 800000 in
/-- Closes `ctx.Goal` for any `(a, b) ∈ ctx.F` with `ctx.X.card + 1 ≤ a'.length`, `a'` fitting in
`w.K_star`, `countGe b' ctx.D = 0`, `1 ≤ countGe b ctx.D`, `hMa` on `Icc 2 (ctx.D - 1)`, and
`layerW ctx.F ctx.D + (w.W₂ + ctx.X.card + (w.w_star + 1 - a'.length)) ≤ ctx.Δ + countGe b ctx.D`. -/
theorem fitBdry_k0_bothFit_Ma_yD_zero_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hX_s : ctx.X.card + 1 ≤ (a.drop w.W₁).length)
    (hfitA : excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length ≤ w.K_star.card)
    (hMa : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - (a.drop w.W₁).length) ≤
        ctx.Δ + countGe (b.drop (w.W₂ + ctx.X.card)) h)
    (hMa_D : layerW ctx.F ctx.D +
      (w.W₂ + ctx.X.card + (w.w_star + 1 - (a.drop w.W₁).length)) ≤ ctx.Δ + countGe b ctx.D)
    (hyD0 : countGe (b.drop (w.W₂ + ctx.X.card)) ctx.D = 0)
    (hybD1 : 1 ≤ countGe b ctx.D) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hKb := ctx.hK_bounds w.hK
  have hDb_par := (ctx.hcomp w.K_star w.hK).hb_par
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  set a' := a.drop w.W₁
  set b' := b.drop (w.W₂ + ctx.X.card)
  set s := a'.length
  set c := w.w_star + 1 - s
  set m := ctx.D / 2
  have hs_pos : 1 ≤ s := by omega
  have hs_le : s ≤ w.w_star := by omega
  have hybD_le : countGe b ctx.D ≤ w.W₂ + ctx.X.card := by
    have h1 : countGe b' ctx.D = countGe b ctx.D - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone hb_val.2.2 (w.W₂ + ctx.X.card) ctx.D
    omega
  set dD := w.W₂ + ctx.X.card - countGe b ctx.D
  have hWD_dD : layerW ctx.F ctx.D + c + dD ≤ ctx.Δ := by omega
  obtain ⟨Z, z, hH₀_deg, _, _, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) ≤ z h := fun h hh =>
    htau_all h hh 0 (h - 1) (by omega) (Or.inl rfl)
  have hW1_top := fitBdry_W1_le_add_Z_eH0 ctx Z
  by_cases hhi0 : countGe b' (m + 1) = 0
  · have hlo_sum : ∑ h ∈ Finset.Icc 2 m, layerW ctx.F h ≤
        (m - 1) * ctx.Δ + (m - 1) * c + ∑ h ∈ Finset.Icc 2 m, z h := by
      have hper : ∀ h ∈ Finset.Icc 2 m, layerW ctx.F h ≤ ctx.Δ + c + z h := fun h hh => by
        have hh_Icc : h ∈ Finset.Icc 2 (ctx.D - 1) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩
        have h1' := hMa h hh_Icc
        have h2 := fitBdry_U_bound_b'_ab w hmem hs_pos hfitA (Finset.mem_Icc.mp hh).1
        have h3 := htau h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
        change countGe b' h ≤ (2 * c - excessSum a') + tauAB ctx.H 0 (h - 1) at h2
        omega
      have hs := Finset.sum_le_sum hper
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
      have hcard : m + 1 - 2 = m - 1 := by omega
      rw [hcard] at hs; exact hs
    have hhi_sum : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h + (ctx.D - 1 - m) * c ≤
        (ctx.D - 1 - m) * ctx.Δ := by
      have hper : ∀ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h + c ≤ ctx.Δ := fun h hh => by
        have h1 := hMa h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        have h0 : countGe b' h = 0 := by have := countGe_antitone_val b' (Finset.mem_Icc.mp hh).1; omega
        omega
      have hs := Finset.sum_le_sum hper
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
      have hcard : ctx.D - 1 + 1 - (m + 1) = ctx.D - 1 - m := by omega
      rw [hcard] at hs; exact hs
    have hmc : (m - 1) * c ≤ (ctx.D - 1 - m) * c := Nat.mul_le_mul_right c (by omega)
    have hsum_z_le : ∑ h ∈ Finset.Icc 2 m, z h ≤ ∑ h ∈ Finset.Icc 2 ctx.D, z h :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
    have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        layerW ctx.F 1 + (∑ h ∈ Finset.Icc 2 m, layerW ctx.F h) +
        (∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h) + layerW ctx.F ctx.D := by
      have hu1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hu2 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hu3 : Finset.Icc 2 (ctx.D - 1) = Finset.Icc 2 m ∪ Finset.Icc (m + 1) (ctx.D - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd3 : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) (ctx.D - 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hu1, Finset.sum_insert (by simp), hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          hu3, Finset.sum_union hd3]; omega
    have hDmul : ctx.Δ + (m - 1) * ctx.Δ + (ctx.D - 1 - m) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
      calc ctx.Δ + (m - 1) * ctx.Δ + (ctx.D - 1 - m) * ctx.Δ + ctx.Δ
          = (1 + (m - 1) + (ctx.D - 1 - m) + 1) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by congr 1; omega
    have hneed := ctx.hneed
    have he_tot := ctx.he_tot
    change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
    omega
  · set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
    set W2 := w.W₂
    set nK2 := Ks₂.card
    set B2 := ∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K
    set capK2 := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)
    have hKs₂_mem : ∀ K ∈ Ks₂, K ∈ ctx.Ks := fun K hK =>
      List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK).1).2
    obtain ⟨_, hdeg4_s, hdef_s, _⟩ := fitBdry_K_deg_props ctx w.hK
    obtain ⟨U_star, hUstar_sub, hUstar_dom, hUstar_card⟩ :=
      exists_dom_set_deg5 ctx.G w.K_star w.b_star hdeg4_s hdef_s
    have hU_K2_ex : ∀ K ∈ Ks₂, ∃ U ⊆ K, (∀ x ∈ K, x ∈ U ∨ ∃ v ∈ U, ctx.G.Adj v x) ∧
        1000000 * U.card ≤ 417649 * K.card + 50421 * bdryDef ctx.G ctx.D K := fun K hK => by
      obtain ⟨_, hdeg4, hdef, _⟩ := fitBdry_K_deg_props ctx (hKs₂_mem K hK)
      exact exists_dom_set_deg5 ctx.G K (bdryDef ctx.G ctx.D K) hdeg4 hdef
    choose U_K2 hUK2_sub hUK2_dom hUK2_card using hU_K2_ex
    set UK2 := ∑ K ∈ Ks₂.attach, (U_K2 K.1 K.2).card
    have hsum_Kcard : ∑ K ∈ Ks₂, K.card = 2 * W2 + nK2 := by
      have hper : ∀ K ∈ Ks₂, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
        rcases (ctx.hcomp K (hKs₂_mem K hK)).hodd with ⟨_, hm⟩; omega
      calc ∑ K ∈ Ks₂, K.card = ∑ K ∈ Ks₂, (2 * (K.card / 2) + 1) := Finset.sum_congr rfl hper
        _ = 2 * (∑ K ∈ Ks₂, K.card / 2) + Ks₂.card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    have hDnK2 : ctx.D * nK2 ≤ 2 * W2 := by
      calc ctx.D * nK2 = ∑ _ ∈ Ks₂, ctx.D := by simp [nK2, mul_comm]
        _ ≤ ∑ K ∈ Ks₂, 2 * (K.card / 2) := Finset.sum_le_sum (fun K hK => by
            have hb := ctx.hK_bounds (hKs₂_mem K hK); omega)
        _ = 2 * W2 := (Finset.mul_sum ..).symm
    have hB2 : B2 ≤ ((ctx.D - 1) / 3) * nK2 := by
      calc B2 = ∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K := rfl
        _ ≤ ∑ _ ∈ Ks₂, ((ctx.D - 1) / 3) := Finset.sum_le_sum (fun K hK => by
            have hb := (ctx.hK_bounds (hKs₂_mem K hK)).1; omega)
        _ = ((ctx.D - 1) / 3) * nK2 := by simp [nK2, mul_comm]
    have hB2_6 : ctx.D = 6 → B2 = 0 := fun hD6 => by
      dsimp only [B2]; rw [Finset.sum_eq_zero]; intro K hK
      have hb := (ctx.hK_bounds (hKs₂_mem K hK)).1
      have hp := (ctx.hcomp K (hKs₂_mem K hK)).hb_par; omega
    have hnB : nK2 + B2 ≤ W2 := by
      calc nK2 + B2 = ∑ K ∈ Ks₂, (1 + bdryDef ctx.G ctx.D K) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ K ∈ Ks₂, K.card / 2 := Finset.sum_le_sum (fun K hK => by
              have hb := ctx.hK_bounds (hKs₂_mem K hK); omega)
    have hBonus : 1 + nK2 ≤ ctx.Bonus := by
      have hsub : insert w.K_star Ks₂ ⊆ ctx.Ks.toFinset := by
        intro K hK; rcases Finset.mem_insert.mp hK with rfl | hK2
        · exact List.mem_toFinset.mpr w.hK
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK2).1).2
      have hnot : w.K_star ∉ Ks₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, List.toFinset_card_of_nodup ctx.hnd] at hc
      have := ctx.hBonus_ge; omega
    have hcapK2_le : capK2 ≤ W2 := Finset.sum_le_sum (fun K hK => by
      have hb := ctx.hK_bounds (hKs₂_mem K hK)
      rcases (ctx.hcomp K (hKs₂_mem K hK)).hodd with ⟨_, hm⟩
      exact Nat.div_le_of_le_mul (by
        have : 6 * (K.card / 2) ≤ (ctx.D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega); omega))
    have hcapK2_D : (ctx.D + 1) * capK2 ≤ 2 * W2 + nK2 + B2 := by
      calc (ctx.D + 1) * capK2
          = ∑ K ∈ Ks₂, (ctx.D + 1) * ((K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) := Finset.mul_sum ..
        _ ≤ ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) :=
            Finset.sum_le_sum (fun K _ => Nat.mul_div_le ..)
        _ = (∑ K ∈ Ks₂, K.card) + B2 := Finset.sum_add_distrib
        _ = 2 * W2 + nK2 + B2 := by rw [hsum_Kcard]
    have hUK2_all : 1000000 * UK2 ≤ 417649 * (2 * W2 + nK2) + 50421 * B2 := by
      calc 1000000 * UK2
          = ∑ K ∈ Ks₂.attach, 1000000 * (U_K2 K.1 K.2).card := Finset.mul_sum ..
        _ ≤ ∑ K ∈ Ks₂.attach, (417649 * K.1.card + 50421 * bdryDef ctx.G ctx.D K.1) :=
            Finset.sum_le_sum (fun K _ => hUK2_card K.1 K.2)
        _ = ∑ K ∈ Ks₂, (417649 * K.card + 50421 * bdryDef ctx.G ctx.D K) :=
            Finset.sum_attach Ks₂ (fun K => 417649 * K.card + 50421 * bdryDef ctx.G ctx.D K)
        _ = 417649 * (∑ K ∈ Ks₂, K.card) + 50421 * B2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 417649 * (2 * W2 + nK2) + 50421 * B2 := by rw [hsum_Kcard]
    have hUK2_5 : ctx.D = 5 → 61 * UK2 ≤ 10 * (4 * W2 + nK2 + 2 * (W2 - capK2)) := fun hD5eq => by
      have hper : ∀ K : {x // x ∈ Ks₂},
          61 * (U_K2 K.1 K.2).card ≤ 10 * (4 * (K.1.card / 2) + 1 +
            2 * (K.1.card / 2 - (K.1.card + bdryDef ctx.G ctx.D K.1) / 6)) := fun K => by
        have hb := ctx.hK_bounds (hKs₂_mem K.1 K.2)
        rcases (ctx.hcomp K.1 (hKs₂_mem K.1 K.2)).hodd with ⟨_, hm⟩
        have hcardK : K.1.card = 2 * (K.1.card / 2) + 1 := by omega
        have h1 := hUK2_card K.1 K.2; rw [hcardK] at h1
        have hres := fitBdry_K2_per_comp_D5 (by omega) (by omega) h1
        rwa [← hcardK] at hres
      have hsum1 := Finset.sum_le_sum (fun K (_ : K ∈ Ks₂.attach) => hper K)
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum1
      have hrhs : ∑ K ∈ Ks₂.attach, (4 * (K.1.card / 2) + 1 +
          2 * (K.1.card / 2 - (K.1.card + bdryDef ctx.G ctx.D K.1) / 6)) =
          4 * W2 + nK2 + 2 * (W2 - capK2) := by
        rw [Finset.sum_attach Ks₂ (fun K => 4 * (K.card / 2) + 1 +
          2 * (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6))]
        have hle_sub : ∀ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / 6 ≤ K.card / 2 := fun K hK => by
          have hb := ctx.hK_bounds (hKs₂_mem K hK)
          rcases (ctx.hcomp K (hKs₂_mem K hK)).hodd with ⟨_, hm⟩; omega
        have hsub_sum : ∑ K ∈ Ks₂, (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6) = W2 - capK2 := by
          have hadd : (∑ K ∈ Ks₂, (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6)) +
              ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / 6 = W2 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun K hK => Nat.sub_add_cancel (hle_sub K hK))
          have hcap5 : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / 6 = capK2 := by
            dsimp only [capK2]; rw [hD5eq]
          omega
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, smul_eq_mul, mul_one, hsub_sum]
        rfl
      rw [hrhs] at hsum1; exact hsum1
    have hdom_fail : s ≤ U_star.card + UK2 + ctx.X.card := by
      by_contra hlt; push Not at hlt
      let U_all : Finset (Fin ctx.N) := U_star ∪ (Ks₂.attach.biUnion (fun K => U_K2 K.1 K.2)) ∪ ctx.X
      have hUall_card : U_all.card ≤ s - 1 :=
        le_trans (le_trans (Finset.card_union_le ..) (Nat.add_le_add_right
          (le_trans (Finset.card_union_le ..) (Nat.add_le_add_left Finset.card_biUnion_le _)) _))
          (by clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega)
      let R : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ U_all ∨ v ∈ U_all)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
          rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
          · exact Or.inl ⟨K, hK, hv, hu⟩
          · exact Or.inr (Or.inr hu)
          · exact Or.inr (Or.inl hv)⟩⟩
        loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
      }
      obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1) hUall_card
        (fun _ _ ⟨_, h⟩ => h)
      have hBig : 0 < (Finset.univ.filter (fun i : Fin b.length => ctx.D ≤ b[i])).card := by
        rw [← countGe_eq_card_filter_fin_mb b ctx.D]; clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hBig
      have hDi : ctx.D ≤ b[i] := (Finset.mem_filter.mp hi).2
      have hnoX : ¬ ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ U_all := fun ⟨j, hj⟩ =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hj).1)
      obtain ⟨K, hKm, _, hnotdom⟩ := blue_D_star_center_mem_rem (Ks_R := w.Ks₁) (U_R := U_all) (R := R)
        (fun K hK _ _ hG hu hv => ⟨hG, Or.inl ⟨K, hK, hu, hv⟩⟩)
        (fun _ _ hG hU => ⟨hG, Or.inr hU⟩) cB i hDi hnoX
      rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotK1⟩
      by_cases hKe : K = w.K_star
      · subst hKe; apply hnotdom; intro x hx
        rcases hUstar_dom x hx with h1 | ⟨v, hv, hadj⟩
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        · exact Or.inr ⟨v, Finset.mem_union_left _ (Finset.mem_union_left _ hv), hadj⟩
      · have hK2 : K ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, hK_all⟩, hnotK1⟩
        apply hnotdom; intro x hx
        rcases hUK2_dom K hK2 x hx with h1 | ⟨v, hv, hadj⟩
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨K, hK2⟩, Finset.mem_attach .., h1⟩)))
        · exact Or.inr ⟨v, Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨K, hK2⟩, Finset.mem_attach .., hv⟩)), hadj⟩
    have hdD_cap : s ≤ U_star.card ∨
        W2 + ctx.X.card ≤ dD + (ctx.X.card - min ctx.X.card (s - 1 - U_star.card)) + capK2 := by
      by_cases hUge : s ≤ U_star.card
      · exact Or.inl hUge
      · right; push Not at hUge
        have hNpos : 0 < ctx.N := by
          have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
          clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
        set rX := min ctx.X.card (s - 1 - U_star.card)
        obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq (s := ctx.X) (n := rX) (min_le_left ..)
        let U_R := U_star ∪ X_R
        have hUR_card : U_R.card ≤ s - 1 := le_trans (Finset.card_union_le ..)
          (by clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega)
        let R : SimpleGraph (Fin ctx.N) := {
          Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ U_R ∨ v ∈ U_R)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
            rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
            · exact Or.inl ⟨K, hK, hv, hu⟩
            · exact Or.inr (Or.inr hu)
            · exact Or.inr (Or.inl hv)⟩⟩
          loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
        }
        obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1) hUR_card
          (fun _ _ ⟨_, h⟩ => h)
        let BigB := Finset.univ.filter (fun i : Fin b.length => ctx.D ≤ b[i])
        let J_X := BigB.filter (fun i => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R)
        let J_K2 := fun K : Finset (Fin ctx.N) => BigB.filter (fun i => cB ⟨i, 0⟩ ∈ K)
        have hJX : J_X.card ≤ ctx.X.card - rX := by
          have h1 := card_stars_hitting_set_le_fb hNpos cB J_X (ctx.X \ X_R) (fun i hi => (Finset.mem_filter.mp hi).2)
          rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card] at h1; exact h1
        have hJK2 : ∀ K ∈ Ks₂, (J_K2 K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
          (Nat.le_div_iff_mul_le (by clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega)).mpr (by
            rw [mul_comm]
            exact card_D_stars_centered_in_K_le_mb sdiff_le cB (hKs₂_mem K hK) (J_K2 K)
              (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
              (fun i hi => (Finset.mem_filter.mp hi).2))
        have hBig_sub : BigB ⊆ J_X ∪ Ks₂.biUnion J_K2 := by
          intro i hi
          by_cases hhitX : ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hhitX⟩)
          · refine Finset.mem_union_right _ ?_
            have hnoX : ¬ ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ U_R := fun ⟨j, hj⟩ =>
              hhitX ⟨j, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
                fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ h)⟩⟩
            obtain ⟨K, hKm, h0K, hnotdom⟩ := blue_D_star_center_mem_rem (Ks_R := w.Ks₁) (U_R := U_R) (R := R)
              (fun K hK _ _ hG hu hv => ⟨hG, Or.inl ⟨K, hK, hu, hv⟩⟩)
              (fun _ _ hG hU => ⟨hG, Or.inr hU⟩) cB i (Finset.mem_filter.mp hi).2 hnoX
            rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotK1⟩
            have hKe : K ≠ w.K_star := fun heq => by
              subst heq; apply hnotdom; intro x hx
              rcases hUstar_dom x hx with h1 | ⟨v, hv, hadj⟩
              · exact Or.inl (Finset.mem_union_left _ h1)
              · exact Or.inr ⟨v, Finset.mem_union_left _ hv, hadj⟩
            exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, hK_all⟩, hnotK1⟩,
              Finset.mem_filter.mpr ⟨hi, h0K⟩⟩
        have hBig_card : countGe b ctx.D ≤ (ctx.X.card - rX) + capK2 := by
          rw [countGe_eq_card_filter_fin_mb]
          calc BigB.card ≤ (J_X ∪ Ks₂.biUnion J_K2).card := Finset.card_le_card hBig_sub
            _ ≤ J_X.card + (Ks₂.biUnion J_K2).card := Finset.card_union_le ..
            _ ≤ J_X.card + ∑ K ∈ Ks₂, (J_K2 K).card := Nat.add_le_add_left Finset.card_biUnion_le _
            _ ≤ (ctx.X.card - rX) + capK2 := Nat.add_le_add hJX (Finset.sum_le_sum hJK2)
        dsimp only [dD, rX]; clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
    obtain ⟨Y_in, Y_H, hsplit, hYHz, hY_anti, hpack3⟩ :=
      fitBdry_deg2_pack_b_uncond_ab w hmem hX_s hs_le Z z hH₀_deg hhit_le_z
    change 3 * Y_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h ≤
      (∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K)) + (w.w_star + 1 + c + ctx.X.card + w.b_star) at hpack3
    let S_pos := (Finset.Icc (m + 1) (ctx.D - 1)).filter (fun h => 1 ≤ countGe b' h)
    have hSpos_ne : S_pos.Nonempty := ⟨m + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
    set M := S_pos.max' hSpos_ne
    have hM_mem : M ∈ S_pos := Finset.max'_mem S_pos hSpos_ne
    have hM_lo : m + 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).1
    have hM_hi : M ≤ ctx.D - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
    have hb'M_pos : 1 ≤ countGe b' M := (Finset.mem_filter.mp hM_mem).2
    have hb'_zero_gt : ∀ h ∈ Finset.Icc (M + 1) (ctx.D - 1), countGe b' h = 0 := fun h hh => by
      by_contra hne
      have hle := Finset.le_max' S_pos h (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩, by omega⟩)
      have := (Finset.mem_Icc.mp hh).1; omega
    have hMa_b_2M : ∀ h ∈ Finset.Icc 2 M, layerW ctx.F h + (W2 + ctx.X.card + c) ≤ ctx.Δ + countGe b h := fun h hh => by
      have hh_Icc : h ∈ Finset.Icc 2 (ctx.D - 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hM_hi⟩
      have h1 := hMa h hh_Icc
      have hpos_h : 1 ≤ countGe b' h := le_trans hb'M_pos (countGe_antitone_val b' (Finset.mem_Icc.mp hh).2)
      have hdrop : countGe b' h = countGe b h - (W2 + ctx.X.card) :=
        ns_countGe_drop_antitone hb_val.2.2 (W2 + ctx.X.card) h
      clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
    obtain ⟨B_hi, hBhi, hmax_M⟩ := fitBdry_maxcut_b'_M_sum_ab w hmem hs_pos hs_le hM_lo hM_hi z htau
    change ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤
      (M - m) * c + B_hi + ∑ h ∈ Finset.Icc (m + 1) M, z h at hmax_M
    have hUstar_w : 1000000 * U_star.card ≤ 417649 * (2 * w.w_star + 1) + 50421 * w.b_star := by
      rw [← hKcard]; exact hUstar_card
    by_cases hM_eq : M = ctx.D - 1
    · have hMa_b_all : ∀ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (W2 + ctx.X.card + c) ≤ ctx.Δ + countGe b h := fun h hh => by
        by_cases hD : h = ctx.D
        · subst hD; exact hMa_D
        · exact hMa_b_2M h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
            by have := (Finset.mem_Icc.mp hh).2; omega⟩)
      rw [hM_eq] at hmax_M
      set S_lo_in := ∑ h ∈ Finset.Icc 2 m, Y_in h
      set S_hi_in := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_in h
      set S_lo_H := ∑ h ∈ Finset.Icc 2 m, Y_H h
      set S_hi_H := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_H h
      set Z_lo := (∑ h ∈ Finset.Icc 2 m, z h) + z ctx.D
      set Z_hi := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), z h
      set SumY := ∑ h ∈ Finset.Icc 2 ctx.D, countGe b h
      have hsplit_2D : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 ctx.D, f h =
          (∑ h ∈ Finset.Icc 2 m, f h) + (∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), f h) + f ctx.D := by
        intro f
        have hu1 : Finset.Icc 2 ctx.D = Finset.Icc 2 m ∪ Finset.Icc (m + 1) ctx.D := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd1 : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) ctx.D) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hu2 : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hu1, Finset.sum_union hd1, hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
      have hZ_sum : Z_lo + Z_hi = ∑ h ∈ Finset.Icc 2 ctx.D, z h := by rw [hsplit_2D z]; dsimp only [Z_lo, Z_hi]; omega
      have hSumY_eq : SumY = (S_lo_in + S_hi_in + Y_in ctx.D) + (S_lo_H + S_hi_H + Y_H ctx.D) := by
        have h1 : SumY = (∑ h ∈ Finset.Icc 2 ctx.D, Y_in h) + ∑ h ∈ Finset.Icc 2 ctx.D, Y_H h := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit
        rw [h1, hsplit_2D Y_in, hsplit_2D Y_H]
      have hpack_w : (m + 1) * S_lo_in + (m - 1) * (S_hi_in + Y_in ctx.D) ≤
          (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) := by
        have hanti := antitone_pack_weight_le hD5 Y_in hY_anti
        have hm1D : ∑ h ∈ Finset.Icc (m + 1) ctx.D, Y_in h = S_hi_in + Y_in ctx.D := by
          have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
        rw [hm1D] at hanti
        have hK2_sum : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) = 2 * W2 + nK2 + B2 := by
          rw [Finset.sum_add_distrib, hsum_Kcard]
        rw [hK2_sum] at hpack3
        exact le_trans hanti (Nat.mul_le_mul_left _ (by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega))
      have hShi_b : S_hi_in + S_hi_H ≤ (ctx.D - 1 - m) * (W2 + ctx.X.card) +
          ((ctx.D - 1 - m) * c + B_hi + Z_hi) := by
        have h1 : S_hi_in + S_hi_H = ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b h := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun h hh => (hsplit h (Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩)).symm)
        have h2 : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b h ≤
            (ctx.D - 1 - m) * (W2 + ctx.X.card) + ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b' h := by
          have hper : ∀ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b h ≤ (W2 + ctx.X.card) + countGe b' h := fun h _ => by
            have := ns_countGe_drop_antitone hb_val.2.2 (W2 + ctx.X.card) h
            change countGe b' h = countGe b h - (W2 + ctx.X.card) at this
            clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
          have hs := Finset.sum_le_sum hper
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : ctx.D - 1 + 1 - (m + 1) = ctx.D - 1 - m := by omega
          rw [hcard] at hs; exact hs
        rw [h1]; exact le_trans h2 (Nat.add_le_add_left hmax_M _)
      have hSlo_H_le : S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h :=
        Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      have hShi_H_le : S_hi_H ≤ Z_hi :=
        Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      have hYHD_le : Y_H ctx.D ≤ z ctx.D := hYHz ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hyD_split : Y_in ctx.D + Y_H ctx.D = W2 + ctx.X.card - dD := by
        have := (hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm
        dsimp only [dD]; clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
      have hSumY_bound : (m + 1) * SumY ≤
          (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) +
          2 * (ctx.D - m) * (W2 + ctx.X.card) +
          2 * ((ctx.D - 1 - m) * c + B_hi) - 2 * dD +
          (m + 1) * (Z_lo + Z_hi) := by
        have hstep1 : (m + 1) * (S_lo_in + S_hi_in + Y_in ctx.D) =
            ((m + 1) * S_lo_in + (m - 1) * (S_hi_in + Y_in ctx.D)) + 2 * S_hi_in + 2 * Y_in ctx.D := by
          zify [show 1 ≤ m by omega]; ring
        have hstep2 : 2 * S_hi_in + (m + 1) * S_hi_H ≤
            2 * ((ctx.D - 1 - m) * (W2 + ctx.X.card)) + 2 * ((ctx.D - 1 - m) * c + B_hi) + (m + 1) * Z_hi := by
          have hA : 2 * S_hi_in + (m + 1) * S_hi_H = 2 * (S_hi_in + S_hi_H) + (m - 1) * S_hi_H := by
            zify [show 1 ≤ m by omega]; ring
          have hB := Nat.mul_le_mul_left 2 hShi_b
          have hC : (m - 1) * S_hi_H ≤ (m - 1) * Z_hi := Nat.mul_le_mul_left _ hShi_H_le
          have hD : 2 * Z_hi + (m - 1) * Z_hi = (m + 1) * Z_hi := by zify [show 1 ≤ m by omega]; ring
          linarith
        have hstep3 : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D ≤
            2 * (W2 + ctx.X.card) - 2 * dD + (m + 1) * z ctx.D := by
          have hA : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D = 2 * (Y_in ctx.D + Y_H ctx.D) + (m - 1) * Y_H ctx.D := by
            zify [show 1 ≤ m by omega]; ring
          have hB : (m - 1) * Y_H ctx.D ≤ (m + 1) * z ctx.D :=
            le_trans (Nat.mul_le_mul_left _ hYHD_le) (Nat.mul_le_mul_right _ (by omega))
          clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
        have hstep4 : (m + 1) * S_lo_H ≤ (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) :=
          Nat.mul_le_mul_left _ hSlo_H_le
        have hDm : 2 * ((ctx.D - 1 - m) * (W2 + ctx.X.card)) + 2 * (W2 + ctx.X.card) =
            2 * (ctx.D - m) * (W2 + ctx.X.card) := by
          zify [show m ≤ ctx.D - 1 by omega, show 1 ≤ ctx.D by omega, show m ≤ ctx.D by omega]; ring
        have hZlo : (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) + (m + 1) * z ctx.D + (m + 1) * Z_hi =
            (m + 1) * (Z_lo + Z_hi) := by dsimp only [Z_lo]; ring
        have hdist : (m + 1) * SumY = (m + 1) * (S_lo_in + S_hi_in + Y_in ctx.D) +
            (m + 1) * S_lo_H + (m + 1) * S_hi_H + (m + 1) * Y_H ctx.D := by rw [hSumY_eq]; ring
        clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
      have harith := fitBdry_k0_bothFit_yD_zero_arith hD5 (by omega) hKb.1 hDb_par (by omega)
        hs_pos hs_le hDnK2 hB2 hB2_6 hnB hBonus hUstar_w hUK2_5 (fun _ => hUK2_all)
        hcapK2_le hcapK2_D hdom_fail
        (by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega : dD ≤ W2 + ctx.X.card)
        hdD_cap hSumY_bound hBhi
      clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card hSumY_bound hpack_w hShi_b
      have hsum_2D : ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (ctx.D - 1) * (W2 + ctx.X.card + c) ≤
          (ctx.D - 1) * ctx.Δ + SumY := by
        have h1 := Finset.sum_le_sum hMa_b_all
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h1
        have hcard : ctx.D + 1 - 2 = ctx.D - 1 := by omega
        rw [hcard, ← Nat.mul_add, ← Nat.mul_add] at h1; exact h1
      have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
          layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
        have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hu, Finset.sum_insert (by simp)]
      have hDmul : ctx.Δ + (ctx.D - 1) * ctx.Δ = ctx.D * ctx.Δ := by
        calc ctx.Δ + (ctx.D - 1) * ctx.Δ = (1 + (ctx.D - 1)) * ctx.Δ := by ring
          _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
      have hneed := ctx.hneed
      have he_tot := ctx.he_tot
      change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
      change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
      dsimp only [CaseIICtx.Bonus] at hBonus harith
      dsimp only [TrappedWitness.b_star, c] at harith hsum_2D
      omega
    · have hM_le_D2 : M ≤ ctx.D - 2 := by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
      have hdisj := fitBdry_k0_bothFit_yD_zero_M_or_U_arith hD5 (by omega) hKb.1 hDb_par (by omega)
        hs_pos hs_le hM_lo hM_le_D2 hDnK2 hB2 hB2_6 hnB hBonus hUstar_w hUK2_all
        hcapK2_le hcapK2_D hdom_fail
        (by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega : dD ≤ W2 + ctx.X.card)
        hdD_cap hBhi
      clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card
      have hhi_zero_W : ∑ h ∈ Finset.Icc (M + 1) (ctx.D - 1), layerW ctx.F h + (ctx.D - 1 - M) * c ≤
          (ctx.D - 1 - M) * ctx.Δ := by
        have hper : ∀ h ∈ Finset.Icc (M + 1) (ctx.D - 1), layerW ctx.F h + c ≤ ctx.Δ := fun h hh => by
          have h1 := hMa h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
          rw [hb'_zero_gt h hh] at h1; omega
        have hs := Finset.sum_le_sum hper
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
        have hcard : ctx.D - 1 + 1 - (M + 1) = ctx.D - 1 - M := by omega
        rw [hcard] at hs; exact hs
      have hsplit_2D_M : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 ctx.D, f h =
          (∑ h ∈ Finset.Icc 2 M, f h) + (∑ h ∈ Finset.Icc (M + 1) (ctx.D - 1), f h) + f ctx.D := by
        intro f
        have hu1 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hu2 : Finset.Icc 2 (ctx.D - 1) = Finset.Icc 2 M ∪ Finset.Icc (M + 1) (ctx.D - 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd2 : Disjoint (Finset.Icc 2 M) (Finset.Icc (M + 1) (ctx.D - 1)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hu1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hu2, Finset.sum_union hd2]; omega
      have hsplit_2M : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 M, f h =
          (∑ h ∈ Finset.Icc 2 m, f h) + ∑ h ∈ Finset.Icc (m + 1) M, f h := by
        intro f
        have hu : Finset.Icc 2 M = Finset.Icc 2 m ∪ Finset.Icc (m + 1) M := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) M) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hu, Finset.sum_union hd]
      rcases hdisj with h_oku | h_okb
      · have hlo_b' : ∑ h ∈ Finset.Icc 2 m, countGe b' h ≤
            2 * (m - 1) * c + ∑ h ∈ Finset.Icc 2 m, z h := by
          have hper : ∀ h ∈ Finset.Icc 2 m, countGe b' h ≤ 2 * c + z h := fun h hh => by
            have h1 := fitBdry_U_bound_b'_ab w hmem hs_pos hfitA (Finset.mem_Icc.mp hh).1
            have h2 := htau h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            change countGe b' h ≤ (2 * c - excessSum a') + tauAB ctx.H 0 (h - 1) at h1; omega
          have hs := Finset.sum_le_sum hper
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : m + 1 - 2 = m - 1 := by omega
          rw [hcard] at hs; linarith
        have hmid_U : ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤
            2 * (M - m) * c + ∑ h ∈ Finset.Icc (m + 1) M, z h := by
          have hper : ∀ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤ 2 * c + z h := fun h hh => by
            have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
            have h1 := fitBdry_U_bound_b'_ab w hmem hs_pos hfitA hh2
            have h2 := htau h (Finset.mem_Icc.mpr ⟨hh2, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            change countGe b' h ≤ (2 * c - excessSum a') + tauAB ctx.H 0 (h - 1) at h1; omega
          have hs := Finset.sum_le_sum hper
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - (m + 1) = M - m := by omega
          rw [hcard] at hs; linarith
        have hmid_min : ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤
            min (2 * (M - m) * c) ((M - m) * c + B_hi) + ∑ h ∈ Finset.Icc (m + 1) M, z h := by
          by_cases hle : 2 * (M - m) * c ≤ (M - m) * c + B_hi
          · rw [Nat.min_eq_left hle]; exact hmid_U
          · rw [Nat.min_eq_right (by omega)]; exact hmax_M
        have hsum_2M_W : ∑ h ∈ Finset.Icc 2 M, layerW ctx.F h + (M - 1) * c ≤
            (M - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 M, countGe b' h := by
          have hs := Finset.sum_le_sum (fun h hh => hMa h (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hM_hi⟩))
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - 2 = M - 1 := by omega
          rw [hcard] at hs; exact hs
        have h2M_b' := hsplit_2M (countGe b')
        have h2M_z : (∑ h ∈ Finset.Icc 2 m, z h) + ∑ h ∈ Finset.Icc (m + 1) M, z h ≤
            ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
          rw [← hsplit_2M z]
          exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
        have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
            layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
          have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp)]
        have h2D_W := hsplit_2D_M (layerW ctx.F)
        have hDmul : ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
          calc ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ
              = (1 + (M - 1) + (ctx.D - 1 - M) + 1) * ctx.Δ := by ring
            _ = ctx.D * ctx.Δ := by congr 1; omega
        have hc_add : (M - 1) * c + (ctx.D - 1 - M) * c + c = (ctx.D - 1) * c := by
          calc (M - 1) * c + (ctx.D - 1 - M) * c + c = ((M - 1) + (ctx.D - 1 - M) + 1) * c := by ring
            _ = (ctx.D - 1) * c := by congr 1; omega
        have hneed := ctx.hneed
        have he_tot := ctx.he_tot
        change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
        change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
        dsimp only [CaseIICtx.Bonus] at hBonus
        change 2 * (m - 1) * c + min (2 * (M - m) * c) ((M - m) * c + B_hi) ≤
          (ctx.D - 1) * c + dD + ctx.Bonus at h_oku
        dsimp only [CaseIICtx.Bonus] at h_oku
        omega
      · set S_lo_in := ∑ h ∈ Finset.Icc 2 m, Y_in h
        set S_mid_in := ∑ h ∈ Finset.Icc (m + 1) M, Y_in h
        set S_lo_H := ∑ h ∈ Finset.Icc 2 m, Y_H h
        set S_mid_H := ∑ h ∈ Finset.Icc (m + 1) M, Y_H h
        set Z_lo := (∑ h ∈ Finset.Icc 2 m, z h) + z ctx.D
        set Z_mid := ∑ h ∈ Finset.Icc (m + 1) M, z h
        set SumY_M := (∑ h ∈ Finset.Icc 2 M, countGe b h) + countGe b ctx.D
        have hSumYM_eq : SumY_M = (S_lo_in + S_mid_in + Y_in ctx.D) + (S_lo_H + S_mid_H + Y_H ctx.D) := by
          have h1 : ∑ h ∈ Finset.Icc 2 M, countGe b h =
              (∑ h ∈ Finset.Icc 2 M, Y_in h) + ∑ h ∈ Finset.Icc 2 M, Y_H h := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun h hh => hsplit h (Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
          have h2 := hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          rw [hsplit_2M Y_in, hsplit_2M Y_H] at h1
          dsimp only [SumY_M]; omega
        have hpack_w : (m + 1) * S_lo_in + (m - 1) * (S_mid_in + Y_in ctx.D) ≤
            (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) := by
          have hanti := antitone_pack_weight_le hD5 Y_in hY_anti
          have hsub_mid : S_mid_in + Y_in ctx.D ≤ ∑ h ∈ Finset.Icc (m + 1) ctx.D, Y_in h := by
            have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            have hle1 : S_mid_in ≤ ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_in h :=
              Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hM_hi)
            omega
          have hK2_sum : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) = 2 * W2 + nK2 + B2 := by
            rw [Finset.sum_add_distrib, hsum_Kcard]
          rw [hK2_sum] at hpack3
          exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsub_mid) _)
            (le_trans hanti (Nat.mul_le_mul_left _ (by omega)))
        have hSmid_b : S_mid_in + S_mid_H ≤ (M - m) * (W2 + ctx.X.card) + ((M - m) * c + B_hi + Z_mid) := by
          have h1 : S_mid_in + S_mid_H = ∑ h ∈ Finset.Icc (m + 1) M, countGe b h := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun h hh => (hsplit h (Finset.mem_Icc.mpr
              ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩)).symm)
          have h2 : ∑ h ∈ Finset.Icc (m + 1) M, countGe b h ≤
              (M - m) * (W2 + ctx.X.card) + ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h := by
            have hper : ∀ h ∈ Finset.Icc (m + 1) M, countGe b h ≤ (W2 + ctx.X.card) + countGe b' h := fun h _ => by
              have := ns_countGe_drop_antitone hb_val.2.2 (W2 + ctx.X.card) h
              change countGe b' h = countGe b h - (W2 + ctx.X.card) at this; omega
            have hs := Finset.sum_le_sum hper
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
            have hcard : M + 1 - (m + 1) = M - m := by omega
            rw [hcard] at hs; exact hs
          rw [h1]; exact le_trans h2 (Nat.add_le_add_left hmax_M _)
        have hSlo_H_le : S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h :=
          Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        have hSmid_H_le : S_mid_H ≤ Z_mid :=
          Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        have hYHD_le : Y_H ctx.D ≤ z ctx.D := hYHz ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have hyD_split : Y_in ctx.D + Y_H ctx.D = W2 + ctx.X.card - dD := by
          have := (hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm; dsimp only [dD]; omega
        have hSumYM_bound : (m + 1) * SumY_M + 2 * dD ≤
            (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) +
            2 * (M - m + 1) * (W2 + ctx.X.card) +
            2 * ((M - m) * c + B_hi) +
            (m + 1) * (Z_lo + Z_mid) := by
          have hstep1 : (m + 1) * (S_lo_in + S_mid_in + Y_in ctx.D) =
              ((m + 1) * S_lo_in + (m - 1) * (S_mid_in + Y_in ctx.D)) + 2 * S_mid_in + 2 * Y_in ctx.D := by
            zify [show 1 ≤ m by omega]; ring
          have hstep2 : 2 * S_mid_in + (m + 1) * S_mid_H ≤
              2 * ((M - m) * (W2 + ctx.X.card)) + 2 * ((M - m) * c + B_hi) + (m + 1) * Z_mid := by
            have hA : 2 * S_mid_in + (m + 1) * S_mid_H = 2 * (S_mid_in + S_mid_H) + (m - 1) * S_mid_H := by
              zify [show 1 ≤ m by omega]; ring
            have hB := Nat.mul_le_mul_left 2 hSmid_b
            have hC : (m - 1) * S_mid_H ≤ (m - 1) * Z_mid := Nat.mul_le_mul_left _ hSmid_H_le
            have hD : 2 * Z_mid + (m - 1) * Z_mid = (m + 1) * Z_mid := by zify [show 1 ≤ m by omega]; ring
            linarith
          have hstep3 : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D + 2 * dD ≤
              2 * (W2 + ctx.X.card) + (m + 1) * z ctx.D := by
            have hA : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D = 2 * (Y_in ctx.D + Y_H ctx.D) + (m - 1) * Y_H ctx.D := by
              zify [show 1 ≤ m by omega]; ring
            have hB : (m - 1) * Y_H ctx.D ≤ (m + 1) * z ctx.D :=
              le_trans (Nat.mul_le_mul_left _ hYHD_le) (Nat.mul_le_mul_right _ (by omega))
            omega
          have hstep4 : (m + 1) * S_lo_H ≤ (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) :=
            Nat.mul_le_mul_left _ hSlo_H_le
          have hMm : 2 * ((M - m) * (W2 + ctx.X.card)) + 2 * (W2 + ctx.X.card) =
              2 * (M - m + 1) * (W2 + ctx.X.card) := by
            zify [show m ≤ M by omega]; ring
          have hZlo : (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) + (m + 1) * z ctx.D + (m + 1) * Z_mid =
              (m + 1) * (Z_lo + Z_mid) := by dsimp only [Z_lo]; ring
          have hdist : (m + 1) * SumY_M = (m + 1) * (S_lo_in + S_mid_in + Y_in ctx.D) +
              (m + 1) * S_lo_H + (m + 1) * S_mid_H + (m + 1) * Y_H ctx.D := by rw [hSumYM_eq]; ring
          omega
        have hSumYM_div : SumY_M ≤ M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid := by
          change (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) +
              2 * (M - m + 1) * (W2 + ctx.X.card) + 2 * ((M - m) * c + B_hi) ≤
              (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus) + 2 * dD + m at h_okb
          have hmul : (m + 1) * SumY_M ≤
              (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) + m := by
            have hr : (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus) + (m + 1) * (Z_lo + Z_mid) =
                (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) := by ring
            linarith
          have hdiv : SumY_M ≤
              ((m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) + m) / (m + 1) :=
            (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hmul)
          rw [Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero] at hdiv
          exact hdiv
        have hZ_le : Z_lo + Z_mid ≤ ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
          rw [hsplit_2D_M z, hsplit_2M z]; dsimp only [Z_lo, Z_mid]; omega
        have hsum_2M_W : ∑ h ∈ Finset.Icc 2 M, layerW ctx.F h + (M - 1) * (W2 + ctx.X.card + c) ≤
            (M - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 M, countGe b h := by
          have hs := Finset.sum_le_sum hMa_b_2M
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - 2 = M - 1 := by omega
          rw [hcard] at hs; linarith
        have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
            layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
          have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp)]
        have h2D_W := hsplit_2D_M (layerW ctx.F)
        have hDmul : ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
          calc ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ
              = (1 + (M - 1) + (ctx.D - 1 - M) + 1) * ctx.Δ := by ring
            _ = ctx.D * ctx.Δ := by congr 1; omega
        have hWc_add : (M - 1) * (W2 + ctx.X.card + c) + (ctx.D - 1 - M) * c + (W2 + ctx.X.card + c) =
            M * (W2 + ctx.X.card) + (ctx.D - 1) * c := by
          have h1 : (M - 1) * (W2 + ctx.X.card + c) + (W2 + ctx.X.card + c) = M * (W2 + ctx.X.card) + M * c := by
            calc (M - 1) * (W2 + ctx.X.card + c) + (W2 + ctx.X.card + c)
                = ((M - 1) + 1) * (W2 + ctx.X.card + c) := by ring
              _ = M * (W2 + ctx.X.card + c) := by rw [Nat.sub_add_cancel (by omega)]
              _ = M * (W2 + ctx.X.card) + M * c := by ring
          have h2 : M * c + (ctx.D - 1 - M) * c = (ctx.D - 1) * c := by
            calc M * c + (ctx.D - 1 - M) * c = (M + (ctx.D - 1 - M)) * c := by ring
              _ = (ctx.D - 1) * c := by rw [Nat.add_sub_of_le (by omega)]
          omega
        have hneed := ctx.hneed
        have he_tot := ctx.he_tot
        change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
        change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
        dsimp only [SumY_M, CaseIICtx.Bonus] at hSumYM_div hBonus
        omega

set_option maxHeartbeats 1200000 in
/-- Complete closure of `fitBdry_k0_bothFit_Ma_rem_close`! -/
theorem fitBdry_k0_bothFit_Ma_rem_close_pub (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hWD1 : 1 ≤ layerW ctx.F ctx.D) (hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ)
    (hMa : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h)
    (hnot_yD_pos : ¬ (1 ≤ countGe w.b' ctx.D ∧
      layerW ctx.F ctx.D + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' ctx.D)) :
    ctx.Goal := by
  have hk0 : ctx.k = 0 := htop.hk0
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hsumΔ := w.hsumΔ
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have ht_le : w.b'.length ≤ w.w_star := by omega
  by_cases hWD_out : layerW ctx.F ctx.D + w.w_star ≤ ctx.Δ
  · exact fitBdry_k0_bothFit_lp_close w hk0 hfitA hfitB (Or.inl hWD_out)
  · obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
    dsimp only at ha₀_eq hb₀_eq
    have hc₀0 : c₀ = 0 := by omega
    subst hc₀0
    have ha_eq : w.a = ctx.n.drop x₀ := by
      rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
    have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
      rw [hb₀_eq, hk0, Nat.sub_zero]
      exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
    obtain ⟨x₁, hx₁S, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
      layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS (by omega : 1 ≤ ctx.D) hWD1
    have hx₀d := ctx.hS x₀ hx₀S
    have hx₁d := ctx.hS x₁ hx₁S
    have hcancel := fitBdry_k0_shift_cancel hx₀d hx₁d hAn hBm
    have ha'U : countGe w.a' U = countGe ctx.n U - x₀ - w.W₁ := by
      dsimp only [TrappedWitness.a']
      rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]; omega
    have hb'V : countGe w.b' V = countGe ctx.m V - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := by
      dsimp only [TrappedWitness.b']
      rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) V]
      omega
    change layerW ctx.F ctx.D = countGe ctx.n U + countGe ctx.m V - ctx.d - 1 at hEq
    -- Branch on `(U, V)` at `h = ctx.D`: `2 ≤ U ∧ 2 ≤ V`, `V = 1, U = D`, or `U = 1, V = D`:
    by_cases hUV_mid : 2 ≤ U ∧ 2 ≤ V
    · -- `2 ≤ U ∧ 2 ≤ V`: `fitBdry_k0_bothFit_on_subset` closes directly!
      have hWD_UV : layerW ctx.F ctx.D + w.w_star + 1 ≤
          ctx.Δ + countGe w.a' U + countGe w.b' V := by
        dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hWD_out hKcard ⊢
        omega
      let J_low := (Finset.Icc 1 (ctx.D - 1)).filter (fun h =>
        ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
          1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
          layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0)
      let J := insert ctx.D J_low
      have hJ_sub : J ⊆ Finset.Icc 1 ctx.D := fun h hh => by
        rcases Finset.mem_insert.mp hh with rfl | hlow
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hlow).1
          exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
      have hJ_spec : ∀ h ∈ J, ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
          1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
          layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 ∧
          (h = ctx.D → 2 ≤ u0 ∧ 2 ≤ v0) := fun h hh => by
        by_cases hD : h = ctx.D
        · subst hD; exact ⟨U, V, hU1, hV1, by omega, by omega, hWD_UV, fun _ => hUV_mid⟩
        · obtain ⟨u0, v0, h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.mp ((Finset.mem_insert.mp hh).resolve_left hD)).2
          exact ⟨u0, v0, h1, h2, h3, h4, h5, fun heq => absurd heq hD⟩
      have hcore := fitBdry_k0_bothFit_on_subset w hfitA hfitB J hJ_sub hJ_spec
      have hout : ∀ h ∈ Finset.Icc 1 ctx.D \ J, layerW ctx.F h + w.w_star ≤ ctx.Δ := fun h hh => by
        rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotJ⟩
        have hneD : h ≠ ctx.D := fun heq => hnotJ (heq ▸ Finset.mem_insert_self ..)
        have hh_low : h ∈ Finset.Icc 1 (ctx.D - 1) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, by have := (Finset.mem_Icc.mp hhI).2; omega⟩
        have hnot_low : h ∉ J_low := fun hm => hnotJ (Finset.mem_insert_of_mem hm)
        by_cases hpos : 1 ≤ layerW ctx.F h
        · obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hh_low).1 hpos
          by_cases hsum0 : countGe w.a' u0 + countGe w.b' v0 = 0
          · omega
          · exact False.elim (hnot_low (Finset.mem_filter.mpr ⟨hh_low, u0, v0, hu1, hv1, huv, by omega, by omega⟩))
        · omega
      have hsum_out : (∑ h ∈ Finset.Icc 1 ctx.D \ J, layerW ctx.F h) +
          (Finset.Icc 1 ctx.D \ J).card * w.w_star ≤
          (Finset.Icc 1 ctx.D \ J).card * ctx.Δ := by
        have h1 := Finset.sum_le_sum hout
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1; exact h1
      have hsplit := Finset.sum_sdiff (f := fun h => layerW ctx.F h) hJ_sub
      have hcard := Finset.card_sdiff_add_card_eq_card hJ_sub
      rw [Nat.card_Icc] at hcard
      have hcard' : (Finset.Icc 1 ctx.D \ J).card + J.card = ctx.D := by omega
      have hΔ_eq : (Finset.Icc 1 ctx.D \ J).card * ctx.Δ + J.card * ctx.Δ = ctx.D * ctx.Δ := by
        rw [← Nat.add_mul, hcard']
      have hw_eq : (Finset.Icc 1 ctx.D \ J).card * w.w_star + J.card * w.w_star = ctx.D * w.w_star := by
        rw [← Nat.add_mul, hcard']
      have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
        by_cases hle2 : J.card ≤ 2
        · rw [if_pos hle2] at hcore
          have : 4 * w.w_star ≤ ctx.D * w.w_star := Nat.mul_le_mul_right _ (by omega)
          omega
        · rw [if_neg hle2] at hcore; omega
      have hneed := ctx.hneed
      have he_tot := ctx.he_tot
      change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
      change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
      omega
    · by_cases hV_eq1 : V = 1
      · -- `V = 1, U = ctx.D`: either `¬ hMb` -> `lp_close`, or `hMb` -> `Mb` (`V = 1, U = D`) tree!
        have hU_eqD : U = ctx.D := by omega
        subst hV_eq1; subst hU_eqD
        rw [ns_countGe_one_eq_length w.hb'] at hb'V
        by_cases hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
            layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h
        · by_cases hxD_pos : 1 ≤ countGe w.a' ctx.D
          · have hMb_full : ∀ h ∈ Finset.Icc 2 ctx.D,
                layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h := fun h hh => by
              by_cases hD : h = ctx.D
              · subst hD
                dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hKcard ht_le ⊢
                omega
              · exact hMb h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
                  by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            exact fitBdry_k0_bothFit_Mb_xD_pos w hfitA hfitB hMb_full hxD_pos
          · have hxD0 : countGe w.a' ctx.D = 0 := by omega
            set a₁ := ctx.n.drop x₁
            set b₁ := ctx.m.drop (ctx.d - x₁)
            have ha₁_ne : a₁ ≠ [] := by
              intro hnil; have hlen : a₁.length = 0 := by rw [hnil]; simp
              have hcg : countGe ctx.n ctx.D ≤ ctx.n.length := by
                rw [← ns_countGe_one_eq_length ctx.hn]; exact countGe_antitone_val ctx.n (by omega)
              rw [List.length_drop] at hlen; omega
            have hb₁_ne : b₁ ≠ [] := by
              intro hnil; have hlen : b₁.length = 0 := by rw [hnil]; simp
              have hcg : countGe ctx.m 1 ≤ ctx.m.length := by rw [ns_countGe_one_eq_length ctx.hm]
              rw [List.length_drop] at hlen; omega
            have hmem₁ : (a₁, b₁) ∈ ctx.F := by
              rw [CaseIICtx.F, mem_shiftFam_iff]
              refine ⟨⟨ha₁_ne, hb₁_ne⟩, x₁, hx₁S, 0, Nat.zero_le _, ?_, ?_⟩
              · exact (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm
              · rw [hk0, Nat.sub_zero]
                exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
            have ha₁_val : IsValidSeq a₁ := (ctx.hF_val (a₁, b₁) hmem₁).1
            have hb₁_val : IsValidSeq b₁ := (ctx.hF_val (a₁, b₁) hmem₁).2
            have ha₁_cgD : countGe a₁ ctx.D = countGe ctx.n ctx.D - x₁ :=
              ns_countGe_drop_antitone ctx.hn.2.2 x₁ ctx.D
            have hb₁_len : b₁.length = countGe ctx.m 1 - (ctx.d - x₁) := by
              rw [List.length_drop, ns_countGe_one_eq_length ctx.hm]
            have hWD_ab1 : layerW ctx.F ctx.D = countGe a₁ ctx.D + b₁.length - 1 := by omega
            by_cases hb₁_small : b₁.length ≤ w.W₂ + ctx.X.card
            · have hcap := fitBdry_k0_bothFit_Mb_WD_small_cap w hmem₁ ha₁_val hb₁_val hb₁_small
              exact fitBdry_k0_bothFit_Mb_WD_small w hfitB hMb hxD0 (by omega)
            · have hwa_cgD : countGe w.a ctx.D = countGe ctx.n ctx.D - x₀ := by
                rw [ha_eq]; exact ns_countGe_drop_antitone ctx.hn.2.2 x₀ ctx.D
              have hwb_len : w.b.length = countGe ctx.m 1 - (ctx.d - x₀) := by
                rw [hb_eq, List.length_drop, ns_countGe_one_eq_length ctx.hm]
              have hwb'_len : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
              by_cases hxaD1 : 1 ≤ countGe w.a ctx.D
              · have hMb_D_w : layerW ctx.F ctx.D + (w.W₁ + (w.w_star + 1 - w.b'.length)) ≤
                    ctx.Δ + countGe w.a ctx.D := by
                  dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hwb'_len hKcard ht_le ⊢
                  omega
                exact fitBdry_k0_bothFit_Mb_xD_zero_ab w w.hmem ht_pos hfitB hMb hMb_D_w hxD0 hxaD1
              · have hx₁_lt_x₀ : x₁ < x₀ := by omega
                set δ := x₀ - x₁
                set a₁' := a₁.drop w.W₁
                set b₁' := b₁.drop (w.W₂ + ctx.X.card)
                have hwa_pos : 1 ≤ w.a.length := isValidSeq_length_pos w.ha
                have hwb_pos : 1 ≤ w.b.length := isValidSeq_length_pos w.hb
                have hwa_len : w.a.length = ctx.n.length - x₀ := by rw [ha_eq, List.length_drop]
                have ha₁_len : a₁.length = ctx.n.length - x₁ := List.length_drop ..
                have hwa'_len : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
                have ha₁'_len : a₁'.length = a₁.length - w.W₁ := List.length_drop ..
                have hb₁'_len : b₁'.length = b₁.length - (w.W₂ + ctx.X.card) := List.length_drop ..
                have ha₁'_pos : 1 ≤ a₁'.length := by omega
                have hb₁'_pos : 1 ≤ b₁'.length := by omega
                have ha₁'_val : IsValidSeq a₁' := isValidSeq_drop ha₁_val w.W₁ (by omega)
                have hb₁'_val : IsValidSeq b₁' := isValidSeq_drop hb₁_val (w.W₂ + ctx.X.card) (by omega)
                have hst_w : w.w_star + 2 ≤ w.a'.length + w.b'.length := by
                  have ⟨hsub, _⟩ := w.hWh_sub_Δ
                  have hx_le : w.x_u ≤ w.a'.length := by
                    dsimp only [TrappedWitness.x_u]
                    rw [← ns_countGe_one_eq_length w.ha']; exact countGe_antitone_val w.a' w.hu1
                  have hy_le : w.y_v ≤ w.b'.length := by
                    dsimp only [TrappedWitness.y_v]
                    rw [← ns_countGe_one_eq_length w.hb']; exact countGe_antitone_val w.b' w.hv1
                  omega
                have hst₁ : w.w_star + 2 ≤ a₁'.length + b₁'.length := by
                  have hn1 := ns_countGe_one_eq_length ctx.hn
                  have hm1 := ns_countGe_one_eq_length ctx.hm
                  omega
                have hwa'_drop : w.a' = a₁'.drop δ := by
                  dsimp only [TrappedWitness.a', a₁', a₁]
                  rw [ha_eq, List.drop_drop, List.drop_drop, List.drop_drop]
                  have hidx : x₀ + w.W₁ = x₁ + (w.W₁ + δ) := by omega
                  rw [hidx]
                have hb₁'_drop : b₁' = w.b'.drop δ := by
                  dsimp only [TrappedWitness.b', b₁', b₁]
                  rw [hb_eq, List.drop_drop, List.drop_drop, List.drop_drop]
                  have hidx : ctx.d - x₁ + (w.W₂ + ctx.X.card) = ctx.d - x₀ + (w.W₂ + ctx.X.card + δ) := by omega
                  rw [hidx]
                have hex_a' : excessSum w.a' ≤ excessSum a₁' := by
                  have hle_w : ∀ x ∈ w.a', x ≤ ctx.D := fun x hx =>
                    (caseII_seq_le_D ctx w.hmem).1 x (List.mem_of_mem_drop hx)
                  have hle_1 : ∀ x ∈ a₁', x ≤ ctx.D := fun x hx =>
                    (caseII_seq_le_D ctx hmem₁).1 x (List.mem_of_mem_drop hx)
                  rw [excessSum_eq_sum_countGe_Icc w.ha' (by omega) hle_w,
                      excessSum_eq_sum_countGe_Icc ha₁'_val (by omega) hle_1]
                  refine Finset.sum_le_sum (fun h _ => ?_)
                  rw [hwa'_drop, ns_countGe_drop_antitone ha₁'_val.2.2 δ h]; omega
                have hfitB₁ : excessSum b₁' + 2 * b₁'.length ≤ w.K_star.card := by
                  have hle_w : ∀ x ∈ w.b', x ≤ ctx.D := fun x hx =>
                    (caseII_seq_le_D ctx w.hmem).2 x (List.mem_of_mem_drop hx)
                  have hle_1 : ∀ x ∈ b₁', x ≤ ctx.D := fun x hx =>
                    (caseII_seq_le_D ctx hmem₁).2 x (List.mem_of_mem_drop hx)
                  have hex_le : excessSum b₁' ≤ excessSum w.b' := by
                    rw [excessSum_eq_sum_countGe_Icc hb₁'_val (by omega) hle_1,
                        excessSum_eq_sum_countGe_Icc w.hb' (by omega) hle_w]
                    refine Finset.sum_le_sum (fun h _ => ?_)
                    rw [hb₁'_drop, ns_countGe_drop_antitone w.hb'.2.2 δ h]; omega
                  have hlen_le : b₁'.length ≤ w.b'.length := by rw [hb₁'_drop, List.length_drop]; omega
                  omega
                by_cases hfitA₁ : excessSum a₁' + 2 * a₁'.length ≤ w.K_star.card
                · have ha₁'_cgD : countGe a₁' ctx.D = countGe a₁ ctx.D - w.W₁ :=
                    ns_countGe_drop_antitone ha₁_val.2.2 w.W₁ ctx.D
                  have hb₁'_cg1 : countGe b₁' 1 = b₁'.length := ns_countGe_one_eq_length hb₁'_val
                  have hUD1 : layerW ctx.F ctx.D + w.w_star + 1 ≤
                      ctx.Δ + countGe a₁' ctx.D + countGe b₁' 1 := by
                    rw [hb₁'_cg1]
                    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ ha₁'_cgD hb₁'_len ⊢
                    omega
                  by_cases hMb₁ : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
                      layerW ctx.F h + (w.w_star + 1 - b₁'.length) ≤ ctx.Δ + countGe a₁' h
                  · by_cases hxD1_pos : 1 ≤ countGe a₁' ctx.D
                    · have hMb₁_full : ∀ h ∈ Finset.Icc 2 ctx.D,
                          layerW ctx.F h + (w.w_star + 1 - b₁'.length) ≤ ctx.Δ + countGe a₁' h := fun h hh => by
                        by_cases hD : h = ctx.D
                        · subst hD
                          have : b₁'.length ≤ w.w_star := by omega
                          omega
                        · exact hMb₁ h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
                            by have := (Finset.mem_Icc.mp hh).2; omega⟩)
                      exact fitBdry_k0_bothFit_Mb_xD_pos_ab w hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hMb₁_full hxD1_pos
                    · have hMb_D₁ : layerW ctx.F ctx.D + (w.W₁ + (w.w_star + 1 - b₁'.length)) ≤
                          ctx.Δ + countGe a₁ ctx.D := by
                        have : b₁'.length ≤ w.w_star := by omega
                        dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hb₁'_len ⊢
                        omega
                      exact fitBdry_k0_bothFit_Mb_xD_zero_ab w hmem₁ hb₁'_pos hfitB₁ hMb₁ hMb_D₁
                        (by change countGe a₁' ctx.D = 0; omega) (by omega)
                  · exact fitBdry_k0_bothFit_lp_close_ab w hk0 hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hst₁
                      (uD := ctx.D) (vD := 1) (by omega) le_rfl (by omega) hUD1
                      (Or.inr ⟨by omega, hMb₁⟩)
                · have hArr₁ := ctx.hG (a₁, b₁) hmem₁
                  have hpeel := peelDrop_M1_red_tight (D := ctx.D) ha₁_val hb₁_val hArr₁ w.hK w.hKs₁
                    (X := ctx.X) (by dsimp only [TrappedWitness.W₂] at hb₁_small; omega)
                    (by change w.K_star.card < 2 * a₁'.length + excessSum a₁'; omega)
                  dsimp only at hpeel
                  change 2 * a₁'.length + excessSum a₁' + 2 * (b₁'.length - 1) +
                    (∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0) ≤
                    w.K_star.card + 2 * ctx.H.edgeSet.ncard at hpeel
                  have hlen_sum_eq : a₁'.length + b₁'.length = w.a'.length + w.b'.length := by
                    have hn1 := ns_countGe_one_eq_length ctx.hn
                    have hm1 := ns_countGe_one_eq_length ctx.hm
                    omega
                  have hW1_w := fitBdry_k0_W1_le w hk0
                  have hmid_2W : 2 * (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) ≤
                      2 * (ctx.D - 2) * ctx.Δ + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.a' h) +
                      ∑ h ∈ Finset.Icc 2 (ctx.D - 1), tauAB ctx.H (h - 1) 0 := by
                    have hper : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
                        2 * layerW ctx.F h ≤ 2 * ctx.Δ + countGe w.a' h + tauAB ctx.H (h - 1) 0 := fun h hh => by
                      have h1 := hMb h hh
                      have h2 := fitBdry_U_bound_a'_ab w w.hmem ht_pos hfitB (Finset.mem_Icc.mp hh).1
                      change countGe w.a' h ≤ (2 * (w.w_star + 1 - w.b'.length) - excessSum w.b') +
                        tauAB ctx.H (h - 1) 0 at h2
                      omega
                    have hs := Finset.sum_le_sum hper
                    rw [← Finset.mul_sum] at hs
                    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
                    have hcard : ctx.D - 1 + 1 - 2 = ctx.D - 2 := by omega
                    rw [hcard] at hs; linarith
                  have hcg_sum_eq : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.a' h = excessSum w.a' := by
                    have hle_w : ∀ x ∈ w.a', x ≤ ctx.D := fun x hx =>
                      (caseII_seq_le_D ctx w.hmem).1 x (List.mem_of_mem_drop hx)
                    rw [excessSum_eq_sum_countGe_Icc w.ha' (by omega) hle_w]
                    have hu : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hxD0, zero_add]
                  have htau_le : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), tauAB ctx.H (h - 1) 0 ≤
                      ∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0 :=
                    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
                  have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
                      layerW ctx.F 1 + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) + layerW ctx.F ctx.D := by
                    have hu1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    have hu2 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hu1, Finset.sum_insert (by simp), hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
                  have hDmul : 2 * ctx.Δ + 2 * (ctx.D - 2) * ctx.Δ + 2 * ctx.Δ = 2 * (ctx.D * ctx.Δ) := by
                    calc 2 * ctx.Δ + 2 * (ctx.D - 2) * ctx.Δ + 2 * ctx.Δ
                        = 2 * ((2 + (ctx.D - 2)) * ctx.Δ) := by ring
                      _ = 2 * (ctx.D * ctx.Δ) := by rw [Nat.add_sub_of_le (by omega)]
                  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
                      ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by omega
                  have hneed := ctx.hneed
                  have he_tot := ctx.he_tot
                  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
                  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
                  omega
        · refine fitBdry_k0_bothFit_lp_close w hk0 hfitA hfitB
            (Or.inr (Or.inr (Or.inr ⟨hMb, ctx.D, 1, by omega, le_rfl, by omega, ?_⟩)))
          rw [ns_countGe_one_eq_length w.hb']
          dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hWD_out hKcard ⊢
          omega
      · -- `U = 1, V = ctx.D`: main `Ma` top-layer closure!
        have hU_eq1 : U = 1 := by omega
        have hV_eqD : V = ctx.D := by omega
        subst hU_eq1; subst hV_eqD
        rw [ns_countGe_one_eq_length w.ha'] at ha'U
        by_cases hyD_pos : 1 ≤ countGe w.b' ctx.D
        · exfalso
          apply hnot_yD_pos
          refine ⟨hyD_pos, ?_⟩
          dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hKcard hs_le ⊢
          omega
        · have hyD0 : countGe w.b' ctx.D = 0 := by omega
          set a₁ := ctx.n.drop x₁
          set b₁ := ctx.m.drop (ctx.d - x₁)
          have ha₁_ne : a₁ ≠ [] := by
            intro hnil; have hlen : a₁.length = 0 := by rw [hnil]; simp
            have hcg : countGe ctx.n 1 ≤ ctx.n.length := by rw [ns_countGe_one_eq_length ctx.hn]
            rw [List.length_drop] at hlen; omega
          have hb₁_ne : b₁ ≠ [] := by
            intro hnil; have hlen : b₁.length = 0 := by rw [hnil]; simp
            have hcg : countGe ctx.m ctx.D ≤ ctx.m.length := by
              rw [← ns_countGe_one_eq_length ctx.hm]; exact countGe_antitone_val ctx.m (by omega)
            rw [List.length_drop] at hlen; omega
          have hmem₁ : (a₁, b₁) ∈ ctx.F := by
            rw [CaseIICtx.F, mem_shiftFam_iff]
            refine ⟨⟨ha₁_ne, hb₁_ne⟩, x₁, hx₁S, 0, Nat.zero_le _, ?_, ?_⟩
            · exact (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm
            · rw [hk0, Nat.sub_zero]
              exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
          have ha₁_val : IsValidSeq a₁ := (ctx.hF_val (a₁, b₁) hmem₁).1
          have hb₁_val : IsValidSeq b₁ := (ctx.hF_val (a₁, b₁) hmem₁).2
          have ha₁_len : a₁.length = countGe ctx.n 1 - x₁ := by
            rw [List.length_drop, ns_countGe_one_eq_length ctx.hn]
          have hb₁_cgD : countGe b₁ ctx.D = countGe ctx.m ctx.D - (ctx.d - x₁) :=
            ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₁) ctx.D
          have hWD_ab1 : layerW ctx.F ctx.D = a₁.length + countGe b₁ ctx.D - 1 := by omega
          by_cases ha₁_small : a₁.length ≤ w.W₁
          · have hcap := fitBdry_k0_bothFit_WD_small_cap w hmem₁ ha₁_val hb₁_val ha₁_small
            exact fitBdry_k0_bothFit_Ma_WD_small w hfitA hMa hyD0 (by omega)
          · by_cases ha₁_smallX : a₁.length ≤ w.W₁ + ctx.X.card
            · have hcap := fitBdry_k0_bothFit_Ma_WD_small_cap_X w hmem₁ (by omega) ha₁_smallX
              exact fitBdry_k0_bothFit_Ma_WD_small w hfitA hMa hyD0 (by omega)
            · have hwa_len : w.a.length = countGe ctx.n 1 - x₀ := by
                rw [ha_eq, List.length_drop, ns_countGe_one_eq_length ctx.hn]
              have hwb_cgD : countGe w.b ctx.D = countGe ctx.m ctx.D - (ctx.d - x₀) := by
                rw [hb_eq]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀) ctx.D
              have hwa'_len : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
              have hwb'_len : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
              by_cases hybD1 : 1 ≤ countGe w.b ctx.D
              · by_cases hwa_smallX : w.a.length ≤ w.W₁ + ctx.X.card
                · have hWD_w : layerW ctx.F ctx.D = w.a.length + countGe w.b ctx.D - 1 := by omega
                  have hcap := fitBdry_k0_bothFit_Ma_WD_small_cap_X w w.hmem (by omega) hwa_smallX
                  exact fitBdry_k0_bothFit_Ma_WD_small w hfitA hMa hyD0 (by omega)
                · have hX_s_w : ctx.X.card + 1 ≤ w.a'.length := by omega
                  have hMa_D_w : layerW ctx.F ctx.D +
                      (w.W₂ + ctx.X.card + (w.w_star + 1 - w.a'.length)) ≤ ctx.Δ + countGe w.b ctx.D := by
                    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hwa'_len hKcard hs_le ⊢
                    omega
                  exact fitBdry_k0_bothFit_Ma_yD_zero_ab w w.hmem hX_s_w hfitA hMa hMa_D_w hyD0 hybD1
              · -- `countGe w.b ctx.D = 0`, `w.W₁ + ctx.X.card < a₁.length`, `1 ≤ countGe b₁ ctx.D`:
                have hx₀_lt_x₁ : x₀ < x₁ := by omega
                set δ := x₁ - x₀
                set a₁' := a₁.drop w.W₁
                set b₁' := b₁.drop (w.W₂ + ctx.X.card)
                have hwa_pos : 1 ≤ w.a.length := isValidSeq_length_pos w.ha
                have hwb_pos : 1 ≤ w.b.length := isValidSeq_length_pos w.hb
                have hwb_len : w.b.length = ctx.m.length - (ctx.d - x₀) := by rw [hb_eq, List.length_drop]
                have hb₁_len : b₁.length = ctx.m.length - (ctx.d - x₁) := List.length_drop ..
                have ha₁'_len : a₁'.length = a₁.length - w.W₁ := List.length_drop ..
                have hb₁'_len : b₁'.length = b₁.length - (w.W₂ + ctx.X.card) := List.length_drop ..
                have hX_s1 : ctx.X.card + 1 ≤ a₁'.length := by omega
                have ha₁'_pos : 1 ≤ a₁'.length := by omega
                have hb₁'_pos : 1 ≤ b₁'.length := by omega
                have ha₁'_val : IsValidSeq a₁' := isValidSeq_drop ha₁_val w.W₁ (by omega)
                have hb₁'_val : IsValidSeq b₁' := isValidSeq_drop hb₁_val (w.W₂ + ctx.X.card) (by omega)
                have hst_w : w.w_star + 2 ≤ w.a'.length + w.b'.length := by
                  have ⟨hsub, _⟩ := w.hWh_sub_Δ
                  have hx_le : w.x_u ≤ w.a'.length := by
                    dsimp only [TrappedWitness.x_u]
                    rw [← ns_countGe_one_eq_length w.ha']; exact countGe_antitone_val w.a' w.hu1
                  have hy_le : w.y_v ≤ w.b'.length := by
                    dsimp only [TrappedWitness.y_v]
                    rw [← ns_countGe_one_eq_length w.hb']; exact countGe_antitone_val w.b' w.hv1
                  omega
                have hst₁ : w.w_star + 2 ≤ a₁'.length + b₁'.length := by
                  have hn1 := ns_countGe_one_eq_length ctx.hn
                  have hm1 := ns_countGe_one_eq_length ctx.hm
                  omega
                have ha₁'_drop : a₁' = w.a'.drop δ := by
                  dsimp only [TrappedWitness.a', a₁', a₁]
                  rw [ha_eq, List.drop_drop, List.drop_drop, List.drop_drop]
                  have hidx : x₁ + w.W₁ = x₀ + (w.W₁ + δ) := by omega
                  rw [hidx]
                have hwb'_drop : w.b' = b₁'.drop δ := by
                  dsimp only [TrappedWitness.b', b₁', b₁]
                  rw [hb_eq, List.drop_drop, List.drop_drop, List.drop_drop]
                  have hidx : ctx.d - x₀ + (w.W₂ + ctx.X.card) = ctx.d - x₁ + (w.W₂ + ctx.X.card + δ) := by omega
                  rw [hidx]
                have hex_b' : excessSum w.b' ≤ excessSum b₁' := by
                  have hle_w : ∀ y ∈ w.b', y ≤ ctx.D := fun y hy =>
                    (caseII_seq_le_D ctx w.hmem).2 y (List.mem_of_mem_drop hy)
                  have hle_1 : ∀ y ∈ b₁', y ≤ ctx.D := fun y hy =>
                    (caseII_seq_le_D ctx hmem₁).2 y (List.mem_of_mem_drop hy)
                  rw [excessSum_eq_sum_countGe_Icc w.hb' (by omega) hle_w,
                      excessSum_eq_sum_countGe_Icc hb₁'_val (by omega) hle_1]
                  refine Finset.sum_le_sum (fun h _ => ?_)
                  rw [hwb'_drop, ns_countGe_drop_antitone hb₁'_val.2.2 δ h]; omega
                have hfitA₁ : excessSum a₁' + 2 * a₁'.length ≤ w.K_star.card := by
                  have hle_w : ∀ x ∈ w.a', x ≤ ctx.D := fun x hx =>
                    (caseII_seq_le_D ctx w.hmem).1 x (List.mem_of_mem_drop hx)
                  have hle_1 : ∀ x ∈ a₁', x ≤ ctx.D := fun x hx =>
                    (caseII_seq_le_D ctx hmem₁).1 x (List.mem_of_mem_drop hx)
                  have hex_le : excessSum a₁' ≤ excessSum w.a' := by
                    rw [excessSum_eq_sum_countGe_Icc ha₁'_val (by omega) hle_1,
                        excessSum_eq_sum_countGe_Icc w.ha' (by omega) hle_w]
                    refine Finset.sum_le_sum (fun h _ => ?_)
                    rw [ha₁'_drop, ns_countGe_drop_antitone w.ha'.2.2 δ h]; omega
                  have hlen_le : a₁'.length ≤ w.a'.length := by rw [ha₁'_drop, List.length_drop]; omega
                  omega
                by_cases hfitB₁ : excessSum b₁' + 2 * b₁'.length ≤ w.K_star.card
                · have hb₁'_cgD : countGe b₁' ctx.D = countGe b₁ ctx.D - (w.W₂ + ctx.X.card) :=
                    ns_countGe_drop_antitone hb₁_val.2.2 (w.W₂ + ctx.X.card) ctx.D
                  have ha₁'_cg1 : countGe a₁' 1 = a₁'.length := ns_countGe_one_eq_length ha₁'_val
                  have hU1D : layerW ctx.F ctx.D + w.w_star + 1 ≤
                      ctx.Δ + countGe a₁' 1 + countGe b₁' ctx.D := by
                    rw [ha₁'_cg1]
                    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hb₁'_cgD ha₁'_len ⊢
                    omega
                  by_cases hMa₁ : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
                      layerW ctx.F h + (w.w_star + 1 - a₁'.length) ≤ ctx.Δ + countGe b₁' h
                  · by_cases hyD1_pos : 1 ≤ countGe b₁' ctx.D
                    · have hMa₁_full : ∀ h ∈ Finset.Icc 2 ctx.D,
                          layerW ctx.F h + (w.w_star + 1 - a₁'.length) ≤ ctx.Δ + countGe b₁' h := fun h hh => by
                        by_cases hD : h = ctx.D
                        · subst hD
                          have : a₁'.length ≤ w.w_star := by omega
                          omega
                        · exact hMa₁ h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
                            by have := (Finset.mem_Icc.mp hh).2; omega⟩)
                      exact fitBdry_k0_bothFit_Ma_yD_pos_ab w hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hMa₁_full hyD1_pos
                    · have hMa_D₁ : layerW ctx.F ctx.D +
                          (w.W₂ + ctx.X.card + (w.w_star + 1 - a₁'.length)) ≤ ctx.Δ + countGe b₁ ctx.D := by
                        have : a₁'.length ≤ w.w_star := by omega
                        dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ ha₁'_len ⊢
                        omega
                      exact fitBdry_k0_bothFit_Ma_yD_zero_ab w hmem₁ hX_s1 hfitA₁ hMa₁ hMa_D₁
                        (by change countGe b₁' ctx.D = 0; omega) (by omega)
                  · exact fitBdry_k0_bothFit_lp_close_ab w hk0 hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hst₁
                      (uD := 1) (vD := ctx.D) le_rfl (by omega) (by omega) hU1D
                      (Or.inl ⟨by omega, hMa₁⟩)
                · have hArr₁ := ctx.hG (a₁, b₁) hmem₁
                  have hpeel := peelDrop_M1_blue_tight (D := ctx.D) ha₁_val hb₁_val hArr₁ w.hK w.hKs₁
                    (X := ctx.X) (by dsimp only [TrappedWitness.W₁] at ha₁_small; omega)
                    (by change w.K_star.card < 2 * b₁'.length + excessSum b₁'; omega)
                  dsimp only at hpeel
                  change 2 * b₁'.length + excessSum b₁' + 2 * (a₁'.length - 1) +
                    (∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1)) ≤
                    w.K_star.card + 2 * ctx.H.edgeSet.ncard at hpeel
                  have hlen_sum_eq : a₁'.length + b₁'.length = w.a'.length + w.b'.length := by
                    have hn1 := ns_countGe_one_eq_length ctx.hn
                    have hm1 := ns_countGe_one_eq_length ctx.hm
                    omega
                  have hW1_w := fitBdry_k0_W1_le w hk0
                  have hmid_2W : 2 * (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) ≤
                      2 * (ctx.D - 2) * ctx.Δ + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.b' h) +
                      ∑ h ∈ Finset.Icc 2 (ctx.D - 1), tauAB ctx.H 0 (h - 1) := by
                    have hper : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
                        2 * layerW ctx.F h ≤ 2 * ctx.Δ + countGe w.b' h + tauAB ctx.H 0 (h - 1) := fun h hh => by
                      have h1 := hMa h hh
                      have h2 := fitBdry_U_bound w hfitA (Finset.mem_Icc.mp hh).1
                      omega
                    have hs := Finset.sum_le_sum hper
                    rw [← Finset.mul_sum] at hs
                    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
                    have hcard : ctx.D - 1 + 1 - 2 = ctx.D - 2 := by omega
                    rw [hcard] at hs; linarith
                  have hcg_sum_eq : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.b' h = excessSum w.b' := by
                    have hle_w : ∀ y ∈ w.b', y ≤ ctx.D := fun y hy =>
                      (caseII_seq_le_D ctx w.hmem).2 y (List.mem_of_mem_drop hy)
                    rw [excessSum_eq_sum_countGe_Icc w.hb' (by omega) hle_w]
                    have hu : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hyD0, zero_add]
                  have htau_le : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), tauAB ctx.H 0 (h - 1) ≤
                      ∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) :=
                    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
                  have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
                      layerW ctx.F 1 + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) + layerW ctx.F ctx.D := by
                    have hu1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    have hu2 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hu1, Finset.sum_insert (by simp), hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
                  have hDmul : 2 * ctx.Δ + 2 * (ctx.D - 2) * ctx.Δ + 2 * ctx.Δ = 2 * (ctx.D * ctx.Δ) := by
                    calc 2 * ctx.Δ + 2 * (ctx.D - 2) * ctx.Δ + 2 * ctx.Δ
                        = 2 * ((2 + (ctx.D - 2)) * ctx.Δ) := by ring
                      _ = 2 * (ctx.D * ctx.Δ) := by rw [Nat.add_sub_of_le (by omega)]
                  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
                      ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by omega
                  have hneed := ctx.hneed
                  have he_tot := ctx.he_tot
                  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
                  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
                  omega

/-! ### `bothFit` LP-Dual Closure at `D - 1` & Master `k = 0` `bothFit` Dispatcher -/

/-- When `ctx.k = 0`, both `w.a'` and `w.b'` fit in `w.K_star`, `layerW ctx.F ctx.D ≤ ctx.Δ`,
and neither `(1, h)` nor `(h, 1)` dominates every `h ∈ Icc 2 (ctx.D - 1)`, `gap2_thm33_tight_Dsub1`
bounds `∑ h ∈ Icc 1 (ctx.D - 1), layerW ctx.F h ≤ (ctx.D - 1) * ctx.Δ + e(H)`, closing `ctx.Goal`. -/
theorem fitBdry_k0_bothFit_below_top_Dsub1 {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ)
    (hnot_Ma : ¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h)
    (hnot_Mb : ¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hw_le_Δ : w.w_star ≤ ctx.Δ := by
    have := w.hsumΔ; dsimp only [TrappedWitness.w_star]; omega
  set s := w.a'.length
  set t := w.b'.length
  set Sa := w.a'.sum
  set Sb := w.b'.sum
  have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ t := isValidSeq_length_pos w.hb'
  have hSa_eq : Sa + s = excessSum w.a' + 2 * s := by have := list_sum_eq_len_add_excessSum w.ha'; omega
  have hSb_eq : Sb + t = excessSum w.b' + 2 * t := by have := list_sum_eq_len_add_excessSum w.hb'; omega
  have hs_le : s ≤ w.w_star := by omega
  have ht_le : t ≤ w.w_star := by omega
  have hSa_e : Sa + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_left w hfitA; rw [hKcard] at this; omega
  have hSb_e : Sb + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_right w hfitB; rw [hKcard] at this; omega
  have hst : w.w_star + 2 ≤ s + t := by
    have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
    have hx_le : w.x_u ≤ s := by
      dsimp only [TrappedWitness.x_u, s]
      rw [← ns_countGe_one_eq_length w.ha']; exact countGe_antitone_val w.a' w.hu1
    have hy_le : w.y_v ≤ t := by
      dsimp only [TrappedWitness.y_v, t]
      rw [← ns_countGe_one_eq_length w.hb']; exact countGe_antitone_val w.b' w.hv1
    omega
  push Not at hnot_Ma hnot_Mb
  obtain ⟨hA_bad, hhA_Icc, hhA_gt⟩ := hnot_Ma
  obtain ⟨hB_bad, hhB_Icc, hhB_gt⟩ := hnot_Mb
  let J := (Finset.Icc 1 (ctx.D - 1)).filter (fun h =>
    ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
      1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0)
  have hJ_sub1 : J ⊆ Finset.Icc 1 (ctx.D - 1) := Finset.filter_subset ..
  have hJ_sub : J ⊆ Finset.Icc 1 ctx.D :=
    Finset.Subset.trans hJ_sub1 (Finset.Icc_subset_Icc_right (by omega))
  have hJ_card_le : J.card ≤ ctx.D - 1 := by
    have hc := Finset.card_le_card hJ_sub1; rw [Nat.card_Icc] at hc; omega
  have hhA_in_J : hA_bad ∈ J := by
    have hhA_1 : hA_bad ∈ Finset.Icc 1 (ctx.D - 1) :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhA_Icc).1; omega, (Finset.mem_Icc.mp hhA_Icc).2⟩
    have hpos : 1 ≤ layerW ctx.F hA_bad := by dsimp only [s] at *; omega
    obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hhA_1).1 hpos
    refine Finset.mem_filter.mpr ⟨hhA_1, u0, v0, hu1, hv1, huv, ?_, ?_⟩ <;>
      (dsimp only [s] at *; omega)
  have hhB_in_J : hB_bad ∈ J := by
    have hhB_1 : hB_bad ∈ Finset.Icc 1 (ctx.D - 1) :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhB_Icc).1; omega, (Finset.mem_Icc.mp hhB_Icc).2⟩
    have hpos : 1 ≤ layerW ctx.F hB_bad := by dsimp only [t] at *; omega
    obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hhB_1).1 hpos
    refine Finset.mem_filter.mpr ⟨hhB_1, u0, v0, hu1, hv1, huv, ?_, ?_⟩ <;>
      (dsimp only [t] at *; omega)
  let u : ℕ → ℕ := fun h => if hh : h ∈ J then (Finset.mem_filter.mp hh).2.choose else 0
  let v : ℕ → ℕ := fun h => if hh : h ∈ J then (Finset.mem_filter.mp hh).2.choose_spec.choose else 0
  have huv_J : ∀ h ∈ J, 1 ≤ u h ∧ 1 ≤ v h ∧ u h + v h = h + 1 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' (u h) + countGe w.b' (v h) := fun h hh => by
    have hsp := (Finset.mem_filter.mp hh).2.choose_spec.choose_spec
    have hu_eq : u h = (Finset.mem_filter.mp hh).2.choose := dif_pos hh
    have hv_eq : v h = (Finset.mem_filter.mp hh).2.choose_spec.choose := dif_pos hh
    rw [hu_eq, hv_eq]; exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2⟩
  let a1 : ℕ := max 1 (w.a'[0]'(by omega))
  let b1 : ℕ := max 1 (w.b'[0]'(by omega))
  have ha'_le : ∀ x ∈ w.a', x ≤ a1 := fun x hx => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0; exact le_max_right ..
    · exact le_trans (List.pairwise_iff_getElem.mp w.ha'.2.2 0 idx (by omega) hidx (by omega)) (le_max_right ..)
  have hb'_le : ∀ x ∈ w.b', x ≤ b1 := fun x hx => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0; exact le_max_right ..
    · exact le_trans (List.pairwise_iff_getElem.mp w.hb'.2.2 0 idx (by omega) hidx (by omega)) (le_max_right ..)
  have hcountA_gt : ∀ j, a1 < j → countGe w.a' j = 0 := fun j hj => by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro idx hm; have h1 := (Finset.mem_filter.mp hm).2
    have h2 := ha'_le w.a'[idx] (List.getElem_mem idx.isLt); omega
  have hcountB_gt : ∀ j, b1 < j → countGe w.b' j = 0 := fun j hj => by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro idx hm; have h1 := (Finset.mem_filter.mp hm).2
    have h2 := hb'_le w.b'[idx] (List.getElem_mem idx.isLt); omega
  let P : ℕ → ℕ := fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
  let Q : ℕ → ℕ := fun ℓ => (J.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
  let Ma : ℕ := (Finset.Icc 1 a1).sup (fun k => P k - k)
  let Mb : ℕ := (Finset.Icc 1 b1).sup (fun ℓ => Q ℓ - ℓ)
  have hMsum_J : Ma + Mb ≤ J.card - 1 := by
    have ha1_ne : (Finset.Icc 1 a1).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩
    have hb1_ne : (Finset.Icc 1 b1).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩
    obtain ⟨k, hk, hMa_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 a1) ha1_ne (fun k => P k - k)
    obtain ⟨ℓ, hℓ, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 b1) hb1_ne (fun ℓ => Q ℓ - ℓ)
    have hpref := gap2_prefix_sum_le (D := ctx.D) (a1 := a1) (b1 := b1) (δ := 0) J hJ_sub u v
      (fun h hh => Or.inr (Or.inr (by have := (huv_J h hh).2.2.1; omega)))
      (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hℓ).2
    change P k + Q ℓ ≤ J.card + (k + ℓ - 1 - 0) at hpref
    have hP_le : P k ≤ J.card := Finset.card_filter_le ..
    have hQ_le : Q ℓ ≤ J.card := Finset.card_filter_le ..
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hℓ1 := (Finset.mem_Icc.mp hℓ).1
    dsimp only [Ma, Mb]; rw [hMa_eq, hMb_eq]; omega
  have hMa_le : Ma ≤ ctx.D - 3 := by
    refine Finset.sup_le (fun k hk => ?_)
    have hk1 := (Finset.mem_Icc.mp hk).1
    by_cases hk1eq : k = 1
    · subst hk1eq
      have hsub : J.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) ⊆ J.erase hA_bad := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hu1⟩
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, hhJ⟩
        subst heq
        have hsp := huv_J h hhJ
        have hu_eq1 : u h = 1 := by omega
        have hv_eq : v h = h := by omega
        rw [hu_eq1, hv_eq, ns_countGe_one_eq_length w.ha'] at hsp
        dsimp only [s] at *; omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hhA_in_J] at hc
      change P 1 ≤ J.card - 1 at hc; omega
    · have hP_le : P k ≤ J.card := Finset.card_filter_le ..
      omega
  have hMb_le : Mb ≤ ctx.D - 3 := by
    refine Finset.sup_le (fun ℓ hℓ => ?_)
    have hℓ1 := (Finset.mem_Icc.mp hℓ).1
    by_cases hℓ1eq : ℓ = 1
    · subst hℓ1eq
      have hsub : J.filter (fun h => 1 ≤ v h ∧ v h ≤ 1) ⊆ J.erase hB_bad := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hv1⟩
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, hhJ⟩
        subst heq
        have hsp := huv_J h hhJ
        have hv_eq1 : v h = 1 := by omega
        have hu_eq : u h = h := by omega
        rw [hv_eq1, hu_eq, ns_countGe_one_eq_length w.hb'] at hsp
        dsimp only [t] at *; omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hhB_in_J] at hc
      change Q 1 ≤ J.card - 1 at hc; omega
    · have hQ_le : Q ℓ ≤ J.card := Finset.card_filter_le ..
      omega
  let xA : ℕ → ℕ := fun j => if j = 0 then 0 else countGe w.a' j
  let xB : ℕ → ℕ := fun j => if j = 0 then 0 else countGe w.b' j
  have hsumA_le : ∑ h ∈ J, countGe w.a' (u h) ≤ Ma * s + Sa := by
    have heq1 : ∑ h ∈ J, countGe w.a' (u h) = ∑ h ∈ J, xA (u h) :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [xA]; rw [if_neg (by have := (huv_J h hh).1; omega)])
    rw [heq1, gap2_sum_x_at_u_eq (a1 := a1) J u
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by simp [xA]) (fun j hj => by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt j hj)]
    have hstep1 := gap2_sum_P_le_excess_add_S (a1 := a1) (x := xA) P
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt (a1 + 1) (by omega))
    have hstep2 := gap2_sum_excess_add_bad_le (a1 := a1) (M := Ma) (x := xA) (P := P)
      (fun k hk => Finset.le_sup (f := fun k => P k - k) hk)
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.a' (by omega))
      (by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt (a1 + 1) (by omega))
    have hxA1 : xA 1 = s := by dsimp only [xA, s]; rw [if_neg (by omega), ns_countGe_one_eq_length w.ha']
    have hSA_eq : ∑ j ∈ Finset.Icc 1 a1, xA j = Sa :=
      (Finset.sum_congr rfl (fun j hj => by dsimp only [xA]; rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)])).trans
        (sum_Icc_countGe_eq_sum w.ha' (le_max_left ..) ha'_le)
    rw [hxA1] at hstep2; rw [hSA_eq] at hstep1
    change ∑ k ∈ Finset.Icc 1 a1, P k * (xA k - xA (k + 1)) ≤ Ma * s + Sa
    omega
  have hsumB_le : ∑ h ∈ J, countGe w.b' (v h) ≤ Mb * t + Sb := by
    have heq1 : ∑ h ∈ J, countGe w.b' (v h) = ∑ h ∈ J, xB (v h) :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [xB]; rw [if_neg (by have := (huv_J h hh).2.1; omega)])
    rw [heq1, gap2_sum_x_at_u_eq (a1 := b1) J v
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by simp [xB]) (fun j hj => by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt j hj)]
    have hstep1 := gap2_sum_P_le_excess_add_S (a1 := b1) (x := xB) Q
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt (b1 + 1) (by omega))
    have hstep2 := gap2_sum_excess_add_bad_le (a1 := b1) (M := Mb) (x := xB) (P := Q)
      (fun k hk => Finset.le_sup (f := fun k => Q k - k) hk)
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val w.b' (by omega))
      (by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt (b1 + 1) (by omega))
    have hxB1 : xB 1 = t := by dsimp only [xB, t]; rw [if_neg (by omega), ns_countGe_one_eq_length w.hb']
    have hSB_eq : ∑ j ∈ Finset.Icc 1 b1, xB j = Sb :=
      (Finset.sum_congr rfl (fun j hj => by dsimp only [xB]; rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)])).trans
        (sum_Icc_countGe_eq_sum w.hb' (le_max_left ..) hb'_le)
    rw [hxB1] at hstep2; rw [hSB_eq] at hstep1
    change ∑ k ∈ Finset.Icc 1 b1, Q k * (xB k - xB (k + 1)) ≤ Mb * t + Sb
    omega
  have hsum_J : (∑ h ∈ J, layerW ctx.F h) + J.card * w.w_star + J.card ≤
      J.card * ctx.Δ + (∑ h ∈ J, countGe w.a' (u h)) + ∑ h ∈ J, countGe w.b' (v h) := by
    have h1 := Finset.sum_le_sum (fun h hh => (huv_J h hh).2.2.2)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hout : ∀ h ∈ Finset.Icc 1 (ctx.D - 1) \ J, layerW ctx.F h + w.w_star ≤ ctx.Δ := fun h hh => by
    have hhI := (Finset.mem_sdiff.mp hh).1
    have hnotJ := (Finset.mem_sdiff.mp hh).2
    by_cases hpos : 1 ≤ layerW ctx.F h
    · obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hhI).1 hpos
      by_cases hsum0 : countGe w.a' u0 + countGe w.b' v0 = 0
      · omega
      · exact False.elim (hnotJ (Finset.mem_filter.mpr ⟨hhI, u0, v0, hu1, hv1, huv, by omega, by omega⟩))
    · omega
  have hsum_out : (∑ h ∈ Finset.Icc 1 (ctx.D - 1) \ J, layerW ctx.F h) +
      (Finset.Icc 1 (ctx.D - 1) \ J).card * w.w_star ≤
      (Finset.Icc 1 (ctx.D - 1) \ J).card * ctx.Δ := by
    have h1 := Finset.sum_le_sum hout
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1; exact h1
  have hsplit := Finset.sum_sdiff (f := fun h => layerW ctx.F h) hJ_sub1
  have hcard := Finset.card_sdiff_add_card_eq_card hJ_sub1
  rw [Nat.card_Icc] at hcard
  have hcard' : (Finset.Icc 1 (ctx.D - 1) \ J).card + J.card = ctx.D - 1 := by omega
  have hΔ_eq : (Finset.Icc 1 (ctx.D - 1) \ J).card * ctx.Δ + J.card * ctx.Δ = (ctx.D - 1) * ctx.Δ := by
    rw [← Nat.add_mul, hcard']
  have hw_eq : (Finset.Icc 1 (ctx.D - 1) \ J).card * w.w_star + J.card * w.w_star = (ctx.D - 1) * w.w_star := by
    rw [← Nat.add_mul, hcard']
  have hbelow_le : ∑ h ∈ Finset.Icc 1 (ctx.D - 1), layerW ctx.F h ≤
      (ctx.D - 1) * ctx.Δ + ctx.H.edgeSet.ncard := by
    by_cases hle2 : J.card ≤ 2
    · have hM1 : Ma + Mb ≤ 1 := by omega
      have hMt : Ma * s + Mb * t ≤ w.w_star := by
        calc Ma * s + Mb * t ≤ Ma * w.w_star + Mb * w.w_star :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hs_le) (Nat.mul_le_mul_left _ ht_le)
          _ = (Ma + Mb) * w.w_star := (Nat.add_mul ..).symm
          _ ≤ 1 * w.w_star := Nat.mul_le_mul_right _ hM1
          _ = w.w_star := one_mul _
      have h4w : 4 * w.w_star ≤ (ctx.D - 1) * w.w_star := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hMsum : Ma + Mb ≤ ctx.D - 2 := by omega
      have hthm := gap2_thm33_tight_Dsub1 hD5 hs_le ht_le hst (by omega) (by omega)
        hSa_e hSb_e hMa_le hMb_le hMsum
      omega
  have hsplit_D : Finset.Icc 1 ctx.D = insert ctx.D (Finset.Icc 1 (ctx.D - 1)) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hD_Δ : ctx.Δ + (ctx.D - 1) * ctx.Δ = ctx.D * ctx.Δ := by
    calc ctx.Δ + (ctx.D - 1) * ctx.Δ = (1 + (ctx.D - 1)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
    rw [hsplit_D, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
  have hneed := ctx.hneed
  have he_tot := ctx.he_tot
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
  omega

/-- `k = 0` `bothFit` dispatcher (both `w.a'` and `w.b'` fit in `w.K_star`). -/
theorem caseII_close_of_fitting_lists (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) :
    ctx.Goal := by
  have hk0 : ctx.k = 0 := htop.hk0
  have hD5 := ctx.hD5
  by_cases hD_ne_mid : layerW ctx.F ctx.D = 0 ∨ ctx.Δ < layerW ctx.F ctx.D
  · have hsum := fitBdry_k0_bothFit_sum_le_of_D_ne_mid w hk0 hfitA hfitB hD_ne_mid
    have hneed := ctx.hneed
    have he_tot := ctx.he_tot
    change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
    omega
  · push Not at hD_ne_mid
    have hWD1 : 1 ≤ layerW ctx.F ctx.D := by omega
    have hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ := hD_ne_mid.2
    by_cases hMa : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
        layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h
    · by_cases hyD_pos_case : 1 ≤ countGe w.b' ctx.D ∧
          layerW ctx.F ctx.D + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' ctx.D
      · have hMa_full : ∀ h ∈ Finset.Icc 2 ctx.D,
            layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h := fun h hh => by
          by_cases hD : h = ctx.D
          · subst hD; exact hyD_pos_case.2
          · exact hMa h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
        exact fitBdry_k0_bothFit_Ma_yD_pos w hfitA hfitB hMa_full hyD_pos_case.1
      · by_cases hyD0 : countGe w.b' ctx.D = 0
        · obtain ⟨x₁, hx₁S, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
            layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS (by omega : 1 ≤ ctx.D) hWD1
          by_cases hU_eq1 : U = 1
          · have hV_eqD : V = ctx.D := by omega
            subst hU_eq1; subst hV_eqD
            set a₁ := ctx.n.drop x₁
            set b₁ := ctx.m.drop (ctx.d - x₁)
            have ha₁_ne : a₁ ≠ [] := by
              intro hnil
              have hlen : a₁.length = 0 := by rw [hnil]; simp
              have hcg : countGe ctx.n 1 ≤ ctx.n.length := by
                rw [ns_countGe_one_eq_length ctx.hn]
              rw [List.length_drop] at hlen; omega
            have hb₁_ne : b₁ ≠ [] := by
              intro hnil
              have hlen : b₁.length = 0 := by rw [hnil]; simp
              have hcg : countGe ctx.m ctx.D ≤ ctx.m.length := by
                rw [← ns_countGe_one_eq_length ctx.hm]; exact countGe_antitone_val ctx.m (by omega)
              rw [List.length_drop] at hlen; omega
            have hmem₁ : (a₁, b₁) ∈ ctx.F := by
              rw [CaseIICtx.F, mem_shiftFam_iff]
              refine ⟨⟨ha₁_ne, hb₁_ne⟩, x₁, hx₁S, 0, Nat.zero_le _, ?_, ?_⟩
              · exact (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm
              · rw [hk0, Nat.sub_zero]
                exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
            have ha₁_val : IsValidSeq a₁ := (ctx.hF_val (a₁, b₁) hmem₁).1
            have hb₁_val : IsValidSeq b₁ := (ctx.hF_val (a₁, b₁) hmem₁).2
            have ha₁_len : a₁.length = countGe ctx.n 1 - x₁ := by
              rw [List.length_drop, ns_countGe_one_eq_length ctx.hn]
            have hb₁_cg : countGe b₁ ctx.D = countGe ctx.m ctx.D - (ctx.d - x₁) :=
              ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₁) ctx.D
            have hWD_ab1 : layerW ctx.F ctx.D = a₁.length + countGe b₁ ctx.D - 1 := by
              have hx₁d := ctx.hS x₁ hx₁S
              change layerW ctx.F ctx.D = countGe ctx.n 1 + countGe ctx.m ctx.D - ctx.d - 1 at hEq
              omega
            by_cases ha₁_small : a₁.length ≤ w.W₁
            · have hcap := fitBdry_k0_bothFit_WD_small_cap w hmem₁ ha₁_val hb₁_val ha₁_small
              exact fitBdry_k0_bothFit_Ma_WD_small w hfitA hMa hyD0 (by omega)
            · by_cases hybD1 : 1 ≤ countGe w.b ctx.D
              · by_cases hMa_b_2D1 : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
                    layerW ctx.F h + (w.W₂ + ctx.X.card + (w.w_star + 1 - w.a'.length)) ≤
                      ctx.Δ + countGe w.b h
                · obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
                  dsimp only at ha₀_eq hb₀_eq
                  have hc₀0 : c₀ = 0 := by omega
                  subst hc₀0
                  have ha_eq : w.a = ctx.n.drop x₀ := by
                    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
                  have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
                    rw [hb₀_eq, hk0, Nat.sub_zero]
                    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
                  have hcancel := fitBdry_k0_shift_cancel (ctx.hS x₀ hx₀S) (ctx.hS x₁ hx₁S) hAn hBm
                  have hwa_len : w.a.length = countGe ctx.n 1 - x₀ := by
                    rw [ha_eq, List.length_drop, ns_countGe_one_eq_length ctx.hn]
                  have hwb_cg : countGe w.b ctx.D = countGe ctx.m ctx.D - (ctx.d - x₀) := by
                    rw [hb_eq]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀) ctx.D
                  have hs_eq : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
                  have hsumΔ := w.hsumΔ
                  have hKcard := w.hK_card
                  have hs_le : w.a'.length ≤ w.w_star := by omega
                  have hMa_b : ∀ h ∈ Finset.Icc 2 ctx.D,
                      layerW ctx.F h + (w.W₂ + ctx.X.card + (w.w_star + 1 - w.a'.length)) ≤
                        ctx.Δ + countGe w.b h := fun h hh => by
                    by_cases hD : h = ctx.D
                    · subst hD
                      dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at *
                      omega
                    · exact hMa_b_2D1 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
                        by have := (Finset.mem_Icc.mp hh).2; omega⟩)
                  exact fitBdry_k0_bothFit_Ma_yD_zero w hfitA hMa_b hyD0 hybD1
                · exact fitBdry_k0_bothFit_Ma_rem_close_pub ctx htop w hfitA hfitB hWD1 hWD_le hMa hyD_pos_case
              · exact fitBdry_k0_bothFit_Ma_rem_close_pub ctx htop w hfitA hfitB hWD1 hWD_le hMa hyD_pos_case
          · exact fitBdry_k0_bothFit_Ma_rem_close_pub ctx htop w hfitA hfitB hWD1 hWD_le hMa hyD_pos_case
        · exact fitBdry_k0_bothFit_Ma_rem_close_pub ctx htop w hfitA hfitB hWD1 hWD_le hMa hyD_pos_case
    · by_cases hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
          layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h
      · exact fitBdry_k0_bothFit_Mb_close_pub ctx htop w hfitA hfitB hWD1 hWD_le hMa hMb
      · exact fitBdry_k0_bothFit_below_top_Dsub1 w hk0 hfitA hfitB hWD_le hMa hMb

/-- Boundary form of the fitting-list edge bound. -/
theorem caseII_fitBdry_k0_bothFit_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (_hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (_hnotZO₀ : ¬ IsZOCovered ctx h₀) :
    ctx.Goal :=
  caseII_close_of_fitting_lists ctx htop w hfitA hfitB

end Erdos561
