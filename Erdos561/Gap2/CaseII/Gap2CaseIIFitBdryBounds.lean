module

public import Erdos561.Gap2.Arith.Gap2CaseIIFitBdryArith
public import Erdos561.Gap2.CaseII.Gap2CaseIIClassify

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

def redKs1_fb {N : ℕ} (G : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N)))
    (R₀ : SimpleGraph (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := (G.Adj u v ∧ ∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨ R₀.Adj u v
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, K, hK, hu, hv⟩ | h2
    · exact Or.inl ⟨h1.symm, K, hK, hv, hu⟩
    · exact Or.inr h2.symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, _⟩ | h2
    · exact G.loopless.irrefl x h1
    · exact R₀.loopless.irrefl x h2⟩

private lemma ctx_N_pos {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) : 0 < ctx.N := by
  have h1 := w.hK_card
  have h2 : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
  omega

/-- Generic cardinality bound: if every star `i ∈ J` in a copy `c` contains a vertex of `S`,
then `J.card ≤ S.card`. -/
private lemma card_stars_hitting_set_le {N : ℕ} (hN : 0 < N) {G : SimpleGraph (Fin N)} {l : List ℕ}
    (c : (starForestL l).Copy G) (J : Finset (Fin l.length)) (S : Finset (Fin N))
    (hhit : ∀ i ∈ J, ∃ j : Fin (l[i] + 1), c ⟨i, j⟩ ∈ S) : J.card ≤ S.card := by
  let f : Fin l.length → Fin N := fun i =>
    if hi : i ∈ J then c ⟨i, (hhit i hi).choose⟩ else ⟨0, hN⟩
  refine Finset.card_le_card_of_injOn f (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
  · have hi' : i ∈ J := Finset.mem_coe.mp hi
    simp only [f, dif_pos hi']
    exact (hhit i hi').choose_spec
  · have hi₁' : i₁ ∈ J := Finset.mem_coe.mp hi₁
    have hi₂' : i₂ ∈ J := Finset.mem_coe.mp hi₂
    simp only [f, dif_pos hi₁', dif_pos hi₂'] at heq
    exact (Sigma.mk.inj (c.injective heq)).1

/-- At most `∑ K ∈ Ks_sub, K.card / 2` stars of a copy `c` can use an internal edge of `Ks_sub`. -/
private lemma card_stars_using_Ks_le {N : ℕ} {G : SimpleGraph (Fin N)} {l : List ℕ}
    (c : (starForestL l).Copy G) (Ks_sub : Finset (Finset (Fin N))) :
    (Finset.univ.filter (fun i : Fin l.length =>
      ∃ K ∈ Ks_sub, ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)).card ≤
      ∑ K ∈ Ks_sub, K.card / 2 := by
  set J := Finset.univ.filter (fun i : Fin l.length =>
    ∃ K ∈ Ks_sub, ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)
  have hsub : J ⊆ Ks_sub.biUnion (fun K => Finset.univ.filter (fun i : Fin l.length =>
      ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨K, hK, j, h0, hj⟩
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h0, hj⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  refine Finset.sum_le_sum (fun K _ => ?_)
  set J_K := Finset.univ.filter (fun i : Fin l.length => ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)
  have h2 : 2 * J_K.card ≤ K.card := by
    let g : Fin l.length → Finset (Fin N) := fun i =>
      if hi : i ∈ J_K then {c ⟨i, 0⟩, c ⟨i, (Finset.mem_filter.mp hi).2.choose.succ⟩} else ∅
    have hdisj : (J_K : Set (Fin l.length)).PairwiseDisjoint g := by
      intro i₁ hi₁ i₂ hi₂ hne
      have hi₁' : i₁ ∈ J_K := Finset.mem_coe.mp hi₁
      have hi₂' : i₂ ∈ J_K := Finset.mem_coe.mp hi₂
      change Disjoint (g i₁) (g i₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [g, dif_pos hi₁', dif_pos hi₂', Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        exact hne (Sigma.mk.inj (c.injective h)).1
    have hcard_g : ∀ i ∈ J_K, (g i).card = 2 := fun i hi => by
      simp only [g, dif_pos hi]
      rw [Finset.card_pair]
      intro heq
      have h0 := eq_of_heq (Sigma.mk.inj (c.injective heq)).2
      exact Fin.succ_ne_zero _ h0.symm
    have hbiU : J_K.biUnion g ⊆ K := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      simp only [g, dif_pos hi, Finset.mem_insert, Finset.mem_singleton] at hxi
      have hsp := (Finset.mem_filter.mp hi).2.choose_spec
      rcases hxi with rfl | rfl
      · exact hsp.1
      · exact hsp.2
    have hle := Finset.card_le_card hbiU
    rw [Finset.card_biUnion hdisj] at hle
    have hsum : ∑ i ∈ J_K, (g i).card = 2 * J_K.card := by
      rw [Finset.sum_congr rfl hcard_g, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  omega

/-- No copy of `starForestL w.a` can live in `redKs1_fb G w.Ks₁ R₀` if `R₀` has vertex cover `S`
of size `≤ w.a'.length - 1`. -/
private lemma no_red_of_vc {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {R₀ : SimpleGraph (Fin ctx.N)} {S : Finset (Fin ctx.N)}
    (hS : S.card ≤ w.a'.length - 1)
    (hcov : ∀ u v, R₀.Adj u v → u ∈ S ∨ v ∈ S) :
    ¬ (starForestL w.a).IsContained (redKs1_fb ctx.G w.Ks₁ R₀) := by
  rintro ⟨cR⟩
  let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
    ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
  have hJK : J_K.card ≤ w.W₁ := card_stars_using_Ks_le cR w.Ks₁
  let J_R := Finset.univ \ J_K
  have hJR : w.a'.length ≤ J_R.card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K)
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have hlen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
    dsimp only [J_R]; omega
  have htouch : ∀ i ∈ J_R, ∃ j : Fin (w.a[i] + 1), cR ⟨i, j⟩ ∈ S := fun i hi => by
    have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
    let j0 : Fin w.a[i] := ⟨0, hpos⟩
    have hadj : (redKs1_fb ctx.G w.Ks₁ R₀).Adj (cR ⟨i, 0⟩) (cR ⟨i, j0.succ⟩) :=
      cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    rcases hadj with ⟨_, K, hK, h0, hj⟩ | hR₀
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, j0, h0, hj⟩) (Finset.mem_sdiff.mp hi).2
    · rcases hcov _ _ hR₀ with h1 | h2
      · exact ⟨0, h1⟩
      · exact ⟨j0.succ, h2⟩
  have hle := card_stars_hitting_set_le (ctx_N_pos w) cR J_R S htouch
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  omega

/-- Extract `J_good` (`≥ countGe w.b' h`) disjoint `h`-stars of `w.b` in `ctx.G \ R` with no vertex in
`ctx.X` and no internal edge of `Ks₂`. -/
private lemma extract_good_blue_h_stars {ctx : CaseIICtx} {h₀ h : ℕ}
    (w : TrappedWitness ctx h₀) {R : SimpleGraph (Fin ctx.N)}
    (cB : (starForestL w.b).Copy (ctx.G \ R)) :
    ∃ J : Finset (Fin w.b.length), countGe w.b' h ≤ J.card ∧
      (∀ i ∈ J, h ≤ w.b[i]) ∧
      (∀ i ∈ J, ∀ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∉ ctx.X) ∧
      (∀ i ∈ J, ∀ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, ∀ j : Fin w.b[i],
        ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)) := by
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_all := Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i])
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  let J_K := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_good := J_all \ (J_X ∪ J_K)
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le (ctx_N_pos w) cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJK : J_K.card ≤ w.W₂ := card_stars_using_Ks_le cB Ks₂
  have hcard : countGe w.b' h ≤ J_good.card := by
    have h1 := Finset.card_sdiff_add_card_inter J_all (J_X ∪ J_K)
    have h2 : (J_all ∩ (J_X ∪ J_K)).card ≤ (J_X ∪ J_K).card := Finset.card_le_card Finset.inter_subset_right
    have h3 := Finset.card_union_le J_X J_K
    have hJall : J_all.card = countGe w.b h := by rw [countGe_eq_card_fin]
    have hcb' : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
    dsimp only [J_good]; omega
  refine ⟨J_good, hcard, fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2,
    fun i hi j hj => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj⟩)),
    fun i hi K hK j hj => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, j, hj⟩))⟩

/-- Any set of vertex-disjoint `h`-stars all of whose edges lie in `H` has size `≤ tauAB H 0 (h - 1)`. -/
private lemma disjoint_h_stars_in_H_le_tau {N h : ℕ} (hN : 0 < N) (hh : 2 ≤ h)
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
    have hinj_l : Function.Injective (fun j : Fin b[i] => cB ⟨i, j.succ⟩) := fun j₁ j₂ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
    rw [Finset.card_image_of_injective _ hinj_l,
      Finset.card_univ, Fintype.card_fin, (deleteVertsEdges H U \ R₀).card_neighborFinset_eq_degree] at hc
    have hdegB := hB₀deg (cB ⟨i, 0⟩); have hbi := hge i hi; omega
  exact le_trans (card_stars_hitting_set_le hN cB J U hhit) (le_of_eq hUcard)

/-- Any edge of `ctx.G \ redKs1_fb ctx.G w.Ks₁ R₀` avoiding `ctx.X`, `Ks₂`, and `w.K_star` lies in `ctx.H`. -/
private lemma adj_H_of_blue_not_Kstar {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {R₀ : SimpleGraph (Fin ctx.N)} {u v : Fin ctx.N}
    (hB : (ctx.G \ redKs1_fb ctx.G w.Ks₁ R₀).Adj u v)
    (huX : u ∉ ctx.X) (hvX : v ∉ ctx.X)
    (hnoK2 : ∀ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, ¬ (u ∈ K ∧ v ∈ K))
    (hnoKstar : ¬ (u ∈ w.K_star ∧ v ∈ w.K_star)) :
    ctx.H.Adj u v := by
  refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks u v).mpr ⟨hB.1, fun K hK h => ?_⟩, huX, hvX⟩
  by_cases hKe : K = w.K_star
  · subst hKe; exact hnoKstar h
  · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hK⟩
    by_cases h1 : K ∈ w.Ks₁
    · exact hB.2 (Or.inl ⟨hB.1, K, h1, h.1, h.2⟩)
    · exact hnoK2 K (Finset.mem_sdiff.mpr ⟨hKer, h1⟩) h

/-- **Bound 1 (`fitBdry_U_bound`)**: when `2 * s + E_a ≤ w.K_star.card`,
`∀ h ∈ Icc 2 ctx.D, countGe w.b' h ≤ (2 * c - E_a) + tauAB ctx.H 0 (h - 1)`. -/
theorem fitBdry_U_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    {h : ℕ} (hh2 : 2 ≤ h) :
    countGe w.b' h ≤ (2 * (w.w_star + 1 - w.a'.length) - excessSum w.a') + tauAB ctx.H 0 (h - 1) := by
  set s := w.a'.length
  set E_a := excessSum w.a'
  set k_U := 2 * (w.w_star + 1 - s) - E_a
  have hKcard := w.hK_card
  have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
  have hk_le : k_U ≤ w.K_star.card := by dsimp only [k_U, s, E_a] at *; omega
  obtain ⟨U, hUK, hUcard⟩ := Finset.exists_subset_card_eq hk_le
  let R₀ : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ u ∈ w.K_star \ U ∧ v ∈ w.K_star \ U
    symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  let R := redKs1_fb ctx.G w.Ks₁ R₀
  have hR_le : R ≤ ctx.G := fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  have hnoR : ¬ (starForestL w.a).IsContained R := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    have hJK : J_K.card ≤ w.W₁ := card_stars_using_Ks_le cR w.Ks₁
    let J_R := Finset.univ \ J_K
    have hJR_card : s ≤ J_R.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hlen : s = w.a.length - w.W₁ := List.length_drop ..
      dsimp only [J_R]; omega
    let V_i : Fin w.a.length → Finset (Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin (w.a[i] + 1))).image (fun j => cR ⟨i, j⟩)
    have hV_sub : J_R.biUnion V_i ⊆ w.K_star \ U := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨j, _, rfl⟩
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      by_cases hj0 : j.val = 0
      · have hj_eq : j = 0 := Fin.ext hj0; rw [hj_eq]
        let l0 : Fin w.a[i] := ⟨0, hpos⟩
        have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
          cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases hadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, h0, _⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact h0
      · let l : Fin w.a[i] := ⟨j.val - 1, by omega⟩
        have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
        rw [hj_eq]
        have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) :=
          cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases hadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, _, hl⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact hl
    have hV_disj : (J_R : Set (Fin w.a.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cR.injective heq)).1.symm
    have hV_card : ∀ i ∈ J_R, (V_i i).card = w.a[i] + 1 := fun i _ => by
      dsimp only [V_i]
      have hinj_j : Function.Injective (fun j : Fin (w.a[i] + 1) => cR ⟨i, j⟩) := fun j₁ j₂ heq =>
        eq_of_heq (Sigma.mk.inj (cR.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
    have hsum_le : ∑ i ∈ J_R, (w.a[i] + 1) ≤ (w.K_star \ U).card := by
      have hc := Finset.card_le_card hV_sub
      rw [Finset.card_biUnion hV_disj, Finset.sum_congr rfl hV_card] at hc; exact hc
    have hsum_ge : 2 * s + E_a ≤ ∑ i ∈ J_R, (w.a[i] + 1) := by
      have ha'_sum : 2 * s + E_a = w.a'.sum + w.a'.length := by
        have hlen : w.a'.sum = w.a'.length + excessSum w.a' := by
          unfold excessSum
          have h1 : w.a'.sum = ∑ r : Fin w.a'.length, w.a'[r] := by
            conv_lhs => rw [← List.ofFn_getElem (xs := w.a')]
            rw [List.sum_ofFn]; rfl
          rw [h1]
          have h2 : ∑ r : Fin w.a'.length, w.a'[r] = ∑ r : Fin w.a'.length, (1 + (w.a'[r] - 1)) :=
            Finset.sum_congr rfl (fun r _ => by have h1' : 1 ≤ w.a'[r] := w.ha'.2.1 _ (List.getElem_mem r.isLt); omega)
          rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        dsimp only [s, E_a]; omega
      rw [ha'_sum]
      obtain ⟨J_sub, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hJR_card
      have hsub_le : ∑ i ∈ J_sub, (w.a[i] + 1) ≤ ∑ i ∈ J_R, (w.a[i] + 1) :=
        Finset.sum_le_sum_of_subset hJ_sub
      have hge_drop : w.a'.sum ≤ ∑ i ∈ J_sub, w.a[i] := by
        let e : Fin s ↪o Fin w.a.length := J_sub.orderEmbOfFin hJ_card
        have he_le : ∀ r : Fin s, (e r).val ≤ w.W₁ + r.val := by
          intro r
          have hstep : ∀ d : ℕ, ∀ (q : Fin s), r.val + d = q.val → (e r).val + d ≤ (e q).val := by
            intro d; induction d with
            | zero => intro q hq; have : r = q := Fin.ext (by omega); subst this; simp
            | succ d ih =>
              intro q hq
              let q' : Fin s := ⟨r.val + d, by omega⟩
              have h1 := ih q' rfl
              have hlt : (e q').val < (e q).val := e.strictMono (show q' < q by simp [Fin.lt_def, q']; omega)
              omega
          let last : Fin s := ⟨s - 1, by omega⟩
          have h1 := hstep (s - 1 - r.val) last (by dsimp [last]; omega)
          have h2 : (e last).val < w.a.length := (e last).isLt
          have hlen_s : s = w.a.length - w.W₁ := List.length_drop ..
          omega
        have hsum_e : ∑ i ∈ J_sub, w.a[i] = ∑ r : Fin s, w.a[e r] :=
          (Finset.sum_bij (fun (r : Fin s) _ => e r)
            (fun r _ => Finset.orderEmbOfFin_mem J_sub hJ_card r)
            (fun _ _ _ _ h => e.injective h)
            (fun i hi => by
              have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
              rcases hmem with ⟨r, rfl⟩; exact ⟨r, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        have hsum_a' : w.a'.sum = ∑ r : Fin s, w.a'[r.val]'r.isLt := by
          conv_lhs => rw [← List.ofFn_getElem (xs := w.a')]
          rw [List.sum_ofFn]
        rw [hsum_e, hsum_a']
        refine Finset.sum_le_sum (fun r _ => ?_)
        have hlen_s : s = w.a.length - w.W₁ := List.length_drop ..
        have hlt_a : w.W₁ + r.val < w.a.length := by omega
        have ha'_get : w.a'[r.val]'r.isLt = w.a[w.W₁ + r.val]'hlt_a := List.getElem_drop
        rw [ha'_get]
        exact isValidSeq_antitone w.ha (show (e r : Fin w.a.length) ≤ ⟨w.W₁ + r.val, hlt_a⟩ from he_le r)
      have hsplit : ∑ i ∈ J_sub, (w.a[i] + 1) = (∑ i ∈ J_sub, w.a[i]) + J_sub.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    have hsdiff_card := Finset.card_sdiff_add_card_eq_card hUK
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  obtain ⟨J_good, hJg_card, hJg_ge, hJg_noX, hJg_noK2⟩ := extract_good_blue_h_stars w cB
  let J_U := J_good.filter (fun i => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ U)
  let J_H := J_good \ J_U
  have hJU : J_U.card ≤ U.card :=
    card_stars_hitting_set_le (ctx_N_pos w) cB J_U U (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJH : J_H.card ≤ tauAB ctx.H 0 (h - 1) := by
    refine disjoint_h_stars_in_H_le_tau (ctx_N_pos w) hh2 cB J_H
      (fun i hi => hJg_ge i (Finset.mem_sdiff.mp hi).1) (fun i hi j => ?_)
    have hig := (Finset.mem_sdiff.mp hi).1
    have hnotU : ∀ t : Fin (w.b[i] + 1), cB ⟨i, t⟩ ∉ U := fun t ht =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hig, t, ht⟩)
    have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    refine adj_H_of_blue_not_Kstar w hBadj (hJg_noX i hig 0) (hJg_noX i hig j.succ)
      (fun K hK => hJg_noK2 i hig K hK j) (fun ⟨h0, hj⟩ => ?_)
    exact hBadj.2 (Or.inr ⟨hBadj.1, Finset.mem_sdiff.mpr ⟨h0, hnotU 0⟩, Finset.mem_sdiff.mpr ⟨hj, hnotU j.succ⟩⟩)
  have hsp : J_H.card + J_U.card = J_good.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J_good)
  omega

private lemma disjoint_of_pairwise_mem {α : Type*} {l : List (Finset α)} (hp : l.Pairwise Disjoint)
    {A B : Finset α} (hA : A ∈ l) (hB : B ∈ l) (hne : A ≠ B) : Disjoint A B := by
  induction l with
  | nil => simp at hA
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hp with ⟨hx, hxs⟩
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · exact absurd rfl hne
    · exact hx B hB'
    · exact (hx A hA').symm
    · exact ih hxs hA' hB'

/-- **Bound 2 (`fitBdry_S_bdry_bound`)**: when `s ≤ w*` and `w.b_star ≤ s - 1`,
`∀ h ∈ Icc 2 ctx.D, countGe w.b' h ≤ (w* - c) / (h + 1) + (w* + c + 1) / (h + 1) + tauAB ctx.H 0 (h - 1)`. -/
theorem fitBdry_S_bdry_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs_le : w.a'.length ≤ w.w_star) (hb_le : w.b_star ≤ w.a'.length - 1)
    {h : ℕ} (hh2 : 2 ≤ h) :
    let c := w.w_star + 1 - w.a'.length
    countGe w.b' h ≤ (w.w_star - c) / (h + 1) + (w.w_star + c + 1) / (h + 1) + tauAB ctx.H 0 (h - 1) := by
  intro c
  set s := w.a'.length
  let V_bdry := w.K_star.filter (fun v => 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree v)
  have hVb_card : V_bdry.card ≤ s - 1 := by
    have hsum : V_bdry.card ≤ ∑ v ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree v := by
      calc V_bdry.card = ∑ _ ∈ V_bdry, 1 := by simp
        _ ≤ ∑ v ∈ V_bdry, (delIntEdgesList ctx.G ctx.Ks).degree v :=
            Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
        _ ≤ ∑ v ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree v :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    exact le_trans hsum (le_trans w.hbstar_deg hb_le)
  have hKcard := w.hK_card
  have hdiff_ge : (s - 1) - V_bdry.card ≤ (w.K_star \ V_bdry).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun v => 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree v) w.K_star)
    dsimp only [V_bdry] at hVb_card ⊢; omega
  obtain ⟨S_ext, hSext_sub, hSext_card⟩ := Finset.exists_subset_card_eq hdiff_ge
  let S := V_bdry ∪ S_ext
  have hS_sub : S ⊆ w.K_star := Finset.union_subset (Finset.filter_subset ..) (Finset.Subset.trans hSext_sub Finset.sdiff_subset)
  have hS_disj : Disjoint V_bdry S_ext := Finset.disjoint_of_subset_right hSext_sub disjoint_sdiff_self_right
  have hS_card : S.card = s - 1 := by rw [Finset.card_union_of_disjoint hS_disj, hSext_card]; omega
  let I := w.K_star \ S
  have hI_card : I.card = w.w_star + c + 1 := by
    have := Finset.card_sdiff_add_card_eq_card hS_sub
    have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
    dsimp only [c, I]; omega
  have hS_card' : S.card = w.w_star - c := by
    have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
    dsimp only [c]; omega
  let R₀ : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  let R := redKs1_fb ctx.G w.Ks₁ R₀
  have hR_le : R ≤ ctx.G := fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  have hnoR : ¬ (starForestL w.a).IsContained R :=
    no_red_of_vc w (le_of_eq hS_card) (fun _ _ ⟨_, h⟩ => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right] <;> exact h1)
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  obtain ⟨J_good, hJg_card, hJg_ge, hJg_noX, hJg_noK2⟩ := extract_good_blue_h_stars w cB
  have hno_bdry : ∀ u v, (ctx.G \ R).Adj u v → u ∈ w.K_star → v ∉ w.K_star → False := fun u v hB hu hv => by
    have hadj_del : (delIntEdgesList ctx.G ctx.Ks).Adj u v := by
      rw [delIntEdgesList_adj_iff]; refine ⟨hB.1, fun K hK ⟨huK, hvK⟩ => ?_⟩
      by_cases hKe : K = w.K_star
      · subst hKe; exact hv hvK
      · exact Finset.disjoint_left.mp (disjoint_of_pairwise_mem ctx.hdisj hK w.hK hKe) huK hu
    have hdeg_pos : 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree u := by
      rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset ..).mpr hadj_del⟩
    have huS : u ∈ S := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hdeg_pos⟩)
    have hvS : v ∉ S := fun h => hv (hS_sub h)
    exact hB.2 (Or.inr ⟨hB.1, Or.inl ⟨huS, hvS⟩⟩)
  let J_S := J_good.filter (fun i => cB ⟨i, 0⟩ ∈ S)
  let J_I := J_good.filter (fun i => cB ⟨i, 0⟩ ∈ I)
  let J_H := J_good.filter (fun i => cB ⟨i, 0⟩ ∉ w.K_star)
  have hcov : J_good ⊆ J_S ∪ (J_I ∪ J_H) := fun i hi => by
    by_cases hK : cB ⟨i, 0⟩ ∈ w.K_star
    · by_cases hS : cB ⟨i, 0⟩ ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hS⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨hK, hS⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hK⟩))
  have hpack : ∀ (T_set : Finset (Fin ctx.N)) (J_T : Finset (Fin w.b.length)),
      (∀ i ∈ J_T, h ≤ w.b[i]) → (∀ i ∈ J_T, ∀ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ T_set) →
      J_T.card ≤ T_set.card / (h + 1) := fun T_set J_T hge hin => by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos h)]
    let V_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun j => cB ⟨i, j⟩)
    have hdisj : (J_T : Set (Fin w.b.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cB.injective heq)).1.symm
    have hsub : J_T.biUnion V_i ⊆ T_set := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨j, _, rfl⟩; exact hin i hi j
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hc
    have hle : J_T.card * (h + 1) ≤ ∑ i ∈ J_T, (V_i i).card := by
      calc J_T.card * (h + 1) = ∑ _ ∈ J_T, (h + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ J_T, (V_i i).card := Finset.sum_le_sum (fun i hi => by
            dsimp only [V_i]
            have hinj_j : Function.Injective (fun j : Fin (w.b[i] + 1) => cB ⟨i, j⟩) := fun j₁ j₂ heq =>
              eq_of_heq (Sigma.mk.inj (cB.injective heq)).2
            rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
            have := hge i hi; omega)
    rw [Nat.succ_eq_add_one]; omega
  have hJS_le : J_S.card ≤ S.card / (h + 1) := hpack S J_S (fun i hi => hJg_ge i (Finset.mem_filter.mp hi).1) (fun i hi j => by
    have h0 : cB ⟨i, 0⟩ ∈ S := (Finset.mem_filter.mp hi).2
    by_cases hj0 : j.val = 0
    · rw [show j = 0 from Fin.ext hj0]; exact h0
    · let l : Fin w.b[i] := ⟨j.val - 1, by omega⟩
      rw [show j = l.succ from Fin.ext (by dsimp [l]; omega)]
      have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      by_contra hnot; exact hB.2 (Or.inr ⟨hB.1, Or.inl ⟨h0, hnot⟩⟩))
  have hJI_le : J_I.card ≤ I.card / (h + 1) := hpack I J_I (fun i hi => hJg_ge i (Finset.mem_filter.mp hi).1) (fun i hi j => by
    have h0 : cB ⟨i, 0⟩ ∈ I := (Finset.mem_filter.mp hi).2
    by_cases hj0 : j.val = 0
    · rw [show j = 0 from Fin.ext hj0]; exact h0
    · let l : Fin w.b[i] := ⟨j.val - 1, by omega⟩
      rw [show j = l.succ from Fin.ext (by dsimp [l]; omega)]
      have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have h0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_sdiff.mp h0).1
      have h0notS : cB ⟨i, 0⟩ ∉ S := (Finset.mem_sdiff.mp h0).2
      have hlK : cB ⟨i, l.succ⟩ ∈ w.K_star := by by_contra hnot; exact hno_bdry _ _ hB h0K hnot
      have hlnotS : cB ⟨i, l.succ⟩ ∉ S := fun hlS => hB.2 (Or.inr ⟨hB.1, Or.inr ⟨hlS, h0notS⟩⟩)
      exact Finset.mem_sdiff.mpr ⟨hlK, hlnotS⟩)
  have hJH_le : J_H.card ≤ tauAB ctx.H 0 (h - 1) := by
    refine disjoint_h_stars_in_H_le_tau (ctx_N_pos w) hh2 cB J_H
      (fun i hi => hJg_ge i (Finset.mem_filter.mp hi).1) (fun i hi j => ?_)
    have hig := (Finset.mem_filter.mp hi).1
    have h0notK : cB ⟨i, 0⟩ ∉ w.K_star := (Finset.mem_filter.mp hi).2
    have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    exact adj_H_of_blue_not_Kstar w hB (hJg_noX i hig 0) (hJg_noX i hig j.succ)
      (fun K hK => hJg_noK2 i hig K hK j) (fun ⟨h0, _⟩ => h0notK h0)
  have hc1 := Finset.card_le_card hcov
  have hc2 := Finset.card_union_le J_S (J_I ∪ J_H)
  have hc3 := Finset.card_union_le J_I J_H
  rw [hS_card'] at hJS_le; rw [hI_card] at hJI_le
  omega

/-- Local-optimality helper for a max-cut `A ⊆ K` of `G`: every `v ∈ A` has
`2 * |N(v) ∩ A| ≤ |N(v) ∩ K|`. -/
private lemma maxcut_deg_same_le {N : ℕ} (G : SimpleGraph (Fin N)) (K A : Finset (Fin N))
    (hA_sub : A ⊆ K)
    (hA_max : ∀ B ⊆ K, (∑ u ∈ B, ((K \ B).filter (fun v => G.Adj u v)).card) ≤
      ∑ u ∈ A, ((K \ A).filter (fun v => G.Adj u v)).card)
    {v : Fin N} (hv : v ∈ A) :
    2 * (A.filter (fun u => G.Adj v u)).card ≤ (K.filter (fun u => G.Adj v u)).card := by
  let A' := A.erase v
  have hA'_sub : A' ⊆ K := Finset.Subset.trans (Finset.erase_subset ..) hA_sub
  have hle := hA_max A' hA'_sub
  have hvK : v ∈ K := hA_sub hv
  have hsdiff_A' : K \ A' = insert v (K \ A) := by
    ext x; simp only [A', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxK, hnot⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨hxK, fun hxA => hnot ⟨hxv, hxA⟩⟩
    · rintro (rfl | ⟨hxK, hxA⟩)
      · exact ⟨hvK, fun h => h.1 rfl⟩
      · exact ⟨hxK, fun h => hxA h.2⟩
  have hv_not : v ∉ K \ A := fun h => (Finset.mem_sdiff.mp h).2 hv
  have hscore_A : ∑ u ∈ A, ((K \ A).filter (fun x => G.Adj u x)).card =
      ((K \ A).filter (fun u => G.Adj v u)).card +
      ∑ u ∈ A', ((K \ A).filter (fun x => G.Adj u x)).card :=
    (Finset.add_sum_erase _ _ hv).symm
  have hscore_A' : ∑ u ∈ A', ((K \ A').filter (fun x => G.Adj u x)).card =
      (A.filter (fun u => G.Adj v u)).card +
      ∑ u ∈ A', ((K \ A).filter (fun x => G.Adj u x)).card := by
    rw [hsdiff_A']
    have hstep : ∀ u ∈ A', ((insert v (K \ A)).filter (fun x => G.Adj u x)).card =
        (if G.Adj u v then 1 else 0) + ((K \ A).filter (fun x => G.Adj u x)).card := by
      intro u _
      rw [Finset.filter_insert]
      split_ifs with hadj
      · rw [Finset.card_insert_of_notMem (fun hm => hv_not (Finset.mem_filter.mp hm).1)]; omega
      · omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext u; simp only [A', Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, huA⟩, hadj⟩; exact ⟨huA, hadj.symm⟩
    · rintro ⟨huA, hadj⟩; exact ⟨⟨fun h => G.loopless.irrefl v (h ▸ hadj), huA⟩, hadj.symm⟩
  have hpart : (K.filter (fun u => G.Adj v u)).card =
      (A.filter (fun u => G.Adj v u)).card + ((K \ A).filter (fun u => G.Adj v u)).card := by
    have hu : A ∪ (K \ A) = K := Finset.union_sdiff_of_subset hA_sub
    have hd : Disjoint (A.filter (fun u => G.Adj v u)) ((K \ A).filter (fun u => G.Adj v u)) :=
      Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)
    conv_lhs => rw [← hu]
    rw [Finset.filter_union, Finset.card_union_of_disjoint hd]
  omega

/-- **Bound 3 (`fitBdry_maxcut_bound`)**: for any `h ∈ Icc 2 ctx.D` with `ctx.D + w.b_star < 2 * h`,
`countGe w.b' h ≤ (w.w_star + 1 - w.a'.length) + tauAB ctx.H 0 (h - 1)`. -/
theorem fitBdry_maxcut_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs_le : w.a'.length ≤ w.w_star) {h : ℕ} (hh2 : 2 ≤ h) (h2h : ctx.D + w.b_star < 2 * h) :
    countGe w.b' h ≤ (w.w_star + 1 - w.a'.length) + tauAB ctx.H 0 (h - 1) := by
  set s := w.a'.length
  set c := w.w_star + 1 - s
  let cutScore : Finset (Fin ctx.N) → ℕ := fun A =>
    ∑ u ∈ A, ((w.K_star \ A).filter (fun v => ctx.G.Adj u v)).card
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := Finset.exists_max_image (w.K_star.powerset) cutScore
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hA₀_sub : A₀ ⊆ w.K_star := Finset.mem_powerset.mp hA₀_mem
  have hcut_symm : ∀ A ⊆ w.K_star, cutScore (w.K_star \ A) = cutScore A := fun A hA => by
    have hsdiff : w.K_star \ (w.K_star \ A) = A := Finset.sdiff_sdiff_eq_self hA
    dsimp only [cutScore]; rw [hsdiff]
    calc ∑ u ∈ w.K_star \ A, (A.filter (fun v => ctx.G.Adj u v)).card
        = ∑ u ∈ w.K_star \ A, ∑ v ∈ A, if ctx.G.Adj u v then 1 else 0 :=
          Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_boole, Nat.cast_id])
      _ = ∑ v ∈ A, ∑ u ∈ w.K_star \ A, if ctx.G.Adj v u then 1 else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => by
            by_cases h : ctx.G.Adj u v
            · simp [h, h.symm]
            · have h' : ¬ ctx.G.Adj v u := fun h2 => h h2.symm
              simp [h, h']))
      _ = ∑ v ∈ A, ((w.K_star \ A).filter (fun u => ctx.G.Adj v u)).card :=
          Finset.sum_congr rfl (fun v _ => by rw [Finset.sum_boole, Nat.cast_id])
  let A := if A₀.card ≤ w.w_star then A₀ else w.K_star \ A₀
  have hA_sub : A ⊆ w.K_star := by
    dsimp only [A]; split_ifs
    · exact hA₀_sub
    · exact Finset.sdiff_subset
  have hA_card : A.card ≤ w.w_star := by
    have hKcard := w.hK_card
    have hs := Finset.card_sdiff_add_card_eq_card hA₀_sub
    dsimp only [A]; split_ifs with hle <;> omega
  have hA_max : ∀ B ⊆ w.K_star, cutScore B ≤ cutScore A := fun B hB => by
    have hle := hA₀_max B (Finset.mem_powerset.mpr hB)
    dsimp only [A]; split_ifs
    · exact hle
    · rw [hcut_symm A₀ hA₀_sub]; exact hle
  have hdeg_same : ∀ v ∈ w.K_star,
      2 * ((if v ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj v u)).card ≤
      (w.K_star.filter (fun u => ctx.G.Adj v u)).card := fun v hv => by
    by_cases hvA : v ∈ A
    · simp only [hvA, ↓reduceIte]
      exact maxcut_deg_same_le ctx.G w.K_star A hA_sub hA_max hvA
    · simp only [hvA, ↓reduceIte]
      exact maxcut_deg_same_le ctx.G w.K_star (w.K_star \ A) Finset.sdiff_subset
        (fun B hB => by
          change cutScore B ≤ cutScore (w.K_star \ A)
          rw [hcut_symm A hA_sub]; exact hA_max B hB)
        (Finset.mem_sdiff.mpr ⟨hv, hvA⟩)
  obtain ⟨S, hSA, hS_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left A.card (s - 1))
  let T₀ := A \ S
  have hT₀_card : T₀.card ≤ c := by
    have := Finset.card_sdiff_add_card_eq_card hSA
    have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
    dsimp only [c, T₀]; omega
  let R₀ : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((u ∈ S ∧ v ∈ w.K_star \ A) ∨ (v ∈ S ∧ u ∈ w.K_star \ A))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  let R := redKs1_fb ctx.G w.Ks₁ R₀
  have hR_le : R ≤ ctx.G := fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  have hnoR : ¬ (starForestL w.a).IsContained R :=
    no_red_of_vc w (le_trans (le_of_eq hS_card) (Nat.min_le_right ..))
      (fun _ _ ⟨_, h⟩ => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right] <;> exact h1)
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  obtain ⟨J_good, hJg_card, hJg_ge, hJg_noX, hJg_noK2⟩ := extract_good_blue_h_stars (h := h) w cB
  let J_T := J_good.filter (fun i => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ T₀)
  let J_H := J_good \ J_T
  have hJT : J_T.card ≤ T₀.card :=
    card_stars_hitting_set_le (ctx_N_pos w) cB J_T T₀ (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJH_out : ∀ i ∈ J_H, cB ⟨i, 0⟩ ∉ w.K_star := by
    intro i hi h0K
    have hig := (Finset.mem_sdiff.mp hi).1
    have hnotT : ∀ t : Fin (w.b[i] + 1), cB ⟨i, t⟩ ∉ T₀ := fun t ht =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hig, t, ht⟩)
    let x := cB ⟨i, 0⟩
    let L := (Finset.univ : Finset (Fin w.b[i])).image (fun j : Fin w.b[i] => cB ⟨i, j.succ⟩)
    have hL_card : h ≤ L.card := by
      dsimp only [L]
      have hinj_l : Function.Injective (fun j : Fin w.b[i] => cB ⟨i, j.succ⟩) := fun j₁ j₂ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj_l, Finset.card_univ, Fintype.card_fin]
      exact hJg_ge i hig
    have hL_sub : L ⊆ ((if x ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj x u)) ∪
        (delIntEdgesList ctx.G ctx.Ks).neighborFinset x := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hBadj : (ctx.G \ R).Adj x (cB ⟨i, j.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      by_cases hyK : cB ⟨i, j.succ⟩ ∈ w.K_star
      · apply Finset.mem_union_left
        rw [Finset.mem_filter]
        refine ⟨?_, hBadj.1⟩
        by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]
          have hxS : x ∈ S := by by_contra hnot; exact hnotT 0 (Finset.mem_sdiff.mpr ⟨hxA, hnot⟩)
          by_contra hyA
          exact hBadj.2 (Or.inr ⟨hBadj.1, Or.inl ⟨hxS, Finset.mem_sdiff.mpr ⟨hyK, hyA⟩⟩⟩)
        · simp only [hxA, ↓reduceIte]
          have hxB : x ∈ w.K_star \ A := Finset.mem_sdiff.mpr ⟨h0K, hxA⟩
          refine Finset.mem_sdiff.mpr ⟨hyK, fun hyA => ?_⟩
          have hyS : cB ⟨i, j.succ⟩ ∈ S := by by_contra hnot; exact hnotT j.succ (Finset.mem_sdiff.mpr ⟨hyA, hnot⟩)
          exact hBadj.2 (Or.inr ⟨hBadj.1, Or.inr ⟨hyS, hxB⟩⟩)
      · apply Finset.mem_union_right
        rw [mem_neighborFinset, delIntEdgesList_adj_iff]
        refine ⟨hBadj.1, fun K hK hpair => ?_⟩
        by_cases hKe : K = w.K_star
        · subst hKe; exact hyK hpair.2
        · exact Finset.disjoint_left.mp (disjoint_of_pairwise_mem ctx.hdisj hK w.hK hKe) hpair.1 h0K
    have hL_le := le_trans (Finset.card_le_card hL_sub) (Finset.card_union_le ..)
    rw [(delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree] at hL_le
    have hdin_add : (w.K_star.filter (fun u => ctx.G.Adj x u)).card +
        (delIntEdgesList ctx.G ctx.Ks).degree x ≤ ctx.D := by
      rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
      have hdisj : Disjoint (w.K_star.filter (fun u => ctx.G.Adj x u))
          ((delIntEdgesList ctx.G ctx.Ks).neighborFinset x) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hy2
        exact hy2.2 w.K_star w.hK ⟨h0K, (Finset.mem_filter.mp hy1).1⟩
      have hsubG : (w.K_star.filter (fun u => ctx.G.Adj x u)) ∪
          (delIntEdgesList ctx.G ctx.Ks).neighborFinset x ⊆ ctx.G.neighborFinset x := by
        intro y hy; rw [mem_neighborFinset]
        rcases Finset.mem_union.mp hy with h1 | h2
        · exact (Finset.mem_filter.mp h1).2
        · exact ((delIntEdgesList_adj_iff ..).mp ((mem_neighborFinset ..).mp h2)).1
      have hc := Finset.card_le_card hsubG
      rw [Finset.card_union_of_disjoint hdisj, ctx.G.card_neighborFinset_eq_degree] at hc
      exact le_trans hc (ctx.hdegG x)
    have hdb_le : (delIntEdgesList ctx.G ctx.Ks).degree x ≤ w.b_star :=
      le_trans (Finset.single_le_sum (f := fun v => (delIntEdgesList ctx.G ctx.Ks).degree v)
        (fun _ _ => Nat.zero_le _) h0K) w.hbstar_deg
    have hlt := fitBdry_maxcut_deg_bound (hdeg_same x h0K) hdin_add hdb_le h2h
    omega
  have hJH : J_H.card ≤ tauAB ctx.H 0 (h - 1) := by
    refine disjoint_h_stars_in_H_le_tau (ctx_N_pos w) hh2 cB J_H
      (fun i hi => hJg_ge i (Finset.mem_sdiff.mp hi).1) (fun i hi j => ?_)
    have hig := (Finset.mem_sdiff.mp hi).1
    have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    exact adj_H_of_blue_not_Kstar w hBadj (hJg_noX i hig 0) (hJg_noX i hig j.succ)
      (fun K hK => hJg_noK2 i hig K hK j) (fun ⟨h0, _⟩ => hJH_out i hi h0)
  have hsp : J_H.card + J_T.card = J_good.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J_good)
  omega

end Erdos561
