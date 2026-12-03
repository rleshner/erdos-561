module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtSub1Close
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtSub1Full

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

structure Sub1Ctx where
  ctx : CaseIICtx
  htop : CaseIITopData ctx
  h₀ : ℕ
  w : TrappedWitness ctx h₀
  hu1 : w.u = 1
  hnotZO₀ : ¬ IsZOCovered ctx h₀
  hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card
  hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b'
  ht_gt : w.w_star + 1 ≤ w.b'.length
  hb4 : 4 ≤ w.b_star
  hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1
  hy_le_q : ∀ V ∈ Finset.Icc 2 ctx.D, countGe w.b' V ≤ gap2Q w.w_star w.b_star V

lemma Sub1Ctx.hB2 (S : Sub1Ctx) : 2 ≤ S.ctx.Bonus :=
  fitBdry_two_le_Bonus_of_bstar_pos S.ctx S.htop S.w (by have := S.hb4; omega)

lemma Sub1Ctx.h3b (S : Sub1Ctx) : 3 * S.w.b_star ≤ 2 * S.w.w_star - 1 := by
  have h1 := S.htop.hbdry3 S.w.K_star S.w.hK
  have h2 := (S.ctx.hcomp S.w.K_star S.w.hK).hge
  have h3 := S.w.hK_card
  dsimp only [TrappedWitness.b_star, TrappedWitness.w_star] at h1 ⊢; omega

lemma Sub1Ctx.hsEa (S : Sub1Ctx) : S.w.a'.length + excessSum S.w.a' ≤ S.w.w_star := by
  have := fitBdry_Ea_lt_c S.w S.hu1 S.hfitA S.hnotZO₀
  have := S.w.hK_card; have := S.hfitA; omega

lemma Sub1Ctx.hy_q (S : Sub1Ctx) {V : ℕ} (hV2 : 2 ≤ V) (hVD : V ≤ S.ctx.D) :
    (V + 1) * countGe S.w.b' V ≤ 2 * S.w.w_star + 1 + S.w.b_star := by
  have h1 := S.hy_le_q V (Finset.mem_Icc.mpr ⟨hV2, hVD⟩)
  have h2 := Nat.mul_div_le (2 * S.w.w_star + 1 + S.w.b_star) (V + 1)
  dsimp only [gap2Q] at h1
  exact le_trans (Nat.mul_le_mul_left (V + 1) h1) h2

lemma Sub1Ctx.sum_a'_Icc (S : Sub1Ctx) :
    ∑ k ∈ Finset.Icc 1 S.ctx.D, countGe S.w.a' k = S.w.a'.length + excessSum S.w.a' := by
  have hD5 := S.ctx.hD5
  have ha'_le : ∀ z ∈ S.w.a', z ≤ S.ctx.D := fun z hz =>
    (caseII_seq_le_D S.ctx S.w.hmem).1 z (List.mem_of_mem_drop hz)
  rw [sum_Icc_countGe_eq_sum S.w.ha' (by omega) ha'_le, list_sum_eq_len_add_excessSum S.w.ha']

lemma Sub1Ctx.hx2_le_s (S : Sub1Ctx) : countGe S.w.a' 2 ≤ S.w.a'.length := by
  rw [← countGe_one_eq_length S.w.ha']; exact countGe_antitone_nat S.w.a' (by decide)

lemma Sub1Ctx.hsx2x3 (S : Sub1Ctx) :
    S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 ≤ S.w.w_star := by
  have hD5 := S.ctx.hD5
  have hSa := S.sum_a'_Icc
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 S.ctx.D := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun k => countGe S.w.a' k)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    countGe_one_eq_length S.w.ha'] at hle
  have := S.hsEa; omega

lemma Sub1Ctx.viol_classify (S : Sub1Ctx) {h : ℕ}
    (hh : h ∈ Finset.Icc 4 S.ctx.D) (hnotZO : ¬ IsZOCovered S.ctx h)
    (hviol : ¬ (layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1))) :
    (h = 4 ∧ layerW S.ctx.F 4 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 2 + countGe S.w.b' 3 - 1) ∧
      layerW S.ctx.F 4 ≤ S.ctx.Δ + tauAB S.ctx.H 1 2) ∨
    (h = 5 ∧ layerW S.ctx.F 5 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 2 + countGe S.w.b' 4 - 1) ∧
      layerW S.ctx.F 5 ≤ S.ctx.Δ + tauAB S.ctx.H 1 3) ∨
    (layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' (h - 1) + countGe S.w.b' 2 - 1) ∧
      S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2) := by
  have hD5 := S.ctx.hD5
  have hh4 := (Finset.mem_Icc.mp hh).1
  have hhD := (Finset.mem_Icc.mp hh).2
  have hh2 : h ∈ Finset.Icc 2 S.ctx.D := Finset.mem_Icc.mpr ⟨by omega, hhD⟩
  obtain ⟨U, V, hU1, hV2, hUV, hle⟩ := fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB hh2 hnotZO
  have hf_pos : S.ctx.Δ < layerW S.ctx.F h := by
    by_contra hle0; exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
  have hU2 : 2 ≤ U := by
    by_contra hlt; have hUeq : U = 1 := by omega
    have hVeq : V = h := by omega
    rw [hUeq, hVeq, countGe_one_eq_length S.w.ha'] at hle; exact hviol hle
  have h3b := S.h3b
  have hy2 := S.hy_q (by decide : 2 ≤ 2) (by omega)
  have hy3 := S.hy_q (by decide : 2 ≤ 3) (by omega)
  have hy4 := S.hy_q (by decide : 2 ≤ 4) (by omega)
  have hy5 := S.hy_q (by decide : 2 ≤ 5) (by omega)
  have hsEa := S.hsEa
  have hx2_s := S.hx2_le_s
  have hsx23 := S.hsx2x3
  have hx32 : countGe S.w.a' 3 ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by decide)
  have hxU_pos : 1 ≤ countGe S.w.a' U := by
    have hyV_le : countGe S.w.b' V ≤ countGe S.w.b' 2 := countGe_antitone_nat S.w.b' hV2
    omega
  by_cases hUeq2 : U = 2
  · have hVeq : V = h - 1 := by omega
    have hV_le4 : V ≤ 4 := by
      by_contra hV5
      have hyV_le5 : countGe S.w.b' V ≤ countGe S.w.b' 5 := countGe_antitone_nat S.w.b' (by omega)
      have hx2_le : 2 * countGe S.w.a' 2 ≤ S.w.w_star := by omega
      rw [hUeq2] at hle; omega
    have htau := fitBdry_tau_uv_dominates_ge5 S.htop S.w hsEa hU2 hV2 (by omega) hxU_pos
    by_cases hh4' : h = 4
    · subst hh4'; have hV3 : V = 3 := by omega
      subst hUeq2 hV3
      change countGe S.w.a' 2 + countGe S.w.b' 3 - 1 - S.w.w_star ≤ tauAB S.ctx.H 1 2 at htau
      exact Or.inl ⟨rfl, hle, by omega⟩
    · have hh5' : h = 5 := by omega
      subst hh5'; have hV4 : V = 4 := by omega
      subst hUeq2 hV4
      change countGe S.w.a' 2 + countGe S.w.b' 4 - 1 - S.w.w_star ≤ tauAB S.ctx.H 1 3 at htau
      exact Or.inr (Or.inl ⟨rfl, hle, by omega⟩)
  · have hU3 : 3 ≤ U := by omega
    have hVeq2 : V = 2 := by
      by_contra hV3
      have hxU_le3 : countGe S.w.a' U ≤ countGe S.w.a' 3 := countGe_antitone_nat S.w.a' hU3
      have hyV_le3 : countGe S.w.b' V ≤ countGe S.w.b' 3 := countGe_antitone_nat S.w.b' (by omega)
      have h3x3 : 3 * countGe S.w.a' 3 ≤ S.w.w_star := by omega
      omega
    have hUeq : U = h - 1 := by omega
    have hxU_le3 : countGe S.w.a' (h - 1) ≤ countGe S.w.a' 3 := countGe_antitone_nat S.w.a' (by omega)
    rw [hUeq, hVeq2] at hle
    exact Or.inr (Or.inr ⟨hle, by omega⟩)

lemma Sub1Ctx.sum_M24_card_le (S : Sub1Ctx) (M : Finset ℕ) (hM_sub : M ⊆ Finset.Icc 4 S.ctx.D)
    (hM_gt : ∀ h ∈ M, S.ctx.Δ < layerW S.ctx.F h)
    (hM_le : ∀ h ∈ M, layerW S.ctx.F h + S.w.w_star ≤
      S.ctx.Δ + (countGe S.w.a' (h - 1) + countGe S.w.b' 2 - 1)) :
    (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * (S.w.w_star + 1 - countGe S.w.b' 2) +
        S.w.a'.length + countGe S.w.a' 2 ≤ S.w.w_star ∧
    (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * (S.w.w_star + 1) ≤
        M.card * (countGe S.w.a' 3 + countGe S.w.b' 2) := by
  have hD5 := S.ctx.hD5
  have h3b := S.h3b
  have hb4 := S.hb4
  have hy2 := S.hy_q (by decide : 2 ≤ 2) (by omega)
  have hy2_le : countGe S.w.b' 2 ≤ S.w.w_star + 1 := by omega
  set d := S.w.w_star + 1 - countGe S.w.b' 2
  have hper : ∀ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ) + d ≤ countGe S.w.a' (h - 1) := fun h hh => by
    have := hM_le h hh; have := hM_gt h hh; dsimp only [d]; omega
  have hsum1 : (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * d ≤ ∑ h ∈ M, countGe S.w.a' (h - 1) := by
    calc (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * d
        = ∑ h ∈ M, ((layerW S.ctx.F h - S.ctx.Δ) + d) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ h ∈ M, countGe S.w.a' (h - 1) := Finset.sum_le_sum hper
  have hsum_img : ∑ h ∈ M, countGe S.w.a' (h - 1) ≤ ∑ k ∈ Finset.Icc 3 S.ctx.D, countGe S.w.a' k := by
    have hinj : Set.InjOn (fun h : ℕ => h - 1) M := fun a ha b hb hab => by
      have ha4 := (Finset.mem_Icc.mp (hM_sub ha)).1
      have hb4' := (Finset.mem_Icc.mp (hM_sub hb)).1; dsimp only at hab; omega
    rw [← Finset.sum_image (f := fun k => countGe S.w.a' k) hinj]
    refine Finset.sum_le_sum_of_subset (fun k hk => ?_)
    rcases Finset.mem_image.mp hk with ⟨h, hh, rfl⟩
    rcases Finset.mem_Icc.mp (hM_sub hh) with ⟨h4, hD⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_3D : S.w.a'.length + countGe S.w.a' 2 + ∑ k ∈ Finset.Icc 3 S.ctx.D, countGe S.w.a' k =
      S.w.a'.length + excessSum S.w.a' := by
    have hI : Finset.Icc 1 S.ctx.D = insert 1 (insert 2 (Finset.Icc 3 S.ctx.D)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hSa := S.sum_a'_Icc
    rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp), countGe_one_eq_length S.w.ha'] at hSa
    omega
  have hsEa := S.hsEa
  have hper3 : ∀ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ) + (S.w.w_star + 1) ≤
      countGe S.w.a' 3 + countGe S.w.b' 2 := fun h hh => by
    have hh4 := (Finset.mem_Icc.mp (hM_sub hh)).1
    have hle := hM_le h hh
    have hgt := hM_gt h hh
    have hant : countGe S.w.a' (h - 1) ≤ countGe S.w.a' 3 := countGe_antitone_nat S.w.a' (by omega)
    omega
  have hsum3 : (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * (S.w.w_star + 1) ≤
      M.card * (countGe S.w.a' 3 + countGe S.w.b' 2) := by
    calc (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * (S.w.w_star + 1)
        = ∑ h ∈ M, ((layerW S.ctx.F h - S.ctx.Δ) + (S.w.w_star + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _h ∈ M, (countGe S.w.a' 3 + countGe S.w.b' 2) := Finset.sum_le_sum hper3
      _ = M.card * (countGe S.w.a' 3 + countGe S.w.b' 2) := by rw [Finset.sum_const, smul_eq_mul]
  exact ⟨by dsimp only [d] at hsum1; linarith only [hsum1, hsum_img, hsum_3D, hsEa], hsum3⟩

private lemma countGe2_drop_le_excessSum_drop {l : List ℕ} (hl : IsValidSeq l) (k : ℕ) :
    countGe l 2 - k ≤ excessSum (l.drop k) := by
  by_cases hk : k < l.length
  · have hdv := isValidSeq_drop hl k hk
    have h1 : countGe (l.drop k) 2 ≤ excessSum (l.drop k) := by
      simpa using mul_countGe_le_excessSum hdv (by decide : 2 ≤ 2)
    have h2 : countGe (l.drop k) 2 = countGe l 2 - k := ns_countGe_drop_antitone hl.2.2 k 2
    omega
  · have hle : countGe l 2 ≤ l.length := by
      rw [← countGe_one_eq_length hl]; exact countGe_antitone_nat l (by decide)
    omega

/-- Unconditional `K_star + H₀` Blue accounting for any `Z` with `Δ(H \ Z) ≤ 1` (no `b* < 2*(s-1)` needed):
coloring `min (s - 1) Z.card` vertices of `Z` and the remaining `(s - 1) - min (s - 1) Z.card` edges of `H₀` Red
blocks a Red copy of `starForestL w.a`, so `copy_ks_h0_bounds` on the forced Blue copy yields the bound. -/
lemma fitBdry_copy_bstar_ge_2s {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (Z : Finset (Fin ctx.N))
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1) :
    (Z.card + 2 ≤ w.a'.length ∧
      2 * w.a'.length + 2 * w.b'.length + countGe w.b' 2 ≤
        2 * w.w_star + 3 + w.b_star + 2 * (deleteVertsEdges ctx.H Z).edgeSet.ncard + 2 * Z.card) ∨
    (w.a'.length ≤ Z.card + 1 ∧
      3 * w.a'.length + 2 * w.b'.length + countGe w.b' 2 ≤
        2 * w.w_star + 4 + w.b_star + 2 * (deleteVertsEdges ctx.H Z).edgeSet.ncard + 3 * Z.card) := by
  set H₀ := deleteVertsEdges ctx.H Z
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + H₀.edgeSet.ncard :=
    fitBdry_notfit_implies_s_le_ZH₀ w hb_notfit Z
  have hH₀_card : H₀.edgeFinset.card = H₀.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  obtain ⟨S_R, hSR_sub, hSR_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_right (w.a'.length - 1) Z.card)
  obtain ⟨E_R, hER_sub, hER_card⟩ :=
    Finset.exists_subset_card_eq (show (w.a'.length - 1) - S_R.card ≤ H₀.edgeFinset.card by omega)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ (ctx.H.Adj u v ∧ (u ∈ S_R ∨ v ∈ S_R)) ∨ s(u, v) ∈ E_R)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hH, hS⟩ | hE
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl ⟨hH.symm, hS.symm⟩)
      · exact Or.inr (Or.inr (by rwa [Sym2.eq_swap]))⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], ctx.G.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) ∧
        ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    let J_S := Finset.univ.filter (fun i : Fin w.a.length => ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S_R)
    let J_E := (Finset.univ \ (J_K ∪ J_S))
    have hJK_le : J_K.card ≤ w.W₁ := by
      let R_K : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => ctx.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := R_K) cR (fun _ _ h => h.2)
      exact le_trans (Finset.card_le_card (fun i hi => by
        simp only [J_K, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with ⟨l, hadj, K, hK, h0, hl⟩; exact ⟨l, hadj, K, hK, h0, hl⟩)) hle
    have hJS_le : J_S.card ≤ S_R.card := stars_touching_le_card cR S_R
    have hJE_le : J_E.card ≤ E_R.card := by
      have ha_pos : ∀ i : Fin w.a.length, 0 < w.a[i] := fun i => w.ha.2.1 _ (List.getElem_mem _)
      let l0 : ∀ i : Fin w.a.length, Fin w.a[i] := fun i => ⟨0, ha_pos i⟩
      let f : Fin w.a.length → Sym2 (Fin ctx.N) := fun i =>
        s(cR ⟨i, 0⟩, cR ⟨i, (l0 i).succ⟩)
      have hf_mem : ∀ i ∈ J_E, f i ∈ E_R := fun i hi => by
        have hnotKS := (Finset.mem_sdiff.mp hi).2
        have hnotK : i ∉ J_K := fun h => hnotKS (Finset.mem_union_left _ h)
        have hnotS : i ∉ J_S := fun h => hnotKS (Finset.mem_union_right _ h)
        have hadj := cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i (l0 i))
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | ⟨_, hS⟩ | hE
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0 i, hadj.1, K, hK, h0, hl⟩) hnotK
        · rcases hS with h0 | hl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩) hnotS
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (l0 i).succ, hl⟩) hnotS
        · exact hE
      have hf_inj : Set.InjOn f J_E := fun i _ j _ hij => by
        have hm : cR ⟨i, 0⟩ ∈ f j := by rw [← hij]; exact Sym2.mem_mk_left ..
        rcases Sym2.mem_iff.mp hm with h0 | h1 <;>
          exact (congrArg Sigma.fst (cR.injective ‹_›))
      calc J_E.card = (J_E.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ E_R.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
    have hcard_u : w.a.length ≤ J_K.card + J_S.card + J_E.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_K ∪ J_S))
      have h2 := Finset.card_union_le J_K J_S
      change J_E.card + (J_K ∪ J_S).card = (Finset.univ : Finset (Fin w.a.length)).card at h1
      rw [Finset.card_univ, Fintype.card_fin] at h1; omega
    have hlen_a' : w.a'.length = w.a.length - w.W₁ := List.length_drop
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  have hJX_le : J_X.card ≤ ctx.X.card := stars_touching_le_card cB ctx.X
  have hJK2_le : J_K2.card ≤ w.W₂ := by
    let B_K2 : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => ctx.G.Adj u v ∧ ∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := B_K2) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    have hadj := (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    exact ⟨l, hadj, K, hK, h0, hl⟩
  -- Restrict `cB` to `w.b'` via `J_rem := univ \ (J_X ∪ J_K2)`, then apply `copy_ks_h0_bounds`:
  have hcb_b' : ∃ cB' : (starForestL w.b').Copy (ctx.G \ R),
      ∀ i : Fin w.b'.length, ∀ l : Fin w.b'[i],
        let u := cB' ⟨i, 0⟩; let v := cB' ⟨i, l.succ⟩
        u ∈ Z \ S_R ∨ v ∈ Z \ S_R ∨ (u ∈ w.K_star ∧ v ∈ w.K_star) ∨ s(u, v) ∈ H₀.edgeFinset \ E_R := by
    let J_rem := Finset.univ \ (J_X ∪ J_K2)
    have hJrem_ge : w.b'.length ≤ J_rem.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
      have h2 := Finset.card_union_le J_X J_K2
      change J_rem.card + (J_X ∪ J_K2).card = (Finset.univ : Finset (Fin w.b.length)).card at h1
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h3 : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop
      rw [h3]; omega
    obtain ⟨J_sub, hJsub_sub, hJsub_card⟩ := Finset.exists_subset_card_eq hJrem_ge
    let e_idx := J_sub.orderEmbOfFin hJsub_card
    have hlen_le : ∀ i : Fin w.b'.length, w.b'[i] ≤ w.b[(e_idx i)] := fun i => by
      have hidx_le : (e_idx i).val ≤ (w.W₂ + ctx.X.card) + i.val := by
        have hlen_b' : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop
        have hsub : (Finset.Ici i).image (fun j => e_idx j) ⊆ Finset.Ici (e_idx i) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact Finset.mem_Ici.mpr (e_idx.monotone (Finset.mem_Ici.mp hj))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ e_idx.injective, Fin.card_Ici, Fin.card_Ici] at hc
        omega
      have hget : w.b'[i] = w.b[(w.W₂ + ctx.X.card) + i.val]'(by
          have : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop; omega) :=
        List.getElem_drop
      rw [hget]
      by_cases heq : (e_idx i).val = (w.W₂ + ctx.X.card) + i.val
      · exact le_of_eq (by simp [heq])
      · exact List.pairwise_iff_getElem.mp w.hb.2.2 (e_idx i).val ((w.W₂ + ctx.X.card) + i.val)
          (e_idx i).isLt (by have : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop; omega) (by omega)
    let emb : (starForestL w.b').Copy (ctx.G \ R) := {
      toHom := {
        toFun := fun p => cB ⟨e_idx p.1, ⟨p.2.val, by have := hlen_le p.1; omega⟩⟩
        map_rel' := fun {p q} hpq => by
          cases p with | mk i r => cases q with | mk j s =>
          rcases hpq with ⟨hne, h12⟩
          have hij : i = j := by rcases h12 with ⟨h, _⟩ | ⟨h, _⟩; exact h; exact h.symm
          subst hij
          have h0 : r.val = 0 ∨ s.val = 0 := by rcases h12 with ⟨_, h⟩ | ⟨_, h⟩; exact h; exact h.symm
          have hadj : (starForestL w.b).Adj ⟨e_idx i, ⟨r.val, by have := hlen_le i; omega⟩⟩
              ⟨e_idx i, ⟨s.val, by have := hlen_le i; omega⟩⟩ := by
            refine ⟨fun heq => hne ?_, Or.inl ⟨rfl, h0⟩⟩
            have hsnd := eq_of_heq (Sigma.ext_iff.mp heq).2
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val hsnd)))
          exact cB.toHom.map_rel hadj
      }
      injective' := fun p q hpq => by
        cases p with | mk i r => cases q with | mk j s =>
        have h1 := cB.injective hpq
        have hfst : e_idx i = e_idx j := congrArg Sigma.fst h1
        have hij : i = j := e_idx.injective hfst
        subst hij
        have hsnd := eq_of_heq (Sigma.ext_iff.mp h1).2
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val hsnd)))
    }
    refine ⟨emb, fun i l => ?_⟩
    set idx := e_idx i
    have hidx_rem : idx ∈ J_rem := hJsub_sub (Finset.orderEmbOfFin_mem J_sub hJsub_card i)
    have hnotX : idx ∉ J_X := fun h => (Finset.mem_sdiff.mp hidx_rem).2 (Finset.mem_union_left _ h)
    have hnotK2 : idx ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hidx_rem).2 (Finset.mem_union_right _ h)
    set l' : Fin w.b[idx] := ⟨l.val, lt_of_lt_of_le l.isLt (hlen_le i)⟩
    have hadj_BR := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) idx l')
    have hG : ctx.G.Adj (cB ⟨idx, 0⟩) (cB ⟨idx, l'.succ⟩) := hadj_BR.1
    have hnotR : ¬ R.Adj (cB ⟨idx, 0⟩) (cB ⟨idx, l'.succ⟩) := hadj_BR.2
    have h0X : cB ⟨idx, 0⟩ ∉ ctx.X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
    have hlX : cB ⟨idx, l'.succ⟩ ∉ ctx.X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l'.succ, h⟩)
    by_cases hK : ∃ K ∈ ctx.Ks, cB ⟨idx, 0⟩ ∈ K ∧ cB ⟨idx, l'.succ⟩ ∈ K
    · rcases hK with ⟨K, hKm, h0, hl⟩
      by_cases hKs : K = w.K_star
      · subst hKs; exact Or.inr (Or.inr (Or.inl ⟨h0, hl⟩))
      · by_cases hK1 : K ∈ w.Ks₁
        · exact absurd ⟨hG, Or.inl ⟨K, hK1, h0, hl⟩⟩ hnotR
        · have hK2 : K ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKs, List.mem_toFinset.mpr hKm⟩, hK1⟩
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK2, l', h0, hl⟩) hnotK2
    · have hH : ctx.H.Adj (cB ⟨idx, 0⟩) (cB ⟨idx, l'.succ⟩) :=
        ⟨(delIntEdgesList_adj_iff ..).mpr ⟨hG, fun K hKm h0l => hK ⟨K, hKm, h0l.1, h0l.2⟩⟩, h0X, hlX⟩
      by_cases h0Z : cB ⟨idx, 0⟩ ∈ Z
      · have h0notSR : cB ⟨idx, 0⟩ ∉ S_R := fun h => hnotR ⟨hG, Or.inr (Or.inl ⟨hH, Or.inl h⟩)⟩
        exact Or.inl (Finset.mem_sdiff.mpr ⟨h0Z, h0notSR⟩)
      · by_cases hlZ : cB ⟨idx, l'.succ⟩ ∈ Z
        · have hlnotSR : cB ⟨idx, l'.succ⟩ ∉ S_R := fun h => hnotR ⟨hG, Or.inr (Or.inl ⟨hH, Or.inr h⟩)⟩
          exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hlZ, hlnotSR⟩))
        · have hH0 : H₀.Adj (cB ⟨idx, 0⟩) (cB ⟨idx, l'.succ⟩) := ⟨hH, h0Z, hlZ⟩
          have hnotER : s(cB ⟨idx, 0⟩, cB ⟨idx, l'.succ⟩) ∉ E_R := fun h => hnotR ⟨hG, Or.inr (Or.inr h)⟩
          exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hH0, hnotER⟩)))
  obtain ⟨cB', hcB'_cov⟩ := hcb_b'
  -- Build the subgraph `G_sub` of edges actually used by `cB'` and apply `copy_ks_h0_bounds`:
  let G_sub : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => (ctx.G \ R).Adj u v ∧
      (u ∈ Z \ S_R ∨ v ∈ Z \ S_R ∨ (u ∈ w.K_star ∧ v ∈ w.K_star) ∨ s(u, v) ∈ H₀.edgeFinset \ E_R)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with hu | hv | ⟨h0, hl⟩ | hE
      · exact Or.inr (Or.inl hu)
      · exact Or.inl hv
      · exact Or.inr (Or.inr (Or.inl ⟨hl, h0⟩))
      · exact Or.inr (Or.inr (Or.inr (by rwa [Sym2.eq_swap])))⟩⟩
    loopless := ⟨fun x h => (ctx.G \ R).loopless.irrefl x h.1⟩
  }
  let cB'' : (starForestL w.b').Copy G_sub := {
    toHom := {
      toFun := fun p => cB' p
      map_rel' := fun {p q} hpq => by
        have hadj := cB'.toHom.map_rel hpq
        refine ⟨hadj, ?_⟩
        cases p with | mk i r => cases q with | mk j s =>
        rcases hpq with ⟨hne, h12⟩
        have hij : i = j := by rcases h12 with ⟨h, _⟩ | ⟨h, _⟩; exact h; exact h.symm
        subst hij
        have h0 : r.val = 0 ∨ s.val = 0 := by rcases h12 with ⟨_, h⟩ | ⟨_, h⟩; exact h; exact h.symm
        rcases h0 with hr0 | hs0
        · have hr : r = 0 := Fin.ext hr0
          have hs_ne : s ≠ 0 := fun hs => hne (by subst hr hs; rfl)
          obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hs_ne
          subst hr; exact hcB'_cov i l
        · have hs : s = 0 := Fin.ext hs0
          have hr_ne : r ≠ 0 := fun hr => hne (by subst hr hs; rfl)
          obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hr_ne
          subst hs
          rcases hcB'_cov i l with hu | hv | ⟨h0, hl⟩ | hE
          · exact Or.inr (Or.inl hu)
          · exact Or.inl hv
          · exact Or.inr (Or.inr (Or.inl ⟨hl, h0⟩))
          · exact Or.inr (Or.inr (Or.inr (by rwa [Sym2.eq_swap])))
    }
    injective' := cB'.injective
  }
  have hbound := (copy_ks_h0_bounds hH₀_deg w.hb' cB'' (Z \ S_R) {w.K_star}
    (by simp) (H₀.edgeFinset \ E_R) (fun _ he => (Finset.mem_sdiff.mp he).1) (fun _ _ h => by
      rcases h.2 with hu | hv | ⟨h0, hl⟩ | hE
      · exact Or.inl hu
      · exact Or.inr (Or.inl hv)
      · exact Or.inr (Or.inr (Or.inl ⟨w.K_star, Finset.mem_singleton_self _, h0, hl⟩))
      · exact Or.inr (Or.inr (Or.inr hE)))).2.2
  rw [Finset.sum_singleton, w.hK_card] at hbound
  have hZs_card : (Z \ S_R).card = Z.card - S_R.card := Finset.card_sdiff_of_subset hSR_sub
  have hEs_card : (H₀.edgeFinset \ E_R).card = H₀.edgeFinset.card - E_R.card := Finset.card_sdiff_of_subset hER_sub
  have hy2_drop := countGe2_drop_le_excessSum_drop w.hb' (Z \ S_R).card
  by_cases hZs : Z.card + 2 ≤ w.a'.length
  · left; refine ⟨hZs, ?_⟩
    have hmin : min (w.a'.length - 1) Z.card = Z.card := min_eq_right (by omega)
    omega
  · right; refine ⟨by omega, ?_⟩
    have hmin : min (w.a'.length - 1) Z.card = w.a'.length - 1 := min_eq_left (by omega)
    omega

end Erdos561
