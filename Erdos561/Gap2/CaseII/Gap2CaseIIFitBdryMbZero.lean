module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryMb
public import Erdos561.Gap2.Arith.Gap2CaseIIFitBdryArith3

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. `fitBdry_k0_bothFit_Mb_WD_small`: `b₁.length ≤ w.W₂ + ctx.X.card` Closure -/

lemma card_D_stars_centered_in_K_le_mb {ctx : CaseIICtx} {l : List ℕ}
    {R : SimpleGraph (Fin ctx.N)} (hRle : R ≤ ctx.G) (c : (starForestL l).Copy R)
    {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks)
    (J : Finset (Fin l.length))
    (hJ_D : ∀ i ∈ J, ctx.D ≤ l[i]) (hJ_ctr : ∀ i ∈ J, c ⟨i, 0⟩ ∈ K) :
    (ctx.D + 1) * J.card ≤ K.card + bdryDef ctx.G ctx.D K := by
  let V_in : Fin l.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (l[i] + 1))).image (fun j => c ⟨i, j⟩)).filter (· ∈ K)
  let L_out : Fin l.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin l[i])).image (fun j => c ⟨i, j.succ⟩)).filter (· ∉ K)
  have hper : ∀ i ∈ J, ctx.D + 1 ≤ (V_in i).card + (L_out i).card := fun i hi => by
    have hc0K : c ⟨i, 0⟩ ∈ K := hJ_ctr i hi
    have hinj : Function.Injective (fun j : Fin (l[i] + 1) => c ⟨i, j⟩) :=
      fun _ _ heq => eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2
    let S_all := (Finset.univ : Finset (Fin (l[i] + 1))).image (fun j => c ⟨i, j⟩)
    have hcard_all : S_all.card = l[i] + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsub : S_all ⊆ V_in i ∪ L_out i := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      by_cases hxK : c ⟨i, j⟩ ∈ K
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hxK⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hxK⟩)
        have hj0 : j.val ≠ 0 := fun h0 => by
          have hj_eq0 : j = 0 := Fin.ext h0; rw [hj_eq0] at hxK; exact hxK hc0K
        let l' : Fin l[i] := ⟨j.val - 1, by omega⟩
        have hj_eq : j = l'.succ := Fin.ext (by dsimp [l']; omega)
        exact Finset.mem_image.mpr ⟨l', Finset.mem_univ _, by rw [hj_eq]⟩
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    rw [hcard_all] at hle; have := hJ_D i hi; omega
  have hV_disj : (J : Set (Fin l.length)).PairwiseDisjoint V_in := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨j₂, _, heq⟩
    exact hne (Sigma.mk.inj (c.injective heq)).1.symm
  have hsum_V : ∑ i ∈ J, (V_in i).card ≤ K.card := by
    rw [← Finset.card_biUnion hV_disj]
    exact Finset.card_le_card (fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact (Finset.mem_filter.mp hxi).2)
  have hL_le_deg : ∀ i ∈ J, (L_out i).card ≤ (delIntEdgesList ctx.G ctx.Ks).degree (c ⟨i, 0⟩) := fun i hi => by
    have hc0K : c ⟨i, 0⟩ ∈ K := hJ_ctr i hi
    rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun y hy => ?_)
    rcases Finset.mem_filter.mp hy with ⟨hyim, hnotK⟩
    rcases Finset.mem_image.mp hyim with ⟨l', _, rfl⟩
    have hGadj : ctx.G.Adj (c ⟨i, 0⟩) (c ⟨i, l'.succ⟩) :=
      hRle (c.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩))
    refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hGadj, fun K' hK'm hboth => ?_⟩)
    by_cases hKe : K' = K
    · exact hnotK (hKe ▸ hboth.2)
    · exact Finset.disjoint_left.mp (ctx.hdisj.forall hK'm hK hKe) hboth.1 hc0K
  have hinj_c : Set.InjOn (fun i : Fin l.length => c ⟨i, 0⟩) (J : Set (Fin l.length)) :=
    fun _ _ _ _ h => congrArg Sigma.fst (c.injective h)
  have hsum_L : ∑ i ∈ J, (L_out i).card ≤ bdryDef ctx.G ctx.D K := by
    calc ∑ i ∈ J, (L_out i).card
        ≤ ∑ i ∈ J, (delIntEdgesList ctx.G ctx.Ks).degree (c ⟨i, 0⟩) := Finset.sum_le_sum hL_le_deg
      _ = ∑ x ∈ J.image (fun i => c ⟨i, 0⟩), (delIntEdgesList ctx.G ctx.Ks).degree x :=
          (Finset.sum_image (f := fun x => (delIntEdgesList ctx.G ctx.Ks).degree x) hinj_c).symm
      _ ≤ ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x := Finset.sum_le_sum_of_subset (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hJ_ctr i hi)
      _ ≤ bdryDef ctx.G ctx.D K := sum_degree_delIntEdgesList_le_bdryDef hK (ctx.hcomp K hK)
  have htot := Finset.sum_le_sum hper
  rw [Finset.sum_const, smul_eq_mul, mul_comm J.card, Finset.sum_add_distrib] at htot
  omega

lemma red_D_star_center_mem_mb {ctx : CaseIICtx} {a : List ℕ}
    {Ks_B : Finset (Finset (Fin ctx.N))} {U_B : Finset (Fin ctx.N)}
    {R : SimpleGraph (Fin ctx.N)} (hR_le : R ≤ ctx.G)
    (hB_K : ∀ K ∈ Ks_B, ∀ u v, R.Adj u v → ¬ (u ∈ K ∧ v ∈ K))
    (hB_U : ∀ u v, R.Adj u v → u ∉ U_B ∧ v ∉ U_B)
    (cR : (starForestL a).Copy R)
    (i : Fin a.length) (hDi : ctx.D ≤ a[i])
    (hnoX : ¬ ∃ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∈ ctx.X \ U_B) :
    ∃ K ∈ ctx.Ks.toFinset \ Ks_B,
      cR ⟨i, 0⟩ ∈ K ∧ ¬ (∀ x ∈ K, x ∈ U_B ∨ ∃ v ∈ U_B, ctx.G.Adj v x) := by
  have hD5 := ctx.hD5
  have hleaf_inj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) :=
    fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
  have hRadj : ∀ l : Fin a[i], R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l =>
    cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
  have hnotU : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ U_B := fun j hj => by
    by_cases hj0 : j.val = 0
    · have h0 : j = 0 := Fin.ext hj0; rw [h0] at hj
      let l0 : Fin a[i] := ⟨0, by omega⟩
      exact (hB_U _ _ (hRadj l0)).1 hj
    · let l : Fin a[i] := ⟨j.val - 1, by omega⟩
      have hl : j = l.succ := Fin.ext (by dsimp [l]; omega)
      rw [hl] at hj; exact (hB_U _ _ (hRadj l)).2 hj
  have hnotX_all : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ ctx.X := fun j hj =>
    hnoX ⟨j, Finset.mem_sdiff.mpr ⟨hj, hnotU j⟩⟩
  have hnot_dom : ¬ (∃ v ∈ U_B, ctx.G.Adj v (cR ⟨i, 0⟩)) := by
    rintro ⟨v, hvU, hvadj⟩
    let L := (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩)
    have hv_notL : v ∉ L := by
      intro hvL; rcases Finset.mem_image.mp hvL with ⟨l, _, rfl⟩; exact hnotU l.succ hvU
    have hsub : insert v L ⊆ ctx.G.neighborFinset (cR ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyL
      · exact (mem_neighborFinset ..).mpr hvadj.symm
      · rcases Finset.mem_image.mp hyL with ⟨l, _, rfl⟩
        exact (mem_neighborFinset ..).mpr (hR_le (hRadj l))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_notL, Finset.card_image_of_injective _ hleaf_inj,
        Finset.card_univ, Fintype.card_fin, ctx.G.card_neighborFinset_eq_degree] at hc
    have := ctx.hdegG (cR ⟨i, 0⟩); omega
  by_cases hexK : ∃ K ∈ ctx.Ks.toFinset \ Ks_B, cR ⟨i, 0⟩ ∈ K
  · rcases hexK with ⟨K, hKm, h0K⟩
    refine ⟨K, hKm, h0K, fun hdom => ?_⟩
    rcases hdom (cR ⟨i, 0⟩) h0K with h0U | hnbU
    · exact hnotU 0 h0U
    · exact hnot_dom hnbU
  · exfalso
    have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩) ⊆
        ctx.H.neighborFinset (cR ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      refine (mem_neighborFinset ..).mpr ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr
        ⟨hR_le (hRadj l), fun K hKm ⟨h0K, hlK⟩ => ?_⟩, hnotX_all 0, hnotX_all l.succ⟩
      by_cases hKB : K ∈ Ks_B
      · exact hB_K K hKB _ _ (hRadj l) ⟨h0K, hlK⟩
      · exact hexK ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, hKB⟩, h0K⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
        ctx.H.card_neighborFinset_eq_degree] at hc
    have hdeg_H : ctx.H.degree (cR ⟨i, 0⟩) ≤ ctx.D - 1 := ctx.hdegH (cR ⟨i, 0⟩)
    omega

/-- For any `(a₁, b₁) ∈ ctx.F` with `b₁.length ≤ w.W₂ + ctx.X.card`,
`b₁.length + countGe a₁ ctx.D - 1 ≤ w.W₂ + cap* + capK1 + ctx.X.card`. -/
lemma fitBdry_k0_bothFit_Mb_WD_small_cap {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a₁ b₁ : List ℕ} (hmem₁ : (a₁, b₁) ∈ ctx.F) (_ha₁ : IsValidSeq a₁) (hb₁ : IsValidSeq b₁)
    (hb₁_le : b₁.length ≤ w.W₂ + ctx.X.card) :
    b₁.length + countGe a₁ ctx.D - 1 ≤
      w.W₂ + (w.K_star.card + w.b_star) / (ctx.D + 1) +
        (∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
        ctx.X.card := by
  have hD5 := ctx.hD5
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have hb₁_pos : 1 ≤ b₁.length := isValidSeq_length_pos hb₁
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set cap_s := (w.K_star.card + w.b_star) / (ctx.D + 1)
  set capK1 := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)
  have hArr₁ : Arrows ctx.G (starForestL a₁) (starForestL b₁) := ctx.hG (a₁, b₁) hmem₁
  by_cases hb₁_W2 : b₁.length ≤ w.W₂
  · -- Subcase A: `b₁.length ≤ w.W₂` (mirror of `fitBdry_k0_bothFit_WD_small_cap` on `Ks₂`):
    let Cands := Ks₂.powerset.filter (fun S => ∑ K ∈ S, K.card / 2 < b₁.length)
    have hCands_ne : Cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp; omega⟩⟩
    obtain ⟨S, hSm, hSmax⟩ := Finset.exists_max_image Cands Finset.card hCands_ne
    have hS_sub : S ⊆ Ks₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hSm).1
    have hWS_lt : ∑ K ∈ S, K.card / 2 < b₁.length := (Finset.mem_filter.mp hSm).2
    set W_S := ∑ K ∈ S, K.card / 2
    have hdiff_ne : (Ks₂ \ S).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have heq : S = Ks₂ := Finset.Subset.antisymm hS_sub hemp
      dsimp only [W_S] at hWS_lt; rw [heq] at hWS_lt; change w.W₂ < b₁.length at hWS_lt; omega
    obtain ⟨K₀, hK₀_diff⟩ := hdiff_ne
    have hK₀_Ks₂ : K₀ ∈ Ks₂ := (Finset.mem_sdiff.mp hK₀_diff).1
    have hK₀_notS : K₀ ∉ S := (Finset.mem_sdiff.mp hK₀_diff).2
    have hK₀_mem : K₀ ∈ ctx.Ks :=
      List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK₀_Ks₂).1).2
    have hK₀_max : b₁.length ≤ W_S + K₀.card / 2 := by
      by_contra hlt; push Not at hlt
      have hins_mem : insert K₀ S ∈ Cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hK₀_Ks₂ hS_sub),
         by rw [Finset.sum_insert hK₀_notS]; omega⟩
      have hle := hSmax (insert K₀ S) hins_mem
      rw [Finset.card_insert_of_notMem hK₀_notS] at hle; omega
    set w₀ := K₀.card / 2
    set b₀ := bdryDef ctx.G ctx.D K₀
    set cap₀ := (K₀.card + b₀) / (ctx.D + 1)
    set r₀ := b₁.length - 1 - W_S
    have hKb₀ := ctx.hK_bounds hK₀_mem
    rcases (ctx.hcomp K₀ hK₀_mem).hodd with ⟨_, hm₀⟩
    have hK₀_card : K₀.card = 2 * w₀ + 1 := by omega
    have hred_of_U₀ : ∀ U₀ : Finset (Fin ctx.N), U₀ ⊆ K₀ → U₀.card ≤ r₀ →
        countGe a₁ ctx.D ≤
          min cap₀ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card +
          (∑ K ∈ (Ks₂ \ S).erase K₀, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
          cap_s + capK1 + ctx.X.card := fun U₀ hU₀_sub hU₀_card => by
      let B : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ S, u ∈ K ∧ v ∈ K) ∨ u ∈ U₀ ∨ v ∈ U₀)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
          rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
          · exact Or.inl ⟨K, hK, hv, hu⟩
          · exact Or.inr (Or.inr hu)
          · exact Or.inr (Or.inl hv)⟩⟩
        loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
      }
      rcases hArr₁ (ctx.G \ B) sdiff_le with hR_cont | hB_cont
      · obtain ⟨cR⟩ := hR_cont
        let BigA := Finset.univ.filter (fun i : Fin a₁.length => ctx.D ≤ a₁[i])
        let J_X := BigA.filter (fun i => ∃ j : Fin (a₁[i] + 1), cR ⟨i, j⟩ ∈ ctx.X)
        let J_K := fun K : Finset (Fin ctx.N) => BigA.filter (fun i => cR ⟨i, 0⟩ ∈ K)
        have hJX : J_X.card ≤ ctx.X.card :=
          card_stars_hitting_set_le_fb hNpos cR J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
        have hJK_cap : ∀ K ∈ ctx.Ks, (J_K K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
          (Nat.le_div_iff_mul_le (by omega)).mpr (by
            rw [mul_comm]
            exact card_D_stars_centered_in_K_le_mb sdiff_le cR hK (J_K K)
              (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
              (fun i hi => (Finset.mem_filter.mp hi).2))
        have hJK0_unc : (J_K K₀).card ≤ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card := by
          have hinj : Set.InjOn (fun i : Fin a₁.length => cR ⟨i, 0⟩) (J_K K₀ : Set (Fin a₁.length)) :=
            fun _ _ _ _ h => congrArg Sigma.fst (cR.injective h)
          rw [← Finset.card_image_of_injOn hinj]
          refine Finset.card_le_card (fun x hx => ?_)
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hDi : ctx.D ≤ a₁[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have h0K₀ : cR ⟨i, 0⟩ ∈ K₀ := (Finset.mem_filter.mp hi).2
          have hRadj : ∀ l : Fin a₁[i], (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l =>
            cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
          have hnotU0 : cR ⟨i, 0⟩ ∉ U₀ := fun h0 => by
            let l0 : Fin a₁[i] := ⟨0, by omega⟩
            exact (hRadj l0).2 ⟨(hRadj l0).1, Or.inr (Or.inl h0)⟩
          refine Finset.mem_filter.mpr ⟨h0K₀, hnotU0, fun v hvU hadj => ?_⟩
          have hleaf_inj : Function.Injective (fun l : Fin a₁[i] => cR ⟨i, l.succ⟩) :=
            fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
          let L := (Finset.univ : Finset (Fin a₁[i])).image (fun l => cR ⟨i, l.succ⟩)
          have hv_notL : v ∉ L := fun hvL => by
            rcases Finset.mem_image.mp hvL with ⟨l, _, rfl⟩
            exact (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inr hvU)⟩
          have hsub : insert v L ⊆ ctx.G.neighborFinset (cR ⟨i, 0⟩) := fun y hy => by
            rcases Finset.mem_insert.mp hy with rfl | hyL
            · exact (mem_neighborFinset ..).mpr hadj.symm
            · rcases Finset.mem_image.mp hyL with ⟨l, _, rfl⟩; exact (mem_neighborFinset ..).mpr (hRadj l).1
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_notL, Finset.card_image_of_injective _ hleaf_inj,
              Finset.card_univ, Fintype.card_fin, ctx.G.card_neighborFinset_eq_degree] at hc
          have := ctx.hdegG (cR ⟨i, 0⟩); omega
        have hJK0 : (J_K K₀).card ≤ min cap₀ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card :=
          le_min (hJK_cap K₀ hK₀_mem) hJK0_unc
        set Rest := (Ks₂ \ S).erase K₀
        have hBig_sub : BigA ⊆ J_X ∪ (J_K K₀ ∪ (Rest.biUnion J_K ∪ (J_K w.K_star ∪ w.Ks₁.biUnion J_K))) := by
          intro i hi
          by_cases hhitX : ∃ j : Fin (a₁[i] + 1), cR ⟨i, j⟩ ∈ ctx.X
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hhitX⟩)
          · refine Finset.mem_union_right _ ?_
            have hnoX : ¬ ∃ j : Fin (a₁[i] + 1), cR ⟨i, j⟩ ∈ ctx.X \ U₀ := fun ⟨j, hj⟩ =>
              hhitX ⟨j, (Finset.mem_sdiff.mp hj).1⟩
            obtain ⟨K, hKm, h0K, _⟩ := red_D_star_center_mem_mb (Ks_B := S) (U_B := U₀) (R := ctx.G \ B) sdiff_le
              (fun K hK _ _ hR ⟨hu, hv⟩ => hR.2 ⟨hR.1, Or.inl ⟨K, hK, hu, hv⟩⟩)
              (fun _ _ hR => ⟨fun hu => hR.2 ⟨hR.1, Or.inr (Or.inl hu)⟩, fun hv => hR.2 ⟨hR.1, Or.inr (Or.inr hv)⟩⟩)
              cR i (Finset.mem_filter.mp hi).2 hnoX
            rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotS⟩
            by_cases hKK0 : K = K₀
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hKK0 ▸ h0K⟩)
            · refine Finset.mem_union_right _ ?_
              by_cases hKs : K = w.K_star
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hKs ▸ h0K⟩))
              · by_cases hK1 : K ∈ w.Ks₁
                · exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, h0K⟩⟩))
                · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                    ⟨K, Finset.mem_erase.mpr ⟨hKK0, Finset.mem_sdiff.mpr
                      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKs, hK_all⟩, hK1⟩, hnotS⟩⟩,
                     Finset.mem_filter.mpr ⟨hi, h0K⟩⟩)
        have hRest_le : (Rest.biUnion J_K).card ≤ ∑ K ∈ Rest, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) :=
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K hK =>
            hJK_cap K (List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hK).2).1).1).2)))
        have hKs1_le : (w.Ks₁.biUnion J_K).card ≤ capK1 :=
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K hK =>
            hJK_cap K (List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hK)).2)))
        have hKs_le : (J_K w.K_star).card ≤ cap_s := hJK_cap w.K_star w.hK
        rw [countGe_eq_card_filter_fin_mb]
        change BigA.card ≤ _
        have h1 := Finset.card_le_card hBig_sub
        have h2 := Finset.card_union_le J_X (J_K K₀ ∪ (Rest.biUnion J_K ∪ (J_K w.K_star ∪ w.Ks₁.biUnion J_K)))
        have h3 := Finset.card_union_le (J_K K₀) (Rest.biUnion J_K ∪ (J_K w.K_star ∪ w.Ks₁.biUnion J_K))
        have h4 := Finset.card_union_le (Rest.biUnion J_K) (J_K w.K_star ∪ w.Ks₁.biUnion J_K)
        have h5 := Finset.card_union_le (J_K w.K_star) (w.Ks₁.biUnion J_K)
        omega
      · exfalso
        obtain ⟨cB⟩ := hB_cont
        have hBB : ∀ u v, (ctx.G \ (ctx.G \ B)).Adj u v → B.Adj u v := fun u v h => by
          by_contra hnot; exact h.2 ⟨h.1, hnot⟩
        let J_S := Finset.univ.filter (fun i : Fin b₁.length =>
          ∃ K ∈ S, ∃ j : Fin b₁[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
        let J_U := Finset.univ.filter (fun i : Fin b₁.length => ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ U₀)
        have hJS : J_S.card ≤ W_S := card_stars_using_Ks_le_fb cB S
        have hJU : J_U.card ≤ U₀.card :=
          card_stars_hitting_set_le_fb hNpos cB J_U U₀ (fun _ hi => (Finset.mem_filter.mp hi).2)
        have hcov : (Finset.univ : Finset (Fin b₁.length)) ⊆ J_S ∪ J_U := fun i _ => by
          let l0 : Fin b₁[i] := ⟨0, isValidSeq_pos hb₁ i⟩
          have hadj0 : (ctx.G \ (ctx.G \ B)).Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) :=
            cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
          rcases (hBB _ _ hadj0).2 with ⟨K, hK, h0, hl⟩ | h0 | hl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)
        have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le ..)
        rw [Finset.card_univ, Fintype.card_fin] at hc; omega
    have hRest_cap : ∑ K ∈ (Ks₂ \ S).erase K₀, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) ≤
        ∑ K ∈ (Ks₂ \ S).erase K₀, K.card / 2 := Finset.sum_le_sum (fun K hK => by
      have hKm : K ∈ ctx.Ks := List.mem_toFinset.mp
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hK).2).1).1).2
      have hb := ctx.hK_bounds hKm
      exact Nat.div_le_of_le_mul (by
        have : 6 * (K.card / 2) ≤ (ctx.D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega); omega))
    have hW2_split : W_S + w₀ + ∑ K ∈ (Ks₂ \ S).erase K₀, K.card / 2 = w.W₂ := by
      have h1 := Finset.sum_sdiff hS_sub (f := fun K : Finset (Fin ctx.N) => K.card / 2)
      have h2 : ∑ K ∈ Ks₂ \ S, K.card / 2 = w₀ + ∑ K ∈ (Ks₂ \ S).erase K₀, K.card / 2 := by
        rw [← Finset.add_sum_erase _ _ hK₀_diff]
      dsimp only [TrappedWitness.W₂, Ks₂, W_S] at *; omega
    suffices hU₀_ex : ∃ U₀ ⊆ K₀, U₀.card ≤ r₀ ∧
        r₀ + min cap₀ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card ≤ w₀ by
      obtain ⟨U₀, hU₀_sub, hU₀_card, hU₀_ok⟩ := hU₀_ex
      have hr := hred_of_U₀ U₀ hU₀_sub hU₀_card
      have hb1_eq : b₁.length - 1 = W_S + r₀ := by omega
      omega
    by_cases hopt1 : r₀ + cap₀ ≤ w₀
    · exact ⟨∅, Finset.empty_subset _, by simp, by
        have := Nat.min_le_left cap₀ (K₀.filter (fun x => x ∉ (∅ : Finset (Fin ctx.N)) ∧
          ∀ v ∈ (∅ : Finset (Fin ctx.N)), ¬ ctx.G.Adj v x)).card; omega⟩
    · obtain ⟨_, hdeg4₀, hdef₀, hsum_deg₀⟩ := fitBdry_K_deg_props ctx hK₀_mem
      obtain ⟨U_full, hUf_sub, hUf_dom, hUf_card⟩ := exists_dom_set_deg5 ctx.G K₀ b₀ hdeg4₀ hdef₀
      by_cases hopt2 : U_full.card ≤ r₀
      · refine ⟨U_full, hUf_sub, hopt2, ?_⟩
        have hunc0 : (K₀.filter (fun x => x ∉ U_full ∧ ∀ v ∈ U_full, ¬ ctx.G.Adj v x)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxK, hxnot, hno⟩
          rcases hUf_dom x hxK with h1 | ⟨v, hv, hadj⟩
          · exact hxnot h1
          · exact hno v hv hadj
        rw [hunc0]; omega
      · have hcap0_mul : (ctx.D + 1) * cap₀ ≤ 2 * w₀ + 1 + b₀ := by
          rw [← hK₀_card]; exact Nat.mul_div_le ..
        have h6_cap0 : 6 * cap₀ ≤ 2 * w₀ + 1 + b₀ :=
          le_trans (Nat.mul_le_mul_right _ (by omega)) hcap0_mul
        by_cases h6Y : 6 * (w₀ + 1 - r₀) ≤ K₀.card
        · obtain ⟨U_p, hUp_sub, hUp_unc, hUp_card⟩ :=
            exists_partial_dom_set_deg5 ctx.G K₀ b₀ hsum_deg₀ (by omega : 1 ≤ w₀ + 1 - r₀) h6Y
          have hUp_le : U_p.card ≤ r₀ := by
            have hb_le : 3 * b₀ < ctx.D := hKb₀.1
            have h2w : ctx.D ≤ 2 * w₀ := by omega
            by_cases hw_sm : w₀ ≤ 6
            · interval_cases w₀ <;> omega
            · omega
          exact ⟨U_p, hUp_sub, hUp_le, by omega⟩
        · have hD5eq : ctx.D = 5 := by
            have hb_lt : 3 * b₀ < ctx.D := hKb₀.1
            have hpar := (ctx.hcomp K₀ hK₀_mem).hb_par
            have hk_ge2 : 2 ≤ w₀ + 1 - r₀ := by omega
            have hk_cap : w₀ + 1 - r₀ ≤ cap₀ := by omega
            have hDk : (ctx.D + 1) * (w₀ + 1 - r₀) ≤ 2 * w₀ + 1 + b₀ :=
              le_trans (Nat.mul_le_mul_left _ hk_cap) hcap0_mul
            by_contra hne
            by_cases hD6 : ctx.D = 6
            · have hb0 : b₀ = 0 := by omega
              have h7k : 7 * (w₀ + 1 - r₀) ≤ 2 * w₀ + 1 := by rw [hD6, hb0] at hDk; omega
              omega
            · have hdiff : (ctx.D - 5) * (w₀ + 1 - r₀) + 6 * (w₀ + 1 - r₀) = (ctx.D + 1) * (w₀ + 1 - r₀) := by
                rw [← Nat.add_mul]; congr 1; omega
              have h2diff : 2 * (ctx.D - 5) ≤ (ctx.D - 5) * (w₀ + 1 - r₀) := by
                rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hk_ge2
              omega
          have hb0_1 : b₀ = 1 := by
            have := hKb₀.1; have := (ctx.hcomp K₀ hK₀_mem).hb_par; omega
          have h6Y' : 6 * (w₀ - r₀) ≤ K₀.card := by omega
          obtain ⟨U_p, hUp_sub, hUp_unc, hUp_card⟩ :=
            exists_partial_dom_set_deg5 ctx.G K₀ b₀ hsum_deg₀ (by omega : 1 ≤ w₀ - r₀) h6Y'
          have hUp_le : U_p.card ≤ r₀ := by omega
          exact ⟨U_p, hUp_sub, hUp_le, by omega⟩
  · -- Subcase B: `w.W₂ < b₁.length ≤ w.W₂ + ctx.X.card`: put all of `Ks₂` + `X_B ⊆ ctx.X` of size `r_X` in Blue!
    set r_X := b₁.length - 1 - w.W₂
    obtain ⟨X_B, hXB_sub, hXB_card⟩ := Finset.exists_subset_card_eq (s := ctx.X) (n := r_X) (by omega)
    let B : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨ u ∈ X_B ∨ v ∈ X_B)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
        · exact Or.inl ⟨K, hK, hv, hu⟩
        · exact Or.inr (Or.inr hu)
        · exact Or.inr (Or.inl hv)⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
    }
    rcases hArr₁ (ctx.G \ B) sdiff_le with hR_cont | hB_cont
    · obtain ⟨cR⟩ := hR_cont
      let BigA := Finset.univ.filter (fun i : Fin a₁.length => ctx.D ≤ a₁[i])
      let J_X := BigA.filter (fun i => ∃ j : Fin (a₁[i] + 1), cR ⟨i, j⟩ ∈ ctx.X \ X_B)
      let J_K := fun K : Finset (Fin ctx.N) => BigA.filter (fun i => cR ⟨i, 0⟩ ∈ K)
      have hJX : J_X.card ≤ ctx.X.card - r_X := by
        have h1 := card_stars_hitting_set_le_fb hNpos cR J_X (ctx.X \ X_B) (fun _ hi => (Finset.mem_filter.mp hi).2)
        rw [Finset.card_sdiff_of_subset hXB_sub, hXB_card] at h1; exact h1
      have hJK_cap : ∀ K ∈ ctx.Ks, (J_K K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
        (Nat.le_div_iff_mul_le (by omega)).mpr (by
          rw [mul_comm]
          exact card_D_stars_centered_in_K_le_mb sdiff_le cR hK (J_K K)
            (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
            (fun i hi => (Finset.mem_filter.mp hi).2))
      have hBig_sub : BigA ⊆ J_X ∪ (J_K w.K_star ∪ w.Ks₁.biUnion J_K) := by
        intro i hi
        by_cases hhitX : ∃ j : Fin (a₁[i] + 1), cR ⟨i, j⟩ ∈ ctx.X \ X_B
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hhitX⟩)
        · refine Finset.mem_union_right _ ?_
          obtain ⟨K, hKm, h0K, _⟩ := red_D_star_center_mem_mb (Ks_B := Ks₂) (U_B := X_B) (R := ctx.G \ B) sdiff_le
            (fun K hK _ _ hR ⟨hu, hv⟩ => hR.2 ⟨hR.1, Or.inl ⟨K, hK, hu, hv⟩⟩)
            (fun _ _ hR => ⟨fun hu => hR.2 ⟨hR.1, Or.inr (Or.inl hu)⟩, fun hv => hR.2 ⟨hR.1, Or.inr (Or.inr hv)⟩⟩)
            cR i (Finset.mem_filter.mp hi).2 hhitX
          rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotK2⟩
          by_cases hKs : K = w.K_star
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hKs ▸ h0K⟩)
          · have hK1 : K ∈ w.Ks₁ := by
              by_contra hnot1
              exact hnotK2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKs, hK_all⟩, hnot1⟩)
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, h0K⟩⟩)
      have hKs1_le : (w.Ks₁.biUnion J_K).card ≤ capK1 :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K hK =>
          hJK_cap K (List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hK)).2)))
      have hKs_le : (J_K w.K_star).card ≤ cap_s := hJK_cap w.K_star w.hK
      have hBigA : countGe a₁ ctx.D = BigA.card := countGe_eq_card_filter_fin_mb a₁ ctx.D
      have h1 := Finset.card_le_card hBig_sub
      have h2 := Finset.card_union_le J_X (J_K w.K_star ∪ w.Ks₁.biUnion J_K)
      have h3 := Finset.card_union_le (J_K w.K_star) (w.Ks₁.biUnion J_K)
      have hb1_eq : b₁.length - 1 = w.W₂ + r_X := by omega
      omega
    · exfalso
      obtain ⟨cB⟩ := hB_cont
      have hBB : ∀ u v, (ctx.G \ (ctx.G \ B)).Adj u v → B.Adj u v := fun u v h => by
        by_contra hnot; exact h.2 ⟨h.1, hnot⟩
      let J_K2 := Finset.univ.filter (fun i : Fin b₁.length =>
        ∃ K ∈ Ks₂, ∃ j : Fin b₁[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
      let J_U := Finset.univ.filter (fun i : Fin b₁.length => ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ X_B)
      have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le_fb cB Ks₂
      have hJU : J_U.card ≤ X_B.card :=
        card_stars_hitting_set_le_fb hNpos cB J_U X_B (fun _ hi => (Finset.mem_filter.mp hi).2)
      have hcov : (Finset.univ : Finset (Fin b₁.length)) ⊆ J_K2 ∪ J_U := fun i _ => by
        let l0 : Fin b₁[i] := ⟨0, isValidSeq_pos hb₁ i⟩
        have hadj0 : (ctx.G \ (ctx.G \ B)).Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) :=
          cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases (hBB _ _ hadj0).2 with ⟨K, hK, h0, hl⟩ | h0 | hl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)
      have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le ..)
      rw [Finset.card_univ, Fintype.card_fin] at hc; omega

/-- Symmetric `U`-bound on `a' = a.drop w.W₁` when `b' = b.drop (w.W₂ + ctx.X.card)` fits in `w.K_star`:
`∀ h ∈ Icc 2 ctx.D, countGe a' h ≤ (2 * (w.w_star + 1 - b'.length) - excessSum b') + tauAB ctx.H (h - 1) 0`. -/
lemma fitBdry_U_bound_a'_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (hfitB : excessSum (b.drop (w.W₂ + ctx.X.card)) + 2 * (b.drop (w.W₂ + ctx.X.card)).length ≤ w.K_star.card)
    {h : ℕ} (hh2 : 2 ≤ h) :
    countGe (a.drop w.W₁) h ≤
      (2 * (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) - excessSum (b.drop (w.W₂ + ctx.X.card))) +
      tauAB ctx.H (h - 1) 0 := by
  have hKcard := w.hK_card
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  have hiso := caseII_iso_tau_bound_symm ha_val hb_val hArr w.hK w.hKs₁ hh2 ht_pos hfitB
  change countGe (a.drop w.W₁) h ≤
    (w.K_star.card + 1 - (excessSum (b.drop (w.W₂ + ctx.X.card)) + 2 * (b.drop (w.W₂ + ctx.X.card)).length)) +
    tauAB ctx.H (h - 1) 0 at hiso
  omega

private lemma fitBdry_k0_bothFit_WD_small_arith_mb {D w b t S_lo S_hi B_hi z2 Z_hi : ℕ}
    (hD5 : 5 ≤ D) (h3b : 3 * b < D) (hD2w : D ≤ 2 * w)
    (ht_le : t ≤ w)
    (hpack : (D / 2 + 1) * S_lo + (D / 2 - 1) * S_hi ≤
      (D / 2 - 1) * (w + 1 + (w + 1 - t) + b + z2))
    (hmaxcut : S_hi ≤ (D - 1 - D / 2) * (w + 1 - t) + B_hi + Z_hi)
    (hBhi : 2 * B_hi ≤ (b + 1) * b) :
    S_lo + S_hi ≤ (D - 2) * (w + 1 - t) + (w - (2 * w + 1 + b) / (D + 1)) + 1 + z2 + Z_hi := by
  set c := w + 1 - t
  set m := D / 2
  set cap := (2 * w + 1 + b) / (D + 1)
  have hm2 : 2 ≤ m := by omega
  have hc1 : 1 ≤ c := by omega
  have hcap_mul : (D + 1) * cap ≤ 2 * w + 1 + b := Nat.mul_div_le ..
  have hcap_le : cap ≤ w := Nat.div_le_of_le_mul (by
    have : 6 * w ≤ (D + 1) * w := Nat.mul_le_mul_right w (by omega); omega)
  have hcore : (m + 1) * (S_lo + S_hi) ≤
      (m - 1) * (w + 1 + c + b) + 2 * ((D - 1 - m) * c + B_hi) + (m - 1) * z2 + 2 * Z_hi := by
    have h1 : (m + 1) * (S_lo + S_hi) = ((m + 1) * S_lo + (m - 1) * S_hi) + 2 * S_hi := by
      have hm_eq : m + 1 = (m - 1) + 2 := by omega
      calc (m + 1) * (S_lo + S_hi) = (m + 1) * S_lo + ((m - 1) + 2) * S_hi := by rw [← hm_eq]; ring
        _ = ((m + 1) * S_lo + (m - 1) * S_hi) + 2 * S_hi := by ring
    have h2 : 2 * S_hi ≤ 2 * ((D - 1 - m) * c + B_hi + Z_hi) := Nat.mul_le_mul_left 2 hmaxcut
    have h3 : (m - 1) * (w + 1 + c + b + z2) = (m - 1) * (w + 1 + c + b) + (m - 1) * z2 := by ring
    have h4 : 2 * ((D - 1 - m) * c + B_hi + Z_hi) = 2 * ((D - 1 - m) * c + B_hi) + 2 * Z_hi := by ring
    omega
  have hcoeff : (m + 1) * (D - 2) = (m - 1) + 2 * (D - 1 - m) + (m - 1) * (D - 1) := by
    zify [show 2 ≤ D by omega, show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D - 1 by omega]; ring
  suffices hmain : (m - 1) * (w + 1 + b) + 2 * B_hi ≤
      (m - 1) * (D - 1) * c + (m + 1) * (w - cap) + (m + 1) + m by
    have hz_le : (m - 1) * z2 + 2 * Z_hi ≤ (m + 1) * (z2 + Z_hi) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right z2 (by omega)) (Nat.mul_le_mul_right Z_hi (by omega))
    have hrhs : (m + 1) * ((D - 2) * c + (w - cap) + 1 + z2 + Z_hi) + m =
        ((m - 1) * c + 2 * ((D - 1 - m) * c) + (m - 1) * (D - 1) * c +
          (m + 1) * (w - cap) + (m + 1) + m) + (m + 1) * (z2 + Z_hi) := by
      have hc' : (m + 1) * (D - 2) * c = ((m - 1) + 2 * (D - 1 - m) + (m - 1) * (D - 1)) * c :=
        congrArg (· * c) hcoeff
      calc (m + 1) * ((D - 2) * c + (w - cap) + 1 + z2 + Z_hi) + m
          = (m + 1) * (D - 2) * c + (m + 1) * (w - cap) + (m + 1) + m + (m + 1) * (z2 + Z_hi) := by ring
        _ = ((m - 1) + 2 * (D - 1 - m) + (m - 1) * (D - 1)) * c + (m + 1) * (w - cap) +
            (m + 1) + m + (m + 1) * (z2 + Z_hi) := by rw [hc']
        _ = ((m - 1) * c + 2 * ((D - 1 - m) * c) + (m - 1) * (D - 1) * c +
            (m + 1) * (w - cap) + (m + 1) + m) + (m + 1) * (z2 + Z_hi) := by ring
    have hexp : (m - 1) * (w + 1 + c + b) + 2 * ((D - 1 - m) * c + B_hi) =
        (m - 1) * c + 2 * ((D - 1 - m) * c) + ((m - 1) * (w + 1 + b) + 2 * B_hi) := by ring
    have hfin : (m + 1) * (S_lo + S_hi) ≤
        (m + 1) * ((D - 2) * c + (w - cap) + 1 + z2 + Z_hi) + m := by omega
    have hdiv : S_lo + S_hi ≤ ((m + 1) * ((D - 2) * c + (w - cap) + 1 + z2 + Z_hi) + m) / (m + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hfin)
    rw [Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero] at hdiv
    exact hdiv
  clear hpack hmaxcut hcore hcoeff S_lo S_hi z2 Z_hi
  have h1c : (m - 1) * (D - 1) ≤ (m - 1) * (D - 1) * c := Nat.le_mul_of_pos_right _ hc1
  have hDcap : (D - 1) * w ≤ (D + 1) * (w - cap) + 1 + b := by
    have hsub : (D + 1) * (w - cap) + (D + 1) * cap = (D + 1) * w := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hcap_le]
    have h2 : (D - 1) * w + 2 * w = (D + 1) * w := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  by_cases hD8 : D ≤ 8
  · have hBhi_D : 2 * B_hi ≤ ((D - 1) / 3 + 1) * ((D - 1) / 3) :=
      le_trans hBhi (Nat.mul_le_mul (by omega) (by omega))
    have hm_def : m = D / 2 := rfl
    rw [hm_def] at *
    clear hm_def hm2 m hBhi h1c
    interval_cases D <;> omega
  · have hD9 : 9 ≤ D := by omega
    have hm4 : 4 ≤ m := by omega
    have hBhi_le : 2 * B_hi ≤ (m - 1) * b :=
      le_trans hBhi (Nat.mul_le_mul_right b (by omega))
    suffices hmul : (D + 1) * ((m - 1) * (w + 1 + b) + 2 * B_hi) ≤
        (D + 1) * ((m - 1) * (D - 1) + (m + 1) * (w - cap) + (m + 1) + m) by
      have := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < D + 1); omega
    have hLHS : (D + 1) * ((m - 1) * (w + 1 + b) + 2 * B_hi) ≤
        (D + 1) * (m - 1) * w + (D + 1) * (m - 1) + 2 * (D + 1) * (m - 1) * b := by
      have h1 : (m - 1) * (w + 1 + b) + 2 * B_hi ≤ (m - 1) * w + (m - 1) + 2 * ((m - 1) * b) := by
        have : (m - 1) * (w + 1 + b) = (m - 1) * w + (m - 1) + (m - 1) * b := by ring
        linarith
      have h2 := Nat.mul_le_mul_left (D + 1) h1
      have h3 : (D + 1) * ((m - 1) * w + (m - 1) + 2 * ((m - 1) * b)) =
          (D + 1) * (m - 1) * w + (D + 1) * (m - 1) + 2 * (D + 1) * (m - 1) * b := by ring
      omega
    have hRHS : (m + 1) * ((D - 1) * w) + (D + 1) * (m - 1) * (D - 1) ≤
        (D + 1) * ((m - 1) * (D - 1) + (m + 1) * (w - cap) + (m + 1) + m) + (m + 1) * (1 + b) := by
      have h1 := Nat.mul_le_mul_left (m + 1) hDcap
      have h2 : (m + 1) * ((D + 1) * (w - cap) + 1 + b) =
          (D + 1) * ((m + 1) * (w - cap)) + (m + 1) * (1 + b) := by ring
      have h3 : (D + 1) * ((m - 1) * (D - 1) + (m + 1) * (w - cap) + (m + 1) + m) =
          (D + 1) * (m - 1) * (D - 1) + (D + 1) * ((m + 1) * (w - cap)) + (D + 1) * (2 * m + 1) := by ring
      omega
    have hmain1 : (D + 1) * (m - 1) * (2 * b + 1) ≤ (D + 1) * (m - 1) * (D - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmain2 : (D + 1) * (m - 1) * w + (m + 1) * (1 + b) ≤ (m + 1) * ((D - 1) * w) := by
      have hdiff : (m + 1) * (D - 1) = (D + 1) * (m - 1) + 2 * (D - m) := by
        zify [show 1 ≤ D by omega, show 1 ≤ m by omega, show m ≤ D by omega]; ring
      have hge1 : (m + 1) * (1 + b) ≤ 2 * (D - m) * w := Nat.mul_le_mul (by omega) (by omega)
      have hexp : (m + 1) * ((D - 1) * w) = (D + 1) * (m - 1) * w + 2 * (D - m) * w := by
        calc (m + 1) * ((D - 1) * w) = ((m + 1) * (D - 1)) * w := by ring
          _ = ((D + 1) * (m - 1) + 2 * (D - m)) * w := by rw [hdiff]
          _ = (D + 1) * (m - 1) * w + 2 * (D - m) * w := by ring
      omega
    have h1' : (D + 1) * (m - 1) + 2 * (D + 1) * (m - 1) * b = (D + 1) * (m - 1) * (2 * b + 1) := by ring
    omega

/-- Closes `ctx.Goal` for `Mb` when `countGe w.a' ctx.D = 0`, `hMb` holds on `Icc 2 (ctx.D - 1)`,
and `layerW ctx.F ctx.D ≤ w.W₂ + cap* + capK1 + ctx.X.card`. -/
theorem fitBdry_k0_bothFit_Mb_WD_small {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h)
    (hxD0 : countGe w.a' ctx.D = 0)
    (hWD_le : layerW ctx.F ctx.D ≤
      w.W₂ + (w.K_star.card + w.b_star) / (ctx.D + 1) +
        (∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
        ctx.X.card) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hKb := ctx.hK_bounds w.hK
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
  have ht_le : w.b'.length ≤ w.w_star := by omega
  have hcapK1_le : ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) ≤ w.W₁ :=
    Finset.sum_le_sum (fun K hK => by
      have hKm : K ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hK)).2
      have hb := ctx.hK_bounds hKm
      exact Nat.div_le_of_le_mul (by
        have : 6 * (K.card / 2) ≤ (ctx.D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega); omega))
  have hWD_Δ : layerW ctx.F ctx.D + (w.w_star - (2 * w.w_star + 1 + w.b_star) / (ctx.D + 1)) ≤ ctx.Δ := by
    have hsumΔ := w.hsumΔ
    have hcap_le : (2 * w.w_star + 1 + w.b_star) / (ctx.D + 1) ≤ w.w_star :=
      Nat.div_le_of_le_mul (by
        have h1 : 6 * w.w_star ≤ (ctx.D + 1) * w.w_star := Nat.mul_le_mul_right _ (by omega)
        dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at *; omega)
    rw [hKcard] at hWD_le
    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.b_star] at *
    omega
  obtain ⟨Z, z, hH₀_deg, _, hz2, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0 ≤ z h := fun h hh =>
    htau_all h hh (h - 1) 0 (by omega) (Or.inr (Or.inl rfl))
  obtain ⟨S_lo_in, S_hi_in, z2_eff, Z_hi_eff, S_H_extra, B_hi,
      hsum_a', hz_sum, hpack, hmax, hBhi⟩ :=
    fitBdry_pack_a'_combined_ab w w.hmem ht_pos ht_le Z z hH₀_deg hz2 htau hhit_le_z
  change (∑ h ∈ Finset.Icc 2 ctx.D, countGe w.a' h) =
    S_lo_in + S_hi_in + countGe w.a' ctx.D + S_H_extra at hsum_a'
  change (ctx.D / 2 + 1) * S_lo_in + (ctx.D / 2 - 1) * (S_hi_in + countGe w.a' ctx.D) ≤
    (ctx.D / 2 - 1) * (w.w_star + 1 + (w.w_star + 1 - w.b'.length) + w.b_star + z2_eff) at hpack
  change S_hi_in ≤ (ctx.D - 1 - ctx.D / 2) * (w.w_star + 1 - w.b'.length) + B_hi + Z_hi_eff at hmax
  rw [hxD0, add_zero] at hsum_a' hpack
  have harith := fitBdry_k0_bothFit_WD_small_arith_mb hD5 hKb.1 (by omega) ht_le hpack hmax hBhi
  have hsum_2Dm1 : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.a' h =
      ∑ h ∈ Finset.Icc 2 ctx.D, countGe w.a' h := by
    have hu : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hxD0, zero_add]
  have hsum_mid : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h +
      (ctx.D - 2) * (w.w_star + 1 - w.b'.length) ≤
      (ctx.D - 2) * ctx.Δ + ∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.a' h := by
    have h1 := Finset.sum_le_sum hMb
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h1
    have hcard : ctx.D - 1 + 1 - 2 = ctx.D - 2 := by omega
    rw [hcard] at h1; exact h1
  have hW1 := fitBdry_W1_le_add_Z_eH0 ctx Z
  have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) + layerW ctx.F ctx.D := by
    have hu1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hu2 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu1, Finset.sum_insert (by simp), hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
  have hDmul : ctx.Δ + (ctx.D - 2) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
    calc ctx.Δ + (ctx.D - 2) * ctx.Δ + ctx.Δ = (2 + (ctx.D - 2)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
  have hBonus1 : 1 ≤ ctx.Bonus := le_trans ctx.hKs_pos ctx.hBonus_ge
  have hneed := ctx.hneed
  have he_tot := ctx.he_tot
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
  dsimp only [CaseIICtx.Bonus] at hBonus1
  dsimp only [TrappedWitness.b_star] at harith hWD_Δ
  omega

/-! ### 2. `fitBdry_k0_bothFit_Mb_xD_zero_ab`: `x_D = 0, 1 ≤ countGe a D` Closure on `(a, b) ∈ ctx.F` -/

/-- Unconditional degree-`≥ 2` vertex packing of `a` inside `w.Ks₁ ∪ (w.K_star \ U_B)`,
putting `E(Ks₂)`, all `delIntEdgesList G Ks` edges incident to `ctx.X`, and `U_B ⊆ w.K_star`
of size `t - 1` into Blue (`X := 0, W2 := w.W₁` mirror of `fitBdry_deg2_pack_b_uncond`). -/
lemma fitBdry_deg2_pack_a_uncond_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (ht_le : (b.drop (w.W₂ + ctx.X.card)).length ≤ w.w_star)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin ctx.N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ l0 : Fin l[i], ctx.H.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩)) →
      (∀ i ∈ J, ∃ l0 : Fin (l[i] + 1), c ⟨i, l0⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ l[i])).card ≤ z h) :
    ∃ (X_in X_H : ℕ → ℕ),
      (∀ h ∈ Finset.Icc 2 ctx.D, countGe a h = X_in h + X_H h) ∧
      (∀ h ∈ Finset.Icc 2 ctx.D, X_H h ≤ z h) ∧
      (∀ h₁ h₂, 2 ≤ h₁ → h₁ ≤ h₂ → X_in h₂ ≤ X_in h₁) ∧
      3 * X_in 2 + (∑ h ∈ Finset.Icc 3 ctx.D, X_in h) ≤
        (∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)) +
          (w.w_star + 1 + (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) + w.b_star) := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have ha_le_D : ∀ x ∈ a, x ≤ ctx.D := (caseII_seq_le_D ctx hmem).1
  set t := (b.drop (w.W₂ + ctx.X.card)).length
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  obtain ⟨U_B, hUB_sub, hUB_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := t - 1) (by omega)
  let B : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ (
      (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨
      ((delIntEdgesList ctx.G ctx.Ks).Adj u v ∧ (u ∈ ctx.X ∨ v ∈ ctx.X)) ∨
      (u ∈ U_B ∨ v ∈ U_B))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hd, hX⟩ | hU
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl ⟨hd.symm, hX.symm⟩)
      · exact Or.inr (Or.inr hU.symm)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  obtain ⟨cR⟩ := fitBdry_blue_vc_gives_red w hmem ht_pos (B := B) (le_of_eq hUB_card)
    (fun _ _ ⟨_, h⟩ => by
      rcases h with h1 | ⟨_, hX⟩ | hU
      · exact Or.inl h1
      · exact Or.inr (Or.inl hX)
      · exact Or.inr (Or.inr hU))
  let V_avail : Finset (Fin ctx.N) := w.Ks₁.biUnion id ∪ (w.K_star \ U_B)
  have hV_avail_card : V_avail.card ≤ (∑ K ∈ w.Ks₁, K.card) + (w.K_star.card - (t - 1)) := by
    have h1 := Finset.card_union_le (w.Ks₁.biUnion id) (w.K_star \ U_B)
    have h2 : (w.Ks₁.biUnion id).card ≤ ∑ K ∈ w.Ks₁, K.card := Finset.card_biUnion_le
    have h3 := Finset.card_sdiff_add_card_eq_card hUB_sub
    dsimp only [V_avail]; omega
  let J2 := Finset.univ.filter (fun i : Fin a.length => 2 ≤ a[i])
  let J2_in := J2.filter (fun i => cR ⟨i, 0⟩ ∈ V_avail)
  let J2_H := J2 \ J2_in
  let X_in : ℕ → ℕ := fun h => (J2_in.filter (fun i => h ≤ a[i])).card
  let X_H : ℕ → ℕ := fun h => (J2_H.filter (fun i => h ≤ a[i])).card
  have hJ2H_adj : ∀ i ∈ J2_H, ∀ l : Fin a[i], ctx.H.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
    intro i hi l
    have hnotV : cR ⟨i, 0⟩ ∉ V_avail := fun hV =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hV⟩)
    have hR : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) :=
      cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    have h0notU : cR ⟨i, 0⟩ ∉ U_B := fun h => hR.2 ⟨hR.1, Or.inr (Or.inr (Or.inl h))⟩
    have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
      refine (delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hR.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩
      by_cases hKe : K = w.K_star
      · subst hKe
        exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h0K, h0notU⟩))
      · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, h1, h0K⟩))
        · exact hR.2 ⟨hR.1, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, h0K, hlK⟩⟩
    exact ⟨hdel,
      fun h0X => hR.2 ⟨hR.1, Or.inr (Or.inl ⟨hdel, Or.inl h0X⟩)⟩,
      fun hlX => hR.2 ⟨hR.1, Or.inr (Or.inl ⟨hdel, Or.inr hlX⟩)⟩⟩
  refine ⟨X_in, X_H, ?_, ?_, ?_, ?_⟩
  · intro h hh
    have hh2 := (Finset.mem_Icc.mp hh).1
    rw [countGe_eq_card_filter_fin_mb]
    have hdisj : Disjoint (J2_in.filter (fun i => h ≤ a[i])) (J2_H.filter (fun i => h ≤ a[i])) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, J2, J2_in, J2_H]
    constructor
    · intro hle
      by_cases hV : cR ⟨i, 0⟩ ∈ V_avail
      · exact Or.inl ⟨⟨by omega, hV⟩, hle⟩
      · exact Or.inr ⟨⟨by omega, fun h' => hV h'.2⟩, hle⟩
    · rintro (⟨_, hle⟩ | ⟨_, hle⟩) <;> exact hle
  · intro h hh
    refine hhit_le_z a (ctx.G \ B) cR J2_H hJ2H_adj (fun i hi => ?_) h hh
    by_contra hnoZ; push Not at hnoZ
    have hai2 : 2 ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    let L : Finset (Fin ctx.N) := (Finset.univ : Finset (Fin a[i])).image (fun l : Fin a[i] => cR ⟨i, l.succ⟩)
    have hL_card : 2 ≤ L.card := by
      have hinj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) := fun _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cR.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
    have hL_sub : L ⊆ (deleteVertsEdges ctx.H Z).neighborFinset (cR ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      exact (mem_neighborFinset ..).mpr ⟨hJ2H_adj i hi l, hnoZ 0, hnoZ l.succ⟩
    have hle := Finset.card_le_card hL_sub
    rw [(deleteVertsEdges ctx.H Z).card_neighborFinset_eq_degree] at hle
    have := hH₀_deg (cR ⟨i, 0⟩); omega
  · intro h₁ h₂ _ hle
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, le_trans hle (Finset.mem_filter.mp hi).2⟩)
  · have hsum_J2in : 3 * X_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, X_in h = ∑ i ∈ J2_in, (a[i] + 1) := by
      have hswap : ∑ h ∈ Finset.Icc 3 ctx.D, X_in h = ∑ i ∈ J2_in, (a[i] - 2) := by
        have h1 : ∀ h ∈ Finset.Icc 3 ctx.D, X_in h = ∑ i ∈ J2_in, if h ≤ a[i] then 1 else 0 := fun _ _ => by
          dsimp only [X_in]; rw [Finset.sum_boole, Nat.cast_id]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        have hai_le : a[i] ≤ ctx.D := ha_le_D a[i] (List.getElem_mem i.isLt)
        have hai_ge : 2 ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have heq : (Finset.Icc 3 ctx.D).filter (fun h => h ≤ a[i]) = Finset.Icc 3 a[i] := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      have hX2 : X_in 2 = J2_in.card := by
        dsimp only [X_in]; congr 1; ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact fun hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      rw [hX2, hswap]
      have h3 : 3 * J2_in.card = ∑ _ ∈ J2_in, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h3, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; omega)
    rw [hsum_J2in]
    let V_i : Fin a.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => cR ⟨i, j⟩)).filter (· ∈ V_avail)
    let L_out : Fin a.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩)).filter (· ∉ V_avail)
    have hper_i : ∀ i ∈ J2_in, a[i] + 1 ≤ (V_i i).card + (L_out i).card := fun i hi => by
      have hc0V : cR ⟨i, 0⟩ ∈ V_avail := (Finset.mem_filter.mp hi).2
      have hinj : Function.Injective (fun j : Fin (a[i] + 1) => cR ⟨i, j⟩) :=
        fun _ _ heq => eq_of_heq (Sigma.mk.inj (cR.injective heq)).2
      let S_all := (Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => cR ⟨i, j⟩)
      have hcard_all : S_all.card = a[i] + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsub : S_all ⊆ V_i i ∪ L_out i := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        by_cases hxV : cR ⟨i, j⟩ ∈ V_avail
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hxV⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hxV⟩)
          have hj0 : j.val ≠ 0 := fun h0 => by
            have hj_eq0 : j = 0 := Fin.ext h0; rw [hj_eq0] at hxV; exact hxV hc0V
          let l : Fin a[i] := ⟨j.val - 1, by omega⟩
          have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
          exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hj_eq]⟩
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      rw [hcard_all] at hle; exact hle
    have hV_disj : (J2_in : Set (Fin a.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cR.injective heq)).1.symm
    have hsum_V : ∑ i ∈ J2_in, (V_i i).card ≤ V_avail.card := by
      rw [← Finset.card_biUnion hV_disj]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact (Finset.mem_filter.mp hxi).2)
    let K_red := insert w.K_star w.Ks₁
    have hKstar_not_Ks1 : w.K_star ∉ w.Ks₁ := fun h => (Finset.mem_erase.mp (w.hKs₁ h)).1 rfl
    have hL_le_deg : ∀ i ∈ J2_in, (L_out i).card ≤ (delIntEdgesList ctx.G ctx.Ks).degree (cR ⟨i, 0⟩) := fun i hi => by
      have hc0V : cR ⟨i, 0⟩ ∈ V_avail := (Finset.mem_filter.mp hi).2
      have h0_K : ∃ K ∈ K_red, cR ⟨i, 0⟩ ∈ K := by
        rcases Finset.mem_union.mp hc0V with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK1, h0K⟩
          exact ⟨K, Finset.mem_insert_of_mem hK1, h0K⟩
        · exact ⟨w.K_star, Finset.mem_insert_self .., (Finset.mem_sdiff.mp h2).1⟩
      rcases h0_K with ⟨K0, hK0_red, h0K0⟩
      have hK0_m : K0 ∈ ctx.Ks := by
        rcases Finset.mem_insert.mp hK0_red with rfl | hK1
        · exact w.hK
        · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK1))
      rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun y hy => ?_)
      rcases Finset.mem_filter.mp hy with ⟨hyim, hnotV⟩
      rcases Finset.mem_image.mp hyim with ⟨l, _, rfl⟩
      have hR : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr
        ⟨hR.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩)
      have hKe : K = K0 := by
        by_contra hne
        exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm hK0_m hne) h0K h0K0
      subst hKe
      rcases Finset.mem_insert.mp hK0_red with rfl | hK1
      · have hlnotU : cR ⟨i, l.succ⟩ ∉ U_B := fun h => hR.2 ⟨hR.1, Or.inr (Or.inr (Or.inr h))⟩
        exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hlK, hlnotU⟩))
      · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK1, hlK⟩))
    have hinj_c : Set.InjOn (fun i : Fin a.length => cR ⟨i, 0⟩) (J2_in : Set (Fin a.length)) :=
      fun _ _ _ _ h => congrArg Sigma.fst (cR.injective h)
    have hsum_L : ∑ i ∈ J2_in, (L_out i).card ≤ (∑ K ∈ w.Ks₁, bdryDef ctx.G ctx.D K) + w.b_star := by
      calc ∑ i ∈ J2_in, (L_out i).card
          ≤ ∑ i ∈ J2_in, (delIntEdgesList ctx.G ctx.Ks).degree (cR ⟨i, 0⟩) := Finset.sum_le_sum hL_le_deg
        _ = ∑ x ∈ J2_in.image (fun i => cR ⟨i, 0⟩), (delIntEdgesList ctx.G ctx.Ks).degree x :=
            (Finset.sum_image (f := fun x => (delIntEdgesList ctx.G ctx.Ks).degree x) hinj_c).symm
        _ ≤ ∑ x ∈ K_red.biUnion id, (delIntEdgesList ctx.G ctx.Ks).degree x :=
            Finset.sum_le_sum_of_subset (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              rcases Finset.mem_union.mp (Finset.mem_filter.mp hi).2 with h1 | h2
              · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK1, h0K⟩
                exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_insert_of_mem hK1, h0K⟩
              · exact Finset.mem_biUnion.mpr ⟨w.K_star, Finset.mem_insert_self .., (Finset.mem_sdiff.mp h2).1⟩)
        _ = ∑ K ∈ K_red, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x := by
            refine Finset.sum_biUnion (fun K₁ hK₁ K₂ hK₂ hne => ?_)
            have hm1 : K₁ ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK₁ with rfl | h1
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ h1))
            have hm2 : K₂ ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK₂ with rfl | h2
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ h2))
            exact ctx.hdisj.forall hm1 hm2 hne
        _ ≤ ∑ K ∈ K_red, bdryDef ctx.G ctx.D K := Finset.sum_le_sum (fun K hK => by
            have hKm : K ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK with rfl | h1
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ h1))
            exact sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm))
        _ = (∑ K ∈ w.Ks₁, bdryDef ctx.G ctx.D K) + w.b_star := by
            rw [Finset.sum_insert hKstar_not_Ks1, add_comm]; rfl
    have hsum_add : ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) =
        (∑ K ∈ w.Ks₁, K.card) + ∑ K ∈ w.Ks₁, bdryDef ctx.G ctx.D K := Finset.sum_add_distrib
    have htot : ∑ i ∈ J2_in, (a[i] + 1) ≤ (∑ i ∈ J2_in, (V_i i).card) + ∑ i ∈ J2_in, (L_out i).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper_i
    omega

private lemma cut_score_symm_mbz {N : ℕ} (G : SimpleGraph (Fin N)) (K A : Finset (Fin N)) :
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

private lemma maxcut_same_le_half_mbz {N : ℕ} (G : SimpleGraph (Fin N)) (K A : Finset (Fin N))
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

/-- Truncated max-cut sum bound on `a' = a.drop w.W₁` over `Icc (ctx.D / 2 + 1) M`
for any `M ∈ Icc (ctx.D / 2 + 1) (ctx.D - 1)`. -/
lemma fitBdry_maxcut_a'_M_sum_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (ht_le : (b.drop (w.W₂ + ctx.X.card)).length ≤ w.w_star)
    {M : ℕ} (hM_lo : ctx.D / 2 + 1 ≤ M) (hM_hi : M ≤ ctx.D - 1)
    (z : ℕ → ℕ) (htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0 ≤ z h) :
    ∃ B_hi : ℕ, 2 * B_hi ≤ (w.b_star + 1) * w.b_star ∧
      ∑ h ∈ Finset.Icc (ctx.D / 2 + 1) M, countGe (a.drop w.W₁) h ≤
        (M - ctx.D / 2) * (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) + B_hi +
          ∑ h ∈ Finset.Icc (ctx.D / 2 + 1) M, z h := by
  have hD5 := ctx.hD5
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  set t := (b.drop (w.W₂ + ctx.X.card)).length
  set c := w.w_star + 1 - t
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
      have hs := cut_score_symm_mbz ctx.G w.K_star A₀
      have hss : w.K_star \ (w.K_star \ A₀) = A₀ := Finset.sdiff_sdiff_eq_self hA₀_sub
      dsimp only [cutScore]; rw [hss, hs]; exact hle
  have hdeg_same : ∀ v ∈ w.K_star,
      2 * ((if v ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj v u)).card ≤
      (w.K_star.filter (fun u => ctx.G.Adj v u)).card := fun v hv => by
    by_cases hvA : v ∈ A
    · simp only [hvA, ↓reduceIte]; exact maxcut_same_le_half_mbz ctx.G w.K_star A hA_sub hA_max hvA
    · simp only [hvA, ↓reduceIte]
      exact maxcut_same_le_half_mbz ctx.G w.K_star (w.K_star \ A) Finset.sdiff_subset (fun B hB => by
        have hs := cut_score_symm_mbz ctx.G w.K_star A
        have hss : w.K_star \ (w.K_star \ A) = A := Finset.sdiff_sdiff_eq_self hA_sub
        rw [hss, hs]; exact hA_max B hB) (Finset.mem_sdiff.mpr ⟨hv, hvA⟩)
  obtain ⟨S, hSA, hS_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left A.card (t - 1))
  let T₀ := A \ S
  have hT₀_card : T₀.card ≤ c := by
    have := Finset.card_sdiff_add_card_eq_card hSA
    dsimp only [c, T₀]; omega
  let B : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ (
      (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨
      ((delIntEdgesList ctx.G ctx.Ks).Adj u v ∧ (u ∈ ctx.X ∨ v ∈ ctx.X)) ∨
      (u ∈ S ∧ v ∈ w.K_star \ A) ∨ (v ∈ S ∧ u ∈ w.K_star \ A))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hd, hX⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl ⟨hd.symm, hX.symm⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h1', h2'⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1', h2'⟩))⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  obtain ⟨cR⟩ := fitBdry_blue_vc_gives_red w hmem ht_pos (B := B)
    (U_B := S) (by rw [hS_card]; exact Nat.min_le_right ..)
    (fun u v ⟨_, h⟩ => by
      rcases h with h1 | ⟨_, hX⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl hX)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1)))
  let J_K1 := Finset.univ.filter (fun i : Fin a.length =>
    ∃ K ∈ w.Ks₁, ∃ j : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
  have hJK1 : J_K1.card ≤ w.W₁ := card_stars_using_Ks_le_fb cR w.Ks₁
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
      countGe (a.drop w.W₁) h ≤ c + (if 2 * h ≤ ctx.D + w.b_star then w.b_star else 0) + z h := by
    intro h hh
    have hh_Icc : h ∈ Finset.Icc 2 ctx.D := Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩
    have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh_Icc).1
    have h2h : ctx.D < 2 * h := by have := (Finset.mem_Icc.mp hh).1; omega
    have htz := htau h hh_Icc
    let J_all := Finset.univ.filter (fun i : Fin a.length => h ≤ a[i])
    let J_good := J_all \ J_K1
    have hJg_ge : countGe (a.drop w.W₁) h ≤ J_good.card := by
      have h1 := Finset.card_sdiff_add_card_inter J_all J_K1
      have h2 : (J_all ∩ J_K1).card ≤ J_K1.card := Finset.card_le_card Finset.inter_subset_right
      have hall : J_all.card = countGe a h := (countGe_eq_card_fin a h).symm
      have hdrop : countGe (a.drop w.W₁) h = countGe a h - w.W₁ :=
        ns_countGe_drop_antitone ha_val.2.2 w.W₁ h
      dsimp only [J_good]; omega
    let HitSet : Finset (Fin ctx.N) := if 2 * h ≤ ctx.D + w.b_star then T₀ ∪ B_verts else T₀
    let J_T := J_good.filter (fun i => ∃ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∈ HitSet)
    let J_H := J_good \ J_T
    have hJT_card : J_T.card ≤ c + (if 2 * h ≤ ctx.D + w.b_star then w.b_star else 0) := by
      have h1 := card_stars_hitting_set_le_fb hNpos cR J_T HitSet (fun _ hi => (Finset.mem_filter.mp hi).2)
      dsimp only [HitSet] at h1
      split_ifs at h1 ⊢
      · have hu := Finset.card_union_le T₀ B_verts; omega
      · omega
    have hJH_out : ∀ i ∈ J_H, cR ⟨i, 0⟩ ∉ w.K_star := by
      intro i hi h0K
      have hig := (Finset.mem_sdiff.mp hi).1
      have hai_ge : h ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hig).1).2
      have hnotHit : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ HitSet := fun j hj =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hig, j, hj⟩)
      have hnotT : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ T₀ := fun j hj => by
        apply hnotHit j; dsimp only [HitSet]; split_ifs
        · exact Finset.mem_union_left _ hj
        · exact hj
      let x := cR ⟨i, 0⟩
      let L := (Finset.univ : Finset (Fin a[i])).image (fun j : Fin a[i] => cR ⟨i, j.succ⟩)
      have hL_card : h ≤ L.card := by
        have hinj : Function.Injective (fun j : Fin a[i] => cR ⟨i, j.succ⟩) := fun _ _ heq =>
          Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cR.injective heq)).2)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        exact hai_ge
      have hsame_mem : ∀ j : Fin a[i], cR ⟨i, j.succ⟩ ∈ w.K_star →
          cR ⟨i, j.succ⟩ ∈ (if x ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj x u) := by
        intro j hyK
        have hRadj : (ctx.G \ B).Adj x (cR ⟨i, j.succ⟩) :=
          cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        refine Finset.mem_filter.mpr ⟨?_, hRadj.1⟩
        by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]
          have hxS : x ∈ S := by by_contra hnot; exact hnotT 0 (Finset.mem_sdiff.mpr ⟨hxA, hnot⟩)
          by_contra hyA
          exact hRadj.2 ⟨hRadj.1, Or.inr (Or.inr (Or.inl ⟨hxS, Finset.mem_sdiff.mpr ⟨hyK, hyA⟩⟩))⟩
        · simp only [hxA, ↓reduceIte]
          have hxB : x ∈ w.K_star \ A := Finset.mem_sdiff.mpr ⟨h0K, hxA⟩
          refine Finset.mem_sdiff.mpr ⟨hyK, fun hyA => ?_⟩
          have hyS : cR ⟨i, j.succ⟩ ∈ S := by
            by_contra hnot; exact hnotT j.succ (Finset.mem_sdiff.mpr ⟨hyA, hnot⟩)
          exact hRadj.2 ⟨hRadj.1, Or.inr (Or.inr (Or.inr ⟨hyS, hxB⟩))⟩
      have hout_mem : ∀ j : Fin a[i], cR ⟨i, j.succ⟩ ∉ w.K_star →
          cR ⟨i, j.succ⟩ ∈ (delIntEdgesList ctx.G ctx.Ks).neighborFinset x := by
        intro j hnotK
        have hRadj : (ctx.G \ B).Adj x (cR ⟨i, j.succ⟩) :=
          cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hRadj.1, fun K hKm hboth => ?_⟩)
        by_cases hKe : K = w.K_star
        · exact hnotK (hKe ▸ hboth.2)
        · exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm w.hK hKe) hboth.1 h0K
      have hL_sub : L ⊆ ((if x ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj x u)) ∪
          (delIntEdgesList ctx.G ctx.Ks).neighborFinset x := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        by_cases hyK : cR ⟨i, j.succ⟩ ∈ w.K_star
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
    have hJH_H : ∀ i ∈ J_H, ∀ j : Fin a[i], ctx.H.Adj (cR ⟨i, 0⟩) (cR ⟨i, j.succ⟩) := by
      intro i hi j
      have hig := (Finset.mem_sdiff.mp hi).1
      have hnoK1 : ¬ ∃ K ∈ w.Ks₁, ∃ l : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K :=
        (Finset.mem_sdiff.mp hig).2 ∘ (fun hex => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
      have hRadj : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, j.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj (cR ⟨i, 0⟩) (cR ⟨i, j.succ⟩) := by
        refine (delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hRadj.1, fun K hKm hboth => ?_⟩
        by_cases hKe : K = w.K_star
        · exact hJH_out i hi (hKe ▸ hboth.1)
        · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
            Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
          by_cases h1 : K ∈ w.Ks₁
          · exact hnoK1 ⟨K, h1, j, hboth.1, hboth.2⟩
          · exact hRadj.2 ⟨hRadj.1, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, hboth.1, hboth.2⟩⟩
      exact ⟨hdel,
        fun h0X => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl ⟨hdel, Or.inl h0X⟩)⟩,
        fun hjX => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl ⟨hdel, Or.inr hjX⟩)⟩⟩
    have hJH_tau : J_H.card ≤ tauAB ctx.H (h - 1) 0 :=
      disjoint_h_stars_in_H_le_tau_red hNpos hh2 cR J_H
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

set_option maxHeartbeats 800000 in
/-- Closes `ctx.Goal` for any `(a, b) ∈ ctx.F` with `b' = b.drop (w.W₂ + ctx.X.card)` fitting in
`w.K_star`, `countGe a' ctx.D = 0`, `1 ≤ countGe a ctx.D`, `hMb` on `Icc 2 (ctx.D - 1)`, and
`layerW ctx.F ctx.D + (w.W₁ + (w.w_star + 1 - b'.length)) ≤ ctx.Δ + countGe a ctx.D`. -/
theorem fitBdry_k0_bothFit_Mb_xD_zero_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (hfitB : excessSum (b.drop (w.W₂ + ctx.X.card)) + 2 * (b.drop (w.W₂ + ctx.X.card)).length ≤ w.K_star.card)
    (hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) ≤
        ctx.Δ + countGe (a.drop w.W₁) h)
    (hMb_D : layerW ctx.F ctx.D + (w.W₁ + (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length)) ≤
      ctx.Δ + countGe a ctx.D)
    (hxD0 : countGe (a.drop w.W₁) ctx.D = 0)
    (hxaD1 : 1 ≤ countGe a ctx.D) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hKb := ctx.hK_bounds w.hK
  have hDb_par := (ctx.hcomp w.K_star w.hK).hb_par
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  set a' := a.drop w.W₁
  set b' := b.drop (w.W₂ + ctx.X.card)
  set t := b'.length
  set c := w.w_star + 1 - t
  set m := ctx.D / 2
  have ht_le : t ≤ w.w_star := by omega
  have hxaD_le : countGe a ctx.D ≤ w.W₁ := by
    have h1 : countGe a' ctx.D = countGe a ctx.D - w.W₁ := ns_countGe_drop_antitone ha_val.2.2 w.W₁ ctx.D
    omega
  set dD := w.W₁ - countGe a ctx.D
  have hWD_dD : layerW ctx.F ctx.D + c + dD ≤ ctx.Δ := by omega
  obtain ⟨Z, z, hH₀_deg, _, _, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0 ≤ z h := fun h hh =>
    htau_all h hh (h - 1) 0 (by omega) (Or.inr (Or.inl rfl))
  have hW1_top := fitBdry_W1_le_add_Z_eH0 ctx Z
  -- Subcase 1: `countGe a' (m + 1) = 0`:
  by_cases hhi0 : countGe a' (m + 1) = 0
  · have hlo_sum : ∑ h ∈ Finset.Icc 2 m, layerW ctx.F h ≤
        (m - 1) * ctx.Δ + (m - 1) * c + ∑ h ∈ Finset.Icc 2 m, z h := by
      have hper : ∀ h ∈ Finset.Icc 2 m, layerW ctx.F h ≤ ctx.Δ + c + z h := fun h hh => by
        have hh_Icc : h ∈ Finset.Icc 2 (ctx.D - 1) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩
        have h1 := hMb h hh_Icc
        have h2 := fitBdry_U_bound_a'_ab w hmem ht_pos hfitB (Finset.mem_Icc.mp hh).1
        have h3 := htau h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
        change countGe a' h ≤ (2 * c - excessSum b') + tauAB ctx.H (h - 1) 0 at h2
        omega
      have hs := Finset.sum_le_sum hper
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
      have hcard : m + 1 - 2 = m - 1 := by omega
      rw [hcard] at hs; exact hs
    have hhi_sum : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h + (ctx.D - 1 - m) * c ≤
        (ctx.D - 1 - m) * ctx.Δ := by
      have hper : ∀ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h + c ≤ ctx.Δ := fun h hh => by
        have h1 := hMb h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        have h0 : countGe a' h = 0 := by have := countGe_antitone_val a' (Finset.mem_Icc.mp hh).1; omega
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
  · -- Subcase 2: `1 ≤ countGe a' (m + 1)` — set `M := max {h ∈ Icc (m + 1) (D - 1) | 1 ≤ countGe a' h}`:
    set W1 := w.W₁
    set nK1 := w.Ks₁.card
    set B1 := ∑ K ∈ w.Ks₁, bdryDef ctx.G ctx.D K
    set capK1 := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)
    have hKs₁_mem : ∀ K ∈ w.Ks₁, K ∈ ctx.Ks := fun K hK =>
      List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hK)).2
    obtain ⟨_, hdeg4_s, hdef_s, _⟩ := fitBdry_K_deg_props ctx w.hK
    obtain ⟨U_star, hUstar_sub, hUstar_dom, hUstar_card⟩ :=
      exists_dom_set_deg5 ctx.G w.K_star w.b_star hdeg4_s hdef_s
    have hU_K1_ex : ∀ K ∈ w.Ks₁, ∃ U ⊆ K, (∀ x ∈ K, x ∈ U ∨ ∃ v ∈ U, ctx.G.Adj v x) ∧
        1000000 * U.card ≤ 417649 * K.card + 50421 * bdryDef ctx.G ctx.D K := fun K hK => by
      obtain ⟨_, hdeg4, hdef, _⟩ := fitBdry_K_deg_props ctx (hKs₁_mem K hK)
      exact exists_dom_set_deg5 ctx.G K (bdryDef ctx.G ctx.D K) hdeg4 hdef
    choose U_K1 hUK1_sub hUK1_dom hUK1_card using hU_K1_ex
    set UK1 := ∑ K ∈ w.Ks₁.attach, (U_K1 K.1 K.2).card
    have hsum_Kcard : ∑ K ∈ w.Ks₁, K.card = 2 * W1 + nK1 := by
      have hper : ∀ K ∈ w.Ks₁, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
        rcases (ctx.hcomp K (hKs₁_mem K hK)).hodd with ⟨_, hm⟩; omega
      calc ∑ K ∈ w.Ks₁, K.card = ∑ K ∈ w.Ks₁, (2 * (K.card / 2) + 1) := Finset.sum_congr rfl hper
        _ = 2 * (∑ K ∈ w.Ks₁, K.card / 2) + w.Ks₁.card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    have hDnK1 : ctx.D * nK1 ≤ 2 * W1 := by
      calc ctx.D * nK1 = ∑ _ ∈ w.Ks₁, ctx.D := by simp [nK1, mul_comm]
        _ ≤ ∑ K ∈ w.Ks₁, 2 * (K.card / 2) := Finset.sum_le_sum (fun K hK => by
            have hb := ctx.hK_bounds (hKs₁_mem K hK); omega)
        _ = 2 * W1 := (Finset.mul_sum ..).symm
    have hB1 : B1 ≤ ((ctx.D - 1) / 3) * nK1 := by
      calc B1 = ∑ K ∈ w.Ks₁, bdryDef ctx.G ctx.D K := rfl
        _ ≤ ∑ _ ∈ w.Ks₁, ((ctx.D - 1) / 3) := Finset.sum_le_sum (fun K hK => by
            have hb := (ctx.hK_bounds (hKs₁_mem K hK)).1; omega)
        _ = ((ctx.D - 1) / 3) * nK1 := by simp [nK1, mul_comm]
    have hB1_6 : ctx.D = 6 → B1 = 0 := fun hD6 => by
      dsimp only [B1]; rw [Finset.sum_eq_zero]; intro K hK
      have hb := (ctx.hK_bounds (hKs₁_mem K hK)).1
      have hp := (ctx.hcomp K (hKs₁_mem K hK)).hb_par; omega
    have hnB : nK1 + B1 ≤ W1 := by
      calc nK1 + B1 = ∑ K ∈ w.Ks₁, (1 + bdryDef ctx.G ctx.D K) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ K ∈ w.Ks₁, K.card / 2 := Finset.sum_le_sum (fun K hK => by
              have hb := ctx.hK_bounds (hKs₁_mem K hK); omega)
    have hBonus : 1 + nK1 ≤ ctx.Bonus := by
      have hsub : insert w.K_star w.Ks₁ ⊆ ctx.Ks.toFinset := by
        intro K hK; rcases Finset.mem_insert.mp hK with rfl | hK1
        · exact List.mem_toFinset.mpr w.hK
        · exact (Finset.mem_erase.mp (w.hKs₁ hK1)).2
      have hnot : w.K_star ∉ w.Ks₁ := fun h => (Finset.mem_erase.mp (w.hKs₁ h)).1 rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, List.toFinset_card_of_nodup ctx.hnd] at hc
      have := ctx.hBonus_ge; omega
    have hcapK1_le : capK1 ≤ W1 := Finset.sum_le_sum (fun K hK => by
      have hb := ctx.hK_bounds (hKs₁_mem K hK)
      rcases (ctx.hcomp K (hKs₁_mem K hK)).hodd with ⟨_, hm⟩
      exact Nat.div_le_of_le_mul (by
        have : 6 * (K.card / 2) ≤ (ctx.D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega); omega))
    have hcapK1_D : (ctx.D + 1) * capK1 ≤ 2 * W1 + nK1 + B1 := by
      calc (ctx.D + 1) * capK1
          = ∑ K ∈ w.Ks₁, (ctx.D + 1) * ((K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) := Finset.mul_sum ..
        _ ≤ ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) :=
            Finset.sum_le_sum (fun K _ => Nat.mul_div_le ..)
        _ = (∑ K ∈ w.Ks₁, K.card) + B1 := Finset.sum_add_distrib
        _ = 2 * W1 + nK1 + B1 := by rw [hsum_Kcard]
    have hUK1_all : 1000000 * UK1 ≤ 417649 * (2 * W1 + nK1) + 50421 * B1 := by
      calc 1000000 * UK1
          = ∑ K ∈ w.Ks₁.attach, 1000000 * (U_K1 K.1 K.2).card := Finset.mul_sum ..
        _ ≤ ∑ K ∈ w.Ks₁.attach, (417649 * K.1.card + 50421 * bdryDef ctx.G ctx.D K.1) :=
            Finset.sum_le_sum (fun K _ => hUK1_card K.1 K.2)
        _ = ∑ K ∈ w.Ks₁, (417649 * K.card + 50421 * bdryDef ctx.G ctx.D K) :=
            Finset.sum_attach w.Ks₁ (fun K => 417649 * K.card + 50421 * bdryDef ctx.G ctx.D K)
        _ = 417649 * (∑ K ∈ w.Ks₁, K.card) + 50421 * B1 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 417649 * (2 * W1 + nK1) + 50421 * B1 := by rw [hsum_Kcard]
    have hUK1_5 : ctx.D = 5 → 61 * UK1 ≤ 10 * (4 * W1 + nK1 + 2 * (W1 - capK1)) := fun hD5eq => by
      have hper : ∀ K : {x // x ∈ w.Ks₁},
          61 * (U_K1 K.1 K.2).card ≤ 10 * (4 * (K.1.card / 2) + 1 +
            2 * (K.1.card / 2 - (K.1.card + bdryDef ctx.G ctx.D K.1) / 6)) := fun K => by
        have hb := ctx.hK_bounds (hKs₁_mem K.1 K.2)
        rcases (ctx.hcomp K.1 (hKs₁_mem K.1 K.2)).hodd with ⟨_, hm⟩
        have hcardK : K.1.card = 2 * (K.1.card / 2) + 1 := by omega
        have h1 := hUK1_card K.1 K.2; rw [hcardK] at h1
        have hres := fitBdry_K2_per_comp_D5 (by omega) (by omega) h1
        rwa [← hcardK] at hres
      have hsum1 := Finset.sum_le_sum (fun K (_ : K ∈ w.Ks₁.attach) => hper K)
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum1
      have hrhs : ∑ K ∈ w.Ks₁.attach, (4 * (K.1.card / 2) + 1 +
          2 * (K.1.card / 2 - (K.1.card + bdryDef ctx.G ctx.D K.1) / 6)) =
          4 * W1 + nK1 + 2 * (W1 - capK1) := by
        rw [Finset.sum_attach w.Ks₁ (fun K => 4 * (K.card / 2) + 1 +
          2 * (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6))]
        have hle_sub : ∀ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / 6 ≤ K.card / 2 := fun K hK => by
          have hb := ctx.hK_bounds (hKs₁_mem K hK)
          rcases (ctx.hcomp K (hKs₁_mem K hK)).hodd with ⟨_, hm⟩; omega
        have hsub_sum : ∑ K ∈ w.Ks₁, (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6) = W1 - capK1 := by
          have hadd : (∑ K ∈ w.Ks₁, (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6)) +
              ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / 6 = W1 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun K hK => Nat.sub_add_cancel (hle_sub K hK))
          have hcap5 : ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / 6 = capK1 := by
            dsimp only [capK1]; rw [hD5eq]
          omega
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, smul_eq_mul, mul_one, hsub_sum]
        rfl
      rw [hrhs] at hsum1; exact hsum1
    set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
    have hdom_fail : t ≤ U_star.card + UK1 := by
      by_contra hlt; push Not at hlt
      let U_all : Finset (Fin ctx.N) := U_star ∪ (w.Ks₁.attach.biUnion (fun K => U_K1 K.1 K.2))
      have hUall_card : U_all.card ≤ t - 1 :=
        le_trans (le_trans (Finset.card_union_le ..) (Nat.add_le_add_left Finset.card_biUnion_le _)) (by omega)
      let B : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => ctx.G.Adj u v ∧ (
          (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨
          ((delIntEdgesList ctx.G ctx.Ks).Adj u v ∧ (u ∈ ctx.X ∨ v ∈ ctx.X)) ∨
          (u ∈ U_all ∨ v ∈ U_all))
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
          rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hd, hX⟩ | hU
          · exact Or.inl ⟨K, hK, hv, hu⟩
          · exact Or.inr (Or.inl ⟨hd.symm, hX.symm⟩)
          · exact Or.inr (Or.inr hU.symm)⟩⟩
        loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
      }
      obtain ⟨cR⟩ := fitBdry_blue_vc_gives_red w hmem ht_pos (B := B) hUall_card
        (fun _ _ ⟨_, h⟩ => by
          rcases h with h1 | ⟨_, hX⟩ | hU
          · exact Or.inl h1
          · exact Or.inr (Or.inl hX)
          · exact Or.inr (Or.inr hU))
      have hBig : 0 < (Finset.univ.filter (fun i : Fin a.length => ctx.D ≤ a[i])).card := by
        rw [← countGe_eq_card_filter_fin_mb a ctx.D]; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hBig
      have hDi : ctx.D ≤ a[i] := (Finset.mem_filter.mp hi).2
      have hleaf_inj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
      have hRadj : ∀ l : Fin a[i], (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l =>
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have hnotU : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ U_all := fun j hj => by
        by_cases hj0 : j.val = 0
        · have h0 : j = 0 := Fin.ext hj0; rw [h0] at hj
          let l0 : Fin a[i] := ⟨0, by omega⟩
          exact (hRadj l0).2 ⟨(hRadj l0).1, Or.inr (Or.inr (Or.inl hj))⟩
        · let l : Fin a[i] := ⟨j.val - 1, by omega⟩
          have hl : j = l.succ := Fin.ext (by dsimp [l]; omega)
          rw [hl] at hj; exact (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inr (Or.inr hj))⟩
      have hnot_dom : ¬ (∃ v ∈ U_all, ctx.G.Adj v (cR ⟨i, 0⟩)) := by
        rintro ⟨v, hvU, hvadj⟩
        let L := (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩)
        have hv_notL : v ∉ L := by
          intro hvL; rcases Finset.mem_image.mp hvL with ⟨l, _, rfl⟩; exact hnotU l.succ hvU
        have hsub : insert v L ⊆ ctx.G.neighborFinset (cR ⟨i, 0⟩) := by
          intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyL
          · exact (mem_neighborFinset ..).mpr hvadj.symm
          · rcases Finset.mem_image.mp hyL with ⟨l, _, rfl⟩
            exact (mem_neighborFinset ..).mpr (hRadj l).1
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_notL, Finset.card_image_of_injective _ hleaf_inj,
            Finset.card_univ, Fintype.card_fin, ctx.G.card_neighborFinset_eq_degree] at hc
        have := ctx.hdegG (cR ⟨i, 0⟩); omega
      by_cases hexK : ∃ K ∈ insert w.K_star w.Ks₁, cR ⟨i, 0⟩ ∈ K
      · rcases hexK with ⟨K, hKm, h0K⟩
        rcases Finset.mem_insert.mp hKm with rfl | hK1
        · rcases hUstar_dom (cR ⟨i, 0⟩) h0K with h1 | ⟨v, hv, hadj⟩
          · exact hnotU 0 (Finset.mem_union_left _ h1)
          · exact hnot_dom ⟨v, Finset.mem_union_left _ hv, hadj⟩
        · rcases hUK1_dom K hK1 (cR ⟨i, 0⟩) h0K with h1 | ⟨v, hv, hadj⟩
          · exact hnotU 0 (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨K, hK1⟩, Finset.mem_attach .., h1⟩))
          · exact hnot_dom ⟨v, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨K, hK1⟩, Finset.mem_attach .., hv⟩), hadj⟩
      · have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩) ⊆
            ctx.H.neighborFinset (cR ⟨i, 0⟩) := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
          have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
            refine (delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨(hRadj l).1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩
            by_cases hKe : K = w.K_star
            · subst hKe; exact hexK ⟨w.K_star, Finset.mem_insert_self .., h0K⟩
            · by_cases hK1 : K ∈ w.Ks₁
              · exact hexK ⟨K, Finset.mem_insert_of_mem hK1, h0K⟩
              · exact (hRadj l).2 ⟨(hRadj l).1, Or.inl ⟨K,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩,
                  h0K, hlK⟩⟩
          exact (mem_neighborFinset ..).mpr ⟨hdel,
            fun h0X => (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inl ⟨hdel, Or.inl h0X⟩)⟩,
            fun hlX => (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inl ⟨hdel, Or.inr hlX⟩)⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
            ctx.H.card_neighborFinset_eq_degree] at hc
        have hdeg_H : ctx.H.degree (cR ⟨i, 0⟩) ≤ ctx.D - 1 := ctx.hdegH (cR ⟨i, 0⟩)
        clear hUstar_card hUK1_all hUK1_5 hUK1_card; omega
    have hdD_cap : t ≤ U_star.card ∨ W1 + 0 ≤ dD + (0 - min 0 (t - 1 - U_star.card)) + capK1 := by
      by_cases hUge : t ≤ U_star.card
      · exact Or.inl hUge
      · right; push Not at hUge
        let B : SimpleGraph (Fin ctx.N) := {
          Adj := fun u v => ctx.G.Adj u v ∧ (
            (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨
            ((delIntEdgesList ctx.G ctx.Ks).Adj u v ∧ (u ∈ ctx.X ∨ v ∈ ctx.X)) ∨
            (u ∈ U_star ∨ v ∈ U_star))
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
            rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hd, hX⟩ | hU
            · exact Or.inl ⟨K, hK, hv, hu⟩
            · exact Or.inr (Or.inl ⟨hd.symm, hX.symm⟩)
            · exact Or.inr (Or.inr hU.symm)⟩⟩
          loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
        }
        obtain ⟨cR⟩ := fitBdry_blue_vc_gives_red w hmem ht_pos (B := B) (by omega : U_star.card ≤ t - 1)
          (fun _ _ ⟨_, h⟩ => by
            rcases h with h1 | ⟨_, hX⟩ | hU
            · exact Or.inl h1
            · exact Or.inr (Or.inl hX)
            · exact Or.inr (Or.inr hU))
        let BigA := Finset.univ.filter (fun i : Fin a.length => ctx.D ≤ a[i])
        let J_K1 := fun K : Finset (Fin ctx.N) => BigA.filter (fun i => cR ⟨i, 0⟩ ∈ K)
        have hJK1 : ∀ K ∈ w.Ks₁, (J_K1 K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
          (Nat.le_div_iff_mul_le (by omega)).mpr (by
            rw [mul_comm]
            exact card_D_stars_centered_in_K_le_mb sdiff_le cR (hKs₁_mem K hK) (J_K1 K)
              (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
              (fun i hi => (Finset.mem_filter.mp hi).2))
        have hBig_sub : BigA ⊆ w.Ks₁.biUnion J_K1 := by
          intro i hi
          have hDi : ctx.D ≤ a[i] := (Finset.mem_filter.mp hi).2
          have hleaf_inj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) :=
            fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
          have hRadj : ∀ l : Fin a[i], (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l =>
            cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
          have hnotU : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ U_star := fun j hj => by
            by_cases hj0 : j.val = 0
            · have h0 : j = 0 := Fin.ext hj0; rw [h0] at hj
              let l0 : Fin a[i] := ⟨0, by omega⟩
              exact (hRadj l0).2 ⟨(hRadj l0).1, Or.inr (Or.inr (Or.inl hj))⟩
            · let l : Fin a[i] := ⟨j.val - 1, by omega⟩
              have hl : j = l.succ := Fin.ext (by dsimp [l]; omega)
              rw [hl] at hj; exact (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inr (Or.inr hj))⟩
          have hnot_dom : ¬ (∃ v ∈ U_star, ctx.G.Adj v (cR ⟨i, 0⟩)) := by
            rintro ⟨v, hvU, hvadj⟩
            let L := (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩)
            have hv_notL : v ∉ L := by
              intro hvL; rcases Finset.mem_image.mp hvL with ⟨l, _, rfl⟩; exact hnotU l.succ hvU
            have hsub : insert v L ⊆ ctx.G.neighborFinset (cR ⟨i, 0⟩) := by
              intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyL
              · exact (mem_neighborFinset ..).mpr hvadj.symm
              · rcases Finset.mem_image.mp hyL with ⟨l, _, rfl⟩
                exact (mem_neighborFinset ..).mpr (hRadj l).1
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hv_notL, Finset.card_image_of_injective _ hleaf_inj,
                Finset.card_univ, Fintype.card_fin, ctx.G.card_neighborFinset_eq_degree] at hc
            have := ctx.hdegG (cR ⟨i, 0⟩); omega
          have hexK1 : ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K := by
            by_contra hno1
            by_cases hKs : cR ⟨i, 0⟩ ∈ w.K_star
            · rcases hUstar_dom (cR ⟨i, 0⟩) hKs with h1 | hv
              · exact hnotU 0 h1
              · exact hnot_dom hv
            · have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩) ⊆
                  ctx.H.neighborFinset (cR ⟨i, 0⟩) := by
                intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
                have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
                  refine (delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨(hRadj l).1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩
                  by_cases hKe : K = w.K_star
                  · exact hKs (hKe ▸ h0K)
                  · by_cases hK1 : K ∈ w.Ks₁
                    · exact hno1 ⟨K, hK1, h0K⟩
                    · exact (hRadj l).2 ⟨(hRadj l).1, Or.inl ⟨K,
                        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩,
                        h0K, hlK⟩⟩
                exact (mem_neighborFinset ..).mpr ⟨hdel,
                  fun h0X => (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inl ⟨hdel, Or.inl h0X⟩)⟩,
                  fun hlX => (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inl ⟨hdel, Or.inr hlX⟩)⟩⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
                  ctx.H.card_neighborFinset_eq_degree] at hc
              have hdeg_H : ctx.H.degree (cR ⟨i, 0⟩) ≤ ctx.D - 1 := ctx.hdegH (cR ⟨i, 0⟩)
              clear hUstar_card hUK1_all hUK1_5 hUK1_card; omega
          rcases hexK1 with ⟨K, hK1, h0K⟩
          exact Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, h0K⟩⟩
        have hBig_card : countGe a ctx.D ≤ capK1 := by
          rw [countGe_eq_card_filter_fin_mb]
          exact le_trans (Finset.card_le_card hBig_sub)
            (le_trans Finset.card_biUnion_le (Finset.sum_le_sum hJK1))
        dsimp only [dD]; clear hUstar_card hUK1_all hUK1_5 hUK1_card; omega
    obtain ⟨X_in, X_H, hsplit, hXHz, hX_anti, hpack3⟩ :=
      fitBdry_deg2_pack_a_uncond_ab w hmem ht_pos ht_le Z z hH₀_deg hhit_le_z
    change 3 * X_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, X_in h ≤
      (∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)) + (w.w_star + 1 + c + w.b_star) at hpack3
    let S_pos := (Finset.Icc (m + 1) (ctx.D - 1)).filter (fun h => 1 ≤ countGe a' h)
    have hSpos_ne : S_pos.Nonempty := ⟨m + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
    set M := S_pos.max' hSpos_ne
    have hM_mem : M ∈ S_pos := Finset.max'_mem S_pos hSpos_ne
    have hM_lo : m + 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).1
    have hM_hi : M ≤ ctx.D - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
    have ha'M_pos : 1 ≤ countGe a' M := (Finset.mem_filter.mp hM_mem).2
    have ha'_zero_gt : ∀ h ∈ Finset.Icc (M + 1) (ctx.D - 1), countGe a' h = 0 := fun h hh => by
      by_contra hne
      have hle := Finset.le_max' S_pos h (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩, by omega⟩)
      have := (Finset.mem_Icc.mp hh).1; omega
    have hMb_a_2M : ∀ h ∈ Finset.Icc 2 M, layerW ctx.F h + (W1 + c) ≤ ctx.Δ + countGe a h := fun h hh => by
      have hh_Icc : h ∈ Finset.Icc 2 (ctx.D - 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hM_hi⟩
      have h1 := hMb h hh_Icc
      have hpos_h : 1 ≤ countGe a' h := le_trans ha'M_pos (countGe_antitone_val a' (Finset.mem_Icc.mp hh).2)
      have hdrop : countGe a' h = countGe a h - W1 := ns_countGe_drop_antitone ha_val.2.2 W1 h
      omega
    obtain ⟨B_hi, hBhi, hmax_M⟩ := fitBdry_maxcut_a'_M_sum_ab w hmem ht_pos ht_le hM_lo hM_hi z htau
    change ∑ h ∈ Finset.Icc (m + 1) M, countGe a' h ≤
      (M - m) * c + B_hi + ∑ h ∈ Finset.Icc (m + 1) M, z h at hmax_M
    have hUstar_w : 1000000 * U_star.card ≤ 417649 * (2 * w.w_star + 1) + 50421 * w.b_star := by
      rw [← hKcard]; exact hUstar_card
    by_cases hM_eq : M = ctx.D - 1
    · -- `M = D - 1`: `hMb_a` holds on ALL of `Icc 2 D`!
      have hMb_a_all : ∀ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (W1 + c) ≤ ctx.Δ + countGe a h := fun h hh => by
        by_cases hD : h = ctx.D
        · subst hD; exact hMb_D
        · exact hMb_a_2M h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
            by have := (Finset.mem_Icc.mp hh).2; omega⟩)
      rw [hM_eq] at hmax_M
      set S_lo_in := ∑ h ∈ Finset.Icc 2 m, X_in h
      set S_hi_in := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), X_in h
      set S_lo_H := ∑ h ∈ Finset.Icc 2 m, X_H h
      set S_hi_H := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), X_H h
      set Z_lo := (∑ h ∈ Finset.Icc 2 m, z h) + z ctx.D
      set Z_hi := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), z h
      set SumX := ∑ h ∈ Finset.Icc 2 ctx.D, countGe a h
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
      have hSumX_eq : SumX = (S_lo_in + S_hi_in + X_in ctx.D) + (S_lo_H + S_hi_H + X_H ctx.D) := by
        have h1 : SumX = (∑ h ∈ Finset.Icc 2 ctx.D, X_in h) + ∑ h ∈ Finset.Icc 2 ctx.D, X_H h := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit
        rw [h1, hsplit_2D X_in, hsplit_2D X_H]
      have hpack_w : (m + 1) * S_lo_in + (m - 1) * (S_hi_in + X_in ctx.D) ≤
          (m - 1) * (2 * W1 + nK1 + B1 + w.w_star + 1 + c + 0 + w.b_star) := by
        have hanti := antitone_pack_weight_le hD5 X_in hX_anti
        have hm1D : ∑ h ∈ Finset.Icc (m + 1) ctx.D, X_in h = S_hi_in + X_in ctx.D := by
          have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
        rw [hm1D] at hanti
        have hK1_sum : ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) = 2 * W1 + nK1 + B1 := by
          rw [Finset.sum_add_distrib, hsum_Kcard]
        rw [hK1_sum] at hpack3
        exact le_trans hanti (Nat.mul_le_mul_left _ (by omega))
      have hShi_a : S_hi_in + S_hi_H ≤ (ctx.D - 1 - m) * W1 + ((ctx.D - 1 - m) * c + B_hi + Z_hi) := by
        have h1 : S_hi_in + S_hi_H = ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe a h := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun h hh => (hsplit h (Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩)).symm)
        have h2 : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe a h ≤
            (ctx.D - 1 - m) * W1 + ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe a' h := by
          have hper : ∀ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe a h ≤ W1 + countGe a' h := fun h _ => by
            have := ns_countGe_drop_antitone ha_val.2.2 W1 h
            change countGe a' h = countGe a h - W1 at this; omega
          have hs := Finset.sum_le_sum hper
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : ctx.D - 1 + 1 - (m + 1) = ctx.D - 1 - m := by omega
          rw [hcard] at hs; exact hs
        rw [h1]; exact le_trans h2 (Nat.add_le_add_left hmax_M _)
      have hSlo_H_le : S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h :=
        Finset.sum_le_sum (fun h hh => hXHz h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      have hShi_H_le : S_hi_H ≤ Z_hi :=
        Finset.sum_le_sum (fun h hh => hXHz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      have hXHD_le : X_H ctx.D ≤ z ctx.D := hXHz ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hxD_split : X_in ctx.D + X_H ctx.D = W1 - dD := by
        have := (hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm; dsimp only [dD]; omega
      have hSumX_bound : (m + 1) * SumX ≤
          (m - 1) * (2 * W1 + nK1 + B1 + w.w_star + 1 + c + 0 + w.b_star) +
          2 * (ctx.D - m) * (W1 + 0) +
          2 * ((ctx.D - 1 - m) * c + B_hi) - 2 * dD +
          (m + 1) * (Z_lo + Z_hi) := by
        have hstep1 : (m + 1) * (S_lo_in + S_hi_in + X_in ctx.D) =
            ((m + 1) * S_lo_in + (m - 1) * (S_hi_in + X_in ctx.D)) + 2 * S_hi_in + 2 * X_in ctx.D := by
          zify [show 1 ≤ m by omega]; ring
        have hstep2 : 2 * S_hi_in + (m + 1) * S_hi_H ≤
            2 * ((ctx.D - 1 - m) * W1) + 2 * ((ctx.D - 1 - m) * c + B_hi) + (m + 1) * Z_hi := by
          have hA : 2 * S_hi_in + (m + 1) * S_hi_H = 2 * (S_hi_in + S_hi_H) + (m - 1) * S_hi_H := by
            zify [show 1 ≤ m by omega]; ring
          have hB := Nat.mul_le_mul_left 2 hShi_a
          have hC : (m - 1) * S_hi_H ≤ (m - 1) * Z_hi := Nat.mul_le_mul_left _ hShi_H_le
          have hD : 2 * Z_hi + (m - 1) * Z_hi = (m + 1) * Z_hi := by zify [show 1 ≤ m by omega]; ring
          linarith
        have hstep3 : 2 * X_in ctx.D + (m + 1) * X_H ctx.D ≤ 2 * W1 - 2 * dD + (m + 1) * z ctx.D := by
          have hA : 2 * X_in ctx.D + (m + 1) * X_H ctx.D = 2 * (X_in ctx.D + X_H ctx.D) + (m - 1) * X_H ctx.D := by
            zify [show 1 ≤ m by omega]; ring
          have hB : (m - 1) * X_H ctx.D ≤ (m + 1) * z ctx.D :=
            le_trans (Nat.mul_le_mul_left _ hXHD_le) (Nat.mul_le_mul_right _ (by omega))
          clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega
        have hstep4 : (m + 1) * S_lo_H ≤ (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) :=
          Nat.mul_le_mul_left _ hSlo_H_le
        have hDm : 2 * ((ctx.D - 1 - m) * W1) + 2 * W1 = 2 * (ctx.D - m) * (W1 + 0) := by
          zify [show m ≤ ctx.D - 1 by omega, show 1 ≤ ctx.D by omega, show m ≤ ctx.D by omega]; ring
        have hZlo : (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) + (m + 1) * z ctx.D + (m + 1) * Z_hi =
            (m + 1) * (Z_lo + Z_hi) := by dsimp only [Z_lo]; ring
        have hdist : (m + 1) * SumX = (m + 1) * (S_lo_in + S_hi_in + X_in ctx.D) +
            (m + 1) * S_lo_H + (m + 1) * S_hi_H + (m + 1) * X_H ctx.D := by rw [hSumX_eq]; ring
        clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega
      have harith := fitBdry_k0_bothFit_yD_zero_arith hD5 (by omega) hKb.1 hDb_par (by omega)
        ht_pos ht_le hDnK1 hB1 hB1_6 hnB hBonus hUstar_w hUK1_5 (fun _ => hUK1_all)
        hcapK1_le hcapK1_D (by clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega : t ≤ U_star.card + UK1 + 0)
        (by clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega : dD ≤ W1 + 0)
        hdD_cap hSumX_bound hBhi
      clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card hSumX_bound hpack_w hShi_a
      have hsum_2D : ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (ctx.D - 1) * (W1 + c) ≤
          (ctx.D - 1) * ctx.Δ + SumX := by
        have h1 := Finset.sum_le_sum hMb_a_all
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h1
        have hcard : ctx.D + 1 - 2 = ctx.D - 1 := by omega
        rw [hcard, ← Nat.mul_add] at h1; exact h1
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
      rw [Nat.add_zero] at harith
      dsimp only [CaseIICtx.Bonus] at hBonus harith
      dsimp only [TrappedWitness.b_star, c] at harith hsum_2D
      omega
    · -- `m + 1 ≤ M ≤ D - 2`: apply `fitBdry_k0_bothFit_yD_zero_M_or_U_arith`!
      have hM_le_D2 : M ≤ ctx.D - 2 := by clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega
      have hdisj := fitBdry_k0_bothFit_yD_zero_M_or_U_arith hD5 (by omega) hKb.1 hDb_par (by omega)
        ht_pos ht_le hM_lo hM_le_D2 hDnK1 hB1 hB1_6 hnB hBonus hUstar_w hUK1_all
        hcapK1_le hcapK1_D
        (by clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega : t ≤ U_star.card + UK1 + 0)
        (by clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega : dD ≤ W1 + 0)
        hdD_cap hBhi
      clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card
      have hhi_zero_W : ∑ h ∈ Finset.Icc (M + 1) (ctx.D - 1), layerW ctx.F h + (ctx.D - 1 - M) * c ≤
          (ctx.D - 1 - M) * ctx.Δ := by
        have hper : ∀ h ∈ Finset.Icc (M + 1) (ctx.D - 1), layerW ctx.F h + c ≤ ctx.Δ := fun h hh => by
          have h1 := hMb h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
          rw [ha'_zero_gt h hh] at h1; omega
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
      · -- `ok_u`: `U`-bound on `2..m`, `min(U-bound, maxcut)` on `m+1..M`, `0` on `M+1..D-1`, `dD` at `D`:
        have hlo_a' : ∑ h ∈ Finset.Icc 2 m, countGe a' h ≤
            2 * (m - 1) * c + ∑ h ∈ Finset.Icc 2 m, z h := by
          have hper : ∀ h ∈ Finset.Icc 2 m, countGe a' h ≤ 2 * c + z h := fun h hh => by
            have h1 := fitBdry_U_bound_a'_ab w hmem ht_pos hfitB (Finset.mem_Icc.mp hh).1
            have h2 := htau h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            change countGe a' h ≤ (2 * c - excessSum b') + tauAB ctx.H (h - 1) 0 at h1; omega
          have hs := Finset.sum_le_sum hper
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : m + 1 - 2 = m - 1 := by omega
          rw [hcard] at hs; linarith
        have hmid_U : ∑ h ∈ Finset.Icc (m + 1) M, countGe a' h ≤
            2 * (M - m) * c + ∑ h ∈ Finset.Icc (m + 1) M, z h := by
          have hper : ∀ h ∈ Finset.Icc (m + 1) M, countGe a' h ≤ 2 * c + z h := fun h hh => by
            have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
            have h1 := fitBdry_U_bound_a'_ab w hmem ht_pos hfitB hh2
            have h2 := htau h (Finset.mem_Icc.mpr ⟨hh2, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            change countGe a' h ≤ (2 * c - excessSum b') + tauAB ctx.H (h - 1) 0 at h1; omega
          have hs := Finset.sum_le_sum hper
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - (m + 1) = M - m := by omega
          rw [hcard] at hs; linarith
        have hmid_min : ∑ h ∈ Finset.Icc (m + 1) M, countGe a' h ≤
            min (2 * (M - m) * c) ((M - m) * c + B_hi) + ∑ h ∈ Finset.Icc (m + 1) M, z h := by
          by_cases hle : 2 * (M - m) * c ≤ (M - m) * c + B_hi
          · rw [Nat.min_eq_left hle]; exact hmid_U
          · rw [Nat.min_eq_right (by omega)]; exact hmax_M
        have hsum_2M_W : ∑ h ∈ Finset.Icc 2 M, layerW ctx.F h + (M - 1) * c ≤
            (M - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 M, countGe a' h := by
          have hs := Finset.sum_le_sum (fun h hh => hMb h (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hM_hi⟩))
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - 2 = M - 1 := by omega
          rw [hcard] at hs; exact hs
        have h2M_a' := hsplit_2M (countGe a')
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
      · -- `ok_b`: truncated `a`-packing on `Icc 2 M ∪ {D}`!
        set S_lo_in := ∑ h ∈ Finset.Icc 2 m, X_in h
        set S_mid_in := ∑ h ∈ Finset.Icc (m + 1) M, X_in h
        set S_lo_H := ∑ h ∈ Finset.Icc 2 m, X_H h
        set S_mid_H := ∑ h ∈ Finset.Icc (m + 1) M, X_H h
        set Z_lo := (∑ h ∈ Finset.Icc 2 m, z h) + z ctx.D
        set Z_mid := ∑ h ∈ Finset.Icc (m + 1) M, z h
        set SumX_M := (∑ h ∈ Finset.Icc 2 M, countGe a h) + countGe a ctx.D
        have hSumXM_eq : SumX_M = (S_lo_in + S_mid_in + X_in ctx.D) + (S_lo_H + S_mid_H + X_H ctx.D) := by
          have h1 : ∑ h ∈ Finset.Icc 2 M, countGe a h =
              (∑ h ∈ Finset.Icc 2 M, X_in h) + ∑ h ∈ Finset.Icc 2 M, X_H h := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun h hh => hsplit h (Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
          have h2 := hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          rw [hsplit_2M X_in, hsplit_2M X_H] at h1
          dsimp only [SumX_M]; omega
        have hpack_w : (m + 1) * S_lo_in + (m - 1) * (S_mid_in + X_in ctx.D) ≤
            (m - 1) * (2 * W1 + nK1 + B1 + w.w_star + 1 + c + 0 + w.b_star) := by
          have hanti := antitone_pack_weight_le hD5 X_in hX_anti
          have hsub_mid : S_mid_in + X_in ctx.D ≤ ∑ h ∈ Finset.Icc (m + 1) ctx.D, X_in h := by
            have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            have hle1 : S_mid_in ≤ ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), X_in h :=
              Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hM_hi)
            omega
          have hK1_sum : ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) = 2 * W1 + nK1 + B1 := by
            rw [Finset.sum_add_distrib, hsum_Kcard]
          rw [hK1_sum] at hpack3
          exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsub_mid) _)
            (le_trans hanti (Nat.mul_le_mul_left _ (by omega)))
        have hSmid_a : S_mid_in + S_mid_H ≤ (M - m) * W1 + ((M - m) * c + B_hi + Z_mid) := by
          have h1 : S_mid_in + S_mid_H = ∑ h ∈ Finset.Icc (m + 1) M, countGe a h := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun h hh => (hsplit h (Finset.mem_Icc.mpr
              ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩)).symm)
          have h2 : ∑ h ∈ Finset.Icc (m + 1) M, countGe a h ≤
              (M - m) * W1 + ∑ h ∈ Finset.Icc (m + 1) M, countGe a' h := by
            have hper : ∀ h ∈ Finset.Icc (m + 1) M, countGe a h ≤ W1 + countGe a' h := fun h _ => by
              have := ns_countGe_drop_antitone ha_val.2.2 W1 h
              change countGe a' h = countGe a h - W1 at this; omega
            have hs := Finset.sum_le_sum hper
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
            have hcard : M + 1 - (m + 1) = M - m := by omega
            rw [hcard] at hs; exact hs
          rw [h1]; exact le_trans h2 (Nat.add_le_add_left hmax_M _)
        have hSlo_H_le : S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h :=
          Finset.sum_le_sum (fun h hh => hXHz h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        have hSmid_H_le : S_mid_H ≤ Z_mid :=
          Finset.sum_le_sum (fun h hh => hXHz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        have hXHD_le : X_H ctx.D ≤ z ctx.D := hXHz ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have hxD_split : X_in ctx.D + X_H ctx.D = W1 - dD := by
          have := (hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm; dsimp only [dD]; omega
        have hSumXM_bound : (m + 1) * SumX_M + 2 * dD ≤
            (m - 1) * (2 * W1 + nK1 + B1 + w.w_star + 1 + c + 0 + w.b_star) +
            2 * (M - m + 1) * (W1 + 0) +
            2 * ((M - m) * c + B_hi) +
            (m + 1) * (Z_lo + Z_mid) := by
          have hstep1 : (m + 1) * (S_lo_in + S_mid_in + X_in ctx.D) =
              ((m + 1) * S_lo_in + (m - 1) * (S_mid_in + X_in ctx.D)) + 2 * S_mid_in + 2 * X_in ctx.D := by
            zify [show 1 ≤ m by omega]; ring
          have hstep2 : 2 * S_mid_in + (m + 1) * S_mid_H ≤
              2 * ((M - m) * W1) + 2 * ((M - m) * c + B_hi) + (m + 1) * Z_mid := by
            have hA : 2 * S_mid_in + (m + 1) * S_mid_H = 2 * (S_mid_in + S_mid_H) + (m - 1) * S_mid_H := by
              zify [show 1 ≤ m by omega]; ring
            have hB := Nat.mul_le_mul_left 2 hSmid_a
            have hC : (m - 1) * S_mid_H ≤ (m - 1) * Z_mid := Nat.mul_le_mul_left _ hSmid_H_le
            have hD : 2 * Z_mid + (m - 1) * Z_mid = (m + 1) * Z_mid := by zify [show 1 ≤ m by omega]; ring
            linarith
          have hstep3 : 2 * X_in ctx.D + (m + 1) * X_H ctx.D + 2 * dD ≤ 2 * W1 + (m + 1) * z ctx.D := by
            have hA : 2 * X_in ctx.D + (m + 1) * X_H ctx.D = 2 * (X_in ctx.D + X_H ctx.D) + (m - 1) * X_H ctx.D := by
              zify [show 1 ≤ m by omega]; ring
            have hB : (m - 1) * X_H ctx.D ≤ (m + 1) * z ctx.D :=
              le_trans (Nat.mul_le_mul_left _ hXHD_le) (Nat.mul_le_mul_right _ (by omega))
            omega
          have hstep4 : (m + 1) * S_lo_H ≤ (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) :=
            Nat.mul_le_mul_left _ hSlo_H_le
          have hMm : 2 * ((M - m) * W1) + 2 * W1 = 2 * (M - m + 1) * (W1 + 0) := by
            zify [show m ≤ M by omega]; ring
          have hZlo : (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) + (m + 1) * z ctx.D + (m + 1) * Z_mid =
              (m + 1) * (Z_lo + Z_mid) := by dsimp only [Z_lo]; ring
          have hdist : (m + 1) * SumX_M = (m + 1) * (S_lo_in + S_mid_in + X_in ctx.D) +
              (m + 1) * S_lo_H + (m + 1) * S_mid_H + (m + 1) * X_H ctx.D := by rw [hSumXM_eq]; ring
          omega
        have hSumXM_div : SumX_M ≤ M * W1 + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid := by
          change (m - 1) * (2 * W1 + nK1 + B1 + w.w_star + 1 + c + 0 + w.b_star) +
              2 * (M - m + 1) * (W1 + 0) + 2 * ((M - m) * c + B_hi) ≤
              (m + 1) * (M * (W1 + 0) + (ctx.D - 1) * c + ctx.Bonus) + 2 * dD + m at h_okb
          have hmul : (m + 1) * SumX_M ≤
              (m + 1) * (M * W1 + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) + m := by
            have hr : (m + 1) * (M * (W1 + 0) + (ctx.D - 1) * c + ctx.Bonus) + (m + 1) * (Z_lo + Z_mid) =
                (m + 1) * (M * W1 + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) := by ring
            linarith
          have hdiv : SumX_M ≤ ((m + 1) * (M * W1 + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) + m) / (m + 1) :=
            (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hmul)
          rw [Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero] at hdiv
          exact hdiv
        have hZ_le : Z_lo + Z_mid ≤ ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
          rw [hsplit_2D_M z, hsplit_2M z]; dsimp only [Z_lo, Z_mid]; omega
        have hsum_2M_W : ∑ h ∈ Finset.Icc 2 M, layerW ctx.F h + (M - 1) * (W1 + c) ≤
            (M - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 M, countGe a h := by
          have hs := Finset.sum_le_sum hMb_a_2M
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
        have hWc_add : (M - 1) * (W1 + c) + (ctx.D - 1 - M) * c + (W1 + c) = M * W1 + (ctx.D - 1) * c := by
          have h1 : (M - 1) * (W1 + c) + (W1 + c) = M * W1 + M * c := by
            calc (M - 1) * (W1 + c) + (W1 + c) = ((M - 1) + 1) * (W1 + c) := by ring
              _ = M * (W1 + c) := by rw [Nat.sub_add_cancel (by omega)]
              _ = M * W1 + M * c := by ring
          have h2 : M * c + (ctx.D - 1 - M) * c = (ctx.D - 1) * c := by
            calc M * c + (ctx.D - 1 - M) * c = (M + (ctx.D - 1 - M)) * c := by ring
              _ = (ctx.D - 1) * c := by rw [Nat.add_sub_of_le (by omega)]
          omega
        have hneed := ctx.hneed
        have he_tot := ctx.he_tot
        change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
        change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
        dsimp only [SumX_M, CaseIICtx.Bonus] at hSumXM_div hBonus
        omega

/-! ### 3. Shifted `(a₁, b₁)` Parameterized Helpers & `fitBdry_k0_bothFit_Mb_close_pub` -/

lemma excessSum_eq_sum_countGe_Icc {l : List ℕ} (hl : IsValidSeq l) {D : ℕ} (hD2 : 2 ≤ D)
    (hle : ∀ x ∈ l, x ≤ D) :
    excessSum l = ∑ h ∈ Finset.Icc 2 D, countGe l h := by
  have h1 := list_sum_eq_len_add_excessSum hl
  have h2 := sum_Icc_countGe_eq_sum hl (by omega) hle
  have hu : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hu, Finset.sum_insert (by simp), ns_countGe_one_eq_length hl] at h2
  omega

lemma fitBdry_k0_UV_le_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hk0 : ctx.k = 0)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    {h : ℕ} (hh : 1 ≤ h) (hpos : 1 ≤ layerW ctx.F h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤
        ctx.Δ + (countGe (a.drop w.W₁) U + countGe (b.drop (w.W₂ + ctx.X.card)) V - 1) := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  obtain ⟨x₁, hx₁S, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS hh hpos
  have hx₀d := ctx.hS x₀ hx₀S
  have hx₁d := ctx.hS x₁ hx₁S
  have hcancel := fitBdry_k0_shift_cancel hx₀d hx₁d hAn hBm
  have ha'U : countGe (a.drop w.W₁) U = countGe ctx.n U - x₀ - w.W₁ := by
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]; omega
  have hb'V : countGe (b.drop (w.W₂ + ctx.X.card)) V = countGe ctx.m V - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := by
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) V]; omega
  have hsumΔ := w.hsumΔ
  have hKcard := w.hK_card
  change layerW ctx.F h = countGe ctx.n U + countGe ctx.m V - ctx.d - 1 at hEq
  dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V ⊢
  exact ⟨U, V, hU1, hV1, by omega, by omega⟩

/-- Parameterized `k = 0, bothFit` LP-dual closure for any `(a, b) ∈ ctx.F` with `w.w_star + 2 ≤ s + t`
when a valid `(uD, vD)` at `ctx.D` pairs with either `2 ≤ vD ∧ ¬ Ma_{2..D-1}` or `2 ≤ uD ∧ ¬ Mb_{2..D-1}`. -/
theorem fitBdry_k0_bothFit_lp_close_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (hfitA : excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length ≤ w.K_star.card)
    (hfitB : excessSum (b.drop (w.W₂ + ctx.X.card)) + 2 * (b.drop (w.W₂ + ctx.X.card)).length ≤ w.K_star.card)
    (hst : w.w_star + 2 ≤ (a.drop w.W₁).length + (b.drop (w.W₂ + ctx.X.card)).length)
    {uD vD : ℕ} (huD1 : 1 ≤ uD) (hvD1 : 1 ≤ vD) (huvD : uD + vD = ctx.D + 1)
    (hWD_uv : layerW ctx.F ctx.D + w.w_star + 1 ≤
      ctx.Δ + countGe (a.drop w.W₁) uD + countGe (b.drop (w.W₂ + ctx.X.card)) vD)
    (hcert : (2 ≤ vD ∧ ¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
        layerW ctx.F h + (w.w_star + 1 - (a.drop w.W₁).length) ≤
          ctx.Δ + countGe (b.drop (w.W₂ + ctx.X.card)) h) ∨
      (2 ≤ uD ∧ ¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
        layerW ctx.F h + (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) ≤
          ctx.Δ + countGe (a.drop w.W₁) h)) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hw_le_Δ : w.w_star ≤ ctx.Δ := by have := w.hsumΔ; dsimp only [TrappedWitness.w_star]; omega
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  set a' := a.drop w.W₁
  set b' := b.drop (w.W₂ + ctx.X.card)
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha_val w.W₁ (by rw [List.length_drop] at hs_pos; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb_val (w.W₂ + ctx.X.card) (by rw [List.length_drop] at ht_pos; omega)
  set s := a'.length
  set t := b'.length
  set Sa := a'.sum
  set Sb := b'.sum
  have hSa_eq : Sa + s = excessSum a' + 2 * s := by have := list_sum_eq_len_add_excessSum ha'_val; omega
  have hSb_eq : Sb + t = excessSum b' + 2 * t := by have := list_sum_eq_len_add_excessSum hb'_val; omega
  have hs_le : s ≤ w.w_star := by omega
  have ht_le : t ≤ w.w_star := by omega
  have hSa_e : Sa + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have hsib := super_isolation_sib ha_val hb_val hArr w.hK w.hKs₁ (X := ctx.X) hs_pos hfitA
    dsimp only at hsib
    have hlen : (b'.drop (w.K_star.card + 1 - (excessSum a' + 2 * s))).length =
        t - (w.K_star.card + 1 - (excessSum a' + 2 * s)) := List.length_drop ..
    change excessSum (b'.drop (w.K_star.card + 1 - (excessSum a' + 2 * s))) +
      (b'.drop (w.K_star.card + 1 - (excessSum a' + 2 * s))).length ≤ ctx.H.edgeSet.ncard at hsib
    omega
  have hSb_e : Sb + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have hsib := super_isolation_sib_symm ha_val hb_val hArr w.hK w.hKs₁ (X := ctx.X) ht_pos hfitB
    dsimp only at hsib
    have hlen : (a'.drop (w.K_star.card + 1 - (excessSum b' + 2 * t))).length =
        s - (w.K_star.card + 1 - (excessSum b' + 2 * t)) := List.length_drop ..
    change excessSum (a'.drop (w.K_star.card + 1 - (excessSum b' + 2 * t))) +
      (a'.drop (w.K_star.card + 1 - (excessSum b' + 2 * t))).length ≤ ctx.H.edgeSet.ncard at hsib
    omega
  let J_low := (Finset.Icc 1 (ctx.D - 1)).filter (fun h =>
    ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
      1 ≤ countGe a' u0 + countGe b' v0 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe a' u0 + countGe b' v0)
  let J := insert ctx.D J_low
  have hD_not_low : ctx.D ∉ J_low := by simp only [J_low, Finset.mem_filter, Finset.mem_Icc]; omega
  have hJ_sub : J ⊆ Finset.Icc 1 ctx.D := fun h hh => by
    rcases Finset.mem_insert.mp hh with rfl | hlow
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hlow).1
      exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
  let u : ℕ → ℕ := fun h =>
    if h = ctx.D then uD else if hh : h ∈ J_low then (Finset.mem_filter.mp hh).2.choose else 0
  let v : ℕ → ℕ := fun h =>
    if h = ctx.D then vD else if hh : h ∈ J_low then (Finset.mem_filter.mp hh).2.choose_spec.choose else 0
  have huv_J : ∀ h ∈ J, 1 ≤ u h ∧ 1 ≤ v h ∧ u h + v h = h + 1 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe a' (u h) + countGe b' (v h) := fun h hh => by
    by_cases hD : h = ctx.D
    · subst hD; simp only [u, v, ↓reduceIte]; exact ⟨huD1, hvD1, huvD, hWD_uv⟩
    · have hlow : h ∈ J_low := (Finset.mem_insert.mp hh).resolve_left hD
      have hsp := (Finset.mem_filter.mp hlow).2.choose_spec.choose_spec
      simp only [u, v, if_neg hD, dif_pos hlow]
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2⟩
  let a1 : ℕ := max 1 (a'[0]'(by omega))
  let b1 : ℕ := max 1 (b'[0]'(by omega))
  have ha'_le : ∀ x ∈ a', x ≤ a1 := fun x hx => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0; exact le_max_right ..
    · exact le_trans (List.pairwise_iff_getElem.mp ha'_val.2.2 0 idx (by omega) hidx (by omega)) (le_max_right ..)
  have hb'_le : ∀ x ∈ b', x ≤ b1 := fun x hx => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : idx = 0
    · subst h0; exact le_max_right ..
    · exact le_trans (List.pairwise_iff_getElem.mp hb'_val.2.2 0 idx (by omega) hidx (by omega)) (le_max_right ..)
  have hcountA_gt : ∀ j, a1 < j → countGe a' j = 0 := fun j hj => by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro idx hm; have h1 := (Finset.mem_filter.mp hm).2
    have h2 := ha'_le a'[idx] (List.getElem_mem idx.isLt); omega
  have hcountB_gt : ∀ j, b1 < j → countGe b' j = 0 := fun j hj => by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro idx hm; have h1 := (Finset.mem_filter.mp hm).2
    have h2 := hb'_le b'[idx] (List.getElem_mem idx.isLt); omega
  let P : ℕ → ℕ := fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
  let Q : ℕ → ℕ := fun ℓ => (J.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
  let Ma : ℕ := (Finset.Icc 1 a1).sup (fun k => P k - k)
  let Mb : ℕ := (Finset.Icc 1 b1).sup (fun ℓ => Q ℓ - ℓ)
  have hJ_card_le : J.card ≤ ctx.D := by
    have hc := Finset.card_le_card hJ_sub; rw [Nat.card_Icc] at hc; omega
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
  have hP1Q1 : P 1 ≤ ctx.D - 1 ∧ Q 1 ≤ ctx.D - 1 := by
    rcases hcert with ⟨hvD2, hnotMa⟩ | ⟨huD2, hnotMb⟩
    · push Not at hnotMa
      obtain ⟨hA_bad, hhA_Icc, hhA_gt⟩ := hnotMa
      refine ⟨?_, ?_⟩
      · have hhA_1D : hA_bad ∈ Finset.Icc 1 ctx.D :=
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhA_Icc).1; omega,
            by have := (Finset.mem_Icc.mp hhA_Icc).2; omega⟩
        have hsub : J.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) ⊆ (Finset.Icc 1 ctx.D).erase hA_bad := fun h hh => by
          rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hu1⟩
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, hJ_sub hhJ⟩
          subst heq
          have hsp := huv_J h hhJ
          have hu_eq1 : u h = 1 := by omega
          have hv_eq : v h = h := by omega
          rw [hu_eq1, hv_eq, ns_countGe_one_eq_length ha'_val] at hsp
          dsimp only [s] at *; omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hhA_1D, Nat.card_Icc] at hc; change P 1 ≤ _ at hc; omega
      · have hsub : J.filter (fun h => 1 ≤ v h ∧ v h ≤ 1) ⊆ Finset.Icc 1 (ctx.D - 1) := fun h hh => by
          rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hv1⟩
          have hhI := Finset.mem_Icc.mp (hJ_sub hhJ)
          refine Finset.mem_Icc.mpr ⟨hhI.1, ?_⟩
          by_contra hgt; have heq : h = ctx.D := by omega
          subst heq; simp only [v, ↓reduceIte] at hv1; omega
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; change Q 1 ≤ _ at hc; omega
    · push Not at hnotMb
      obtain ⟨hB_bad, hhB_Icc, hhB_gt⟩ := hnotMb
      refine ⟨?_, ?_⟩
      · have hsub : J.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) ⊆ Finset.Icc 1 (ctx.D - 1) := fun h hh => by
          rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hu1⟩
          have hhI := Finset.mem_Icc.mp (hJ_sub hhJ)
          refine Finset.mem_Icc.mpr ⟨hhI.1, ?_⟩
          by_contra hgt; have heq : h = ctx.D := by omega
          subst heq; simp only [u, ↓reduceIte] at hu1; omega
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; change P 1 ≤ _ at hc; omega
      · have hhB_1D : hB_bad ∈ Finset.Icc 1 ctx.D :=
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhB_Icc).1; omega,
            by have := (Finset.mem_Icc.mp hhB_Icc).2; omega⟩
        have hsub : J.filter (fun h => 1 ≤ v h ∧ v h ≤ 1) ⊆ (Finset.Icc 1 ctx.D).erase hB_bad := fun h hh => by
          rcases Finset.mem_filter.mp hh with ⟨hhJ, _, hv1⟩
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, hJ_sub hhJ⟩
          subst heq
          have hsp := huv_J h hhJ
          have hv_eq1 : v h = 1 := by omega
          have hu_eq : u h = h := by omega
          rw [hv_eq1, hu_eq, ns_countGe_one_eq_length hb'_val] at hsp
          dsimp only [t] at *; omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hhB_1D, Nat.card_Icc] at hc; change Q 1 ≤ _ at hc; omega
  have hMa_le : Ma ≤ ctx.D - 2 := by
    refine Finset.sup_le (fun k hk => ?_)
    have hk1 := (Finset.mem_Icc.mp hk).1
    by_cases hk1eq : k = 1
    · subst hk1eq; omega
    · have hP_le : P k ≤ J.card := Finset.card_filter_le ..
      omega
  have hMb_le : Mb ≤ ctx.D - 2 := by
    refine Finset.sup_le (fun ℓ hℓ => ?_)
    have hℓ1 := (Finset.mem_Icc.mp hℓ).1
    by_cases hℓ1eq : ℓ = 1
    · subst hℓ1eq; omega
    · have hQ_le : Q ℓ ≤ J.card := Finset.card_filter_le ..
      omega
  let xA : ℕ → ℕ := fun j => if j = 0 then 0 else countGe a' j
  let xB : ℕ → ℕ := fun j => if j = 0 then 0 else countGe b' j
  have hsumA_le : ∑ h ∈ J, countGe a' (u h) ≤ Ma * s + Sa := by
    have heq1 : ∑ h ∈ J, countGe a' (u h) = ∑ h ∈ J, xA (u h) :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [xA]; rw [if_neg (by have := (huv_J h hh).1; omega)])
    rw [heq1, gap2_sum_x_at_u_eq (a1 := a1) J u
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val a' (by omega))
      (by simp [xA]) (fun j hj => by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt j hj)]
    have hstep1 := gap2_sum_P_le_excess_add_S (a1 := a1) (x := xA) P
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val a' (by omega))
      (by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt (a1 + 1) (by omega))
    have hstep2 := gap2_sum_excess_add_bad_le (a1 := a1) (M := Ma) (x := xA) (P := P)
      (fun k hk => Finset.le_sup (f := fun k => P k - k) hk)
      (fun k hk1 _ => by dsimp only [xA]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val a' (by omega))
      (by dsimp only [xA]; rw [if_neg (by omega)]; exact hcountA_gt (a1 + 1) (by omega))
    have hxA1 : xA 1 = s := by dsimp only [xA, s]; rw [if_neg (by omega), ns_countGe_one_eq_length ha'_val]
    have hSA_eq : ∑ j ∈ Finset.Icc 1 a1, xA j = Sa :=
      (Finset.sum_congr rfl (fun j hj => by dsimp only [xA]; rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)])).trans
        (sum_Icc_countGe_eq_sum ha'_val (le_max_left ..) ha'_le)
    rw [hxA1] at hstep2; rw [hSA_eq] at hstep1
    change ∑ k ∈ Finset.Icc 1 a1, P k * (xA k - xA (k + 1)) ≤ Ma * s + Sa
    omega
  have hsumB_le : ∑ h ∈ J, countGe b' (v h) ≤ Mb * t + Sb := by
    have heq1 : ∑ h ∈ J, countGe b' (v h) = ∑ h ∈ J, xB (v h) :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [xB]; rw [if_neg (by have := (huv_J h hh).2.1; omega)])
    rw [heq1, gap2_sum_x_at_u_eq (a1 := b1) J v
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val b' (by omega))
      (by simp [xB]) (fun j hj => by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt j hj)]
    have hstep1 := gap2_sum_P_le_excess_add_S (a1 := b1) (x := xB) Q
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val b' (by omega))
      (by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt (b1 + 1) (by omega))
    have hstep2 := gap2_sum_excess_add_bad_le (a1 := b1) (M := Mb) (x := xB) (P := Q)
      (fun k hk => Finset.le_sup (f := fun k => Q k - k) hk)
      (fun k hk1 _ => by dsimp only [xB]; rw [if_neg (by omega), if_neg (by omega)]; exact countGe_antitone_val b' (by omega))
      (by dsimp only [xB]; rw [if_neg (by omega)]; exact hcountB_gt (b1 + 1) (by omega))
    have hxB1 : xB 1 = t := by dsimp only [xB, t]; rw [if_neg (by omega), ns_countGe_one_eq_length hb'_val]
    have hSB_eq : ∑ j ∈ Finset.Icc 1 b1, xB j = Sb :=
      (Finset.sum_congr rfl (fun j hj => by dsimp only [xB]; rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)])).trans
        (sum_Icc_countGe_eq_sum hb'_val (le_max_left ..) hb'_le)
    rw [hxB1] at hstep2; rw [hSB_eq] at hstep1
    change ∑ k ∈ Finset.Icc 1 b1, Q k * (xB k - xB (k + 1)) ≤ Mb * t + Sb
    omega
  have hsum_J : (∑ h ∈ J, layerW ctx.F h) + J.card * w.w_star + J.card ≤
      J.card * ctx.Δ + (∑ h ∈ J, countGe a' (u h)) + ∑ h ∈ J, countGe b' (v h) := by
    have h1 := Finset.sum_le_sum (fun h hh => (huv_J h hh).2.2.2)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hout : ∀ h ∈ Finset.Icc 1 ctx.D \ J, layerW ctx.F h + w.w_star ≤ ctx.Δ := fun h hh => by
    rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotJ⟩
    have hneD : h ≠ ctx.D := fun heq => hnotJ (heq ▸ Finset.mem_insert_self ..)
    have hh_low : h ∈ Finset.Icc 1 (ctx.D - 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, by have := (Finset.mem_Icc.mp hhI).2; omega⟩
    have hnot_low : h ∉ J_low := fun hm => hnotJ (Finset.mem_insert_of_mem hm)
    by_cases hpos : 1 ≤ layerW ctx.F h
    · obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le_ab w hk0 hmem (Finset.mem_Icc.mp hh_low).1 hpos
      change layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe a' u0 + countGe b' v0 - 1) at hle
      by_cases hsum0 : countGe a' u0 + countGe b' v0 = 0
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
    · have hM1 : Ma + Mb ≤ 1 := by omega
      have hMt : Ma * s + Mb * t ≤ w.w_star := by
        calc Ma * s + Mb * t ≤ Ma * w.w_star + Mb * w.w_star :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hs_le) (Nat.mul_le_mul_left _ ht_le)
          _ = (Ma + Mb) * w.w_star := (Nat.add_mul ..).symm
          _ ≤ 1 * w.w_star := Nat.mul_le_mul_right _ hM1
          _ = w.w_star := one_mul _
      have h4w : 4 * w.w_star ≤ ctx.D * w.w_star := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hthm := gap2_thm33_tight hD5 hs_le ht_le hst (by omega) (by omega) hSa_e hSb_e hMa_le hMb_le (by omega)
      omega
  have hneed := ctx.hneed
  have he_tot := ctx.he_tot
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
  omega

/-- Parameterized `1 ≤ countGe a' ctx.D` `Mb` closure for any `(a, b) ∈ ctx.F`. -/
theorem fitBdry_k0_bothFit_Mb_xD_pos_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (hfitA : excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length ≤ w.K_star.card)
    (hfitB : excessSum (b.drop (w.W₂ + ctx.X.card)) + 2 * (b.drop (w.W₂ + ctx.X.card)).length ≤ w.K_star.card)
    (hMb : ∀ h ∈ Finset.Icc 2 ctx.D,
      layerW ctx.F h + (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) ≤
        ctx.Δ + countGe (a.drop w.W₁) h)
    (hxD1 : 1 ≤ countGe (a.drop w.W₁) ctx.D) :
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
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha_val w.W₁ (by rw [List.length_drop] at hs_pos; omega)
  have ht_le : b'.length ≤ w.w_star := by omega
  have h6xD : 6 * countGe a' ctx.D ≤ 2 * w.w_star + 1 := by
    rw [← hKcard]
    have hsum : a'.sum = a'.length + excessSum a' := list_sum_eq_len_add_excessSum ha'_val
    have hge : ctx.D * countGe a' ctx.D ≤ a'.sum := by
      have h1 : ∀ l : List ℕ, ctx.D * countGe l ctx.D ≤ l.sum := by
        intro l; induction l with
        | nil => simp [countGe]
        | cons x xs ih =>
          unfold countGe at ih ⊢; rw [List.filter_cons, List.sum_cons]
          by_cases hx : ctx.D ≤ x
          · simp only [decide_eq_true hx, ↓reduceIte, List.length_cons, Nat.mul_add, mul_one]; omega
          · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]; omega
      exact h1 a'
    have hlen : countGe a' ctx.D ≤ a'.length := by unfold countGe; exact List.length_filter_le ..
    have h5 : 5 * countGe a' ctx.D ≤ ctx.D * countGe a' ctx.D := Nat.mul_le_mul_right _ hD5
    omega
  obtain ⟨_, hdeg4, hdef, hsum_deg⟩ := fitBdry_K_deg_props ctx w.hK
  obtain ⟨U_dom, hUdom_sub, hUdom_dom, hUdom_card⟩ :=
    exists_dom_set_deg5 ctx.G w.K_star w.b_star hdeg4 hdef
  have ht_le_Udom : b'.length ≤ U_dom.card := by
    by_contra hlt; push Not at hlt
    have h0 := dominating_kills_top_star_symm (by omega) ctx.hdegG ha_val hb_val hArr
      w.hK w.hKs₁ ctx.hdegH hUdom_sub hUdom_dom hlt
    change countGe a' ctx.D = 0 at h0; omega
  have hdom : 1000000 * b'.length ≤ 417649 * (2 * w.w_star + 1) + 50421 * w.b_star := by
    rw [← hKcard]; exact le_trans (Nat.mul_le_mul_left _ ht_le_Udom) hUdom_card
  obtain ⟨U_pdom, hUp_sub, hUp_unc, hUp_card⟩ :=
    exists_partial_dom_set_deg5 ctx.G w.K_star w.b_star hsum_deg hxD1 (by rw [hKcard]; exact h6xD)
  have ht_le_Up : b'.length ≤ U_pdom.card := by
    by_contra hlt; push Not at hlt
    exact partial_dom_kills_top_star_red (by omega) ctx.hdegG ha_val hb_val hArr
      w.hKs₁ ctx.hdegH hUp_sub hlt hUp_unc
  have hpdom : 360 * b'.length + 360 * countGe a' ctx.D ≤
      149 * (2 * w.w_star + 1) + 48 * w.b_star + 360 := by
    rw [← hKcard]; have := Nat.mul_le_mul_left 360 ht_le_Up; omega
  obtain ⟨Z, z, hH₀_deg, _, hz2, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0 ≤ z h := fun h hh =>
    htau_all h hh (h - 1) 0 (by omega) (Or.inr (Or.inl rfl))
  obtain ⟨S_lo_in, S_hi_in, z2_eff, Z_hi_eff, S_H_extra, B_hi,
      hsum_a', hz_sum, hpack, hmax, hBhi⟩ :=
    fitBdry_pack_a'_combined_ab w hmem ht_pos ht_le Z z hH₀_deg hz2 htau hhit_le_z
  change (∑ h ∈ Finset.Icc 2 ctx.D, countGe a' h) =
    S_lo_in + S_hi_in + countGe a' ctx.D + S_H_extra at hsum_a'
  change (ctx.D / 2 + 1) * S_lo_in + (ctx.D / 2 - 1) * (S_hi_in + countGe a' ctx.D) ≤
    (ctx.D / 2 - 1) * (w.w_star + 1 + (w.w_star + 1 - b'.length) + w.b_star + z2_eff) at hpack
  change S_hi_in ≤ (ctx.D - 1 - ctx.D / 2) * (w.w_star + 1 - b'.length) + B_hi + Z_hi_eff at hmax
  have harith := fitBdry_k0_bothFit_yD_pos_arith hD5 (by omega) hKb.1 hDb_par (by omega)
    ht_pos ht_le hxD1 h6xD hdom hpdom hpack hmax hBhi
  clear hUdom_card hdom hpdom hpack hmax
  have hsum_2D : ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h ≤
      (ctx.D - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
    have h1 := Finset.sum_le_sum hMb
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

/-- Complete closure of `fitBdry_k0_bothFit_Mb_close`:
dispatches `W_D + w* ≤ Δ` and `2 ≤ V` via `fitBdry_k0_bothFit_lp_close`, `1 ≤ countGe w.a' D` via
`fitBdry_k0_bothFit_Mb_xD_pos`, `b₁.length ≤ W₂ + X` via `fitBdry_k0_bothFit_Mb_WD_small`,
`1 ≤ countGe w.a D` via `fitBdry_k0_bothFit_Mb_xD_zero_ab`, and `countGe w.a D = 0` via the
achieving `(D, 1)` shift `(a₁, b₁)` (`peelDrop_M1_red_tight` when `a₁'` does not fit;
`lp_close_ab` / `Mb_xD_pos_ab` / `Mb_xD_zero_ab` when `a₁'` fits). -/
theorem fitBdry_k0_bothFit_Mb_close_pub (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hWD1 : 1 ≤ layerW ctx.F ctx.D) (hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ)
    (hnot_Ma : ¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h)
    (hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h) :
    ctx.Goal := by
  have hk0 : ctx.k = 0 := htop.hk0
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hsumΔ := w.hsumΔ
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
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
    by_cases hV_ge2 : 2 ≤ V
    · refine fitBdry_k0_bothFit_lp_close w hk0 hfitA hfitB
        (Or.inr (Or.inr (Or.inl ⟨hnot_Ma, U, V, hU1, hV_ge2, by omega, ?_⟩)))
      dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hWD_out hKcard ⊢
      omega
    · have hV_eq1 : V = 1 := by omega
      have hU_eqD : U = ctx.D := by omega
      subst hV_eq1; subst hU_eqD
      rw [ns_countGe_one_eq_length w.hb'] at hb'V
      by_cases hxD_pos : 1 ≤ countGe w.a' ctx.D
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
          intro hnil
          have hlen : a₁.length = 0 := by rw [hnil]; simp
          have hcg : countGe ctx.n ctx.D ≤ ctx.n.length := by
            rw [← ns_countGe_one_eq_length ctx.hn]; exact countGe_antitone_val ctx.n (by omega)
          rw [List.length_drop] at hlen; omega
        have hb₁_ne : b₁ ≠ [] := by
          intro hnil
          have hlen : b₁.length = 0 := by rw [hnil]; simp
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
          · -- `countGe w.a ctx.D = 0` and `w.W₂ + ctx.X.card < b₁.length` and `1 ≤ countGe a₁ ctx.D`:
            have hx₁_lt_x₀ : x₁ < x₀ := by omega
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
            · -- `(a₁, b₁)` is `bothFit`!
              have hArr₁ := ctx.hG (a₁, b₁) hmem₁
              have ha₁'_cgD : countGe a₁' ctx.D = countGe a₁ ctx.D - w.W₁ :=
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
                      have ht1_le : b₁'.length ≤ w.w_star := by omega
                      omega
                    · exact hMb₁ h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
                        by have := (Finset.mem_Icc.mp hh).2; omega⟩)
                  exact fitBdry_k0_bothFit_Mb_xD_pos_ab w hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hMb₁_full hxD1_pos
                · have hMb_D₁ : layerW ctx.F ctx.D + (w.W₁ + (w.w_star + 1 - b₁'.length)) ≤
                      ctx.Δ + countGe a₁ ctx.D := by
                    have ht1_le : b₁'.length ≤ w.w_star := by omega
                    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hb₁'_len ⊢
                    omega
                  exact fitBdry_k0_bothFit_Mb_xD_zero_ab w hmem₁ hb₁'_pos hfitB₁ hMb₁ hMb_D₁
                    (by change countGe a₁' ctx.D = 0; omega) (by omega)
              · exact fitBdry_k0_bothFit_lp_close_ab w hk0 hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hst₁
                  (uD := ctx.D) (vD := 1) (by omega) le_rfl (by omega) hUD1
                  (Or.inr ⟨by omega, hMb₁⟩)
            · -- `a₁'` does NOT fit in `w.K_star`: `peelDrop_M1_red_tight` on `(a₁, b₁)` + `hMb` on `w`!
              have hArr₁ := ctx.hG (a₁, b₁) hmem₁
              have hpeel := peelDrop_M1_red_tight (D := ctx.D) ha₁_val hb₁_val hArr₁ w.hK w.hKs₁
                (X := ctx.X) (by dsimp only [TrappedWitness.W₂] at hb₁_small; omega)
                (by change w.K_star.card < 2 * a₁'.length + excessSum a₁'; omega)
              dsimp only at hpeel
              change 2 * a₁'.length + excessSum a₁' + 2 * (b₁'.length - 1) +
                (∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0) ≤
                w.K_star.card + 2 * ctx.H.edgeSet.ncard at hpeel
              have hlen_sum_eq : a₁'.length + b₁'.length = w.a'.length + w.b'.length := by
                have hx₀d := ctx.hS x₀ hx₀S
                have hx₁d := ctx.hS x₁ hx₁S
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
              have htot2 : 2 * (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) ≤
                  2 * (ctx.D * ctx.Δ) + 1 + 2 * ctx.H.edgeSet.ncard := by omega
              have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
                  ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by omega
              have hneed := ctx.hneed
              have he_tot := ctx.he_tot
              change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
              change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
              omega

end Erdos561
