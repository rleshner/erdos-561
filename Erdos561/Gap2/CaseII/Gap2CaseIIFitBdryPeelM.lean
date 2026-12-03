module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigCore
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryM1
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryPeelBase

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable def eBZi {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {G' : SimpleGraph (Fin ctx.N)} (cB : (starForestL w.b).Copy G')
    (Z_B : Finset (Fin ctx.N)) (i : Fin w.b.length) : Finset (Sym2 (Fin ctx.N)) :=
  if cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B then
    ((Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∉ Z_B)).image
      (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)))
  else ∅

private lemma fitBdry_blue_star_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (Z Z_R Z_B : Finset (Fin ctx.N)) (S_e S_b E_bdry : Finset (Sym2 (Fin ctx.N)))
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZB_eq : Z_B = Z \ Z_R)
    (hE_bdry_eq : E_bdry = (deleteVertsEdges ctx.H Z).edgeFinset.filter (fun e => ∃ x ∈ w.K_star, x ∈ e))
    (hSb_sub_Se : S_b ⊆ S_e) (hSb_sub : S_b ⊆ E_bdry)
    (cB : (starForestL w.b).Copy (ctx.G \ redGraph_fbm ctx.G w.Ks₁ ctx.H Z_R S_e))
    (J_rem J_K J_ZB : Finset (Fin w.b.length))
    (hJK_def : J_K = J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∨
      (cB ⟨i, 0⟩ ∉ Z_B ∧ ∃ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∈ w.K_star)))
    (hJZB_def : J_ZB = (J_rem \ J_K).filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z_B))
    (hedge_H : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ cB ⟨i, 0⟩ ∉ Z_R ∧ cB ⟨i, l.succ⟩ ∉ Z_R ∧
        s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∉ S_e) :
    2 * J_K.card + 2 * J_ZB.card + ∑ i ∈ J_K, (w.b[i] - 1) ≤
      w.K_star.card + (E_bdry.card - S_b.card) + (∑ i ∈ J_K, (eBZi w cB Z_B i).card) + 2 * Z_B.card := by
  let E_bZ_i := eBZi w cB Z_B
  set H₀ := deleteVertsEdges ctx.H Z
  let V_K : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ w.K_star
  let E_b_i : Fin w.b.length → Finset (Sym2 (Fin ctx.N)) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).image (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩))) ∩ (E_bdry \ S_b)
  let V_ZB : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ Z_B
  have hJK_per : ∀ i ∈ J_K, w.b[i] + 1 ≤ (V_K i).card + (E_b_i i).card + (E_bZ_i i).card + 2 * (V_ZB i).card := by
    intro i hi
    rw [hJK_def] at hi
    have hi_rem := (Finset.mem_filter.mp hi).1
    have hcase := (Finset.mem_filter.mp hi).2
    have hleaf_inj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
      fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
    have hedge_inj : Function.Injective (fun l : Fin w.b[i] => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)) := by
      intro l₁ l₂ heq
      dsimp only at heq
      have hmem : cB ⟨i, l₁.succ⟩ ∈ s(cB ⟨i, 0⟩, cB ⟨i, l₂.succ⟩) := by
        rw [← heq]; exact Sym2.mem_mk_right ..
      rcases Sym2.mem_iff.mp hmem with h0 | h1
      · exact absurd (eq_of_heq (Sigma.ext_iff.mp (cB.injective h0)).2) (Fin.succ_ne_zero _)
      · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h1)).2)
    by_cases hcK : cB ⟨i, 0⟩ ∈ w.K_star
    · let L_K := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
      let L_ZB := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ Z_B)
      let L_b := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∉ Z_B)
      have hLcov : w.b[i] ≤ L_K.card + L_ZB.card + L_b.card := by
        have hsub : (Finset.univ : Finset (Fin w.b[i])) ⊆ L_K ∪ L_ZB ∪ L_b := by
          intro l _; simp only [Finset.mem_union, Finset.mem_filter, L_K, L_ZB, L_b]; tauto
        calc w.b[i] = (Finset.univ : Finset (Fin w.b[i])).card := by simp
          _ ≤ (L_K ∪ L_ZB ∪ L_b).card := Finset.card_le_card hsub
          _ ≤ (L_K ∪ L_ZB).card + L_b.card := Finset.card_union_le ..
          _ ≤ L_K.card + L_ZB.card + L_b.card := Nat.add_le_add_right (Finset.card_union_le ..) _
      have hLK_le : L_K.card + 1 ≤ (V_K i).card := by
        have hsub : insert (cB ⟨i, 0⟩) (L_K.image (fun l => cB ⟨i, l.succ⟩)) ⊆ V_K i := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcK⟩
          · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp hl).2⟩
        have hnotm : cB ⟨i, 0⟩ ∉ L_K.image (fun l => cB ⟨i, l.succ⟩) := by
          rintro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
          exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotm, Finset.card_image_of_injective _ hleaf_inj] at hc; omega
      have hLZB_le : L_ZB.card ≤ (V_ZB i).card := by
        have hsub : L_ZB.image (fun l => cB ⟨i, l.succ⟩) ⊆ V_ZB i := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hl).2.2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hleaf_inj] at hc; exact hc
      by_cases hcZB : cB ⟨i, 0⟩ ∈ Z_B
      · have hLb_eq : L_b.card = (E_bZ_i i).card := by
          dsimp only [E_bZ_i, eBZi]; rw [if_pos ⟨hcK, hcZB⟩]
          exact (Finset.card_image_of_injective _ hedge_inj).symm
        omega
      · have hLb_le : L_b.card ≤ (E_b_i i).card := by
          have hsub : L_b.image (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)) ⊆ E_b_i i := fun e he => by
            rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
            have ⟨hnotK, hnotZBl⟩ := (Finset.mem_filter.mp hl).2
            obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H i hi_rem l (fun h => hnotK h.2)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hcZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => hnotZBl (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
            have hmemE : s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_bdry := by
              rw [hE_bdry_eq]
              exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hH0, ⟨cB ⟨i, 0⟩, hcK, Sym2.mem_mk_left ..⟩⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hmemE, fun hm => hnSe (hSb_sub_Se hm)⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hedge_inj] at hc; exact hc
        omega
    · rcases hcase with hK | ⟨hc_notZB, l_K, hlK⟩
      · exact absurd hK hcK
      · have hVK_pos : 1 ≤ (V_K i).card := Finset.card_pos.mpr ⟨cB ⟨i, l_K.succ⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l_K.succ, Finset.mem_univ _, rfl⟩, hlK⟩⟩
        let L_ZB := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ Z_B)
        let L_H0 := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ Z_B)
        have hLcov : w.b[i] ≤ L_ZB.card + L_H0.card := by
          have hsub : (Finset.univ : Finset (Fin w.b[i])) ⊆ L_ZB ∪ L_H0 := by
            intro l _; simp only [Finset.mem_union, Finset.mem_filter, L_ZB, L_H0]; tauto
          calc w.b[i] = (Finset.univ : Finset (Fin w.b[i])).card := by simp
            _ ≤ (L_ZB ∪ L_H0).card := Finset.card_le_card hsub
            _ ≤ L_ZB.card + L_H0.card := Finset.card_union_le ..
        have hLZB_le : L_ZB.card ≤ (V_ZB i).card := by
          have hsub : L_ZB.image (fun l => cB ⟨i, l.succ⟩) ⊆ V_ZB i := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp hl).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj] at hc; exact hc
        have hLH0_le1 : L_H0.card ≤ 1 := by
          have hsub : L_H0.image (fun l => cB ⟨i, l.succ⟩) ⊆ H₀.neighborFinset (cB ⟨i, 0⟩) := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
            obtain ⟨hH, h0nR, hlnR, _⟩ := hedge_H i hi_rem l (fun h => hcK h.1)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hc_notZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => (Finset.mem_filter.mp hl).2 (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            exact (mem_neighborFinset ..).mpr ⟨hH, h0nZ, hlnZ⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj, H₀.card_neighborFinset_eq_degree] at hc
          exact le_trans hc (hH₀_deg (cB ⟨i, 0⟩))
        by_cases hlK_ZB : cB ⟨i, l_K.succ⟩ ∈ Z_B
        · have hVZB_pos : 1 ≤ (V_ZB i).card := Finset.card_pos.mpr ⟨cB ⟨i, l_K.succ⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l_K.succ, Finset.mem_univ _, rfl⟩, hlK_ZB⟩⟩
          omega
        · have hEb_pos : 1 ≤ (E_b_i i).card := by
            refine Finset.card_pos.mpr ⟨s(cB ⟨i, 0⟩, cB ⟨i, l_K.succ⟩), Finset.mem_inter.mpr
              ⟨Finset.mem_image.mpr ⟨l_K, Finset.mem_univ _, rfl⟩, ?_⟩⟩
            obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H i hi_rem l_K (fun h => hcK h.1)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hc_notZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l_K.succ⟩ ∉ Z := fun h => hlK_ZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l_K.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
            have hmemE : s(cB ⟨i, 0⟩, cB ⟨i, l_K.succ⟩) ∈ E_bdry := by
              rw [hE_bdry_eq]
              exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hH0, ⟨cB ⟨i, l_K.succ⟩, hlK, Sym2.mem_mk_right ..⟩⟩
            exact Finset.mem_sdiff.mpr ⟨hmemE, fun hm => hnSe (hSb_sub_Se hm)⟩
          omega
  have hsum_VK : ∑ i ∈ J_K, (V_K i).card ≤ w.K_star.card := by
    have hd : (J_K : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_K i₁) (V_K i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    rw [← Finset.card_biUnion hd]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_Eb : ∑ i ∈ J_K, (E_b_i i).card ≤ E_bdry.card - S_b.card := by
    have hd : (J_K : Set (Fin w.b.length)).PairwiseDisjoint E_b_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (E_b_i i₁) (E_b_i i₂)
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      have hm : cB ⟨i₁, 0⟩ ∈ s(cB ⟨i₂, 0⟩, cB ⟨i₂, l₂.succ⟩) := by rw [heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hm with h | h <;> exact hne (congrArg Sigma.fst (cB.injective h))
    rw [← Finset.card_biUnion hd]
    have hle : (J_K.biUnion E_b_i).card ≤ (E_bdry \ S_b).card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hs := Finset.card_sdiff_add_card_eq_card hSb_sub
    omega
  have hd_K_ZB : Disjoint J_K J_ZB := by
    rw [hJZB_def]; exact Finset.disjoint_of_subset_right (Finset.filter_subset ..) Finset.disjoint_sdiff
  have hsum_VZB : J_ZB.card + ∑ i ∈ J_K, (V_ZB i).card ≤ Z_B.card := by
    have hd : ((J_K ∪ J_ZB : Finset (Fin w.b.length)) : Set (Fin w.b.length)).PairwiseDisjoint V_ZB := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_ZB i₁) (V_ZB i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    have h1 : J_ZB.card ≤ ∑ i ∈ J_ZB, (V_ZB i).card := by
      calc J_ZB.card = ∑ _ ∈ J_ZB, 1 := by simp
        _ ≤ ∑ i ∈ J_ZB, (V_ZB i).card := Finset.sum_le_sum (fun i hi => by
            rw [hJZB_def] at hi
            obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hi).2
            exact Finset.card_pos.mpr ⟨cB ⟨i, l⟩, Finset.mem_inter.mpr
              ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hl⟩⟩)
    have h2 : ∑ i ∈ J_K ∪ J_ZB, (V_ZB i).card ≤ Z_B.card := by
      rw [← Finset.card_biUnion hd]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    rw [Finset.sum_union hd_K_ZB] at h2; omega
  have h1 : ∑ i ∈ J_K, (w.b[i] + 1) = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by
    have : ∀ i ∈ J_K, w.b[i] + 1 = 2 + (w.b[i] - 1) := fun i _ => by
      have hpos : 1 ≤ w.b[i] := w.hb.2.1 _ (List.getElem_mem _); omega
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ i ∈ J_K, (w.b[i] + 1) ≤
      (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (E_b_i i).card) +
      (∑ i ∈ J_K, (E_bZ_i i).card) + 2 * (∑ i ∈ J_K, (V_ZB i).card) := by
    calc ∑ i ∈ J_K, (w.b[i] + 1)
        ≤ ∑ i ∈ J_K, ((V_K i).card + (E_b_i i).card + (E_bZ_i i).card + 2 * (V_ZB i).card) :=
          Finset.sum_le_sum hJK_per
      _ = (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (E_b_i i).card) +
          (∑ i ∈ J_K, (E_bZ_i i).card) + 2 * (∑ i ∈ J_K, (V_ZB i).card) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [E_bZ_i] at h2
  omega

private lemma fitBdry_bZ_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (Z Z_K Z_RK Z_R Z_B : Finset (Fin ctx.N)) (S_e E_bdry : Finset (Sym2 (Fin ctx.N)))
    (hZ_ge2 : ∀ u ∈ Z, 2 ≤ ctx.H.degree u)
    (hZK_eq : Z_K = Z ∩ w.K_star) (hZRK_sub : Z_RK ⊆ Z_K)
    (hZRK_sub_ZR : Z_RK ⊆ Z_R) (hZB_eq : Z_B = Z \ Z_R)
    (hE_bdry_eq : E_bdry = (deleteVertsEdges ctx.H Z).edgeFinset.filter (fun e => ∃ x ∈ w.K_star, x ∈ e))
    (cB : (starForestL w.b).Copy (ctx.G \ redGraph_fbm ctx.G w.Ks₁ ctx.H Z_R S_e))
    (J_rem J_K : Finset (Fin w.b.length))
    (hJK_sub : J_K ⊆ J_rem)
    (hedge_H : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ cB ⟨i, 0⟩ ∉ Z_R ∧ cB ⟨i, l.succ⟩ ∉ Z_R ∧
        s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∉ S_e) :
    (∑ i ∈ J_K, (eBZi w cB Z_B i).card) + E_bdry.card + 2 * Z_RK.card ≤ w.b_star := by
  set H₀ := deleteVertsEdges ctx.H Z
  have hdeg_sum_le : ∑ x ∈ w.K_star, ctx.H.degree x ≤ w.b_star := by
    calc ∑ x ∈ w.K_star, ctx.H.degree x
        ≤ ∑ x ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree x := Finset.sum_le_sum (fun x _ => by
          rw [← ctx.H.card_neighborFinset_eq_degree, ← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun y hy => (mem_neighborFinset ..).mpr
            (deleteVertsEdges_le _ _ ((mem_neighborFinset ..).mp hy))))
      _ ≤ w.b_star := w.hbstar_deg
  have h1 : 2 * Z_RK.card ≤ ∑ x ∈ Z_RK, ctx.H.degree x := by
    calc 2 * Z_RK.card = ∑ _ ∈ Z_RK, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ Z_RK, ctx.H.degree x :=
          Finset.sum_le_sum (fun x hx => hZ_ge2 x (Finset.mem_inter.mp (hZK_eq ▸ hZRK_sub hx)).1)
  have h2 : E_bdry.card ≤ ∑ x ∈ w.K_star \ Z, ctx.H.degree x := by
    have hsub : E_bdry ⊆ (w.K_star \ Z).biUnion (fun x =>
        (ctx.H.neighborFinset x).image (fun y => s(x, y))) := by
      intro e he
      rw [hE_bdry_eq] at he
      induction e using Sym2.ind with | _ u v =>
        rcases Finset.mem_filter.mp he with ⟨heH0, x, hxK, hxe⟩
        have hH0 : H₀.Adj u v := mem_edgeFinset.mp heH0
        rcases Sym2.mem_iff.mp hxe with hxu | hxv
        · subst hxu
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxK, hH0.2.1⟩,
            Finset.mem_image.mpr ⟨v, (mem_neighborFinset ..).mpr hH0.1, rfl⟩⟩
        · subst hxv
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxK, hH0.2.2⟩,
            Finset.mem_image.mpr ⟨u, (mem_neighborFinset ..).mpr hH0.1.symm, Sym2.eq_swap⟩⟩
    calc E_bdry.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ w.K_star \ Z, ((ctx.H.neighborFinset x).image (fun y => s(x, y))).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ w.K_star \ Z, (ctx.H.neighborFinset x).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ∑ x ∈ w.K_star \ Z, ctx.H.degree x :=
          Finset.sum_congr rfl (fun x _ => ctx.H.card_neighborFinset_eq_degree x)
  have h3 : ∑ i ∈ J_K, (eBZi w cB Z_B i).card ≤ ∑ x ∈ Z_K \ Z_RK, ctx.H.degree x := by
    let J_KZ := J_K.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B)
    have hsum_eq : ∑ i ∈ J_K, (eBZi w cB Z_B i).card = ∑ i ∈ J_KZ, (eBZi w cB Z_B i).card := by
      rw [← Finset.sum_filter_add_sum_filter_not J_K (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B)]
      have h0 : ∑ i ∈ J_K.filter (fun i => ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B)), (eBZi w cB Z_B i).card = 0 :=
        Finset.sum_eq_zero (fun i hi => by dsimp only [eBZi]; rw [if_neg (Finset.mem_filter.mp hi).2]; simp)
      rw [h0, add_zero]
    rw [hsum_eq]
    have hinj_c : Set.InjOn (fun i : Fin w.b.length => cB ⟨i, 0⟩) (J_KZ : Set (Fin w.b.length)) :=
      fun _ _ _ _ h => congrArg Sigma.fst (cB.injective h)
    have hmaps : J_KZ.image (fun i => cB ⟨i, 0⟩) ⊆ Z_K \ Z_RK := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with ⟨hcK, hcZB⟩
      rw [hZB_eq] at hcZB
      exact Finset.mem_sdiff.mpr ⟨hZK_eq ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hcZB).1, hcK⟩,
        fun hm => (Finset.mem_sdiff.mp hcZB).2 (hZRK_sub_ZR hm)⟩
    have hper_deg : ∀ i ∈ J_KZ, (eBZi w cB Z_B i).card ≤ ctx.H.degree (cB ⟨i, 0⟩) := fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨hiJK, hcK, hcZB⟩
      have hi_rem := hJK_sub hiJK
      dsimp only [eBZi]; rw [if_pos ⟨hcK, hcZB⟩]
      rw [← ctx.H.card_neighborFinset_eq_degree]
      refine le_trans Finset.card_image_le ?_
      have hleaf_inj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      rw [← Finset.card_image_of_injective _ hleaf_inj]
      refine Finset.card_le_card (fun y hy => ?_)
      rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
      have hnotK := (Finset.mem_filter.mp hl).2.1
      exact (mem_neighborFinset ..).mpr (hedge_H i hi_rem l (fun h => hnotK h.2)).1
    calc ∑ i ∈ J_KZ, (eBZi w cB Z_B i).card
        ≤ ∑ i ∈ J_KZ, ctx.H.degree (cB ⟨i, 0⟩) := Finset.sum_le_sum hper_deg
      _ = ∑ x ∈ J_KZ.image (fun i => cB ⟨i, 0⟩), ctx.H.degree x :=
          (Finset.sum_image (f := fun x => ctx.H.degree x) hinj_c).symm
      _ ≤ ∑ x ∈ Z_K \ Z_RK, ctx.H.degree x := Finset.sum_le_sum_of_subset hmaps
  have hd12 : Disjoint Z_RK (w.K_star \ Z) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (hZK_eq ▸ hZRK_sub h1)).1
  have hd13 : Disjoint Z_RK (Z_K \ Z_RK) := Finset.disjoint_sdiff
  have hd23 : Disjoint (w.K_star \ Z) (Z_K \ Z_RK) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (hZK_eq ▸ (Finset.mem_sdiff.mp h2).1)).1
  have hsub_K : Z_RK ∪ (w.K_star \ Z) ∪ (Z_K \ Z_RK) ⊆ w.K_star := by
    refine Finset.union_subset (Finset.union_subset ?_ Finset.sdiff_subset) ?_
    · intro x hx; exact (Finset.mem_inter.mp (hZK_eq ▸ hZRK_sub hx)).2
    · intro x hx; exact (Finset.mem_inter.mp (hZK_eq ▸ (Finset.mem_sdiff.mp hx).1)).2
  have hsum_all := Finset.sum_le_sum_of_subset (f := fun x => ctx.H.degree x) hsub_K
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), Finset.sum_union hd12] at hsum_all
  linarith

private lemma fitBdry_blue_accounting {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 ctx.D)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZ_ge2 : ∀ u ∈ Z, 2 ≤ ctx.H.degree u)
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (hs_pos : 1 ≤ w.a'.length)
    (hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + (deleteVertsEdges ctx.H Z).edgeSet.ncard) :
    ∃ b_Z E_b S_bc : ℕ,
      S_bc ≤ E_b ∧
      (b_Z = 0 ∨ (b_Z + E_b + 2 * (w.a'.length - 1) ≤ w.b_star ∧ S_bc = 0)) ∧
      2 * (w.a'.length + w.b'.length - 1) + (∑ h ∈ T_fb, (countGe w.b' h - z h)) + E_b ≤
        2 * w.w_star + 1 + 2 * ((deleteVertsEdges ctx.H Z).edgeSet.ncard + Z.card) + b_Z + S_bc := by
  have hKcard := w.hK_card
  set s := w.a'.length
  set H₀ := deleteVertsEdges ctx.H Z
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set E_bdry := H₀.edgeFinset.filter (fun e => ∃ x ∈ w.K_star, x ∈ e)
  set E_int := H₀.edgeFinset \ E_bdry
  have hE_part : E_int.card + E_bdry.card = H₀.edgeSet.ncard := by
    rw [← edgeFinset_card_eq_ncard_fbm H₀]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  set Z_K := Z ∩ w.K_star
  set Z_out := Z \ w.K_star
  have hZ_part : Z_K.card + Z_out.card = Z.card := by
    have h1 : Z_K = Z \ Z_out := by ext x; simp [Z_K, Z_out]
    have := Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset (s := Z) (t := w.K_star))
    rw [← h1] at this; exact this
  obtain ⟨Z_RK, hZRK_sub, hZRK_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right (s - 1) Z_K.card)
  have hrem_out : min (s - 1 - Z_RK.card) Z_out.card ≤ Z_out.card := Nat.min_le_right ..
  obtain ⟨Z_Ro, hZRo_sub, hZRo_card⟩ := Finset.exists_subset_card_eq hrem_out
  have hd_ZR : Disjoint Z_RK Z_Ro := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp (hZRo_sub h2)).2 (Finset.mem_inter.mp (hZRK_sub h1)).2
  set Z_R := Z_RK ∪ Z_Ro
  have hZR_sub : Z_R ⊆ Z :=
    Finset.union_subset (Finset.Subset.trans hZRK_sub Finset.inter_subset_left)
      (Finset.Subset.trans hZRo_sub Finset.sdiff_subset)
  have hZR_card : Z_R.card = Z_RK.card + Z_Ro.card := Finset.card_union_of_disjoint hd_ZR
  have hrem1 : min (s - 1 - Z_R.card) E_int.card ≤ E_int.card := Nat.min_le_right ..
  obtain ⟨S_int, hSint_sub, hSint_card⟩ := Finset.exists_subset_card_eq hrem1
  have hrem2 : s - 1 - Z_R.card - S_int.card ≤ E_bdry.card := by omega
  obtain ⟨S_b, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq hrem2
  have hd_S : Disjoint S_int S_b := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_sdiff.mp (hSint_sub h1)).2 (hSb_sub h2)
  set S_e := S_int ∪ S_b
  have hSe_card : S_e.card = S_int.card + S_b.card := Finset.card_union_of_disjoint hd_S
  have htot_R : Z_R.card + S_e.card = s - 1 := by omega
  obtain ⟨cB⟩ := fitBdry_red_gives_blue w Z_R S_e (le_of_eq htot_R)
  set R := redGraph_fbm ctx.G w.Ks₁ ctx.H Z_R S_e
  set Z_B := Z \ Z_R
  have hZB_card : Z_B.card + Z_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hZR_sub
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  set J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ ctx.X.card := stars_touching_le_card cB ctx.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => ctx.G.Adj u v ∧ ∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    have hadj : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    exact ⟨l, hadj, K, hK, h0, hl⟩
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have h1 : J_rem.card + (J_X ∪ J_K2).card = w.b.length := by
      simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    have h2 := Finset.card_union_le J_X J_K2
    have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
    omega
  have hedge_H_of_not_inK : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ cB ⟨i, 0⟩ ∉ Z_R ∧ cB ⟨i, l.succ⟩ ∉ Z_R ∧
        s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∉ S_e := by
    intro i hi l hnotK
    have hnotu := (Finset.mem_sdiff.mp hi).2
    have hnotX : ∀ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∉ ctx.X := fun l' hm =>
      hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hm⟩))
    have hnotK2 : ∀ K ∈ Ks₂, ∀ l' : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K) :=
      fun K hK l' h => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l', h⟩))
    have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hHadj : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hadj.1, fun K hKm hK2 => ?_⟩,
        hnotX 0, hnotX l.succ⟩
      by_cases hKe : K = w.K_star
      · exact hnotK (hKe ▸ hK2)
      · by_cases hK1 : K ∈ w.Ks₁
        · exact hadj.2 (Or.inl ⟨hadj.1, K, hK1, hK2.1, hK2.2⟩)
        · exact hnotK2 K (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩) l hK2
    exact ⟨hHadj, fun h0 => hadj.2 (Or.inr (Or.inl ⟨hHadj, Or.inl h0⟩)),
      fun hl => hadj.2 (Or.inr (Or.inl ⟨hHadj, Or.inr hl⟩)),
      fun hs => hadj.2 (Or.inr (Or.inr ⟨hHadj, hs⟩))⟩
  set J_K := J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∨
    (cB ⟨i, 0⟩ ∉ Z_B ∧ ∃ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∈ w.K_star))
  set J_ZB := (J_rem \ J_K).filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z_B)
  set J_good := (J_rem \ J_K) \ J_ZB
  have hd_K_ZB : Disjoint J_K J_ZB :=
    Finset.disjoint_of_subset_right (Finset.filter_subset ..) Finset.disjoint_sdiff
  have hd_KZB_g : Disjoint (J_K ∪ J_ZB) J_good := by
    rw [Finset.disjoint_left]; intro i hi hg
    have hg1 := Finset.mem_sdiff.mp hg
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact (Finset.mem_sdiff.mp hg1.1).2 h1
    · exact hg1.2 h2
  have hpart_rem : J_rem = J_K ∪ J_ZB ∪ J_good := by
    have h1 : J_K ⊆ J_rem := Finset.filter_subset ..
    have h2 : J_ZB ⊆ J_rem \ J_K := Finset.filter_subset ..
    ext i; constructor
    · intro hi
      by_cases hK : i ∈ J_K
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hK)
      · by_cases hZB : i ∈ J_ZB
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hZB)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hi, hK⟩, hZB⟩)
    · intro hi
      rcases Finset.mem_union.mp hi with h12 | hg
      · rcases Finset.mem_union.mp h12 with hK | hZB
        · exact h1 hK
        · exact (Finset.mem_sdiff.mp (h2 hZB)).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg).1).1
  have hrem_card : J_rem.card = J_K.card + J_ZB.card + J_good.card := by
    rw [hpart_rem, Finset.card_union_of_disjoint hd_KZB_g, Finset.card_union_of_disjoint hd_K_ZB]
  have hJgood_edge : ∀ i ∈ J_good, w.b[i] = 1 ∧
      ∀ l : Fin w.b[i], s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int \ S_int := by
    intro i hi
    have hi_rem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
    have hnotJK := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
    have hnotJZB := (Finset.mem_sdiff.mp hi).2
    have hc_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun h => hnotJK (Finset.mem_filter.mpr ⟨hi_rem, Or.inl h⟩)
    have hnotZB : ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∉ Z_B := fun l hl =>
      hnotJZB (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi_rem, hnotJK⟩, l, hl⟩)
    have hl_notK : ∀ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∉ w.K_star := fun l hl =>
      hnotJK (Finset.mem_filter.mpr ⟨hi_rem, Or.inr ⟨hnotZB 0, l, hl⟩⟩)
    have hedge : ∀ l : Fin w.b[i], s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int \ S_int := by
      intro l
      obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H_of_not_inK i hi_rem l (fun h => hc_notK h.1)
      have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hnotZB 0 (Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
      have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => hnotZB l.succ (Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
      have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
      have hnotHits : ¬ ∃ x ∈ w.K_star, x ∈ s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) := by
        rintro ⟨x, hxK, hxe⟩
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact hc_notK hxK
        · exact hl_notK l hxK
      have hmem_Eint : s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int :=
        Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hH0, fun hm => hnotHits (Finset.mem_filter.mp hm).2⟩
      exact Finset.mem_sdiff.mpr ⟨hmem_Eint, fun hm => hnSe (Finset.mem_union_left _ hm)⟩
    have hb1 : w.b[i] = 1 := by
      have hpos : 0 < w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
      have hdeg1 : w.b[i] ≤ H₀.degree (cB ⟨i, 0⟩) := by
        rw [← H₀.card_neighborFinset_eq_degree]
        have hinj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
          fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
        calc w.b[i] = ((Finset.univ : Finset (Fin w.b[i])).image (fun l => cB ⟨i, l.succ⟩)).card := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          _ ≤ (H₀.neighborFinset (cB ⟨i, 0⟩)).card := Finset.card_le_card (fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
                exact (mem_neighborFinset ..).mpr (mem_edgeFinset.mp
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hedge l)).1).1))
      have := hH₀_deg (cB ⟨i, 0⟩); omega
    exact ⟨hb1, hedge⟩
  have hJgood_card : J_good.card ≤ E_int.card - S_int.card := by
    let l0 : ∀ i : Fin w.b.length, Fin w.b[i] := fun i => ⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩
    let f : Fin w.b.length → Sym2 (Fin ctx.N) := fun i => s(cB ⟨i, 0⟩, cB ⟨i, (l0 i).succ⟩)
    have hle : J_good.card ≤ (E_int \ S_int).card := by
      refine Finset.card_le_card_of_injOn f (fun i hi => (hJgood_edge i hi).2 (l0 i))
        (fun i₁ _ i₂ _ heq => ?_)
      have hmem : cB ⟨i₁, 0⟩ ∈ f i₂ := by rw [← heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hmem with h | h <;> exact congrArg Sigma.fst (cB.injective h)
    have hs := Finset.card_sdiff_add_card_eq_card hSint_sub
    omega
  have hJZB_layer : ∀ h ∈ Finset.Icc 2 ctx.D, (J_ZB.filter (fun i => h ≤ w.b[i])).card ≤ z h := by
    intro h hh
    refine hhit_le_z w.b (ctx.G \ R) cB J_ZB (fun i hi l => ?_) (fun i hi => ?_) h hh
    · have hi1 := (Finset.mem_filter.mp hi).1
      have hi_rem := (Finset.mem_sdiff.mp hi1).1
      have hc_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun hK =>
        (Finset.mem_sdiff.mp hi1).2 (Finset.mem_filter.mpr ⟨hi_rem, Or.inl hK⟩)
      exact (hedge_H_of_not_inK i hi_rem l (fun h' => hc_notK h'.1)).1
    · obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨l, (Finset.mem_sdiff.mp hl).1⟩
  have hST_le_JK : ∑ h ∈ T_fb, (countGe w.b' h - z h) ≤ ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper : ∀ h ∈ T_fb, countGe w.b' h - z h ≤ (J_K.filter (fun i => h ≤ w.b[i])).card := fun h hh => by
      have hh2 := (Finset.mem_Icc.mp (hT_sub hh)).1
      have hcg : countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := by
        dsimp only [TrappedWitness.b']
        exact countGe_drop_le_filter_card (w.W₂ + ctx.X.card) h J_rem
          (by have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..; omega)
          w.hb.2.2
      have hsub : J_rem.filter (fun i => h ≤ w.b[i]) ⊆
          J_K.filter (fun i => h ≤ w.b[i]) ∪ J_ZB.filter (fun i => h ≤ w.b[i]) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hi_rem, hbi⟩
        rw [hpart_rem] at hi_rem
        rcases Finset.mem_union.mp hi_rem with h1 | hg
        · rcases Finset.mem_union.mp h1 with hK | hZB
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK, hbi⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hZB, hbi⟩)
        · have := (hJgood_edge i hg).1; omega
      have hle_u := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have hzb := hJZB_layer h (hT_sub hh)
      omega
    exact le_trans (Finset.sum_le_sum hper) (sum_filter_le_sum_sub_one w.hb ctx.D J_K T_fb hT_sub)
  have hstar_bd := fitBdry_blue_star_bound w Z Z_R Z_B S_e S_b E_bdry hH₀_deg rfl rfl
    Finset.subset_union_right hSb_sub cB J_rem J_K J_ZB rfl rfl hedge_H_of_not_inK
  let E_bZ_i := eBZi w cB Z_B
  have hSb0_of : ¬ Z_K.card ≤ s - 1 → Z_RK.card = s - 1 ∧ S_b.card = 0 := fun hnot => by
    have h1 : Z_RK.card = s - 1 := by
      rw [hZRK_card]; exact min_eq_left (le_of_not_ge hnot)
    have h2 : S_b.card = 0 := by
      rw [hSb_card, hZR_card, h1, Nat.sub_eq_zero_of_le (Nat.le_add_right ..), Nat.zero_sub]
    exact ⟨h1, h2⟩
  have hbZ_bound : (∑ i ∈ J_K, (E_bZ_i i).card) = 0 ∨
      ((∑ i ∈ J_K, (E_bZ_i i).card) + E_bdry.card + 2 * (s - 1) ≤ w.b_star ∧ S_b.card = 0) := by
    by_cases hZK_le : Z_K.card ≤ s - 1
    · left
      have hZRK_eq : Z_RK = Z_K :=
        Finset.eq_of_subset_of_card_le hZRK_sub (by rw [hZRK_card]; exact le_min hZK_le le_rfl)
      refine Finset.sum_eq_zero (fun i _ => ?_)
      dsimp only [E_bZ_i, eBZi]; split_ifs with h
      · exfalso
        have hmZK : cB ⟨i, 0⟩ ∈ Z_K := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h.2).1, h.1⟩
        exact (Finset.mem_sdiff.mp h.2).2 (Finset.mem_union_left _ (hZRK_eq ▸ hmZK))
      · rfl
    · right
      obtain ⟨hZRK_eq, hSb0⟩ := hSb0_of hZK_le
      refine ⟨?_, hSb0⟩
      have hbd := fitBdry_bZ_bound w Z Z_K Z_RK Z_R Z_B S_e E_bdry hZ_ge2 rfl hZRK_sub
        Finset.subset_union_left rfl rfl cB J_rem J_K (Finset.filter_subset ..) hedge_H_of_not_inK
      rw [hZRK_eq] at hbd; exact hbd
  have hSb_le : S_b.card ≤ E_bdry.card := Finset.card_le_card hSb_sub
  have hSint_le : S_int.card ≤ E_int.card := Finset.card_le_card hSint_sub
  have hZR_le : Z_R.card ≤ Z.card := Finset.card_le_card hZR_sub
  refine ⟨∑ i ∈ J_K, (eBZi w cB Z_B i).card, E_bdry.card, S_b.card, hSb_le, hbZ_bound, ?_⟩
  clear hJZB_layer hJgood_edge hedge_H_of_not_inK hZ_ge2 hH₀_deg hhit_le_z hSb0_of
  omega

/-- **Unified Branch A One-Fits Master Closure**: closes `ctx.Goal` for ANY `fitBdryBlue` witness `w`
with `b'` not fitting in `K_star`, `W_1 + w* ≤ Δ + a'.len + b'.len - 1`, and every `h ∈ Icc 2 D`
either `IsZOCovered ctx h` or bounded by `Δ + (countGe w.b' h - c)` with `countGe w.b' h ≤ w*`.
Works unconditionally for ALL `M ≥ 1`, ALL `b* ≥ 0`, ALL `|S| ≥ 1`, ALL `|Ks| ≥ 1`, ALL `D ≥ 5`. -/
theorem fitBdry_master_oneFit_close {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hW1 : layerW ctx.F 1 + w.w_star ≤ ctx.Δ + w.a'.length + w.b'.length - 1)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 ctx.D)
    (hT_fb : ∀ h ∈ T_fb, layerW ctx.F h ≤ ctx.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) ∧
      countGe w.b' h ≤ w.w_star)
    (hU_fb : ∀ h ∈ Finset.Icc 2 ctx.D \ T_fb, IsZOCovered ctx h) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have hs_le : w.a'.length ≤ w.w_star := by dsimp only [TrappedWitness.w_star]; omega
  set s := w.a'.length
  set c := w.w_star + 1 - s
  obtain ⟨Z, z, hH₀_deg, hZ_ge2, he_peel, htau_le_z, hhit_le_z⟩ :=
    peel_deg_gt_1_layers (by omega : 2 ≤ ctx.D) ctx.H ctx.hdegH
  set H₀ := deleteVertsEdges ctx.H Z
  by_cases hall_z : ∀ h ∈ T_fb, layerW ctx.F h ≤ ctx.Δ + z h
  · have hW1_le : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
    have hW1_peel : layerW ctx.F' 1 ≤ Z.card + H₀.edgeSet.ncard := by
      have h1 := layerW_shiftFam_drop_card_le (k := ctx.k) ctx.hn ctx.hm ctx.hS' le_rfl Z.card
      have hH₀_arr : ArrowsFam H₀ (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ + Z.card)
          (finsetAdd ctx.S' (Finset.range (Z.card + 1))) ctx.k) :=
        arrowsFam_shiftFam_deleteVertsEdges ctx.hn ctx.hm ctx.hS' ctx.hH_arr Z
      have hS₀ : ∀ x ∈ finsetAdd ctx.S' (Finset.range (Z.card + 1)), x ≤ ctx.d + ctx.Δ + Z.card := by
        intro x hx; rcases mem_finsetAdd_iff.mp hx with ⟨u, hu, v, hv, rfl⟩
        have := ctx.hS' u hu; have := Finset.mem_range.mp hv; omega
      have hL₀ : targetLFam (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ + Z.card)
          (finsetAdd ctx.S' (Finset.range (Z.card + 1))) ctx.k) < ctx.L_bound :=
        lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le ctx.hn ctx.hm ctx.hS' Z.card) ctx.hF'_lt
      have hIH₀ := le_trans (sum_layerW_Icc_le_targetLFam
        (isValidFam_shiftFam ctx.hn ctx.hm _ _ ctx.k) 1) (ctx.hIH le_rfl ctx.hn ctx.hm hS₀ hH₀_arr hL₀)
      have h11 : Finset.Icc 1 1 = {1} := by decide
      rw [h11, Finset.sum_singleton] at hIH₀
      change layerW ctx.F' 1 ≤ _ at h1; omega
    have htail : ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h ≤
        (ctx.D - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
      have hper : ∀ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h ≤ ctx.Δ + z h := fun h hh => by
        by_cases hT : h ∈ T_fb
        · exact hall_z h hT
        · rcases hU_fb h (Finset.mem_sdiff.mpr ⟨hh, hT⟩) with ⟨α, β, hsum, hzo, hle⟩
          exact le_trans hle (Nat.add_le_add_left (htau_le_z h hh α β hsum hzo) _)
      have hDsub : ctx.D + 1 - 2 = ctx.D - 1 := by omega
      calc ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 2 ctx.D, (ctx.Δ + z h) := Finset.sum_le_sum hper
        _ = (ctx.D - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, hDsub]
    have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
      have h1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]
    have hD_mul : ctx.Δ + (ctx.D - 1) * ctx.Δ = ctx.D * ctx.Δ := by
      have : 1 + (ctx.D - 1) = ctx.D := by omega
      calc ctx.Δ + (ctx.D - 1) * ctx.Δ = (1 + (ctx.D - 1)) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by rw [this]
    have hBonus : ctx.need ≤ ctx.E_const := by have := ctx.hneed; omega
    have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
    show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    omega
  push Not at hall_z
  obtain ⟨h₁, hh₁T, hh₁_gt⟩ := hall_z
  have hs_le_ZH₀ : s - 1 ≤ Z.card + H₀.edgeSet.ncard :=
    fitBdry_notfit_implies_s_le_ZH₀ w hb_notfit Z
  obtain ⟨b_Z, E_b, S_bc, hSb_le, hbZ_bound, hmain_peel⟩ :=
    fitBdry_blue_accounting w T_fb hT_sub Z z hH₀_deg hZ_ge2 hhit_le_z hs_pos hs_le_ZH₀
  set S_T := ∑ h ∈ T_fb, (countGe w.b' h - z h)
  have hT_per : ∀ h ∈ T_fb, 2 * layerW ctx.F h ≤ 2 * ctx.Δ + 2 * z h + (countGe w.b' h - z h) := fun h hh => by
    have ⟨hWh, _⟩ := hT_fb h hh
    have hU := fitBdry_U_bound w hfit (Finset.mem_Icc.mp (hT_sub hh)).1
    have htau := htau_le_z h (hT_sub hh) 0 (h - 1) (by have := (Finset.mem_Icc.mp (hT_sub hh)).1; omega) (Or.inl rfl)
    dsimp only [s, c] at hWh hU ⊢; omega
  have hU_per : ∀ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * layerW ctx.F h ≤ 2 * ctx.Δ + 2 * z h := fun h hh => by
    rcases hU_fb h hh with ⟨α, β, hsum, hzo, hle⟩
    have htau := htau_le_z h (Finset.mem_sdiff.mp hh).1 α β hsum hzo
    omega
  have hsum_Icc2 : ∑ h ∈ Finset.Icc 2 ctx.D, 2 * layerW ctx.F h =
      (∑ h ∈ T_fb, 2 * layerW ctx.F h) + (∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * layerW ctx.F h) := by
    have h1 := Finset.sum_sdiff (f := fun h => 2 * layerW ctx.F h) hT_sub; omega
  have hsum_z2 : ∑ h ∈ Finset.Icc 2 ctx.D, 2 * z h =
      (∑ h ∈ T_fb, 2 * z h) + (∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * z h) := by
    have h1 := Finset.sum_sdiff (f := fun h => 2 * z h) hT_sub; omega
  have hsum_2U : ∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * layerW ctx.F h ≤
      2 * (Finset.Icc 2 ctx.D \ T_fb).card * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * z h := by
    calc ∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, (2 * ctx.Δ + 2 * z h) := Finset.sum_le_sum hU_per
      _ = 2 * (Finset.Icc 2 ctx.D \ T_fb).card * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * z h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
  have hcard_TU : T_fb.card + (Finset.Icc 2 ctx.D \ T_fb).card = ctx.D - 1 := by
    have := Finset.card_sdiff_add_card_eq_card hT_sub; rw [Nat.card_Icc] at this; omega
  have hsum_1D : ∑ h ∈ Finset.Icc 1 ctx.D, 2 * layerW ctx.F h =
      2 * layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, 2 * layerW ctx.F h := by
    have h1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have h2sum_eq : ∑ h ∈ Finset.Icc 1 ctx.D, 2 * layerW ctx.F h = 2 * ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h :=
    (Finset.mul_sum ..).symm
  have h2z_eq : ∑ h ∈ Finset.Icc 2 ctx.D, 2 * z h = 2 * ∑ h ∈ Finset.Icc 2 ctx.D, z h :=
    (Finset.mul_sum ..).symm
  have hD_Δ : 2 * ctx.Δ + 2 * T_fb.card * ctx.Δ + 2 * (Finset.Icc 2 ctx.D \ T_fb).card * ctx.Δ =
      2 * (ctx.D * ctx.Δ) := by
    have : 1 + T_fb.card + (Finset.Icc 2 ctx.D \ T_fb).card = ctx.D := by omega
    calc 2 * ctx.Δ + 2 * T_fb.card * ctx.Δ + 2 * (Finset.Icc 2 ctx.D \ T_fb).card * ctx.Δ
        = 2 * ((1 + T_fb.card + (Finset.Icc 2 ctx.D \ T_fb).card) * ctx.Δ) := by ring
      _ = 2 * (ctx.D * ctx.Δ) := by rw [this]
  have hBonus : ctx.need + 1 ≤ ctx.E_const := by have := ctx.hneed; have := ctx.hKs_pos; omega
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hb_lt_w : w.b_star ≤ w.w_star := by
    have hc := ctx.hcomp w.K_star w.hK
    have h1 : 3 * w.b_star ≤ ctx.α * w.b_star := Nat.mul_le_mul_right _ ctx.hα3
    have h2 : ctx.α * w.b_star < ctx.D := hc.hab_lt
    have h3 : ctx.D + 1 ≤ w.K_star.card := hc.hge
    omega
  have h2sum_le : 2 * ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
      2 * (ctx.D * ctx.Δ) + 2 * ctx.H.edgeSet.ncard + 1 := by
    have hmain_peel' : 2 * (s + w.b'.length - 1) + S_T + E_b ≤
        2 * w.w_star + 1 + 2 * (H₀.edgeSet.ncard + Z.card) + b_Z + S_bc := hmain_peel
    rcases hbZ_bound with hbZ0 | ⟨hbZ_le, hSb0⟩
    · have hsum_2T : ∑ h ∈ T_fb, 2 * layerW ctx.F h ≤
          2 * T_fb.card * ctx.Δ + (∑ h ∈ T_fb, 2 * z h) + S_T := by
        calc ∑ h ∈ T_fb, 2 * layerW ctx.F h
            ≤ ∑ h ∈ T_fb, (2 * ctx.Δ + 2 * z h + (countGe w.b' h - z h)) := Finset.sum_le_sum hT_per
          _ = (∑ _ ∈ T_fb, 2 * ctx.Δ) + (∑ h ∈ T_fb, 2 * z h) + S_T := by
              simp only [Finset.sum_add_distrib, S_T]
          _ = 2 * T_fb.card * ctx.Δ + (∑ h ∈ T_fb, 2 * z h) + S_T := by rw [Finset.sum_const, smul_eq_mul]; ring
      clear hT_per hU_per hZ_ge2 hH₀_deg htau_le_z hhit_le_z hT_fb hU_fb hmain_peel
      omega
    · have h2s_le : 2 * s ≤ w.w_star + 2 := by omega
      have hh₁_extra : 2 * layerW ctx.F h₁ + (w.w_star + 2 - 2 * s) ≤
          2 * ctx.Δ + 2 * z h₁ + (countGe w.b' h₁ - z h₁) := by
        have ⟨hWh, hY_le⟩ := hT_fb h₁ hh₁T
        dsimp only [s, c] at hWh hh₁_gt h2s_le ⊢; omega
      have hsum_2T_extra : (∑ h ∈ T_fb, 2 * layerW ctx.F h) + (w.w_star + 2 - 2 * s) ≤
          2 * T_fb.card * ctx.Δ + (∑ h ∈ T_fb, 2 * z h) + S_T := by
        rw [← Finset.add_sum_erase _ _ hh₁T, ← Finset.add_sum_erase _ _ hh₁T]
        have hST_split : S_T = (countGe w.b' h₁ - z h₁) + ∑ h ∈ T_fb.erase h₁, (countGe w.b' h - z h) :=
          (Finset.add_sum_erase _ _ hh₁T).symm
        have hrest : ∑ h ∈ T_fb.erase h₁, 2 * layerW ctx.F h ≤
            2 * (T_fb.erase h₁).card * ctx.Δ + (∑ h ∈ T_fb.erase h₁, 2 * z h) +
            ∑ h ∈ T_fb.erase h₁, (countGe w.b' h - z h) := by
          calc ∑ h ∈ T_fb.erase h₁, 2 * layerW ctx.F h
              ≤ ∑ h ∈ T_fb.erase h₁, (2 * ctx.Δ + 2 * z h + (countGe w.b' h - z h)) :=
                Finset.sum_le_sum (fun h hh => hT_per h (Finset.mem_of_mem_erase hh))
            _ = (∑ _ ∈ T_fb.erase h₁, 2 * ctx.Δ) + (∑ h ∈ T_fb.erase h₁, 2 * z h) +
                ∑ h ∈ T_fb.erase h₁, (countGe w.b' h - z h) := by simp only [Finset.sum_add_distrib]
            _ = 2 * (T_fb.erase h₁).card * ctx.Δ + (∑ h ∈ T_fb.erase h₁, 2 * z h) +
                ∑ h ∈ T_fb.erase h₁, (countGe w.b' h - z h) := by rw [Finset.sum_const, smul_eq_mul]; ring
        have hcard_er : (T_fb.erase h₁).card + 1 = T_fb.card := Finset.card_erase_add_one hh₁T
        have hmul_er : 2 * T_fb.card * ctx.Δ = 2 * ctx.Δ + 2 * (T_fb.erase h₁).card * ctx.Δ := by
          rw [← hcard_er]; ring
        rw [hST_split, hmul_er]; omega
      clear hT_per hh₁_extra hU_per hZ_ge2 hH₀_deg htau_le_z hhit_le_z hT_fb hU_fb hmain_peel
      omega
  show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  omega

end Erdos561
