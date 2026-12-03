module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2Close

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Transfers a Blue fit-boundary witness `w` (`w.u = 1`, `¬ IsZOCovered ctx h₀`) onto a
maximum-cardinality component `K_max ∈ ctx.Ks`; `excessSum w_max.a' + 2 * w_max.a'.length ≤ w_max.K_star.card`
follows automatically from `caseII_u43_m_obstruction_symm` + `¬ IsZOCovered ctx h₀`. -/
theorem fitBdry_transfer_to_Kmax {ctx : CaseIICtx} {h₀ : ℕ}
    (w : TrappedWitness ctx h₀) (hu1 : w.u = 1) (hnotZO₀ : ¬ IsZOCovered ctx h₀) :
    ∃ w_max : TrappedWitness ctx h₀,
      w_max.u = 1 ∧
      excessSum w_max.a' + 2 * w_max.a'.length ≤ w_max.K_star.card ∧
      (∀ K ∈ ctx.Ks, K.card ≤ w_max.K_star.card) := by
  have hKs_ne : ctx.Ks.toFinset.Nonempty := ⟨w.K_star, List.mem_toFinset.mpr w.hK⟩
  obtain ⟨K_max, hK_max_tf, hK_max_ge_tf⟩ :=
    Finset.exists_max_image ctx.Ks.toFinset (fun K => K.card) hKs_ne
  have hK_max : K_max ∈ ctx.Ks := List.mem_toFinset.mp hK_max_tf
  have hK_max_ge : ∀ K ∈ ctx.Ks, K.card ≤ K_max.card :=
    fun K hK => hK_max_ge_tf K (List.mem_toFinset.mpr hK)
  obtain ⟨w_max, hK_eq, _, _, hu_eq, _, _⟩ :=
    trappedWitness_transfer_to_larger_K w hK_max (hK_max_ge w.K_star w.hK)
  have hu1_max : w_max.u = 1 := hu_eq.trans hu1
  have hfit_max : excessSum w_max.a' + 2 * w_max.a'.length ≤ w_max.K_star.card := by
    by_contra hnotfit; push Not at hnotfit
    have ⟨hh2, _⟩ := w_max.hh_bounds
    have ⟨hsub, _⟩ := w_max.hWh_sub_Δ
    have hKcard := w_max.hK_card
    have hv_eq : w_max.v = h₀ := by have := w_max.huv; omega
    have hx_len : w_max.x_u = w_max.a'.length := by
      dsimp only [TrappedWitness.x_u]; rw [hu1_max]; exact countGe_one_eq_length w_max.ha'
    have hy_eq : countGe w_max.b' h₀ = w_max.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
    have hy_pos : 1 ≤ countGe w_max.b' h₀ := by
      rw [hy_eq]; have := w_max.hyv_lo
      dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at this ⊢; omega
    have hu43 := caseII_u43_m_obstruction_symm w_max.ha w_max.hb w_max.hArr w_max.hK w_max.hKs₁ hh2 hy_pos hnotfit
    change w_max.a'.length + countGe w_max.b' h₀ ≤ starPackCap w_max.a' w_max.K_star.card + 1 + tauAB ctx.H 0 (h₀ - 1) at hu43
    rw [hKcard] at hu43
    have hcap : starPackCap w_max.a' (2 * w_max.w_star + 1) ≤ w_max.w_star :=
      starPackCap_le_half w_max.ha' w_max.w_star
    exact hnotZO₀ ⟨0, h₀ - 1, by omega, Or.inl rfl, by omega⟩
  exact ⟨w_max, hu1_max, hfit_max, fun K hK => hK_eq ▸ hK_max_ge K hK⟩

/-! ### 1. Universal Star-Packing Lemma on `(S_kill, Ks_sub, S_e ⊆ H₀)` -/

/-- Master star-copy accounting for a subgraph `G_sub` whose edges outside vertex set `S_kill`
consist only of interior edges of pairwise-disjoint components `Ks_sub` and a set `S_e` of edges
from a degree-`≤ 1` graph `H₀`:
1. If `Ks_sub = ∅`, then `countGe seq 2 ≤ S_kill.card` (every `≥ 2`-star touches `S_kill`).
2. If `S_e = ∅`, then `seq.length ≤ S_kill.card + ∑ K ∈ Ks_sub, K.card / 2`.
3. For general `S_e ⊆ H₀.edgeFinset`,
   `2 * (seq.length - S_kill.card) + excessSum (seq.drop S_kill.card) ≤ (∑ K ∈ Ks_sub, K.card) + 2 * S_e.card`. -/
lemma copy_ks_h0_bounds {N : ℕ} {G_sub H₀ : SimpleGraph (Fin N)}
    (hH₀_deg : ∀ v : Fin N, H₀.degree v ≤ 1)
    {seq : List ℕ} (hseq : IsValidSeq seq)
    (c : (starForestL seq).Copy G_sub)
    (S_kill : Finset (Fin N))
    (Ks_sub : Finset (Finset (Fin N)))
    (hKs_disj : (Ks_sub : Set (Finset (Fin N))).Pairwise Disjoint)
    (S_e : Finset (Sym2 (Fin N)))
    (hSe_H₀ : ∀ e ∈ S_e, e ∈ H₀.edgeFinset)
    (hcover : ∀ u v : Fin N, G_sub.Adj u v →
      u ∈ S_kill ∨ v ∈ S_kill ∨ (∃ K ∈ Ks_sub, u ∈ K ∧ v ∈ K) ∨ s(u, v) ∈ S_e) :
    (Ks_sub = ∅ → countGe seq 2 ≤ S_kill.card) ∧
    (S_e = ∅ → seq.length ≤ S_kill.card + ∑ K ∈ Ks_sub, K.card / 2) ∧
    (2 * (seq.length - S_kill.card) + excessSum (seq.drop S_kill.card) ≤
      (∑ K ∈ Ks_sub, K.card) + 2 * S_e.card) := by
  let J_kill := Finset.univ.filter (fun i : Fin seq.length => ∃ l : Fin (seq[i] + 1), c ⟨i, l⟩ ∈ S_kill)
  let J_rem := Finset.univ \ J_kill
  have hJkill_le : J_kill.card ≤ S_kill.card := stars_touching_le_card c S_kill
  have hJrem_card : J_rem.card + J_kill.card = seq.length := by
    simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_kill)
  have hrem_edge : ∀ i ∈ J_rem, ∀ l : Fin seq[i],
      (∃ K ∈ Ks_sub, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) ∨ s(c ⟨i, 0⟩, c ⟨i, l.succ⟩) ∈ S_e := by
    intro i hi l
    have hnot : ¬ ∃ l' : Fin (seq[i] + 1), c ⟨i, l'⟩ ∈ S_kill :=
      fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := seq.length) (n := fun r => seq[r]) i l)
    rcases hcover _ _ hadj with h0 | hl | hK | he
    · exact absurd ⟨0, h0⟩ hnot
    · exact absurd ⟨l.succ, hl⟩ hnot
    · exact Or.inl hK
    · exact Or.inr he
  have hdeg1_rem : ∀ i ∈ J_rem, (∀ K ∈ Ks_sub, c ⟨i, 0⟩ ∉ K) → seq[i] = 1 := by
    intro i hi hnoK
    have hpos : 1 ≤ seq[i] := hseq.2.1 _ (List.getElem_mem _)
    by_contra hne
    have hge2 : 2 ≤ seq[i] := by omega
    let l0 : Fin seq[i] := ⟨0, by omega⟩
    let l1 : Fin seq[i] := ⟨1, by omega⟩
    have he0 : s(c ⟨i, 0⟩, c ⟨i, l0.succ⟩) ∈ S_e :=
      (hrem_edge i hi l0).resolve_left (fun ⟨K, hK, hc, _⟩ => hnoK K hK hc)
    have he1 : s(c ⟨i, 0⟩, c ⟨i, l1.succ⟩) ∈ S_e :=
      (hrem_edge i hi l1).resolve_left (fun ⟨K, hK, hc, _⟩ => hnoK K hK hc)
    have hadj0 : H₀.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩) := mem_edgeFinset.mp (hSe_H₀ _ he0)
    have hadj1 : H₀.Adj (c ⟨i, 0⟩) (c ⟨i, l1.succ⟩) := mem_edgeFinset.mp (hSe_H₀ _ he1)
    have hsub : ({c ⟨i, l0.succ⟩, c ⟨i, l1.succ⟩} : Finset (Fin N)) ⊆ H₀.neighborFinset (c ⟨i, 0⟩) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset ..).mpr hadj0
      · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset ..).mpr hadj1
    have hne01 : c ⟨i, l0.succ⟩ ≠ c ⟨i, l1.succ⟩ := fun heq => by
      have h1 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2
      exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
    have hc2 := Finset.card_le_card hsub
    rw [Finset.card_pair hne01, H₀.card_neighborFinset_eq_degree] at hc2
    have hdeg_le := hH₀_deg (c ⟨i, 0⟩)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hKs0
    subst hKs0
    have hall1 : ∀ i ∈ J_rem, seq[i] = 1 := fun i hi => hdeg1_rem i hi (fun _ h => absurd h (Finset.notMem_empty _))
    rw [countGe_eq_card_fin]
    have hsub : Finset.univ.filter (fun i : Fin seq.length => 2 ≤ seq[i]) ⊆ J_kill := by
      intro i hi
      by_contra hnk
      have h1 := hall1 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
      have h2 := (Finset.mem_filter.mp hi).2
      omega
    exact le_trans (Finset.card_le_card hsub) hJkill_le
  · intro hSe0
    subst hSe0
    let subK : SimpleGraph (Fin N) := {
      Adj := fun u v => u ≠ v ∧ ∃ K ∈ Ks_sub, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨hne, K, hK, hu, hv⟩ => ⟨hne.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subK) c (fun _ _ h => h.2)
    have hsub : J_rem ⊆ Finset.univ.filter (fun i : Fin seq.length =>
        ∃ l : Fin seq[i], subK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
      intro i hi
      have hpos : 1 ≤ seq[i] := hseq.2.1 _ (List.getElem_mem _)
      let l0 : Fin seq[i] := ⟨0, by omega⟩
      rcases hrem_edge i hi l0 with ⟨K, hK, h0, hl⟩ | he
      · have hne : c ⟨i, 0⟩ ≠ c ⟨i, l0.succ⟩ := fun heq =>
          Fin.succ_ne_zero l0 (by simpa using (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2).symm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0, hne, K, hK, h0, hl⟩
      · exact absurd he (Finset.notMem_empty _)
    have hJrem_le : J_rem.card ≤ ∑ K ∈ Ks_sub, K.card / 2 :=
      le_trans (Finset.card_le_card hsub) (by simpa using hle)
    omega
  · by_cases hlen_le : seq.length ≤ S_kill.card
    · have h0 : seq.length - S_kill.card = 0 := by omega
      have hdrop0 : seq.drop S_kill.card = [] := List.drop_eq_nil_of_le hlen_le
      rw [h0, hdrop0]; simp [excessSum]
    push Not at hlen_le
    let K_all := Ks_sub.biUnion id
    have hKall_card : K_all.card = ∑ K ∈ Ks_sub, K.card := Finset.card_biUnion hKs_disj
    let V_K : Fin seq.length → Finset (Fin N) := fun i =>
      ((Finset.univ : Finset (Fin (seq[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ K_all
    let E_i : Fin seq.length → Finset (Sym2 (Fin N)) := fun i =>
      ((Finset.univ : Finset (Fin seq[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))) ∩ S_e
    have hper : ∀ i ∈ J_rem, seq[i] + 1 ≤ (V_K i).card + 2 * (E_i i).card := by
      intro i hi
      have hleaf_inj : Function.Injective (fun l : Fin seq[i] => c ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
      have hedge_inj : Function.Injective (fun l : Fin seq[i] => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) := by
        intro l₁ l₂ heq
        have hmem : c ⟨i, l₁.succ⟩ ∈ s(c ⟨i, 0⟩, c ⟨i, l₂.succ⟩) := by
          dsimp only at heq; rw [← heq]; exact Sym2.mem_mk_right ..
        rcases Sym2.mem_iff.mp hmem with h0 | h1
        · exact absurd (eq_of_heq (Sigma.ext_iff.mp (c.injective h0)).2) (Fin.succ_ne_zero _)
        · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2)
      by_cases hcK : ∃ K ∈ Ks_sub, c ⟨i, 0⟩ ∈ K
      · obtain ⟨K₀, hK₀, hcK₀⟩ := hcK
        let L_K := Finset.univ.filter (fun l : Fin seq[i] => c ⟨i, l.succ⟩ ∈ K_all)
        let L_E := Finset.univ.filter (fun l : Fin seq[i] => c ⟨i, l.succ⟩ ∉ K_all)
        have hL_part : L_K.card + L_E.card = seq[i] := by
          simpa [L_K, L_E, Fintype.card_fin] using
            Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin seq[i])))
              (fun l : Fin seq[i] => c ⟨i, l.succ⟩ ∈ K_all)
        have hVK_ge : L_K.card + 1 ≤ (V_K i).card := by
          have hsub : insert (c ⟨i, 0⟩) (L_K.image (fun l => c ⟨i, l.succ⟩)) ⊆ V_K i := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
                Finset.mem_biUnion.mpr ⟨K₀, hK₀, hcK₀⟩⟩
            · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩
              exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
                (Finset.mem_filter.mp hl).2⟩
          have hnotm : c ⟨i, 0⟩ ∉ L_K.image (fun l => c ⟨i, l.succ⟩) := by
            rintro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
            exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnotm, Finset.card_image_of_injective _ hleaf_inj] at hc; omega
        have hEi_ge : L_E.card ≤ (E_i i).card := by
          have hsub : L_E.image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) ⊆ E_i i := by
            intro e he; rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
            have hnotK := (Finset.mem_filter.mp hl).2
            rcases hrem_edge i hi l with ⟨K, hK, _, hlK⟩ | heS
            · exact absurd (Finset.mem_biUnion.mpr ⟨K, hK, hlK⟩) hnotK
            · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, heS⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hedge_inj] at hc; exact hc
        omega
      · push Not at hcK
        have hseq1 : seq[i] = 1 := hdeg1_rem i hi hcK
        let l0 : Fin seq[i] := ⟨0, by omega⟩
        have he0 : s(c ⟨i, 0⟩, c ⟨i, l0.succ⟩) ∈ S_e :=
          (hrem_edge i hi l0).resolve_left (fun ⟨K, hK, hc, _⟩ => hcK K hK hc)
        have hEi_pos : 1 ≤ (E_i i).card := Finset.card_pos.mpr ⟨s(c ⟨i, 0⟩, c ⟨i, l0.succ⟩),
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0, Finset.mem_univ _, rfl⟩, he0⟩⟩
        omega
    have hVK_disj : (J_rem : Set (Fin seq.length)).PairwiseDisjoint V_K := by
      intro i₁ _ i₂ _ hne
      change Disjoint (V_K i₁) (V_K i₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (c.injective heq)).symm
    have hEi_disj : (J_rem : Set (Fin seq.length)).PairwiseDisjoint E_i := by
      intro i₁ _ i₂ _ hne
      change Disjoint (E_i i₁) (E_i i₂)
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp he1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp he2).1 with ⟨l₂, _, heq⟩
      have hm : c ⟨i₁, 0⟩ ∈ s(c ⟨i₂, 0⟩, c ⟨i₂, l₂.succ⟩) := by rw [heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hm with h0 | h1 <;>
        exact hne (congrArg Sigma.fst (c.injective ‹_›))
    have hVK_sum : ∑ i ∈ J_rem, (V_K i).card ≤ ∑ K ∈ Ks_sub, K.card := by
      rw [← Finset.card_biUnion hVK_disj, ← hKall_card]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hEi_sum : ∑ i ∈ J_rem, (E_i i).card ≤ S_e.card := by
      rw [← Finset.card_biUnion hEi_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    obtain ⟨J_top, hJtop_sub, hJtop_card⟩ :=
      Finset.exists_subset_card_eq (by omega : seq.length - S_kill.card ≤ J_rem.card)
    have hdrop_eq : seq.drop (seq.length - J_top.card) = seq.drop S_kill.card := by
      rw [hJtop_card]; congr 1; omega
    have hdrop_val : IsValidSeq (seq.drop S_kill.card) := isValidSeq_drop hseq S_kill.card hlen_le
    have hsum_drop := list_sum_eq_len_add_excessSum hdrop_val
    rw [List.length_drop] at hsum_drop
    have htail := drop_tail_sum_le_sum_subset hseq.2.2 J_top
    rw [hdrop_eq] at htail
    have hJtop_le_rem : ∑ i ∈ J_top, (seq[i] + 1) ≤ ∑ i ∈ J_rem, (seq[i] + 1) :=
      Finset.sum_le_sum_of_subset hJtop_sub
    have hJtop_sum_eq : ∑ i ∈ J_top, (seq[i] + 1) = (∑ i ∈ J_top, seq[i]) + J_top.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hrem_sum_le : ∑ i ∈ J_rem, (seq[i] + 1) ≤ (∑ i ∈ J_rem, (V_K i).card) + 2 * ∑ i ∈ J_rem, (E_i i).card := by
      calc ∑ i ∈ J_rem, (seq[i] + 1)
          ≤ ∑ i ∈ J_rem, ((V_K i).card + 2 * (E_i i).card) := Finset.sum_le_sum hper
        _ = (∑ i ∈ J_rem, (V_K i).card) + 2 * ∑ i ∈ J_rem, (E_i i).card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    omega

/-! ### 2. `F_blue(K_star)` Activation & `Z.card` Lower Bound for `w* < b'.length` -/

/-- Extracts the shift `z_w ∈ ctx.S_rest w.K_star` matching `w.a'` and `w.b'` for `ctx.k = 0`,
shows `ctx.F_blue w.K_star` is active (`1 ≤ exactRemQKCount ... 1`) whenever `w.w_star + 1 ≤ w.b'.length`,
and proves `h = 1` is untrapped in `ctx.F_blue w.K_star`. -/
lemma fitBdry_z_w_and_Fblue_active {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₀ : ℕ}
    (w : TrappedWitness ctx h₀) (ht_gt : w.w_star + 1 ≤ w.b'.length) :
    ∃ z_w ∈ ctx.S_rest w.K_star,
      (∀ U, countGe w.a' U = countGe ctx.n U - z_w) ∧
      (∀ V, countGe w.b' V = countGe ctx.m V - (ctx.d + ctx.Δ_rest w.K_star - z_w)) ∧
      1 ≤ exactRemQKCount ctx.m (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k 1 ∧
      layerW ctx.F 1 ≤ ctx.Δ + layerW (ctx.F_blue w.K_star) 1 := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : w.a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  have hx₀d := ctx.hS x₀ hx₀S
  let z_w := x₀ + w.W₁
  have hz_mem : z_w ∈ ctx.S_rest w.K_star := by
    unfold CaseIICtx.S_rest
    rw [mem_finsetAdd_iff]
    refine ⟨x₀, hx₀S, w.W₁, ?_, rfl⟩
    rw [mem_achievableSet_iff]
    refine ⟨w.Ks₁, ?_, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
    intro K hK1
    have hmem_er := w.hKs₁ hK1
    rw [Finset.mem_erase] at hmem_er
    exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hmem_er.1, List.mem_toFinset.mp hmem_er.2⟩)
  have hΔ_rest_eq : ctx.Δ_rest w.K_star = w.W₁ + w.W₂ + ctx.X.card := by
    have h1 := ctx.Δ_eq_Δ_rest_add w.hK
    have h2 := w.hsumΔ
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h2 ⊢
    omega
  have ha'_eq : ∀ U, countGe w.a' U = countGe ctx.n U - z_w := fun U => by
    dsimp only [TrappedWitness.a', z_w]
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]
  have hb'_eq : ∀ V, countGe w.b' V = countGe ctx.m V - (ctx.d + ctx.Δ_rest w.K_star - z_w) := fun V => by
    dsimp only [TrappedWitness.b', z_w]
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2]
    congr 1; omega
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have hred1 : z_w < countGe ctx.n 1 := by
    have h1 := ha'_eq 1
    rw [countGe_one_eq_length w.ha'] at h1; omega
  have hm1_gt : ctx.d + ctx.Δ_rest w.K_star - z_w + w.w_star < countGe ctx.m 1 := by
    have h1 := hb'_eq 1
    rw [countGe_one_eq_length w.hb'] at h1; omega
  have hrem1_ge : countGe ctx.m 1 - w.w_star ≤
      exactRemQKCount ctx.m (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k 1 := by
    have h1 := exactRemQKCount_ge_drop ctx.m ctx.hm (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k (v := 1)
    rw [ns_countGe_drop_antitone ctx.hm.2.2] at h1
    exact h1
  have hblue1 : ctx.d + ctx.Δ_rest w.K_star - z_w <
      exactRemQKCount ctx.m (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k 1 := by
    omega
  have hmt : 1 ≤ exactRemQKCount ctx.m (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k 1 := by
    omega
  have hW1_le := fitBdry_k0_W1_le w hk0
  have hFblue1 : w.a'.length + w.b'.length - w.w_star - 1 ≤ layerW (ctx.F_blue w.K_star) 1 := by
    have hge := layerW_shiftFam_ge_of_UV (k := ctx.k) (h := 1) (U := 1) (V := 1)
      ctx.hn (isValidSeq_exactRemQK _ _ _ _ hmt)
      (ctx.hS_rest w.K_star) hz_mem le_rfl le_rfl le_rfl (by omega) hred1
      (by rw [countGe_exactRemQK _ _ _ _ le_rfl]; exact hblue1)
    rw [countGe_exactRemQK _ _ _ _ le_rfl] at hge
    have h1 := ha'_eq 1; rw [countGe_one_eq_length w.ha'] at h1
    have h2 := hb'_eq 1; rw [countGe_one_eq_length w.hb'] at h2
    have hle := ctx.hS_rest w.K_star z_w hz_mem
    change _ ≤ layerW (ctx.F_blue w.K_star) 1 at hge
    omega
  exact ⟨z_w, hz_mem, ha'_eq, hb'_eq, hmt, by omega⟩

/-- Lower bound on `layerW (ctx.F_blue w.K_star) h` from `(U, V)` at `z_w` when `1 ≤ countGe w.a' U`
and `gap2Q w.w_star w.b_star V < countGe w.b' V` (`2 ≤ V`). -/
lemma fitBdry_Fblue_ge_of_UV_gt {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₀ : ℕ}
    (w : TrappedWitness ctx h₀) {z_w : ℕ} (hz_mem : z_w ∈ ctx.S_rest w.K_star)
    (ha'_eq : ∀ U, countGe w.a' U = countGe ctx.n U - z_w)
    (hb'_eq : ∀ V, countGe w.b' V = countGe ctx.m V - (ctx.d + ctx.Δ_rest w.K_star - z_w))
    (hmt : 1 ≤ exactRemQKCount ctx.m (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k 1)
    {h U V : ℕ} (hh : 1 ≤ h) (hU1 : 1 ≤ U) (hV2 : 2 ≤ V) (hUV : U + V = h + 1)
    (hxU : 1 ≤ countGe w.a' U) (hyV : gap2Q w.w_star w.b_star V < countGe w.b' V) :
    countGe w.a' U + countGe w.b' V - gap2Q w.w_star w.b_star V - 1 ≤
      layerW (ctx.F_blue w.K_star) h := by
  have hred : z_w < countGe ctx.n U := by have := ha'_eq U; omega
  have hVhd : V ≤ ctx.m.headD 0 := by
    by_contra hlt; push Not at hlt
    have h0 : countGe ctx.m V = 0 := by
      rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hi0 : ctx.m[i] ≤ ctx.m[0]'(isValidSeq_length_pos ctx.hm) :=
        isValidSeq_antitone ctx.hm
          (show (⟨0, isValidSeq_length_pos ctx.hm⟩ : Fin ctx.m.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hhd : ctx.m.headD 0 = ctx.m[0]'(isValidSeq_length_pos ctx.hm) := by
        rw [List.headD_eq_head?, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (isValidSeq_length_pos ctx.hm)]
        rfl
      omega
    have := hb'_eq V; omega
  have hsub := exactRemQKCount_ge_sub ctx.m (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k le_rfl hVhd
  have hnotle : ¬ V ≤ ctx.k := by omega
  have hVk : V - ctx.k = V := by omega
  rw [if_neg hnotle, hVk] at hsub
  have hmin_le : min (w.K_star.card / 2) (gap2Q (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) V) ≤
      gap2Q w.w_star w.b_star V := Nat.min_le_right ..
  have hblue : ctx.d + ctx.Δ_rest w.K_star - z_w <
      exactRemQKCount ctx.m (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k V := by
    have := hb'_eq V; omega
  have hge := layerW_shiftFam_ge_of_UV (k := ctx.k) (h := h) (U := U) (V := V)
    ctx.hn (isValidSeq_exactRemQK _ _ _ _ hmt)
    (ctx.hS_rest w.K_star) hz_mem hh hU1 (by omega) (by omega) hred
    (by rw [countGe_exactRemQK _ _ _ _ (by omega)]; exact hblue)
  rw [countGe_exactRemQK _ _ _ _ (by omega)] at hge
  have h1 := ha'_eq U; have h2 := hb'_eq V; have hle := ctx.hS_rest w.K_star z_w hz_mem
  change _ ≤ layerW (ctx.F_blue w.K_star) h at hge
  omega

/-- Whenever `1 ≤ countGe w.a' 2` and `w.w_star + 1 ≤ w.b'.length`, coloring `w.Ks₁`, ALL edges of
`H₀ := deleteVertsEdges ctx.H Z` (degree `≤ 1`), and `min (countGe w.a' 2 - 1) Z.card` vertices of
`Z` Red prevents any Red `starForestL w.a`, forcing a Blue `starForestL w.b` with `S_e = ∅` and
hence `w.b'.length - w.w_star + countGe w.a' 2 - 1 ≤ Z.card`. -/
lemma fitBdry_Z_card_ge_of_x2_pos {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (ht_gt : w.w_star + 1 ≤ w.b'.length) (hx2 : 1 ≤ countGe w.a' 2)
    (Z : Finset (Fin ctx.N)) (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1) :
    w.b'.length - w.w_star + countGe w.a' 2 - 1 ≤ Z.card := by
  set H₀ := deleteVertsEdges ctx.H Z
  obtain ⟨S_R, hSR_sub, hSR_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_right (countGe w.a' 2 - 1) Z.card)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ H₀.Adj u v ∨ (ctx.H.Adj u v ∧ (u ∈ S_R ∨ v ∈ S_R)))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hH0 | ⟨hH, hS⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl hH0.symm)
      · exact Or.inr (Or.inr ⟨hH.symm, hS.symm⟩)⟩⟩
    loopless := ⟨fun _ h => ctx.G.loopless.irrefl _ h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_kill := Finset.univ.filter (fun i : Fin w.a.length => ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S_R)
    let subK : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => u ≠ v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨hne, K, hK, hu, hv⟩ => ⟨hne.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩
    }
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], subK.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩))
    have hJkill_le : J_kill.card ≤ S_R.card := stars_touching_le_card cR S_R
    have hJK_le : J_K.card ≤ w.W₁ := by
      simpa [J_K, TrappedWitness.W₁] using star_absorb_le_half_sum (R_K := subK) cR (fun _ _ h => h.2)
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_kill ∪ J_K := by
      intro i hi
      by_contra hnot
      have hnk : i ∉ J_kill := fun h => hnot (Finset.mem_union_left _ h)
      have hnK : i ∉ J_K := fun h => hnot (Finset.mem_union_right _ h)
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hH0_of : ∀ l : Fin w.a[i], H₀.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel
          (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hH0 | ⟨_, hS⟩
        · exfalso; apply hnK; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_, K, hK, h0, hl⟩
          intro heq; exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2).symm
        · exact hH0
        · exfalso; apply hnk; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hS with h0 | hl
          · exact ⟨0, h0⟩
          · exact ⟨l.succ, hl⟩
      have hadj0 := hH0_of l0
      have hadj1 := hH0_of l1
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          H₀.neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (mem_neighborFinset ..).mpr hadj0
        · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset ..).mpr hadj1
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc2 := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, H₀.card_neighborFinset_eq_degree] at hc2
      have hdeg_le := hH₀_deg (cR ⟨i, 0⟩)
      omega
    have hcg_le : countGe w.a 2 ≤ S_R.card + w.W₁ := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..) (Nat.add_le_add hJkill_le hJK_le))
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ :=
      ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set Ks_B := insert w.K_star Ks₂
  have hKsB_disj : (Ks_B : Set (Finset (Fin ctx.N))).Pairwise Disjoint := by
    intro K₁ hK₁ K₂ hK₂ hne
    have hmem : ∀ K ∈ Ks_B, K ∈ ctx.Ks := fun K hK => by
      rcases Finset.mem_insert.mp hK with rfl | hK2
      · exact w.hK
      · exact List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK2).1).2
    exact ctx.hdisj.forall (hmem K₁ hK₁) (hmem K₂ hK₂) hne
  have hcover : ∀ u v : Fin ctx.N, (ctx.G \ R).Adj u v →
      u ∈ ctx.X ∪ (Z \ S_R) ∨ v ∈ ctx.X ∪ (Z \ S_R) ∨
      (∃ K ∈ Ks_B, u ∈ K ∧ v ∈ K) ∨ s(u, v) ∈ (∅ : Finset (Sym2 (Fin ctx.N))) := by
    intro u v ⟨hG, hnotR⟩
    by_cases hint : ∃ K ∈ ctx.Ks, u ∈ K ∧ v ∈ K
    · obtain ⟨K, hK, hu, hv⟩ := hint
      by_cases hK1 : K ∈ w.Ks₁
      · exact absurd ⟨hG, Or.inl ⟨K, hK1, hu, hv⟩⟩ hnotR
      · refine Or.inr (Or.inr (Or.inl ⟨K, ?_, hu, hv⟩))
        by_cases hKs : K = w.K_star
        · exact hKs ▸ Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hKs, List.mem_toFinset.mpr hK⟩, hK1⟩)
    · push Not at hint
      by_cases hX : u ∈ ctx.X ∨ v ∈ ctx.X
      · rcases hX with hu | hv
        · exact Or.inl (Finset.mem_union_left _ hu)
        · exact Or.inr (Or.inl (Finset.mem_union_left _ hv))
      · push Not at hX
        have hH : ctx.H.Adj u v := by
          unfold CaseIICtx.H deleteVertsEdges
          refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks u v).mpr ⟨hG, ?_⟩, hX.1, hX.2⟩
          intro K hK hmem; exact hint K hK hmem.1 hmem.2
        by_cases hZ : u ∈ Z ∨ v ∈ Z
        · rcases hZ with hu | hv
          · by_cases hS : u ∈ S_R
            · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inl hS⟩)⟩ hnotR
            · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hS⟩))
          · by_cases hS : v ∈ S_R
            · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inr hS⟩)⟩ hnotR
            · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hS⟩)))
        · push Not at hZ
          have hH0 : H₀.Adj u v := ⟨hH, hZ.1, hZ.2⟩
          exact absurd ⟨hG, Or.inr (Or.inl hH0)⟩ hnotR
  have hbd := (copy_ks_h0_bounds hH₀_deg w.hb cB (ctx.X ∪ (Z \ S_R)) Ks_B hKsB_disj ∅
    (fun _ h => absurd h (Finset.notMem_empty _)) hcover).2.1 rfl
  have hKsB_sum : ∑ K ∈ Ks_B, K.card / 2 = w.w_star + w.W₂ := by
    have hnot : w.K_star ∉ Ks₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    rw [Finset.sum_insert hnot]; rfl
  have hcard_u : (ctx.X ∪ (Z \ S_R)).card ≤ ctx.X.card + (Z \ S_R).card := Finset.card_union_le ..
  have hsdiff : (Z \ S_R).card + S_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hSR_sub
  have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
  rw [hKsB_sum] at hbd
  omega

/-- Tight version of `fitBdry_Z_card_ge_of_x2_pos`: using the same Red/Blue coloring with
`S_e = ∅` on the Blue side, accounts for both the star count `|J_K|` and excess `∑ (w.b[i] - 1)`
inside `w.K_star`, yielding for any `T_sub ⊆ Icc 2 ctx.D`:
`2 * (w.b'.length - w.w_star + countGe w.a' 2 - 1) + ∑ h ∈ T_sub, (countGe w.b' h - z h) ≤ 2 * Z.card + 1 + w.b_star`. -/
lemma fitBdry_Z_card_tight {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (ht_gt : w.w_star + 1 ≤ w.b'.length) (hx2 : 1 ≤ countGe w.a' 2)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (T_sub : Finset ℕ) (hT_sub : T_sub ⊆ Finset.Icc 2 ctx.D) :
    2 * (w.b'.length - w.w_star + countGe w.a' 2 - 1) +
      (∑ h ∈ T_sub, (countGe w.b' h - z h)) ≤
      2 * Z.card + 1 + w.b_star := by
  have hZ_ge := fitBdry_Z_card_ge_of_x2_pos w ht_gt hx2 Z hH₀_deg
  set H₀ := deleteVertsEdges ctx.H Z
  obtain ⟨S_R, hSR_sub, hSR_card⟩ :=
    Finset.exists_subset_card_eq (by omega : countGe w.a' 2 - 1 ≤ Z.card)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ H₀.Adj u v ∨ (ctx.H.Adj u v ∧ (u ∈ S_R ∨ v ∈ S_R)))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hH0 | ⟨hH, hS⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl hH0.symm)
      · exact Or.inr (Or.inr ⟨hH.symm, hS.symm⟩)⟩⟩
    loopless := ⟨fun _ h => ctx.G.loopless.irrefl _ h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_kill := Finset.univ.filter (fun i : Fin w.a.length => ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S_R)
    let subK : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => u ≠ v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨hne, K, hK, hu, hv⟩ => ⟨hne.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩
    }
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], subK.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩))
    have hJkill_le : J_kill.card ≤ S_R.card := stars_touching_le_card cR S_R
    have hJK_le : J_K.card ≤ w.W₁ := by
      simpa [J_K, TrappedWitness.W₁] using star_absorb_le_half_sum (R_K := subK) cR (fun _ _ h => h.2)
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_kill ∪ J_K := by
      intro i hi
      by_contra hnot
      have hnk : i ∉ J_kill := fun h => hnot (Finset.mem_union_left _ h)
      have hnK : i ∉ J_K := fun h => hnot (Finset.mem_union_right _ h)
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hH0_of : ∀ l : Fin w.a[i], H₀.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel
          (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hH0 | ⟨_, hS⟩
        · exfalso; apply hnK; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_, K, hK, h0, hl⟩
          intro heq; exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2).symm
        · exact hH0
        · exfalso; apply hnk; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hS with h0 | hl
          · exact ⟨0, h0⟩
          · exact ⟨l.succ, hl⟩
      have hadj0 := hH0_of l0
      have hadj1 := hH0_of l1
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          H₀.neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (mem_neighborFinset ..).mpr hadj0
        · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset ..).mpr hadj1
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc2 := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, H₀.card_neighborFinset_eq_degree] at hc2
      have hdeg_le := hH₀_deg (cR ⟨i, 0⟩)
      omega
    have hcg_le : countGe w.a 2 ≤ S_R.card + w.W₁ := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..) (Nat.add_le_add hJkill_le hJK_le))
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ :=
      ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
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
    have hsub : J_K2 ⊆ Finset.univ.filter (fun i : Fin w.b.length =>
        ∃ l : Fin w.b[i], subB.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) := by
      intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, K, hK, l, h0, hl⟩
      have hadj := (cB.toHom.map_rel
        (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, K, hK, h0, hl⟩
    exact le_trans (Finset.card_le_card hsub) (by simpa [TrappedWitness.W₂, Ks₂] using hle)
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
    have hcard : J_rem.card + (J_X ∪ J_K2).card = w.b.length := by
      simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    have hu : (J_X ∪ J_K2).card ≤ J_X.card + J_K2.card := Finset.card_union_le ..
    omega
  set J_K := J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star)
  set J_ZB := J_rem \ J_K
  have hpart : J_K.card + J_ZB.card = J_rem.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => cB ⟨i, 0⟩ ∈ w.K_star) J_rem)
  have hJZB_H : ∀ i ∈ J_ZB, ∀ l : Fin w.b[i],
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧
      (cB ⟨i, 0⟩ ∈ Z \ S_R ∨ cB ⟨i, l.succ⟩ ∈ Z \ S_R) := by
    intro i hi l
    have hi_rem := (Finset.mem_sdiff.mp hi).1
    have hc_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun hK =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, hK⟩)
    have hnotX : ¬ ∃ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∈ ctx.X := fun h =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hnotK2 : ¬ ∃ K ∈ Ks₂, ∃ l' : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K := fun h =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have ⟨hG, hnotR⟩ := cB.toHom.map_rel
      (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hnotInt : ∀ K ∈ ctx.Ks, ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K) := by
      intro K hK hboth
      rcases hboth with ⟨h0, hl'⟩
      by_cases hK1 : K ∈ w.Ks₁
      · exact hnotR ⟨hG, Or.inl ⟨K, hK1, h0, hl'⟩⟩
      · by_cases hKs : K = w.K_star
        · exact hc_notK (hKs ▸ h0)
        · exact hnotK2 ⟨K, Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hKs, List.mem_toFinset.mpr hK⟩, hK1⟩, l, h0, hl'⟩
    have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      unfold CaseIICtx.H deleteVertsEdges
      exact ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, hnotInt⟩,
        fun h => hnotX ⟨0, h⟩, fun h => hnotX ⟨l.succ, h⟩⟩
    refine ⟨hH, ?_⟩
    by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l.succ⟩ ∈ Z
    · rcases hZ with h0 | hl
      · by_cases hS : cB ⟨i, 0⟩ ∈ S_R
        · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inl hS⟩)⟩ hnotR
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨h0, hS⟩)
      · by_cases hS : cB ⟨i, l.succ⟩ ∈ S_R
        · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inr hS⟩)⟩ hnotR
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hl, hS⟩)
    · push Not at hZ
      exact absurd ⟨hG, Or.inr (Or.inl ⟨hH, hZ.1, hZ.2⟩)⟩ hnotR
  have hJZB_card : J_ZB.card ≤ (Z \ S_R).card := by
    have hsub : J_ZB ⊆ Finset.univ.filter (fun i : Fin w.b.length =>
        ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z \ S_R) := by
      intro i hi
      have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
      let l0 : Fin w.b[i] := ⟨0, hpos⟩
      rcases (hJZB_H i hi l0).2 with h0 | hl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩
    exact le_trans (Finset.card_le_card hsub) (stars_touching_le_card cB (Z \ S_R))
  have hJZB_layer : ∀ h ∈ Finset.Icc 2 ctx.D, (J_ZB.filter (fun i => h ≤ w.b[i])).card ≤ z h := by
    intro h hh
    refine hhit_le_z w.b (ctx.G \ R) cB J_ZB (fun i hi l => (hJZB_H i hi l).1) (fun i hi => ?_) h hh
    have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    let l0 : Fin w.b[i] := ⟨0, hpos⟩
    rcases (hJZB_H i hi l0).2 with h0 | hl
    · exact ⟨0, (Finset.mem_sdiff.mp h0).1⟩
    · exact ⟨l0.succ, (Finset.mem_sdiff.mp hl).1⟩
  have hST_le_JK : ∑ h ∈ T_sub, (countGe w.b' h - z h) ≤ ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper : ∀ h ∈ T_sub, countGe w.b' h - z h ≤ (J_K.filter (fun i => h ≤ w.b[i])).card := fun h hh => by
      have hcg : countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := by
        dsimp only [TrappedWitness.b']
        exact countGe_drop_le_filter_card (w.W₂ + ctx.X.card) h J_rem
          (by have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..; omega)
          w.hb.2.2
      have hsub : J_rem.filter (fun i => h ≤ w.b[i]) ⊆
          J_K.filter (fun i => h ≤ w.b[i]) ∪ J_ZB.filter (fun i => h ≤ w.b[i]) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hi_rem, hbi⟩
        by_cases hK : i ∈ J_K
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK, hbi⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi_rem, hK⟩, hbi⟩)
      have hle_u := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have hzb := hJZB_layer h (hT_sub hh)
      omega
    exact le_trans (Finset.sum_le_sum hper) (sum_filter_le_sum_sub_one w.hb ctx.D J_K T_sub hT_sub)
  -- Vertex + boundary-edge accounting for `J_K` inside `w.K_star`:
  let V_K : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ w.K_star
  let B_i : (i : Fin w.b.length) → Finset (Fin w.b[i]) := fun i =>
    Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star)
  have hper_JK : ∀ i ∈ J_K, w.b[i] + 1 ≤ (V_K i).card + (B_i i).card := by
    intro i hi
    have hc0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    have hleaf_inj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
      fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
    let L_in := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
    have hL_part : L_in.card + (B_i i).card = w.b[i] := by
      simpa [L_in, B_i, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w.b[i])))
          (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
    have hVK_ge : L_in.card + 1 ≤ (V_K i).card := by
      have hsub : insert (cB ⟨i, 0⟩) (L_in.image (fun l => cB ⟨i, l.succ⟩)) ⊆ V_K i := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
        · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hl).2⟩
      have hnotm : cB ⟨i, 0⟩ ∉ L_in.image (fun l => cB ⟨i, l.succ⟩) := by
        rintro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotm, Finset.card_image_of_injective _ hleaf_inj] at hc; omega
    omega
  have hVK_disj : (J_K : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
    intro i₁ _ i₂ _ hne
    change Disjoint (V_K i₁) (V_K i₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
    exact hne (congrArg Sigma.fst (cB.injective heq)).symm
  have hVK_sum : ∑ i ∈ J_K, (V_K i).card ≤ w.K_star.card := by
    rw [← Finset.card_biUnion hVK_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hBi_le_deg : ∀ i ∈ J_K, (B_i i).card ≤ (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := by
    intro i hi
    have hc0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun l => cB ⟨i, l.succ⟩) (fun l hl => ?_)
      (fun _ _ _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2))
    have hnotK : cB ⟨i, l.succ⟩ ∉ w.K_star := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
    have hG := (cB.toHom.map_rel
      (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    dsimp only
    rw [Finset.mem_coe, mem_neighborFinset, delIntEdgesList_adj_iff]
    refine ⟨hG, fun K hK ⟨h0, hlK⟩ => ?_⟩
    by_cases hEq : K = w.K_star
    · exact hnotK (hEq ▸ hlK)
    · exact Finset.disjoint_left.mp (ctx.hdisj.forall hK w.hK hEq) h0 hc0K
  have hBi_sum : ∑ i ∈ J_K, (B_i i).card ≤ w.b_star := by
    have h1 : ∑ i ∈ J_K, (B_i i).card ≤ ∑ i ∈ J_K, (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) :=
      Finset.sum_le_sum hBi_le_deg
    have h2 : ∑ i ∈ J_K, (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) =
        ∑ x ∈ J_K.image (fun i => cB ⟨i, 0⟩), (delIntEdgesList ctx.G ctx.Ks).degree x := by
      symm; refine Finset.sum_image (fun i₁ _ i₂ _ heq => congrArg Sigma.fst (cB.injective heq))
    have hsub_img : J_K.image (fun i => cB ⟨i, 0⟩) ⊆ w.K_star := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    have h3 := Finset.sum_le_sum_of_subset hsub_img (f := fun x => (delIntEdgesList ctx.G ctx.Ks).degree x)
    exact le_trans h1 (h2 ▸ le_trans h3 w.hbstar_deg)
  have hJK_sum_eq : ∑ i ∈ J_K, (w.b[i] + 1) = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper : ∀ i ∈ J_K, w.b[i] + 1 = 2 + (w.b[i] - 1) := fun i _ => by
      have hpos : 1 ≤ w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
      omega
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hJK_tot : 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) ≤ 2 * w.w_star + 1 + w.b_star := by
    have hKcard := w.hK_card
    have hsum_le : ∑ i ∈ J_K, (w.b[i] + 1) ≤ (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_i i).card := by
      calc ∑ i ∈ J_K, (w.b[i] + 1)
          ≤ ∑ i ∈ J_K, ((V_K i).card + (B_i i).card) := Finset.sum_le_sum hper_JK
        _ = (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_i i).card := Finset.sum_add_distrib
    omega
  have hsdiff : (Z \ S_R).card + S_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hSR_sub
  omega

set_option maxHeartbeats 400000 in
/-- Core zero-`b*` `Z`-accounting lemma assuming `(Z ∩ w.K_star).card ≤ countGe w.a' 2 - 1`. -/
lemma fitBdry_Z_card_tight_of_ZK_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (ht_gt : w.w_star + 1 ≤ w.b'.length) (hx2 : 1 ≤ countGe w.a' 2)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZK_le : (Z ∩ w.K_star).card ≤ countGe w.a' 2 - 1)
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (T_sub : Finset ℕ) (hT_sub : T_sub ⊆ Finset.Icc 2 ctx.D) :
    2 * (w.b'.length - w.w_star + countGe w.a' 2 - 1) +
      (∑ h ∈ T_sub, (countGe w.b' h - z h)) ≤
      2 * Z.card + 1 := by
  have hZ_ge := fitBdry_Z_card_ge_of_x2_pos w ht_gt hx2 Z hH₀_deg
  set H₀ := deleteVertsEdges ctx.H Z
  set Z_K := Z ∩ w.K_star
  have hZout_ge : countGe w.a' 2 - 1 - Z_K.card ≤ (Z \ Z_K).card := by
    have hsub_ZK : Z_K ⊆ Z := Finset.inter_subset_left
    have := Finset.card_sdiff_add_card_eq_card hsub_ZK
    omega
  obtain ⟨S_out, hSout_sub, hSout_card⟩ := Finset.exists_subset_card_eq hZout_ge
  set S_R := Z_K ∪ S_out
  have hSR_sub : S_R ⊆ Z :=
    Finset.union_subset Finset.inter_subset_left (Finset.Subset.trans hSout_sub Finset.sdiff_subset)
  have hSR_disj : Disjoint Z_K S_out := by
    rw [Finset.disjoint_left]; intro x hx1 hx2'
    exact (Finset.mem_sdiff.mp (hSout_sub hx2')).2 hx1
  have hSR_card : S_R.card = countGe w.a' 2 - 1 := by
    rw [Finset.card_union_of_disjoint hSR_disj, hSout_card]; omega
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ H₀.Adj u v ∨ (ctx.H.Adj u v ∧ (u ∈ S_R ∨ v ∈ S_R)))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hH0 | ⟨hH, hS⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl hH0.symm)
      · exact Or.inr (Or.inr ⟨hH.symm, hS.symm⟩)⟩⟩
    loopless := ⟨fun _ h => ctx.G.loopless.irrefl _ h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_kill := Finset.univ.filter (fun i : Fin w.a.length => ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S_R)
    let subK : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => u ≠ v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨hne, K, hK, hu, hv⟩ => ⟨hne.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩
    }
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], subK.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩))
    have hJkill_le : J_kill.card ≤ S_R.card := stars_touching_le_card cR S_R
    have hJK_le : J_K.card ≤ w.W₁ := by
      simpa [J_K, TrappedWitness.W₁] using star_absorb_le_half_sum (R_K := subK) cR (fun _ _ h => h.2)
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_kill ∪ J_K := by
      intro i hi
      by_contra hnot
      have hnk : i ∉ J_kill := fun h => hnot (Finset.mem_union_left _ h)
      have hnK : i ∉ J_K := fun h => hnot (Finset.mem_union_right _ h)
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hH0_of : ∀ l : Fin w.a[i], H₀.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel
          (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hH0 | ⟨_, hS⟩
        · exfalso; apply hnK; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_, K, hK, h0, hl⟩
          intro heq; exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2).symm
        · exact hH0
        · exfalso; apply hnk; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hS with h0 | hl
          · exact ⟨0, h0⟩
          · exact ⟨l.succ, hl⟩
      have hadj0 := hH0_of l0
      have hadj1 := hH0_of l1
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          H₀.neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (mem_neighborFinset ..).mpr hadj0
        · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset ..).mpr hadj1
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc2 := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, H₀.card_neighborFinset_eq_degree] at hc2
      have hdeg_le := hH₀_deg (cR ⟨i, 0⟩)
      omega
    have hcg_le : countGe w.a 2 ≤ S_R.card + w.W₁ := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..) (Nat.add_le_add hJkill_le hJK_le))
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ :=
      ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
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
    have hsub : J_K2 ⊆ Finset.univ.filter (fun i : Fin w.b.length =>
        ∃ l : Fin w.b[i], subB.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) := by
      intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, K, hK, l, h0, hl⟩
      have hadj := (cB.toHom.map_rel
        (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, K, hK, h0, hl⟩
    exact le_trans (Finset.card_le_card hsub) (by simpa [TrappedWitness.W₂, Ks₂] using hle)
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
    have hcard : J_rem.card + (J_X ∪ J_K2).card = w.b.length := by
      simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    have hu : (J_X ∪ J_K2).card ≤ J_X.card + J_K2.card := Finset.card_union_le ..
    omega
  set J_K := J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star)
  set J_ZB := J_rem \ J_K
  have hpart : J_K.card + J_ZB.card = J_rem.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => cB ⟨i, 0⟩ ∈ w.K_star) J_rem)
  have hJZB_H : ∀ i ∈ J_ZB, ∀ l : Fin w.b[i],
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧
      (cB ⟨i, 0⟩ ∈ Z \ S_R ∨ cB ⟨i, l.succ⟩ ∈ Z \ S_R) := by
    intro i hi l
    have hi_rem := (Finset.mem_sdiff.mp hi).1
    have hc_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun hK =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, hK⟩)
    have hnotX : ¬ ∃ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∈ ctx.X := fun h =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hnotK2 : ¬ ∃ K ∈ Ks₂, ∃ l' : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K := fun h =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have ⟨hG, hnotR⟩ := cB.toHom.map_rel
      (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hnotInt : ∀ K ∈ ctx.Ks, ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K) := by
      intro K hK hboth
      rcases hboth with ⟨h0, hl'⟩
      by_cases hK1 : K ∈ w.Ks₁
      · exact hnotR ⟨hG, Or.inl ⟨K, hK1, h0, hl'⟩⟩
      · by_cases hKs : K = w.K_star
        · exact hc_notK (hKs ▸ h0)
        · exact hnotK2 ⟨K, Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hKs, List.mem_toFinset.mpr hK⟩, hK1⟩, l, h0, hl'⟩
    have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      unfold CaseIICtx.H deleteVertsEdges
      exact ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, hnotInt⟩,
        fun h => hnotX ⟨0, h⟩, fun h => hnotX ⟨l.succ, h⟩⟩
    refine ⟨hH, ?_⟩
    by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l.succ⟩ ∈ Z
    · rcases hZ with h0 | hl
      · by_cases hS : cB ⟨i, 0⟩ ∈ S_R
        · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inl hS⟩)⟩ hnotR
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨h0, hS⟩)
      · by_cases hS : cB ⟨i, l.succ⟩ ∈ S_R
        · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inr hS⟩)⟩ hnotR
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hl, hS⟩)
    · push Not at hZ
      exact absurd ⟨hG, Or.inr (Or.inl ⟨hH, hZ.1, hZ.2⟩)⟩ hnotR
  have hJZB_layer : ∀ h ∈ Finset.Icc 2 ctx.D, (J_ZB.filter (fun i => h ≤ w.b[i])).card ≤ z h := by
    intro h hh
    refine hhit_le_z w.b (ctx.G \ R) cB J_ZB (fun i hi l => (hJZB_H i hi l).1) (fun i hi => ?_) h hh
    have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    let l0 : Fin w.b[i] := ⟨0, hpos⟩
    rcases (hJZB_H i hi l0).2 with h0 | hl
    · exact ⟨0, (Finset.mem_sdiff.mp h0).1⟩
    · exact ⟨l0.succ, (Finset.mem_sdiff.mp hl).1⟩
  have hST_le_JK : ∑ h ∈ T_sub, (countGe w.b' h - z h) ≤ ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper : ∀ h ∈ T_sub, countGe w.b' h - z h ≤ (J_K.filter (fun i => h ≤ w.b[i])).card := fun h hh => by
      have hcg : countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := by
        dsimp only [TrappedWitness.b']
        exact countGe_drop_le_filter_card (w.W₂ + ctx.X.card) h J_rem
          (by have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..; omega)
          w.hb.2.2
      have hsub : J_rem.filter (fun i => h ≤ w.b[i]) ⊆
          J_K.filter (fun i => h ≤ w.b[i]) ∪ J_ZB.filter (fun i => h ≤ w.b[i]) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hi_rem, hbi⟩
        by_cases hK : i ∈ J_K
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK, hbi⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi_rem, hK⟩, hbi⟩)
      have hle_u := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have hzb := hJZB_layer h (hT_sub hh)
      omega
    exact le_trans (Finset.sum_le_sum hper) (sum_filter_le_sum_sub_one w.hb ctx.D J_K T_sub hT_sub)
  let V_K : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ w.K_star
  let B_v : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∉ w.K_star)).image (fun l => cB ⟨i, l.succ⟩)
  let Z_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ (Z \ S_R)
  have hper_JK : ∀ i ∈ J_K, w.b[i] + 1 ≤ (V_K i).card + (B_v i).card := by
    intro i hi
    have hc0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    have hleaf_inj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
      fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
    let L_in := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
    let L_out := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star)
    have hL_part : L_in.card + L_out.card = w.b[i] := by
      simpa [L_in, L_out, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w.b[i])))
          (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
    have hBv_card : (B_v i).card = L_out.card := Finset.card_image_of_injective _ hleaf_inj
    have hVK_ge : L_in.card + 1 ≤ (V_K i).card := by
      have hsub : insert (cB ⟨i, 0⟩) (L_in.image (fun l => cB ⟨i, l.succ⟩)) ⊆ V_K i := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
        · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hl).2⟩
      have hnotm : cB ⟨i, 0⟩ ∉ L_in.image (fun l => cB ⟨i, l.succ⟩) := by
        rintro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotm, Finset.card_image_of_injective _ hleaf_inj] at hc; omega
    omega
  have hBv_sub_ZSR : ∀ i ∈ J_K, B_v i ⊆ Z \ S_R := by
    intro i hi x hx
    rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
    have hc0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    have hnotK : cB ⟨i, l.succ⟩ ∉ w.K_star := (Finset.mem_filter.mp hl).2
    have hi_rem : i ∈ J_rem := (Finset.mem_filter.mp hi).1
    have hnotX : ¬ ∃ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∈ ctx.X := fun h =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have ⟨hG, hnotR⟩ := cB.toHom.map_rel
      (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hnotInt : ∀ K ∈ ctx.Ks, ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K) := by
      intro K hK hboth
      rcases hboth with ⟨h0, hlK⟩
      by_cases hEq : K = w.K_star
      · exact hnotK (hEq ▸ hlK)
      · exact Finset.disjoint_left.mp (ctx.hdisj.forall hK w.hK hEq) h0 hc0K
    have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      unfold CaseIICtx.H deleteVertsEdges
      exact ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, hnotInt⟩,
        fun h => hnotX ⟨0, h⟩, fun h => hnotX ⟨l.succ, h⟩⟩
    by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l.succ⟩ ∈ Z
    · rcases hZ with h0 | hlZ
      · exfalso
        have hS : cB ⟨i, 0⟩ ∈ S_R := Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h0, hc0K⟩)
        exact hnotR ⟨hG, Or.inr (Or.inr ⟨hH, Or.inl hS⟩)⟩
      · by_cases hS : cB ⟨i, l.succ⟩ ∈ S_R
        · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inr hS⟩)⟩ hnotR
        · exact Finset.mem_sdiff.mpr ⟨hlZ, hS⟩
    · push Not at hZ
      exact absurd ⟨hG, Or.inr (Or.inl ⟨hH, hZ.1, hZ.2⟩)⟩ hnotR
  have hBv_le_Zi : ∀ i ∈ J_K, B_v i ⊆ Z_i i := fun i hi x hx => by
    have h1 := hBv_sub_ZSR i hi hx
    rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, h1⟩
  have hZi_pos : ∀ i ∈ J_ZB, 1 ≤ (Z_i i).card := fun i hi => by
    have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    let l0 : Fin w.b[i] := ⟨0, hpos⟩
    rcases (hJZB_H i hi l0).2 with h0 | hl
    · exact Finset.card_pos.mpr ⟨cB ⟨i, 0⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h0⟩⟩
    · exact Finset.card_pos.mpr ⟨cB ⟨i, l0.succ⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hl⟩⟩
  have hZi_disj : (J_rem : Set (Fin w.b.length)).PairwiseDisjoint Z_i := by
    intro i₁ _ i₂ _ hne
    change Disjoint (Z_i i₁) (Z_i i₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
    exact hne (congrArg Sigma.fst (cB.injective heq)).symm
  have hZi_tot : (∑ i ∈ J_K, (B_v i).card) + J_ZB.card ≤ (Z \ S_R).card := by
    have h1 : (∑ i ∈ J_K, (B_v i).card) ≤ ∑ i ∈ J_K, (Z_i i).card :=
      Finset.sum_le_sum (fun i hi => Finset.card_le_card (hBv_le_Zi i hi))
    have h2 : J_ZB.card ≤ ∑ i ∈ J_ZB, (Z_i i).card := by
      calc J_ZB.card = ∑ _i ∈ J_ZB, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ J_ZB, (Z_i i).card := Finset.sum_le_sum hZi_pos
    have h3 : (∑ i ∈ J_K, (Z_i i).card) + (∑ i ∈ J_ZB, (Z_i i).card) = ∑ i ∈ J_rem, (Z_i i).card := by
      rw [add_comm]
      exact Finset.sum_sdiff (Finset.filter_subset (fun i => cB ⟨i, 0⟩ ∈ w.K_star) J_rem)
    have h4 : ∑ i ∈ J_rem, (Z_i i).card ≤ (Z \ S_R).card := by
      rw [← Finset.card_biUnion hZi_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    omega
  have hVK_disj : (J_K : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
    intro i₁ _ i₂ _ hne
    change Disjoint (V_K i₁) (V_K i₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
    exact hne (congrArg Sigma.fst (cB.injective heq)).symm
  have hVK_sum : ∑ i ∈ J_K, (V_K i).card ≤ w.K_star.card := by
    rw [← Finset.card_biUnion hVK_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hJK_sum_eq : ∑ i ∈ J_K, (w.b[i] + 1) = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper : ∀ i : Fin w.b.length, w.b[i] + 1 = 2 + (w.b[i] - 1) := fun i => by
      have hpos : 1 ≤ w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
      omega
    calc ∑ i ∈ J_K, (w.b[i] + 1) = ∑ i ∈ J_K, (2 + (w.b[i] - 1)) := Finset.sum_congr rfl (fun i _ => hper i)
      _ = (∑ _i ∈ J_K, 2) + ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_add_distrib
      _ = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hJK_tot : 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) ≤ w.K_star.card + ∑ i ∈ J_K, (B_v i).card := by
    have hsum_le : ∑ i ∈ J_K, (w.b[i] + 1) ≤ (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_v i).card := by
      calc ∑ i ∈ J_K, (w.b[i] + 1)
          ≤ ∑ i ∈ J_K, ((V_K i).card + (B_v i).card) := Finset.sum_le_sum hper_JK
        _ = (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_v i).card := Finset.sum_add_distrib
    omega
  have hKcard := w.hK_card
  have hsdiff : (Z \ S_R).card + S_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hSR_sub
  clear hJZB_H hJZB_layer hBv_sub_ZSR hBv_le_Zi hZi_pos hZi_disj hVK_disj hper_JK hH₀_deg hhit_le_z hnoRed
  omega

/-- Zero-`b*` `Z`-accounting lemma when `w.b_star < 2 * countGe w.a' 2`. -/
lemma fitBdry_Z_card_tight_noBstar {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (ht_gt : w.w_star + 1 ≤ w.b'.length) (hx2 : 1 ≤ countGe w.a' 2)
    (hb_lt : w.b_star < 2 * countGe w.a' 2)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZ_ge2 : ∀ u ∈ Z, 2 ≤ ctx.H.degree u)
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (T_sub : Finset ℕ) (hT_sub : T_sub ⊆ Finset.Icc 2 ctx.D) :
    2 * (w.b'.length - w.w_star + countGe w.a' 2 - 1) +
      (∑ h ∈ T_sub, (countGe w.b' h - z h)) ≤
      2 * Z.card + 1 := by
  have hZK_le : (Z ∩ w.K_star).card ≤ countGe w.a' 2 - 1 := by
    have h1 : 2 * (Z ∩ w.K_star).card ≤ ∑ u ∈ Z ∩ w.K_star, ctx.H.degree u := by
      calc 2 * (Z ∩ w.K_star).card = ∑ _u ∈ Z ∩ w.K_star, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ Z ∩ w.K_star, ctx.H.degree u := Finset.sum_le_sum (fun u hu => hZ_ge2 u (Finset.mem_inter.mp hu).1)
    have h2 : ∑ u ∈ Z ∩ w.K_star, ctx.H.degree u ≤ ∑ u ∈ Z ∩ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree u :=
      Finset.sum_le_sum (fun u _ => SimpleGraph.degree_le_of_le (deleteVertsEdges_le _ _))
    have h3 : ∑ u ∈ Z ∩ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree u ≤
        ∑ u ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree u :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have := w.hbstar_deg; omega
  exact fitBdry_Z_card_tight_of_ZK_le w ht_gt hx2 Z z hH₀_deg hZK_le hhit_le_z T_sub hT_sub

set_option maxHeartbeats 600000 in
/-- **Unified `Z`-accounting lemma** (`b* - 2 * (x₂ - 1)`):
For any `Z` with `Δ(H \ Z) ≤ 1` and `∀ u ∈ Z, 2 ≤ H.degree u`,
`2 * (t - w* + x₂ - 1) + ∑ h ∈ T_sub, (y_h - z h) ≤ 2 * Z.card + 1 + (b* - 2 * (x₂ - 1))`. -/
lemma fitBdry_Z_card_tight_unified {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (ht_gt : w.w_star + 1 ≤ w.b'.length) (hx2 : 1 ≤ countGe w.a' 2)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZ_ge2 : ∀ u ∈ Z, 2 ≤ ctx.H.degree u)
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (T_sub : Finset ℕ) (hT_sub : T_sub ⊆ Finset.Icc 2 ctx.D) :
    2 * (w.b'.length - w.w_star + countGe w.a' 2 - 1) +
      (∑ h ∈ T_sub, (countGe w.b' h - z h)) ≤
      2 * Z.card + 1 + (w.b_star - 2 * (countGe w.a' 2 - 1)) := by
  by_cases hZK_le : (Z ∩ w.K_star).card ≤ countGe w.a' 2 - 1
  · exact le_trans (fitBdry_Z_card_tight_of_ZK_le w ht_gt hx2 Z z hH₀_deg hZK_le hhit_le_z T_sub hT_sub)
      (Nat.le_add_right ..)
  -- Otherwise `countGe w.a' 2 - 1 < (Z ∩ w.K_star).card`: pick `S_R ⊆ Z ∩ w.K_star` of size `x₂ - 1`!
  set H₀ := deleteVertsEdges ctx.H Z
  obtain ⟨S_R, hSR_sub_ZK, hSR_card⟩ :=
    Finset.exists_subset_card_eq (by omega : countGe w.a' 2 - 1 ≤ (Z ∩ w.K_star).card)
  have hSR_sub_Z : S_R ⊆ Z := Finset.Subset.trans hSR_sub_ZK Finset.inter_subset_left
  have hSR_sub_K : S_R ⊆ w.K_star := Finset.Subset.trans hSR_sub_ZK Finset.inter_subset_right
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ H₀.Adj u v ∨ (ctx.H.Adj u v ∧ (u ∈ S_R ∨ v ∈ S_R)))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hH0 | ⟨hH, hS⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl hH0.symm)
      · exact Or.inr (Or.inr ⟨hH.symm, hS.symm⟩)⟩⟩
    loopless := ⟨fun _ h => ctx.G.loopless.irrefl _ h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_kill := Finset.univ.filter (fun i : Fin w.a.length => ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S_R)
    let subK : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => u ≠ v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨hne, K, hK, hu, hv⟩ => ⟨hne.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩
    }
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], subK.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩))
    have hJkill_le : J_kill.card ≤ S_R.card := stars_touching_le_card cR S_R
    have hJK_le : J_K.card ≤ w.W₁ := by
      dsimp only [J_K, TrappedWitness.W₁]
      convert star_absorb_le_half_sum (R_K := subK) cR (fun _ _ h => h.2)
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_K ∪ J_kill := by
      intro i hi
      by_contra hn
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      have hnotK : i ∉ J_K := fun h => hn (Finset.mem_union_left _ h)
      have hnotS : i ∉ J_kill := fun h => hn (Finset.mem_union_right _ h)
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hH0_of : ∀ l : Fin w.a[i], H₀.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel
          (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hH0 | ⟨_, hS⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj.1.ne, K, hK, h0, hl⟩) hnotK
        · exact hH0
        · rcases hS with h0 | hl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩) hnotS
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hl⟩) hnotS
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          H₀.neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l0)
        · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l1)
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc2 := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, SimpleGraph.card_neighborFinset_eq_degree] at hc2
      have := hH₀_deg (cR ⟨i, 0⟩); omega
    have hcg_le : countGe w.a 2 ≤ w.W₁ + S_R.card := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..) (by omega))
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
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
    have hsub : Finset.univ ⊆ J_rem ∪ (J_X ∪ J_K2) := fun i _ => by
      by_cases h : i ∈ J_X ∪ J_K2
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    have hcu := Finset.card_union_le J_X J_K2
    rw [Finset.card_univ, Fintype.card_fin] at hc
    dsimp only [TrappedWitness.b', TrappedWitness.W₂] at hJK2 ⊢
    rw [List.length_drop]; omega
  set J_K := J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star)
  set J_ZB := J_rem \ J_K
  have hJrem_split : J_K.card + J_ZB.card = J_rem.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => cB ⟨i, 0⟩ ∈ w.K_star) J_rem)
    change J_ZB.card + J_K.card = J_rem.card at h1; omega
  have hJZB_H : ∀ i ∈ J_ZB, ∀ l : Fin w.b[i],
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ (cB ⟨i, 0⟩ ∈ Z \ S_R ∨ cB ⟨i, l.succ⟩ ∈ Z \ S_R) := by
    intro i hi l
    rcases Finset.mem_sdiff.mp hi with ⟨hi_rem, hnotK⟩
    have h0_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun h => hnotK (Finset.mem_filter.mpr ⟨hi_rem, h⟩)
    have hnX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ h)
    have hnK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ h)
    have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hG : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.1
    have hnotR : ¬ R.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.2
    have h0X : cB ⟨i, 0⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
    have hlX : cB ⟨i, l.succ⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
    have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, ?_⟩, h0X, hlX⟩
      intro K hKm ⟨h0K, hlK⟩
      by_cases hKe : K = w.K_star
      · subst hKe; exact h0_notK h0K
      · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
          Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hnotR ⟨hG, Or.inl ⟨K, h1, h0K, hlK⟩⟩
        · exact hnK2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, h0K, hlK⟩)
    refine ⟨hH, ?_⟩
    by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l.succ⟩ ∈ Z
    · rcases hZ with h0Z | hlZ
      · left; exact Finset.mem_sdiff.mpr ⟨h0Z, fun hS => hnotR ⟨hG, Or.inr (Or.inr ⟨hH, Or.inl hS⟩)⟩⟩
      · right; exact Finset.mem_sdiff.mpr ⟨hlZ, fun hS => hnotR ⟨hG, Or.inr (Or.inr ⟨hH, Or.inr hS⟩)⟩⟩
    · push Not at hZ
      exact absurd ⟨hG, Or.inr (Or.inl ⟨hH, hZ.1, hZ.2⟩)⟩ hnotR
  have hJZB_card : J_ZB.card ≤ (Z \ S_R).card := by
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card cB (Z \ S_R))
    have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    let l0 : Fin w.b[i] := ⟨0, hpos⟩
    rcases (hJZB_H i hi l0).2 with h0 | hl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩
  have hJZB_layer : ∀ h ∈ Finset.Icc 2 ctx.D, (J_ZB.filter (fun i => h ≤ w.b[i])).card ≤ z h := fun h hh => by
    refine hhit_le_z w.b (ctx.G \ R) cB J_ZB (fun i hi l => (hJZB_H i hi l).1) (fun i hi => ?_) h hh
    have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    let l0 : Fin w.b[i] := ⟨0, hpos⟩
    rcases (hJZB_H i hi l0).2 with h0 | hl
    · exact ⟨0, (Finset.mem_sdiff.mp h0).1⟩
    · exact ⟨l0.succ, (Finset.mem_sdiff.mp hl).1⟩
  have hlayer_sum : ∑ h ∈ T_sub, (countGe w.b' h - z h) ≤ ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper_h : ∀ h ∈ T_sub, countGe w.b' h - z h ≤ (J_K.filter (fun i => h ≤ w.b[i])).card := fun h hh => by
      have hdrop : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
        ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
      have hsub : Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i]) ⊆
          (J_K.filter (fun i => h ≤ w.b[i])) ∪ (J_ZB.filter (fun i => h ≤ w.b[i])) ∪ (J_X ∪ J_K2) := by
        intro i hi; have hge : h ≤ w.b[i] := (Finset.mem_filter.mp hi).2
        by_cases h1 : i ∈ J_X ∪ J_K2
        · exact Finset.mem_union_right _ h1
        · have hi_rem : i ∈ J_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩
          by_cases h2 : i ∈ J_K
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h2, hge⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi_rem, h2⟩, hge⟩))
      have hc := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..)
        (Nat.add_le_add (Finset.card_union_le ..) (Finset.card_union_le ..)))
      have hzb := hJZB_layer h (hT_sub hh)
      rw [← countGe_eq_card_fin] at hc; omega
    calc ∑ h ∈ T_sub, (countGe w.b' h - z h)
        ≤ ∑ h ∈ T_sub, (J_K.filter (fun i => h ≤ w.b[i])).card := Finset.sum_le_sum hper_h
      _ ≤ ∑ h ∈ Finset.Icc 2 ctx.D, (J_K.filter (fun i => h ≤ w.b[i])).card :=
          Finset.sum_le_sum_of_subset hT_sub
      _ = ∑ i ∈ J_K, ((Finset.Icc 2 ctx.D).filter (fun h => h ≤ w.b[i])).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      _ ≤ ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_le_sum (fun i _ => by
          have hsub : (Finset.Icc 2 ctx.D).filter (fun h => h ≤ w.b[i]) ⊆ Finset.Icc 2 w.b[i] :=
            fun h hh => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1,
              (Finset.mem_filter.mp hh).2⟩
          exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega))
  -- For `i ∈ J_K`, every non-`K_star` leaf is reached by an edge of `ctx.H` from `cB ⟨i, 0⟩ ∈ w.K_star \ S_R`!
  let V_K : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ w.K_star
  let B_v : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∉ w.K_star)).image (fun l => cB ⟨i, l.succ⟩)
  have hper_JK : ∀ i ∈ J_K, w.b[i] + 1 ≤ (V_K i).card + (B_v i).card := fun i hi => by
    have hinj : Function.Injective (fun l : Fin (w.b[i] + 1) => cB ⟨i, l⟩) := fun l1 l2 h => by
      have := eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2; exact this
    have h0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    have hsub : (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩) ⊆ V_K i ∪ B_v i := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
      by_cases hxK : cB ⟨i, l⟩ ∈ w.K_star
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hxK⟩)
      · refine Finset.mem_union_right _ ?_
        cases l using Fin.cases with
        | zero => exact absurd h0K hxK
        | succ l' => exact Finset.mem_image.mpr ⟨l', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK⟩, rfl⟩
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hc; exact hc
  have hBv_le_deg : ∀ i ∈ J_K, (B_v i).card ≤
      if cB ⟨i, 0⟩ ∈ w.K_star \ S_R then (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) else 0 := fun i hi => by
    have hi_rem : i ∈ J_rem := (Finset.mem_filter.mp hi).1
    have h0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    have hnX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ h)
    have hnK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ h)
    have h0X : cB ⟨i, 0⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
    by_cases h0S : cB ⟨i, 0⟩ ∈ S_R
    · have h0_not : cB ⟨i, 0⟩ ∉ w.K_star \ S_R := fun h => (Finset.mem_sdiff.mp h).2 h0S
      rw [if_neg h0_not]
      have hempty : B_v i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx; rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
        have hnotK : cB ⟨i, l.succ⟩ ∉ w.K_star := (Finset.mem_filter.mp hl).2
        have hlX : cB ⟨i, l.succ⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
        have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
        have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
          refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hadj.1, ?_⟩, h0X, hlX⟩
          intro K hKm ⟨h0K', hlK'⟩
          by_cases hKe : K = w.K_star
          · subst hKe; exact hnotK hlK'
          · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
              Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
            by_cases h1 : K ∈ w.Ks₁
            · exact hadj.2 ⟨hadj.1, Or.inl ⟨K, h1, h0K', hlK'⟩⟩
            · exact hnK2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, h0K', hlK'⟩)
        exact hadj.2 ⟨hadj.1, Or.inr (Or.inr ⟨hH, Or.inl h0S⟩)⟩
      rw [hempty]; exact le_rfl
    · rw [if_pos (Finset.mem_sdiff.mpr ⟨h0K, h0S⟩)]
      have hsub : B_v i ⊆ (delIntEdgesList ctx.G ctx.Ks).neighborFinset (cB ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
        have hnotK : cB ⟨i, l.succ⟩ ∉ w.K_star := (Finset.mem_filter.mp hl).2
        have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
        refine (SimpleGraph.mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hadj.1, ?_⟩)
        intro K hKm ⟨h0K', hlK'⟩
        by_cases hKe : K = w.K_star
        · subst hKe; exact hnotK hlK'
        · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
            Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
          by_cases h1 : K ∈ w.Ks₁
          · exact hadj.2 ⟨hadj.1, Or.inl ⟨K, h1, h0K', hlK'⟩⟩
          · exact hnK2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, h0K', hlK'⟩)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
  have hBv_sum : ∑ i ∈ J_K, (B_v i).card ≤ w.b_star - 2 * (countGe w.a' 2 - 1) := by
    let J_K' := J_K.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star \ S_R)
    have h1 : ∑ i ∈ J_K, (B_v i).card ≤ ∑ i ∈ J_K', (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := by
      calc ∑ i ∈ J_K, (B_v i).card
          ≤ ∑ i ∈ J_K, (if cB ⟨i, 0⟩ ∈ w.K_star \ S_R then (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) else 0) :=
            Finset.sum_le_sum hBv_le_deg
        _ = ∑ i ∈ J_K', (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) :=
            (Finset.sum_filter (s := J_K) (p := fun i => cB ⟨i, 0⟩ ∈ w.K_star \ S_R)
              (f := fun i => (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩))).symm
    have hinj : Set.InjOn (fun i : Fin w.b.length => cB ⟨i, 0⟩) J_K' := fun i₁ _ i₂ _ h =>
      congrArg Sigma.fst (cB.injective h)
    have hsub_img : J_K'.image (fun i => cB ⟨i, 0⟩) ⊆ w.K_star \ S_R := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    have h2 : ∑ i ∈ J_K', (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) ≤
        ∑ u ∈ w.K_star \ S_R, (delIntEdgesList ctx.G ctx.Ks).degree u := by
      rw [← Finset.sum_image (f := fun u => (delIntEdgesList ctx.G ctx.Ks).degree u) hinj]
      exact Finset.sum_le_sum_of_subset hsub_img
    have hSR_deg : 2 * S_R.card ≤ ∑ u ∈ S_R, (delIntEdgesList ctx.G ctx.Ks).degree u := by
      calc 2 * S_R.card = ∑ _u ∈ S_R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ S_R, ctx.H.degree u := Finset.sum_le_sum (fun u hu => hZ_ge2 u (hSR_sub_Z hu))
        _ ≤ ∑ u ∈ S_R, (delIntEdgesList ctx.G ctx.Ks).degree u :=
            Finset.sum_le_sum (fun u _ => SimpleGraph.degree_le_of_le (deleteVertsEdges_le _ _))
    have hsplit : (∑ u ∈ S_R, (delIntEdgesList ctx.G ctx.Ks).degree u) +
        (∑ u ∈ w.K_star \ S_R, (delIntEdgesList ctx.G ctx.Ks).degree u) =
        ∑ u ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree u := by
      rw [add_comm]; exact Finset.sum_sdiff hSR_sub_K
    have htot := w.hbstar_deg
    omega
  have hVK_disj : (J_K : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
    intro i₁ _ i₂ _ hne
    change Disjoint (V_K i₁) (V_K i₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
    exact hne (congrArg Sigma.fst (cB.injective heq)).symm
  have hVK_sum : ∑ i ∈ J_K, (V_K i).card ≤ w.K_star.card := by
    rw [← Finset.card_biUnion hVK_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hJK_sum_eq : ∑ i ∈ J_K, (w.b[i] + 1) = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper : ∀ i : Fin w.b.length, w.b[i] + 1 = 2 + (w.b[i] - 1) := fun i => by
      have hpos : 1 ≤ w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
      omega
    calc ∑ i ∈ J_K, (w.b[i] + 1) = ∑ i ∈ J_K, (2 + (w.b[i] - 1)) := Finset.sum_congr rfl (fun i _ => hper i)
      _ = (∑ _i ∈ J_K, 2) + ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_add_distrib
      _ = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hJK_tot : 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) ≤ w.K_star.card + ∑ i ∈ J_K, (B_v i).card := by
    have hsum_le : ∑ i ∈ J_K, (w.b[i] + 1) ≤ (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_v i).card := by
      calc ∑ i ∈ J_K, (w.b[i] + 1)
          ≤ ∑ i ∈ J_K, ((V_K i).card + (B_v i).card) := Finset.sum_le_sum hper_JK
        _ = (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_v i).card := Finset.sum_add_distrib
    omega
  have hKcard := w.hK_card
  have hsdiff : (Z \ S_R).card + S_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hSR_sub_Z
  clear hJZB_H hJZB_layer hBv_le_deg hVK_disj hper_JK hH₀_deg hZ_ge2 hhit_le_z hnoRed
  omega

end Erdos561
