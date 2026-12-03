module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtMain
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOneFitU2GtTau11

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Helper: when `1 ≤ w.b_star`, `2 ≤ ctx.Bonus`. -/
lemma fitBdry_two_le_Bonus_of_bstar_pos (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hb1 : 1 ≤ w.b_star) :
    2 ≤ ctx.Bonus := by
  have hmem : w.b_star ∈ ctx.Ks.map (bdryDef ctx.G ctx.D) :=
    List.mem_map.mpr ⟨w.K_star, w.hK, rfl⟩
  have hsum : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
    le_trans hb1 (List.le_sum_of_mem hmem)
  exact le_trans (htop.hb_pos_Ks2 hsum) ctx.hBonus_ge

private lemma blue_tri_fin_arith
    (s t w_star y2 sum_t E_red H0 Z SR ZSR Se JK JoutZ JoutE Jrem sum_b sum_BZ sum_BE : ℕ)
    (h1 : 1 ≤ s) (h2 : w_star + 1 ≤ t) (h3 : t ≤ Jrem) (h4 : JK + JoutZ + JoutE = Jrem)
    (h5 : sum_t ≤ sum_b) (h6 : sum_BZ + JoutZ ≤ ZSR) (h7 : sum_BE + JoutE ≤ Se)
    (h8 : 2 * JK + sum_b ≤ 2 * w_star + 1 + sum_BZ + sum_BE)
    (h8b : JK + sum_b ≤ 2 * w_star + 1 + sum_BZ)
    (h8c : y2 ≤ JK + JoutZ)
    (h9 : ZSR + SR = Z) (h10 : E_red ≤ H0)
    (h11 : SR = min (s - 1) Z)
    (h12 : Se = H0 - E_red - min (s - 1 - min (s - 1) Z) (H0 - E_red)) :
    2 * (s + t - 1) + sum_t + 2 * E_red ≤ 2 * w_star + 1 + 2 * (H0 + Z) ∧
    y2 + sum_t ≤ 2 * w_star + 1 + (Z - min (s - 1) Z) ∧
    s + t - 1 + (y2 - (Z - min (s - 1) Z)) + sum_t + E_red ≤ 2 * w_star + 1 + H0 + Z := by
  by_cases hZ : s - 1 ≤ Z
  · have hm : min (s - 1) Z = s - 1 := min_eq_left hZ
    rw [hm] at h11 h12 ⊢
    rw [Nat.sub_self, Nat.zero_min, Nat.sub_zero] at h12
    exact ⟨by omega, by omega, by omega⟩
  · have hm : min (s - 1) Z = Z := min_eq_right (by omega)
    rw [hm] at h11 h12 ⊢
    by_cases hE : s - 1 - Z ≤ H0 - E_red
    · have hm2 : min (s - 1 - Z) (H0 - E_red) = s - 1 - Z := min_eq_left hE
      rw [hm2] at h12
      exact ⟨by omega, by omega, by omega⟩
    · have hm2 : min (s - 1 - Z) (H0 - E_red) = H0 - E_red := min_eq_right (by omega)
      rw [hm2, Nat.sub_self] at h12
      exact ⟨by omega, by omega, by omega⟩

set_option maxHeartbeats 1200000 in
/-- Public triangle-aware zero-`b*` Blue accounting lemma when `w.b_star < 2 * (w.a'.length - 1)`. -/
lemma fitBdry_blue_accounting_noBstar_tri {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hb_lt : w.b_star < 2 * (w.a'.length - 1))
    (Z Z₃ : Finset (Fin ctx.N)) (z : ℕ → ℕ) (E_tri : Finset (Sym2 (Fin ctx.N)))
    (hZ3_sub : Z₃ ⊆ Z)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZ_ge2 : ∀ u ∈ Z, 2 ≤ ctx.H.degree u)
    (hEtri_sub : E_tri ⊆ (deleteVertsEdges ctx.H Z).edgeFinset)
    (hEtri_spec : ∀ e ∈ E_tri, ∃ v ∈ Z \ Z₃, (∀ u ∈ e, (deleteVertsEdges ctx.H Z₃).Adj v u) ∧
      (∀ x : Fin ctx.N, (deleteVertsEdges ctx.H Z₃).Adj v x → x ∈ e))
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (T_sub : Finset ℕ) (hT_sub : T_sub ⊆ Finset.Icc 2 ctx.D)
    (hw_lt_t : w.w_star + 1 ≤ w.b'.length) :
    ∃ k_tri : ℕ,
      (k_tri = E_tri.card ∨ 2 * (w.a'.length - 1) ≤ 2 * k_tri + 2 * Z₃.card + w.b_star) ∧
      k_tri + Z₃.card ≤ Z.card ∧
      2 * (w.a'.length + w.b'.length - 1) +
        (∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))) + 2 * k_tri ≤
        2 * w.w_star + 1 + 2 * ((deleteVertsEdges ctx.H Z).edgeSet.ncard + Z.card) ∧
      countGe w.b' 2 +
        (∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))) ≤
        2 * w.w_star + 1 + (Z.card - min (w.a'.length - 1) Z.card) ∧
      w.a'.length + w.b'.length - 1 +
        (countGe w.b' 2 - (Z.card - min (w.a'.length - 1) Z.card)) +
        (∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))) + k_tri ≤
        2 * w.w_star + 1 + (deleteVertsEdges ctx.H Z).edgeSet.ncard + Z.card := by
  set H₀ := deleteVertsEdges ctx.H Z
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + H₀.edgeSet.ncard :=
    fitBdry_notfit_implies_s_le_ZH₀ w hb_notfit Z
  have hH₀_card : H₀.edgeFinset.card = H₀.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  set Z_K := Z ∩ w.K_star
  have h2ZK_le : 2 * Z_K.card ≤ w.b_star := by
    have h1 : 2 * Z_K.card ≤ ∑ u ∈ Z_K, ctx.H.degree u := by
      calc 2 * Z_K.card = ∑ _u ∈ Z_K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ Z_K, ctx.H.degree u := Finset.sum_le_sum (fun u hu => hZ_ge2 u (Finset.mem_inter.mp hu).1)
    have h2 : ∑ u ∈ Z_K, ctx.H.degree u ≤ ∑ u ∈ Z_K, (delIntEdgesList ctx.G ctx.Ks).degree u :=
      Finset.sum_le_sum (fun u _ => SimpleGraph.degree_le_of_le (deleteVertsEdges_le _ _))
    have h3 : ∑ u ∈ Z_K, (delIntEdgesList ctx.G ctx.Ks).degree u ≤
        ∑ u ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree u :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have := w.hbstar_deg; omega
  have hNpos : 0 < ctx.N := by
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [w.hK_card]; omega)
    exact Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ v))
  -- Map each `e ∈ E_tri` to its dedicated vertex `v_of e ∈ Z \ Z₃` (injective since `v_of e`'s only neighbors in `H \ Z₃` are `e`!).
  let v_of : Sym2 (Fin ctx.N) → Fin ctx.N := fun e =>
    if h : e ∈ E_tri then (hEtri_spec e h).choose else ⟨0, hNpos⟩
  have hv_of_mem : ∀ e (he : e ∈ E_tri), v_of e ∈ Z \ Z₃ := fun e he => by
    simp only [v_of, dif_pos he]; exact (hEtri_spec e he).choose_spec.1
  have hv_of_adj : ∀ e (he : e ∈ E_tri), ∀ u ∈ e, (deleteVertsEdges ctx.H Z₃).Adj (v_of e) u := fun e he => by
    simp only [v_of, dif_pos he]; exact (hEtri_spec e he).choose_spec.2.1
  have hv_of_only : ∀ e (he : e ∈ E_tri), ∀ x, (deleteVertsEdges ctx.H Z₃).Adj (v_of e) x → x ∈ e := fun e he => by
    simp only [v_of, dif_pos he]; exact (hEtri_spec e he).choose_spec.2.2
  have hv_of_inj : Set.InjOn v_of E_tri := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have h1a : a₁ ∈ s(a₂, b₂) := hv_of_only s(a₂, b₂) he₂ a₁ (heq ▸ hv_of_adj s(a₁, b₁) he₁ a₁ (Sym2.mem_mk_left ..))
        have h1b : b₁ ∈ s(a₂, b₂) := hv_of_only s(a₂, b₂) he₂ b₁ (heq ▸ hv_of_adj s(a₁, b₁) he₁ b₁ (Sym2.mem_mk_right ..))
        have hne1 : a₁ ≠ b₁ := by
          have hadj : H₀.Adj a₁ b₁ := by simpa [SimpleGraph.mem_edgeFinset] using hEtri_sub he₁
          exact hadj.ne
        rcases Sym2.mem_iff.mp h1a with rfl | rfl <;> rcases Sym2.mem_iff.mp h1b with h | h
        · exact absurd h hne1.symm
        · subst h; rfl
        · subst h; exact Sym2.eq_swap
        · exact absurd h hne1.symm
  let V_tri := E_tri.image v_of
  have hVtri_sub : V_tri ⊆ Z \ Z₃ := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact hv_of_mem e he
  have hVtri_card : V_tri.card = E_tri.card := Finset.card_image_of_injOn hv_of_inj
  have hEtri_Z_le : E_tri.card + Z₃.card ≤ Z.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hZ3_sub
    have h2 : V_tri.card ≤ (Z \ Z₃).card := Finset.card_le_card hVtri_sub
    omega
  -- Choose `S_R ⊆ Z` of size `k_Z := min (s - 1) Z.card`, `E_red ⊆ E_tri` (whose `v_of` are in `S_R` when `Z₃ ⊆ S_R`),
  -- and `R_e ⊆ H₀.edgeFinset \ E_red` of size `k_e := min ((s - 1) - k_Z) (H₀.edgeFinset \ E_red).card`!
  -- Wait: if `Z_K ∪ Z₃` does NOT fit in `s - 1`, then `2 * (s - 1) ≤ 2 * 0 + 2 * Z₃.card + w.b_star`,
  -- so we just take `E_red = ∅` and `k_tri = 0`!
  set k_Z := min (w.a'.length - 1) Z.card
  set k_e := (w.a'.length - 1) - k_Z
  -- Build `(S_R, E_red)` with `S_R ⊆ Z`, `S_R.card = k_Z`, `Z_K ⊆ S_R`, `E_red ⊆ E_tri`,
  -- `(E_red.Nonempty → Z₃ ⊆ S_R ∧ ∀ e ∈ E_red, v_of e ∈ S_R)`, and
  -- `E_red.card = E_tri.card ∨ 2 * (s - 1) ≤ 2 * E_red.card + 2 * Z₃.card + w.b_star`.
  have hex_SR_Ered : ∃ (S_R : Finset (Fin ctx.N)) (E_red : Finset (Sym2 (Fin ctx.N))),
      S_R ⊆ Z ∧ S_R.card = k_Z ∧ Z_K ⊆ S_R ∧ E_red ⊆ E_tri ∧
      (E_red.Nonempty → Z₃ ⊆ S_R ∧ ∀ e ∈ E_red, v_of e ∈ S_R) ∧
      (E_red.card = E_tri.card ∨ 2 * (w.a'.length - 1) ≤ 2 * E_red.card + 2 * Z₃.card + w.b_star) := by
    by_cases hZK3 : (Z_K ∪ Z₃).card ≤ k_Z
    · -- `Z_K ∪ Z₃` fits in `k_Z`! Now add as many elements of `E_tri` (via `v_of`) as fit in `k_Z - (Z_K ∪ Z₃).card`!
      set E_in := E_tri.filter (fun e => v_of e ∈ Z_K ∪ Z₃)
      set E_out := E_tri \ E_in
      set rem := k_Z - (Z_K ∪ Z₃).card
      set take := min rem E_out.card
      obtain ⟨E_add, hEadd_sub, hEadd_card⟩ := Finset.exists_subset_card_eq (min_le_right rem E_out.card)
      set E_red := E_in ∪ E_add
      have hEred_sub : E_red ⊆ E_tri :=
        Finset.union_subset (Finset.filter_subset ..) (Finset.Subset.trans hEadd_sub Finset.sdiff_subset)
      have hEred_disj : Disjoint E_in E_add := Finset.disjoint_left.mpr (fun e h1 h2 =>
        (Finset.mem_sdiff.mp (hEadd_sub h2)).2 h1)
      have hEred_card : E_red.card = E_in.card + take := by
        rw [Finset.card_union_of_disjoint hEred_disj, hEadd_card]
      set S_base := (Z_K ∪ Z₃) ∪ E_add.image v_of
      have hSbase_sub : S_base ⊆ Z :=
        Finset.union_subset (Finset.union_subset Finset.inter_subset_left hZ3_sub)
          (Finset.Subset.trans (Finset.image_subset_image (Finset.Subset.trans hEadd_sub Finset.sdiff_subset))
            (Finset.Subset.trans hVtri_sub Finset.sdiff_subset))
      have hSbase_card : S_base.card ≤ k_Z := by
        have h1 : S_base.card ≤ (Z_K ∪ Z₃).card + (E_add.image v_of).card := Finset.card_union_le ..
        have h2 : (E_add.image v_of).card ≤ E_add.card := Finset.card_image_le
        have h3 : E_add.card ≤ rem := hEadd_card ▸ min_le_left ..
        dsimp only [rem] at h3; omega
      have hZrem : k_Z - S_base.card ≤ (Z \ S_base).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hSbase_sub
        dsimp only [k_Z] at hSbase_card ⊢; omega
      obtain ⟨S_fill, hSfill_sub, hSfill_card⟩ := Finset.exists_subset_card_eq hZrem
      set S_R := S_base ∪ S_fill
      have hSR_sub : S_R ⊆ Z := Finset.union_subset hSbase_sub (Finset.Subset.trans hSfill_sub Finset.sdiff_subset)
      have hSR_disj : Disjoint S_base S_fill := Finset.disjoint_left.mpr (fun x h1 h2 =>
        (Finset.mem_sdiff.mp (hSfill_sub h2)).2 h1)
      have hSR_card : S_R.card = k_Z := by
        rw [Finset.card_union_of_disjoint hSR_disj, hSfill_card]; omega
      refine ⟨S_R, E_red, hSR_sub, hSR_card,
        Finset.Subset.trans Finset.subset_union_left (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left),
        hEred_sub, ?_, ?_⟩
      · intro _
        refine ⟨Finset.Subset.trans Finset.subset_union_right
            (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left), fun e he => ?_⟩
        rcases Finset.mem_union.mp he with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp h1).2)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem v_of h2))
      · by_cases hfit : E_out.card ≤ rem
        · left
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun e => v_of e ∈ Z_K ∪ Z₃) E_tri)
          change E_out.card + E_in.card = E_tri.card at h1
          dsimp only [take] at hEred_card; rw [min_eq_right hfit] at hEred_card; omega
        · right
          have h1 : (Z_K ∪ Z₃).card ≤ Z_K.card + Z₃.card := Finset.card_union_le ..
          have h2 : k_Z = w.a'.length - 1 := by
            by_cases hle : w.a'.length - 1 ≤ Z.card
            · dsimp only [k_Z]; exact min_eq_left hle
            · exfalso
              have hdisj_o : Disjoint (Z_K ∪ Z₃) (E_out.image v_of) := Finset.disjoint_left.mpr (fun x h1' h2' => by
                rcases Finset.mem_image.mp h2' with ⟨e, he, rfl⟩
                exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, h1'⟩))
              have hinj_o : Set.InjOn v_of E_out := hv_of_inj.mono Finset.sdiff_subset
              have hsub_o : (Z_K ∪ Z₃) ∪ E_out.image v_of ⊆ Z :=
                Finset.union_subset (Finset.union_subset Finset.inter_subset_left hZ3_sub)
                  (Finset.Subset.trans (Finset.image_subset_image Finset.sdiff_subset)
                    (Finset.Subset.trans hVtri_sub Finset.sdiff_subset))
              have hleZ := Finset.card_le_card hsub_o
              rw [Finset.card_union_of_disjoint hdisj_o, Finset.card_image_of_injOn hinj_o] at hleZ
              have hkZ_eq : k_Z = Z.card := min_eq_right (by omega)
              dsimp only [rem] at hfit; rw [hkZ_eq] at hfit; omega
          dsimp only [take, rem] at hEred_card; rw [min_eq_left (by omega)] at hEred_card; omega
    · -- `(Z_K ∪ Z₃).card > k_Z`: take `E_red = ∅`, `Z_K ⊆ S_R ⊆ Z` of size `k_Z`!
      have hZK_le_kZ : Z_K.card ≤ k_Z := by
        have h1 : Z_K.card ≤ Z.card := Finset.card_le_card Finset.inter_subset_left
        dsimp only [k_Z]; omega
      have hZout : k_Z - Z_K.card ≤ (Z \ Z_K).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : Z_K ⊆ Z)
        change (Z \ Z_K).card + Z_K.card = Z.card at h1
        have h2 : k_Z ≤ Z.card := min_le_right ..
        omega
      obtain ⟨S_out, hSout_sub, hSout_card⟩ := Finset.exists_subset_card_eq hZout
      set S_R := Z_K ∪ S_out
      have hSR_sub : S_R ⊆ Z := Finset.union_subset Finset.inter_subset_left
        (Finset.Subset.trans hSout_sub Finset.sdiff_subset)
      have hSR_disj : Disjoint Z_K S_out := Finset.disjoint_left.mpr (fun x h1 h2 =>
        (Finset.mem_sdiff.mp (hSout_sub h2)).2 h1)
      have hSR_card : S_R.card = k_Z := by
        rw [Finset.card_union_of_disjoint hSR_disj, hSout_card]; omega
      refine ⟨S_R, ∅, hSR_sub, hSR_card, Finset.subset_union_left, Finset.empty_subset _,
        fun h => absurd h Finset.not_nonempty_empty, Or.inr ?_⟩
      have h1 : (Z_K ∪ Z₃).card ≤ Z_K.card + Z₃.card := Finset.card_union_le ..
      have h2 : (Z_K ∪ Z₃).card ≤ Z.card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left hZ3_sub)
      dsimp only [k_Z] at hZK3; omega
  obtain ⟨S_R, E_red, hSR_sub, hSR_card, hZK_sub_SR, hEred_sub, hEred_prop, hEred_or⟩ := hex_SR_Ered
  have hEred_H0 : E_red ⊆ H₀.edgeFinset := Finset.Subset.trans hEred_sub hEtri_sub
  -- Pick `R_e ⊆ H₀.edgeFinset \ E_red` of size `k_e' := min k_e (H₀.edgeFinset \ E_red).card`!
  -- Notice if `(H₀.edgeFinset \ E_red).card < k_e`, then `H₀.edgeFinset.card < k_e + E_red.card`,
  -- so `H₀.edgeSet.ncard + Z.card < (s - 1) + E_red.card` — Wait: then coloring ALL of `H₀` Red gives
  -- `k_e' = (H₀.edgeFinset \ E_red).card` and `S_e = ∅`!
  set k_e' := min k_e (H₀.edgeFinset \ E_red).card
  obtain ⟨R_e, hRe_sub, hRe_card⟩ := Finset.exists_subset_card_eq (min_le_right k_e (H₀.edgeFinset \ E_red).card)
  -- Color Red: `w.Ks₁`, edges of `ctx.H` incident to `S_R`, edges in `E_red` (free!), and edges in `R_e`.
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ (ctx.H.Adj u v ∧ (u ∈ S_R ∨ v ∈ S_R)) ∨
       s(u, v) ∈ E_red ∨ s(u, v) ∈ R_e)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hH, hS⟩ | he | he
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl ⟨hH.symm, hS.symm⟩)
      · exact Or.inr (Or.inr (Or.inl (by rwa [Sym2.eq_swap])))
      · exact Or.inr (Or.inr (Or.inr (by rwa [Sym2.eq_swap])))⟩⟩
    loopless := ⟨fun _ h => ctx.G.loopless.irrefl _ h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) ∧
        ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    let J_S := (Finset.univ \ J_K).filter (fun i : Fin w.a.length =>
      ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S_R)
    let J_tri := ((Finset.univ \ J_K) \ J_S).filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], s(cR ⟨i, 0⟩, cR ⟨i, l.succ⟩) ∈ E_red)
    let J_E := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], s(cR ⟨i, 0⟩, cR ⟨i, l.succ⟩) ∈ R_e)
    have hJK_le : J_K.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => R.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simpa [J_K, subR] using hi
    -- Key injection `φ : J_S ∪ J_tri → S_R` showing `(J_S ∪ J_tri).card ≤ S_R.card`!
    have hJS_tri_le : (J_S ∪ J_tri).card ≤ S_R.card := by
      by_cases hEred_ne : E_red.Nonempty
      · obtain ⟨hZ3_sub_SR, hv_in_SR⟩ := hEred_prop hEred_ne
        -- Map `i ∈ J_S ∪ J_tri` to `S_R`:
        -- (1) if `i` hits `Z₃`, pick a vertex in `Z₃`;
        -- (2) else if `i ∈ J_S`, pick a vertex in `S_R`;
        -- (3) else (`i ∈ J_tri`), pick `v_of e ∈ S_R \ Z₃`!
        let φ : Fin w.a.length → Fin ctx.N := fun i =>
          if h1 : ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ Z₃ then cR ⟨i, h1.choose⟩
          else if h2 : i ∈ J_S then cR ⟨i, (Finset.mem_filter.mp h2).2.choose⟩
          else if h3 : i ∈ J_tri then v_of s(cR ⟨i, 0⟩, cR ⟨i, (Finset.mem_filter.mp h3).2.choose.succ⟩)
          else ⟨0, hNpos⟩
        have hφ_mem : ∀ i ∈ J_S ∪ J_tri, φ i ∈ S_R := fun i hi => by
          dsimp only [φ]
          by_cases h1 : ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ Z₃
          · rw [dif_pos h1]; exact hZ3_sub_SR h1.choose_spec
          · rw [dif_neg h1]
            by_cases h2 : i ∈ J_S
            · rw [dif_pos h2]; exact (Finset.mem_filter.mp h2).2.choose_spec
            · rw [dif_neg h2]
              have h3 : i ∈ J_tri := (Finset.mem_union.mp hi).resolve_left h2
              rw [dif_pos h3]; exact hv_in_SR _ (Finset.mem_filter.mp h3).2.choose_spec
        have hφ_inj : Set.InjOn φ (↑(J_S ∪ J_tri) : Set (Fin w.a.length)) := by
          intro i hi j hj heq
          -- Helper: if `i ∈ J_tri` and `j ∈ J_S` with `¬ ∃ l, cR ⟨j, l⟩ ∈ Z₃`, then `φ i ≠ φ j`!
          have hno_cross : ∀ (a b : Fin w.a.length) (ha : a ∈ J_tri) (hb : b ∈ J_S),
              (¬ ∃ l : Fin (w.a[b] + 1), cR ⟨b, l⟩ ∈ Z₃) →
              v_of s(cR ⟨a, 0⟩, cR ⟨a, (Finset.mem_filter.mp ha).2.choose.succ⟩) ≠
              cR ⟨b, (Finset.mem_filter.mp hb).2.choose⟩ := by
            intro a b ha hb hnoZ3 hEq
            set la := (Finset.mem_filter.mp ha).2.choose
            set ea := s(cR ⟨a, 0⟩, cR ⟨a, la.succ⟩)
            have hea_red : ea ∈ E_red := (Finset.mem_filter.mp ha).2.choose_spec
            have hea_tri : ea ∈ E_tri := hEred_sub hea_red
            set lb := (Finset.mem_filter.mp hb).2.choose
            have hne_ab : a ≠ b := fun h => by
              subst h; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2 hb
            -- `cR ⟨b, lb⟩ = v_of ea ∈ Z \ Z₃`, and star `b` has an edge in `R` incident to `cR ⟨b, lb⟩`!
            have hpos_b : 0 < w.a[b] := w.ha.2.1 w.a[b] (List.getElem_mem _)
            have hex_nb : ∃ (l' : Fin (w.a[b] + 1)) (l0 : Fin w.a[b]),
                R.Adj (cR ⟨b, lb⟩) (cR ⟨b, l'⟩) ∧
                ((lb = 0 ∧ l' = l0.succ) ∨ (lb = l0.succ ∧ l' = 0)) := by
              cases lb using Fin.cases with
              | zero =>
                let l0 : Fin w.a[b] := ⟨0, hpos_b⟩
                exact ⟨l0.succ, l0,
                  cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) b l0),
                  Or.inl ⟨rfl, rfl⟩⟩
              | succ lb' =>
                exact ⟨0, lb',
                  (cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) b lb')).symm,
                  Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨l', l0, hRadj, hpair⟩ := hex_nb
            have hb_notJK : b ∉ J_K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2
            have hH_adj : ctx.H.Adj (cR ⟨b, lb⟩) (cR ⟨b, l'⟩) := by
              rcases hRadj.2 with ⟨K, hK, h1, h2⟩ | ⟨hH, _⟩ | he | he
              · exfalso; apply hb_notJK
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0, ?_, K, hK, ?_, ?_⟩
                · rcases hpair with ⟨hlb, hl'⟩ | ⟨hlb, hl'⟩
                  · rw [hlb, hl'] at hRadj; exact hRadj
                  · rw [hlb, hl'] at hRadj; exact hRadj.symm
                · rcases hpair with ⟨hlb, hl'⟩ | ⟨hlb, hl'⟩
                  · rw [hlb] at h1; exact h1
                  · rw [hl'] at h2; exact h2
                · rcases hpair with ⟨hlb, hl'⟩ | ⟨hlb, hl'⟩
                  · rw [hl'] at h2; exact h2
                  · rw [hlb] at h1; exact h1
              · exact hH
              · exact (SimpleGraph.mem_edgeFinset.mp (hEred_H0 he)).1
              · exact (SimpleGraph.mem_edgeFinset.mp (Finset.sdiff_subset (hRe_sub he))).1
            have hdel_adj : (deleteVertsEdges ctx.H Z₃).Adj (v_of ea) (cR ⟨b, l'⟩) := by
              rw [hEq]
              refine ⟨hH_adj, ?_, ?_⟩
              · rw [← hEq]; exact (Finset.mem_sdiff.mp (hv_of_mem ea hea_tri)).2
              · intro hmem; exact hnoZ3 ⟨l', hmem⟩
            have hmem_ea : cR ⟨b, l'⟩ ∈ ea := hv_of_only ea hea_tri (cR ⟨b, l'⟩) hdel_adj
            rcases Sym2.mem_iff.mp hmem_ea with h1 | h1
            · exact hne_ab (congrArg Sigma.fst (cR.injective h1)).symm
            · exact hne_ab (congrArg Sigma.fst (cR.injective h1)).symm
          have hi' : i ∈ J_S ∪ J_tri := Finset.mem_coe.mp hi
          have hj' : j ∈ J_S ∪ J_tri := Finset.mem_coe.mp hj
          by_cases h1i : ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ Z₃
          · by_cases h1j : ∃ l : Fin (w.a[j] + 1), cR ⟨j, l⟩ ∈ Z₃
            · simp only [φ, dif_pos h1i, dif_pos h1j] at heq
              exact congrArg Sigma.fst (cR.injective heq)
            · by_cases h2j : j ∈ J_S
              · simp only [φ, dif_pos h1i, dif_neg h1j, dif_pos h2j] at heq
                exact congrArg Sigma.fst (cR.injective heq)
              · have h3j : j ∈ J_tri := (Finset.mem_union.mp hj').resolve_left h2j
                simp only [φ, dif_pos h1i, dif_neg h1j, dif_neg h2j, dif_pos h3j] at heq
                exfalso
                have hmemZ3 : cR ⟨i, h1i.choose⟩ ∈ Z₃ := h1i.choose_spec
                rw [heq] at hmemZ3
                exact (Finset.mem_sdiff.mp (hv_of_mem _ (hEred_sub (Finset.mem_filter.mp h3j).2.choose_spec))).2 hmemZ3
          · by_cases h1j : ∃ l : Fin (w.a[j] + 1), cR ⟨j, l⟩ ∈ Z₃
            · by_cases h2i : i ∈ J_S
              · simp only [φ, dif_neg h1i, dif_pos h2i, dif_pos h1j] at heq
                exact congrArg Sigma.fst (cR.injective heq)
              · have h3i : i ∈ J_tri := (Finset.mem_union.mp hi').resolve_left h2i
                simp only [φ, dif_neg h1i, dif_neg h2i, dif_pos h3i, dif_pos h1j] at heq
                exfalso
                have hmemZ3 : cR ⟨j, h1j.choose⟩ ∈ Z₃ := h1j.choose_spec
                rw [← heq] at hmemZ3
                exact (Finset.mem_sdiff.mp (hv_of_mem _ (hEred_sub (Finset.mem_filter.mp h3i).2.choose_spec))).2 hmemZ3
            · by_cases h2i : i ∈ J_S
              · by_cases h2j : j ∈ J_S
                · simp only [φ, dif_neg h1i, dif_pos h2i, dif_neg h1j, dif_pos h2j] at heq
                  exact congrArg Sigma.fst (cR.injective heq)
                · have h3j : j ∈ J_tri := (Finset.mem_union.mp hj').resolve_left h2j
                  simp only [φ, dif_neg h1i, dif_pos h2i, dif_neg h1j, dif_neg h2j, dif_pos h3j] at heq
                  exact absurd heq.symm (hno_cross j i h3j h2i h1i)
              · have h3i : i ∈ J_tri := (Finset.mem_union.mp hi').resolve_left h2i
                by_cases h2j : j ∈ J_S
                · simp only [φ, dif_neg h1i, dif_neg h2i, dif_pos h3i, dif_neg h1j, dif_pos h2j] at heq
                  exact absurd heq (hno_cross i j h3i h2j h1j)
                · have h3j : j ∈ J_tri := (Finset.mem_union.mp hj').resolve_left h2j
                  simp only [φ, dif_neg h1i, dif_neg h2i, dif_pos h3i, dif_neg h1j, dif_neg h2j, dif_pos h3j] at heq
                  have he_eq := hv_of_inj
                    (hEred_sub (Finset.mem_filter.mp h3i).2.choose_spec)
                    (hEred_sub (Finset.mem_filter.mp h3j).2.choose_spec) heq
                  rcases Sym2.eq_iff.mp he_eq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                    exact congrArg Sigma.fst (cR.injective h1)
        calc (J_S ∪ J_tri).card = ((J_S ∪ J_tri).image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
          _ ≤ S_R.card := Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem)
      · have hJtri_empty : J_tri = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi; exact hEred_ne ⟨_, (Finset.mem_filter.mp hi).2.choose_spec⟩
        rw [hJtri_empty, Finset.union_empty]
        exact le_trans (Finset.card_le_card (fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
          (stars_touching_le_card cR S_R)
    have hJE_le : J_E.card ≤ R_e.card := by
      let f_e : Fin w.a.length → Sym2 (Fin ctx.N) := fun i =>
        if h : i ∈ J_E then s(cR ⟨i, 0⟩, cR ⟨i, (Finset.mem_filter.mp h).2.choose.succ⟩) else s(cR ⟨i, 0⟩, cR ⟨i, 0⟩)
      have hinj : Set.InjOn f_e J_E := by
        intro i hi j hj heq
        dsimp only [f_e] at heq
        rw [dif_pos (Finset.mem_coe.mp hi), dif_pos (Finset.mem_coe.mp hj)] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg Sigma.fst (cR.injective h1)
      have hsub : J_E.image f_e ⊆ R_e := by
        intro e he; rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
        simp only [f_e, dif_pos hi]; exact (Finset.mem_filter.mp hi).2.choose_spec
      calc J_E.card = (J_E.image f_e).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ R_e.card := Finset.card_le_card hsub
    have hcov : Finset.univ ⊆ J_K ∪ (J_S ∪ J_tri) ∪ J_E := by
      intro i _
      by_cases hiK : i ∈ J_K
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hiK)
      · have hpos : 0 < w.a[i] := w.ha.2.1 w.a[i] (List.getElem_mem _)
        let l0 : Fin w.a[i] := ⟨0, hpos⟩
        have hadj := cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l0)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | ⟨_, hS⟩ | he | he
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0, hadj, K, hK, h0, hl⟩))
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          rcases hS with h0 | hl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiK⟩, 0, h0⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiK⟩, l0.succ, hl⟩
        · by_cases hiS : i ∈ J_S
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hiS))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiK⟩, hiS⟩, l0, he⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0, he⟩)
    have hc := le_trans (Finset.card_le_card hcov) (le_trans (Finset.card_union_le ..)
      (Nat.add_le_add (Finset.card_union_le ..) le_rfl))
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hlen : w.a'.length = w.a.length - w.W₁ := by dsimp only [TrappedWitness.a', TrappedWitness.W₁]; exact List.length_drop
    have hke'_le : k_e' ≤ k_e := min_le_left ..
    dsimp only [k_e, k_Z] at hSR_card hRe_card hke'_le; omega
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
  set J_out := J_rem \ J_K
  set J_outZ := J_out.filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z \ S_R)
  set J_outE := J_out \ J_outZ
  have hJrem_split : J_K.card + J_outZ.card + J_outE.card = J_rem.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => cB ⟨i, 0⟩ ∈ w.K_star) J_rem)
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z \ S_R) J_out)
    change J_out.card + J_K.card = J_rem.card at h1
    change J_outE.card + J_outZ.card = J_out.card at h2; omega
  set S_e := (H₀.edgeFinset \ E_red) \ R_e
  have hSe_card : S_e.card = (H₀.edgeSet.ncard - E_red.card) - k_e' := by
    have h1 := Finset.card_sdiff_add_card_eq_card hEred_H0
    have h2 := Finset.card_sdiff_add_card_eq_card hRe_sub
    change S_e.card + R_e.card = (H₀.edgeFinset \ E_red).card at h2
    omega
  have hB_out_edge : ∀ i ∈ J_rem, ∀ l : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧
      ((cB ⟨i, 0⟩ ∈ Z \ S_R ∨ cB ⟨i, l.succ⟩ ∈ Z \ S_R) ∨ s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ S_e) := by
    intro i hi l hnotK
    have hnX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
    have hnK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
    have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hG : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.1
    have hnotR : ¬ R.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.2
    have h0X : cB ⟨i, 0⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
    have hlX : cB ⟨i, l.succ⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
    have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, ?_⟩, h0X, hlX⟩
      intro K hKm hKpair
      rcases hKpair with ⟨h0K, hlK⟩
      by_cases hKe : K = w.K_star
      · subst hKe; exact hnotK ⟨h0K, hlK⟩
      · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
          Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hnotR ⟨hG, Or.inl ⟨K, h1, h0K, hlK⟩⟩
        · exact hnK2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, h0K, hlK⟩)
    refine ⟨hH, ?_⟩
    by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l.succ⟩ ∈ Z
    · left; rcases hZ with h0Z | hlZ
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨h0Z, fun hS => hnotR ⟨hG, Or.inr (Or.inl ⟨hH, Or.inl hS⟩)⟩⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hlZ, fun hS => hnotR ⟨hG, Or.inr (Or.inl ⟨hH, Or.inr hS⟩)⟩⟩)
    · push Not at hZ; right
      have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := ⟨hH, hZ.1, hZ.2⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hH0,
        fun hEr => hnotR ⟨hG, Or.inr (Or.inr (Or.inl hEr))⟩⟩,
        fun hRe => hnotR ⟨hG, Or.inr (Or.inr (Or.inr hRe))⟩⟩
  have hJoutE_sz1 : ∀ i ∈ J_outE, w.b[i] = 1 := fun i hi => by
    rcases Finset.mem_sdiff.mp hi with ⟨hi_out, hnotZ⟩
    rcases Finset.mem_sdiff.mp hi_out with ⟨hi_rem, hnotK⟩
    have h0_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun h => hnotK (Finset.mem_filter.mpr ⟨hi_rem, h⟩)
    have hpos : 1 ≤ w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    by_contra hne
    have hge2 : 2 ≤ w.b[i] := by omega
    let l0 : Fin w.b[i] := ⟨0, by omega⟩
    let l1 : Fin w.b[i] := ⟨1, by omega⟩
    have hH0_of : ∀ l : Fin w.b[i], H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := fun l => by
      rcases (hB_out_edge i hi_rem l (fun h => h0_notK h.1)).2 with hZ | hSe
      · exfalso; apply hnotZ
        rcases hZ with h0 | hl
        · exact Finset.mem_filter.mpr ⟨hi_out, 0, h0⟩
        · exact Finset.mem_filter.mpr ⟨hi_out, l.succ, hl⟩
      · exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hSe).1).1
    have hsub : ({cB ⟨i, l0.succ⟩, cB ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆ H₀.neighborFinset (cB ⟨i, 0⟩) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l0)
      · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l1)
    have hne01 : cB ⟨i, l0.succ⟩ ≠ cB ⟨i, l1.succ⟩ := fun heq => by
      have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
      exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne01, SimpleGraph.card_neighborFinset_eq_degree] at hc
    have := hH₀_deg (cB ⟨i, 0⟩); omega
  have hJoutZ_layer : ∀ h ∈ Finset.Icc 2 ctx.D, (J_outZ.filter (fun i => h ≤ w.b[i])).card ≤ z h := fun h hh => by
    refine hhit_le_z w.b (ctx.G \ R) cB J_outZ (fun i hi l => ?_) (fun i hi => ?_) h hh
    · rcases Finset.mem_filter.mp hi with ⟨hi_out, _⟩
      rcases Finset.mem_sdiff.mp hi_out with ⟨hi_rem, hnotK⟩
      exact (hB_out_edge i hi_rem l (fun h' => hnotK (Finset.mem_filter.mpr ⟨hi_rem, h'.1⟩))).1
    · rcases Finset.mem_filter.mp hi with ⟨_, l, hl⟩
      exact ⟨l, (Finset.mem_sdiff.mp hl).1⟩
  have hJoutZ_le_ZSR : J_outZ.card ≤ Z.card - min (w.a'.length - 1) Z.card := by
    have h1 : J_outZ.card ≤ (Z \ S_R).card :=
      le_trans (Finset.card_le_card (fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
        (stars_touching_le_card cB (Z \ S_R))
    have h2 : (Z \ S_R).card + S_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hSR_sub
    dsimp only [k_Z] at hSR_card; omega
  have hlayer_sum : ∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card)) ≤
      ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper_h : ∀ h ∈ T_sub,
        countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card) ≤
          (J_K.filter (fun i => h ≤ w.b[i])).card := fun h hh => by
      have hh2 : 2 ≤ h := (Finset.mem_Icc.mp (hT_sub hh)).1
      have hdrop : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
        ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
      have hsub : Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i]) ⊆
          (J_K.filter (fun i => h ≤ w.b[i])) ∪ (J_outZ.filter (fun i => h ≤ w.b[i])) ∪ (J_X ∪ J_K2) := by
        intro i hi; have hge : h ≤ w.b[i] := (Finset.mem_filter.mp hi).2
        by_cases h1 : i ∈ J_X ∪ J_K2
        · exact Finset.mem_union_right _ h1
        · have hi_rem : i ∈ J_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩
          by_cases h2 : i ∈ J_K
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h2, hge⟩))
          · have hi_out : i ∈ J_out := Finset.mem_sdiff.mpr ⟨hi_rem, h2⟩
            by_cases h3 : i ∈ J_outZ
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h3, hge⟩))
            · have := hJoutE_sz1 i (Finset.mem_sdiff.mpr ⟨hi_out, h3⟩); omega
      have hc := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..)
        (Nat.add_le_add (Finset.card_union_le ..) (Finset.card_union_le ..)))
      have hzb := hJoutZ_layer h (hT_sub hh)
      have hzb2 : (J_outZ.filter (fun i => h ≤ w.b[i])).card ≤ Z.card - min (w.a'.length - 1) Z.card :=
        le_trans (Finset.card_le_card (Finset.filter_subset ..)) hJoutZ_le_ZSR
      rw [← countGe_eq_card_fin] at hc; omega
    calc ∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))
        ≤ ∑ h ∈ T_sub, (J_K.filter (fun i => h ≤ w.b[i])).card := Finset.sum_le_sum hper_h
      _ ≤ ∑ h ∈ Finset.Icc 2 ctx.D, (J_K.filter (fun i => h ≤ w.b[i])).card := Finset.sum_le_sum_of_subset hT_sub
      _ = ∑ i ∈ J_K, ((Finset.Icc 2 ctx.D).filter (fun h => h ≤ w.b[i])).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      _ ≤ ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_le_sum (fun i _ => by
          have hsub : (Finset.Icc 2 ctx.D).filter (fun h => h ≤ w.b[i]) ⊆ Finset.Icc 2 w.b[i] :=
            fun h hh => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1,
              (Finset.mem_filter.mp hh).2⟩
          exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega))
  let V_K : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ w.K_star
  let B_Z : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ Z \ S_R)).image
      (fun l => cB ⟨i, l.succ⟩)
  let B_E : Fin w.b.length → Finset (Sym2 (Fin ctx.N)) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∉ Z \ S_R)).image
      (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩))
  have hper_JK : ∀ i ∈ J_K, w.b[i] + 1 ≤ (V_K i).card + (B_Z i).card + (B_E i).card := fun i hi => by
    have hinj : Function.Injective (fun l : Fin (w.b[i] + 1) => cB ⟨i, l⟩) := fun l1 l2 h =>
      eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2
    have h0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    let S2 := (Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∉ Z \ S_R)
    have hsub : (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩) ⊆
        V_K i ∪ B_Z i ∪ S2.image (fun l => cB ⟨i, l.succ⟩) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
      by_cases hxK : cB ⟨i, l⟩ ∈ w.K_star
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hxK⟩))
      · cases l using Fin.cases with
        | zero => exact absurd h0K hxK
        | succ l' =>
          by_cases hxZ : cB ⟨i, l'.succ⟩ ∈ Z \ S_R
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨l', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK, hxZ⟩, rfl⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨l', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK, hxZ⟩, rfl⟩)
    have hBE_eq : (S2.image (fun l => cB ⟨i, l.succ⟩)).card = (B_E i).card := by
      have hinj1 : Set.InjOn (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) S2 := fun l1 _ l2 _ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
      have hinj2 : Set.InjOn (fun l : Fin w.b[i] => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)) S2 := fun l1 _ l2 _ h => by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h2)).2)
        · exact absurd (eq_of_heq (Sigma.ext_iff.mp (cB.injective h1)).2) (Fin.succ_ne_zero _).symm
      rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
    have hc := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..)
      (Nat.add_le_add (Finset.card_union_le ..) le_rfl))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hBE_eq] at hc; exact hc
  let Z_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ (Z \ S_R)
  have hZi_tot : (∑ i ∈ J_K, (B_Z i).card) + J_outZ.card ≤ (Z \ S_R).card := by
    have h1 : ∑ i ∈ J_K, (B_Z i).card ≤ ∑ i ∈ J_K, (Z_i i).card :=
      Finset.sum_le_sum (fun i _ => Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2.2⟩))
    have h2 : J_outZ.card ≤ ∑ i ∈ J_outZ, (Z_i i).card := by
      calc J_outZ.card = ∑ _i ∈ J_outZ, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ J_outZ, (Z_i i).card := Finset.sum_le_sum (fun i hi => by
            rcases (Finset.mem_filter.mp hi).2 with ⟨l, hl⟩
            exact Finset.card_pos.mpr ⟨cB ⟨i, l⟩,
              Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hl⟩⟩)
    have hdisj : ((J_K ∪ J_outZ : Finset (Fin w.b.length)) : Set (Fin w.b.length)).PairwiseDisjoint Z_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (Z_i i₁) (Z_i i₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq)).symm
    have hdisj_KO : Disjoint J_K J_outZ := Finset.disjoint_left.mpr (fun i h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1)
    have h3 : (∑ i ∈ J_K, (Z_i i).card) + (∑ i ∈ J_outZ, (Z_i i).card) = ∑ i ∈ J_K ∪ J_outZ, (Z_i i).card :=
      (Finset.sum_union hdisj_KO).symm
    have h4 : ∑ i ∈ J_K ∪ J_outZ, (Z_i i).card ≤ (Z \ S_R).card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    omega
  let E_i : Fin w.b.length → Finset (Sym2 (Fin ctx.N)) := fun i =>
    if hi : i ∈ J_K then B_E i
    else if hi2 : i ∈ J_outE then {s(cB ⟨i, 0⟩, cB ⟨i, ⟨1, by have := hJoutE_sz1 i hi2; omega⟩⟩)}
    else ∅
  have hEi_sub : ∀ i ∈ J_K ∪ J_outE, E_i i ⊆ S_e := by
    intro i hi e he
    by_cases hK : i ∈ J_K
    · simp only [E_i, dif_pos hK] at he
      rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
      rcases (Finset.mem_filter.mp hl).2 with ⟨hnotK, hnotZ⟩
      have h0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hK).2
      have h0_notZSR : cB ⟨i, 0⟩ ∉ Z \ S_R := fun h =>
        (Finset.mem_sdiff.mp h).2 (hZK_sub_SR (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1, h0K⟩))
      rcases (hB_out_edge i (Finset.mem_filter.mp hK).1 l (fun h => hnotK h.2)).2 with hZ | hSe
      · rcases hZ with h0 | hl'
        · exact absurd h0 h0_notZSR
        · exact absurd hl' hnotZ
      · exact hSe
    · have hO : i ∈ J_outE := (Finset.mem_union.mp hi).resolve_left hK
      simp only [E_i, dif_neg hK, dif_pos hO, Finset.mem_singleton] at he
      subst he
      rcases Finset.mem_sdiff.mp hO with ⟨hi_out, hnotZ⟩
      rcases Finset.mem_sdiff.mp hi_out with ⟨hi_rem, hnotK⟩
      have hsz1 := hJoutE_sz1 i hO
      let l0 : Fin w.b[i] := ⟨0, by omega⟩
      have h0_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun h => hnotK (Finset.mem_filter.mpr ⟨hi_rem, h⟩)
      rcases (hB_out_edge i hi_rem l0 (fun h => h0_notK h.1)).2 with hZ | hSe
      · exfalso; apply hnotZ
        rcases hZ with h0 | hl
        · exact Finset.mem_filter.mpr ⟨hi_out, 0, h0⟩
        · exact Finset.mem_filter.mpr ⟨hi_out, l0.succ, hl⟩
      · exact hSe
  have hEi_disj : ((J_K ∪ J_outE : Finset (Fin w.b.length)) : Set (Fin w.b.length)).PairwiseDisjoint E_i := by
    intro i₁ hi₁ i₂ hi₂ hne; change Disjoint (E_i i₁) (E_i i₂)
    rw [Finset.disjoint_left]; intro e he1 he2
    have hmem_star : ∀ i ∈ J_K ∪ J_outE, e ∈ E_i i → ∃ l : Fin w.b[i], e = s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) := fun i hi he => by
      by_cases hK : i ∈ J_K
      · simp only [E_i, dif_pos hK] at he
        rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩; exact ⟨l, rfl⟩
      · have hO : i ∈ J_outE := (Finset.mem_union.mp hi).resolve_left hK
        simp only [E_i, dif_neg hK, dif_pos hO, Finset.mem_singleton] at he
        exact ⟨⟨0, by have := hJoutE_sz1 i hO; omega⟩, he⟩
    obtain ⟨l₁, hl₁⟩ := hmem_star i₁ hi₁ he1
    obtain ⟨l₂, hl₂⟩ := hmem_star i₂ hi₂ he2
    rw [hl₁] at hl₂
    rcases Sym2.eq_iff.mp hl₂ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hne (congrArg Sigma.fst (cB.injective h1))
  have hEi_tot : (∑ i ∈ J_K, (B_E i).card) + J_outE.card ≤ S_e.card := by
    have hdisj_KE : Disjoint J_K J_outE := Finset.disjoint_left.mpr (fun i h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 h1)
    have h1 : ∑ i ∈ J_K, (E_i i).card = ∑ i ∈ J_K, (B_E i).card :=
      Finset.sum_congr rfl (fun i hi => by simp only [E_i, dif_pos hi])
    have h2 : ∑ i ∈ J_outE, (E_i i).card = J_outE.card := by
      calc ∑ i ∈ J_outE, (E_i i).card = ∑ _i ∈ J_outE, 1 := Finset.sum_congr rfl (fun i hi => by
            have hnotK : i ∉ J_K := Finset.disjoint_right.mp hdisj_KE hi
            simp only [E_i, dif_neg hnotK, dif_pos hi, Finset.card_singleton])
        _ = J_outE.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have h3 : (∑ i ∈ J_K, (E_i i).card) + ∑ i ∈ J_outE, (E_i i).card = ∑ i ∈ J_K ∪ J_outE, (E_i i).card :=
      (Finset.sum_union hdisj_KE).symm
    have h4 : ∑ i ∈ J_K ∪ J_outE, (E_i i).card ≤ S_e.card := by
      rw [← Finset.card_biUnion hEi_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr hEi_sub)
    omega
  have hVK_disj : (J_K : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_K i₁) (V_K i₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
    exact hne (congrArg Sigma.fst (cB.injective heq)).symm
  have hVK_sum : ∑ i ∈ J_K, (V_K i).card ≤ w.K_star.card := by
    rw [← Finset.card_biUnion hVK_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hJK_tot : 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) ≤
      w.K_star.card + (∑ i ∈ J_K, (B_Z i).card) + (∑ i ∈ J_K, (B_E i).card) := by
    have hper : ∀ i : Fin w.b.length, w.b[i] + 1 = 2 + (w.b[i] - 1) := fun i => by
      have := w.hb.2.1 w.b[i] (List.getElem_mem _); omega
    have hsum_eq : ∑ i ∈ J_K, (w.b[i] + 1) = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by
      calc ∑ i ∈ J_K, (w.b[i] + 1) = ∑ i ∈ J_K, (2 + (w.b[i] - 1)) := Finset.sum_congr rfl (fun i _ => hper i)
        _ = (∑ _i ∈ J_K, 2) + ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_add_distrib
        _ = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_le : ∑ i ∈ J_K, (w.b[i] + 1) ≤
        (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (B_Z i).card) + (∑ i ∈ J_K, (B_E i).card) := by
      calc ∑ i ∈ J_K, (w.b[i] + 1)
          ≤ ∑ i ∈ J_K, ((V_K i).card + (B_Z i).card + (B_E i).card) := Finset.sum_le_sum hper_JK
        _ = (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (B_Z i).card) + (∑ i ∈ J_K, (B_E i).card) := by
            simp only [Finset.sum_add_distrib]
    omega
  have hBE_le1 : ∀ i ∈ J_K, (B_E i).card ≤ 1 := fun i hi => by
    refine Finset.card_le_one.mpr (fun e₁ he₁ e₂ he₂ => ?_)
    rcases Finset.mem_image.mp he₁ with ⟨l₁, hl₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨l₂, hl₂, rfl⟩
    have he₁_H0 : s(cB ⟨i, 0⟩, cB ⟨i, l₁.succ⟩) ∈ H₀.edgeFinset :=
      Finset.sdiff_subset (Finset.sdiff_subset (hEi_sub i (Finset.mem_union_left _ hi) (by
        simp only [E_i, dif_pos hi]; exact Finset.mem_image_of_mem _ hl₁)))
    have he₂_H0 : s(cB ⟨i, 0⟩, cB ⟨i, l₂.succ⟩) ∈ H₀.edgeFinset :=
      Finset.sdiff_subset (Finset.sdiff_subset (hEi_sub i (Finset.mem_union_left _ hi) (by
        simp only [E_i, dif_pos hi]; exact Finset.mem_image_of_mem _ hl₂)))
    have hn₁ : cB ⟨i, l₁.succ⟩ ∈ H₀.neighborFinset (cB ⟨i, 0⟩) :=
      (SimpleGraph.mem_neighborFinset ..).mpr (by simpa [SimpleGraph.mem_edgeFinset] using he₁_H0)
    have hn₂ : cB ⟨i, l₂.succ⟩ ∈ H₀.neighborFinset (cB ⟨i, 0⟩) :=
      (SimpleGraph.mem_neighborFinset ..).mpr (by simpa [SimpleGraph.mem_edgeFinset] using he₂_H0)
    have hdeg1 : (H₀.neighborFinset (cB ⟨i, 0⟩)).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hH₀_deg _
    exact congrArg (fun x => s(cB ⟨i, 0⟩, x)) (Finset.card_le_one.mp hdeg1 _ hn₁ _ hn₂)
  have hJK_noE : J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) ≤ w.K_star.card + ∑ i ∈ J_K, (B_Z i).card := by
    have hper2 : ∀ i ∈ J_K, w.b[i] ≤ (V_K i).card + (B_Z i).card := fun i hi => by
      have h1 := hper_JK i hi; have h2 := hBE_le1 i hi; omega
    have hsum1 : ∑ i ∈ J_K, w.b[i] = J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by
      calc ∑ i ∈ J_K, w.b[i] = ∑ i ∈ J_K, (1 + (w.b[i] - 1)) := Finset.sum_congr rfl (fun i _ => by
            have := w.hb.2.1 w.b[i] (List.getElem_mem _); omega)
        _ = (∑ _i ∈ J_K, 1) + ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_add_distrib
        _ = J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hsum2 : ∑ i ∈ J_K, w.b[i] ≤ (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_Z i).card := by
      calc ∑ i ∈ J_K, w.b[i] ≤ ∑ i ∈ J_K, ((V_K i).card + (B_Z i).card) := Finset.sum_le_sum hper2
        _ = (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_Z i).card := Finset.sum_add_distrib
    rw [← hsum1]; exact le_trans hsum2 (Nat.add_le_add_right hVK_sum _)
  have hy2_le_KZ : countGe w.b' 2 ≤ J_K.card + J_outZ.card := by
    have hdrop : countGe w.b' 2 = countGe w.b 2 - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) 2
    have hsub : Finset.univ.filter (fun i : Fin w.b.length => 2 ≤ w.b[i]) ⊆
        (J_K ∪ J_outZ) ∪ (J_X ∪ J_K2) := by
      intro i hi; have hge : 2 ≤ w.b[i] := (Finset.mem_filter.mp hi).2
      by_cases h1 : i ∈ J_X ∪ J_K2
      · exact Finset.mem_union_right _ h1
      · have hi_rem : i ∈ J_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩
        by_cases h2 : i ∈ J_K
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
        · have hi_out : i ∈ J_out := Finset.mem_sdiff.mpr ⟨hi_rem, h2⟩
          by_cases h3 : i ∈ J_outZ
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h3)
          · have := hJoutE_sz1 i (Finset.mem_sdiff.mpr ⟨hi_out, h3⟩); omega
    have hc := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..)
      (Nat.add_le_add (Finset.card_union_le ..) (Finset.card_union_le ..)))
    rw [← countGe_eq_card_fin] at hc; omega
  have hKcard := w.hK_card
  have hsdiff : (Z \ S_R).card + S_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hSR_sub
  have hEred_Z_le : E_red.card + Z₃.card ≤ Z.card := by
    have := Finset.card_le_card hEred_sub; omega
  dsimp only [k_e', k_e, k_Z] at hSR_card hSe_card
  have hEred_le_H0 : E_red.card ≤ H₀.edgeSet.ncard := by
    rw [← hH₀_card]; exact Finset.card_le_card hEred_H0
  have hdiff_H0 : (H₀.edgeFinset \ E_red).card = H₀.edgeSet.ncard - E_red.card := by
    have := Finset.card_sdiff_add_card_eq_card hEred_H0; omega
  rw [hdiff_H0] at hSe_card
  have hfin_res := blue_tri_fin_arith w.a'.length w.b'.length w.w_star (countGe w.b' 2)
    (∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))) E_red.card
    H₀.edgeSet.ncard Z.card S_R.card (Z \ S_R).card S_e.card J_K.card J_outZ.card J_outE.card
    J_rem.card (∑ i ∈ J_K, (w.b[i] - 1)) (∑ i ∈ J_K, (B_Z i).card) (∑ i ∈ J_K, (B_E i).card)
    hs_pos hw_lt_t hJrem_ge hJrem_split hlayer_sum hZi_tot hEi_tot
    (by rw [← hKcard]; exact hJK_tot) (by rw [← hKcard]; exact hJK_noE) hy2_le_KZ
    hsdiff hEred_le_H0 hSR_card hSe_card
  exact ⟨E_red.card, hEred_or, hEred_Z_le, hfin_res.1, hfin_res.2.1, hfin_res.2.2⟩

/-- Unconditional lower bound `countGe w.a' 2 ≤ Z.card` for any `Z` with `Δ(H \ Z) ≤ 1` whenever
`w.b'` does not fit in `w.K_star` (`w.K_star.card < 2 * w.b'.length + excessSum w.b'`). -/
lemma fitBdry_x2_le_Z_card {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (Z : Finset (Fin ctx.N)) (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1) :
    countGe w.a' 2 ≤ Z.card := by
  by_contra hlt
  push Not at hlt
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ ctx.H.Adj u v)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hu, hv⟩ => Or.inl ⟨K, hK, hv, hu⟩)
      (fun hH => Or.inr hH.symm)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) ∧
        ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    let J_Z := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ Z)
    have hJK_le : J_K.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => R.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simpa [J_K, subR] using hi
    have hJZ_le : J_Z.card ≤ Z.card := stars_touching_le_card cR Z
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_K ∪ J_Z := by
      intro i hi
      by_contra hnot
      have hnotK : i ∉ J_K := fun h => hnot (Finset.mem_union_left _ h)
      have hnotZ : i ∉ J_Z := fun h => hnot (Finset.mem_union_right _ h)
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hH0_of : ∀ l : Fin w.a[i], (deleteVertsEdges ctx.H Z).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        refine ⟨?_, fun h0 => hnotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩),
          fun hl => hnotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hl⟩)⟩
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hH
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, K, hK, h0, hl⟩) hnotK
        · exact hH
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          (deleteVertsEdges ctx.H Z).neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l0)
        · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l1)
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, SimpleGraph.card_neighborFinset_eq_degree] at hc
      have := hH₀_deg (cR ⟨i, 0⟩); omega
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    rw [← countGe_eq_card_fin] at hc; omega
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
  have hrem_in_K : ∀ i ∈ J_rem, ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.K_star := by
    intro i hi l
    have hnotX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
    have hnotK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
    have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    have hedge : ∀ l0 : Fin w.b[i], cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l0.succ⟩ ∈ w.K_star := fun l0 => by
      have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l0)
      have hG : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) := hadj.1
      have hnotR : ¬ R.Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) := hadj.2
      have h0X : cB ⟨i, 0⟩ ∉ ctx.X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
      have hlX : cB ⟨i, l0.succ⟩ ∉ ctx.X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, h⟩)
      have hnotH : ¬ ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) := fun hH => hnotR ⟨hG, Or.inr hH⟩
      have hnotDel : ¬ (delIntEdgesList ctx.G ctx.Ks).Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) := fun hD =>
        hnotH ⟨hD, h0X, hlX⟩
      have hexK : ∃ K ∈ ctx.Ks, cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l0.succ⟩ ∈ K := by
        by_contra hno
        exact hnotDel ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr
          ⟨hG, fun K hK hpair => hno ⟨K, hK, hpair.1, hpair.2⟩⟩)
      rcases hexK with ⟨K, hK, h0, hl⟩
      by_cases hEq : K = w.K_star
      · subst hEq; exact ⟨h0, hl⟩
      · exfalso
        by_cases hK1 : K ∈ w.Ks₁
        · exact hnotR ⟨hG, Or.inl ⟨K, hK1, h0, hl⟩⟩
        · exact hnotK2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K,
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hK⟩, hK1⟩, l0, h0, hl⟩)
    cases l using Fin.cases with
    | zero => exact (hedge ⟨0, hpos⟩).1
    | succ l' => exact (hedge l').2
  let V_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)
  have hVi_card : ∀ i, (V_i i).card = w.b[i] + 1 := fun i => by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2; exact this), Finset.card_univ, Fintype.card_fin]
  have hVi_disj : (J_rem : Set (Fin w.b.length)).PairwiseDisjoint V_i := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨l₂, _, heq⟩
    exact hne (congrArg Sigma.fst (cB.injective heq)).symm
  have hsum_le : ∑ i ∈ J_rem, (w.b[i] + 1) ≤ w.K_star.card := by
    calc ∑ i ∈ J_rem, (w.b[i] + 1) = ∑ i ∈ J_rem, (V_i i).card := Finset.sum_congr rfl (fun i _ => (hVi_card i).symm)
      _ = (J_rem.biUnion V_i).card := (Finset.card_biUnion hVi_disj).symm
      _ ≤ w.K_star.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun i hi x hx => by
            rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩; exact hrem_in_K i hi l))
  -- Lower bound `2 * w.b'.length + excessSum w.b' ≤ ∑ i ∈ J_rem, (w.b[i] + 1)`:
  have hrem_ge : 2 * w.b'.length + excessSum w.b' ≤ ∑ i ∈ J_rem, (w.b[i] + 1) := by
    let M : ℕ := w.b.foldr max 2
    have hle_M_mem : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 2 := by
      intro l; induction l with
      | nil => intro _ hx; simp at hx
      | cons a tl ih =>
        intro x hx; simp only [List.foldr_cons]
        rcases List.mem_cons.mp hx with rfl | htl
        · exact le_max_left ..
        · exact le_trans (ih x htl) (le_max_right ..)
    have hJ_card : w.b'.length ≤ J_rem.card := by
      have hsub : Finset.univ ⊆ J_rem ∪ (J_X ∪ J_K2) := fun i _ => by
        by_cases h : i ∈ J_X ∪ J_K2
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have hcu := Finset.card_union_le J_X J_K2
      rw [Finset.card_univ, Fintype.card_fin] at hc
      dsimp only [TrappedWitness.b'] at ⊢; rw [List.length_drop]; omega
    have hper : ∀ i : Fin w.b.length, w.b[i] + 1 = 2 + ∑ h ∈ Finset.Icc 2 M, if h ≤ w.b[i] then 1 else 0 := fun i => by
      have h1 : 1 ≤ w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
      have h2 : w.b[i] ≤ M := hle_M_mem w.b w.b[i] (List.getElem_mem _)
      have hfilt : (Finset.Icc 2 M).filter (fun h => h ≤ w.b[i]) = Finset.Icc 2 w.b[i] := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.card_filter, hfilt, Nat.card_Icc]; omega
    have hsum_J : ∑ i ∈ J_rem, (w.b[i] + 1) =
        2 * J_rem.card + ∑ h ∈ Finset.Icc 2 M, (J_rem.filter (fun i => h ≤ w.b[i])).card := by
      calc ∑ i ∈ J_rem, (w.b[i] + 1)
          = ∑ i ∈ J_rem, (2 + ∑ h ∈ Finset.Icc 2 M, if h ≤ w.b[i] then 1 else 0) :=
              Finset.sum_congr rfl (fun i _ => hper i)
        _ = (∑ _i ∈ J_rem, 2) + ∑ i ∈ J_rem, ∑ h ∈ Finset.Icc 2 M, if h ≤ w.b[i] then 1 else 0 :=
              Finset.sum_add_distrib
        _ = 2 * J_rem.card + ∑ h ∈ Finset.Icc 2 M, ∑ i ∈ J_rem, if h ≤ w.b[i] then 1 else 0 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_comm]
        _ = 2 * J_rem.card + ∑ h ∈ Finset.Icc 2 M, (J_rem.filter (fun i => h ≤ w.b[i])).card := by
              simp_rw [Finset.card_filter]
    have hex_eq : excessSum w.b' = ∑ h ∈ Finset.Icc 2 M, countGe w.b' h := by
      have hper' : ∀ i : Fin w.b'.length, w.b'[i] - 1 = ∑ h ∈ Finset.Icc 2 M, if h ≤ w.b'[i] then 1 else 0 := fun i => by
        have h1 : 1 ≤ w.b'[i] := w.hb'.2.1 w.b'[i] (List.getElem_mem _)
        have h2 : w.b'[i] ≤ M := hle_M_mem w.b w.b'[i] (List.mem_of_mem_drop (List.getElem_mem _))
        have hfilt : (Finset.Icc 2 M).filter (fun h => h ≤ w.b'[i]) = Finset.Icc 2 w.b'[i] := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [← Finset.card_filter, hfilt, Nat.card_Icc]; omega
      calc excessSum w.b' = ∑ i : Fin w.b'.length, (w.b'[i] - 1) := rfl
        _ = ∑ i : Fin w.b'.length, ∑ h ∈ Finset.Icc 2 M, if h ≤ w.b'[i] then 1 else 0 :=
              Finset.sum_congr rfl (fun i _ => hper' i)
        _ = ∑ h ∈ Finset.Icc 2 M, ∑ i : Fin w.b'.length, if h ≤ w.b'[i] then 1 else 0 := Finset.sum_comm
        _ = ∑ h ∈ Finset.Icc 2 M, countGe w.b' h := Finset.sum_congr rfl (fun h _ => by
              rw [← Finset.card_filter, ← countGe_eq_card_fin])
    have hlayer : ∀ h ∈ Finset.Icc 2 M, countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := fun h _ => by
      have hdrop : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
        ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
      have hsub : Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i]) ⊆
          (J_rem.filter (fun i => h ≤ w.b[i])) ∪ (J_X ∪ J_K2) := fun i hi => by
        by_cases h1 : i ∈ J_X ∪ J_K2
        · exact Finset.mem_union_right _ h1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, (Finset.mem_filter.mp hi).2⟩)
      have hc := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..)
        (Nat.add_le_add_left (Finset.card_union_le ..) _))
      rw [← countGe_eq_card_fin] at hc; omega
    rw [hsum_J, hex_eq]
    have hsum_l := Finset.sum_le_sum hlayer
    omega
  omega

end Erdos561
