module

public import Erdos561.Gap3.Leaf3.Gap3Leaf3ChitGraph

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Antitone telescoping bound over `A ∪ B ∪ C = Icc 2 D` (`B, C ⊆ Icc 3 D` disjoint). -/
lemma antitone_ABC_sum_le {D : ℕ} (hD : 3 ≤ D) (f : ℕ → ℕ)
    (hf : ∀ u v, 2 ≤ u → u ≤ v → v ≤ D → f v ≤ f u)
    {B C : Finset ℕ} (hB : B ⊆ Finset.Icc 3 D) (hC : C ⊆ Finset.Icc 3 D) (hdisj : Disjoint B C) :
    let A := Finset.Icc 2 D \ (B ∪ C)
    ∑ h ∈ A, f h + ∑ h ∈ B, f (h - 1) + ∑ h ∈ C, f h ≤
      ∑ h ∈ Finset.Icc 2 D, f h + (if B = ∅ then 0 else f 2 - f D) := by
  intro A
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun h hA hB' =>
    (Finset.mem_sdiff.mp hA).2 (Finset.mem_union_left _ hB')
  have hABC_disj : Disjoint (A ∪ C) B := Finset.disjoint_left.mpr fun h hAC hB' => by
    rcases Finset.mem_union.mp hAC with hA | hC'
    · exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_union_left _ hB')
    · exact Finset.disjoint_left.mp hdisj hB' hC'
  have hAC_disj : Disjoint A C := Finset.disjoint_left.mpr fun h hA hC' =>
    (Finset.mem_sdiff.mp hA).2 (Finset.mem_union_right _ hC')
  have hunion : (A ∪ C) ∪ B = Finset.Icc 2 D := by
    ext h; simp only [A, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ((⟨hI, _⟩ | hC') | hB')
      · exact hI
      · have := Finset.mem_Icc.mp (hC hC'); omega
      · have := Finset.mem_Icc.mp (hB hB'); omega
    · intro hI; by_cases hb : h ∈ B
      · exact Or.inr hb
      · by_cases hc : h ∈ C
        · exact Or.inl (Or.inr hc)
        · exact Or.inl (Or.inl ⟨hI, fun hbc => by rcases hbc with hb' | hc' <;> [exact hb hb'; exact hc hc']⟩)
  have hsum_Icc : ∑ h ∈ A, f h + ∑ h ∈ C, f h + ∑ h ∈ B, f h = ∑ h ∈ Finset.Icc 2 D, f h := by
    rw [← Finset.sum_union hAC_disj, ← Finset.sum_union hABC_disj, hunion]
  by_cases hB0 : B = ∅
  · subst hB0; simp only [Finset.sum_empty, add_zero, ↓reduceIte]; omega
  · rw [if_neg hB0]
    have htele : ∑ h ∈ B, (f (h - 1) - f h) ≤ f 2 - f D := by
      have h1 : ∑ h ∈ B, (f (h - 1) - f h) ≤ ∑ h ∈ Finset.Icc 3 D, (f (h - 1) - f h) :=
        Finset.sum_le_sum_of_subset hB
      have h2 : ∑ h ∈ Finset.Icc 3 D, (f (h - 1) - f h) = f 2 - f D := by
        clear * - hD hf
        suffices ∀ k : ℕ, 2 + k ≤ D →
            ∑ h ∈ Finset.Icc 3 (2 + k), (f (h - 1) - f h) = f 2 - f (2 + k) by
          have := this (D - 2) (by omega)
          rwa [show 2 + (D - 2) = D by omega] at this
        intro k; induction k with
        | zero => intro _; rw [Finset.Icc_eq_empty (by omega : ¬ 3 ≤ 2 + 0)]; simp
        | succ k ih =>
          intro hk
          have hI : Finset.Icc 3 (2 + (k + 1)) = insert (2 + (k + 1)) (Finset.Icc 3 (2 + k)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), ih (by omega)]
          have hle1 : f (2 + (k + 1)) ≤ f (2 + k) := hf _ _ (by omega) (by omega) hk
          have hle2 : f (2 + k) ≤ f 2 := hf _ _ le_rfl (by omega) (by omega)
          rw [show 2 + (k + 1) - 1 = 2 + k by omega]
          omega
      exact le_trans h1 (le_of_eq h2)
    have hB_split : ∑ h ∈ B, f (h - 1) ≤ ∑ h ∈ B, f h + ∑ h ∈ B, (f (h - 1) - f h) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun h hh => by
        have hhI := Finset.mem_Icc.mp (hB hh)
        have hle := hf (h - 1) h (by omega) (by omega) hhI.2
        omega
    omega

/-- Peel `k₁` vertices from `H₂` (`Δ(H₂) ≤ 1`), hitting boundary edges of `V_red` first,
so `bdryEdgeCount (deleteVertsEdges H₂ U₁) V_red = bdryEdgeCount H₂ V_red - min (bdryEdgeCount H₂ V_red) k₁`. -/
lemma peel_bdry_first_from_H2 {N : ℕ} (H₂ : SimpleGraph (Fin N))
    (hH2_deg : ∀ w : Fin N, H₂.degree w ≤ 1) (V_red : Finset (Fin N))
    {k₁ : ℕ} (hk₁ : k₁ ≤ H₂.edgeSet.ncard) :
    ∃ U₁ : Finset (Fin N),
      U₁.card = k₁ ∧
      (deleteVertsEdges H₂ U₁).edgeSet.ncard + k₁ = H₂.edgeSet.ncard ∧
      bdryEdgeCount (deleteVertsEdges H₂ U₁) V_red =
        bdryEdgeCount H₂ V_red - min (bdryEdgeCount H₂ V_red) k₁ := by
  let E_bd := H₂.edgeFinset.filter (fun e => ∃ v ∈ V_red, v ∈ e)
  let E_out := H₂.edgeFinset \ E_bd
  have hdisj_E : Disjoint E_bd E_out := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 h1
  have hunion_E : E_bd ∪ E_out = H₂.edgeFinset := Finset.union_sdiff_of_subset (Finset.filter_subset ..)
  have hE_tot : E_bd.card + E_out.card = H₂.edgeSet.ncard := by
    rw [← Finset.card_union_of_disjoint hdisj_E, hunion_E, ← H₂.coe_edgeFinset, Set.ncard_coe_finset]
  let m_bd := min E_bd.card k₁
  let m_out := k₁ - m_bd
  have hm_bd : m_bd ≤ E_bd.card := min_le_left ..
  have hm_out : m_out ≤ E_out.card := by omega
  obtain ⟨S_bd, hSbd_sub, hSbd_card⟩ := Finset.exists_subset_card_eq hm_bd
  obtain ⟨S_out, hSout_sub, hSout_card⟩ := Finset.exists_subset_card_eq hm_out
  have hS_disj : Disjoint S_bd S_out := Finset.disjoint_left.mpr fun e h1 h2 =>
    Finset.disjoint_left.mp hdisj_E (hSbd_sub h1) (hSout_sub h2)
  let S_del := S_bd ∪ S_out
  have hSdel_sub : S_del ⊆ H₂.edgeFinset := Finset.union_subset
    (Finset.Subset.trans hSbd_sub (Finset.filter_subset ..))
    (Finset.Subset.trans hSout_sub Finset.sdiff_subset)
  have hSdel_card : S_del.card = k₁ := by
    rw [Finset.card_union_of_disjoint hS_disj, hSbd_card, hSout_card]; omega
  -- Pick one endpoint per edge in `S_del`; since `Δ(H₂) ≤ 1`, edges are vertex-disjoint!
  have hex : ∀ e : {e // e ∈ S_del}, ∃ v : Fin N, v ∈ e.1 := fun e => by
    induction e.1 using Sym2.ind with | _ x y => exact ⟨x, Sym2.mem_mk_left ..⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := fun e₁ e₂ heq => by
    have hmem₁ := hf e₁; have hmem₂ := heq ▸ hf e₂
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hmem₁
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hmem₂
    have ha₁ := H₂.mem_edgeFinset.mp (hSdel_sub e₁.2)
    have ha₂ := H₂.mem_edgeFinset.mp (hSdel_sub e₂.2)
    rw [hw₁] at ha₁; rw [hw₂] at ha₂
    have hcard : (H₂.neighborFinset (f e₁)).card ≤ 1 := by
      rw [H₂.card_neighborFinset_eq_degree]; exact hH2_deg _
    have hw_eq := Finset.card_le_one.mp hcard w₁ ((H₂.mem_neighborFinset ..).mpr ha₁)
      w₂ ((H₂.mem_neighborFinset ..).mpr ha₂)
    exact Subtype.ext (by rw [hw₁, hw₂, hw_eq])
  let U₁ : Finset (Fin N) := Finset.univ.image f
  have hU₁_card : U₁.card = k₁ := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hSdel_card]
  have hdel_iff : ∀ e ∈ H₂.edgeFinset,
      e ∈ (deleteVertsEdges H₂ U₁).edgeFinset ↔ e ∉ S_del := fun e he => by
    induction e using Sym2.ind with | _ x y =>
      have hxy := H₂.mem_edgeFinset.mp he
      rw [(deleteVertsEdges H₂ U₁).mem_edgeFinset]
      simp only [deleteVertsEdges]
      constructor
      · rintro ⟨_, hx, hy⟩ hS
        have hm := hf ⟨s(x, y), hS⟩
        have hmem_U : f ⟨s(x, y), hS⟩ ∈ U₁ := Finset.mem_image.mpr ⟨⟨s(x, y), hS⟩, Finset.mem_univ _, rfl⟩
        rcases Sym2.mem_iff.mp hm with hfx | hfy
        · exact hx (hfx ▸ hmem_U)
        · exact hy (hfy ▸ hmem_U)
      · intro hnot
        refine ⟨hxy, ?_, ?_⟩
        · intro hxU; rcases Finset.mem_image.mp hxU with ⟨e', _, hfe⟩
          have hmx : x ∈ e'.1 := by change (x, y).1 ∈ e'.1; rw [← hfe]; exact hf e'
          obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hmx
          have haz := H₂.mem_edgeFinset.mp (hSdel_sub e'.2)
          rw [hz] at haz
          have hcard : (H₂.neighborFinset x).card ≤ 1 := by
            rw [H₂.card_neighborFinset_eq_degree]; exact hH2_deg x
          have hyz := Finset.card_le_one.mp hcard y ((H₂.mem_neighborFinset ..).mpr hxy)
            z ((H₂.mem_neighborFinset ..).mpr haz)
          have heq : s(x, y) = e'.1 := by rw [hz, hyz]
          exact hnot (heq ▸ e'.2)
        · intro hyU; rcases Finset.mem_image.mp hyU with ⟨e', _, hfe⟩
          have hmy : y ∈ e'.1 := by change (x, y).2 ∈ e'.1; rw [← hfe]; exact hf e'
          obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hmy
          have haz := H₂.mem_edgeFinset.mp (hSdel_sub e'.2)
          rw [hz] at haz
          have hcard : (H₂.neighborFinset y).card ≤ 1 := by
            rw [H₂.card_neighborFinset_eq_degree]; exact hH2_deg y
          have hxz := Finset.card_le_one.mp hcard x ((H₂.mem_neighborFinset ..).mpr hxy.symm)
            z ((H₂.mem_neighborFinset ..).mpr haz)
          have heq : s(x, y) = e'.1 := by rw [Sym2.eq_swap, hz, hxz]
          exact hnot (heq ▸ e'.2)
  have hdel_eq : (deleteVertsEdges H₂ U₁).edgeFinset = H₂.edgeFinset \ S_del := by
    ext e; simp only [Finset.mem_sdiff]
    constructor
    · intro he; have heH : e ∈ H₂.edgeFinset := by
        induction e using Sym2.ind with | _ x y =>
          exact H₂.mem_edgeFinset.mpr ((deleteVertsEdges H₂ U₁).mem_edgeFinset.mp he).1
      exact ⟨heH, (hdel_iff e heH).mp he⟩
    · rintro ⟨heH, hnot⟩; exact (hdel_iff e heH).mpr hnot
  have he_sum : (deleteVertsEdges H₂ U₁).edgeSet.ncard + k₁ = H₂.edgeSet.ncard := by
    rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset,
        ← H₂.coe_edgeFinset, Set.ncard_coe_finset, hdel_eq,
        Finset.card_sdiff_of_subset hSdel_sub, hSdel_card]
    have hc : S_del.card ≤ H₂.edgeFinset.card := Finset.card_le_card hSdel_sub
    omega
  have hbd_eq : bdryEdgeCount (deleteVertsEdges H₂ U₁) V_red = E_bd.card - m_bd := by
    unfold bdryEdgeCount
    have hsub : (deleteVertsEdges H₂ U₁).edgeFinset.filter (fun e => ∃ v ∈ V_red, v ∈ e) = E_bd \ S_bd := by
      rw [hdel_eq]; ext e; simp only [Finset.mem_filter, Finset.mem_sdiff, E_bd, S_del, Finset.mem_union]
      constructor
      · rintro ⟨⟨heH, hnot⟩, hv⟩; exact ⟨⟨heH, hv⟩, fun h => hnot (Or.inl h)⟩
      · rintro ⟨⟨heH, hv⟩, hnot⟩
        refine ⟨⟨heH, ?_⟩, hv⟩
        rintro (h1 | h2)
        · exact hnot h1
        · exact (Finset.mem_sdiff.mp (hSout_sub h2)).2 (Finset.mem_filter.mpr ⟨heH, hv⟩)
    rw [hsub, Finset.card_sdiff_of_subset hSbd_sub, hSbd_card]
  exact ⟨U₁, hU₁_card, he_sum, hbd_eq⟩

/-- Vertex + boundary degree-`≥ 2` bound for `K_red` + `H_R` (`Δ(H_R) ≤ 1`):
`2 * countGe a 2 + excessSum a ≤ V_red.card + bdryEdgeCount H_R V_red`. -/
lemma k_red_bdry_deg2_bound {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {K_red : Finset (Finset (Fin N))}
    (hHR_deg : ∀ w : Fin N, H_R.degree w ≤ 1)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let V_red := K_red.biUnion id
    2 * countGe a 2 + excessSum a ≤ V_red.card + bdryEdgeCount H_R V_red := by
  intro V_red
  let I2 := (Finset.univ : Finset (Fin a.length)).filter (fun i => 2 ≤ a[i])
  let S_i (i : Fin a.length) : Finset (Fin a[i]) :=
    Finset.univ.filter (fun l => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let H_i (i : Fin a.length) : Finset (Fin a[i]) :=
    Finset.univ.filter (fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hpart_i : ∀ i : Fin a.length, (S_i i).card + (H_i i).card = a[i] := fun i => by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    change (H_i i).card + (S_i i).card = a[i] at h1; omega
  have hS_in_K : ∀ (i : Fin a.length) (l : Fin a[i]), l ∈ S_i i →
      ∃ K ∈ K_red, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K := fun i l hl => by
    have hnotH : ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := (Finset.mem_filter.mp hl).2
    have hRadj := c.toHom.map_rel (show (starForestL a).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ by
      simp [starForestL, starForest, (Fin.succ_ne_zero l).symm])
    rcases hR_cov _ _ hRadj with hK | hH
    · exact hK
    · exact absurd hH hnotH
  have hHi_le1 : ∀ i : Fin a.length, (H_i i).card ≤ 1 := fun i => by
    have hsub : (H_i i).image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      exact (H_R.mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
    have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (H_i i) := fun l₁ _ l₂ _ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, H_R.card_neighborFinset_eq_degree] at hc
    exact le_trans hc (hHR_deg _)
  let V_i (i : Fin a.length) : Finset (Fin N) :=
    ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => c ⟨i, j⟩)).filter (· ∈ V_red)
  have hVi_disj : (I2 : Set (Fin a.length)).PairwiseDisjoint V_i := fun i₁ _ i₂ _ hne => by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv₁ hv₂
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hv₁).1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hv₂).1 with ⟨j₂, _, heq⟩
    exact hne (congrArg Sigma.fst (c.injective heq)).symm
  have hsum_Vi : ∑ i ∈ I2, (V_i i).card ≤ V_red.card := by
    rw [← Finset.card_biUnion hVi_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ v hv => (Finset.mem_filter.mp hv).2)
  have hSi_le_Vi : ∀ i ∈ I2, (S_i i).card + 1 ≤ (V_i i).card := fun i hi => by
    have ha2 : 2 ≤ a[i] := (Finset.mem_filter.mp hi).2
    have hSi_pos : 1 ≤ (S_i i).card := by have := hpart_i i; have := hHi_le1 i; omega
    obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hSi_pos
    obtain ⟨K₀, hK₀, h0K₀, _⟩ := hS_in_K i l₀ hl₀
    have hsub : insert (c ⟨i, 0⟩) ((S_i i).image (fun l => c ⟨i, l.succ⟩)) ⊆ V_i i := fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
          Finset.mem_biUnion.mpr ⟨K₀, hK₀, h0K₀⟩⟩
      · rcases Finset.mem_image.mp hv' with ⟨l, hl, rfl⟩
        obtain ⟨K, hK, _, hlK⟩ := hS_in_K i l hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
          Finset.mem_biUnion.mpr ⟨K, hK, hlK⟩⟩
    have hnot : c ⟨i, 0⟩ ∉ (S_i i).image (fun l => c ⟨i, l.succ⟩) := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
      exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
    have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (S_i i) := fun l₁ _ l₂ _ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj] at hc
    exact hc
  have hsum_Hi : ∑ i ∈ I2, (H_i i).card ≤ bdryEdgeCount H_R V_red := by
    let P : Finset (Σ i : Fin a.length, Fin a[i]) :=
      Finset.univ.filter (fun p => p.1 ∈ I2 ∧ H_R.Adj (c ⟨p.1, 0⟩) (c ⟨p.1, p.2.succ⟩))
    have hP_card : P.card = ∑ i ∈ I2, (H_i i).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => p) (fun p hp => by
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_sigma.mpr ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩)
        (fun _ _ _ _ h => h) (fun p hp => by
        have h := Finset.mem_sigma.mp hp
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, (Finset.mem_filter.mp h.2).2⟩, rfl⟩)
    unfold bdryEdgeCount
    rw [← hP_card]
    refine Finset.card_le_card_of_injOn (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, p.2.succ⟩)) (fun p hp => by
      have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have ha2 : 2 ≤ a[p.1] := (Finset.mem_filter.mp hp'.1).2
      have hSi_pos : 1 ≤ (S_i p.1).card := by have := hpart_i p.1; have := hHi_le1 p.1; omega
      obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hSi_pos
      obtain ⟨K₀, hK₀, h0K₀, _⟩ := hS_in_K p.1 l₀ hl₀
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨H_R.mem_edgeFinset.mpr hp'.2,
        c ⟨p.1, 0⟩, Finset.mem_biUnion.mpr ⟨K₀, hK₀, h0K₀⟩, Sym2.mem_mk_left ..⟩))
      (fun p₁ _ p₂ _ heq => by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' := c.injective h1; have h2' := c.injective h2
          rcases p₁ with ⟨i₁, l₁⟩; rcases p₂ with ⟨i₂, l₂⟩
          have hi : i₁ = i₂ := congrArg Sigma.fst h1'; subst hi
          exact congrArg (Sigma.mk i₁) (Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj h2').2))
        · have h1' := c.injective h1
          rcases p₁ with ⟨i₁, l₁⟩; rcases p₂ with ⟨i₂, l₂⟩
          have hi : i₁ = i₂ := congrArg Sigma.fst h1'; subst hi
          exact absurd (eq_of_heq (Sigma.mk.inj h1').2).symm (Fin.succ_ne_zero _))
  have hsum_I2 : ∑ i ∈ I2, (a[i] + 1) ≤ V_red.card + bdryEdgeCount H_R V_red := by
    have h1 : ∀ i ∈ I2, a[i] + 1 ≤ (V_i i).card + (H_i i).card := fun i hi => by
      have := hpart_i i; have := hSi_le_Vi i hi; omega
    have h2 := Finset.sum_le_sum h1
    conv_rhs at h2 => rw [Finset.sum_add_distrib]
    linarith only [h2, hsum_Vi, hsum_Hi]
  have hex_eq : 2 * countGe a 2 + excessSum a = ∑ i ∈ I2, (a[i] + 1) := by
    have hper' : ∀ i : Fin a.length, (if 2 ≤ a[i] then a[i] + 1 else 0) =
        (if 2 ≤ a[i] then 2 else 0) + (a[i] - 1) := fun i => by
      have := isValidSeq_pos ha i; split_ifs <;> omega
    have hsum1 : ∑ i ∈ I2, (a[i] + 1) = ∑ i : Fin a.length, (if 2 ≤ a[i] then a[i] + 1 else 0) := by
      rw [← Finset.sum_filter]
    rw [hsum1, Finset.sum_congr rfl (fun i _ => hper' i), Finset.sum_add_distrib]
    have h2 : ∑ i : Fin a.length, (if 2 ≤ a[i] then 2 else 0) = 2 * countGe a 2 := by
      rw [countGe_eq_card_fin, Finset.card_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h2]; unfold excessSum; rfl
  linarith only [hsum_I2, hex_eq]


end Erdos561
