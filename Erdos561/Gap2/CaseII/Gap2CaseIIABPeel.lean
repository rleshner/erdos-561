module

public import Erdos561.Gap2.CaseII.Gap2CaseIIPeelComps

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

noncomputable section

private lemma exists_tutte_berge_fintype_ab {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) :
    ∃ (A : Finset W) (M : SimpleGraph W),
      M ≤ H ∧ (∀ x : W, M.degree x ≤ 1) ∧
      2 * M.edgeSet.ncard + oddCompCount H A = Fintype.card W + A.card := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm
  obtain ⟨A', hA'⟩ := exists_tutte_berge_barrier H'
  obtain ⟨M', hM'le, hM'deg, hM'card⟩ := hasMatchingOfSize_matchingNum H'
  let A : Finset W := A'.image e.symm
  let M : SimpleGraph W := M'.comap e
  have hA_card : A.card = A'.card := Finset.card_image_of_injective _ e.symm.injective
  have hM_le : M ≤ H := fun u v h => by simpa [H'] using hM'le h
  have hM_deg : ∀ x : W, M.degree x ≤ 1 := fun x => by
    rw [← M.card_neighborFinset_eq_degree]
    have hle : (M.neighborFinset x).card ≤ (M'.neighborFinset (e x)).card := by
      rw [← Finset.card_image_of_injective (M.neighborFinset x) e.injective]
      exact Finset.card_le_card (fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
        exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset M x w).mp hw))
    rw [M'.card_neighborFinset_eq_degree] at hle
    exact le_trans hle (hM'deg (e x))
  have hM_card : M.edgeSet.ncard = M'.edgeSet.ncard := by
    rw [← M.coe_edgeFinset, Set.ncard_coe_finset, ← M'.coe_edgeFinset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun s _ => s.map e) ?_ ?_ ?_
    · intro s hs; induction s using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at hs; rw [mem_edgeFinset, Sym2.map_mk, mem_edgeSet]; exact hs
    · intro _ _ _ _ hEq; exact (Sym2.map.injective e.injective) hEq
    · intro s' hs'; induction s' using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at hs'
      exact ⟨s(e.symm a, e.symm b), by rw [mem_edgeFinset, mem_edgeSet]; simpa [M] using hs', by simp⟩
  have hodd_eq : oddCompCount H A = oddCompCount H' A' := by
    unfold oddCompCount
    let Γ := ((⊤ : H.Subgraph).deleteVerts (A : Set W)).coe
    let Γ' := ((⊤ : H'.Subgraph).deleteVerts (A' : Set (Fin (Fintype.card W)))).coe
    have hmemA : ∀ x : W, x ∈ A ↔ e x ∈ A' := fun x => by
      simp only [A, Finset.mem_image]
      exact ⟨fun ⟨y, hy, hEq⟩ => by rw [← hEq, e.apply_symm_apply]; exact hy,
             fun h => ⟨e x, h, e.symm_apply_apply x⟩⟩
    let iso : Γ ≃g Γ' :=
      { toFun := fun x => ⟨e x.1, by
          have hx := x.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at hx ⊢; rwa [← hmemA]⟩
        invFun := fun y => ⟨e.symm y.1, by
          have hy := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at hy ⊢; rw [hmemA, e.apply_symm_apply]; exact hy⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y)
        map_rel_iff' := by
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          simp only [Γ, Γ', Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj,
            Finset.mem_coe, H', comap_adj]
          have hx' : x ∉ A := by simpa using hx
          have hy' : y ∉ A := by simpa using hy
          have hxe : e x ∉ A' := by rwa [← hmemA]
          have hye : e y ∉ A' := by rwa [← hmemA]
          simp [hx', hy', hxe, hye] }
    have hcard_c : ∀ c : Γ.ConnectedComponent, (c.map iso.toHom).supp.ncard = c.supp.ncard := fun c => by
      have hsup : (c.map iso.toHom).supp = iso '' c.supp := by
        ext y; constructor
        · intro hy
          refine ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩
          have h1 : Γ'.connectedComponentMk y = c.map iso.toHom := (ConnectedComponent.mem_supp_iff _ _).mp hy
          have h2 : Γ.connectedComponentMk (iso.symm y) = c := by
            have := congrArg (ConnectedComponent.map iso.symm.toHom) h1
            induction c using ConnectedComponent.ind with | h x =>
            simp only [ConnectedComponent.map_mk] at this
            have hinv : iso.symm.toHom (iso.toHom x) = x := iso.symm_apply_apply x
            rw [hinv] at this; exact this
          exact (ConnectedComponent.mem_supp_iff _ _).mpr h2
        · rintro ⟨x, hx, rfl⟩
          rw [ConnectedComponent.mem_supp_iff] at hx ⊢
          rw [← hx, ConnectedComponent.map_mk]; rfl
      rw [hsup, Set.ncard_image_of_injective _ iso.injective]
    have himg : Γ'.oddComponents = ConnectedComponent.map iso.toHom '' Γ.oddComponents := by
      ext c'; constructor
      · intro hc'
        refine ⟨c'.map iso.symm.toHom, ?_, ?_⟩
        · have h1 := hcard_c (c'.map iso.symm.toHom)
          have h2 : (c'.map iso.symm.toHom).map iso.toHom = c' := by
            induction c' using ConnectedComponent.ind with | h y =>
            simp [ConnectedComponent.map_mk]
          rw [h2] at h1; change Odd _; rw [← h1]; exact hc'
        · induction c' using ConnectedComponent.ind with | h y =>
          simp [ConnectedComponent.map_mk]
      · rintro ⟨c, hc, rfl⟩; change Odd _; rw [hcard_c c]; exact hc
    rw [himg, Set.ncard_image_of_injective]
    intro c₁ c₂ hEq
    have := congrArg (ConnectedComponent.map iso.symm.toHom) hEq
    induction c₁ using ConnectedComponent.ind with | h x₁ =>
    induction c₂ using ConnectedComponent.ind with | h x₂ =>
    simpa [ConnectedComponent.map_mk] using this
  exact ⟨A, M, hM_le, hM_deg, by omega⟩

/-- **Tutte–Berge Upper Bound on `tauAB G α β` via `gadgetGraph G α β`**:
For any `G : SimpleGraph (Fin N)` with `Δ(G) ≤ α + β`, there exists `A : Finset (GadgetVert G α β)`
such that `(tauAB G α β : ℤ) ≤ (oddCompCount (gadgetGraph G α β) A : ℤ) - (A.card : ℤ)`. -/
lemma tauAB_le_gadget_deficiency {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hdeg : ∀ v : Fin N, G.degree v ≤ α + β) :
    ∃ A : Finset (GadgetVert G α β),
      (tauAB G α β : ℤ) ≤ (oddCompCount (gadgetGraph G α β) A : ℤ) - (A.card : ℤ) := by
  let Γ := gadgetGraph G α β
  obtain ⟨A, M, hMle, hMdeg, hTB⟩ := exists_tutte_berge_fintype_ab Γ
  let Z : Finset (Fin N) :=
    Finset.univ.filter (fun v => ∃ x : GadgetVert G α β, belongsTo v x ∧ M.degree x = 0)
  let Unm : Finset (GadgetVert G α β) := Finset.univ.filter (fun x => M.degree x = 0)
  have hZ_le_Unm : Z.card ≤ Unm.card := by
    have hfun : ∀ v : Fin N, v ∈ Z → ∃ x ∈ Unm, belongsTo v x := fun v hv => by
      obtain ⟨x, hbx, hdeg0⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg0⟩, hbx⟩
    choose f hf using hfun
    have hinj : Function.Injective (fun v : {v // v ∈ Z} => f v.1 v.2) := by
      intro v₁ v₂ heq
      dsimp only at heq
      have h1 := (hf v₁.1 v₁.2).2
      have h2 : belongsTo v₂.1 (f v₁.1 v₁.2) := heq.symm ▸ (hf v₂.1 v₂.2).2
      cases hx : f v₁.1 v₁.2 with
      | half u w _ => simp [belongsTo, hx] at h1 h2; exact Subtype.ext (h1.symm.trans h2)
      | must u _ => simp [belongsTo, hx] at h1 h2; exact Subtype.ext (h1.symm.trans h2)
      | flex u _ => simp [belongsTo, hx] at h1 h2; exact Subtype.ext (h1.symm.trans h2)
      | parity _ => simp [belongsTo, hx] at h1
    have hcard_le : (Finset.univ : Finset {v // v ∈ Z}).card ≤ Unm.card := by
      calc (Finset.univ : Finset {v // v ∈ Z}).card
          = ((Finset.univ : Finset {v // v ∈ Z}).image (fun v => f v.1 v.2)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ Unm.card := Finset.card_le_card (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
            exact (hf v.1 v.2).1)
    simpa [Fintype.card_coe] using hcard_le
  have hUnm_eq : Unm.card + 2 * M.edgeSet.ncard = Fintype.card (GadgetVert G α β) := by
    have hhand := M.sum_degrees_eq_twice_card_edges
    have hedge : M.edgeSet.ncard = M.edgeFinset.card := by
      rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    have hsum_deg : ∑ x : GadgetVert G α β, M.degree x = (Finset.univ \ Unm).card := by
      have hsplit : ∑ x : GadgetVert G α β, M.degree x =
          (∑ x ∈ Unm, M.degree x) + ∑ x ∈ Finset.univ \ Unm, M.degree x := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [hsplit]
      have h0 : ∑ x ∈ Unm, M.degree x = 0 :=
        Finset.sum_eq_zero (fun x hx => (Finset.mem_filter.mp hx).2)
      have h1 : ∑ x ∈ Finset.univ \ Unm, M.degree x = (Finset.univ \ Unm).card := by
        calc ∑ x ∈ Finset.univ \ Unm, M.degree x
            = ∑ _x ∈ Finset.univ \ Unm, 1 := Finset.sum_congr rfl (fun x hx => by
                have hne0 : M.degree x ≠ 0 := by
                  intro h0'; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩)
                have hle1 := hMdeg x; omega)
          _ = (Finset.univ \ Unm).card := by simp
      omega
    have hcard_sdiff : Unm.card + (Finset.univ \ Unm).card = Fintype.card (GadgetVert G α β) := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Unm), Finset.card_univ]
    omega
  let G' := deleteVertsEdges G Z
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G'.Adj u v ∧ ∃ h : G.Adj u v, ¬ M.Adj (.half u v h) (.half v u h.symm)
      symm := ⟨fun _ _ ⟨hG', h, hnot⟩ => ⟨hG'.symm, h.symm, fun h' => hnot h'.symm⟩⟩
      loopless := ⟨fun u ⟨hG', _⟩ => G'.loopless.irrefl u hG'⟩ }
  have hRle : R ≤ G' := fun _ _ h => h.1
  have hRdeg : ∀ v : Fin N, R.degree v ≤ α := by
    intro v
    by_cases hvZ : v ∈ Z
    · have h0 : R.degree v = 0 := by
        rw [← R.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [mem_neighborFinset] at hw; exact hw.1.2.1 hvZ
      omega
    · have hM_pos : ∀ x : GadgetVert G α β, belongsTo v x → M.degree x = 1 := fun x hbx => by
        have hne0 : M.degree x ≠ 0 := fun h0 => hvZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hbx, h0⟩)
        have hle1 := hMdeg x; omega
      have hpartner : ∀ w : {w // w ∈ R.neighborFinset v},
          ∃ y ∈ coreFinset G α β v,
            M.Adj (.half v w.1 ((mem_neighborFinset R v w.1).mp w.2).2.choose) y := by
        rintro ⟨w, hw⟩
        have hRw := (mem_neighborFinset R v w).mp hw
        have hGvw : G.Adj v w := hRw.2.choose
        have hnotM : ¬ M.Adj (.half v w hGvw) (.half w v hGvw.symm) := hRw.2.choose_spec
        have hdeg1 := hM_pos (.half v w hGvw) rfl
        rw [← M.card_neighborFinset_eq_degree] at hdeg1
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (M.neighborFinset (.half v w hGvw)).card)
        have hMy : M.Adj (.half v w hGvw) y := (mem_neighborFinset M _ _).mp hy
        have hΓy : Γ.Adj (.half v w hGvw) y := hMle hMy
        cases y with
        | half u' w' h' =>
          simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
          rcases hΓy with ⟨rfl, rfl⟩
          exact absurd hMy hnotM
        | must u' i =>
          simp only [Γ, gadgetGraph, gadgetAdj] at hΓy; subst hΓy
          exact ⟨.must v i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), hMy⟩
        | flex u' i =>
          simp only [Γ, gadgetGraph, gadgetAdj] at hΓy; subst hΓy
          exact ⟨.flex v i, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), hMy⟩
        | parity _ => simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
      choose g hg using hpartner
      have hinj : Function.Injective g := by
        intro w₁ w₂ heq
        have h1 := (hg w₁).2
        have h2 := (hg w₂).2
        rw [← heq] at h2
        have hdeg_g := hMdeg (g w₁)
        rw [← M.card_neighborFinset_eq_degree] at hdeg_g
        have hm1 : .half v w₁.1 ((mem_neighborFinset R v w₁.1).mp w₁.2).2.choose ∈ M.neighborFinset (g w₁) :=
          (mem_neighborFinset M _ _).mpr h1.symm
        have hm2 : .half v w₂.1 ((mem_neighborFinset R v w₂.1).mp w₂.2).2.choose ∈ M.neighborFinset (g w₁) :=
          (mem_neighborFinset M _ _).mpr h2.symm
        have heq_h := Finset.card_le_one.mp hdeg_g _ hm1 _ hm2
        injection heq_h with _ hw_eq; exact Subtype.ext hw_eq
      have hcard := calc (R.neighborFinset v).card
          = (Finset.univ : Finset {w // w ∈ R.neighborFinset v}).card := by simp
        _ = ((Finset.univ : Finset {w // w ∈ R.neighborFinset v}).image g).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (coreFinset G α β v).card := Finset.card_le_card (fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩; exact (hg w).1)
        _ = α := card_coreFinset G α β hdeg v
      rwa [R.card_neighborFinset_eq_degree] at hcard
  have hBdeg : ∀ v : Fin N, (G' \ R).degree v ≤ β := by
    intro v
    by_cases hvZ : v ∈ Z
    · have h0 : (G' \ R).degree v = 0 := by
        rw [← (G' \ R).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [mem_neighborFinset] at hw; exact hw.1.2.1 hvZ
      omega
    · have hM_pos : ∀ x : GadgetVert G α β, belongsTo v x → M.degree x = 1 := fun x hbx => by
        have hne0 : M.degree x ≠ 0 := fun h0 => hvZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hbx, h0⟩)
        have hle1 := hMdeg x; omega
      have hmust_partner : ∀ i : Fin (G.degree v - β),
          ∃ w : Fin N, ∃ h : G.Adj v w, w ∉ (G' \ R).neighborFinset v ∧
            M.Adj (.must v i) (.half v w h) := by
        intro i
        have hdeg1 := hM_pos (.must v i) rfl
        rw [← M.card_neighborFinset_eq_degree] at hdeg1
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (M.neighborFinset (.must v i)).card)
        have hMy : M.Adj (.must v i) y := (mem_neighborFinset M _ _).mp hy
        have hΓy : Γ.Adj (.must v i) y := hMle hMy
        cases y with
        | half u' w h' =>
          simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
          have hu' : v = u' := hΓy.symm
          subst u'
          refine ⟨w, h', fun hwB => ?_, hMy⟩
          rw [mem_neighborFinset] at hwB
          have hnotR : ¬ R.Adj v w := hwB.2
          have hMhalf : M.Adj (.half v w h') (.half w v h'.symm) := by
            by_contra hnotM; exact hnotR ⟨hwB.1, h', hnotM⟩
          have hdeg_h := hMdeg (.half v w h')
          rw [← M.card_neighborFinset_eq_degree] at hdeg_h
          have hm1 : .must v i ∈ M.neighborFinset (.half v w h') := (mem_neighborFinset M _ _).mpr hMy.symm
          have hm2 : .half w v h'.symm ∈ M.neighborFinset (.half v w h') := (mem_neighborFinset M _ _).mpr hMhalf
          have heq := Finset.card_le_one.mp hdeg_h _ hm1 _ hm2
          cases heq
        | must _ _ => simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
        | flex _ _ => simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
        | parity _ => simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
      choose g hg_adj hg_notB hg_M using hmust_partner
      have hinj : Function.Injective g := by
        intro i₁ i₂ heq
        have h1 := hg_M i₁
        have h2 := hg_M i₂
        have hdeg_h := hMdeg (.half v (g i₁) (hg_adj i₁))
        rw [← M.card_neighborFinset_eq_degree] at hdeg_h
        have hm1 : .must v i₁ ∈ M.neighborFinset (.half v (g i₁) (hg_adj i₁)) :=
          (mem_neighborFinset M _ _).mpr h1.symm
        have hhalf_eq : (GadgetVert.half v (g i₁) (hg_adj i₁) : GadgetVert G α β) =
            GadgetVert.half v (g i₂) (hg_adj i₂) := by
          congr 1
        have hm2 : .must v i₂ ∈ M.neighborFinset (.half v (g i₁) (hg_adj i₁)) := by
          rw [mem_neighborFinset, hhalf_eq]; exact h2.symm
        have heq_m := Finset.card_le_one.mp hdeg_h _ hm1 _ hm2
        injection heq_m
      have hdisj : Disjoint ((G' \ R).neighborFinset v) (Finset.univ.image g) := by
        rw [Finset.disjoint_left]; intro w hwB hwg
        rcases Finset.mem_image.mp hwg with ⟨i, _, rfl⟩
        exact hg_notB i hwB
      have hsub : (G' \ R).neighborFinset v ∪ Finset.univ.image g ⊆ G.neighborFinset v := by
        intro w hw; rcases Finset.mem_union.mp hw with hwB | hwg
        · rw [mem_neighborFinset] at hwB ⊢; exact hwB.1.1
        · rcases Finset.mem_image.mp hwg with ⟨i, _, rfl⟩
          exact (mem_neighborFinset G v (g i)).mpr (hg_adj i)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin, (G' \ R).card_neighborFinset_eq_degree,
        G.card_neighborFinset_eq_degree] at hcard
      omega
  have htau_le : tauAB G α β ≤ Z.card :=
    tauAB_le_of_coloring (U := Z) ⟨R, hRle, fun v => by convert hRdeg v, fun v => by convert hBdeg v⟩
  refine ⟨A, ?_⟩
  have hnat : tauAB G α β + A.card ≤ oddCompCount Γ A := by omega
  have hint : (tauAB G α β : ℤ) + (A.card : ℤ) ≤ (oddCompCount Γ A : ℤ) := by exact_mod_cast hnat
  linarith only [hint]

end

end Erdos561
