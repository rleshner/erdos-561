module

public import Erdos561.Engine.VDTutteBergeSaturatedBarrier

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma card_ge_D_add_one_of_bdry_le_nu {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K : Finset (Fin N)} (hK_ne : K.Nonempty) (hb_le : bdryDef G D K ≤ D - 2) :
    D + 1 ≤ K.card := by
  by_contra hlt
  have hK_le : K.card ≤ D := by omega
  have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr hK_ne
  have hdeg_le : ∀ v ∈ K, degIn G K v ≤ K.card - 1 := fun v hv => by
    unfold degIn
    have hsub : K.filter (G.Adj v) ⊆ K.erase v := fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hwK, hvw⟩
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hvw).symm, hwK⟩
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem hv])
  have hbdry_ge : K.card * (D - (K.card - 1)) ≤ bdryDef G D K := by
    unfold bdryDef
    calc K.card * (D - (K.card - 1)) = ∑ _v ∈ K, (D - (K.card - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ K, (D - degIn G K v) := Finset.sum_le_sum (fun v hv => Nat.sub_le_sub_left (hdeg_le v hv) D)
  have hprod_ge : D ≤ K.card * (D - (K.card - 1)) := by
    have hmul : (K.card - 1) * (D - K.card) + D = K.card * (D - (K.card - 1)) := by
      zify [hK_pos, hK_le, show K.card - 1 ≤ D by omega]; ring
    omega
  omega

private lemma matchingNum_inducedOn_le_half {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    matchingNum (inducedOn G K) ≤ K.card / 2 := by
  obtain ⟨M, hMG, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum (inducedOn G K)
  have hsum : ∑ v ∈ K, M.degree v = 2 * M.edgeFinset.card := by
    have hhs := M.sum_degrees_eq_twice_card_edges
    have hzero : ∀ v ∉ K, M.degree v = 0 := fun v hv => by
      rw [← M.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [mem_neighborFinset] at hw; exact hv (hMG hw).1
    have hpart : ∑ v ∈ Finset.univ \ K, M.degree v + ∑ v ∈ K, M.degree v = ∑ v : Fin N, M.degree v :=
      Finset.sum_sdiff (Finset.subset_univ K)
    have hz2 : ∑ v ∈ Finset.univ \ K, M.degree v = 0 :=
      Finset.sum_eq_zero (fun v hv => hzero v (Finset.mem_sdiff.mp hv).2)
    omega
  have hle : ∑ v ∈ K, M.degree v ≤ K.card := by
    calc ∑ v ∈ K, M.degree v ≤ ∑ _v ∈ K, 1 := Finset.sum_le_sum (fun v _ => hMdeg v)
      _ = K.card := by simp
  have heq : M.edgeFinset.card = M.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, M.coe_edgeFinset]
  omega

private lemma card_image_val_eq_ncard {α : Type*} [Fintype α] {p : α → Prop} (s : Set {x : α // p x}) :
    (s.toFinset.image Subtype.val).card = s.ncard := by
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']

private lemma walk_lift_subset {N : ℕ} {G : SimpleGraph (Fin N)} {S S' : Finset (Fin N)}
    (hsub : S ⊆ S') :
    let Γ := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe
    let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
    ∀ (a b : ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).verts),
      Γ'.Walk a b →
      Γ.Reachable ⟨a.1, by have h := a.2; simp at h ⊢; exact fun hS => h (hsub hS)⟩
                  ⟨b.1, by have h := b.2; simp at h ⊢; exact fun hS => h (hsub hS)⟩ := by
  intro Γ Γ' a b w
  induction w with
  | nil => exact Reachable.refl _
  | @cons u y _ huy _ ih =>
    exact Reachable.trans (Adj.reachable ⟨by have h := u.2; simp at h ⊢; exact fun hS => h (hsub hS),
      by have h := y.2; simp at h ⊢; exact fun hS => h (hsub hS), huy.2.2⟩) ih

private lemma walk_lift_comp {N : ℕ} {G : SimpleGraph (Fin N)} {S S' : Finset (Fin N)}
    (c' : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe.ConnectedComponent)
    (hnotS' : ∀ y : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts,
      ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe.connectedComponentMk y = c' → y.1 ∉ S') :
    let Γ := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe
    let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
    ∀ (a b : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts) (w : Γ.Walk a b)
      (ha : Γ.connectedComponentMk a = c'),
      Γ'.Reachable ⟨a.1, by simp [hnotS' a ha]⟩
                   ⟨b.1, by simp [hnotS' b ((ConnectedComponent.eq.mpr ⟨w⟩).symm.trans ha)]⟩ := by
  intro Γ Γ' a b w
  induction w with
  | nil => intro ha; exact Reachable.refl _
  | @cons u y _ huy w' ih =>
    intro hu
    have hy : Γ.connectedComponentMk y = c' := (ConnectedComponent.eq.mpr huy.reachable.symm).trans hu
    exact Reachable.trans (Adj.reachable ⟨by simp [hnotS' u hu], by simp [hnotS' y hy], huy.2.2⟩) (ih hy)

private lemma walk_in_K_closed {N : ℕ} {G : SimpleGraph (Fin N)} {S A₀ : Finset (Fin N)}
    {K : Finset (Fin N)} (hK_closed : ∀ u ∈ K, ∀ w : Fin N, G.Adj u w → w ∉ K → w ∈ S) :
    let S' := S ∪ (A₀ ∩ K)
    let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
    ∀ (a b : ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).verts),
      Γ'.Walk a b → a.1 ∈ K → b.1 ∈ K := by
  intro S' Γ' a b w
  induction w with
  | nil => intro ha; exact ha
  | @cons u y _ huy _ ih =>
    intro huK
    have hyK : y.1 ∈ K := by
      by_contra hy_notK
      have hyS := hK_closed u.1 huK y.1 huy.2.2 hy_notK
      have hy_not := y.2; simp [S'] at hy_not; exact hy_not.1 hyS
    exact ih hyK

private lemma walk_lift_G_to_GK {N : ℕ} {G : SimpleGraph (Fin N)} {S A₀ : Finset (Fin N)}
    {K : Finset (Fin N)} (hK_closed : ∀ u ∈ K, ∀ w : Fin N, G.Adj u w → w ∉ K → w ∈ S) :
    let S' := S ∪ (A₀ ∩ K)
    let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
    let ΓK := ((⊤ : (inducedOn G K).Subgraph).deleteVerts (A₀ : Set (Fin N))).coe
    ∀ (a b : ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).verts) (w : Γ'.Walk a b) (ha : a.1 ∈ K),
      let hb : b.1 ∈ K := walk_in_K_closed hK_closed a b w ha
      ΓK.Reachable ⟨a.1, by have h := a.2; simp [S'] at h ⊢; exact fun hA0 => h.2 hA0 ha⟩
                   ⟨b.1, by have h := b.2; simp [S'] at h ⊢; exact fun hA0 => h.2 hA0 hb⟩ := by
  intro S' Γ' ΓK a b w
  induction w with
  | nil => intro ha; exact Reachable.refl _
  | @cons u y _ huy w' ih =>
    intro huK
    have hyK : y.1 ∈ K := by
      by_contra hy_notK
      have hyS := hK_closed u.1 huK y.1 huy.2.2 hy_notK
      have hy_not := y.2; simp [S'] at hy_not; exact hy_not.1 hyS
    exact Reachable.trans
      (Adj.reachable ⟨by have h := u.2; simp [S'] at h ⊢; exact fun hA0 => h.2 hA0 huK,
                      by have h := y.2; simp [S'] at h ⊢; exact fun hA0 => h.2 hA0 hyK,
                      ⟨huK, hyK, huy.2.2⟩⟩) (ih hyK)

private lemma walk_in_GK_mem_K {N : ℕ} {G : SimpleGraph (Fin N)} {A₀ K : Finset (Fin N)} :
    let ΓK := ((⊤ : (inducedOn G K).Subgraph).deleteVerts (A₀ : Set (Fin N))).coe
    ∀ (a b : ((⊤ : (inducedOn G K).Subgraph).deleteVerts (A₀ : Set (Fin N))).verts),
      ΓK.Walk a b → a.1 ∈ K → b.1 ∈ K := by
  intro ΓK a b w
  induction w with
  | nil => intro ha; exact ha
  | @cons _ _ _ huy _ ih => intro _; exact ih huy.2.2.2.1

private lemma walk_lift_GK_to_G {N : ℕ} {G : SimpleGraph (Fin N)} {S A₀ K : Finset (Fin N)}
    (hK_disjS : Disjoint K S) :
    let S' := S ∪ (A₀ ∩ K)
    let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
    let ΓK := ((⊤ : (inducedOn G K).Subgraph).deleteVerts (A₀ : Set (Fin N))).coe
    ∀ (a b : ((⊤ : (inducedOn G K).Subgraph).deleteVerts (A₀ : Set (Fin N))).verts)
      (w : ΓK.Walk a b) (ha : a.1 ∈ K),
      let hb : b.1 ∈ K := walk_in_GK_mem_K a b w ha
      Γ'.Reachable ⟨a.1, by have h := a.2; simp [S'] at h ⊢; exact ⟨fun hS => Finset.disjoint_left.mp hK_disjS ha hS, fun hA0 _ => h hA0⟩⟩
                   ⟨b.1, by have h := b.2; simp [S'] at h ⊢; exact ⟨fun hS => Finset.disjoint_left.mp hK_disjS hb hS, fun hA0 _ => h hA0⟩⟩ := by
  intro S' Γ' ΓK a b w
  induction w with
  | nil => intro ha; exact Reachable.refl _
  | @cons u y _ huy w' ih =>
    intro huK
    have hyK : y.1 ∈ K := huy.2.2.2.1
    exact Reachable.trans
      (Adj.reachable ⟨by have h := u.2; simp [S'] at h ⊢; exact ⟨fun hS => Finset.disjoint_left.mp hK_disjS huK hS, fun hA0 _ => h hA0⟩,
                      by have h := y.2; simp [S'] at h ⊢; exact ⟨fun hS => Finset.disjoint_left.mp hK_disjS hyK hS, fun hA0 _ => h hA0⟩,
                      huy.2.2.2.2⟩) (ih hyK)

private lemma vdOddComps_maximizer_matchingNum {N D : ℕ} {G : SimpleGraph (Fin N)}
    (S : Finset (Fin N))
    (hmax : ∀ S' : Finset (Fin N), (vdOddComps G D S').card + N - S'.card ≤
      (vdOddComps G D S).card + N - S.card)
    {K : Finset (Fin N)} (hK : K ∈ vdOddComps G D S) :
    matchingNum (inducedOn G K) = (K.card - 1) / 2 := by
  have hK_mem_img := (Finset.mem_filter.mp hK).1
  have hK_deg := (Finset.mem_filter.mp hK).2
  let Γ := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe
  rcases Finset.mem_image.mp hK_mem_img with ⟨cK, hcK, hK_eq⟩
  have hcK_mem : cK ∈ Γ.oddComponents := Set.mem_toFinset.mp hcK
  have hcK_odd : Odd cK.supp.ncard := hcK_mem
  have hK_card : K.card = cK.supp.ncard := by
    rw [← hK_eq, Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  have hK_odd : Odd K.card := hK_card.symm ▸ hcK_odd
  have hle_half : matchingNum (inducedOn G K) ≤ (K.card - 1) / 2 := by
    have := matchingNum_inducedOn_le_half G K; rcases hK_odd with ⟨w, hw⟩; omega
  apply le_antisymm hle_half
  by_contra hlt; push Not at hlt
  have hK_disjS : Disjoint K S := by
    rw [← hK_eq, Finset.disjoint_left]; intro u hu huS
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    have hxV := x.2; simp at hxV; exact hxV huS
  have hK_closed : ∀ u ∈ K, ∀ w : Fin N, G.Adj u w → w ∉ K → w ∈ S := by
    intro u hu w huw hw_notK; by_contra hw_notS
    rw [← hK_eq] at hu hw_notK
    rcases Finset.mem_image.mp hu with ⟨xu, hxu, rfl⟩
    let xw : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts := ⟨w, by simp [hw_notS]⟩
    have hadj : Γ.Adj xu xw := ⟨xu.2, xw.2, huw⟩
    have hxw : xw ∈ cK.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.eq.mpr hadj.reachable.symm).trans
        ((ConnectedComponent.mem_supp_iff cK xu).mp (Set.mem_toFinset.mp hxu))
    exact hw_notK (Finset.mem_image.mpr ⟨xw, Set.mem_toFinset.mpr hxw, rfl⟩)
  set GK := inducedOn G K
  obtain ⟨A₀, hA₀⟩ := exists_tutte_berge_barrier GK
  set A := A₀ ∩ K
  let ΓK := ((⊤ : GK.Subgraph).deleteVerts (A₀ : Set (Fin N))).coe
  let oddK := ΓK.oddComponents.toFinset.filter (fun c => ∃ x ∈ c.supp, x.1 ∈ K)
  let oddOut := ΓK.oddComponents.toFinset.filter (fun c => ∀ x ∈ c.supp, x.1 ∉ K)
  have hpart : oddK.card + oddOut.card = oddCompCount GK A₀ := by
    have hdisj : Disjoint oddK oddOut := Finset.disjoint_left.mpr (fun c h1 h2 => by
      obtain ⟨x, hx, hxK⟩ := (Finset.mem_filter.mp h1).2
      exact (Finset.mem_filter.mp h2).2 x hx hxK)
    have hun : oddK ∪ oddOut = ΓK.oddComponents.toFinset := by
      ext c; simp only [oddK, oddOut, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      · intro hc
        by_cases hex : ∃ x ∈ c.supp, x.1 ∈ K
        · exact Or.inl ⟨hc, hex⟩
        · push Not at hex; exact Or.inr ⟨hc, hex⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun]
    unfold oddCompCount; rw [Set.ncard_eq_toFinset_card']
  have hoddOut_le : oddOut.card ≤ (Finset.univ \ (K ∪ A₀)).card := by
    have hex_rep : ∀ c : {c // c ∈ oddOut}, ∃ x, x ∈ c.1.supp := fun c => by
      obtain ⟨x, hx⟩ := c.1.exists_rep; exact ⟨x, (ConnectedComponent.mem_supp_iff c.1 x).mpr hx⟩
    choose frep hfrep using hex_rep
    let g : {c // c ∈ oddOut} → Fin N := fun c => (frep c).1
    have hginj : Function.Injective g := fun c₁ c₂ hEq => by
      have hxEq : frep c₁ = frep c₂ := Subtype.ext hEq
      have h1 := (ConnectedComponent.mem_supp_iff c₁.1 (frep c₁)).mp (hfrep c₁)
      have h2 := (ConnectedComponent.mem_supp_iff c₂.1 (frep c₂)).mp (hfrep c₂)
      exact Subtype.ext (h1.symm.trans (hxEq ▸ h2))
    calc oddOut.card = Fintype.card {c // c ∈ oddOut} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ (Finset.univ \ (K ∪ A₀)).card := Finset.card_le_card (fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨c, _, rfl⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hKU => ?_⟩
          rcases Finset.mem_union.mp hKU with h1 | h2
          · exact (Finset.mem_filter.mp c.2).2 (frep c) (hfrep c) h1
          · have hnotA := (frep c).2; simp at hnotA; exact hnotA h2)
  have hKA_card : (Finset.univ \ (K ∪ A₀)).card = N - (K.card + A₀.card - A.card) := by
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (K ∪ A₀))
    have h2 := Finset.card_union_add_card_inter K A₀
    have h3 : (Finset.univ : Finset (Fin N)).card = N := by simp
    have h4 : (K ∩ A₀).card = A.card := by rw [Finset.inter_comm]
    omega
  have hoddK_ge : A.card + 3 ≤ oddK.card := by
    have hA_le_K : A.card ≤ K.card := Finset.card_le_card Finset.inter_subset_right
    have hA_le_A0 : A.card ≤ A₀.card := Finset.card_le_card Finset.inter_subset_left
    have hKA_le_N : K.card + A₀.card - A.card ≤ N := by
      have h2 := Finset.card_union_add_card_inter K A₀
      have hle : (K ∪ A₀).card ≤ N := by simpa using Finset.card_le_univ (K ∪ A₀)
      have h4 : (K ∩ A₀).card = A.card := by rw [Finset.inter_comm]
      omega
    rcases hK_odd with ⟨w, hw⟩; omega
  let S' := S ∪ A
  have hS'_card : S'.card = S.card + A.card :=
    Finset.card_union_of_disjoint (Disjoint.mono_right Finset.inter_subset_right hK_disjS.symm)
  let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
  have hsurv_old : (vdOddComps G D S).erase K ⊆ vdOddComps G D S' := by
    intro K' hK'
    have hne : K' ≠ K := (Finset.mem_erase.mp hK').1
    have hK'S := (Finset.mem_erase.mp hK').2
    have hK'deg := (Finset.mem_filter.mp hK'S).2
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hK'S).1 with ⟨c', hc', hK'_eq⟩
    have hdisjKK' : Disjoint K K' := by
      rw [← hK_eq, ← hK'_eq, Finset.disjoint_left]; intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨x1, hx1, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨x2, hx2, hEq⟩
      have hcEq : cK = c' :=
        ((ConnectedComponent.mem_supp_iff cK x1).mp (Set.mem_toFinset.mp hx1)).symm.trans
          ((Subtype.ext hEq.symm : x1 = x2) ▸ (ConnectedComponent.mem_supp_iff c' x2).mp (Set.mem_toFinset.mp hx2))
      exact hne (by rw [← hK_eq, ← hK'_eq, hcEq])
    have hnotS' : ∀ y : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts,
        Γ.connectedComponentMk y = c' → y.1 ∉ S' := fun y hy hyS' => by
      rcases Finset.mem_union.mp hyS' with h1 | h2
      · have := y.2; simp at this; exact this h1
      · have hyK' : y.1 ∈ K' := by rw [← hK'_eq]; exact Finset.mem_image.mpr ⟨y, Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff c' y).mpr hy), rfl⟩
        exact Finset.disjoint_left.mp hdisjKK' (Finset.mem_inter.mp h2).2 hyK'
    obtain ⟨x0, hx0⟩ := c'.exists_rep
    let x0' : ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).verts := ⟨x0.1, by simp [hnotS' x0 hx0]⟩
    let c'' := Γ'.connectedComponentMk x0'
    have hsupp_eq : c''.supp.toFinset.image Subtype.val = K' := by
      ext v; simp only [Finset.mem_image, Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
      constructor
      · rintro ⟨xv, hxv, rfl⟩
        rcases ConnectedComponent.eq.mp hxv.symm with ⟨w⟩
        have hreach0 := walk_lift_subset Finset.subset_union_left x0' xv w
        rw [← hK'_eq]
        exact Finset.mem_image.mpr ⟨⟨xv.1, by have h := xv.2; simp [S'] at h ⊢; exact h.1⟩,
          Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff c' _).mpr ((ConnectedComponent.eq.mpr hreach0.symm).trans hx0)), rfl⟩
      · intro hvK'; rw [← hK'_eq] at hvK'
        rcases Finset.mem_image.mp hvK' with ⟨xv, hxv, rfl⟩
        have hxv_eq : Γ.connectedComponentMk xv = c' := (ConnectedComponent.mem_supp_iff c' xv).mp (Set.mem_toFinset.mp hxv)
        rcases ConnectedComponent.eq.mp (hx0.trans hxv_eq.symm) with ⟨w⟩
        have hreach' := walk_lift_comp c' hnotS' x0 xv w hx0
        exact ⟨⟨xv.1, by simp [hnotS' xv hxv_eq]⟩, ConnectedComponent.eq.mpr hreach'.symm, rfl⟩
    have hc''_odd : Odd c''.supp.ncard := by
      have h1 : (c''.supp.toFinset.image Subtype.val).card = c''.supp.ncard := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
      have h2 : K'.card = c'.supp.ncard := by
        rw [← hK'_eq, Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
      have hc'_mem : c' ∈ Γ.oddComponents := Set.mem_toFinset.mp hc'
      have hc'_odd : Odd c'.supp.ncard := hc'_mem
      rw [hsupp_eq, h2] at h1; rw [← h1]; exact hc'_odd
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c'', Set.mem_toFinset.mpr hc''_odd, hsupp_eq⟩, hK'deg⟩
  let newComps : Finset (Finset (Fin N)) := oddK.image (fun c => c.supp.toFinset.image Subtype.val)
  have hnew_card : newComps.card = oddK.card := by
    refine Finset.card_image_of_injOn (fun c₁ hc₁ c₂ hc₂ hEq => ?_)
    obtain ⟨x₁, hx₁, _⟩ := (Finset.mem_filter.mp hc₁).2
    have hmem2 : x₁.1 ∈ c₂.supp.toFinset.image Subtype.val :=
      hEq ▸ Finset.mem_image.mpr ⟨x₁, Set.mem_toFinset.mpr hx₁, rfl⟩
    rcases Finset.mem_image.mp hmem2 with ⟨x₂, hx₂, hxEq⟩
    exact ((ConnectedComponent.mem_supp_iff c₁ x₁).mp hx₁).symm.trans
      ((Subtype.ext hxEq.symm : x₁ = x₂) ▸ (ConnectedComponent.mem_supp_iff c₂ x₂).mp (Set.mem_toFinset.mp hx₂))
  have hnew_sub : newComps ⊆ vdOddComps G D S' := by
    intro C hC; rcases Finset.mem_image.mp hC with ⟨c, hc, rfl⟩
    have hc_mem : c ∈ ΓK.oddComponents := Set.mem_toFinset.mp (Finset.mem_filter.mp hc).1
    have hc_odd : Odd c.supp.ncard := hc_mem
    obtain ⟨x0, hx0, hx0K⟩ := (Finset.mem_filter.mp hc).2
    have hC_subK : ∀ x ∈ c.supp, x.1 ∈ K := fun x hx => by
      rcases ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff c x0).mp hx0).trans
        ((ConnectedComponent.mem_supp_iff c x).mp hx).symm) with ⟨w⟩
      exact walk_in_GK_mem_K x0 x w hx0K
    have hx0_notS' : x0.1 ∉ S' := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp hK_disjS hx0K h1
      · have hnotA0 := x0.2; simp at hnotA0; exact hnotA0 (Finset.mem_inter.mp h2).1
    let x0' : ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).verts := ⟨x0.1, by simp [hx0_notS']⟩
    let c' := Γ'.connectedComponentMk x0'
    have hsupp_eq : c'.supp.toFinset.image Subtype.val = c.supp.toFinset.image Subtype.val := by
      ext v; simp only [Finset.mem_image, Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
      constructor
      · rintro ⟨xv, hxv, rfl⟩
        rcases ConnectedComponent.eq.mp hxv.symm with ⟨w⟩
        have hvK := walk_in_K_closed hK_closed x0' xv w hx0K
        have hrv := walk_lift_G_to_GK hK_closed x0' xv w hx0K
        refine ⟨⟨xv.1, by have h := xv.2; simp [S', A] at h ⊢; exact fun hA0 => h.2 hA0 hvK⟩, ?_, rfl⟩
        exact (ConnectedComponent.eq.mpr hrv.symm).trans ((ConnectedComponent.mem_supp_iff c x0).mp hx0)
      · rintro ⟨xv, hxv, rfl⟩
        rcases ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff c x0).mp hx0).trans hxv.symm) with ⟨w⟩
        have hvK := walk_in_GK_mem_K x0 xv w hx0K
        have hrv := walk_lift_GK_to_G hK_disjS x0 xv w hx0K
        refine ⟨⟨xv.1, by have h := xv.2; simp [S', A] at h ⊢; exact ⟨fun hS => Finset.disjoint_left.mp hK_disjS hvK hS, fun hA0 _ => h hA0⟩⟩, ?_, rfl⟩
        exact ConnectedComponent.eq.mpr hrv.symm
    have hc'_odd : Odd c'.supp.ncard := by
      have h1 : (c'.supp.toFinset.image Subtype.val).card = c'.supp.ncard := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
      have h2 : (c.supp.toFinset.image Subtype.val).card = c.supp.ncard := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
      rw [hsupp_eq, h2] at h1; rw [← h1]; exact hc_odd
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c', Set.mem_toFinset.mpr hc'_odd, hsupp_eq⟩, fun v hv => ?_⟩
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    exact hK_deg x.1 (hC_subK x (Set.mem_toFinset.mp hx))
  have hdisj_un : Disjoint ((vdOddComps G D S).erase K) newComps := by
    rw [Finset.disjoint_left]; intro C hC1 hC2
    have hne : C ≠ K := (Finset.mem_erase.mp hC1).1
    rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hC1).2).1 with ⟨c1, _, hC1_eq⟩
    rcases Finset.mem_image.mp hC2 with ⟨c2, hc2, hC2_eq⟩
    obtain ⟨x0, hx0, hx0K⟩ := (Finset.mem_filter.mp hc2).2
    have hx0_inC : x0.1 ∈ C := by rw [← hC2_eq]; exact Finset.mem_image.mpr ⟨x0, Set.mem_toFinset.mpr hx0, rfl⟩
    rw [← hC1_eq] at hx0_inC; rcases Finset.mem_image.mp hx0_inC with ⟨x1, hx1, hx1Eq⟩
    rw [← hK_eq] at hx0K; rcases Finset.mem_image.mp hx0K with ⟨xK, hxK, hxKEq⟩
    have hcEq : c1 = cK :=
      ((ConnectedComponent.mem_supp_iff c1 x1).mp (Set.mem_toFinset.mp hx1)).symm.trans
        ((Subtype.ext (hx1Eq.trans hxKEq.symm) : x1 = xK) ▸ (ConnectedComponent.mem_supp_iff cK xK).mp (Set.mem_toFinset.mp hxK))
    exact hne (by rw [← hC1_eq, ← hK_eq, hcEq])
  have hcard_S' : ((vdOddComps G D S).erase K).card + newComps.card ≤ (vdOddComps G D S').card := by
    rw [← Finset.card_union_of_disjoint hdisj_un]
    exact Finset.card_le_card (Finset.union_subset hsurv_old hnew_sub)
  have herase := Finset.card_erase_add_one hK
  have hS'_le_N : S'.card ≤ N := by simpa using Finset.card_le_univ S'
  have hS_le_N : S.card ≤ N := by simpa using Finset.card_le_univ S
  have hmax' := hmax S'
  omega

/-- Extracts matching components, choosing the empty separator whenever it maximizes deficiency. -/
theorem exists_vd_small_comps_nu_no_six {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) (htau_pos : 1 ≤ tauAB G 1 (D - 1)) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧ Ks ≠ [] ∧
      (∀ K ∈ Ks, OddDegDComp G D K) ∧
      (∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2) ∧
      G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard ∧
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      D * tauAB G 1 (D - 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
      ¬ (D = 6 ∧ 2 ≤ tauAB G 1 (D - 1) ∧ Ks.length = 3 ∧
        ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks, bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0) := by
  obtain ⟨S₀, hS₀⟩ := exists_vd_tutte_berge_barrier (by omega) hdeg htau_pos
  obtain ⟨S₁, _, hS₁max⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin N)))
    (fun T => (vdOddComps G D T).card + N - T.card) ⟨S₀, Finset.mem_univ _⟩
  let EmptyMax := ∀ T : Finset (Fin N), (vdOddComps G D T).card + N - T.card ≤
      (vdOddComps G D ∅).card + N
  let S : Finset (Fin N) := if EmptyMax then ∅ else S₁
  have hSmax (T : Finset (Fin N)) (_hT : T ∈ (Finset.univ : Finset (Finset (Fin N)))) :
      (vdOddComps G D T).card + N - T.card ≤ (vdOddComps G D S).card + N - S.card := by
    by_cases hem : EmptyMax
    · simpa [S,hem] using hem T
    · simpa [S,hem] using hS₁max T (Finset.mem_univ _)
  have hS : tauAB G 1 (D - 1) + S.card ≤ (vdOddComps G D S).card := by
    have h1 := hSmax S₀ (Finset.mem_univ _)
    have hle1 : S.card ≤ N := by simpa using Finset.card_le_univ S
    have hle2 : S₀.card ≤ N := by simpa using Finset.card_le_univ S₀
    omega
  let Γ := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe
  let Cs := vdOddComps G D S
  have hK_props : ∀ K ∈ Cs,
      Disjoint K S ∧ Odd K.card ∧ IsConnOn G K ∧ (∀ v ∈ K, G.degree v = D) ∧
      (∀ u ∈ K, ∀ w : Fin N, G.Adj u w → w ∉ K → w ∈ S) := by
    intro K hK
    rcases Finset.mem_filter.mp hK with ⟨himg, hdegK⟩
    rcases Finset.mem_image.mp himg with ⟨c, hc, rfl⟩
    have hc_mem : c ∈ Γ.oddComponents := Set.mem_toFinset.mp hc
    have hc_odd : Odd c.supp.ncard := hc_mem
    have hK_card : (c.supp.toFinset.image Subtype.val).card = c.supp.ncard := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
    have hdisjS : Disjoint (c.supp.toFinset.image Subtype.val) S := by
      rw [Finset.disjoint_left]; intro u hu huS
      rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
      have hxV := x.2; simp at hxV; exact hxV huS
    have hconn : IsConnOn G (c.supp.toFinset.image Subtype.val) := by
      intro A B hAB hdisjAB hAne hBne
      obtain ⟨u, huA⟩ := hAne; obtain ⟨v, hvB⟩ := hBne
      rcases Finset.mem_image.mp (hAB ▸ Finset.mem_union_left B huA) with ⟨xu, hxu, rfl⟩
      rcases Finset.mem_image.mp (hAB ▸ Finset.mem_union_right A hvB) with ⟨xv, hxv, rfl⟩
      rcases ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff c xu).mp (Set.mem_toFinset.mp hxu)).trans
         ((ConnectedComponent.mem_supp_iff c xv).mp (Set.mem_toFinset.mp hxv)).symm) with ⟨w⟩
      have hstep : ∀ {a b : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts},
          Γ.Walk a b → a ∈ c.supp → a.1 ∈ A → b.1 ∈ B → ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
        intro a b w'; induction w' with
        | nil => intro _ ha hb; exact absurd hb (Finset.disjoint_left.mp hdisjAB ha)
        | @cons x y _ hxy _ ih =>
          intro hx hxA hbB
          have hy : y ∈ c.supp := by
            rw [ConnectedComponent.mem_supp_iff] at hx ⊢
            exact (ConnectedComponent.eq.mpr hxy.reachable.symm).trans hx
          rcases Finset.mem_union.mp (hAB ▸ Finset.mem_image.mpr ⟨y, Set.mem_toFinset.mpr hy, rfl⟩) with hyA | hyB
          · exact ih hy hyA hbB
          · exact ⟨x.1, hxA, y.1, hyB, hxy.2.2⟩
      exact hstep w (Set.mem_toFinset.mp hxu) huA hvB
    have hclosed : ∀ u ∈ c.supp.toFinset.image Subtype.val, ∀ w : Fin N,
        G.Adj u w → w ∉ c.supp.toFinset.image Subtype.val → w ∈ S := by
      intro u hu w huw hw_notK; by_contra hw_notS
      rcases Finset.mem_image.mp hu with ⟨xu, hxu, rfl⟩
      let xw : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts := ⟨w, by simp [hw_notS]⟩
      have hadj : Γ.Adj xu xw := ⟨xu.2, xw.2, huw⟩
      have hxw : xw ∈ c.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.eq.mpr hadj.reachable.symm).trans
          ((ConnectedComponent.mem_supp_iff c xu).mp (Set.mem_toFinset.mp hxu))
      exact hw_notK (Finset.mem_image.mpr ⟨xw, Set.mem_toFinset.mpr hxw, rfl⟩)
    exact ⟨hdisjS, hK_card.symm ▸ hc_odd, hconn, hdegK, hclosed⟩
  have hCs_disj : (Cs : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro K₁ hK₁ K₂ hK₂ hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hK₁).1 with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hK₂).1 with ⟨c₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]; intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨x₂, hx₂, hEq⟩
    exact hne (by
      have hc12 : c₁ = c₂ := ((ConnectedComponent.mem_supp_iff c₁ x₁).mp (Set.mem_toFinset.mp hx₁)).symm.trans
        ((Subtype.ext hEq.symm : x₁ = x₂) ▸ (ConnectedComponent.mem_supp_iff c₂ x₂).mp (Set.mem_toFinset.mp hx₂))
      rw [hc12])
  have hbdry_eq_cross : ∀ K ∈ Cs, bdryDef G D K = ∑ v ∈ K, (S.filter (G.Adj v)).card := by
    intro K hK; rcases hK_props K hK with ⟨hdisjS, _, _, hdegK, hclosed⟩
    unfold bdryDef; refine Finset.sum_congr rfl (fun v hv => ?_)
    have hvD := hdegK v hv; rw [← G.card_neighborFinset_eq_degree] at hvD
    have hdisj_nb : Disjoint (K.filter (G.Adj v)) (S.filter (G.Adj v)) :=
      Finset.disjoint_left.mpr (fun w h1 h2 =>
        Finset.disjoint_left.mp hdisjS (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
    have hunion_nb : K.filter (G.Adj v) ∪ S.filter (G.Adj v) = G.neighborFinset v := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
      refine ⟨fun h => h.elim (fun h1 => h1.2) (fun h2 => h2.2), fun hvw => ?_⟩
      by_cases hwK : w ∈ K
      · exact Or.inl ⟨hwK, hvw⟩
      · exact Or.inr ⟨hclosed v hv w hvw hwK, hvw⟩
    have hcard : (K.filter (G.Adj v)).card + (S.filter (G.Adj v)).card = (G.neighborFinset v).card := by
      rw [← Finset.card_union_of_disjoint hdisj_nb, hunion_nb]
    change degIn G K v + (S.filter (G.Adj v)).card = (G.neighborFinset v).card at hcard; omega
  have hbdry_sum_le : ∑ K ∈ Cs, bdryDef G D K ≤ D * S.card := by
    rw [show ∑ K ∈ Cs, bdryDef G D K = ∑ v ∈ Cs.biUnion id, (S.filter (G.Adj v)).card by
      rw [Finset.sum_biUnion hCs_disj]; exact Finset.sum_congr rfl hbdry_eq_cross]
    have hswap : ∑ v ∈ Cs.biUnion id, (S.filter (G.Adj v)).card =
        ∑ u ∈ S, ((Cs.biUnion id).filter (G.Adj u)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by simp only [G.adj_comm v u]))
    rw [hswap]
    calc ∑ u ∈ S, ((Cs.biUnion id).filter (G.Adj u)).card
        ≤ ∑ u ∈ S, G.degree u := Finset.sum_le_sum (fun u _ => by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_le_card (fun v hv => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hv).2))
      _ ≤ ∑ _u ∈ S, D := Finset.sum_le_sum (fun u _ => hdeg u)
      _ = D * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let Csmall := Cs.filter (fun K => bdryDef G D K < D)
  let Cbig := Cs.filter (fun K => ¬ bdryDef G D K < D)
  have hCs_part : Csmall.card + Cbig.card = Cs.card := Finset.card_filter_add_card_filter_not _
  have hsum_part : ∑ K ∈ Csmall, bdryDef G D K + ∑ K ∈ Cbig, bdryDef G D K = ∑ K ∈ Cs, bdryDef G D K :=
    Finset.sum_filter_add_sum_filter_not Cs _ _
  have hbig_ge : D * Cbig.card ≤ ∑ K ∈ Cbig, bdryDef G D K := by
    calc D * Cbig.card = ∑ _K ∈ Cbig, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ Cbig, bdryDef G D K := Finset.sum_le_sum (fun K hK => by have := (Finset.mem_filter.mp hK).2; omega)
  have hsmall_comp : ∀ K ∈ Csmall, OddDegDComp G D K := by
    intro K hK; have hKCs := (Finset.mem_filter.mp hK).1; have hblt := (Finset.mem_filter.mp hK).2
    rcases hK_props K hKCs with ⟨_, ⟨w, hw⟩, hconn, hdegK, _⟩
    have h2 := inducedOn_twice_edges G K
    have hsum_deg : ∑ v ∈ K, degIn G K v + bdryDef G D K = D * K.card := by
      unfold bdryDef; rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ K, (degIn G K v + (D - degIn G K v)) = ∑ _v ∈ K, D :=
            Finset.sum_congr rfl (fun v hv => by
              have hle : degIn G K v ≤ G.degree v := by
                rw [← G.card_neighborFinset_eq_degree]; unfold degIn
                exact Finset.card_le_card (fun w' hw' => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw').2)
              have := hdegK v hv; omega)
        _ = D * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hw, ← h2] at hsum_deg
    have hmul : D * (2 * w + 1) = 2 * (D * w) + D := by ring
    have hb_par : (D - bdryDef G D K) % 2 = 0 := by omega
    have hb_le : bdryDef G D K ≤ D - 2 := by omega
    have hKge := card_ge_D_add_one_of_bdry_le_nu (Finset.card_pos.mp (by omega)) hb_le
    refine ⟨hconn, ⟨w, hw⟩, hKge, fun ⟨t, ht⟩ => by omega, hdegK, hb_le, hb_par⟩
  have hkey : D * tauAB G 1 (D - 1) ≤ ∑ K ∈ Csmall, (D - bdryDef G D K) := by
    have h1 : D * (tauAB G 1 (D - 1) + S.card) ≤ D * (Csmall.card + Cbig.card) :=
      Nat.mul_le_mul_left D (hCs_part.symm ▸ hS)
    have hadd : ∑ K ∈ Csmall, (D - bdryDef G D K) + ∑ K ∈ Csmall, bdryDef G D K = D * Csmall.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ K ∈ Csmall, ((D - bdryDef G D K) + bdryDef G D K) = ∑ _K ∈ Csmall, D :=
            Finset.sum_congr rfl (fun K hK => by have := (Finset.mem_filter.mp hK).2; omega)
        _ = D * Csmall.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hmul1 : D * (tauAB G 1 (D - 1) + S.card) = D * tauAB G 1 (D - 1) + D * S.card := Nat.mul_add ..
    have hmul2 : D * (Csmall.card + Cbig.card) = D * Csmall.card + D * Cbig.card := Nat.mul_add ..
    omega
  let Ks : List (Finset (Fin N)) := Csmall.toList
  have hnd : Ks.Nodup := Finset.nodup_toList Csmall
  have hmem_Ks : ∀ K, K ∈ Ks ↔ K ∈ Csmall := fun K => Finset.mem_toList
  have hdisj : Ks.Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    have hne : Ks[i] ≠ Ks[j] := fun hEq => by
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin : (⟨i, hi⟩ : Fin Ks.length) = ⟨j, hj⟩ := hinj hEq
      exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
    exact hCs_disj (Finset.mem_filter.mp ((hmem_Ks _).mp (List.getElem_mem hi))).1
      (Finset.mem_filter.mp ((hmem_Ks _).mp (List.getElem_mem hj))).1 hne
  have hcomp_Ks : ∀ K ∈ Ks, OddDegDComp G D K := fun K hK => hsmall_comp K ((hmem_Ks K).mp hK)
  have hnu_Ks : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2 := fun K hK =>
    vdOddComps_maximizer_matchingNum S (fun S' => hSmax S' (Finset.mem_univ _))
      (Finset.mem_filter.mp ((hmem_Ks K).mp hK)).1
  have he_const_twice : 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum =
      ∑ K ∈ Csmall, (D - bdryDef G D K) := by
    have htoF : Ks.toFinset = Csmall := by ext K; simp [hmem_Ks]
    rw [show (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum = ∑ K ∈ Csmall, (D - bdryDef G D K) / 2 by
      rw [← htoF, List.sum_toFinset _ hnd], Finset.mul_sum]
    exact Finset.sum_congr rfl (fun K hK => by have := (hsmall_comp K hK).hb_par; omega)
  have hkey_Ks : D * tauAB G 1 (D - 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by omega
  have hKne : Ks ≠ [] := fun hemp => by rw [hemp] at hkey_Ks; simp at hkey_Ks; omega
  have he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard := by
    have h1 := delIntEdgesList_edges_sum G Ks hdisj
    have hsum_eq : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, OddDegDComp G D K) →
        (L.map (fun K => (inducedOn G K).edgeSet.ncard)).sum =
          D * (L.map (fun K => (K.card - 1) / 2)).sum +
          (L.map (fun K => (D - bdryDef G D K) / 2)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K L' ih =>
        intro hL; simp only [List.map_cons, List.sum_cons]
        have hK := oddDegDComp_edges (hL K (List.mem_cons_self ..))
        have hih := ih (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        have hmul : D * ((K.card - 1) / 2 + (L'.map (fun C => (C.card - 1) / 2)).sum) =
            D * ((K.card - 1) / 2) + D * (L'.map (fun C => (C.card - 1) / 2)).sum := Nat.mul_add ..
        omega
    rw [hsum_eq Ks hcomp_Ks] at h1; exact h1
  refine ⟨Ks, hnd, hdisj, hKne, hcomp_Ks, hnu_Ks, he_del,
    fun K hK v hv => delIntEdgesList_deg_le_bdry Ks hK (hcomp_Ks K hK).hdeg_G hv, hkey_Ks, ?_⟩

  rintro ⟨rfl, htau, hlen, C, hC, A, hA, B, hB, hC4, hA2, hB0⟩
  have hCA : C ≠ A := by rintro rfl; omega
  have hAB : A ≠ B := by rintro rfl; omega
  have hCB : C ≠ B := by rintro rfl; omega
  have hthree : Csmall.card = 3 := by simpa [Ks] using hlen
  have hsub : {C,A,B} ⊆ Csmall := by
    intro K hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact (hmem_Ks _).mp hC
    · exact (hmem_Ks _).mp hA
    · exact (hmem_Ks _).mp hB
  have heq : {C,A,B} = Csmall := Finset.eq_of_subset_of_card_le hsub (by
    simp [hthree, hCA, hAB, hCB])
  have hsix : ∑ K ∈ Csmall, bdryDef G 6 K = 6 := by
    rw [← heq]
    simp [hCA,hAB,hCB,hC4,hA2,hB0]
  have hem : EmptyMax := vd_empty_maximizes_six_profile hdeg S (fun T => hSmax T (Finset.mem_univ _))
    (by omega) hthree hsix ⟨B, (Finset.mem_filter.mp ((hmem_Ks _).mp hB)).1, hB0⟩
  have hse : S = ∅ := by simp [S,hem]
  have hc := hbdry_eq_cross C (Finset.mem_filter.mp ((hmem_Ks _).mp hC)).1
  simp only [hse,Finset.filter_empty,Finset.card_empty,Finset.sum_const_zero] at hc
  omega

/-- **Upgraded `V_D`-Tutte–Berge Extraction with Exact Matching Number (`exists_vd_small_comps_nu`)**:
Same conclusion as `exists_vd_small_comps`, PLUS `∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2`! -/
theorem exists_vd_small_comps_nu {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) (htau_pos : 1 ≤ tauAB G 1 (D - 1)) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧ Ks ≠ [] ∧
      (∀ K ∈ Ks, OddDegDComp G D K) ∧
      (∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2) ∧
      G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard ∧
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      D * tauAB G 1 (D - 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
  obtain ⟨Ks, hn, hd, hne, hc, hm, he, hde, hcredit, _⟩ :=
    exists_vd_small_comps_nu_no_six hD hdeg htau_pos
  exact ⟨Ks, hn, hd, hne, hc, hm, he, hde, hcredit⟩

private lemma selective_drop_arith {D W ec ek : ℕ} (hD : 3 ≤ D) (hW : 2 ≤ W)
    (h1 : D * W ≤ 2 * ec) (h2 : 2 * ek ≤ D) (h3 : D = 3 → ek ≤ 1) (hek_le : ek ≤ ec) :
    W ≤ ec - ek := by
  by_cases hD3 : D = 3
  · subst hD3; have := h3 rfl; omega
  · have hD4 : 4 ≤ D := by omega
    have hmul : 4 * (W - 1) ≤ D * (W - 1) := Nat.mul_le_mul_right (W - 1) hD4
    have hdist : D * (W - 1) + D = D * W := by
      have : (W - 1) + 1 = W := by omega
      conv_rhs => rw [← this, Nat.mul_add, mul_one]
    omega

/-- **Selective Component Dropping Lemma**:
For `3 ≤ D` and `2 ≤ W_top`, dropping ANY single `K* ∈ Ks` preserves `W_top ≤ e_const (Ks.erase K*)`! -/
theorem selective_drop_Kstar {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {W_top : ℕ} (hW : 2 ≤ W_top)
    (he_tau : D * W_top ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) :
    W_top ≤ ((Ks.erase K_star).map (fun K => (D - bdryDef G D K) / 2)).sum := by
  have hsum : (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum =
      (D - bdryDef G D K_star) / 2 + ((Ks.erase K_star).map (fun K => (D - bdryDef G D K) / 2)).sum := by
    have htf1 := List.sum_toFinset (fun K => (D - bdryDef G D K) / 2) hnd
    have htf2 := List.sum_toFinset (fun K => (D - bdryDef G D K) / 2) (hnd.erase K_star)
    have htoF : (Ks.erase K_star).toFinset = Ks.toFinset.erase K_star := by
      ext K; simp [hnd.mem_erase_iff]
    rw [htoF] at htf2
    have hadd := Finset.add_sum_erase Ks.toFinset (fun K => (D - bdryDef G D K) / 2) (List.mem_toFinset.mpr hK)
    omega
  have hKcomp := hcomp K_star hK
  have h2 : 2 * ((D - bdryDef G D K_star) / 2) ≤ D := by omega
  have h3 : D = 3 → (D - bdryDef G D K_star) / 2 ≤ 1 := fun hD3 => by
    subst hD3; have := hKcomp.hb_par; have := hKcomp.hb_le; omega
  have hres := selective_drop_arith hD hW he_tau h2 h3 (by omega)
  omega

end Erdos561
