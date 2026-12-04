module

public import Erdos561.Engine.VDTutteBergeCore
import all Erdos561.Engine.VDTutteBergeCore

public section
open Finset SimpleGraph
open scoped Classical

namespace Erdos561

/-- An odd closed collection of full-degree vertices contributes an original odd component. -/
theorem vd_component_inside_odd_closed {N D : ℕ} {G : SimpleGraph (Fin N)}
    (U : Finset (Fin N)) (hodd : Odd U.card) (hdeg : ∀ v ∈ U, G.degree v = D)
    (hclosed : ∀ u ∈ U, ∀ v, G.Adj u v → v ∈ U) :
    ∃ K ∈ vdOddComps G D ∅, K ⊆ U ∧ K.Nonempty := by
  let H := (⊤ : G.Subgraph).deleteVerts ((∅ : Finset (Fin N)) : Set (Fin N))
  let lift (u : Fin N) : H.verts := ⟨u, by simp [H]⟩
  let Cs := U.image (fun u => H.coe.connectedComponentMk (lift u))
  let supp (c : H.coe.ConnectedComponent) := c.supp.toFinset.image Subtype.val
  have hsubset (c) (hc : c ∈ Cs) : supp c ⊆ U := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have heq := (ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp hw)
    obtain ⟨p⟩ := ConnectedComponent.eq.mp heq.symm
    have hwk {a b : H.verts} (q : H.coe.Walk a b) : a.val ∈ U → b.val ∈ U := by
      induction q with
      | nil => exact id
      | cons e _ ih => exact fun ha => ih (hclosed _ ha _ (H.adj_sub e))
    exact hwk p hu
  have hpart : Cs.biUnion supp = U := by
    apply Finset.Subset.antisymm (Finset.biUnion_subset.mpr hsubset)
    intro u hu
    refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hu, ?_⟩
    exact Finset.mem_image.mpr ⟨lift u, Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr rfl), rfl⟩
  have hd : (Cs : Set H.coe.ConnectedComponent).PairwiseDisjoint supp := by
    intro c _ e _ hne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hw
    have hab' : b = a := Subtype.ext hab
    subst b
    exact hne (((ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp ha)).symm.trans
      ((ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp hb)))
  have hcard (c) : (supp c).card = c.supp.ncard := by
    change (c.supp.toFinset.image Subtype.val).card = _
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  have hex : ∃ c ∈ Cs, Odd (supp c).card := by
    by_contra! he
    have hsum : Even (∑ c ∈ Cs, (supp c).card) := Finset.even_sum _ (fun c hc => Nat.not_odd_iff_even.mp (he c hc))
    rw [← Finset.card_biUnion hd, hpart] at hsum
    exact (Nat.not_even_iff_odd.mpr hodd) hsum
  obtain ⟨c, hc, hodd'⟩ := hex
  refine ⟨supp c, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c, Set.mem_toFinset.mpr ?_, rfl⟩,
    fun v hv => hdeg v (hsubset _ hc hv)⟩, hsubset _ hc, Finset.card_pos.mp (by obtain ⟨z,hz⟩ := hodd'; omega)⟩
  change Odd c.supp.ncard
  rwa [← hcard c]

/-- Counting all barrier edges sharply forces each separator vertex to attain its degree cap in U. -/
theorem separator_closed_of_saturation {N D : ℕ} {G : SimpleGraph (Fin N)} {S U : Finset (Fin N)}
    (hdeg : ∀ v, G.degree v ≤ D)
    (hsum : D * S.card ≤ ∑ u ∈ S, (U.filter (G.Adj u)).card) :
    ∀ u ∈ S, G.degree u = D ∧ ∀ v, G.Adj u v → v ∈ U := by
  have hsub (u) : U.filter (G.Adj u) ⊆ G.neighborFinset u :=
    fun v hv => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hv).2
  have hle (u) : (U.filter (G.Adj u)).card ≤ D :=
    (Finset.card_le_card (hsub u)).trans ((G.card_neighborFinset_eq_degree u) ▸ hdeg u)
  have heq : ∑ u ∈ S, (U.filter (G.Adj u)).card = ∑ _u ∈ S, D := by
    apply le_antisymm (Finset.sum_le_sum fun u _ => hle u)
    simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hsum
  intro u hu
  have he := (Finset.sum_eq_sum_iff_of_le (fun a (_ : a ∈ S) => hle a)).mp heq u hu
  have hsize := Finset.card_le_card (hsub u)
  rw [G.card_neighborFinset_eq_degree] at hsize
  have hd : G.degree u = D := by have := hdeg u; omega
  refine ⟨hd, fun v hv => ?_⟩
  have hh := Finset.eq_of_subset_of_card_le (hsub u) (by rw [G.card_neighborFinset_eq_degree, hd, he])
  exact (Finset.mem_filter.mp (hh ▸ (mem_neighborFinset ..).mpr hv)).1

lemma vdOddComps_properties {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N)) :
    ∀ K ∈ vdOddComps G D S,
      Disjoint K S ∧ Odd K.card ∧ IsConnOn G K ∧ (∀ v ∈ K, G.degree v = D) ∧
      (∀ u ∈ K, ∀ w : Fin N, G.Adj u w → w ∉ K → w ∈ S) := by
  let Γ := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe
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

lemma vdOddComps_pairwiseDisjoint {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N)) :
    (vdOddComps G D S : Set (Finset (Fin N))).PairwiseDisjoint id := by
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

lemma vdOddComps_bdry_eq {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N)) :
    ∀ K ∈ vdOddComps G D S, bdryDef G D K = ∑ v ∈ K, (S.filter (G.Adj v)).card := by
  intro K hK; rcases vdOddComps_properties G D S K hK with ⟨hdisjS, _, _, hdegK, hclosed⟩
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

/-- Count the same boundary edges from the separator side. -/
lemma vdOddComps_sum_bdry_eq {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N)) :
    ∑ K ∈ vdOddComps G D S, bdryDef G D K =
      ∑ u ∈ S, (((vdOddComps G D S).biUnion id).filter (G.Adj u)).card := by
  let Cs := vdOddComps G D S
  rw [show ∑ K ∈ Cs, bdryDef G D K = ∑ v ∈ Cs.biUnion id, (S.filter (G.Adj v)).card by
    rw [Finset.sum_biUnion (vdOddComps_pairwiseDisjoint G D S)]
    exact Finset.sum_congr rfl (vdOddComps_bdry_eq G D S)]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by simp only [G.adj_comm v u]))

lemma vdOddComps_sum_bdry_le {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N))
    (hdeg : ∀ v, G.degree v ≤ D) : ∑ K ∈ vdOddComps G D S, bdryDef G D K ≤ D * S.card := by
  let Cs := vdOddComps G D S
  rw [vdOddComps_sum_bdry_eq]
  calc ∑ u ∈ S, ((Cs.biUnion id).filter (G.Adj u)).card
      ≤ ∑ u ∈ S, G.degree u := Finset.sum_le_sum (fun u _ => by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun v hv => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hv).2))
    _ ≤ ∑ _u ∈ S, D := Finset.sum_le_sum (fun u _ => hdeg u)
    _ = D * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- If a maximal degree-six barrier has the tight three-component boundary profile,
the empty separator attains the same maximum. -/
theorem vd_empty_maximizes_six_profile {N : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v, G.degree v ≤ 6) (S : Finset (Fin N))
    (hmax : ∀ T : Finset (Fin N), (vdOddComps G 6 T).card + N - T.card ≤
        (vdOddComps G 6 S).card + N - S.card)
    (hgap : 2 + S.card ≤ (vdOddComps G 6 S).card)
    (hthree : ((vdOddComps G 6 S).filter (fun K => bdryDef G 6 K < 6)).card = 3)
    (hsix : ∑ K ∈ (vdOddComps G 6 S).filter (fun K => bdryDef G 6 K < 6), bdryDef G 6 K = 6)
    (hzero : ∃ K ∈ vdOddComps G 6 S, bdryDef G 6 K = 0) :
    ∀ T : Finset (Fin N), (vdOddComps G 6 T).card + N - T.card ≤
      (vdOddComps G 6 ∅).card + N := by
  let Cs := vdOddComps G 6 S
  have hK_props := vdOddComps_properties G 6 S
  have hCs_disj := vdOddComps_pairwiseDisjoint G 6 S
  have hbdry_eq_cross := vdOddComps_bdry_eq G 6 S
  have hbdry_sum_le : ∑ K ∈ Cs, bdryDef G 6 K ≤ 6 * S.card :=
    vdOddComps_sum_bdry_le G 6 S hdeg
  let Csmall := Cs.filter (fun K => bdryDef G 6 K < 6)
  let Cbig := Cs.filter (fun K => ¬ bdryDef G 6 K < 6)
  have hCs_part : Csmall.card + Cbig.card = Cs.card := Finset.card_filter_add_card_filter_not _
  have hsum_part : ∑ K ∈ Csmall, bdryDef G 6 K + ∑ K ∈ Cbig, bdryDef G 6 K = ∑ K ∈ Cs, bdryDef G 6 K :=
    Finset.sum_filter_add_sum_filter_not Cs _ _
  have hbig_ge : 6 * Cbig.card ≤ ∑ K ∈ Cbig, bdryDef G 6 K := by
    calc 6 * Cbig.card = ∑ _K ∈ Cbig, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ Cbig, bdryDef G 6 K := Finset.sum_le_sum (fun K hK => by have := (Finset.mem_filter.mp hK).2; omega)

  change 2 + S.card ≤ Cs.card at hgap
  change Csmall.card = 3 at hthree
  change ∑ K ∈ Csmall, bdryDef G 6 K = 6 at hsix
  have hcount : Cs.card = S.card + 2 := by omega
  have htight : ∑ K ∈ Cs, bdryDef G 6 K = 6 * S.card := by omega
  let U := Cs.biUnion id
  have hcross : 6 * S.card = ∑ u ∈ S, (U.filter (G.Adj u)).card :=
    htight.symm.trans (vdOddComps_sum_bdry_eq G 6 S)
  have hSsat := separator_closed_of_saturation hdeg hcross.le
  let V := S ∪ U
  have hSU : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨K, hK, hk⟩ := Finset.mem_biUnion.mp hw
    exact Finset.disjoint_left.mp (hK_props K hK).1 hk hv
  have hVdeg (v) (hv : v ∈ V) : G.degree v = 6 := by
    rcases Finset.mem_union.mp hv with hs | hu
    · exact (hSsat v hs).1
    obtain ⟨K, hK, hk⟩ := Finset.mem_biUnion.mp hu
    exact (hK_props K hK).2.2.2.1 v hk
  have hVcl (v) (hv : v ∈ V) (w) (hadj : G.Adj v w) : w ∈ V := by
    rcases Finset.mem_union.mp hv with hs | hu
    · exact Finset.mem_union_right _ ((hSsat v hs).2 w hadj)
    obtain ⟨K, hK, hk⟩ := Finset.mem_biUnion.mp hu
    by_cases hw : w ∈ K
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hK, hw⟩)
    exact Finset.mem_union_left _ ((hK_props K hK).2.2.2.2 v hk w hadj hw)
  have hUcard : U.card = 2 * (∑ K ∈ Cs, K.card / 2) + Cs.card := by
    dsimp only [U]; rw [Finset.card_biUnion hCs_disj, Finset.mul_sum]
    calc ∑ K ∈ Cs, (id K).card = ∑ K ∈ Cs, (2*(K.card/2)+1) := by
           apply Finset.sum_congr rfl
           intro K hK
           obtain ⟨j,hj⟩ := (hK_props K hK).2.1
           change K.card = _
           omega
         _ = _ := by simp [Finset.sum_add_distrib]
  obtain ⟨Z, hZ, hbZ⟩ := hzero
  change Z ∈ Cs at hZ
  have hZU : Z ⊆ U := fun _ hv => Finset.mem_biUnion.mpr ⟨Z,hZ,hv⟩
  have hZV : Z ⊆ V := hZU.trans Finset.subset_union_right
  have hZodd := (hK_props Z hZ).2.1
  have hZcl (u) (hu : u ∈ Z) (v) (hadj : G.Adj u v) : v ∈ Z := by
    by_contra hnot
    have hvS := (hK_props Z hZ).2.2.2.2 u hu v hadj hnot
    have hp := Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hvS,hadj⟩⟩
    have hle := Finset.single_le_sum (f := fun v => (S.filter (G.Adj v)).card)
      (fun _ _ => Nat.zero_le _) hu
    have := hbdry_eq_cross Z hZ
    omega
  have hoddRem : Odd (V \ Z).card := by
    have hvc : V.card = S.card + U.card := Finset.card_union_of_disjoint hSU
    have hs := Finset.card_sdiff_add_card_eq_card hZV
    obtain ⟨j,hj⟩ := hZodd
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨K,hK,hKsub,hKne⟩ := vd_component_inside_odd_closed Z hZodd
    (fun v hv => hVdeg v (hZV hv)) hZcl
  obtain ⟨L,hL,hLsub,_⟩ := vd_component_inside_odd_closed (V \ Z) hoddRem
    (fun v hv => hVdeg v (Finset.mem_sdiff.mp hv).1) (by
      intro v hv w hadj
      obtain ⟨hvV,hvZ⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨hVcl v hvV w hadj, fun hw => hvZ (hZcl w hw v hadj.symm)⟩)
  have hne : K ≠ L := by
    rintro rfl
    obtain ⟨v,hv⟩ := hKne
    exact (Finset.mem_sdiff.mp (hLsub hv)).2 (hKsub hv)
  have htwo : 2 ≤ (vdOddComps G 6 ∅).card := by
    have h := Finset.card_le_card (show {K,L} ⊆ vdOddComps G 6 ∅ by
      intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hq
      · exact hK
      · rw [Finset.mem_singleton.mp hq]; exact hL)
    simpa only [Finset.card_pair hne] using h
  intro T
  have hm := hmax T
  change _ ≤ Cs.card + N - S.card at hm
  omega

end Erdos561

