module

import all Erdos561.Gap3.Leaf3.Gap3Leaf3PrefixCount
public import Erdos561.Gap3.Leaf3.Gap3Leaf3BoundarySelection

public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

private lemma gap3_side_needs_boundary {w c u x : ℕ} (hx : x ≤ w)
    (hf : x ≤ (2*w+1-(w+1-x)+(c-(w+1-x)))/(u+1)) :
    u*x ≤ w ∨ (u-1)*x+1 ≤ c := by
  have hprod := (Nat.mul_le_mul_left (u+1) hf).trans (Nat.mul_div_le _ _)
  rw [Nat.add_mul,one_mul] at hprod
  by_cases h : c ≤ w+1-x
  · left; omega
  · right
    have he := Nat.sub_mul u 1 x
    rw [one_mul] at he
    omega

private lemma gap3_half_impossible {w c e u v x y : ℕ}
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hxy : w+2 ≤ x+y)
    (hr : u*x ≤ w ∨ (u-1)*x+1 ≤ c) (hb : v*y ≤ w ∨ (v-1)*y+1 ≤ e) :
    2*(u+v) ≤ c+e+3 := by
  have hx2 : 2 ≤ x := by omega
  have hy2 : 2 ≤ y := by omega
  have one_side {a b z q k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hz : 2 ≤ z)
      (hlo : a*z ≤ w) (hsum : w+2 ≤ z+q) (hcost : (b-1)*q+1 ≤ k) :
      2*(a+b) ≤ k+3 := by
    have haeq : a-1+1=a := by omega
    have hab := Nat.mul_le_mul_left (a-1) hz
    have hq : 2*a ≤ q := by rw [←haeq,Nat.add_mul,one_mul] at hlo; omega
    have hcost' := Nat.mul_le_mul_left (b-1) hq
    obtain ⟨a',rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b',rfl⟩ := Nat.exists_eq_add_of_le hb
    simp only [show 2+b'-1=b'+1 by omega] at hcost hcost'
    nlinarith only [hcost,hcost',Nat.zero_le (a'*b'),Nat.zero_le b']
  rcases hr with hr|hr <;> rcases hb with hb|hb
  · have h1 := Nat.mul_le_mul_right x hu
    have h2 := Nat.mul_le_mul_right y hv
    omega
  · have := one_side hu hv hx2 hr hxy hb
    omega
  · have := one_side hv hu hy2 hb (show w+2≤y+x by omega) hr
    omega
  · have h1 := Nat.mul_le_mul_left (u-1) hx2
    have h2 := Nat.mul_le_mul_left (v-1) hy2
    omega

/-- A trapped row exceeding both budgets forces a large boundary, or a pure
endpoint supported on a component large enough to pack the excess. -/
theorem gap3_unpaid_pivot {N D h : ℕ} (hD : 3 ≤ D)
    {G : SimpleGraph (Fin N)} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hc : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U : Finset (Fin N)} {a b : List ℕ} (hp : (a,b) ∈ shiftFam n m d S 0)
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hh : 2 ≤ h) (huv : h+1 ≤ u+v)
    (hcu : 1 ≤ countGe a u) (hcv : 1 ≤ countGe b v)
    (hw : layerW (shiftFam n m d S 0) h ≤ countGe a u + countGe b v-1)
    (hcol : HasABColoring (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U) (u-1) (v-1)) :
    let Δ := (Ks.map (fun K => (K.card-1)/2)).sum + X.card
    let F := shiftFam n m d S 0
    let F' := shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0
    Δ + layerW F' h < layerW F h → Δ + U.card < layerW F h →
      ∃ K ∈ Ks, 2*h ≤ bdryDef G D K + 1 ∨
        ((u = 1 ∨ v = 1) ∧ h*(layerW F h - Δ + 1) ≤ K.card/2) := by
  intro Δ F F' htrap hunpaid
  have ha := (isValidFam_shiftFam hn hm d S 0 _ hp).1
  have hb := (isValidFam_shiftFam hn hm d S 0 _ hp).2
  let A := countGe a u
  let B := countGe b v
  change layerW F h ≤ A+B-1 at hw
  change 1 ≤ A at hcu
  change 1 ≤ B at hcv
  have hmap : Ks.map (fun K => K.card/2) = Ks.map (fun K => (K.card-1)/2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hc K hK); omega
  have htot : (Ks.map (fun K => K.card/2)).sum + X.card = Δ := by rw [hmap]
  have hΔin : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks.toFinset,Subset.rfl,X.card,le_rfl,by rw [List.sum_toFinset _ hnd,htot]⟩
  have hno (y) (hy : y ∈ achievableSet Ks X) (hya : y < A) (hyb : Δ-y < B) : False := by
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hp hnd (fun K hK => (hc K hK).hodd)
      hy (h:=h) (by omega) huv hya hyb
    change A+B-1 ≤ Δ+layerW F' h at hdrop
    omega
  have hA : A ≤ Δ := le_of_not_gt (fun hh => hno Δ hΔin hh (by omega))
  have hmiss : A-1 ∉ achievableSet Ks X := fun h => hno _ h (by omega) (by omega)
  obtain ⟨K,hK,J,hJ,_,hl,hr⟩ := exists_gap_partition_of_not_achievable Ks hnd X
    (t_val:=A-1) (by omega) hmiss
  let W₁ := ∑ C ∈ J, C.card/2
  let W₂ := ∑ C ∈ Ks.toFinset.erase K \ J, C.card/2
  let w := K.card/2
  change W₁+X.card < A-1 at hl
  change A-1 < W₁+w at hr
  have hsum₁ : W₂+W₁ = ∑ C ∈ Ks.toFinset.erase K, C.card/2 := sum_sdiff hJ
  have hsum₂ := Finset.add_sum_erase Ks.toFinset (fun C => C.card/2) (List.mem_toFinset.mpr hK)
  rw [List.sum_toFinset _ hnd] at hsum₂
  have hmem₁ : W₁+X.card ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨J,hJ.trans (erase_subset ..),X.card,le_rfl,rfl⟩
  have hBub : B ≤ W₂+w := by by_contra! h; exact hno _ hmem₁ (by omega) (by omega)
  have hA' : countGe (a.drop W₁) u = A-W₁ := ns_countGe_drop_antitone ha.2.2 _ _
  have hB' : countGe (b.drop (W₂+X.card)) v = B-(W₂+X.card) := ns_countGe_drop_antitone hb.2.2 _ _
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  let τ := tauAB H (u-1) (v-1)
  have hτ : τ ≤ U.card := tauAB_le_of_coloring hcol
  let a' := a.drop W₁
  let b' := b.drop (W₂+X.card)
  let x := countGe a' u
  let y := countGe b' v
  change x = A-W₁ at hA'
  change y = B-(W₂+X.card) at hB'
  have hx : x ≤ w := by omega
  have hy : y ≤ w := by omega
  have hxy : w+2 ≤ x+y := by omega
  have htop : w+1+τ < x+y := by omega
  have hsize : K.card=2*w+1 := by have := oddDegDComp_card_eq (hc K hK); dsimp only [w]; omega
  obtain ⟨r,s,hrs,hred,hblue⟩ := lemma43_smart_bRB ha hb (hG _ hp) hK hJ (X:=X)
    (sum_degree_delIntEdgesList_le_bdryDef hK ((hc K hK).toSmallBdryComp_one hD)) (by omega : 1≤u) (by omega : 1≤v)
  change ∀ t : ℕ, 2 ≤ u → t ≤ K.card → starPackCapGe a' u (K.card-t+(r-t)) < x → t < y →
    x+y ≤ starPackCapGe a' u (K.card-t+(r-t)) + t + 1 + τ at hred
  change ∀ t : ℕ, 2 ≤ v → t ≤ K.card → starPackCapGe b' v (K.card-t+(s-t)) < y → t < x →
    x+y ≤ starPackCapGe b' v (K.card-t+(s-t)) + t + 1 + τ at hblue
  have hr (hu2 : 2 ≤ u) : x ≤ (2*w+1-(w+1-x)+(r-(w+1-x)))/(u+1) := by
    by_contra! h
    have hcap := (starPackCapGe_le_div a' u (K.card-(w+1-x)+(r-(w+1-x))))
    rw [←hsize] at h
    have := hred (w+1-x) hu2 (by omega) (hcap.trans_lt h) (by omega)
    omega
  have hs (hv2 : 2 ≤ v) : y ≤ (2*w+1-(w+1-y)+(s-(w+1-y)))/(v+1) := by
    by_contra! h
    have hcap := (starPackCapGe_le_div b' v (K.card-(w+1-y)+(s-(w+1-y))))
    rw [←hsize] at h
    have := hblue (w+1-y) hv2 (by omega) (hcap.trans_lt h) (by omega)
    omega
  refine ⟨K,hK,?_⟩
  have hrow : layerW F h-Δ+1 ≤ x ∧ layerW F h-Δ+1 ≤ y := by omega
  have endpoint {z k j : ℕ} (zrow : layerW F h-Δ+1 ≤ z) (z2 : 2≤z) (jh : h ≤ j)
      (hk : k ≤ bdryDef G D K) (zalt : j*z ≤ w ∨ (j-1)*z+1 ≤ k) :
      2*h ≤ bdryDef G D K + 1 ∨ h*(layerW F h-Δ+1) ≤ w := by
    rcases zalt with hz | hz
    · exact Or.inr ((Nat.mul_le_mul jh zrow).trans hz)
    · have := Nat.mul_le_mul (Nat.sub_le_sub_right jh 1) z2
      omega
  by_cases hu2 : 2≤u
  · by_cases hv2 : 2≤v
    · have := gap3_half_impossible hu2 hv2 hx hy hxy
        (gap3_side_needs_boundary hx (hr hu2)) (gap3_side_needs_boundary hy (hs hv2))
      exact Or.inl (by omega)
    · have hv1 : v=1 := by omega
      rcases endpoint hrow.1 (by omega) (show h≤u by omega) (by omega : r ≤ bdryDef G D K)
        (gap3_side_needs_boundary hx (hr hu2)) with z | z
      · exact Or.inl z
      · exact Or.inr ⟨Or.inr hv1,z⟩
  · have hu1 : u=1 := by omega
    rcases endpoint hrow.2 (by omega) (show h≤v by omega) (by omega : s ≤ bdryDef G D K)
      (gap3_side_needs_boundary hy (hs (by omega))) with z | z
    · exact Or.inl z
    · exact Or.inr ⟨Or.inl hu1,z⟩

/-- A single height in the upper half can always be covered up to this
explicit debt. The debt is strictly smaller than one component weight divided by the height. -/
theorem gap3_upper_row_debt {N D h : ℕ} (hD : 3 ≤ D)
    {G : SimpleGraph (Fin N)} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)} {w : ℕ}
    (hmax : ∀ K ∈ Ks, K.card/2 ≤ w) (hh : 2 ≤ h)
    (hbd : ∀ K ∈ Ks, bdryDef G D K+1 < 2*h) :
    let row := layerW (shiftFam n m d S 0)
    let Δ := (Ks.map (fun K => (K.card-1)/2)).sum+X.card
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∃ α β, α+β=h-1 ∧ row h ≤ Δ+tauAB H α β+(w/h-1) := by
  intro row Δ H
  by_contra! hncover
  have hnall (α β) (hsum : α+β=h-1) : Δ+tauAB H α β < row h := by
    have := hncover α β hsum; omega
  let F' := shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hmap : Ks.map (fun K => K.card/2) = Ks.map (fun K => (K.card-1)/2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hc K hK); omega
  have hH : ArrowsFam H F' := by
    have ha := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hd X
    dsimp only at ha; rw [hmap] at ha; exact ha
  obtain ⟨α,β,hab,hpost⟩ := exists_tauAB_ge_layerW (isValidFam_shiftFam hn hm _ _ 0) hH hh
  have htrap : Δ+layerW F' h < row h := (Nat.add_le_add_left hpost _).trans_lt (hnall α β hab)
  have hre := hnall 0 (h-1) (Nat.zero_add _)
  obtain ⟨x,hx,u,v,hp,hu,hv,huv,hcu,hcv,hw⟩ := layerW_achieved_pair_k0 hn hm
    (by omega : 1 ≤ h) (by change 1 ≤ row h; omega)
  obtain ⟨U,hcol,hcard⟩ := exists_min_tauAB H (u-1) (v-1)
  have hbad := hnall (u-1) (v-1) (by omega)
  obtain ⟨K,hK,hforced⟩ := gap3_unpaid_pivot hD hn hm hS hG hnd hc hp hu hv hh (by omega) hcu hcv hw
    hcol htrap (by change Δ+U.card < row h; omega)
  rcases hforced with hlarge | ⟨_,hweight⟩
  · exact (not_le.mpr (hbd K hK)) hlarge
  · change h*(row h-Δ+1) ≤ K.card/2 at hweight
    have hq : row h-Δ+1 ≤ w/h := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.mul_comm]; exact hweight.trans (hmax K hK))
    have hz := hncover 0 (h-1) (Nat.zero_add _)
    omega

private lemma credit_after_two {D W a b R : ℕ} (hd : 5 ≤ D) (hw : 3 ≤ W)
    (ha : 2*a ≤ D) (hb : 2*b ≤ D) (hc : D*W ≤ 2*(a+b+R)) : W ≤ R := by
  by_cases he : D = 5
  · subst D; omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 6 ≤ D by omega)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hw
  have hprod : 2*D+2*W ≤ D*W := by rw [hi,hj]; nlinarith [Nat.zero_le (i*j)]
  omega

/-- In a failed instance, deleting any component leaves more total shift than the
bottom width, whenever the second erasure retains sufficient credit. -/
theorem gap3_bottom_slack_of_funded {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D+1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D*X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWpos : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    {A : Finset (Fin N)} (hA : A ∈ Ks)
    (hfund : ∀ B ∈ Ks.erase A, (∀ C ∈ Ks.erase A, C.card/2 ≤ B.card/2) →
      layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D ((Ks.erase A).erase B)) :
    layerW (shiftFam n m d S 0) D + A.card/2 <
      (Ks.map (fun K => (K.card-1)/2)).sum + X.card := by
  let L := Ks.erase A
  have hLlen : Ks.length = L.length+1 := (List.perm_cons_erase hA).length_eq
  have hnL : L ≠ [] := by intro h; simp [h] at hLlen; omega
  obtain ⟨B,hB,hmax⟩ := exists_max_mem L hnL (fun K => K.card/2)
  let Q := L.erase B
  have hpay := hfund B hB hmax
  change _ ≤ prefixCredit G D Q at hpay
  have hneQ : Q ≠ [] := by intro h; simp [h,prefixCredit] at hpay; omega
  have hsub : Q.Sublist Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  obtain ⟨i,hi,_,hband⟩ := exists_layer_in_prefix_band hD hn hm hS hG hell hIH
    (hnd.sublist hsub) (hdisj.sublist hsub) (fun K hK => hsub.subset hK) hcomp heX hneQ
    (fun K hK => hmax K (List.mem_of_mem_erase hK)) hpay hfail
  have hanti := layerW_antitone_h (shiftFam n m d S 0) (mem_Icc.mp hi).2
  have hQ : prefixMass L = B.card/2 + prefixMass Q := ((List.perm_cons_erase hB).map (fun C => C.card/2)).sum_eq
  have hL : prefixMass Ks = A.card/2 + prefixMass L := ((List.perm_cons_erase hA).map (fun C => C.card/2)).sum_eq
  have hwmap : Ks.map (fun K => (K.card-1)/2) = Ks.map (fun K => K.card/2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  rw [hwmap]
  change _ < prefixMass Ks + X.card
  omega

/-- Every width at least three funds the second erasure for D ≥ 5. At smaller
widths retaining at least W components suffices. -/
theorem gap3_bottom_slack {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D+1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D*X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D*layerW (shiftFam n m d S 0) (D+1) ≤
      2*(Ks.map (fun K => (D-bdryDef G D K)/2)).sum)
    (hWpos : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    {A : Finset (Fin N)} (hA : A ∈ Ks)
    (hwide_or_long : 3 ≤ layerW (shiftFam n m d S 0) (D+1) ∨
      layerW (shiftFam n m d S 0) (D+1)+2 ≤ Ks.length) :
    layerW (shiftFam n m d S 0) D + A.card/2 <
      (Ks.map (fun K => (K.card-1)/2)).sum + X.card := by
  apply gap3_bottom_slack_of_funded (by omega) hn hm hS hG hell hIH hnd hdisj hK2 hcomp heX hWpos hfail hA
  intro B hB _
  let L := Ks.erase A
  let Q := L.erase B
  change _ ≤ prefixCredit G D Q
  rcases hwide_or_long with hw | hlen
  · have hEL : prefixCredit G D Ks = (D-bdryDef G D A)/2 + prefixCredit G D L :=
      ((List.perm_cons_erase hA).map (fun K => (D-bdryDef G D K)/2)).sum_eq
    have hEQ : prefixCredit G D L = (D-bdryDef G D B)/2 + prefixCredit G D Q :=
      ((List.perm_cons_erase hB).map (fun K => (D-bdryDef G D K)/2)).sum_eq
    change _ ≤ 2*prefixCredit G D Ks at hWtop_2e
    rw [hEL,hEQ,←Nat.add_assoc] at hWtop_2e
    exact credit_after_two hD hw (by omega) (by omega) hWtop_2e
  · have hLlen : Ks.length = L.length+1 := (List.perm_cons_erase hA).length_eq
    have hQlen : L.length = Q.length+1 := (List.perm_cons_erase hB).length_eq
    have hsub : Q.Sublist Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
    have hcredit := length_le_prefix_credit (by omega : 2 ≤ D) Q (fun K hK => hcomp K (hsub.subset hK))
    omega

theorem gap3_bottom_slack_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a b : List ℕ) (hab : (a,b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    (hChit : ∃ h ∈ Icc 3 D, max (countGe a h + b.length - 1)
      (countGe a (h - 1) + countGe b 2 - 1) < layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) (hnuK : ∀ K ∈ Ks,
      matchingNum (inducedOn G K) = (K.card - 1) / 2) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hE : D * layerW (shiftFam n m d S 0) (D+1) ≤ 2 * prefixCredit G D Ks)
    (hexception : ¬ (D = 6 ∧ Ks.length = 3 ∧ layerW (shiftFam n m d S 0) (D+1) = 2 ∧
        ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks,
          bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0)) :
    ∀ A ∈ Ks, layerW (shiftFam n m d S 0) D + A.card/2 <
      (Ks.map (fun K => (K.card-1)/2)).sum + X.card ∨
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  intro A hA
  by_cases hfail : targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard
  · exact Or.inr hfail
  left
  let W := layerW (shiftFam n m d S 0) (D+1)
  change 2 ≤ W at hW
  have hlen : W ≤ Ks.length := Nat.le_of_mul_le_mul_left (hE.trans
    (two_mul_econst_le_D_mul_len G D Ks)) (by omega : 0 < D)
  by_cases hsize : 3 ≤ W ∨ W+2 ≤ Ks.length
  · exact gap3_bottom_slack hD hn hm hS hG hell hIH hnd hdisj (by omega) hcomp heX hE
      (show 1 ≤ W by omega) hfail hA hsize
  have hW2 : W = 2 := by omega
  by_cases htwo : Ks.length = 2
  · have hb0 (K) (hK : K ∈ Ks) : bdryDef G D K = 0 := by
      by_contra! hp
      have hs := gap3_top_width_le_length_erase_pos (by omega : 1 ≤ D) hK (by omega) hE
      change W ≤ (Ks.erase K).length at hs
      rw [List.length_erase_of_mem hK] at hs
      omega
    exfalso
    apply hfail
    apply gap3_chit_small_sublist_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH a b hab haD hb2
      hChit Ks hnd hE hdisj hcomp hnuK Ks (List.Sublist.refl _)
      (by intro he; simp only [he, List.length_nil] at htwo; omega) (fun _ => by omega)
    · intro K hK; rw [hb0 K hK]; omega
    · exact hlen
  have hthree : Ks.length = 3 := by omega
  let L := Ks.erase A
  have hlenL : L.length = 2 := by dsimp only [L]; rw [List.length_erase_of_mem hA]; omega
  by_contra hnoslack
  have hbad : ¬ ∀ B ∈ L, (∀ C ∈ L, C.card/2 ≤ B.card/2) → W ≤ prefixCredit G D (L.erase B) :=
    fun hall => hnoslack (gap3_bottom_slack_of_funded (by omega) hn hm hS hG hell hIH hnd hdisj
      (by omega) hcomp heX (show 1 ≤ W by omega) hfail hA hall)
  push Not at hbad
  obtain ⟨B,hB,_,hbad⟩ := hbad
  have hB' : B ∈ Ks := List.mem_of_mem_erase hB
  let R := L.erase B
  have hlenR : R.length = 1 := by dsimp only [R]; rw [List.length_erase_of_mem hB]; omega
  obtain ⟨C, hR⟩ := List.length_eq_one_iff.mp hlenR
  have hCR : C ∈ R := hR ▸ List.mem_singleton_self _
  have hC : C ∈ Ks := List.mem_of_mem_erase (List.mem_of_mem_erase hCR)
  have hpA := List.perm_cons_erase hA
  have hpB := List.perm_cons_erase hB
  have hpaid : ¬W ≤ prefixCredit G D R := Nat.not_le_of_gt hbad
  have hrem : (D - bdryDef G D C) / 2 < 2 := by
    rw [hR] at hpaid
    simp only [prefixCredit, List.map_singleton, List.sum_singleton] at hpaid
    omega
  have hbCA := (hcomp C hC).hb_le
  have hparC := (hcomp C hC).hb_par
  have hbC : bdryDef G D C = D - 2 := by omega
  have hsum : prefixCredit G D Ks =
      (D - bdryDef G D A)/2 + (D - bdryDef G D B)/2 + (D - bdryDef G D C)/2 := by
    have sA : prefixCredit G D Ks = (D - bdryDef G D A)/2 + prefixCredit G D L :=
      (hpA.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
    have sB : prefixCredit G D L = (D - bdryDef G D B)/2 + prefixCredit G D R :=
      (hpB.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
    rw [sA, sB, hR]; simp only [prefixCredit, List.map_singleton, List.sum_singleton, add_assoc]
  have hE' : D * 2 ≤ 2 * prefixCredit G D Ks := hW2 ▸ hE
  have hAb := (hcomp A hA).hb_le
  have hBb := (hcomp B hB').hb_le
  have hAp := (hcomp A hA).hb_par
  have hBp := (hcomp B hB').hb_par
  have hbsum : bdryDef G D A + bdryDef G D B ≤ 2 := by omega
  have hAB : 3 * bdryDef G D A < D ∧ 3 * bdryDef G D B < D := by
    by_contra! hbad
    have hD6 : D = 6 := by omega
    have hbpat : (bdryDef G D A = 2 ∧ bdryDef G D B = 0) ∨
        (bdryDef G D B = 2 ∧ bdryDef G D A = 0) := by omega
    apply hexception
    refine ⟨hD6, hthree, hW2, C, hC, ?_⟩
    rcases hbpat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨A, hA, B, hB', by omega, h1, h2⟩
    · exact ⟨B, hB', A, hA, by omega, h1, h2⟩
  apply hfail
  apply gap3_chit_erase_exception_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH a b hab
    haD hb2 hChit Ks hnd hE hdisj hcomp hnuK (by omega) hC (by omega)
  intro K hK hne
  have hor := hpA.mem_iff.mp hK
  rcases List.mem_cons.mp hor with he | hk
  · simpa only [he] using hAB.1
  · have hor' := hpB.mem_iff.mp hk
    rcases List.mem_cons.mp hor' with he | hk'
    · simpa only [he] using hAB.2
    · change K ∈ R at hk'; rw [hR, List.mem_singleton] at hk'
      exact (hne hk').elim

private def SixPureAt (n m : List ℕ) (d : ℕ) (S : Finset ℕ) (h : ℕ) : Prop :=
  ∃ x ∈ S, (n.drop x,m.drop (d-x)) ∈ shiftFam n m d S 0 ∧
    ((1 ≤ countGe (m.drop (d-x)) h ∧ layerW (shiftFam n m d S 0) h ≤
       (n.drop x).length + countGe (m.drop (d-x)) h-1) ∨
     (1 ≤ countGe (n.drop x) h ∧ layerW (shiftFam n m d S 0) h ≤
       (m.drop (d-x)).length + countGe (n.drop x) h-1))

private theorem pure_at_three {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hc : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} :
    let Δ := (Ks.map (fun K => (K.card-1)/2)).sum + X.card
    let F := shiftFam n m d S 0
    let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0)
    Δ + post 3 < layerW F 3 → Δ+layerW F (D+1) ≤ layerW F 3 → SixPureAt n m d S 3 := by
  intro Δ F post htrap hlarge
  obtain ⟨x,hx,u,v,hp,hu,hv,huv,hcu,hcv,hw⟩ := layerW_achieved_pair_k0 hn hm
    (show 1 ≤ 3 by decide) (show 1 ≤ layerW F 3 by omega)
  change layerW F 3 ≤ _ at hw
  have hva := (isValidFam_shiftFam hn hm d S 0 _ hp).1
  have hvb := (isValidFam_shiftFam hn hm d S 0 _ hp).2
  by_cases hu1 : u=1
  · have hv3 : v=3 := by omega
    subst u; subst v
    exact ⟨x,hx,hp,Or.inl ⟨hcv,by rwa [ns_countGe_one_eq_length hva] at hw⟩⟩
  by_cases hv1 : v=1
  · have hu3 : u=3 := by omega
    subst u; subst v
    exact ⟨x,hx,hp,Or.inr ⟨hcu,by rw [ns_countGe_one_eq_length hvb,Nat.add_comm] at hw; exact hw⟩⟩
  have hu2 : u=2 := by omega
  have hv2 : v=2 := by omega
  subst u; subst v
  have hmap : Ks.map (fun K => K.card/2) = Ks.map (fun K => (K.card-1)/2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hc K hK); omega
  have hΔin : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks.toFinset,Subset.rfl,X.card,le_rfl,by rw [List.sum_toFinset _ hnd,hmap]⟩
  have hle : countGe (n.drop x) 2 ≤ Δ := by
    by_contra! hh
    have ht := layerW_drop_of_achievable_k0 hn hm hS hp hnd (fun K hK => (hc K hK).hodd)
      hΔin (h:=3) (u:=2) (v:=2) (by decide) (by decide) hh (by change Δ-Δ < _; omega)
    change _ ≤ Δ + post 3 at ht
    omega
  have hrow := layerW_ge_countGe_add_of_mem (isValidFam_shiftFam hn hm d S 0) hp
    (h:=3) (by decide : 3+1 ≤ 2+2) hcu hcv
  have hsmall := btop2_v2_trapped_le_add_W (by decide : 2 ≤ 3) hn hm hS hab haD hb2 hnd hc htrap hp
    hcu hcv hle (Nat.le_antisymm hw hrow)
  change layerW F 3 ≤ Δ+layerW F (D+1)-1 at hsmall
  have hp3 : 1 ≤ layerW F 3 := by omega
  omega


/-- At degree six the trapped interior row consumes boundary on a pivot component.
After transporting the lower rows, two middle rows remain. The last height saves a largest component. -/
theorem gap3_six_layers {N c : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = 7) (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (ha : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = 6)
    (hb : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G 6 K) {X A : Finset (Fin N)}
    (hmax : ∀ K ∈ Ks, K.card/2 ≤ A.card/2)
    (hedges : G.edgeSet.ncard = 6*(Ks.map (fun K => (K.card-1)/2)).sum +
      (Ks.map (fun K => (6-bdryDef G 6 K)/2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (heX : 6*X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hi : c ∈ Icc 3 5) :
    let F := shiftFam n m d S 0
    let row := layerW F
    let Δ := (Ks.map (fun K => (K.card-1)/2)).sum+X.card
    let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0)
    (∀ h ∈ Icc 1 (c-1), row h ≤ Δ+post h) → Δ+post c < row c →
    Δ+row 7 ≤ row c → row 6 + A.card/2 < Δ →
    (Icc 1 6).filter (fun h => row h < Δ) ≠ {6} →
    row 7 ≤ (Ks.map (fun K => (6-bdryDef G 6 K)/2)).sum → targetLFam F ≤ G.edgeSet.ncard := by
  intro F row Δ post hlo htrap hwide hlast hmulti hpay
  let w := A.card/2
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hpos : 1≤Δ := by omega
  have h5 : row 5 < Δ := by
    by_contra! hx
    apply hmulti
    ext i
    simp only [mem_filter,mem_Icc,mem_singleton]
    constructor
    · rintro ⟨⟨_,hi⟩,hlt⟩
      by_contra! hne
      have hanti := layerW_antitone_h F (show i≤5 by omega)
      change row 5 ≤ row i at hanti
      omega
    · rintro rfl; exact ⟨by decide,by omega⟩
  have hraw (h : ℕ) (hh : 1≤h) (ht : Δ+post h<row h) : row h≤Δ+w := by
    obtain ⟨K,hK,_,hb⟩ := trapped_layer_gap_ub hn hm hS ⟨_,hab⟩ hnd (fun K hK => (hc K hK).hodd) hh ht
    change row h+X.card+1 ≤ Δ+K.card/2 at hb
    have := hmax K hK; dsimp only [w]; omega
  have hl := (mem_Icc.mp hi)
  have hc34 : c=3 ∨ c=4 := by
    by_contra! h
    have he : c=5 := by omega
    rw [he] at htrap
    omega
  have hmap : Ks.map (fun K => K.card/2) = Ks.map (fun K => (K.card-1)/2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hc K hK); omega
  have harr := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hd X
  dsimp only at harr; rw [hmap] at harr
  have hs' (z) (hz : z ∈ finsetAdd S (achievableSet Ks X)) : z≤d+Δ := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_finsetAdd_iff.mp hz
    have hh := achievableSet_le_delta hnd hy
    rw [hmap] at hh; exact Nat.add_le_add (hS x hx) hh
  have hlt := targetLFam_shiftFam_extract_lt (by decide : 3≤6) hn hm hS hell hnd hc hpos
  have hii (k : ℕ) (hk : k=1 ∨ k=2) : row k ≤ Δ+post k :=
    hlo k (mem_Icc.mpr ⟨by omega,by omega⟩)
  have h1 := hii 1 (Or.inl rfl)
  have h2 := hii 2 (Or.inr rfl)
  have hext := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S 0)
  rw [hell] at hext
  change targetLFam F = ∑ i ∈ Icc 1 7,row i at hext
  have hsix : targetLFam F = row 1+row 2+row 3+row 4+row 5+row 6+row 7 := by
    rw [hext,show Icc 1 7 = {1,2,3,4,5,6,7} by decide]
    simp [add_assoc]
  have edges : 6*Δ + (Ks.map (fun K => (6-bdryDef G 6 K)/2)).sum+H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    dsimp only [Δ,H]; rw [Nat.mul_add]; omega
  have close (cost : post 1+post 2+row 3+row 4 ≤ H.edgeSet.ncard + 2*Δ+w) :
      targetLFam F ≤ G.edgeSet.ncard := by dsimp only [w] at cost; omega
  have cover4 (α β : ℕ) (hs : α+β=3) : post 1+post 2+tauAB H α β ≤ H.edgeSet.ncard := by
    have hp := degree_peel_sum_tauAB (D:=4) (M:=2) hn hm hs' harr hIH hlt
      (by decide) (by decide) (fun _ => α) (fun _ => β) (by intro h hh; have := mem_Icc.mp hh; omega)
    change (∑ h ∈ Icc 1 2,post h)+(∑ _h ∈ Icc 4 4,tauAB H α β) ≤ H.edgeSet.ncard at hp
    simpa [show Icc 1 2={1,2} by decide,Finset.sum_pair (by decide : ¬1=2),add_assoc] using hp
  rcases hc34 with rfl | rfl
  swap
  · have h123 := degree_peel_sum_tauAB (D:=4) (M:=3) hn hm hs' harr hIH hlt
      (by decide) (by decide) (fun _ => 0) (fun t => t-1) (by simp)
    change (∑ h ∈ Icc 1 3,post h)+_ ≤ H.edgeSet.ncard at h123
    have hp : post 1+post 2+post 3 ≤ H.edgeSet.ncard := by
      simpa [show Icc 1 3={1,2,3} by decide,add_assoc] using h123
    have hx := hlo 3 (by decide)
    have hw4 := hraw 4 (by decide) htrap
    exact close (by omega)
  have h3 := pure_at_three hn hm hS hab ha hb hnd hc (X:=X) htrap hwide
  have hw3 := hraw 3 (by decide) htrap
  by_cases ht4 : Δ+post 4 < row 4
  · by_cases hz3 : IsZOCoveredL3 H Δ F 3
    · have hw4 := hraw 4 (by decide) ht4
      obtain ⟨α,β,hαβ,hzo,hpaid⟩ := hz3
      have hres := degree_peel_sum_zeroOffset (D:=3) (M:=2) (by decide) (by decide)
        hn hm hs' harr hIH hlt (fun _ => α) (fun _ => β)
        (by intro h hh; have := mem_Icc.mp hh; exact ⟨by omega,hzo⟩)
      change (∑ i ∈ Icc 1 2,post i)+(∑ _i ∈ Icc 3 3,tauAB H α β) ≤ H.edgeSet.ncard at hres
      have hres' : post 1+post 2+tauAB H α β ≤ H.edgeSet.ncard := by
        simpa [show Icc 1 2={1,2} by decide,add_assoc] using hres
      change row 3≤Δ+tauAB H α β at hpaid
      exact close (by omega)
    · have hbound (u v : ℕ) (hs : u+v=4) (hu : 1≤u) (hv : 1≤v) (hzo : u=1 ∨ v=1)
          {aa bb : List ℕ} (hp : (aa,bb)∈F) (hcu : 1≤countGe aa u) (hcv : 1≤countGe bb v)
          (hw : row 3≤countGe aa u+countGe bb v-1) : 3*(row 3-Δ+1) ≤ w := by
        obtain ⟨U,hcol,hcard⟩ := exists_min_tauAB H (u-1) (v-1)
        have hbad : Δ+U.card < row 3 := by
          by_contra! h
          apply hz3
          refine ⟨u-1,v-1,by omega,?_,?_⟩
          swap
          · change row 3 ≤ Δ+tauAB H (u-1) (v-1); omega
          rcases hzo with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        obtain ⟨K,hK,hpiv⟩ := gap3_unpaid_pivot (by decide : 3≤6) hn hm hS hG hnd hc hp hu hv
          (by decide : 2≤3) hs.ge hcu hcv hw hcol htrap hbad
        rcases hpiv with hbd | ⟨_,hh⟩
        · have := (hc K hK).hb_le; omega
        · exact hh.trans (hmax K hK)
      obtain ⟨x,_,hp,hor⟩ := h3
      have hver := isValidFam_shiftFam hn hm d S 0 _ hp
      have hsmall : 3*(row 3-Δ+1) ≤ w := by
        rcases hor with ⟨hcv,hw⟩ | ⟨hcu,hw⟩
        · apply hbound 1 3 rfl (by decide) (by decide) (Or.inl rfl) hp _ hcv
          · rwa [ns_countGe_one_eq_length hver.1]
          · rw [ns_countGe_one_eq_length hver.1]; exact isValidSeq_length_pos hver.1
        · apply hbound 3 1 rfl (by decide) (by decide) (Or.inr rfl) hp hcu
          · rw [ns_countGe_one_eq_length hver.2]; exact isValidSeq_length_pos hver.2
          · rwa [ns_countGe_one_eq_length hver.2,Nat.add_comm]
      obtain ⟨α,β,hαβ,h4⟩ := gap3_upper_row_debt (X:=X) (by decide : 3≤6) hn hm hS hG hnd hd hc hmax
        (by decide : 2≤4) (fun K hK => by have := (hc K hK).hb_le; omega)
      change row 4≤Δ+tauAB H α β+(w/4-1) at h4
      have := cover4 α β hαβ
      exact close (by omega)
  · obtain ⟨α,β,hs,hw⟩ := exists_tauAB_ge_layerW (isValidFam_shiftFam hn hm _ _ 0) harr (by decide : 2≤4)
    change post 4≤tauAB H α β at hw
    have := cover4 α β hs
    exact close (by omega)

end Erdos561
