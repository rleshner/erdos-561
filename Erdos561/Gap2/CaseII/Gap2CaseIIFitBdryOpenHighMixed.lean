module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSourceAnchor
public section
namespace Erdos561
open Finset SimpleGraph
open scoped Classical

theorem fitBdry_partition_obstruction {c : CaseIICtx} {A B : List ℕ}
    {P : List (Finset (Fin c.N))} (pick : P.Sublist c.Ks)
    (source : (A,B)∈c.F) {u v : ℕ} (hu : 2≤u) (hv : 2≤v)
    (R : Finset (Finset (Fin c.N))) (sub : R ⊆ P.toFinset)
    (red : ∑ K ∈ R, (K.card+bdryDef c.G c.D K)/(u+1) < countGe A u)
    (blue : ∑ K ∈ P.toFinset \ R, (K.card+bdryDef c.G c.D K)/(v+1) < countGe B v) :
    countGe A u+countGe B v ≤
      (∑ K ∈ R, (K.card+bdryDef c.G c.D K)/(u+1))+
      (∑ K ∈ P.toFinset \ R, (K.card+bdryDef c.G c.D K)/(v+1))+
        1+tauAB (delIntEdgesList c.G P) (u-1) (v-1) := by
  let empty : Finset (Fin c.N) := ∅
  let Ks := empty :: P
  have no : empty∉P := by
    intro he
    have h := (c.hcomp empty (pick.subset he)).hge
    simp [empty] at h
  have erase : Ks.toFinset.erase empty=P.toFinset := by
    simp [Ks,erase_insert_eq_erase,erase_eq_of_notMem (by simpa using no : empty∉P.toFinset)]
  have eq : delIntEdgesList c.G Ks=delIntEdgesList c.G P := by
    have idem : delIntEdges c.G empty=c.G := by ext a b; simp [delIntEdges,inducedOn,empty]
    change delIntEdgesList (delIntEdges c.G empty) P=_
    rw [idem]
  have defect (K) (hk : K ∈ Ks) : ∑ x ∈ K, (delIntEdgesList c.G Ks).degree x ≤ bdryDef c.G c.D K := by
    rw [eq]
    rcases List.mem_cons.mp hk with rfl|real
    · simp [empty]
    exact sum_degree_delIntEdgesList_le_bdryDef real (c.hcomp _ (pick.subset real))
  have zero : bdryDef c.G c.D empty=0 := by simp [bdryDef,empty]
  have cap : starPackCapGe A u (empty.card-0+(noTrigBCap (bdryDef c.G c.D empty) u v-0))=0 := by
    have s := starPackCapGe_le_div A u 0
    simp at s
    simpa [empty,zero,noTrigBCap] using s
  have red' := red
  rw [← Nat.zero_add (∑ K ∈ R, (K.card+bdryDef c.G c.D K)/(u+1)), ← cap] at red'
  have est := lemma43_multi_smart (c.hF_val _ source).1 (c.hF_val _ source).2 (c.hG _ source)
    (Ks:=Ks) (K_star:=empty) (List.pairwise_cons.mpr ⟨fun K _ => Finset.disjoint_empty_left _, c.hdisj.sublist pick⟩)
    (List.mem_cons_self ..) (Ks₁:=R) (erase ▸ sub) (X:=∅) defect hu (by omega : 1≤v)
    (Nat.zero_le _) red' (by simpa only [erase,card_empty,Nat.add_zero] using blue)
  dsimp only at est
  simpa only [eq, erase, cap, card_empty,Nat.zero_add,Nat.add_zero,deleteVertsEdges_empty] using est


/-- At a maximal feasible red allocation, only the first additional
component can be counted by both colors. -/
theorem fitBdry_split_capacities {α : Type*} [DecidableEq α] (S : Finset α)
    (q p : α → ℕ) {x y : ℕ} (red : 1 ≤ x) (blue : 1 ≤ y) :
    (∃ R ⊆ S, (∑ i ∈ R, q i) < x ∧ (∑ i ∈ S \ R, p i) < y) ∨
    ∃ i ∈ S, x+y ≤ (∑ k ∈ S, max (q k) (p k)) + min (q i) (p i) := by
  classical
  let F := S.powerset.filter (fun R => (∑ i ∈ R,q i)<x)
  have nonempty : F.Nonempty := ⟨∅,by simpa [F] using (show 0<x by omega)⟩
  obtain ⟨R,mem,maximal⟩ := exists_max_image F Finset.card nonempty
  have ⟨rs,small⟩ := mem_filter.mp mem
  have sub := mem_powerset.mp rs
  by_cases ok : (∑ i ∈ S \ R,p i)<y
  · exact Or.inl ⟨R,sub,small,ok⟩
  have rest : (S\R).Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,sum_empty] at ok
    omega
  obtain ⟨i,hi⟩ := rest
  have ⟨si,ri⟩ := mem_sdiff.mp hi
  have cross : x ≤ (∑ z ∈ R,q z)+q i := by
    by_contra! sm
    have better : insert i R ∈ F := by
      apply mem_filter.mpr
      exact ⟨mem_powerset.mpr (insert_subset si sub),by rw [sum_insert ri,Nat.add_comm]; exact sm⟩
    have capped := maximal (insert i R) better
    rw [card_insert_of_notMem ri] at capped
    omega
  let c (k : α) := max (q k) (p k)
  have lo : (∑ k ∈ R,q k) ≤ ∑ k ∈ R,c k := sum_le_sum (fun k _ => le_max_left ..)
  have hi' : (∑ k ∈ (S\R).erase i,p k) ≤ ∑ k ∈ (S\R).erase i,c k :=
    sum_le_sum (fun k _ => le_max_right ..)
  have et := sum_erase_add (S\R) p hi
  have ec := sum_erase_add (S\R) c hi
  have split := sum_sdiff sub (f:=c)
  have add : q i+p i=c i+min (q i) (p i) := by dsimp [c]; omega
  exact Or.inr ⟨i,si,by change _ ≤ (∑ k ∈ S,c k)+_; omega⟩

/-- Allocate the components to the two colors of a mixed cell. If no allocation
keeps both counts below the source, the last component moved between the colors
can contribute to both degree counts. -/
theorem fitBdry_component_allocation {c : CaseIICtx} {h u v e : ℕ} (hu : 2≤u) (hv : 2≤v)
    {A B : List ℕ} (mem : (A,B)∈c.F) (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1)
    (overlap : ∀ K∈c.Ks, min ((K.card+bdryDef c.G c.D K)/(u+1)) ((K.card+bdryDef c.G c.D K)/(v+1)) ≤ e+1) :
    layerW c.F h+(∑ K∈c.Ks.toFinset, (K.card/2-max ((K.card+bdryDef c.G c.D K)/(u+1)) ((K.card+bdryDef c.G c.D K)/(v+1)))) ≤
      c.Δ+tauAB c.H (u-1) (v-1)+e := by
  classical
  let S := c.Ks.toFinset
  let b (K : Finset (Fin c.N)) := bdryDef c.G c.D K
  let wt (K : Finset (Fin c.N)) := K.card/2
  let q (K : Finset (Fin c.N)) := (K.card+b K)/(u+1)
  let p (K : Finset (Fin c.N)) := (K.card+b K)/(v+1)
  let cap (K : Finset (Fin c.N)) := max (q K) (p K)
  have highCap (K) (hk : K∈S) : min (q K) (p K)≤e+1 := overlap K (List.mem_toFinset.mp hk)
  have fits (K) (hk : K∈S) : cap K≤wt K := by
    have geom := c.hK_bounds (List.mem_toFinset.mp hk)
    have odd : K.card=2*wt K+1 := c.hodd _ (List.mem_toFinset.mp hk)
    have uq := Nat.mul_le_mul_right (q K) (show 3≤u+1 by omega)
    have vp := Nat.mul_le_mul_right (p K) (show 3≤v+1 by omega)
    have qle : (u+1)*q K ≤ K.card+b K := Nat.mul_div_le ..
    have ple : (v+1)*p K ≤ K.card+b K := Nat.mul_div_le ..
    change 3*b K<_ ∧ _ ∧ _ ∧ _≤2*wt K at geom
    dsimp only [cap]
    omega
  have raw : layerW c.F h ≤ (∑ K ∈ S,cap K)+e+tauAB (delIntEdgesList c.G c.Ks) (u-1) (v-1) := by
    rcases fitBdry_split_capacities S q p red blue with ⟨R,rs,rp,bp⟩|⟨i,si,comparison⟩
    · have bound := fitBdry_partition_obstruction (List.Sublist.refl _) mem hu hv R rs rp bp
      change countGe A u+countGe B v ≤ (∑ K ∈ R,q K)+(∑ K ∈ S\R,p K)+1+_ at bound
      have r : (∑ K ∈ R,q K)≤∑ K ∈ R,cap K := sum_le_sum (fun K _ => le_max_left ..)
      have l : (∑ K ∈ S\R,p K)≤∑ K ∈ S\R,cap K := sum_le_sum (fun K _ => le_max_right ..)
      have whole := sum_sdiff rs (f:=cap)
      have nonneg := Nat.zero_le e
      omega
    · change countGe A u+countGe B v ≤ (∑ K ∈ S,cap K)+min (q i) (p i) at comparison
      have := highCap i si
      omega
  have step := fitBdry_tau_after_isolate (delIntEdgesList c.G c.Ks) c.X (u-1) (v-1)
  change _ ≤ tauAB c.H (u-1) (v-1)+c.X.card at step
  let gain (K : Finset (Fin c.N)) := wt K-cap K
  have balance : (∑ K ∈ S,gain K)+(∑ K ∈ S,cap K)=∑ K ∈ S,wt K := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun K hk => Nat.sub_add_cancel (fits K hk))
  have mass : (∑ K ∈ S,wt K)+c.X.card=c.Δ := by
    unfold S
    rw [List.sum_toFinset _ c.hnd]
    rfl
  have cost : layerW c.F h+(∑ K ∈ S,gain K) ≤ c.Δ+tauAB c.H (u-1) (v-1)+e := by omega
  exact cost

/-- For any mixed cell in the last four layers, allocating the components
to the two colors saves a quarter of the matching charge, after including
the available boundary bonus. -/
theorem fitBdry_high_mixed_saving {c : CaseIICtx} {j h u v : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K ∈ c.Ks, K.card ≤ w.K_star.card)
    (large : 53 ≤ c.D) (high : c.D ≤ h+3) (eq : u+v=h+1) (hu : 2≤u) (hv : 2≤v)
    {A B : List ℕ} (mem : (A,B) ∈ c.F) (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1) :
    4*layerW c.F h+max w.w_star (2*w.b_star-2) ≤
      4*(c.Δ+tauAB c.H (u-1) (v-1))+c.Bonus := by
  classical
  let S := c.Ks.toFinset
  let b (K : Finset (Fin c.N)) := bdryDef c.G c.D K
  let wt (K : Finset (Fin c.N)) := K.card/2
  let q (K : Finset (Fin c.N)) := (K.card+b K)/(u+1)
  let p (K : Finset (Fin c.N)) := (K.card+b K)/(v+1)
  let cap (K : Finset (Fin c.N)) := max (q K) (p K)
  let tight := u=2 ∨ v=2
  let e := (8*w.w_star+3)/(if tight then 150 else 78)
  have odd (K) (hk : K∈S) : K.card=2*wt K+1 := c.hodd K (List.mem_toFinset.mp hk)
  have degree (K) (hk : K∈S) : c.D≤2*wt K := by
    have := (c.hcomp K (List.mem_toFinset.mp hk)).hge
    have := odd K hk
    omega
  have boundary (K) (hk : K∈S) : 3*b K<c.D := (c.hK_bounds (List.mem_toFinset.mp hk)).1
  have qu (K) : (u+1)*q K ≤ K.card+b K := Nat.mul_div_le ..
  have pv (K) : (v+1)*p K ≤ K.card+b K := Nat.mul_div_le ..
  have three (K) (hk : K∈S) : 3*cap K≤2*wt K+1+b K := by
    have a := Nat.mul_le_mul_right (q K) (show 3≤u+1 by omega)
    have d := Nat.mul_le_mul_right (p K) (show 3≤v+1 by omega)
    have := qu K
    have := pv K
    have := odd K hk
    dsimp only [cap]
    omega
  have four (K) (hk : K∈S) (hi : ¬tight) : 4*cap K≤2*wt K+1+b K := by
    change ¬(u=2 ∨ v=2) at hi
    have a := Nat.mul_le_mul_right (q K) (show 4≤u+1 by omega)
    have d := Nat.mul_le_mul_right (p K) (show 4≤v+1 by omega)
    have := qu K
    have := pv K
    have := odd K hk
    dsimp only [cap]
    omega
  have fits (K) (hk : K∈S) : cap K ≤ wt K := by
    have := three K hk
    have := boundary K hk
    have := degree K hk
    omega
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have ds : c.D ≤ 2*w.w_star := degree _ star
  have highCap (K) (hk : K∈S) : min (q K) (p K) ≤ e := by
    have weight := maximal K (List.mem_toFinset.mp hk)
    rw [w.hK_card] at weight
    have bd := boundary K hk
    by_cases isTight : tight
    · have s : u=2 ∨ v=2 := isTight
      have tt : max (u+1) (v+1) ≥ 50 := by omega
      dsimp only [e]
      rw [if_pos isTight]
      rcases le_max_iff.mp tt with l|l
      · have m := Nat.mul_le_mul_right (q K) l
        have := qu K
        omega
      · have m := Nat.mul_le_mul_right (p K) l
        have := pv K
        omega
    simp only [e,if_neg isTight]
    by_cases tall : 25≤u
    · have m := Nat.mul_le_mul_right (q K) (show 26≤u+1 by omega)
      have z := qu K
      omega
    · have m := Nat.mul_le_mul_right (p K) (show 26≤v+1 by omega)
      have z := pv K
      omega
  let gain (K : Finset (Fin c.N)) := wt K-cap K
  have cost : layerW c.F h+(∑ K ∈ S,gain K) ≤ c.Δ+tauAB c.H (u-1) (v-1)+e :=
    fitBdry_component_allocation hu hv mem red blue width (fun K hk =>
      (highCap K (List.mem_toFinset.mpr hk)).trans (Nat.le_succ e))
  have bonus : w.b_star≤c.Bonus := top.hbdry_bonus _ w.hK
  have hbs : 3*w.b_star<c.D := boundary _ star
  have most : (if tight then 150 else 78)*e≤8*w.w_star+3 := Nat.mul_div_le ..
  have sc : 3*cap w.K_star≤2*w.w_star+1+w.b_star := three _ star
  have sg : gain w.K_star+cap w.K_star=w.w_star := Nat.sub_add_cancel (fits _ star)
  by_cases pos : 0<w.b_star
  · have rest : (S.erase w.K_star).Nonempty := by
      by_contra missing
      have card := card_erase_add_one star
      rw [not_nonempty_iff_eq_empty.mp missing,card_empty] at card
      have one : c.Ks.length=1 := by simpa [S,List.toFinset_card_of_nodup c.hnd] using card.symm
      have z := fitBdry_single_boundary_zero top w one
      omega
    obtain ⟨L,hl⟩ := rest
    obtain ⟨ne,ls⟩ := mem_erase.mp hl
    have pair : ({L,w.K_star} : Finset _) ⊆ S := insert_subset ls (singleton_subset_iff.mpr star)
    have two := sum_le_sum_of_subset_of_nonneg (f:=gain) pair (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using ne),sum_singleton] at two
    have lg := Nat.sub_add_cancel (fits L ls)
    change gain L+cap L=wt L at lg
    have dl := degree L ls
    have bl := boundary L ls
    have threeL := three L ls
    by_cases hi : tight
    · rw [if_pos hi] at most
      omega
    · rw [if_neg hi] at most
      have cs := four _ star hi
      change 4*cap w.K_star≤2*w.w_star+1+w.b_star at cs
      have cl := four _ ls hi
      omega
  · have alone := single_le_sum (s:=S) (f:=gain) (fun _ _ => Nat.zero_le _) star
    by_cases hi : tight
    · rw [if_pos hi] at most
      omega
    · rw [if_neg hi] at most
      have cs := four _ star hi
      change 4*cap w.K_star≤2*w.w_star+1+w.b_star at cs
      omega

end Erdos561
