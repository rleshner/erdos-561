module

public import Erdos561.Gap2.CaseII.Gap2CaseIIRemW
public import Erdos561.Gap3.Leaf3.Gap3Leaf3Common
import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Fib.Basic

public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos561

private lemma cover_subset_sums {ι : Type*} [DecidableEq ι] (f : ι → ℕ) (r : ℕ)
    (T : Finset ι)
    (hnext : ∀ i ∈ T, f i ≤ r + (∑ j ∈ T.filter (fun j => f j < f i), f j) + 1)
    (t : ℕ) (ht : t ≤ (∑ j ∈ T, f j) + r) :
    ∃ U ⊆ T, (∑ j ∈ U, f j) ≤ t ∧ t ≤ (∑ j ∈ U, f j) + r := by
  classical
  induction T using Finset.strongInduction generalizing t with
  | H T ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image T f hT
      have hsmall (j : ι) (hj : j ∈ T) :
          (T.erase i).filter (fun x => f x < f j) = T.filter (fun x => f x < f j) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
        · rintro ⟨hx, hlt⟩
          exact ⟨⟨fun heq => (not_lt_of_ge (hmax j hj)) (heq ▸ hlt), hx⟩, hlt⟩
      have hnext' (j) (hj : j ∈ T.erase i) := (hsmall j (Finset.mem_of_mem_erase hj)).symm ▸
        hnext j (Finset.mem_of_mem_erase hj)
      have hsplit := Finset.add_sum_erase T f hi
      have hcover := ih (T.erase i) (Finset.erase_ssubset hi) hnext'
      by_cases hfit : f i ≤ t
      · obtain ⟨U, hU, hlo, hhi⟩ := hcover (t - f i) (by omega)
        have hiU : i ∉ U := fun h => Finset.notMem_erase i T (hU h)
        exact ⟨insert i U, Finset.insert_subset hi (hU.trans (Finset.erase_subset i T)),
          by rw [Finset.sum_insert hiU]; omega, by rw [Finset.sum_insert hiU]; omega⟩
      · have hsum := Finset.sum_le_sum_of_subset (f := f)
              (Finset.filter_subset (fun x => f x < f i) (T.erase i))
        rw [hsmall i hi] at hsum
        have hbound := hnext i hi
        obtain ⟨U, hU, hlo, hhi⟩ := hcover t (by omega)
        exact ⟨U, hU.trans (Finset.erase_subset i T), hlo, hhi⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst T
      exact ⟨∅, Finset.Subset.rfl, by simp only [Finset.sum_empty, Nat.zero_le], ht⟩

/-- Every source that leaves both lists nonempty lies in a consecutive run.
The run can end where one list has at most one star, or have span at least `p`. -/
@[expose]
def SourceRuns (n m : List ℕ) (d : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  ∀ x ∈ S, x < n.length → d-x < m.length →
    ∃ l u, x ∈ Icc l u ∧ Icc l u ⊆ S ∧
      (m.length ≤ d-l+1 ∨ n.length ≤ u+1 ∨ p ≤ u-l)

/-- A single finite span tests whether every live source shift belongs to a run
reaching an end. No interval inside S can have span greater than d. -/
theorem sourceRuns_iff_terminal {n m : List ℕ} {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) :
    (∀ p, SourceRuns n m d S p) ↔ SourceRuns n m d S (d+1) := by
  refine ⟨fun h => h _, ?_⟩
  intro terminal p x hx xr xb
  obtain ⟨l,u,inside,sub,ends⟩ := terminal x hx xr xb
  have lu := mem_Icc.mp inside
  have ud := hS u (sub (mem_Icc.mpr ⟨by omega,le_rfl⟩))
  exact ⟨l,u,inside,sub,by rcases ends with left | right | wide <;> omega⟩

/-- At a run reaching an end of a list, assigning all components one color
suffices. In an interior run its span combines with the attainable subset sums.
Only shifts leaving both lists nonempty enter the family. -/
theorem shiftFam_eq_full_of_source_runs {N : ℕ} {n m : List ℕ} {d k : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) {p : ℕ} (runs : SourceRuns n m d S p)
    (Ks : List (Finset (Fin N))) (nd : Ks.Nodup) (X : Finset (Fin N))
    (step : ∀ K ∈ Ks, K.card/2 ≤ X.card+p+
      (∑ J ∈ Ks.toFinset.filter (fun J => J.card/2 < K.card/2), J.card/2)+1) :
    let Δ := (Ks.map (fun K => K.card/2)).sum+X.card
    shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) k =
      shiftFam n m (d+Δ) (finsetAdd S (range (Δ+1))) k := by
  classical
  let f := fun K : Finset (Fin N) => K.card/2
  let Δ := (Ks.map f).sum+X.card
  have total : (∑ J ∈ Ks.toFinset, f J) = (Ks.map f).sum := List.sum_toFinset _ nd
  have zero : 0 ∈ achievableSet Ks X := mem_achievableSet_iff.mpr ⟨∅,empty_subset _,0,Nat.zero_le _,by simp⟩
  have full : Δ ∈ achievableSet Ks X :=
    mem_achievableSet_iff.mpr ⟨Ks.toFinset,Subset.rfl,X.card,le_rfl,congrArg (· + X.card) total⟩
  ext ab
  constructor
  · intro hm
    obtain ⟨alive,z,hz,c,hc,ha,hb⟩ := mem_shiftFam_iff.mp hm
    obtain ⟨x,hx,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hz
    exact mem_shiftFam_iff.mpr ⟨alive,_,mem_finsetAdd_iff.mpr ⟨x,hx,j,mem_range.mpr
      (Nat.lt_succ_of_le (achievableSet_le_delta nd hj)),rfl⟩,c,hc,ha,hb⟩
  · intro hm
    obtain ⟨alive,z,hz,c,hc,ha,hb⟩ := mem_shiftFam_iff.mp hm
    refine mem_shiftFam_iff.mpr ⟨alive,z,?_,c,hc,ha,hb⟩
    have red := dropSeqIter_length_le (n.drop z) c
    have blue := dropSeqIter_length_le (m.drop (d+Δ-z)) (k-c)
    rw [←ha,List.length_drop] at red
    rw [←hb,List.length_drop] at blue
    have redpos := List.length_pos_iff.mpr alive.1
    have bluepos := List.length_pos_iff.mpr alive.2
    obtain ⟨x,hx,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hz
    have bound : j ≤ Δ := Nat.le_of_lt_succ (mem_range.mp hj)
    have xd := hS x hx
    obtain ⟨l,u,atx,sub,left | right | span⟩ := runs x hx (by omega) (by omega)
    · obtain ⟨xl,xu⟩ := mem_Icc.mp atx
      exact mem_finsetAdd_iff.mpr ⟨x+j-Δ,sub (mem_Icc.mpr ⟨by omega,by omega⟩),Δ,full,by omega⟩
    · obtain ⟨xl,xu⟩ := mem_Icc.mp atx
      exact mem_finsetAdd_iff.mpr ⟨x+j,sub (mem_Icc.mpr ⟨by omega,by omega⟩),0,zero,by omega⟩
    · obtain ⟨xl,xu⟩ := mem_Icc.mp atx
      have next (K) (hk : K ∈ Ks.toFinset) :
          f K ≤ X.card+(u-l)+(∑ J ∈ Ks.toFinset.filter (fun J => f J < f K), f J)+1 := by
        have h := step K (List.mem_toFinset.mp hk)
        change f K ≤ X.card+p+(∑ J ∈ Ks.toFinset.filter (fun J => f J < f K), f J)+1 at h
        omega
      obtain ⟨B,hB,lo,hi⟩ := cover_subset_sums f (X.card+(u-l)) Ks.toFinset next (x+j-l)
        (by rw [total]; dsimp only [Δ] at bound; omega)
      let b := ∑ K ∈ B, f K
      let a := min (u-l) (x+j-l-b)
      change b ≤ x+j-l at lo
      change x+j-l ≤ b+(X.card+(u-l)) at hi
      have ha : l+a ∈ S := sub (mem_Icc.mpr ⟨by omega,by dsimp only [a]; omega⟩)
      have unit : x+j-l-b-a ≤ X.card := by dsimp only [a]; omega
      have achieved : b+(x+j-l-b-a) ∈ achievableSet Ks X :=
        mem_achievableSet_iff.mpr ⟨B,hB,_,unit,rfl⟩
      exact mem_finsetAdd_iff.mpr ⟨_,ha,_,achieved,by dsimp only [a]; omega⟩

private lemma split_of_sorted_weights {N : ℕ} (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (X : Finset (Fin N)) (g : ℕ)
    (hnext : ∀ K ∈ Ks, K.card / 2 ≤ X.card + g +
      (∑ J ∈ Ks.toFinset.filter (fun J => J.card / 2 < K.card / 2), J.card / 2) + 1)
    {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hwidth : (Ks.map (fun K => K.card / 2)).sum + X.card + g + 2 ≤ A + B) :
    ∃ y ∈ achievableSet Ks X, y < A ∧ (Ks.map (fun K => K.card / 2)).sum + X.card - y < B := by
  classical
  let w := fun K : Finset (Fin N) => K.card / 2
  let total := (Ks.map w).sum
  have hsum : ∑ J ∈ Ks.toFinset, w J = total := List.sum_toFinset _ hnd
  let t := min (A - 1) (total + X.card + g)
  obtain ⟨U, hU, hlo, hhi⟩ := cover_subset_sums w (X.card + g) Ks.toFinset
    (fun K hK => hnext K (List.mem_toFinset.mp hK)) t (by rw [hsum]; dsimp only [t]; omega)
  let b := ∑ J ∈ U, w J
  change b ≤ t at hlo
  change t ≤ b + (X.card + g) at hhi
  change total + X.card + g + 2 ≤ A + B at hwidth
  refine ⟨b + min (t - b) X.card, mem_achievableSet_iff.mpr
    ⟨U, hU, _, min_le_right _ _, rfl⟩, ?_, ?_⟩
  · dsimp only [t] at hlo ⊢; omega
  · change total + X.card - (b + min (t - b) X.card) < B
    dsimp only [t] at hlo hhi ⊢; omega

/-- A trapped layer forces one component weight to exceed the sum of all smaller weights,
the unit offsets, and the layer's excess width. -/
theorem component_weight_of_trapped_layer {N : ℕ} {n m : List ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) {d k h g : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (X : Finset (Fin N))
    (hh : 1 ≤ h)
    (hwidth : (Ks.map (fun K => K.card / 2)).sum + X.card + g <
      layerW (shiftFam n m d S k) h)
    (htrap : (Ks.map (fun K => K.card / 2)).sum + X.card +
      layerW (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) k) h < layerW (shiftFam n m d S k) h) :
    ∃ K ∈ Ks, X.card + g + (∑ J ∈ Ks.toFinset.filter (fun J => J.card / 2 < K.card / 2),
      J.card / 2) + 1 < K.card / 2 := by
  classical
  by_contra! hnext
  let Δ := (Ks.map (fun K => K.card / 2)).sum + X.card
  change Δ + g < _ at hwidth
  change Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) k) h < _ at htrap
  obtain ⟨x, hx, u, v, hu, hv, huv, hxA, hxB, heq⟩ :=
    layerW_shiftFam_achieved_UV hn hm hS hh (by omega : 1 ≤ layerW (shiftFam n m d S k) h)
  have hxd := hS x hx
  obtain ⟨y, hy, hyA, hyB⟩ := split_of_sorted_weights Ks hnd X g hnext
    (A := countGe n u - x) (B := countGe m v - (d - x)) (by omega) (by omega) (by change Δ + g + 2 ≤ _; omega)
  have hyΔ : y ≤ Δ := achievableSet_le_delta hnd hy
  change Δ - y < _ at hyB
  have hS' (z) (hz : z ∈ finsetAdd S (achievableSet Ks X)) : z ≤ d + Δ := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_finsetAdd_iff.mp hz
    exact Nat.add_le_add (hS a ha) (achievableSet_le_delta hnd hb)
  have hpost := layerW_shiftFam_ge_of_UV hn hm hS' (mem_finsetAdd_iff.mpr ⟨x, hx, y, hy, rfl⟩)
    hh hu hv huv (by omega) (by omega)
  omega

abbrev prefixMass {N : ℕ} (L : List (Finset (Fin N))) :=
  (L.map (fun K => K.card / 2)).sum

noncomputable abbrev prefixCredit {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (L : List (Finset (Fin N))) :=
  (L.map (fun K => (D - bdryDef G D K) / 2)).sum

/-- If an eligible extraction fails to close the edge bound, one width falls strictly
between its total shift and that shift plus its maximum component weight. -/
theorem exists_layer_in_prefix_band {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks L : List (Finset (Fin N))} (hnd : L.Nodup) (hdisj : L.Pairwise Disjoint)
    (hsub : ∀ K ∈ L, K ∈ Ks) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hL : L ≠ []) {M : ℕ} (hM : ∀ K ∈ L, K.card / 2 ≤ M)
    (hbudget : layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D L)
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    ∃ h ∈ Icc 1 D, prefixMass L + X.card < layerW (shiftFam n m d S 0) h ∧
      layerW (shiftFam n m d S 0) h < prefixMass L + X.card + M := by
  have hcompL (K) (hK : K ∈ L) := hcomp K (hsub K hK)
  have hw : L.map (fun K => (K.card - 1) / 2) = L.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcompL K hK); omega
  obtain ⟨K, hK⟩ := List.exists_mem_of_ne_nil L hL
  have hKl := List.le_sum_of_mem (List.mem_map_of_mem (f := fun K : Finset (Fin N) => K.card/2) hK)
  have hKge := (hcompL K hK).hge
  have hMpos := hM K hK
  have hlt := targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd hcompL (X := X) (by rw [hw]; omega)
  by_contra! hnone
  apply hfail
  apply selective_drop_IH_close hD hn hm hS hG hell hIH hnd hdisj hsub hcomp heX hbudget _ hlt
  intro h hh
  rw [hw]
  by_contra! htrap
  have hΔlt : prefixMass L + X.card < layerW (shiftFam n m d S 0) h :=
    lt_of_le_of_lt (Nat.le_add_right _ _) htrap
  have hhi := hnone h hh hΔlt
  obtain ⟨J, hJ, hbig⟩ := component_weight_of_trapped_layer hn hm hS L hnd X (mem_Icc.mp hh).1
    (g := M - 1) (by change prefixMass L + X.card + (M - 1) < _; omega) htrap
  have := hM J hJ
  omega

/-- When D is the only layer below the full shift, the two longest proper prefixes
cannot both pay for the top layer and fail to close. -/
theorem gap3_close_of_two_erased_prefixes {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    {A B : Finset (Fin N)} (hA : A ∈ Ks) (hAmax : ∀ K ∈ Ks, K.card / 2 ≤ A.card / 2)
    (hB : B ∈ Ks.erase A) (hBmax : ∀ K ∈ Ks.erase A, K.card / 2 ≤ B.card / 2)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hbudget : layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D ((Ks.erase A).erase B))
    (hJ : ∀ h ∈ Icc 1 D, layerW (shiftFam n m d S 0) h < prefixMass Ks + X.card → h = D) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let L := Ks.erase A
  let R := L.erase B
  have hpA := List.perm_cons_erase hA
  have hpB := List.perm_cons_erase hB
  have hsumA : prefixMass Ks = A.card / 2 + prefixMass L :=
    (hpA.map (fun K => K.card / 2)).sum_eq
  have hsumB : prefixMass L = B.card / 2 + prefixMass R :=
    (hpB.map (fun K => K.card / 2)).sum_eq
  have hcredit : prefixCredit G D L = (D - bdryDef G D B) / 2 + prefixCredit G D R :=
    (hpB.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
  change layerW _ (D+1) ≤ prefixCredit G D R at hbudget
  have hR : R ≠ [] := by intro he; simp only [he, prefixCredit, List.map_nil, List.sum_nil] at hbudget; omega
  have hL : L ≠ [] := List.ne_nil_of_mem hB
  have hLd : L.Pairwise Disjoint := hdisj.sublist (List.erase_sublist ..)
  have hRd : R.Pairwise Disjoint := hLd.sublist (List.erase_sublist ..)
  have hBL : B.card / 2 ≤ A.card / 2 := hAmax B (List.mem_of_mem_erase hB)
  by_contra hfail
  obtain ⟨i, hi, hlo, hhi⟩ := exists_layer_in_prefix_band hD hn hm hS hG hell hIH
    (L := L) (hnd.erase A) hLd (fun _ hK => List.mem_of_mem_erase hK) hcomp heX
    hL hBmax (by omega) hfail
  obtain ⟨j, hj, jlo, jhi⟩ := exists_layer_in_prefix_band hD hn hm hS hG hell hIH
    (L := R) ((hnd.erase A).erase B) hRd (fun _ hK => List.mem_of_mem_erase (List.mem_of_mem_erase hK))
    hcomp heX hR (fun K hK => hBmax K (List.mem_of_mem_erase hK)) hbudget hfail
  have hiD := hJ i hi (by omega)
  have hjD := hJ j hj (by omega)
  rw [hiD] at hlo
  rw [hjD] at jhi
  omega

private lemma length_le_prefix_credit {N D : ℕ} (hD : 2 ≤ D) {G : SimpleGraph (Fin N)}
    (L : List (Finset (Fin N))) (hcomp : ∀ K ∈ L, OddDegDComp G D K) :
    L.length ≤ prefixCredit G D L := by
  induction L with
  | nil => exact le_rfl
  | cons K L ih =>
    have hK := (hcomp K (List.mem_cons_self ..)).hb_le
    have htail := ih (fun J hJ => hcomp J (List.mem_cons_of_mem K hJ))
    change L.length + 1 ≤ (D - bdryDef G D K) / 2 + prefixCredit G D L
    omega

/-- The singleton-low-layer branch closes outright for top width at least three or at least
four original components. -/
theorem gap3_single_low_layer_close {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hE : D * layerW (shiftFam n m d S 0) (D+1) ≤ 2 * prefixCredit G D Ks)
    (hsize : 3 ≤ layerW (shiftFam n m d S 0) (D+1) ∨ 4 ≤ Ks.length)
    (hJ : (Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) = {D}) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let W := layerW (shiftFam n m d S 0) (D+1)
  change D * W ≤ 2 * prefixCredit G D Ks at hE
  change 3 ≤ W ∨ 4 ≤ Ks.length at hsize
  have hlen : W ≤ Ks.length := Nat.le_of_mul_le_mul_left (hE.trans
    (two_mul_econst_le_D_mul_len G D Ks)) (by omega : 0 < D)
  have hlen3 : 3 ≤ Ks.length := by omega
  obtain ⟨A, hA, hAmax⟩ := exists_max_mem Ks (by intro he; subst Ks; simp only [List.length_nil] at hlen3; omega)
    (fun K => K.card / 2)
  let L := Ks.erase A
  have hpA := List.perm_cons_erase hA
  have hlenA : Ks.length = L.length + 1 := hpA.length_eq
  obtain ⟨B, hB, hBmax⟩ := exists_max_mem L (by intro he; rw [he] at hlenA; simp only [List.length_nil] at hlenA; omega)
    (fun K => K.card / 2)
  let R := L.erase B
  have hpB := List.perm_cons_erase hB
  have hlenB : L.length = R.length + 1 := hpB.length_eq
  have hbudget : W ≤ prefixCredit G D R := by
    by_cases h3 : 3 ≤ W
    · have heA : prefixCredit G D Ks = (D - bdryDef G D A) / 2 + prefixCredit G D L :=
        (hpA.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
      have heB : prefixCredit G D L = (D - bdryDef G D B) / 2 + prefixCredit G D R :=
        (hpB.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
      have hmul : D * (W - 2) + 2 * D = D * W := by
        rw [mul_comm 2 D, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hfive := Nat.mul_le_mul_right (W - 2) hD
      omega
    · have heR := length_le_prefix_credit (by omega : 2 ≤ D) R
          (fun K hK => hcomp K (List.mem_of_mem_erase (List.mem_of_mem_erase hK)))
      omega
  have hw : Ks.map (fun K => (K.card - 1) / 2) = Ks.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  rw [hw] at hJ
  apply gap3_close_of_two_erased_prefixes (by omega) hn hm hS hG hell hIH hnd hdisj hcomp heX
    hA hAmax hB hBmax hW hbudget
  intro h hh hl
  exact Finset.mem_singleton.mp (hJ ▸ Finset.mem_filter.mpr ⟨hh, hl⟩)

/-- Each affordable successive erasure of a heaviest component forces a distinct
layer below the full shift in a counterexample. Either the number of components
or the total credit suffices to certify that all the erasures are affordable. -/
theorem gap3_count_low_layers_sublist {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    {P : List (Finset (Fin N))} (hP : P.Sublist Ks) (t : ℕ)
    (hcost : layerW (shiftFam n m d S 0) (D+1) + t ≤ P.length ∨
      2 * layerW (shiftFam n m d S 0) (D+1) + D * t ≤ 2 * prefixCredit G D P) :
    t ≤ ((Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
      (P.map (fun K => (K.card - 1) / 2)).sum + X.card)).card := by
  let W := layerW (shiftFam n m d S 0) (D+1)
  let low (s : ℕ) := (Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h < s)
  have step (k) (L : List (Finset (Fin N))) (hsub : L.Sublist Ks)
      (hc : W + k ≤ L.length ∨ 2 * W + D * k ≤ 2 * prefixCredit G D L) :
      k ≤ (low (prefixMass L + X.card)).card := by
    induction k generalizing L with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hL : L ≠ [] := by
        intro he
        simp only [he, List.length_nil, prefixCredit, List.map_nil, List.sum_nil, Nat.mul_zero,
          Nat.mul_succ] at hc
        change 1 ≤ W at hW
        omega
      obtain ⟨A, hA, hmax⟩ := exists_max_mem L hL (fun K => K.card / 2)
      let R := L.erase A
      have hperm := List.perm_cons_erase hA
      have hrlen : L.length = R.length + 1 := hperm.length_eq
      have hmass : prefixMass L = A.card / 2 + prefixMass R :=
        (hperm.map (fun K => K.card / 2)).sum_eq
      have hcredit : prefixCredit G D L = (D - bdryDef G D A) / 2 + prefixCredit G D R :=
        (hperm.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
      have hRsub : R.Sublist Ks := (List.erase_sublist ..).trans hsub
      have hcR : W + k ≤ R.length ∨ 2 * W + D * k ≤ 2 * prefixCredit G D R := by
        rcases hc with hl | he
        · exact Or.inl (by omega)
        · rw [Nat.mul_succ] at he
          exact Or.inr (by omega)
      have hrec := ih R hRsub hcR
      have hRbudget : W ≤ prefixCredit G D R := by
        rcases hcR with hl | he
        · have := length_le_prefix_credit (by omega : 2 ≤ D) R (fun C hC => hcomp C (hRsub.subset hC))
          omega
        · omega
      have hR : R ≠ [] := by
        intro he
        simp only [he, prefixCredit, List.map_nil, List.sum_nil] at hRbudget
        change 1 ≤ W at hW
        omega
      obtain ⟨i, hi, hlow, hhigh⟩ := exists_layer_in_prefix_band (by omega) hn hm hS hG hell hIH
        (hnd.sublist hRsub) (hdisj.sublist hRsub) (fun _ h => hRsub.subset h) hcomp heX hR
        (fun C hC => hmax C (List.mem_of_mem_erase hC)) hRbudget hfail
      have hout : i ∉ low (prefixMass R + X.card) :=
        fun h => (Nat.not_lt_of_ge hlow.le) (Finset.mem_filter.mp h).2
      have hinc : insert i (low (prefixMass R + X.card)) ⊆ low (prefixMass L + X.card) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with heq | hprev
        · subst j
          exact Finset.mem_filter.mpr ⟨hi, by omega⟩
        · obtain ⟨hjD, hjlt⟩ := Finset.mem_filter.mp hprev
          exact Finset.mem_filter.mpr ⟨hjD, by omega⟩
      have hnum := Finset.card_le_card hinc
      rw [Finset.card_insert_of_notMem hout] at hnum
      omega
  have hw : P.map (fun K => (K.card - 1) / 2) = P.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K (hP.subset hK)); omega
  rw [hw]
  exact step t P hP hcost

theorem gap3_count_low_layers {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    (t : ℕ)
    (hcost : layerW (shiftFam n m d S 0) (D+1) + t ≤ Ks.length ∨
      2 * layerW (shiftFam n m d S 0) (D+1) + D * t ≤ 2 * prefixCredit G D Ks) :
    t ≤ ((Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)).card :=
  gap3_count_low_layers_sublist (by omega) hn hm hS hG hell hIH hnd hdisj hcomp heX hW hfail
    (List.Sublist.refl _) t hcost

/-- If enough components remain after removing A and one largest remaining
component, the last width is strictly below the shift after removing A. -/
theorem gap3_last_width_lt_erased {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    {A : Finset (Fin N)} (hA : A ∈ Ks)
    (hlen : layerW (shiftFam n m d S 0) (D+1) + 2 ≤ Ks.length) :
    layerW (shiftFam n m d S 0) D <
      ((Ks.erase A).map (fun K => (K.card - 1) / 2)).sum + X.card := by
  let L := Ks.erase A
  have hLlen : Ks.length = L.length + 1 := (List.perm_cons_erase hA).length_eq
  have hL : L ≠ [] := by intro h; rw [h] at hLlen; simp only [List.length_nil] at hLlen; omega
  obtain ⟨B,hB,hmax⟩ := exists_max_mem L hL (fun K => K.card / 2)
  let R := L.erase B
  have hperm := List.perm_cons_erase hB
  have hRlen : L.length = R.length + 1 := hperm.length_eq
  have hmass : prefixMass L = B.card / 2 + prefixMass R := (hperm.map (fun K => K.card / 2)).sum_eq
  have hR : R ≠ [] := by intro h; rw [h] at hRlen; simp only [List.length_nil] at hRlen; omega
  have hLsub : L.Sublist Ks := List.erase_sublist ..
  have hRsub : R.Sublist Ks := (List.erase_sublist ..).trans hLsub
  have hpay := length_le_prefix_credit (by omega : 2 ≤ D) R (fun C hC => hcomp C (hRsub.subset hC))
  obtain ⟨i, hi, _, hhi⟩ := exists_layer_in_prefix_band (by omega) hn hm hS hG hell hIH
    (hnd.sublist hRsub) (hdisj.sublist hRsub) (fun _ h => hRsub.subset h) hcomp heX hR
    (fun C hC => hmax C (List.mem_of_mem_erase hC))
    (show layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D R by omega) hfail
  have hwidth := layerW_antitone_h (shiftFam n m d S 0) (mem_Icc.mp hi).2
  have hw : L.map (fun K => (K.card - 1) / 2) = L.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K (hLsub.subset hK)); omega
  change layerW _ D < (L.map _).sum + X.card
  rw [hw]
  change layerW _ D < prefixMass L + X.card
  omega

/-- The number of trapped heights that can be paid from the available
components or their extraction credit. -/
@[expose]
def ExtractionTrapBudget {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (n m : List ℕ)
    (d : ℕ) (S : Finset ℕ) (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) : Prop :=
  let F := shiftFam n m d S 0
  let W := layerW F (D+1)
  let Δ := (Ks.map (fun K => (K.card-1)/2)).sum+X.card
  let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0)
  let T := (Icc 1 D).filter (fun h => Δ+post h < layerW F h)
  let s := min T.card (D/2)
  W+s+1 ≤ Ks.length ∨ 2*W+D*(s+1) ≤ 2*prefixCredit G D Ks

/-- The internal edge credit of a selected list, together with the unit offsets
in `X`, covers the change of the full target. -/
def extractionPays {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (n m : List ℕ) (d : ℕ)
    (S : Finset ℕ) (X : Finset (Fin N)) (P : List (Finset (Fin N))) : Prop :=
  let Δ := prefixMass P+X.card
  targetLFam (shiftFam n m d S 0) ≤ D*Δ+prefixCredit G D P+
    targetLFam (shiftFam n m (d+Δ) (finsetAdd S (achievableSet P X)) 0)

/-- If an affordable prefix fails, the trapped heights must outnumber
the lower heights that each save at least one maximum component weight. -/
private theorem prefix_traps_outnumber_low {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {P : List (Finset (Fin N))} (hnd : P.Nodup) {X : Finset (Fin N)}
    (pay : layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D P)
    (fail : ¬ extractionPays G D n m d S X P)
    {w lo : ℕ} (hmax : ∀ K ∈ P, K.card/2 ≤ w) (hlo : lo+w ≤ prefixMass P+X.card) :
    let F := shiftFam n m d S 0
    let Δ := prefixMass P+X.card
    let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet P X)) 0)
    let T := (Icc 1 D).filter (fun h => Δ+post h < layerW F h)
    ((Icc 1 D).filter (fun h => layerW F h < lo)).card < T.card ∧
      ∀ h ∈ T, layerW F h < Δ+w := by
  classical
  let F := shiftFam n m d S 0
  let Δ := prefixMass P+X.card
  let J := (Icc 1 D).filter (fun h => layerW F h < lo)
  let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet P X)) 0)
  let T := (Icc 1 D).filter (fun h => Δ+post h < layerW F h)
  change lo+w ≤ Δ at hlo
  change J.card < T.card ∧ ∀ h ∈ T, layerW F h < Δ+w
  have narrow (h : ℕ) (ht : h ∈ T) : layerW F h < Δ+w := by
    obtain ⟨hh,trap⟩ := mem_filter.mp ht
    by_contra! wide
    have hwide : Δ+(w-1) < layerW F h := by omega
    obtain ⟨C,hC,hbad⟩ := component_weight_of_trapped_layer hn hm hS P hnd X
      (mem_Icc.mp hh).1 hwide trap
    have := hmax C hC
    omega
  refine ⟨?_, narrow⟩
  by_contra! hle
  apply fail
  have row (h : ℕ) (hh : h ∈ Icc 1 D) :
      layerW F h + (if h ∈ J then w else 0) ≤
        (Δ+post h) + (if h ∈ T then w else 0) := by
    by_cases lowrow : h ∈ J
    · have hl := (mem_filter.mp lowrow).2
      simp only [if_pos lowrow]
      omega
    simp only [if_neg lowrow, add_zero]
    by_cases hr : h ∈ T
    · have hl := narrow h hr
      simp only [if_pos hr]
      omega
    · have hn : layerW F h ≤ Δ+post h := by
        by_contra! ht
        exact hr (mem_filter.mpr ⟨hh,ht⟩)
      simpa only [if_neg hr,add_zero] using hn
  have tally (U : Finset ℕ) (hu : U ⊆ Icc 1 D) :
      (∑ h ∈ Icc 1 D, if h ∈ U then w else 0) = U.card*w := by
    rw [←sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hu, sum_const, smul_eq_mul]
  have total := Finset.sum_le_sum row
  rw [sum_add_distrib, sum_add_distrib, tally _ (filter_subset ..), tally _ (filter_subset ..)] at total
  change (∑ h ∈ Icc 1 D, layerW F h) + J.card*w ≤
    (∑ h ∈ Icc 1 D, (Δ+post h)) + T.card*w at total
  have matched := Nat.mul_le_mul_right w hle
  have drop : (∑ h ∈ Icc 1 D, layerW F h) ≤ ∑ h ∈ Icc 1 D, (Δ+post h) := by omega
  rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at drop
  have pre := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  rw [sum_Icc_succ_top (by omega)] at pre
  change targetLFam F = (∑ h ∈ Icc 1 D,layerW F h)+layerW F (D+1) at pre
  have saved := sum_layerW_Icc_le_targetLFam_l3
    (isValidFam_shiftFam hn hm (d+Δ) (finsetAdd S (achievableSet P X)) 0) D
  change (∑ h ∈ Icc 1 D,post h) ≤ _ at saved
  change layerW F (D+1) ≤ prefixCredit G D P at pay
  change targetLFam F ≤ D*Δ+prefixCredit G D P+
    targetLFam (shiftFam n m (d+Δ) (finsetAdd S (achievableSet P X)) 0)
  omega

/-- Each affordable erasure after a largest component gives a distinct height
saving its full weight. Pair these savings with the excesses of trapped heights. -/
theorem extraction_close_of_trap_budget {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (heK : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card-1)/2)).sum +
      prefixCredit G D Ks + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWpos : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hpay : layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D Ks)
    (hbudget : ExtractionTrapBudget G D n m d S Ks X) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  let W := layerW F (D+1)
  let Δ := (Ks.map (fun K => (K.card-1)/2)).sum+X.card
  let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0)
  let T := (Icc 1 D).filter (fun h => Δ+post h < layerW F h)
  let s := min T.card (D/2)
  change W+s+1 ≤ Ks.length ∨ 2*W+D*(s+1) ≤ 2*prefixCredit G D Ks at hbudget
  change 1 ≤ W at hWpos
  change W ≤ _ at hpay
  change targetLFam F ≤ _
  by_contra fail
  have hne : Ks ≠ [] := by intro he; simp [prefixCredit,he] at hpay; omega
  obtain ⟨A,hA,hmax⟩ := exists_max_mem Ks hne (fun K => K.card/2)
  let w := A.card/2
  let L := Ks.erase A
  have hl : Ks.length = L.length+1 := (List.perm_cons_erase hA).length_eq
  have he : prefixCredit G D Ks = (D-bdryDef G D A)/2 + prefixCredit G D L :=
    ((List.perm_cons_erase hA).map (fun K => (D-bdryDef G D K)/2)).sum_eq
  have hcost : W+s ≤ L.length ∨ 2*W+D*s ≤ 2*prefixCredit G D L := by
    rcases hbudget with hb | hb
    · exact Or.inl (by omega)
    · rw [Nat.mul_succ] at hb
      exact Or.inr (by omega)
  let base := (L.map (fun K => (K.card-1)/2)).sum+X.card
  let J := (Icc 1 D).filter (fun h => layerW F h < base)
  have hJ : s ≤ J.card := gap3_count_low_layers_sublist hD hn hm hS hG hell hIH hnd hd hc heX
    hWpos fail (List.erase_sublist ..) s hcost
  have hmass := ((List.perm_cons_erase hA).map (fun K => (K.card-1)/2)).sum_eq
  have hodd := oddDegDComp_card_eq (hc A hA)
  have hwA : (A.card-1)/2 = w := by dsimp only [w]; omega
  have hΔ : Δ = base+w := by
    simp only [List.map_cons, List.sum_cons, hwA] at hmass
    dsimp only [Δ, base,L]; omega
  have hdis : Disjoint T J := Finset.disjoint_left.mpr fun h ht hj => by
    have ht' := (mem_filter.mp ht).2
    have hj' := (mem_filter.mp hj).2
    omega
  have hsub : L.Sublist Ks := List.erase_sublist ..
  have hEL : W ≤ prefixCredit G D L := by
    rcases hcost with h | h
    · have hlen := length_le_prefix_credit (by omega : 2 ≤ D) L (fun K hK => hc K (hsub.subset hK))
      omega
    · omega
  have hLne : L ≠ [] := by intro h; simp [h, prefixCredit] at hEL; omega
  obtain ⟨i,hi,hlo,hhi⟩ := exists_layer_in_prefix_band hD hn hm hS hG hell hIH
    (hnd.sublist hsub) (hd.sublist hsub) (fun K hK => hsub.subset hK) hc heX hLne
    (fun K hK => hmax K (hsub.subset hK)) hEL fail
  have hmL : prefixMass L + X.card = base := by
    dsimp only [prefixMass, base]
    congr 2
    exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hc K (hsub.subset hK)); omega
  rw [hmL] at hlo hhi
  change layerW F i < base + w at hhi
  change base < layerW F i at hlo
  have hio : i ∉ T ∪ J := by
    intro h
    rcases mem_union.mp h with ht | hj
    · have := (mem_filter.mp ht).2; omega
    · have := (mem_filter.mp hj).2; omega
  have hnTJ : T.card + J.card + 1 ≤ D := by
    have hTJ : T ∪ J ⊆ Icc 1 D := Finset.union_subset (filter_subset ..) (filter_subset ..)
    have h := card_le_card (Finset.insert_subset hi hTJ)
    simpa [card_insert_of_notMem hio,card_union_of_disjoint hdis,Nat.card_Icc] using h
  have hmatch : T.card ≤ J.card := by
    dsimp only [s] at hJ
    omega
  have hmassEq : prefixMass Ks+X.card = Δ := by
    dsimp [prefixMass,Δ]
    congr 2
    exact List.map_congr_left fun K hk => by have := oddDegDComp_card_eq (hc K hk); omega
  have unpaid : ¬ extractionPays G D n m d S X Ks := by
    intro pays
    apply fail
    have positive : 1 ≤ Δ := by dsimp only [w] at hwA hΔ; omega
    have ltF := targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd hc positive
    let F' := shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    have arr : ArrowsFam H F' := by
      have := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hd X
      change ArrowsFam H (shiftFam n m (d+(prefixMass Ks+X.card)) _ 0) at this
      rwa [hmassEq] at this
    have bounded (z) (hz : z ∈ finsetAdd S (achievableSet Ks X)) : z ≤ d+Δ := by
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hz
      have bj : j ≤ prefixMass Ks+X.card := achievableSet_le_delta hnd hj
      rw [hmassEq] at bj
      exact Nat.add_le_add (hS i hi) bj
    have edge : targetLFam F' ≤ H.edgeSet.ncard := hIH le_rfl hn hm bounded arr ltF
    have sumEdge : D*Δ + prefixCredit G D Ks + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
      dsimp only [Δ,H]; rw [Nat.mul_add,heK]; omega
    unfold extractionPays at pays
    rw [hmassEq] at pays
    change targetLFam F ≤ D*Δ+prefixCredit G D Ks+targetLFam F' at pays
    omega
  have hb := (prefix_traps_outnumber_low hn hm hS hell hnd hpay unpaid hmax
    (lo := base) (by rw [hmassEq]; omega)).1
  rw [hmassEq] at hb
  exact (Nat.not_lt_of_ge hmatch) hb

/-- Every affordable erasure of a largest component forces the next two
counts of low heights to grow by the Fibonacci recurrence. -/
theorem exists_paying_sublist_of_fibonacci_budget {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (pos : 1 ≤ layerW (shiftFam n m d S 0) (D+1)) (t : ℕ) (depth : D+1 < Nat.fib (t+3))
    (budget : layerW (shiftFam n m d S 0) (D+1)+t ≤ Ks.length ∨
      layerW (shiftFam n m d S 0) (D+1)+t*(D/2) ≤ prefixCredit G D Ks) :
    ∃ P, P.Sublist Ks ∧ P ≠ [] ∧ extractionPays G D n m d S X P := by
  classical
  by_contra fail
  let W := layerW (shiftFam n m d S 0) (D+1)
  let count (s : ℕ) := ((Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h < s)).card
  change 1 ≤ W at pos
  have step (j : ℕ) (P : List (Finset (Fin N))) (hP : P.Sublist Ks)
      (hb : W+j ≤ P.length ∨ W+j*(D/2) ≤ prefixCredit G D P)
      (z : ℕ) (hz : ∀ K ∈ P, prefixMass P+X.card+K.card/2 ≤ z) :
      Nat.fib (j+2) ≤ count (prefixMass P+X.card)+1 ∧ Nat.fib (j+3) ≤ count z+1 := by
    induction j using Nat.strong_induction_on generalizing P z with
    | h j rec =>
      have pay : W ≤ prefixCredit G D P := by
        have := length_le_prefix_credit (by omega : 2 ≤ D) P (fun K hK => hc K (hP.subset hK))
        omega
      have hne : P ≠ [] := by intro h; simp [prefixCredit,h] at pay; omega
      obtain ⟨A,hA,hmax⟩ := exists_max_mem P hne (fun K => K.card/2)
      let R := P.erase A
      have perm := List.perm_cons_erase hA
      have mass : prefixMass P = A.card/2 + prefixMass R := (perm.map (fun K => K.card/2)).sum_eq
      let Δ := prefixMass P+X.card
      let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet P X)) 0)
      let low (s : ℕ) := (Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h < s)
      let T := (Icc 1 D).filter (fun h => Δ+post h < layerW (shiftFam n m d S 0) h)
      obtain ⟨more,narrow⟩ := prefix_traps_outnumber_low hn hm hS hell (hnd.sublist hP) pay
        (fun pays => fail ⟨P,hP,hne,pays⟩) hmax (lo := prefixMass R+X.card) (by omega)
      change count (prefixMass R+X.card) < T.card at more
      have dis : Disjoint (low Δ) T := Finset.disjoint_left.mpr fun h hl ht => by
        have := (mem_filter.mp hl).2; have := (mem_filter.mp ht).2; omega
      have sub : low Δ ∪ T ⊆ low z := by
        intro h hh
        have upper := hz A hA
        change Δ+A.card/2 ≤ z at upper
        rcases mem_union.mp hh with hl | ht
        · obtain ⟨hh,hl⟩ := mem_filter.mp hl
          exact mem_filter.mpr ⟨hh,by omega⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(narrow h ht).trans_le upper⟩
      have growth := card_le_card sub
      rw [card_union_of_disjoint dis] at growth
      change count (prefixMass P+X.card)+T.card ≤ count z at growth
      cases j with
      | zero =>
        exact ⟨by simp, by change 2 ≤ count z+1; omega⟩
      | succ j =>
        have len : P.length = R.length+1 := perm.length_eq
        have credit : prefixCredit G D P = (D-bdryDef G D A)/2 + prefixCredit G D R :=
          (perm.map (fun K => (D-bdryDef G D K)/2)).sum_eq
        have cost : (D-bdryDef G D A)/2 ≤ D/2 := by omega
        have hbR : W+j ≤ R.length ∨ W+j*(D/2) ≤ prefixCredit G D R := by
          rw [Nat.succ_mul] at hb
          omega
        obtain ⟨a,b⟩ := rec j (by omega) R ((List.erase_sublist ..).trans hP) hbR (prefixMass P+X.card)
          (fun K hK => by have := hmax K (List.mem_of_mem_erase hK); omega)
        refine ⟨b, ?_⟩
        have fib := Nat.fib_add_two (n := j+2)
        change Nat.fib (j+2+2) = Nat.fib (j+2) + Nat.fib (j+3) at fib
        change Nat.fib (j+2+2) ≤ count z+1
        omega
  obtain ⟨_,bound⟩ := step t Ks (List.Sublist.refl _) budget (2*prefixMass Ks+X.card)
    (fun K hK => by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun K : Finset (Fin N) => K.card/2) hK)
      change K.card/2 ≤ prefixMass Ks at this
      omega)
  have cap (z : ℕ) : count z ≤ D := by
    have h := card_le_card (filter_subset (fun h => layerW (shiftFam n m d S 0) h < z) (Icc 1 D))
    simpa [count,Nat.card_Icc] using h
  have := cap (2*prefixMass Ks+X.card)
  omega

/-- Apply the ordinary selective induction step to the paying sublist. -/
theorem extraction_close_of_fibonacci_budget {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (pos : 1 ≤ layerW (shiftFam n m d S 0) (D+1)) (t : ℕ) (depth : D+1 < Nat.fib (t+3))
    (budget : layerW (shiftFam n m d S 0) (D+1)+t ≤ Ks.length ∨
      layerW (shiftFam n m d S 0) (D+1)+t*(D/2) ≤ prefixCredit G D Ks) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  obtain ⟨P,sub,ne,paid⟩ := exists_paying_sublist_of_fibonacci_budget hD hn hm hS hell hnd hc
    (X := X) pos t depth budget
  have comp (K) (hK : K ∈ P) := hc K (sub.subset hK)
  have mass : (P.map (fun K => (K.card-1)/2)).sum = prefixMass P := by
    congr 1
    exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (comp K hK); omega
  have hK := List.head_mem ne
  have big := (comp _ hK).hge
  have w := List.le_sum_of_mem (List.mem_map_of_mem (f := fun K : Finset (Fin N) => K.card/2) hK)
  apply selective_drop_IH_close_of_target hn hm hS hG ih (hnd.sublist sub) (hd.sublist sub)
    (fun _ hk => sub.subset hk) hc heX
  · rwa [mass]
  · exact targetLFam_shiftFam_extract_lt hD hn hm hS hell (hnd.sublist sub) comp (by
      rw [mass]; change 1 ≤ (P.map (fun K => K.card/2)).sum+X.card; omega)

end Erdos561
