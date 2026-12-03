module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenLastFour

@[expose] public section

open Finset SimpleGraph
open scoped Classical
namespace Erdos561

private theorem support_and_cuts {N : ℕ} (H : SimpleGraph (Fin N)) (D : ℕ) :
    (univ.filter fun v : Fin N => 1 ≤ H.degree v).card + (∑ h ∈ Icc 2 D, tauAB H 0 (h-1)) ≤ 2*H.edgeSet.ncard := by
  classical
  let S h := univ.filter fun v : Fin N => h ≤ H.degree v
  have cut h (pos : 1≤h) : tauAB H 0 (h-1) ≤ (S h).card := by
    apply tauAB_le_of_coloring (U:=S h)
    apply hasABColoring_zero_left
    intro v
    by_cases mem : v∈S h
    · have zero : (deleteVertsEdges H (S h)).degree v=0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,card_eq_zero,eq_empty_iff_forall_notMem]
        intro u hu
        exact ((mem_neighborFinset ..).mp hu).2.1 mem
      omega
    have low : H.degree v < h := lt_of_not_ge (fun yes => mem (mem_filter.mpr ⟨mem_univ _,yes⟩))
    exact (degree_le_of_le (deleteVertsEdges_le ..)).trans (by omega)
  let J := insert 1 (Icc 2 D)
  have cardS h : (S h).card=∑ v : Fin N, if h≤H.degree v then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  have each v : (∑ h ∈ J, if h≤H.degree v then 1 else 0) ≤ H.degree v := by
    rw [sum_boole,Nat.cast_id]
    have sub : J.filter (fun h => h≤H.degree v) ⊆ Icc 1 (H.degree v) := by
      intro h hh
      obtain ⟨inJ,up⟩ := mem_filter.mp hh
      exact mem_Icc.mpr ⟨(mem_insert.mp inJ).elim (fun eq => eq ▸ le_rfl) (fun hi => (by decide : 1≤2).trans (mem_Icc.mp hi).1),up⟩
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card sub
  have sum : (∑ h ∈ J, (S h).card) ≤ ∑ v : Fin N, H.degree v := by
    simp_rw [cardS]
    rw [sum_comm]
    exact sum_le_sum (fun v _ => each v)
  change (S 1).card+_ ≤ _
  rw [H.sum_degrees_eq_twice_card_edges,← Set.ncard_coe_finset,H.coe_edgeFinset] at sum
  rw [show J=insert 1 (Icc 2 D) from rfl,sum_insert (by simp)] at sum
  exact (Nat.add_le_add_left (sum_le_sum (fun h hi => cut h ((by decide : 1≤2).trans (mem_Icc.mp hi).1))) _).trans sum

private theorem copy_volume {N : ℕ} {B : List ℕ} (vb : IsValidSeq B)
    {R H : SimpleGraph (Fin N)} (K : Finset (Fin N))
    (D : ℕ) (copy : (starForestL B).Copy R) (inside : ∀ {x y}, R.Adj x y → (x∈K ∧ y∈K) ∨ H.Adj x y) :
    excessSum B+2*B.length+(∑ h ∈ Icc 2 D, tauAB H 0 (h-1)) ≤ K.card+2*H.edgeSet.ncard := by
  classical
  let S (T : SimpleGraph (Fin N)) := univ.filter fun v : Fin N => 1 ≤ T.degree v
  have sub : S R ⊆ K ∪ S H := by
    intro x hx
    have pos := (mem_filter.mp hx).2
    change 1 ≤ R.degree x at pos
    rw [← R.card_neighborFinset_eq_degree] at pos
    obtain ⟨y,hy⟩ := card_pos.mp pos
    have e : R.Adj x y := (mem_neighborFinset ..).mp hy
    rcases inside e with k|hh
    · exact mem_union_left _ k.1
    · apply mem_union_right _
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← H.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨y,(mem_neighborFinset ..).mpr hh⟩
  have bound := starForest_noniso_card_le (s:=B.length) (n:=fun i => B[i]) (isValidSeq_pos vb) ⟨copy⟩
  have se := (card_le_card sub).trans (card_union_le ..)
  have each (i : Fin B.length) : B[i]+1=(B[i]-1)+2 := by have := isValidSeq_pos vb i; omega
  simp_rw [each] at bound
  rw [sum_add_distrib] at bound
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at bound
  change excessSum B + _ ≤ (S R).card at bound
  have other := support_and_cuts H D
  change (S H).card+_ ≤ _ at other
  change excessSum B+2*B.length+(∑ h ∈ Icc 2 D, tauAB H 0 (h-1)) ≤ K.card+2*H.edgeSet.ncard
  omega

private theorem greedy_volume_credit {N : ℕ} (H : SimpleGraph (Fin N)) (q D : ℕ) (qN : q ≤ N) :
    ∃ Q : Finset (Fin N), Q.card=q ∧
      ((deleteVertsEdges H Q).edgeSet.ncard ≠ 0 →
      2*q + (∑ h ∈ Icc 2 D, min q (tauAB H 0 (h-1)))+(∑ h ∈ Icc 2 D, tauAB H 0 (h-1))+2*(deleteVertsEdges H Q).edgeSet.ncard ≤ 2*H.edgeSet.ncard+(∑ h ∈ Icc 2 D, tauAB (deleteVertsEdges H Q) 0 (h-1))) := by
  obtain ⟨Q,ds,size,n,edges,deg,cut⟩ := greedy_maxDeg_peel H q qN
  refine ⟨Q,size,fun present => ?_⟩
  let R := deleteVertsEdges H Q
  have ex : ∃ x, 1 ≤ R.degree x := by
    by_contra! hn
    have zero : R=⊥ := by
      apply le_antisymm _ bot_le
      intro x y e
      have pos := (R.degree_pos_iff_exists_adj x).mpr ⟨y,e⟩
      exact (not_lt_of_ge pos (hn x)).elim
    change R.edgeSet.ncard ≠ 0 at present
    simp [zero] at present
  obtain ⟨x,hx⟩ := ex
  have positive (d) (hd : d ∈ ds) : 1 ≤ d := hx.trans (deg d hd x)
  have credit h (hh : h ∈ Icc 2 D) : min q (tauAB H 0 (h-1)) ≤ countGe ds h := by
    by_cases all : ∀ d ∈ ds, h ≤ d
    · have eq : countGe ds h=q := by
        change (ds.filter _).length=_
        rw [List.filter_eq_self.mpr (fun d hd => decide_eq_true (all d hd)),n]
      rw [eq]; exact min_le_left ..
    · push Not at all
      obtain ⟨d,hd,lt⟩ := all
      have small : tauAB R 0 (h-1)=0 := tauAB_eq_zero_of_hasABColoring
        (hasABColoring_zero_left (fun v => (deg d hd v).trans (by omega)))
      have bound := cut h (mem_Icc.mp hh).1
      change _ ≤ _+tauAB R 0 (h-1) at bound
      rw [small,Nat.add_zero,List.countP_eq_length_filter] at bound
      exact (min_le_right ..).trans bound
  let J := Icc 2 D
  have tail := fitBdry_open_tail_degrees le_rfl (insert 1 J)
    (fun h hh => (mem_insert.mp hh).elim (fun eq => eq ▸ le_rfl)
      (fun hj => (by decide : 1≤2).trans (mem_Icc.mp hj).1)) ds
  have filt : ds.filter (fun d => decide (1≤d))=ds := List.filter_eq_self.mpr (fun d hd => decide_eq_true (positive d hd))
  have one : countGe ds 1=q := by change (ds.filter _).length=_; rw [filt,n]
  rw [sum_insert (by simp [J]),filt,one] at tail
  have total := sum_le_sum credit
  change (∑ h ∈ J, min q (tauAB H 0 (h-1))) ≤ ∑ h ∈ J, countGe ds h at total
  have full := sum_le_sum (s:=Icc 2 D) (fun h hh => cut h (mem_Icc.mp hh).1)
  simp_rw [List.countP_eq_length_filter] at full
  rw [sum_add_distrib] at full
  change (∑ h ∈ J, tauAB H 0 (h-1)) ≤ (∑ h ∈ J, countGe ds h)+(∑ h ∈ J, tauAB R 0 (h-1)) at full
  change 2*q+(∑ h ∈ J, min q (tauAB H 0 (h-1)))+(∑ h ∈ J,tauAB H 0 (h-1))+2*R.edgeSet.ncard ≤ 2*H.edgeSet.ncard+(∑ h ∈ J,tauAB R 0 (h-1))
  change H.edgeSet.ncard=ds.sum+R.edgeSet.ncard at edges
  simp only [Nat.sub_self,zero_mul,zero_add] at tail
  linarith only [tail,total,edges,one,full]


/-- A red-blue partition of the odd components preserves the vertex
expenditure of the entire forced blue forest. -/
theorem fitBdry_source_volume {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) :
    2*layerW c.F 1+excessSum w.b+(∑ h ∈ Icc 2 c.D,tauAB c.H 0 (h-1))+
      (∑ h ∈ Icc 2 c.D,min (w.a'.length-c.X.card-1) (tauAB c.H 0 (h-1))) ≤
      2*(c.Δ+c.H.edgeSet.ncard)+(c.Ks.toFinset \ w.Ks₁).card := by
  classical
  let B := c.Ks.toFinset \ w.Ks₁
  let q := w.a'.length-c.X.card-1
  have short : w.a'.length≤w.w_star := by have fit := o.hfitA; rw [w.hK_card] at fit; omega
  have redLen := w.hxu_lo
  change c.X.card+2≤countGe w.a' w.u at redLen
  rw [o.hu1,countGe_one_eq_length w.ha'] at redLen
  have redDrop : w.a.length=w.W₁+w.a'.length := by
    change w.a.length=w.W₁+(w.a.drop w.W₁).length
    have low := isValidSeq_length_pos w.ha'
    change 1≤(w.a.drop w.W₁).length at low
    rw [List.length_drop] at low ⊢
    omega
  have blueDrop : w.b.length=w.W₂+c.X.card+w.b'.length := by
    change w.b.length=w.W₂+c.X.card+(w.b.drop (w.W₂+c.X.card)).length
    have low := isValidSeq_length_pos w.hb'
    change 1≤(w.b.drop (w.W₂+c.X.card)).length at low
    rw [List.length_drop] at low ⊢
    omega
  have bmass : (∑ K ∈ B,K.card/2)=w.w_star+w.W₂ := by
    have split : B=insert w.K_star ((c.Ks.toFinset.erase w.K_star) \ w.Ks₁) := by
      ext K
      simp only [B,mem_sdiff,List.mem_toFinset,mem_insert,mem_erase]
      have no : w.K_star∉w.Ks₁ := fun h => (mem_erase.mp (w.hKs₁ h)).1 rfl
      by_cases eq : K=w.K_star
      · subst K; simp [no,w.hK]
      · simp [eq]
    rw [split,sum_insert (by simp)]
    rfl
  have bsize : (B.biUnion id).card≤2*(w.w_star+w.W₂)+B.card := by
    have tr : (∑ K ∈ B, K.card)=(∑ K ∈ B,(2*(K.card/2)+1)) := by
      apply sum_congr rfl
      intro K m
      exact c.hodd K (List.mem_toFinset.mp (mem_sdiff.mp m).1)
    have sub := Finset.card_biUnion_le (s:=B) (t:=id)
    change (B.biUnion id).card≤∑ K ∈ B,K.card at sub
    rw [tr,sum_add_distrib,←mul_sum,bmass] at sub
    simpa using sub
  have size := card_le_univ w.K_star
  rw [Fintype.card_fin,w.hK_card] at size
  obtain ⟨Q,Qsize,credit⟩ := greedy_volume_credit c.H q c.D (by dsimp [q]; omega)
  let H := deleteVertsEdges c.H Q
  let R : SimpleGraph (Fin c.N) := {
    Adj x y := c.G.Adj x y ∧ ((∃ K∈B,x∈K ∧ y∈K) ∨ H.Adj x y)
    symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.imp (fun ⟨K,m,a,b⟩ => ⟨K,m,b,a⟩) SimpleGraph.Adj.symm⟩⟩
    loopless := ⟨fun _ e => c.G.loopless.irrefl _ e.1⟩ }
  have little : ¬Nonempty ((starForestL w.a).Copy (c.G \ R)) := by
    rintro ⟨C⟩
    have cover x y (e : (c.G \ R).Adj x y) :
        (∃ K∈w.Ks₁,x∈K ∧ y∈K) ∨ x∈c.X ∨ y∈c.X ∨ x∈Q ∨ y∈Q ∨
          (⊥ : SimpleGraph (Fin c.N)).Adj x y := by
      by_contra! hn
      apply e.2
      refine ⟨e.1,.inr ⟨⟨(delIntEdgesList_adj_iff ..).mpr ⟨e.1,?_⟩,hn.2.1,hn.2.2.1⟩,
        hn.2.2.2.1,hn.2.2.2.2.1⟩⟩
      intro K mem both
      by_cases red : K∈w.Ks₁
      · exact hn.1 K red both.1 both.2
      · exact e.2 ⟨e.1,.inl ⟨K,mem_sdiff.mpr ⟨List.mem_toFinset.mpr mem,red⟩,both⟩⟩
    have tooMany := blue_starForest_le_starCover w.ha cover C
    simp only [SimpleGraph.edgeSet_bot,Set.ncard_empty,add_zero] at tooMany
    change w.a.length≤w.W₁+c.X.card+Q.card at tooMany
    dsimp [q] at Qsize
    omega
  obtain ⟨copy⟩ := ((arrows_symm w.hArr) R (fun _ _ e => e.1)).resolve_right little
  have vol := copy_volume w.hb (B.biUnion id) c.D copy (fun e => e.2.imp
    (fun ⟨K,m,x,y⟩ => ⟨mem_biUnion.mpr ⟨K,m,x⟩,mem_biUnion.mpr ⟨K,m,y⟩⟩) id)
  have present := blue_starForest_le_starCover (B:=R) (Ks₂:=B) (X:=∅) (U₂:=∅) (H₂:=H) w.hb
    (fun _ _ e => e.2.imp id (fun adj => .inr (.inr (.inr (.inr adj))))) copy
  simp only [card_empty,add_zero,bmass] at present
  have long := o.ht_gt
  have ne : H.edgeSet.ncard ≠0 := by omega
  have more := credit ne
  change 2*q+_+_+2*H.edgeSet.ncard≤2*c.H.edgeSet.ncard+(∑ h ∈ Icc 2 c.D,tauAB H 0 (h-1)) at more
  have f := fitBdry_k0_W1_le w top.hk0
  have count : q+c.X.card+1=w.a'.length := by dsimp [q]; omega
  change 2*layerW c.F 1+_+_+(∑ h ∈ Icc 2 c.D,min q _)≤2*_+B.card
  omega

/-- Color the half-sized component and the residual graph after peeling blue. Red edges
meet at most one fewer vertices than the red forest needs. The forced blue copy pays its
entire vertex expenditure as well as the capped pure hitting numbers of the residual. -/
theorem fitBdry_single_source_volume {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) :
    2*layerW c.F 1+excessSum w.b + (∑ h ∈ Icc 2 c.D, tauAB c.H 0 (h-1))+(∑ h ∈ Icc 2 c.D, min (w.a.length-c.X.card-1) (tauAB c.H 0 (h-1))) ≤
      2*(c.Δ+c.H.edgeSet.ncard)+1 := by
  obtain ⟨K,eq⟩ := List.length_eq_one_iff.mp single
  have ident : K=w.K_star := (List.mem_singleton.mp (eq ▸ w.hK)).symm
  subst K
  have ks : w.Ks₁=∅ := eq_empty_iff_forall_notMem.mpr (fun K mem => by
    have h := w.hKs₁ mem
    simp [eq] at h)
  have v := fitBdry_source_volume top w o
  have a : w.a'=w.a := by change w.a.drop w.W₁=_; rw [(fitBdry_single_rest_zero w single).1,List.drop_zero]
  simpa only [eq,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,ks,sdiff_empty,card_singleton,a] using v

end Erdos561
