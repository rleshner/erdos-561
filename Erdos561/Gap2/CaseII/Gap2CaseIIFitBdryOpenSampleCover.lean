module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

public section

open Finset SimpleGraph
open scoped Classical
namespace Erdos561

private def subsetWeight {α : Type*} [DecidableEq α] (q : ℕ) (S : Finset α) (f : Finset α → ℕ) : ℕ :=
  ∑ U ∈ S.powerset, q^(S \ U).card * f U

private lemma weight_insert {α : Type*} [DecidableEq α] (q : ℕ) (S : Finset α) {x : α}
    (hx : x ∉ S) (f : Finset α → ℕ) :
    subsetWeight q (insert x S) f = q * subsetWeight q S f + subsetWeight q S (fun U => f (insert x U)) := by
  simp only [subsetWeight, sum_powerset_insert hx, Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro U hU
    have out : x ∉ U := fun mem => hx (mem_powerset.mp hU mem)
    rw [insert_sdiff_of_notMem _ out, card_insert_of_notMem (fun h => hx (mem_sdiff.mp h).1),pow_succ]
    ring
  · apply sum_congr rfl
    intro U _
    have eq : S \ insert x U = S \ U := by ext y; by_cases h : y=x <;> simp_all
    rw [insert_sdiff_insert,eq]

private theorem weight_const {α : Type*} [DecidableEq α] (q : ℕ) (S : Finset α) (c : ℕ) :
    subsetWeight q S (fun _ => c) = (q+1)^S.card*c := by
  induction S using Finset.induction_on with
  | empty => simp [subsetWeight]
  | @insert x S hx ih => rw [weight_insert q S hx,ih,card_insert_of_notMem hx,pow_succ]; ring

private def fewChoices (q : ℕ) : ℕ → ℕ → ℕ
  | 0, t => if 0<t then 1 else 0
  | n+1,t => q * fewChoices q n t + fewChoices q n (t-1)

private lemma weight_few {α : Type*} [DecidableEq α] (q : ℕ) (S : Finset α) (t : ℕ) :
    subsetWeight q S (fun U => if U.card<t then 1 else 0) = fewChoices q S.card t := by
  induction S using Finset.induction_on generalizing t with
  | empty => cases t <;> simp [subsetWeight,fewChoices,filter_singleton]
  | @insert x S hx ih =>
    rw [weight_insert q S hx,card_insert_of_notMem hx,fewChoices,ih,←ih (t-1)]
    congr 1
    apply sum_congr rfl
    intro U hU
    have out : x ∉ U := fun mem => hx (mem_powerset.mp hU mem)
    dsimp only
    rw [card_insert_of_notMem out]
    split_ifs <;> omega

private lemma weight_outside {α : Type*} [DecidableEq α] (q : ℕ) (T R : Finset α)
    (disj : Disjoint R T) (f : Finset α → ℕ) :
    subsetWeight q (R ∪ T) (fun U => f (U ∩ T)) = (q+1)^R.card * subsetWeight q T f := by
  induction R using Finset.induction_on with
  | empty =>
    simp only [empty_union,card_empty,pow_zero,one_mul]
    apply sum_congr rfl
    intro U hU
    simp only [inter_eq_left.mpr (mem_powerset.mp hU)]
  | @insert x R hx ih =>
    obtain ⟨xt,rt⟩ := disjoint_insert_left.mp disj
    rw [insert_union,weight_insert q (R ∪ T) (by simpa using And.intro hx xt)]
    have drop (U : Finset α) : insert x U ∩ T = U ∩ T := by
      ext y; by_cases eq : y=x <;> simp_all
    simp only [drop,ih rt,card_insert_of_notMem hx,pow_succ]
    ring

private theorem weight_event {α : Type*} [DecidableEq α] (q t : ℕ) (K T : Finset α) {z : α}
    (zK : z∈K) (sub : T⊆K) (out : z∉T) :
    subsetWeight q K (fun U => if z∈U ∨ (U∩T).card<t then 1 else 0) =
      (q+1)^(K.card-(T.card+1)) * ((q+1)^T.card + q*fewChoices q T.card t) := by
  let L := insert z T
  let R := K \ L
  have Lsub : L⊆K := insert_subset zK sub
  let f := fun U : Finset α => if z∈U ∨ (U∩T).card<t then 1 else 0
  have loc (U : Finset α) : f (U∩L)=f U := by
    have subT : T⊆L := subset_insert ..
    simp only [f,mem_inter,show z∈L from mem_insert_self ..,and_true,inter_assoc,inter_eq_right.mpr subT]
  have wide := weight_outside q L R (Finset.sdiff_disjoint) f
  rw [show R ∪ L=K from sdiff_union_of_subset Lsub] at wide
  simp only [loc] at wide
  rw [show K.card-(T.card+1)=R.card by simp [R,L,card_sdiff_of_subset Lsub,card_insert_of_notMem out],wide]
  congr 1
  rw [show L=insert z T from rfl,weight_insert q T out]
  have zero : subsetWeight q T f = fewChoices q T.card t := by
    rw [←weight_few q T t]
    apply sum_congr rfl
    intro U hU
    have US := mem_powerset.mp hU
    simp only [f,show z∉U from fun h => out (US h),false_or,inter_eq_left.mpr US]
  simp only [zero,f,mem_insert_self,true_or,if_true,weight_const,mul_one,Nat.add_comm]

private theorem rate_twelve : 8*(3^12 + 2*fewChoices 2 12 2) ≤ 3*3^13 := by decide

/-- A finite averaging bound for a set that contains at least t neighbors of every uncovered vertex. -/
private theorem sample_neighbor_relation {N n : ℕ} (R : Fin N → Fin N → Prop)
    [DecidableRel R] (irr : ∀ z, ¬R z z) (K : Finset (Fin N))
    (q t a b : ℕ) (rate : a*((q+1)^n+q*fewChoices q n t) ≤ b*(q+1)^(n+1))
    (full : ∀ z∈K, n≤(K.filter (R z)).card) :
    ∃ Q⊆K, a*Q.card≤b*K.card ∧ ∀ z∈K, z∉Q → t≤(Q.filter (R z)).card := by
  classical
  by_cases ne : K.Nonempty
  · have pick (z : Fin N) (hz : z ∈ K) :=
      exists_subset_card_eq (s:=K.filter (R z)) (full z hz)
    let T := fun z => if hz : z∈K then (pick z hz).choose else ∅
    have sub z (hz : z ∈ K) : T z ⊆ K.filter (R z) := by
      simpa only [T,dif_pos hz] using (pick z hz).choose_spec.1
    have size z (hz : z ∈ K) : (T z).card=n := by
      simpa only [T,dif_pos hz] using (pick z hz).choose_spec.2
    have out z (hz : z ∈ K) : z∉T z := fun m => irr z (mem_filter.mp (sub z hz m)).2
    let event := fun z (U : Finset (Fin N)) => z∈U ∨ (U ∩ T z).card<t
    let choice := fun U : Finset (Fin N) => K.filter (fun z => event z U)
    have bound z (hz : z ∈ K) :
        a*subsetWeight q K (fun U => if event z U then 1 else 0) ≤ b*(q+1)^K.card := by
      rw [show subsetWeight q K (fun U => if event z U then 1 else 0) = _ from
        weight_event q t K (T z) hz ((sub z hz).trans (filter_subset ..)) (out z hz),size z hz]
      have le : n+1 ≤ K.card := by
        have lt := card_le_card (insert_subset hz ((sub z hz).trans (filter_subset ..)))
        rwa [card_insert_of_notMem (out z hz),size z hz] at lt
      have E : (q+1)^K.card=(q+1)^(K.card-(n+1))*(q+1)^(n+1) := by rw [←pow_add,Nat.sub_add_cancel le]
      rw [E]
      calc
        _ = (q+1)^(K.card-(n+1)) * (a*((q+1)^n+q*fewChoices q n t)) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ rate).trans_eq (by ring)
    have total := sum_le_sum bound
    rw [←Finset.mul_sum] at total
    have swap : (∑ z∈K, subsetWeight q K (fun U => if event z U then 1 else 0)) =
        subsetWeight q K (fun U => (choice U).card) := by
      unfold subsetWeight
      rw [sum_comm]
      apply sum_congr rfl
      intro U _
      rw [←Finset.mul_sum]
      rw [←sum_filter]; simp [choice]
    rw [swap,sum_const,nsmul_eq_mul] at total
    obtain ⟨U,mem,low⟩ : ∃ U∈K.powerset, a*(choice U).card≤b*K.card := by
      by_contra! high
      have less := sum_le_sum (s:=K.powerset) (fun U hu => Nat.mul_le_mul_left (q^(K \ U).card)
        (Nat.succ_le_of_lt (high U hu)))
      have lt : subsetWeight q K (fun _ => b*K.card+1) ≤ a * subsetWeight q K (fun U => (choice U).card) := by
        simpa only [subsetWeight,Finset.mul_sum,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using less
      rw [weight_const] at lt
      have hp : 0<(q+1)^K.card := Nat.pow_pos (by omega)
      nlinarith only [lt,total,hp]
    refine ⟨choice U,filter_subset ..,low,?_⟩
    intro z hz away
    have no : ¬event z U := fun yes => away (mem_filter.mpr ⟨hz,yes⟩)
    have large : t≤(U ∩ T z).card := Nat.le_of_not_gt fun h => no (.inr h)
    apply large.trans (card_le_card ?_)
    intro x hx
    obtain ⟨ux,tx⟩ := mem_inter.mp hx
    obtain ⟨xK,adj⟩ := mem_filter.mp (sub z hz tx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨xK,.inl ux⟩,adj⟩
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨∅,Subset.rfl,by simp,by simp⟩

private theorem fitBdry_sample_cover {N n : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (q t a b : ℕ) (rate : a*((q+1)^n+q*fewChoices q n t) ≤ b*(q+1)^(n+1))
    (full : ∀ z∈K, n≤degIn G K z) :
    ∃ Q⊆K, a*Q.card≤b*K.card ∧ ∀ z∈K, z∉Q → t≤degIn G Q z :=
  sample_neighbor_relation G.Adj (fun z => G.loopless.irrefl z) K q t a b rate full

/-- A single vertex whose internal degree falls below ten can be added after sampling. -/
theorem fitBdry_two_neighbor_set_eleven {N : ℕ} (G : SimpleGraph (Fin N))
    (K : Finset (Fin N)) (large : 11≤K.card) (defect : bdryDef G 11 K≤3) :
    ∃ Q⊆K, 12*Q.card≤5*K.card+12 ∧ ∀ z∈K,z∉Q→2≤degIn G Q z := by
  classical
  let R := fun z y => if 10≤degIn G K z then G.Adj z y else y≠z
  have ir z : ¬R z z := by simp [R]
  have enough z (hz : z∈K) : 10≤(K.filter (R z)).card := by
    by_cases high : 10≤degIn G K z
    · have eq : K.filter (R z)=K.filter (G.Adj z) := by ext y; simp [R,high]
      rw [eq]
      exact high
    · have e : K.filter (R z)=K.erase z := by ext y; simp [R,high,and_comm]
      rw [e,card_erase_of_mem hz]
      omega
  obtain ⟨P,sub,size,hit⟩ := sample_neighbor_relation (n:=10) R ir K 2 2 12 5 (by decide) enough
  let bad := K.filter (fun z => degIn G K z<10)
  have loss : 2*bad.card≤bdryDef G 11 K := by
    have each := sum_le_sum (s:=bad) (f:=fun _=>2) (g:=fun z=>11-degIn G K z)
      (fun z hz => by have d := (mem_filter.mp (show z∈K.filter _ from hz)).2; omega)
    have le := sum_le_sum_of_subset_of_nonneg (f:=fun z=>11-degIn G K z) (show bad⊆K from filter_subset ..)
      (fun _ _ _=>Nat.zero_le _)
    simpa [bdryDef,mul_comm] using each.trans le
  refine ⟨P ∪ bad,union_subset sub (filter_subset ..),?_,?_⟩
  · have := card_union_le P bad
    omega
  · intro z hz away
    have high : 10≤degIn G K z := by
      by_contra! low
      exact away (mem_union_right P (mem_filter.mpr ⟨hz,low⟩))
    have cap := hit z hz (fun m=>away (mem_union_left _ m))
    simp only [R,high,if_true] at cap
    exact cap.trans (card_le_card (filter_subset_filter _ (subset_union_left (s₁:=P) (s₂:=bad))))

/-- In minimum degree twelve, two neighbors of every uncovered vertex can be covered using at most three eighths of the component. -/
theorem fitBdry_two_neighbor_set {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 12≤D) (full : ∀ z∈K, D≤degIn G K z) :
    ∃ Q⊆K, 8*Q.card≤3*K.card ∧ ∀ z∈K,z∉Q→2≤degIn G Q z :=
  fitBdry_sample_cover (n:=12) G K 2 2 8 3 rate_twelve (fun z hz => large.trans (full z hz))

/-- Two neighbors per uncovered vertex in minimum degree eight. -/
theorem fitBdry_two_neighbor_set_eight {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 8≤D) (full : ∀ z∈K, D≤degIn G K z) :
    ∃ Q⊆K, 15*Q.card≤7*K.card ∧ ∀ z∈K,z∉Q→2≤degIn G Q z :=
  fitBdry_sample_cover (n:=8) G K 2 2 15 7 (by decide) (fun z hz => large.trans (full z hz))

/-- Two neighbors per uncovered vertex in minimum degree ten. -/
theorem fitBdry_two_neighbor_set_ten {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 10≤D) (full : ∀ z∈K, D≤degIn G K z) :
    ∃ Q⊆K, 12*Q.card≤5*K.card ∧ ∀ z∈K,z∉Q→2≤degIn G Q z :=
  fitBdry_sample_cover (n:=10) G K 2 2 12 5 (by decide) (fun z hz => large.trans (full z hz))

/-- One neighbor per uncovered vertex in minimum degree seven. -/
theorem fitBdry_one_neighbor_set_seven {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 7≤D) (full : ∀ z∈K, D≤degIn G K z) :
    ∃ Q⊆K, 8*Q.card≤3*K.card ∧ ∀ z∈K,z∉Q→1≤degIn G Q z :=
  fitBdry_sample_cover (n:=7) G K 3 1 8 3 (by decide) (fun z hz => large.trans (full z hz))

/-- One neighbor per uncovered vertex in minimum degree eight. -/
theorem fitBdry_one_neighbor_set_eight {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 8≤D) (full : ∀ z∈K, D≤degIn G K z) :
    ∃ Q⊆K, 3*Q.card≤K.card ∧ ∀ z∈K,z∉Q→1≤degIn G Q z := by
  simpa only [one_mul] using fitBdry_sample_cover (n:=8) G K 3 1 3 1 (by decide)
    (fun z hz => large.trans (full z hz))

/-- The four-neighbor version in minimum degree twenty-five. -/
theorem fitBdry_four_neighbor_set_sample {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 25≤D) (full : ∀ z∈K, D≤degIn G K z) :
    ∃ Q⊆K, 3*Q.card≤K.card ∧ ∀ z∈K,z∉Q→4≤degIn G Q z :=
  by simpa only [one_mul] using fitBdry_sample_cover (n:=25) G K 3 4 3 1 (by decide +kernel) (fun z hz => large.trans (full z hz))

end Erdos561
