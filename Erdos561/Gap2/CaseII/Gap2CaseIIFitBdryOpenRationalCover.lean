module

public import Erdos561.Engine.Domination
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Choose.Sum

/-! # Rational sampling for internal neighbor covers -/

public section

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2000000

namespace Erdos561.FitBdryDegreeBounds

private theorem rational_fiber {N t : ℕ} (L : Finset (Fin (t+1))) {S P : Finset (Fin N)} (sub : P⊆S) :
    ((univ : Finset (Fin N → Fin (t+1))).filter (fun f => S.filter (fun x => f x∈L)=P)).card =
      L.card^P.card*((t+1)-L.card)^(S.card-P.card)*(t+1)^(N-S.card) := by
  classical
  let allowed (x : Fin N) : Finset (Fin (t+1)) :=
    if x∈S then (if x∈P then L else univ\L) else univ
  have eq : (univ : Finset (Fin N → Fin (t+1))).filter (fun f => S.filter (fun x => f x∈L)=P) =
      Fintype.piFinset allowed := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro same x
      by_cases xs : x∈S
      · have iff := Finset.ext_iff.mp same x
        simp only [mem_filter,xs,true_and] at iff
        by_cases xp : x∈P <;> simp_all [allowed]
      · simp [allowed,xs]
    · intro good
      ext x
      have := good x
      by_cases xs : x∈S <;> by_cases xp : x∈P <;> simp_all [allowed]
      exact xs (sub xp)
  have pcard (x) : (allowed x).card = if x∈S then (if x∈P then L.card else (t+1)-L.card) else t+1 := by
    simp only [allowed]
    split_ifs <;> simp [card_sdiff_of_subset (subset_univ L)]
  rw [eq,Fintype.card_piFinset]
  simp_rw [pcard]
  rw [Finset.prod_ite]
  have inside : (univ : Finset (Fin N)).filter (·∈S)=S := by ext; simp
  have outside : (univ : Finset (Fin N)).filter (·∉S)=univ\S := by ext; simp
  rw [inside,outside,Finset.prod_ite,prod_const,prod_const,prod_const]
  have rem : S.filter (·∉P)=S\P := by ext; simp
  have part : S.filter (·∈P)=P := by ext x; simp only [mem_filter]; exact and_iff_right_of_imp fun h => sub h
  rw [part,rem,card_sdiff_of_subset sub,card_sdiff_of_subset (subset_univ _),Finset.card_univ,Fintype.card_fin]

private theorem rational_bad {N t r : ℕ} (L : Finset (Fin (t+1))) (S : Finset (Fin N)) (z : Fin N) (out : z∉S) :
    ((univ : Finset (Fin N → Fin (t+1))).filter
      (fun f => f z∉L ∧ (S.filter (fun x => f x∈L)).card < r)).card =
    (∑ i ∈ range r, S.card.choose i * (L.card^i*((t+1)-L.card)^(S.card-i)))*((t+1)-L.card)*(t+1)^(N-(S.card+1)) := by
  classical
  let F := (univ : Finset (Fin N → Fin (t+1))).filter (fun f => f z∉L)
  let chooseZero (f : Fin N → Fin (t+1)) := S.filter (fun x => f x∈L)
  have slice (i) : ((F.filter (fun f => (chooseZero f).card=i))).card =
      S.card.choose i*((L.card^i*((t+1)-L.card)^(S.card-i))*((t+1)-L.card))*(t+1)^(N-(S.card+1)) := by
    have sum := sum_card_fiberwise_eq_card_filter F (S.powersetCard i) chooseZero
    have eq : F.filter (fun f => chooseZero f ∈ S.powersetCard i) = F.filter (fun f => (chooseZero f).card=i) := by
      ext f
      simp only [mem_filter,mem_powersetCard,chooseZero,filter_subset,true_and]
    rw [← eq,← sum]
    calc ∑ P ∈ S.powersetCard i, (F.filter (fun f => chooseZero f=P)).card =
         ∑ _P ∈ S.powersetCard i, (((L.card^i*((t+1)-L.card)^(S.card-i))*((t+1)-L.card))*(t+1)^(N-(S.card+1))) := by
           apply sum_congr rfl
           intro P hP
           obtain ⟨sub,count⟩ := mem_powersetCard.mp hP
           rw [← count]
           have fix := rational_fiber L (N:=N) (P:=P) (S:=insert z S) (sub.trans (subset_insert ..))
           have eq : F.filter (fun f => chooseZero f=P) =
               (univ : Finset (Fin N→Fin (t+1))).filter (fun f => (insert z S).filter (fun x => f x∈L)=P) := by
             ext f
             simp only [F,mem_filter,mem_univ,true_and,chooseZero]
             by_cases z0 : f z∈L
             · have outP : z∉P := fun zp => out (sub zp)
               simp only [z0,not_true_eq_false,false_and,false_iff]
               intro same
               exact outP (same ▸ mem_filter.mpr ⟨mem_insert_self z S,z0⟩)
             · simp [Finset.filter_insert,z0]
           have cardP := card_le_card sub
           rw [eq,fix,card_insert_of_notMem out]
           rw [show S.card+1-P.card=S.card-P.card+1 by omega,pow_succ]
           ring
      _ = _ := by rw [sum_const,card_powersetCard,nsmul_eq_mul]; simp only [Nat.cast_id]; ring
  have sum := sum_card_fiberwise_eq_card_filter F (range r) (fun f => (chooseZero f).card)
  simp only [mem_range] at sum
  have e : (univ.filter (fun f : Fin N→Fin (t+1) => f z∉L ∧ (chooseZero f).card<r)) =
      F.filter (fun f => (chooseZero f).card<r) := by ext; simp [F]
  change (univ.filter (fun f : Fin N→Fin (t+1) => f z∉L ∧ (chooseZero f).card<r)).card=_
  rw [e]
  simp_rw [← sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simpa only [Nat.mul_assoc] using slice i

/-- A nonuniform bound charges each vertex's actual internal degree. -/
theorem vertex_neighbor_cover_rational {N t r den : ℕ} (L : Finset (Fin (t+1))) (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (d cost : Fin N → ℕ) (dpos : ∀ z∈K, 1≤d z) (full : ∀ z∈K, d z≤degIn G K z)
    (rate : ∀ z∈K, den*(L.card*(t+1)^(d z)+((t+1)-L.card)*∑ i∈range r, (d z).choose i*(L.card^i*((t+1)-L.card)^(d z-i))) ≤ cost z*(t+1)^(d z+1)) :
    ∃ Q⊆K, den*Q.card≤ ∑ z∈K,cost z ∧ ∀ z∈K, z∉Q → r≤degIn G Q z := by
  classical
  by_cases nonempty : K.Nonempty
  swap
  · have empty := not_nonempty_iff_eq_empty.mp nonempty
    subst K
    exact ⟨∅,by simp,by simp,by simp⟩
  let A := Fin N → Fin (t+1)
  let F := (univ : Finset A)
  let seed (f : A) := K.filter (fun z => f z∈L)
  let bad (f : A) := K.filter (fun z => f z∉L ∧ degIn G (seed f) z<r)
  let cover (f : A) := seed f ∪ bad f
  have enough (x) (hx : x∈K) : d x+1≤N := by
    have deg : (K.filter (G.Adj x)).card≤K.card := card_le_card (filter_subset ..)
    have cap := card_le_univ K
    rw [Fintype.card_fin] at cap
    have out : x∉K.filter (G.Adj x) := by simp
    have lhs := card_le_card (insert_subset hx (filter_subset (G.Adj x) K))
    rw [card_insert_of_notMem out] at lhs
    have := full x hx
    change d x≤(K.filter (G.Adj x)).card at this
    omega
  have one (z : Fin N) : (F.filter (fun f => f z∈L)).card=L.card*(t+1)^(N-1) := by
    have total := sum_card_fiberwise_eq_card_filter F L (fun f => f z)
    rw [←total]
    calc ∑ i∈L, (F.filter (fun f => f z=i)).card = ∑ _i∈L,(t+1)^(N-1) := by
           apply sum_congr rfl
           intro i _
           have h := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (Fin (t+1))) z (mem_univ i)
           simpa only [Fintype.piFinset_univ,card_univ,Fintype.card_fin] using h
         _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl
  have few (z : Fin N) (zh : z∈K) : (F.filter (fun f => f z∉L ∧ degIn G (seed f) z<r)).card ≤
      (∑ i∈range r, (d z).choose i*(L.card^i*((t+1)-L.card)^(d z-i)))*((t+1)-L.card)*(t+1)^(N-(d z+1)) := by
    have deg : d z≤(K.filter (G.Adj z)).card := full z zh
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq deg
    have zout : z∉S := fun zs => G.loopless.irrefl _ (mem_filter.mp (sub zs)).2
    have b := rational_bad L (r:=r) S z zout
    rw [card] at b
    apply le_trans _ b.le
    apply card_le_card
    intro f hf
    have lt := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,lt.1,?_⟩
    refine lt_of_le_of_lt (card_le_card ?_) lt.2
    intro x hx
    obtain ⟨sx,col⟩ := mem_filter.mp hx
    obtain ⟨kx,adj⟩ := mem_filter.mp (sub sx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨kx,col⟩,adj⟩
  have localRate (z) (hz : z∈K) :
      den*((F.filter (fun f => f z∈L)).card+(F.filter (fun f => f z∉L ∧ degIn G (seed f) z<r)).card) ≤ cost z*F.card := by
    have sizeable := enough z hz
    have positive := dpos z hz
    have split : (t+1)^(N-1)=(t+1)^(d z)*(t+1)^(N-(d z+1)) := by rw [← pow_add];congr 1;omega
    have fact : (t+1)^N=(t+1)^(d z+1)*(t+1)^(N-(d z+1)) := by rw [←pow_add,Nat.add_sub_of_le sizeable]
    have size : F.card=(t+1)^N := by simp [F,A]
    rw [one,split,size,fact]
    calc _ ≤ den*(L.card*((t+1)^(d z)*(t+1)^(N-(d z+1)))+
        (∑ i∈range r,(d z).choose i*(L.card^i*((t+1)-L.card)^(d z-i)))*((t+1)-L.card)*(t+1)^(N-(d z+1))) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (few z hz) _)
        _ = (den*(L.card*(t+1)^(d z)+((t+1)-L.card)*∑ i∈range r,(d z).choose i*(L.card^i*((t+1)-L.card)^(d z-i))))*(t+1)^(N-(d z+1)) := by ring
        _ ≤ (cost z*(t+1)^(d z+1))*(t+1)^(N-(d z+1)) := Nat.mul_le_mul_right _ (rate z hz)
        _ = _ := by ring
  have sumSeed : (∑ f∈F, (seed f).card) = ∑ z∈K, (F.filter (fun f => f z∈L)).card := by
    simp only [seed,card_filter]
    rw [sum_comm]
  have sumBad : (∑ f∈F, (bad f).card) = ∑ z∈K, (F.filter (fun f => f z∉L ∧ degIn G (seed f) z<r)).card := by
    simp only [bad,card_filter]
    rw [sum_comm]
  have total := (sum_le_sum (s:=F) (fun f _ => card_union_le (seed f) (bad f))).trans_eq (sum_add_distrib ..)
  change ∑ f∈F,(cover f).card ≤ _ at total
  rw [sumSeed,sumBad,←Finset.sum_add_distrib] at total
  have scaled := sum_le_sum localRate
  rw [←Finset.mul_sum,←Finset.sum_mul] at scaled
  have bound := (Nat.mul_le_mul_left den total).trans scaled
  obtain ⟨f,_,best⟩ := exists_min_image F (fun f => (cover f).card) univ_nonempty
  have le := sum_le_sum (s:=F) (fun g hg => best g hg)
  simp only [sum_const,nsmul_eq_mul] at le
  have pos : 0<F.card := card_pos.mpr univ_nonempty
  refine ⟨cover f,union_subset (filter_subset ..) (filter_subset ..),?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ pos
    calc den*(cover f).card*F.card = den*(F.card*(cover f).card) := by ring
         _ ≤ den*(∑ f∈F,(cover f).card) := Nat.mul_le_mul_left _ le
         _ ≤ _ := bound
  · intro z hz out
    have good : r ≤ degIn G (seed f) z := by
      by_contra! small
      by_cases seed : f z∈L
      · exact out (mem_union_left _ (mem_filter.mpr ⟨hz,seed⟩))
      · exact out (mem_union_right _ (mem_filter.mpr ⟨hz,seed,small⟩))
    exact good.trans (card_le_card (filter_subset_filter _ (subset_union_left (s₁:=seed f) (s₂:=bad f))))

end Erdos561.FitBdryDegreeBounds
