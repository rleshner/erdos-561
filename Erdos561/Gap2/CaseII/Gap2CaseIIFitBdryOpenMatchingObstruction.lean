module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigCore

public section

open Finset SimpleGraph

namespace Erdos561

private lemma matching_threshold {s t E k : ℕ} (hs : s ≤ E) (ht : t ≤ 2*E+1)
    (hk : 1 ≤ k) (hks : k ≤ s-1) (st : 1 ≤ s) :
    k+t-1+(k+t-1)/(k+1) ≤ t+E := by
  have ke : k+1 ≤ E := by linarith only [Nat.sub_add_cancel st,hks,hs]
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ke
  have hi : 1 ≤ k+t := hk.trans (Nat.le_add_right ..)
  have cap : k+t-1 < (b+3)*(k+1) := by
    subst k E
    nlinarith only [ht,Nat.sub_add_cancel hi,Nat.zero_le (a*b)]
  have hd := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr cap
  linarith only [hd,hb,Nat.sub_add_cancel hi]

/-- If a graph arrows the pair but its matching number misses the full family
length, the universal matching estimate must fail at an actual integer index. -/
theorem fitBdry_pair_matching_index {N : ℕ} {G : SimpleGraph (Fin N)} {A B : List ℕ}
    (a : IsValidSeq A) (b : IsValidSeq B) (arr : Arrows G (starForestL A) (starForestL B))
    (small : matchingNum G < A.length+B.length-1) :
    ∃ k, 1≤k ∧ k≤A.length-1 ∧ B.length+excessSum B < k+B.length-1+(k+B.length-1)/(k+1) := by
  have hsum : (∑ j : Fin B.length,B[j])=B.length+excessSum B := by
    calc
      _ = ∑ j : Fin B.length, (1+(B[j]-1)) := by
        apply sum_congr rfl; intro j _
        rw [Nat.add_comm]
        exact (Nat.sub_add_cancel (b.2.1 _ (List.getElem_mem j.isLt))).symm
      _ = _ := by simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,excessSum]
  by_contra! H
  apply (Nat.not_le_of_lt small)
  apply matchingNum_ge_of_arrows (isValidSeq_length_pos a) (isValidSeq_length_pos b) G
    (fun i : Fin A.length => A[i]) (fun j : Fin B.length => B[j])
    (fun i => a.2.1 _ (List.getElem_mem i.isLt)) (fun j => b.2.1 _ (List.getElem_mem j.isLt)) _ arr
  intro k hk hks
  rw [hsum]
  exact H k hk hks

/-- Excess on either color is limited by the opposing list length or by half
of its own list length whenever the full matching number is unavailable. -/
theorem fitBdry_pair_matching_obstruction {N : ℕ} {G : SimpleGraph (Fin N)} {A B : List ℕ}
    (a : IsValidSeq A) (b : IsValidSeq B) (arr : Arrows G (starForestL A) (starForestL B))
    (small : matchingNum G < A.length+B.length-1) :
    (excessSum B < A.length ∨ 2*excessSum B+1 < B.length) ∧
    (excessSum A < B.length ∨ 2*excessSum A+1 < A.length) := by
  have side {L R : List ℕ} (l : IsValidSeq L) (r : IsValidSeq R)
      (arrow : Arrows G (starForestL L) (starForestL R))
      (low : matchingNum G < L.length+R.length-1) :
      excessSum R < L.length ∨ 2*excessSum R+1 < R.length := by
    obtain ⟨k,hk,hks,fail⟩ := fitBdry_pair_matching_index l r arrow low
    by_contra! H
    exact (Nat.not_le_of_lt fail) (matching_threshold H.1 H.2 hk hks (isValidSeq_length_pos l))
  exact ⟨side a b arr small,side b a (arrows_symm arr) (by rwa [Nat.add_comm])⟩

private lemma source_length {c : CaseIICtx} (hk : c.k=0) {A B : List ℕ} (ha : (A,B) ∈ c.F) :
    A.length+B.length+c.d=c.n.length+c.m.length := by
  obtain ⟨⟨na,nb⟩,x,hx,j,hj,ea,eb⟩ := mem_shiftFam_iff.mp ha
  have je : j=0 := Nat.le_zero.mp (hk ▸ hj)
  subst j
  change A=dropSeqIter (c.n.drop x) 0 at ea
  change B=dropSeqIter (c.m.drop (c.d-x)) (c.k-0) at eb
  rw [dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))] at ea
  rw [hk,Nat.sub_zero,dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))] at eb
  have npos : 1≤A.length := List.length_pos_iff.mpr na
  have mpos : 1≤B.length := List.length_pos_iff.mpr nb
  rw [ea,List.length_drop] at npos ⊢
  rw [eb,List.length_drop] at mpos ⊢
  have nx := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp npos)
  have mx := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp mpos)
  linarith only [Nat.sub_add_cancel nx,Nat.sub_add_cancel mx,Nat.sub_add_cancel (c.hS x hx)]

private lemma source_matching_upper {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) : matchingNum c.G ≤ A.length+B.length-2 := by
  have ab := c.hF_val _ m
  have len : lenFam c.F ≤ A.length+B.length-1 := by
    apply Finset.sup_le
    rintro ⟨L,R⟩ h
    change L.length+R.length-1 ≤ _
    have eq := Nat.add_right_cancel ((source_length top.hk0 h).trans (source_length top.hk0 m).symm)
    rw [eq]
  have apos : 1 ≤ A.length := isValidSeq_length_pos ab.1
  have bpos : 1 ≤ B.length := isValidSeq_length_pos ab.2
  have lp : 1 ≤ lenFam c.F := le_trans (by omega : 1 ≤ A.length+B.length-1) (le_sup (f := fun p : List ℕ × List ℕ => p.1.length+p.2.length-1) m)
  have sumpos : 2 ≤ A.length+B.length := by linarith only [apos,bpos]
  linarith only [top.hnu,len,Nat.sub_add_cancel lp,Nat.sub_add_cancel sumpos,
    Nat.sub_add_cancel (le_trans (by decide : 1≤2) sumpos)]

/-- The full matching obstruction applies separately at every actual source
shift, since all nonempty pairs in the zero-offset family have the same length. -/
theorem fitBdry_source_matching_obstruction {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) :
    (excessSum B < A.length ∨ 2*excessSum B+1 < B.length) ∧
    (excessSum A < B.length ∨ 2*excessSum A+1 < A.length) := by
  have ab := c.hF_val _ m
  apply fitBdry_pair_matching_obstruction ab.1 ab.2 (c.hG _ m)
  have ap : 1 ≤ A.length := isValidSeq_length_pos ab.1
  have bp : 1 ≤ B.length := isValidSeq_length_pos ab.2
  have := source_matching_upper top m
  change matchingNum c.G < A.length+B.length-1
  omega

/-- The parity-refined matching index for every nonempty source pair. -/
theorem fitBdry_source_cpw_index {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) :
    ∃ k, 1≤k ∧ k≤A.length-1 ∧ 2+excessSum B ≤
      k-k/c.D+min ((k+B.length-1)/(k+1)) (1+evenCountL B) := by
  classical
  exact cpw_of_arrows_lt_len ((by decide : 3 ≤ 5).trans c.hD5) c.G c.hdegG
    (c.hF_val _ m).1 (c.hF_val _ m).2 (c.hG _ m) (source_matching_upper top m)

/-- The parity discount bounds the excess even for arbitrarily long blue lists. -/
theorem fitBdry_source_parity_bound {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) : 2+excessSum B ≤ A.length+evenCountL B := by
  obtain ⟨k,_,ks,cap⟩ := fitBdry_source_cpw_index top m
  have le := min_le_right ((k+B.length-1)/(k+1)) (1+evenCountL B)
  have ak := isValidSeq_length_pos (c.hF_val _ m).1
  change 1 ≤ A.length at ak
  linarith only [cap,le,ks,Nat.sub_le k (k/c.D),Nat.sub_add_cancel ak]

private lemma parity_sum {B : List ℕ} (hb : IsValidSeq B) :
    2*(∑ j : Fin B.length, (B[j]-1)/2) + evenCountL B = excessSum B := by
  classical
  have even : evenCountL B = ∑ j : Fin B.length, if Even B[j] then 1 else 0 := by
    simp only [evenCountL,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_one]
  rw [even,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have per (x : ℕ) (hp : 1≤x) : 2*((x-1)/2)+(if Even x then 1 else 0)=x-1 := by
    split_ifs with hi <;> rw [Nat.even_iff] at hi <;> omega
  exact per B[i] (hb.2.1 _ (List.getElem_mem i.isLt))

/-- The matching index charges every pair of excess blue edges, even after
paying one unit for each full block of `D` index positions. -/
theorem fitBdry_source_parity_charge_index {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) :
    ∃ k, k < A.length ∧ 1+2*(∑ i : Fin B.length, (B[i]-1)/2) ≤ k-k/c.D := by
  obtain ⟨k,_,ks,cpw⟩ := fitBdry_source_cpw_index top m
  have room := min_le_right ((k+B.length-1)/(k+1)) (1+evenCountL B)
  have pos := isValidSeq_length_pos (c.hF_val _ m).1
  exact ⟨k, by linarith only [ks,Nat.sub_add_cancel pos],
    by linarith only [parity_sum (c.hF_val _ m).2,cpw,room]⟩

/-- A degree-3 or degree-4 star costs two units of the opposite list length,
a degree-5 or degree-6 star costs four, and similarly at higher degrees. -/
theorem fitBdry_source_parity_charge {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) :
    2+2*(∑ j : Fin B.length, (B[j]-1)/2) ≤ A.length := by
  obtain ⟨k,ks,charge⟩ := fitBdry_source_parity_charge_index top m
  linarith only [ks,charge,Nat.sub_le k (k/c.D)]

/-- Threshold form of the parity charge, including a factor of two at height three. -/
theorem fitBdry_source_parity_count {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) (h : ℕ) :
    2+2*((h-1)/2)*countGe B h ≤ A.length := by
  classical
  have eq : ((h-1)/2)*countGe B h = ∑ j : Fin B.length, if h≤B[j] then (h-1)/2 else 0 := by
    rw [countGe_eq_card_fin,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  have le : ((h-1)/2)*countGe B h ≤ ∑ j : Fin B.length, (B[j]-1)/2 := by
    rw [eq]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · exact Nat.div_le_div_right (Nat.sub_le_sub_right hi 1)
    · exact Nat.zero_le _
  rw [Nat.mul_assoc]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) 2).trans (fitBdry_source_parity_charge top m)

end Erdos561
