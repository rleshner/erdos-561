module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHighClose
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

private theorem three_le_sum {α : Type*} [DecidableEq α] {S : Finset α} {x y z : α}
    (hx : x∈S) (hy : y∈S.erase x) (hz : z∈(S.erase x).erase y) (f : α → ℕ) :
    f x+f y+f z≤∑ k∈S, f k := by
  have hy' := mem_erase.mp hy
  have hz' := mem_erase.mp hz
  have sub : {z,y,x}⊆S := insert_subset (mem_of_mem_erase (mem_of_mem_erase hz))
    (insert_subset hy'.2 (singleton_subset_iff.mpr hx))
  have le := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
  have zx := (mem_erase.mp hz'.2).1
  simp only [sum_insert (show z∉{y,x} by simp [hz'.1,zx]),
    sum_insert (show y∉{x} by simpa using hy'.1),sum_singleton] at le
  omega

private theorem pure_gain_three_of {c : CaseIICtx} {j h t a₁ b₁ mult : ℕ} (w : TrappedWitness c j)
    {A B : Finset (Fin c.N)} (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (bigA : w.w_star/2+c.Bonus+1 < A.card/2) (bigB : w.w_star/2+c.Bonus+1 < B.card/2)
    (enough : c.D≤h-1+t)
    (cover : ∀ K∈c.Ks.toFinset, ∃ Q⊆K, a₁*Q.card≤b₁*K.card ∧ ∀ z∈K,z∉Q→t≤degIn c.G Q z)
    (rates : (a₁=8 ∧ b₁=3 ∧ mult=6) ∨ (a₁=15 ∧ b₁=7 ∧ mult=1)) :
    12*tauAB c.G (h-1) 0+mult*w.w_star ≤ 12*(c.Δ+tauAB c.H (h-1) 0)+6*(c.Bonus+1) := by
  classical
  let S := c.Ks.toFinset
  let wt (K : Finset (Fin c.N)) := K.card/2
  let part (K : Finset (Fin c.N)) := if h : K∈S then (cover K h).choose else ∅
  let Q := S.biUnion part
  have coverCard K (hk : K∈S) : a₁*(part K).card≤b₁*(2*wt K+1) := by
    have odd : K.card=2*wt K+1 := c.hodd K (List.mem_toFinset.mp hk)
    have size := (cover K hk).choose_spec.2.1
    simp only [part,dif_pos hk]
    exact size.trans_eq (congrArg (b₁*·) odd)
  have hit K (mem : K∈c.Ks) z (hz : z∈K) (away : z∉Q) : t≤degIn c.G Q z := by
    have hk : K∈S := List.mem_toFinset.mpr mem
    have sub : part K ⊆ Q := fun x hx => mem_biUnion.mpr ⟨K,hk,hx⟩
    have out : z∉part K := fun h => away (sub h)
    simp only [part,dif_pos hk] at out
    apply ((cover K hk).choose_spec.2.2 z hz out).trans (card_le_card (filter_subset_filter _ ?_))
    simpa only [part,dif_pos hk] using sub
  have tau := fitBdry_component_pure_tau Q hit enough
  let gain (K : Finset (Fin c.N)) := wt K-(part K).card
  have id K (hk : K∈S) : gain K+(part K).card=wt K := by
    have h := coverCard K hk
    exact Nat.sub_add_cancel (by rcases rates with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> omega)
  have total := sum_congr rfl id
  rw [sum_add_distrib] at total
  change (∑ K∈S, gain K)+(∑ K∈S, (part K).card)=(∑ K∈S, wt K) at total
  have count : Q.card≤∑ K∈S, (part K).card := card_biUnion_le
  have weight : (∑ K∈S, wt K)+c.X.card=c.Δ := by rw [List.sum_toFinset _ c.hnd]; rfl
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have aS : A∈S := mem_of_mem_erase a
  have bS : B∈S := mem_of_mem_erase (mem_of_mem_erase b)
  have whole := three_le_sum star a b gain
  have gw := id _ star
  have ga := id A aS
  have gb := id B bS
  have qw := coverCard _ star
  have qa := coverCard A aS
  have qb := coverCard B bS
  change w.w_star/2+c.Bonus+1<wt A at bigA
  change w.w_star/2+c.Bonus+1<wt B at bigB
  change _=w.w_star at gw
  change _≤b₁*(2*w.w_star+1) at qw
  have bp := c.hBonus_pos
  rcases rates with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

private theorem pure_gain_three {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    {A B : Finset (Fin c.N)} (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (bigA : w.w_star/2+c.Bonus+1 < A.card/2) (bigB : w.w_star/2+c.Bonus+1 < B.card/2)
    (regime : (9≤c.D ∧ h=c.D) ∨ (17≤c.D ∧ c.D≤h+1)) :
    12*tauAB c.G (h-1) 0+6*w.w_star ≤ 12*(c.Δ+tauAB c.H (h-1) 0)+6*(c.Bonus+1) := by
  have degrees K (hk : K∈c.Ks.toFinset) z (hz : z∈K) : c.D-bdryDef c.G c.D K≤degIn c.G K z := by
    have d : c.D-degIn c.G K z≤bdryDef c.G c.D K :=
      single_le_sum (f:=fun x=>c.D-degIn c.G K x) (fun _ _ => Nat.zero_le _) hz
    omega
  rcases regime with ⟨hd,rfl⟩|⟨hd,hi⟩
  · apply pure_gain_three_of w a b bigA bigB (show c.D≤c.D-1+1 by omega) _ (.inl ⟨rfl,rfl,rfl⟩)
    intro K hk
    apply fitBdry_one_neighbor_set_seven (D:=7) c.G K le_rfl
    intro z hz
    have := (c.hK_bounds (List.mem_toFinset.mp hk)).1
    have := degrees K hk z hz
    omega
  · apply pure_gain_three_of w a b bigA bigB (show c.D≤h-1+2 by omega) _ (.inl ⟨rfl,rfl,rfl⟩)
    intro K hk
    apply fitBdry_two_neighbor_set (D:=12) c.G K le_rfl
    intro z hz
    have := (c.hK_bounds (List.mem_toFinset.mp hk)).1
    have := degrees K hk z hz
    omega

private lemma triple_arithmetic {w a b B e g x y z p q r W base win lo hi : ℕ}
    (sum : x+y+z≤g) (wa : w/2+B+1<a) (wb : w/2+B+1<b)
    (rs : w≤x+p) (as_ : a≤y+q) (bs : b≤z+r) (paid : W+g≤base+e)
    (rate : (win=6 ∧ lo=12 ∧ hi=7) ∨ (win=5 ∧ lo=9 ∧ hi=5) ∨ (win=1 ∧ lo=8 ∧ hi=5))
    (caps : (3*p≤2*w+1+B ∧ 3*q≤2*a+1+B ∧ 3*r≤2*b+1+B ∧ lo*e≤2*w+B+1) ∨
      (4*p≤2*w+1+B ∧ 4*q≤2*a+1+B ∧ 4*r≤2*b+1+B ∧ hi*e≤2*w+B+1)) :
    12*W+win*w≤12*base+6*(B+1) := by
  rcases rate with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rcases caps with h|h <;> omega

private theorem mixed_gain_three {c : CaseIICtx} {j h u v win : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K∈c.Ks, K.card≤w.K_star.card)
    {A B : Finset (Fin c.N)} (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (bigA : w.w_star/2+c.Bonus+1 < A.card/2) (bigB : w.w_star/2+c.Bonus+1 < B.card/2)
    (regime : (12≤h ∧ win=6) ∨ (9≤h ∧ win=5) ∨ (8≤h ∧ win=1)) (hu : 2≤u) (hv : 2≤v) (eq : u+v=h+1)
    {L R : List ℕ} (mem : (L,R)∈c.F) (red : 1≤countGe L u) (blue : 1≤countGe R v)
    (width : layerW c.F h=countGe L u+countGe R v-1) :
    12*layerW c.F h+win*w.w_star ≤ 12*(c.Δ+tauAB c.H (u-1) (v-1))+6*(c.Bonus+1) := by
  classical
  let S := c.Ks.toFinset
  let wt (K : Finset (Fin c.N)) := K.card/2
  let num (K : Finset (Fin c.N)) := K.card+bdryDef c.G c.D K
  let cap (K : Finset (Fin c.N)) := max (num K/(u+1)) (num K/(v+1))
  let gain (K : Finset (Fin c.N)) := wt K-cap K
  let lo := if win=6 then 12 else if win=5 then 9 else 8
  let hi := if win=6 then 7 else 5
  have nums : ((win=6 ∧ lo=12 ∧ hi=7) ∨ (win=5 ∧ lo=9 ∧ hi=5) ∨ (win=1 ∧ lo=8 ∧ hi=5)) ∧
      lo≤h ∧ 2*hi≤h+3 := by
    rcases regime with ⟨g,rfl⟩|⟨g,rfl⟩|⟨g,rfl⟩ <;> simp [lo,hi] <;> omega
  let e := (2*w.w_star+c.Bonus+1)/(if min u v=2 then lo else hi)
  have numerator (K : Finset (Fin c.N)) (mem : K∈c.Ks) :
      num K ≤ 2*wt K+1+c.Bonus ∧ num K≤2*w.w_star+1+c.Bonus := by
    have odd : K.card=2*wt K+1 := c.hodd _ mem
    have bh := top.hbdry_bonus _ mem
    have le := maximal _ mem
    rw [w.hK_card] at le
    dsimp [num]
    omega
  have overlap (K : Finset (Fin c.N)) (mem : K∈c.Ks) :
      min (num K/(u+1)) (num K/(v+1)) ≤ e+1 := by
    have size := (numerator _ mem).2
    have up {d : ℕ} (pos : 0<d) (enough : d≤max (u+1) (v+1)) :
        min (num K/(u+1)) (num K/(v+1)) ≤ (2*w.w_star+c.Bonus+1)/d := by
      have z : num K≤2*w.w_star+c.Bonus+1 := by omega
      rcases le_max_iff.mp enough with l|l
      · exact (min_le_left ..).trans ((Nat.div_le_div_left (by omega) (by omega)).trans (Nat.div_le_div_right z (c:=d)))
      · exact (min_le_right ..).trans ((Nat.div_le_div_left (by omega) (by omega)).trans (Nat.div_le_div_right z (c:=d)))
    apply Nat.le_succ_of_le
    dsimp only [e]
    split_ifs with low <;> apply up <;> omega
  have pay := fitBdry_component_allocation hu hv mem red blue width overlap
  change layerW c.F h+(∑ K∈S,gain K) ≤ c.Δ+tauAB c.H (u-1) (v-1)+e at pay
  have discount (K : Finset (Fin c.N)) (mem : K∈c.Ks) {m : ℕ} (mu : m≤u+1) (mv : m≤v+1) :
      m*cap K≤2*wt K+1+c.Bonus := by
    have z := (numerator K mem).1
    have l := Nat.mul_le_mul_right (num K/(u+1)) mu
    have r := Nat.mul_le_mul_right (num K/(v+1)) mv
    have lu := (Nat.mul_div_le (num K) (u+1))
    have rv := (Nat.mul_div_le (num K) (v+1))
    dsimp only [cap]
    rcases le_total (num K/(u+1)) (num K/(v+1)) with c|c
    · rw [max_eq_right c]; omega
    · rw [max_eq_left c]; omega
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have aS : A∈c.Ks := List.mem_toFinset.mp (mem_of_mem_erase a)
  have bS : B∈c.Ks := List.mem_toFinset.mp (mem_of_mem_erase (mem_of_mem_erase b))
  have sum := three_le_sum star a b gain
  have ov := Nat.mul_div_le (2*w.w_star+c.Bonus+1) (if min u v=2 then lo else hi)
  change _*e≤_ at ov
  change w.w_star/2+c.Bonus+1<wt A at bigA
  change w.w_star/2+c.Bonus+1<wt B at bigB
  have gs : wt w.K_star≤gain w.K_star+cap w.K_star := by dsimp only [gain]; omega
  have ga : wt A≤gain A+cap A := by dsimp only [gain]; omega
  have gb : wt B≤gain B+cap B := by dsimp only [gain]; omega
  change w.w_star≤_ at gs
  apply triple_arithmetic sum bigA bigB gs ga gb pay nums.1
  by_cases low : min u v=2
  · rw [if_pos low] at ov
    have disc K (hk : K∈c.Ks) := discount K hk (show 3≤u+1 by omega) (show 3≤v+1 by omega)
    have ca := disc A aS
    have cb := disc B bS
    have cs := disc w.K_star w.hK
    change _≤2*w.w_star+1+c.Bonus at cs
    exact .inl ⟨cs,ca,cb,ov⟩
  · rw [if_neg low] at ov
    have disc K (hk : K∈c.Ks) := discount K hk (show 4≤u+1 by omega) (show 4≤v+1 by omega)
    have ca := disc A aS
    have cb := disc B bS
    have cs := disc w.K_star w.hK
    change _≤2*w.w_star+1+c.Bonus at cs
    exact .inr ⟨cs,ca,cb,ov⟩

private theorem three_row {c : CaseIICtx} {j h win : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K∈c.Ks, K.card≤w.K_star.card)
    {A B : Finset (Fin c.N)} (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (bigA : w.w_star/2+c.Bonus+1 < A.card/2) (bigB : w.w_star/2+c.Bonus+1 < B.card/2)
    (regime : (17≤c.D ∧ c.D≤h+1 ∧ win=6) ∨ (9≤c.D ∧ h=c.D ∧ win=5) ∨ (9≤c.D ∧ h=c.D-1 ∧ win=1)) :
    win*w.w_star≤12*fitBdrySplitSlack c h+6*(c.Bonus+1) := by
  have high : 8≤h := by rcases regime with t|t|t <;> omega
  obtain endpoint|⟨L,R,u,v,mem,hu,hv,eq,red,blue,_,width⟩ :=
    fitBdry_width_endpoint_or_interior top (h:=h) (by omega)
  · have slack := fitBdry_split_slack (c:=c) (h:=h) (a:=h-1) (b:=0) (Nat.add_zero _)
    rcases regime with ⟨large,hi,rfl⟩|⟨large,rfl,rfl⟩|⟨large,rfl,rfl⟩
    · have paid := pure_gain_three w a b bigA bigB (.inr ⟨large,hi⟩)
      omega
    · have paid := pure_gain_three w a b bigA bigB (.inl ⟨large,rfl⟩)
      omega
    · have cover K (hk : K∈c.Ks.toFinset) : ∃ Q⊆K, 15*Q.card≤7*K.card ∧ ∀ z∈K,z∉Q→2≤degIn c.G Q z := by
        apply fitBdry_two_neighbor_set_eight (D:=8) c.G K le_rfl
        intro z hz
        have d : c.D-degIn c.G K z≤bdryDef c.G c.D K :=
          single_le_sum (f:=fun x=>c.D-degIn c.G K x) (fun _ _ => Nat.zero_le _) hz
        have bounds := c.hK_bounds (List.mem_toFinset.mp hk)
        omega
      have paid := pure_gain_three_of (h:=c.D-1) w a b bigA bigB (show c.D≤c.D-1-1+2 by omega)
        cover (.inr ⟨rfl,rfl,rfl⟩)
      omega
  · have sel : (12≤h ∧ win=6) ∨ (9≤h ∧ win=5) ∨ (8≤h ∧ win=1) := by
      rcases regime with t|t|t <;> omega
    have paid := mixed_gain_three top w maximal a b bigA bigB sel hu hv eq mem red blue width
    have gain := fitBdry_split_slack (c:=c) (h:=h) (a:=u-1) (b:=v-1) (by omega)
    omega

private theorem sum_two_slacks (c : CaseIICtx) {i : ℕ} (low : i≤c.D-1) :
    fitBdrySplitSlack c c.D+fitBdrySplitSlack c (c.D-1) ≤ ∑ h∈Icc i c.D, fitBdrySplitSlack c h := by
  have dg := c.hD5
  have sub : {c.D,c.D-1}⊆Icc i c.D := by simp only [insert_subset_iff,singleton_subset_iff,mem_Icc]; omega
  have le := sum_le_sum_of_subset_of_nonneg (f:=fitBdrySplitSlack c) sub (fun _ _ _ => Nat.zero_le _)
  rwa [sum_insert (by simp;omega),sum_singleton] at le

/-- Three sufficiently large components pay the one-sided matching bound on the last two layers. -/
theorem fitBdry_blue_three_large {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ k∈c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v≠1)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2)
    {A B : Finset (Fin c.N)} (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (bigA : w.w_star/2+c.Bonus+1 < A.card/2) (bigB : w.w_star/2+c.Bonus+1 < B.card/2)
    (large : 9≤c.D) : c.Goal := by
  have one := three_row top w o.hK_max a b bigA bigB (.inr (.inl ⟨large,rfl,rfl⟩))
  have two := three_row top w o.hK_max a b bigA bigB (.inr (.inr ⟨large,rfl,rfl⟩))
  have total := sum_two_slacks c (i:=3) (by omega)
  apply fitBdry_blue_split_budget top w o hno trigger
  omega

theorem fitBdry_double_three_large {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    {A B : Finset (Fin c.N)} (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (bigA : w.w_star/2+c.Bonus+1 < A.card/2) (bigB : w.w_star/2+c.Bonus+1 < B.card/2)
    (large : 17≤c.D) : c.Goal := by
  have one := three_row (h:=c.D) top w o.hK_max a b bigA bigB (.inl ⟨large,by omega,rfl⟩)
  have two := three_row (h:=c.D-1) top w o.hK_max a b bigA bigB (.inl ⟨large,by omega,rfl⟩)
  have total := sum_two_slacks c (i:=2) (by omega)
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have ab := Nat.div_le_div_right (c:=2) (o.hK_max _ (List.mem_toFinset.mp (mem_of_mem_erase a)))
  change A.card/2≤w.w_star at ab
  have wb := top.hbdry_bonus _ w.hK
  have vb := top.hbdry_bonus _ v.hK
  change w.b_star≤c.Bonus at wb
  change v.b_star≤c.Bonus at vb
  apply fitBdry_double_split_budget top w v o p
  omega

end Erdos561
