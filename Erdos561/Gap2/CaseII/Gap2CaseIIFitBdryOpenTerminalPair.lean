module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHighMixed
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenLastFour
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenRationalCover
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenReserved

/-! # Savings from two components in the terminal rows -/

public section

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2000000

namespace Erdos561.FitBdryDegreeBounds

/-- Truncating the required internal degree at `cap` bounds the total deficit
by both the actual component boundary and `(cap-1)/3`. -/
private theorem capped_deficit {c : CaseIICtx} {K : Finset (Fin c.N)} (mem : K∈c.Ks)
    {cap : ℕ} (large : cap≤c.D) :
    (∑ z∈K, (cap-degIn c.G K z)) ≤ min ((cap-1)/3) (bdryDef c.G c.D K) := by
  have base : (∑ z∈K, (cap-degIn c.G K z)) ≤ bdryDef c.G c.D K :=
    sum_le_sum (fun _ _ => Nat.sub_le_sub_right large _)
  apply le_min _ base
  by_cases thin : ∃ z∈K, degIn c.G K z<cap
  · obtain ⟨z,hz,low⟩ := thin
    have rest := sum_le_sum (s:=K.erase z) (fun i _ => Nat.sub_le_sub_right large (degIn c.G K i))
    have one := sum_erase_add K (fun i => cap-degIn c.G K i) hz
    have all := sum_erase_add K (fun i => c.D-degIn c.G K i) hz
    change _ = bdryDef c.G c.D K at all
    have boundary := (c.hK_bounds mem).1
    omega
  · rw [sum_eq_zero (fun z hz => Nat.sub_eq_zero_of_le (by
        by_contra! low
        exact thin ⟨z,hz,low⟩))]
    exact Nat.zero_le _

/-- Choose internal neighbor covers in all components at the given sampling rate.
Every vertex saved against the half-cardinality allowance reduces the pure hitting number. -/
theorem component_cover_savings {c : CaseIICtx} {h row p rho fine low cap : ℕ}
    (large : cap≤c.D) (positive : 1≤low) (room : low≤cap) (degree : 3*low≤2*cap+3) (hp : p≤40)
    (table : ∀ {k}, k∈Icc low cap →
      1000*(p*40^k+(40-p)*∑ i∈range (row+1), k.choose i*(p^i*(40-p)^(k-i)))
      ≤ (rho+fine*(cap-k))*40^(k+1))
    (partBound : ∀ {q a z : ℕ}, z≤(cap-1)/3 → 1000*q≤rho*(2*a+1)+fine*z → q≤a)
    (enough : c.D≤h+(row+1)) :
    ∃ cost : Finset (Fin c.N) → ℕ,
      (∀ K∈c.Ks, cost K≤K.card/2 ∧
        1000*cost K ≤ rho*K.card+fine*(min ((cap-1)/3) (bdryDef c.G c.D K))) ∧
      tauAB c.G h 0+(∑ K∈c.Ks.toFinset, (K.card/2-cost K)) ≤ c.Δ+tauAB c.H h 0 := by
  classical
  let S := c.Ks.toFinset
  let wt (K : Finset (Fin c.N)) := K.card/2
  let b (K : Finset (Fin c.N)) := bdryDef c.G c.D K
  let charge (K : Finset (Fin c.N)) := min ((cap-1)/3) (b K)
  have cover (K) (mem : K∈S) :
      ∃ Q⊆K, 1000*Q.card ≤ rho*K.card+fine*charge K ∧ ∀ z∈K, z∉Q → row+1≤degIn c.G Q z := by
    have k := List.mem_toFinset.mp mem
    have debt := capped_deficit k large
    let d (z : Fin c.N) := min cap (degIn c.G K z)
    have deg (z) (hz : z∈K) : low≤d z := by
      have loss : c.D-degIn c.G K z ≤ b K :=
        single_le_sum (f:=fun i => c.D-degIn c.G K i) (fun _ _ => Nat.zero_le _) hz
      have bd : 3*b K<c.D := (c.hK_bounds k).1
      dsimp [d]
      omega
    obtain ⟨marks, _, cardL⟩ := Finset.exists_subset_card_eq
      (s:=(univ : Finset (Fin 40))) (n:=p) (by simpa using hp)
    let cost (z : Fin c.N) := rho + fine*(cap-d z)
    obtain ⟨Q,sub,rate,hits⟩:=vertex_neighbor_cover_rational (t:=39) (den:=1000) (r:=row+1) marks c.G K
      d cost (fun z hz => by have:=deg z hz;omega) (fun z _ => min_le_right ..) (fun z hz => by
        rw [cardL]
        exact table (mem_Icc.mpr ⟨deg z hz,min_le_left ..⟩))
    have deq (z) : cap-d z=cap-degIn c.G K z := by dsimp [d];omega
    simp only [cost,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,deq,←Finset.mul_sum] at rate
    rw [Nat.mul_comm K.card] at rate
    exact ⟨Q,sub,rate.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (fine) debt) _),hits⟩
  let part (K : Finset (Fin c.N)) := if hk : K∈S then (cover K hk).choose else ∅
  let Q := S.biUnion part
  have rate (K) (mem : K∈S) : 1000*(part K).card ≤ rho*K.card+fine*charge K := by
    simpa only [part,dif_pos mem] using (cover K mem).choose_spec.2.1
  have bounded (K) (mem : K∈S) : (part K).card ≤ wt K := by
    have k := List.mem_toFinset.mp mem
    have odd := c.hodd K k
    change K.card=2*wt K+1 at odd
    have upper := rate K mem
    rw [odd] at upper
    exact partBound (min_le_left ..) upper
  have kept (K) (mem : K∈c.Ks) (z) (hz : z∈K) (out : z∉Q) : row+1≤degIn c.G Q z := by
    have k : K∈S := List.mem_toFinset.mpr mem
    have sub : part K ⊆ Q := fun x hx => mem_biUnion.mpr ⟨K,k,hx⟩
    have out' : z∉part K := fun hz => out (sub hz)
    simp only [part,dif_pos k] at out'
    have hit := (cover K k).choose_spec.2.2 z hz out'
    simp only [part,dif_pos k] at sub
    exact hit.trans (card_le_card (filter_subset_filter _ sub))
  have tau := fitBdry_component_pure_tau Q kept enough
  refine ⟨fun K => (part K).card, fun K hk =>
    ⟨bounded K (List.mem_toFinset.mpr hk), rate K (List.mem_toFinset.mpr hk)⟩, ?_⟩
  have balance : (∑ K∈S, (wt K-(part K).card))+(∑ K∈S,(part K).card)=∑ K∈S,wt K := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun K hk => Nat.sub_add_cancel (bounded K hk))
  have cost : Q.card ≤ ∑ K∈S,(part K).card := card_biUnion_le
  have all : (∑ K∈S, wt K)+c.X.card=c.Δ := by dsimp [S,wt]; rw [List.sum_toFinset _ c.hnd]; rfl
  change tauAB c.G h 0+(∑ K∈S,(wt K-(part K).card)) ≤ _
  omega

/-- A row rate at every possible internal degree pays the pure bound for a pair of components. -/
theorem pure_row_pair {c : CaseIICtx} {j h row p rho fine low cap : ℕ}
    (w : TrappedWitness c j) (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (large : cap≤c.D) (small : c.D≤18) (positive : 1≤low) (room : low≤cap)
    (degree : 3*low≤2*cap+3) (hp : p≤40)
    (table : ∀ {k}, k∈Icc low cap →
      1000*(p*40^k+(40-p)*∑ i∈range (row+1), k.choose i*(p^i*(40-p)^(k-i)))
      ≤ (rho+fine*(cap-k))*40^(k+1))
    (partBound : ∀ {q a z : ℕ}, z≤5 → 1000*q≤rho*(2*a+1)+fine*z → q≤a)
    (enough : c.D≤(h-1)+(row+1)) (endpoint : layerW c.F h≤tauAB c.G (h-1) 0) :
    1000*(w.w_star+L.card/2) ≤ 1000*fitBdrySplitSlack c h
      +rho*(2*w.w_star+2*(L.card/2)+2)+fine*(w.b_star+bdryDef c.G c.D L) := by
  obtain ⟨cost,component,total⟩ := component_cover_savings large positive room degree hp table
    (fun {q a z} bz rate => partBound (by omega) rate) enough
  let gain (K : Finset (Fin c.N)) := K.card/2-cost K
  have sub : ({L,w.K_star} : Finset _) ⊆ c.Ks.toFinset :=
    insert_subset (List.mem_toFinset.mpr lm) (singleton_subset_iff.mpr (List.mem_toFinset.mpr w.hK))
  have two := sum_le_sum_of_subset_of_nonneg (f:=gain) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using ne),sum_singleton] at two
  have bound (K : Finset (Fin c.N)) (mem : K∈c.Ks) :
      1000*cost K ≤ rho*K.card+fine*bdryDef c.G c.D K :=
    (component K mem).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right ..)) _)
  have sw := Nat.sub_add_cancel (component _ w.hK).1
  have lw := Nat.sub_add_cancel (component _ lm).1
  change gain w.K_star+cost w.K_star=w.w_star at sw
  change gain L+cost L=L.card/2 at lw
  have sr := bound _ w.hK
  have lr := bound _ lm
  change 1000*cost w.K_star ≤ rho*w.K_star.card+fine*w.b_star at sr
  rw [w.hK_card] at sr
  rw [c.hodd L lm] at lr
  have merged := Nat.add_le_add sr lr
  have eq : rho*(2*w.w_star+1)+fine*w.b_star+
      (rho*(2*(L.card/2)+1)+fine*bdryDef c.G c.D L)=
      rho*(2*w.w_star+2*(L.card/2)+2)+fine*(w.b_star+bdryDef c.G c.D L) := by ring
  rw [eq] at merged
  change tauAB c.G (h-1) 0+(∑ K∈c.Ks.toFinset,gain K) ≤ _ at total
  have split := fitBdry_split_slack (c:=c) (h:=h) (a:=h-1) (b:=0) (Nat.add_zero _)
  omega

/-- The allocation on a mixed row gives a capacity for each component. Every
unused unit of capacity below its half-size offsets the row width. The error is
controlled by the largest of the smaller capacities in the two colors. -/
theorem component_mixed_savings {c : CaseIICtx} {j h u v : ℕ}
    (w : TrappedWitness c j) (maximal : ∀ K ∈ c.Ks, K.card≤w.K_star.card)
    (hu : 2≤u) (hv : 2≤v) {A B : List ℕ} (mem : (A,B)∈c.F)
    (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1) :
    ∃ (cap : Finset (Fin c.N) → ℕ) (P debt : ℕ),
      (∀ K∈c.Ks.toFinset, cap K≤K.card/2) ∧
      (∀ K∈c.Ks.toFinset, ∀ n, n≤min (u+1) (v+1) →
        n*cap K≤2*(K.card/2)+1+bdryDef c.G c.D K) ∧
      3*debt<c.D ∧ max (u+1) (v+1)*P≤2*w.w_star+1+debt ∧
      layerW c.F h+(∑ K∈c.Ks.toFinset, (K.card/2-cap K)) ≤ c.Δ+tauAB c.H (u-1) (v-1)+(P-1) := by
  classical
  let S := c.Ks.toFinset
  let b (K : Finset (Fin c.N)) := bdryDef c.G c.D K
  let q (K : Finset (Fin c.N)) := (K.card+b K)/(u+1)
  let p (K : Finset (Fin c.N)) := (K.card+b K)/(v+1)
  let cap (K : Finset (Fin c.N)) := max (q K) (p K)
  let both (K : Finset (Fin c.N)) := min (q K) (p K)
  let P := S.sup both
  have qu (K) : (u+1)*q K ≤ K.card+b K := Nat.mul_div_le ..
  have pv (K) : (v+1)*p K ≤ K.card+b K := Nat.mul_div_le ..
  have size (K) (hk : K∈S) (n) (hn : n≤min (u+1) (v+1)) :
      n*cap K≤2*(K.card/2)+1+b K := by
    have left := (Nat.mul_le_mul_right (q K) (hn.trans (min_le_left ..))).trans (qu K)
    have right := (Nat.mul_le_mul_right (p K) (hn.trans (min_le_right ..))).trans (pv K)
    rw [←c.hodd K (List.mem_toFinset.mp hk)]
    rcases le_total (q K) (p K) with order|order
    · simpa only [cap,max_eq_right order] using right
    · simpa only [cap,max_eq_left order] using left
  obtain ⟨E,he,peak⟩ := exists_mem_eq_sup S ⟨_,List.mem_toFinset.mpr w.hK⟩ both
  change P=min (q E) (p E) at peak
  have cardE := maximal E (List.mem_toFinset.mp he)
  rw [w.hK_card] at cardE
  refine ⟨cap,P,b E,?_,size,(c.hK_bounds (List.mem_toFinset.mp he)).1,?_,?_⟩
  · intro K hk
    have bound := size K hk 3 (by omega)
    have degree := (c.hK_bounds (List.mem_toFinset.mp hk)).2.2.2
    have bd : 3*b K<c.D := (c.hK_bounds (List.mem_toFinset.mp hk)).1
    omega
  · have left := (Nat.mul_le_mul_left (u+1) (peak.le.trans (min_le_left ..))).trans (qu E)
    have right := (Nat.mul_le_mul_left (v+1) (peak.le.trans (min_le_right ..))).trans (pv E)
    by_cases uv : u≤v
    · rw [max_eq_right (by omega : u+1≤v+1)]; omega
    · rw [max_eq_left (by omega : v+1≤u+1)]; omega
  · apply fitBdry_component_allocation hu hv mem red blue width
    intro K hk
    have : both K≤P := le_sup (f:=both) (List.mem_toFinset.mpr hk)
    change both K≤P-1+1
    omega

/-- Uniform bound for a mixed layer of height at least m. -/
theorem mixed_row_pair {c : CaseIICtx} {j h u v m : ℕ}
    (w : TrappedWitness c j) (maximal : ∀ K ∈ c.Ks, K.card ≤ w.K_star.card)
    (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (large : 12≤c.D) (small : c.D≤18) (lo : 9≤m) (hi : m≤14) (high : m≤h) (eq : u+v=h+1) (hu : 2≤u) (hv : 2≤v)
    {A B : List ℕ} (mem : (A,B) ∈ c.F) (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1) :
    m*(w.w_star+L.card/2)+3*m ≤ 3*m*fitBdrySplitSlack c h+6*w.w_star+
      m*(w.b_star+bdryDef c.G c.D L+2)+18 := by
  classical
  let S := c.Ks.toFinset
  let wt (K : Finset (Fin c.N)) := K.card/2
  obtain ⟨cap,P,debt,fits,size,bE,du,cost⟩ := component_mixed_savings w maximal hu hv mem red blue width
  let gain (K : Finset (Fin c.N)) := wt K-cap K
  let den := max (u+1) (v+1)
  change den*P ≤ _ at du
  change layerW c.F h+(∑ K∈S,gain K) ≤ _ at cost
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have three (K) (hk : K∈S) := size K hk 3 (by omega)
  have sc : 3*cap w.K_star≤2*w.w_star+1+w.b_star := three _ star
  have sg : gain w.K_star+cap w.K_star=w.w_star := Nat.sub_add_cancel (fits _ star)
  have ls : L∈S := List.mem_toFinset.mpr lm
  have pair : ({L,w.K_star} : Finset _) ⊆ S := insert_subset ls (singleton_subset_iff.mpr star)
  have two := sum_le_sum_of_subset_of_nonneg (f:=gain) pair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using ne),sum_singleton] at two
  have lg := Nat.sub_add_cancel (fits L ls)
  change gain L+cap L=L.card/2 at lg
  have lc : 3*cap L≤2*(L.card/2)+1+bdryDef c.G c.D L := three _ ls
  have ydeg : c.D≤2*(L.card/2) := (c.hK_bounds lm).2.2.2
  have lsiz := maximal L lm
  rw [w.hK_card,c.hodd L lm] at lsiz
  have cy : 3*bdryDef c.G c.D L<c.D := (c.hK_bounds lm).1
  have slack := fitBdry_split_slack (c:=c) (h:=h) (a:=u-1) (b:=v-1) (by omega)
  by_cases narrow : u=2 ∨ v=2
  · have dfix : m≤den := by dsimp [den];omega
    have peakBound := (Nat.mul_le_mul_right P dfix).trans du
    interval_cases m <;> norm_num at peakBound ⊢ <;> omega
  · have left : 4*cap w.K_star≤2*w.w_star+1+w.b_star := size _ star 4 (by omega)
    have right : 4*cap L≤2*(L.card/2)+1+bdryDef c.G c.D L := size L ls 4 (by omega)
    have dfix : (m+4)/2≤den := by dsimp [den]; omega
    have peakBound := (Nat.mul_le_mul_right P dfix).trans du
    interval_cases m <;> norm_num at peakBound ⊢ <;> omega

theorem component_omission_credit {c : CaseIICtx} (top : CaseIITopData c) {L : Finset (Fin c.N)}
    (lm : L∈c.Ks) (many : 2≤c.Ks.length) : (c.D-bdryDef c.G c.D L)/2≤c.Bonus := by
  have pay := top.hneed_omit L lm many
  have full := ((List.perm_cons_erase lm).map (fun K => (c.D-bdryDef c.G c.D K)/2)).sum_eq
  change c.E_const=(c.D-bdryDef c.G c.D L)/2+((c.Ks.erase L).map (fun J => (c.D-bdryDef c.G c.D J)/2)).sum at full
  unfold CaseIICtx.Bonus
  omega

/-- Four terminal rows use the largest component and the largest component left
after its removal. Their individual savings add to the total matching budget. -/
theorem four_terminal_rows {c : CaseIICtx} {j a b : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (many : 2≤c.Ks.length)
    (fail : ¬c.Goal) (row : Finset (Fin c.N) → ℕ → Prop)
    (bound : ∀ L∈c.Ks, L≠w.K_star → ∀ r, r≤3 → row L r)
    (sum : ∀ L∈c.Ks,
      3*w.b_star<c.D → 3*bdryDef c.G c.D L<c.D → c.D≤2*w.w_star → c.D≤2*(L.card/2) →
      L.card/2≤w.w_star → (c.D-w.b_star)%2=0 → (c.D-bdryDef c.G c.D L)%2=0 →
      w.b_star≤c.Bonus → bdryDef c.G c.D L≤c.Bonus →
      (c.D-w.b_star)/2≤c.Bonus → (c.D-bdryDef c.G c.D L)/2≤c.Bonus →
      w.w_star<L.card/2+fitBdrySplitSlack c c.D → (∀ r, r≤3 → row L r) →
      a*w.w_star ≤ b*(c.Bonus+fitBdrySplitSlack c c.D+fitBdrySplitSlack c (c.D-1)+
        fitBdrySplitSlack c (c.D-2)+fitBdrySplitSlack c (c.D-3))+a) :
    a*w.w_star ≤ b*(c.Bonus+∑ h∈Icc 2 c.D, fitBdrySplitSlack c h)+a := by
  classical
  let S := c.Ks.erase w.K_star
  have length := (List.perm_cons_erase w.hK).length_eq
  change c.Ks.length=S.length+1 at length
  obtain ⟨L,lm,best⟩ := exists_max_mem S (by intro e;simp [e] at length;omega) (fun K => K.card/2)
  have ne : L≠w.K_star := by
    intro e;subst L;exact (List.Nodup.not_mem_erase c.hnd) lm
  have ls := List.mem_of_mem_erase lm
  have yB := top.hbdry_bonus L ls
  have wB := top.hbdry_bonus w.K_star w.hK
  change w.b_star≤c.Bonus at wB
  have bs := (c.hK_bounds w.hK).1
  change 3*w.b_star<c.D at bs
  have bl := (c.hK_bounds ls).1
  have wy := o.hK_max L ls
  rw [w.hK_card,c.hodd _ ls] at wy
  have ysize := (c.hcomp L ls).hge
  rw [c.hodd _ ls] at ysize
  have wsize := (c.hcomp _ w.hK).hge
  rw [w.hK_card] at wsize
  obtain closed|budget := fitBdry_reserve_complement top w.hK best (top.hneed_omit _ w.hK many)
  · exact (fail closed).elim
  have topcap := fitBdry_split_slack (c:=c) (h:=c.D) (a:=c.D-1) (b:=0) (Nat.add_zero _)
  change layerW c.F c.D+w.w_star+c.X.card<c.Δ+L.card/2 at budget
  have cost := sum L ls bs bl (by omega) (by omega) (by omega) (c.hcomp _ w.hK).hb_par
    (c.hcomp _ ls).hb_par wB yB (component_omission_credit top w.hK many) (component_omission_credit top ls many)
    (by omega) (bound L ls ne)
  have deg := c.hD5
  let T : Finset ℕ := {c.D-3,c.D-2,c.D-1,c.D}
  have sub : T⊆Icc 2 c.D := by
    intro x hx
    simp [T] at hx
    rcases hx with e|e|e|e <;> apply mem_Icc.mpr <;> omega
  have total := sum_le_sum_of_subset_of_nonneg (f:=fitBdrySplitSlack c) sub (fun _ _ _ => Nat.zero_le _)
  have n3 : (c.D-3)∉({c.D-2,c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n2 : (c.D-2)∉({c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n1 : (c.D-1)∉({c.D} : Finset ℕ) := by simp;omega
  simp only [T,sum_insert n3,sum_insert n2,sum_insert n1,sum_singleton] at total
  apply cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left b ?_) a)
  omega

end Erdos561.FitBdryDegreeBounds
