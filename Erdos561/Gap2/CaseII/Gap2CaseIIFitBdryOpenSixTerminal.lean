module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenTerminalPair

/-! # Six terminal rows in degrees at least nineteen -/

public section

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2000000

namespace Erdos561.FitBdryDegreeBounds

@[expose] def weight19 : ℕ → ℕ
  | 0 => 225
  | 1 => 220
  | 2 => 214
  | 3 => 206
  | 4 => 119
  | _ => 16
@[expose] def rho19 : ℕ → ℕ
  | 0 => 189
  | 1 => 265
  | 2 => 328
  | 3 => 386
  | 4 => 440
  | _ => 491
@[expose] def fine19 : ℕ → ℕ
  | 0 => 11
  | 1 => 16
  | 2 => 23
  | 3 => 29
  | 4 => 34
  | _ => 37
@[expose] def p19 : ℕ → ℕ
  | 0 => 6
  | 1 => 9
  | 2 => 11
  | 3 => 13
  | 4 => 15
  | _ => 17
@[expose] def denWide19 : ℕ → ℕ
  | 0 => 11
  | 1 => 11
  | 2 => 10
  | 3 => 10
  | 4 => 9
  | _ => 9
theorem binomial_rate19 {row k : ℕ} (hr : row≤5) (hk : k∈Icc 13 19) :
    1000*(p19 row*40^k+(40-p19 row)*∑ i∈range (row+1), k.choose i*((p19 row)^i*(40-p19 row)^(k-i)))
    ≤ (rho19 row+fine19 row*(19-k))*40^(k+1) := by
  obtain ⟨_,_⟩ := mem_Icc.mp hk
  interval_cases row <;> interval_cases k <;> decide
theorem row_part_bounded19 {row Q W t : ℕ} (hr : row≤5) (t6 : t≤6) (cover : 1000*Q≤rho19 row*(2*W+1)+fine19 row*t) : Q≤W := by
  interval_cases row <;> norm_num [rho19,fine19] at cover <;> omega
theorem row_pure_gain19 {row Q W b D B t : ℕ} (hr : row≤5) (lo : 19≤D) (room : D≤2*W)
    (defect : 3*b<D) (bb : b≤B) (localB : (D-b)/2≤ B+max 1 b) (t6 : t≤6) (tb : t≤b)
    (cover : 1000*Q≤rho19 row*(2*W+1)+fine19 row*t) :
    weight19 row*max W (2*b-2)+1000*Q ≤1000*W+166*(B+1) := by
  interval_cases row <;> norm_num [weight19,rho19,fine19] at * <;> omega
theorem row_mixed_gain19 {row W b D B P c g Y z cy gy : ℕ} (hr : row≤5) (lo : 19≤D)
    (room : D≤2*W) (defect : 3*b<D) (bb : b≤B)
    (gc : c+g=W) (other : b≠0 → D≤2*Y ∧ 3*z<D ∧ 3*cy≤2*Y+1+z ∧ cy+gy=Y)
    (parts : (3*c≤2*W+1+b ∧ (19-row)*P ≤2*W+7 ∧ (W<2*b-2→P≤1)) ∨ (4*c≤2*W+1+b ∧ denWide19 row*P ≤2*W+7 ∧ (W<2*b-2→P≤3))) :
    weight19 row*max W (2*b-2)+1000*(P-1) ≤1000*g+1000*(if b=0 then 0 else gy)+166*(B+1) := by
  rcases parts with ⟨c3,dp,cut⟩ | ⟨c4,dp,cut⟩ <;> by_cases zero : b=0
  all_goals first | (rw [if_pos zero]; clear other) | (rw [if_neg zero]; obtain ⟨y,yz,yc,yg⟩ := other zero)
  all_goals by_cases doubled : W<2*b-2
  all_goals first | (have hp:=cut doubled;clear cut) | clear cut
  all_goals interval_cases row <;> norm_num [weight19, denWide19] at * <;> omega

theorem pure_six_row {c : CaseIICtx} {j h row : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (many : 2≤c.Ks.length) (large : 19≤c.D) (hr : row≤5) (enough : c.D≤h+(row+1)) :
    1000*tauAB c.G h 0+weight19 row*max w.w_star (2*w.b_star-2) ≤ 1000*(c.Δ+tauAB c.H h 0)+166*(c.Bonus+1) := by
  classical
  let S := c.Ks.toFinset
  let wt (K : Finset (Fin c.N)) := K.card/2
  let b (K : Finset (Fin c.N)) := bdryDef c.G c.D K
  let charge (K : Finset (Fin c.N)) := min 6 (b K)
  have cover (K) (mem : K∈S) :
      ∃ Q⊆K, 1000*Q.card ≤ rho19 row*K.card+fine19 row*charge K ∧ ∀ z∈K, z∉Q → row+1≤degIn c.G Q z := by
    have k := List.mem_toFinset.mp mem
    have room := (c.hcomp _ k).hge
    have debt : (∑ z∈K, (19-degIn c.G K z)) ≤ charge K := by
      have bd : 3*b K<c.D := (c.hK_bounds k).1
      have base : (∑ z∈K, (19-degIn c.G K z)) ≤ b K :=
        sum_le_sum (fun _ _ => Nat.sub_le_sub_right large _)
      apply le_min _ base
      by_cases thin : ∃ z∈K, degIn c.G K z<19
      · obtain ⟨z,hz,zlo⟩:=thin
        have rest := sum_le_sum (s:=K.erase z) (fun i _ => Nat.sub_le_sub_right large (degIn c.G K i))
        have one := sum_erase_add K (fun i => 19-degIn c.G K i) hz
        have all := sum_erase_add K (fun i => c.D-degIn c.G K i) hz
        change _=b K at all
        omega
      · apply (le_of_eq (sum_eq_zero (fun i hi => ?_))).trans (by decide : 0≤6)
        have h : ¬degIn c.G K i<19 := fun t => thin ⟨i,hi,t⟩
        omega
    let d (z : Fin c.N) := min 19 (degIn c.G K z)
    have deg (z) (hz : z∈K) : 13≤d z := by
      have loss : c.D-degIn c.G K z ≤ b K :=
        single_le_sum (f:=fun i => c.D-degIn c.G K i) (fun _ _ => Nat.zero_le _) hz
      have bd : 3*b K<c.D := (c.hK_bounds k).1
      dsimp [d]
      omega
    have pc : p19 row≤40 := by interval_cases row <;> decide
    let L : Finset (Fin 40) := univ.filter (fun t => t.val < p19 row)
    have cardL : L.card=p19 row := by
      dsimp only [L]
      interval_cases row <;> decide
    let cost (z : Fin c.N) := rho19 row + fine19 row*(19-d z)
    obtain ⟨Q,sub,rate,hits⟩:=vertex_neighbor_cover_rational (t:=39) (den:=1000) (r:=row+1) L c.G K
      d cost (fun z hz => by have:=deg z hz;omega) (fun z _ => min_le_right ..) (fun z hz => by
        rw [cardL]
        exact binomial_rate19 hr (mem_Icc.mpr ⟨deg z hz,min_le_left ..⟩))
    have deq (z) : 19-d z=19-degIn c.G K z := by dsimp [d];omega
    simp only [cost,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,deq,←Finset.mul_sum] at rate
    rw [Nat.mul_comm K.card] at rate
    exact ⟨Q,sub,rate.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (fine19 row) debt) _),hits⟩
  let part (K : Finset (Fin c.N)) := if hk : K∈S then (cover K hk).choose else ∅
  let Q := S.biUnion part
  have rate (K) (mem : K∈S) : 1000*(part K).card ≤ rho19 row*K.card+fine19 row*charge K := by
    simpa only [part,dif_pos mem] using (cover K mem).choose_spec.2.1
  have bounded (K) (mem : K∈S) : (part K).card ≤ wt K := by
    have k := List.mem_toFinset.mp mem
    have odd := c.hodd K k
    have d := (c.hcomp _ k).hge
    have bd : 3*b K < c.D := (c.hK_bounds k).1
    change K.card=2*wt K+1 at odd
    have upper := rate K mem
    rw [odd] at upper
    exact row_part_bounded19 hr (min_le_left ..) upper
  have kept (K) (mem : K∈c.Ks) (z) (hz : z∈K) (out : z∉Q) : row+1≤degIn c.G Q z := by
    have k : K∈S := List.mem_toFinset.mpr mem
    have sub : part K ⊆ Q := fun x hx => mem_biUnion.mpr ⟨K,k,hx⟩
    have out' : z∉part K := fun hz => out (sub hz)
    simp only [part,dif_pos k] at out'
    have hit := (cover K k).choose_spec.2.2 z hz out'
    simp only [part,dif_pos k] at sub
    exact hit.trans (card_le_card (filter_subset_filter _ sub))
  have tau := fitBdry_component_pure_tau Q kept enough
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have others := sum_le_sum (s:=S.erase w.K_star) (fun K hk => bounded K (mem_erase.mp hk).2)
  have qw := sum_erase_add S (fun K => (part K).card) star
  have ww := sum_erase_add S wt star
  have cost := card_biUnion_le (s:=S) (t:=part)
  have all : (∑ K∈S, wt K)+c.X.card=c.Δ := by dsimp [S,wt];rw [List.sum_toFinset _ c.hnd];rfl
  have size := rate w.K_star star
  have bd : w.b_star≤c.Bonus := top.hbdry_bonus _ w.hK
  have boundary : 3*w.b_star<c.D := (c.hK_bounds w.hK).1
  have card := (c.hcomp _ w.hK).hge
  rw [w.hK_card] at card
  change 1000*(part w.K_star).card≤rho19 row*w.K_star.card+fine19 row*(min 6 w.b_star) at size
  rw [w.hK_card] at size
  have starGain := row_pure_gain19 hr large (by omega) boundary bd (le_trans (component_omission_credit top w.hK many) (Nat.le_add_right ..)) (min_le_left ..) (min_le_right ..) size
  change _+w.w_star=_ at ww
  change Q.card≤_ at cost
  omega

theorem mixed_six_row {c : CaseIICtx} {j h u v row : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K ∈ c.Ks, K.card ≤ w.K_star.card)
    (large : 19 ≤ c.D) (hr : row≤5) (high : c.D ≤ h+row) (eq : u+v=h+1) (hu : 2≤u) (hv : 2≤v)
    {A B : List ℕ} (mem : (A,B) ∈ c.F) (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1) :
    1000*layerW c.F h+weight19 row*max w.w_star (2*w.b_star-2) ≤
      1000*(c.Δ+tauAB c.H (u-1) (v-1))+166*(c.Bonus+1) := by
  classical
  let S := c.Ks.toFinset
  let b (K : Finset (Fin c.N)) := bdryDef c.G c.D K
  let wt (K : Finset (Fin c.N)) := K.card/2
  let q (K : Finset (Fin c.N)) := (K.card+b K)/(u+1)
  let p (K : Finset (Fin c.N)) := (K.card+b K)/(v+1)
  let cap (K : Finset (Fin c.N)) := max (q K) (p K)
  let both (K : Finset (Fin c.N)) := min (q K) (p K)
  let P := S.sup both
  let e := P-1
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
  have fits (K) (hk : K∈S) : cap K ≤ wt K := by
    have := three K hk
    have := boundary K hk
    have := degree K hk
    omega
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have ds : c.D ≤ 2*w.w_star := degree _ star
  have highCap (K) (hk : K∈S) : min (q K) (p K) ≤ P := le_sup (f:=both) hk
  let gain (K : Finset (Fin c.N)) := wt K-cap K
  have cost : layerW c.F h+(∑ K ∈ S,gain K) ≤ c.Δ+tauAB c.H (u-1) (v-1)+e :=
    fitBdry_component_allocation hu hv mem red blue width (fun K hk =>
      (highCap K (List.mem_toFinset.mpr hk)).trans (by dsimp [e];omega))

  have bonus : w.b_star≤c.Bonus := top.hbdry_bonus _ w.hK
  have hbs : 3*w.b_star<c.D := boundary _ star
  obtain ⟨E,he,peak⟩ := exists_mem_eq_sup S ⟨_,star⟩ both
  change P= min (q E) (p E) at peak
  have cardE := maximal _ (List.mem_toFinset.mp he)
  rw [w.hK_card] at cardE
  have bE := boundary _ he
  let den := max (u+1) (v+1)
  have du : den*P ≤ E.card+b E := by
    by_cases order : u≤v
    · rw [show den=v+1 by dsimp [den];omega]
      exact (Nat.mul_le_mul_left _ (peak.le.trans (min_le_right ..))).trans (pv E)
    · rw [show den=u+1 by dsimp [den];omega]
      exact (Nat.mul_le_mul_left _ (peak.le.trans (min_le_left ..))).trans (qu E)
  have sc : 3*cap w.K_star≤2*w.w_star+1+w.b_star := three _ star
  have sg : gain w.K_star+cap w.K_star=w.w_star := Nat.sub_add_cancel (fits _ star)
  have reduce (n) (l : n≤den) (over : b E≤6+(den-n)) : n*P≤2*w.w_star+7 := by
    by_cases zero : P=0
    · simp [zero]
    have extra : den-n≤(den-n)*P := Nat.le_mul_of_pos_right _ (by omega)
    have eq : den*P=n*P+(den-n)*P := by rw [←Nat.add_mul];congr 1;omega
    omega
  have how :
      (3*cap w.K_star≤2*w.w_star+1+w.b_star ∧ (19-row)*P≤2*w.w_star+7 ∧ (w.w_star<2*w.b_star-2→P≤1)) ∨
      (4*cap w.K_star≤2*w.w_star+1+w.b_star ∧ denWide19 row*P≤2*w.w_star+7 ∧ (w.w_star<2*w.b_star-2→P≤3)) := by
    by_cases two : u=2 ∨ v=2
    · have dfix : 19-row≤den := by dsimp [den];omega
      have deep : c.D≤den+row := by dsimp [den];omega
      refine Or.inl ⟨sc,reduce _ dfix (by omega),?_⟩
      intro heavy
      by_contra! many
      have prod := Nat.mul_le_mul_left den (show 2≤P by omega)
      omega
    · right
      have threeU : 4≤u+1 := by omega
      have threeV : 4≤v+1 := by omega
      have c4 : 4*cap w.K_star≤2*w.w_star+1+w.b_star := by
        have a := (Nat.mul_le_mul_right (q w.K_star) threeU).trans (qu _)
        have d := (Nat.mul_le_mul_right (p w.K_star) threeV).trans (pv _)
        rw [w.hK_card] at a d
        change 4*max _ _ ≤ _
        change _ ≤ _+w.b_star at a d
        omega
      have dfix : denWide19 row≤den := by
        interval_cases row <;> norm_num [denWide19,den] at * <;> omega
      have deep : c.D+3≤2*den+row := by dsimp [den];omega
      refine ⟨c4,reduce _ dfix ?_,?_⟩
      · interval_cases row <;> norm_num [denWide19] at * <;> omega
      · intro heavy
        by_contra! many
        have prod := Nat.mul_le_mul_left den (show 4≤P by omega)
        omega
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
    have arith := row_mixed_gain19 hr large ds hbs bonus (by omega : cap w.K_star+gain w.K_star=w.w_star)
      (fun _ => ⟨degree L ls,boundary L ls,three L ls,(by omega : cap L+gain L=wt L)⟩) how
    simp only [if_neg (by omega : ¬w.b_star=0)] at arith
    dsimp only [e] at cost
    omega
  · have alone := single_le_sum (s:=S) (f:=gain) (fun _ _ => Nat.zero_le _) star
    have z : w.b_star=0 := by omega
    have arith := row_mixed_gain19 (gy:=0) (z:=0) (Y:=0) (cy:=0) hr large ds hbs bonus
      (by omega : cap w.K_star+gain w.K_star=w.w_star) (fun ne => False.elim (ne z)) how
    simp only [if_pos z,mul_zero,add_zero] at arith
    dsimp only [e] at cost
    omega



theorem six_rows_paid {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K∈c.Ks, K.card≤w.K_star.card)
    (many : 2≤c.Ks.length) (large : 19≤c.D) :
    max w.w_star (2*w.b_star-2) ≤ c.Bonus+(∑ h∈Icc 2 c.D, fitBdrySplitSlack c h)+1 := by
  have per (row : ℕ) (hr : row≤5) : weight19 row*max w.w_star (2*w.b_star-2) ≤
      1000*fitBdrySplitSlack c (c.D-row)+166*(c.Bonus+1) := by
    let h:=c.D-row
    obtain endpoint|⟨A,B,U,V,mem,u,v,eq,red,blue,_,width⟩ :=
      fitBdry_width_endpoint_or_interior top (h:=h) (by dsimp [h];omega)
    · have pay := pure_six_row top w many large hr (h:=h-1) (by dsimp [h];omega)
      have slack := fitBdry_split_slack (c:=c) (h:=h) (a:=h-1) (b:=0) (Nat.add_zero _)
      change _ ≤1000*fitBdrySplitSlack c h+_
      omega
    · have pay := mixed_six_row top w maximal large hr (by dsimp [h];omega : c.D≤h+row)
        eq u v mem red blue width
      have slack := fitBdry_split_slack (c:=c) (h:=h) (a:=U-1) (b:=V-1) (by omega)
      change _ ≤1000*fitBdrySplitSlack c h+_
      omega
  have r0:=per 0 (by decide)
  have r1:=per 1 (by decide)
  have r2:=per 2 (by decide)
  have r3:=per 3 (by decide)
  have r4:=per 4 (by decide)
  have r5:=per 5 (by decide)
  simp [weight19] at r0 r1 r2 r3 r4 r5
  let T : Finset ℕ := {c.D-5,c.D-4,c.D-3,c.D-2,c.D-1,c.D}
  have sub : T⊆Icc 2 c.D := by
    intro x hx
    simp [T] at hx
    rcases hx with h|h|h|h|h|h <;> apply mem_Icc.mpr <;> omega
  have total := sum_le_sum_of_subset_of_nonneg (f:=fitBdrySplitSlack c) sub (fun _ _ _ => Nat.zero_le _)
  have n5 : (c.D-5)∉({c.D-4,c.D-3,c.D-2,c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n4 : (c.D-4)∉({c.D-3,c.D-2,c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n3 : (c.D-3)∉({c.D-2,c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n2 : (c.D-2)∉({c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n1 : (c.D-1)∉({c.D} : Finset ℕ) := by simp;omega
  simp only [T,sum_insert n5,sum_insert n4,sum_insert n3,sum_insert n2,sum_insert n1,sum_singleton] at total
  omega

theorem double_nineteen {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (many : 2≤c.Ks.length) (large : 19≤c.D) : c.Goal := by
  have left:=six_rows_paid top w o.hK_max many large
  have right:=six_rows_paid top.swap v p.hK_max many large
  simp only [fitBdry_split_slack_swap] at right
  change max v.w_star (2*v.b_star-2) ≤ c.Bonus+(∑ h∈Icc 2 c.D, fitBdrySplitSlack c h)+1 at right
  apply fitBdry_double_split_budget top w v o p
  omega

end Erdos561.FitBdryDegreeBounds
