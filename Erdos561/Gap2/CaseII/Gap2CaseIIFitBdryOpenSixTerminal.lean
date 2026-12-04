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
  obtain ⟨cost,component,total⟩ := component_cover_savings (p:=p19 row) large (low:=13)
    (by decide) (by decide) (by decide) (by interval_cases row <;> decide) (binomial_rate19 hr)
    (fun bz bound => row_part_bounded19 hr bz bound) enough
  have star : w.K_star ∈ c.Ks.toFinset := List.mem_toFinset.mpr w.hK
  have one := single_le_sum (f:=fun K : Finset (Fin c.N) => K.card/2-cost K) (fun _ _ => Nat.zero_le _) star
  have bal := Nat.sub_add_cancel (component _ w.hK).1
  have size := (component _ w.hK).2
  change 1000*cost w.K_star≤rho19 row*w.K_star.card+fine19 row*(min 6 w.b_star) at size
  rw [w.hK_card] at size
  change w.w_star - cost w.K_star ≤ _ at one
  change w.w_star - cost w.K_star + cost w.K_star = w.w_star at bal
  have bd : w.b_star≤c.Bonus := top.hbdry_bonus _ w.hK
  have boundary : 3*w.b_star<c.D := (c.hK_bounds w.hK).1
  have room : c.D≤2*w.w_star := (c.hK_bounds w.hK).2.2.2
  have pay := row_pure_gain19 hr large room boundary bd
    ((component_omission_credit top w.hK many).trans (Nat.le_add_right ..))
    (min_le_left ..) (min_le_right ..) size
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
  have ds : c.D≤2*w.w_star := (c.hK_bounds w.hK).2.2.2
  have hbs : 3*w.b_star<c.D := (c.hK_bounds w.hK).1
  have bonus : w.b_star≤c.Bonus := top.hbdry_bonus _ w.hK
  have reduce (n) (l : n≤den) (over : debt≤6+(den-n)) : n*P≤2*w.w_star+7 := by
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
      have c4 : 4*cap w.K_star≤2*w.w_star+1+w.b_star := size _ star 4 (by omega)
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
      (fun _ => ⟨(c.hK_bounds (List.mem_toFinset.mp ls)).2.2.2,(c.hK_bounds (List.mem_toFinset.mp ls)).1,three L ls,(by omega : cap L+gain L=wt L)⟩) how
    simp only [if_neg (by omega : ¬w.b_star=0)] at arith
    omega
  · have alone := single_le_sum (s:=S) (f:=gain) (fun _ _ => Nat.zero_le _) star
    have z : w.b_star=0 := by omega
    have arith := row_mixed_gain19 (gy:=0) (z:=0) (Y:=0) (cy:=0) hr large ds hbs bonus
      (by omega : cap w.K_star+gain w.K_star=w.w_star) (fun ne => False.elim (ne z)) how
    simp only [if_pos z,mul_zero,add_zero] at arith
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
