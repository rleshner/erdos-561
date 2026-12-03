module

public import Erdos561.Gap2.CaseII.Gap2CaseIIMixedResidual

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma untrapped_unit_left {c : CaseIICtx} (top : CaseIITopData c) {m s : ℕ}
    (w : TrappedWitness c m) (one : w.u=1) (ms : m<s) (sd : s≤c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (out : s ∉ c.T) (bad : ¬ IsZOCovered c s) : c.Goal := by
  have hm := w.hh_bounds.1
  let P := 2*w.w_star+1+w.b_star
  let L := w.w_star-P/3
  obtain ⟨u,v,hu,hv,uv,_,raw⟩ := untrapped_bad_pack_obstruction c
    (mem_Icc.mpr ⟨by omega,sd⟩) out bad w.hK
  have cap {i : ℕ} (hi : 2 ≤ i) : gap2Q w.w_star w.b_star i ≤ P/3 :=
    Nat.div_le_div_left (by omega) (by decide)
  have hu' := cap hu
  have hv' := cap hv
  change (layerW c.F s-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star u) ≤ _ ∨
    (layerW c.F s-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star v) ≤ _ at raw
  have sr : layerW c.F s+L ≤ c.Δ+tauAB c.H (u-1) (v-1) := by
    dsimp only [L]
    rcases raw with h|h <;> omega
  have suv : (u-1)+(v-1)=s-1 := by omega
  by_cases paid : layerW c.F m ≤ c.Δ+L+c.Bonus
  · refine trig_close_skip_M1_surp c (M:=m-1) (by omega) (by omega) low
      (fun h => if h=s then L else 0) ?_ ?_
    · intro h hh
      by_cases heq : h=s
      · subst h; exact ⟨u-1,v-1,suv,by simpa only [ite_true] using sr⟩
      obtain ⟨a,b,sum,le⟩ := allTau h (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)
      exact ⟨a,b,sum,by simpa only [if_neg heq,add_zero] using le⟩
    · simpa only [sum_ite_eq',if_pos (show s∈Icc (m-1+2) c.D by simp only [mem_Icc]; omega),
        Nat.sub_add_cancel (by omega : 1≤m)] using paid
  have sm : m∈Icc 2 c.D := mem_Icc.mpr w.hh_bounds
  have ss : s∈Icc 2 c.D := mem_Icc.mpr ⟨by omega,sd⟩
  have finish {a b R : ℕ} (total : a+b=m-1)
      (early : layerW c.F m+R ≤ c.Δ+tauAB c.H a b)
      (cash : layerW c.F 1 ≤ c.Δ+matchingNum c.H + c.Bonus + (R+L)) : c.Goal := by
    apply caseII_close_matching_surplus (fun h => (if h=m then R else 0)+(if h=s then L else 0))
    · intro h hh
      by_cases same : h=m
      · subst h
        exact ⟨a,b,total,by simpa only [ite_true,if_neg (Nat.ne_of_lt ms),add_zero] using early⟩
      by_cases other : h=s
      · subst h
        exact ⟨u-1,v-1,suv,by simpa only [if_neg same,ite_true,zero_add] using sr⟩
      simpa only [HasTauBound,if_neg same,if_neg other,add_zero] using allTau h hh
    · simpa only [sum_add_distrib,sum_ite_eq',if_pos sm,if_pos ss] using cash
  have match1 := unit_matching_deficit top w one
  have B : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have bp := c.hBonus_pos
  have wsub := w.hWh_sub_Δ.1
  have wy : w.y_v ≤ w.w_star-c.X.card := w.hyv_hi
  have q : P/(m+1) ≤ P/3 := Nat.div_le_div_left (by omega) (by decide)
  by_cases trigger : P/(m+1)<w.y_v
  · have hit := bdry_y_gt_q_zo_surp w one trigger
    apply finish (a:=0) (b:=m-1) (R:=L) (Nat.zero_add _)
    · dsimp only [L]
      change layerW c.F m+(w.w_star-P/(m+1)) ≤ _ at hit
      omega
    · dsimp only [L,P] at *
      omega
  · obtain ⟨a,b,ab,le⟩ := allTau m sm
    apply finish ab (R:=0) (by simpa only [add_zero] using le)
    dsimp only [L,P] at *
    omega

theorem noTrig_untrapped_unit_close {c : CaseIICtx} (top : CaseIITopData c) {m s : ℕ}
    (w : TrappedWitness c m) (unit : w.u=1 ∨ w.v=1) (ms : m<s) (sd : s≤c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (out : s ∉ c.T) (bad : ¬ IsZOCovered c s) : c.Goal := by
  rcases unit with hu|hv
  · exact untrapped_unit_left top w hu ms sd low allTau out bad
  obtain ⟨z,_,zu,_,_,_,_,_⟩ := trappedWitness_swap w
  apply (CaseIICtx.swap_goal_iff c).mp
  apply untrapped_unit_left top.swap z (zu.trans hv) ms sd
  · intro h hh
    rw [swap_layerW_F,swap_layerW_F']; exact low h hh
  · intro h hh
    obtain ⟨a,b,sum,le⟩ := allTau h hh
    exact ⟨a,b,sum,by rw [swap_layerW_F]; exact le⟩
  · simpa only [swap_T_eq] using out
  · exact fun h => bad ((isZOCovered_swap_iff c s).mp h)

private theorem unitMatching {c : CaseIICtx}
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h) {s u v gain : ℕ}
    (hs : s ∈ Icc 2 c.D) (uv : u+v=s-1)
    (atS : layerW c.F s + gain ≤ c.Δ+tauAB c.H u v)
    (first : layerW c.F 1 ≤ c.Δ+matchingNum c.H + c.Bonus+gain) : c.Goal := by
  apply caseII_close_matching_surplus (fun h => if h=s then gain else 0)
  · intro h hh
    by_cases eq : h=s
    · subst h; exact ⟨u,v,uv,by simpa only [if_pos rfl,↓reduceIte] using atS⟩
    · obtain ⟨a,b,ab,pay⟩ := allTau h hh
      exact ⟨a,b,ab,by simpa only [if_neg eq, add_zero] using pay⟩
  · simpa only [sum_ite_eq',if_pos hs] using first

private def fiveTarget (Y B : ℕ) := Y/2-B

private lemma smartFive {W b E B Y x y g h : ℕ} (geom : 3*b+2 ≤ 2*W) (w3 : 3≤W) (Bpos : 1≤B)
    (cap : b≤B) (cost : B<E) (lim : 3*Y ≤ 2*W+1+b) (xs : 2 ≤ x) (ys : 2 ≤ y)
    (eq : x+y=W+1+E) (gain : b ≤ 6*(g+h)+1) :
    (∃ t, t≤2*W+1 ∧ t<y+h ∧ (2*W+1-t+(b-t))/3<x+g ∧
      fiveTarget Y B ≤ W+g+h-(2*W+1-t+(b-t))/3-t) ∨
    (∃ t, t≤2*W+1 ∧ t<x+g ∧ (2*W+1-t+(b-t))/5<y+h ∧
      fiveTarget Y B ≤ W+h+g-(2*W+1-t+(b-t))/5-t) := by
  let S := fiveTarget Y B
  have small : S=0 ∨ 2*S+2*B≤Y := by dsimp only [S,fiveTarget]; omega
  have cap3 : S+(2*W+1+b)/3 ≤ W := by rcases small with h|h <;> omega
  have dir : W+b+1+S≤2*x ∨ W+b+1+S≤4*y := by rcases small with h|h <;> omega
  rcases dir with ha|ha
  · left
    apply smart_div_target (by decide) (by omega) (by omega) (by omega)
    · intro h; change S+_≤_; omega
    · intro i j; change 2*S+_+_+_≤_ ∧ _; constructor <;> omega
    · intro i; change S+_+_+_≤_ ∧ _; constructor <;> omega
  · right
    apply smart_div_target (by decide) (by omega) (by omega) (by omega)
    · intro h; change S+_≤_; omega
    · intro i j; change 2*S+_+_+_≤_ ∧ _; constructor <;> omega
    · intro i; change S+_+_+_≤_ ∧ _; constructor <;> omega

private theorem fiveGain {c : CaseIICtx} (top : CaseIITopData c) (v : TrappedWitness c 5)
    (shape : (v.u=2 ∧ v.v=4) ∨ (v.u=4 ∧ v.v=2)) {Y : ℕ} (lim : 3*Y ≤ 2*v.w_star+1+v.b_star)
    (expensive : c.Δ+c.Bonus < layerW c.F 5) :
    layerW c.F 5 + fiveTarget Y c.Bonus ≤ c.Δ+tauAB c.H (v.u-1) (v.v-1) := by
  have kb := c.hK_bounds v.hK
  have geom : 3*v.b_star+2 ≤ 2*v.w_star := by
    dsimp only [TrappedWitness.b_star, TrappedWitness.w_star]; omega
  have b := top.hbdry_bonus _ v.hK
  change v.b_star ≤ c.Bonus at b
  have eq := v.hWh_sub_Δ
  have relation : v.x_u+v.y_v=v.w_star+1+(layerW c.F 5-c.Δ) := by omega
  have xs : 2 ≤ v.x_u := (by have l : c.X.card+2 ≤ v.x_u := v.hxu_lo;omega)
  have ys : 2 ≤ v.y_v := v.hyv_lo
  obtain ⟨r,g,gb,_,red,blue,_,_⟩ := witness_multi_smart_full top v
    (by rcases shape with h|h <;> omega) (by rcases shape with h|h <;> omega)
  have gain : v.b_star ≤ 6*(r+g)+1 := by rcases gb with z|z <;> omega
  rcases shape with ⟨u,t⟩|⟨u,t⟩
  · rcases smartFive geom kb.2.2.1 c.hBonus_pos b (by omega) lim xs ys relation gain with
      ⟨k,a,f,j,paid⟩|⟨k,a,f,j,paid⟩
    · have z := red k a f
      simp only [u,t,noTrigBCap,Nat.reduceEqDiff,↓reduceIte,Nat.reduceAdd] at z
      have q := z j
      rw [u,t]; omega
    · have z := blue k a f
      simp only [u,t,noTrigBCap,Nat.reduceEqDiff,↓reduceIte,Nat.reduceAdd] at z
      have q := z j
      rw [u,t]; omega
  · have g' : v.b_star ≤ 6*(g+r)+1 := by omega
    rcases smartFive (E:=layerW c.F 5 - c.Δ) geom kb.2.2.1 c.hBonus_pos b (by omega) lim ys xs (by omega) g' with
      ⟨k,a,f,j,paid⟩|⟨k,a,f,j,paid⟩
    · have z := blue k a f
      simp only [u,t,noTrigBCap,Nat.reduceEqDiff,↓reduceIte,Nat.reduceAdd] at z
      have q := z j
      rw [u,t]; omega
    · have z := red k a f
      simp only [u,t,noTrigBCap,Nat.reduceEqDiff,↓reduceIte,Nat.reduceAdd] at z
      have q := z j
      rw [u,t]; omega

private lemma four_arith {W b E B g i j Y : ℕ} (geom : b≤W) (bB : b≤B) (cap : i+j≤b)
    (pos : B<E) (lim : 4*Y ≤ 2*W+1+b)
    (f : PairFail23 W b i j E g ((Y+2-2*B)/3)) : False := by
  rcases f with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;> omega

private theorem fourGain {c : CaseIICtx} (top : CaseIITopData c)
    (v : TrappedWitness c 4) {Y : ℕ} (u : 2≤v.u) (v' : 2≤v.v)
    (lim : 4*Y≤2*v.w_star+1+v.b_star) (expensive : c.Δ+c.Bonus<layerW c.F 4) :
    layerW c.F 4 + ((Y+2-2*c.Bonus)/3) ≤ c.Δ+tauAB c.H (v.u-1) (v.v-1) := by
  have b : v.b_star ≤ c.Bonus := top.hbdry_bonus _ v.hK
  let S := (Y+2-2*c.Bonus)/3
  by_cases nv : IsNoTrigBounded v
  · obtain ⟨g,i,j,ij,_,_,_,row|bad⟩ := w4_smart_bRB_or_fail top v nv S
    · exact row
    · change PairFail23 v.w_star v.b_star i j _ _ S at bad
      exact False.elim (four_arith (by have h := c.hK_bounds v.hK; change bdryDef c.G c.D v.K_star ≤ v.K_star.card/2; omega) b ij (by omega) (by omega) bad)
  obtain ⟨r,g,_,_,red,blue,_,_⟩ := witness_multi_smart_full top v u v'
  have bound (a) (ha : 2≤a) : (2*v.w_star+1+noTrigBCap v.b_star v.u v.v)/(a+1) ≤
      (2*v.w_star+1+v.b_star)/3 := by
    apply le_trans (Nat.div_le_div_right ?_) (Nat.div_le_div_left (by omega) (by decide))
    unfold noTrigBCap; split <;> omega
  have xr : 2 ≤ v.x_u := (by have h : c.X.card+2≤v.x_u := v.hxu_lo;omega)
  have yr : 2 ≤ v.y_v := v.hyv_lo
  have hits : (2*v.w_star+1+v.b_star)/(v.u+1) < v.x_u ∨ (2*v.w_star+1+v.b_star)/(v.v+1) < v.y_v := by
    by_contra! hn
    exact nv ⟨u,v',hn⟩
  rcases hits with hit|hit
  · have hq := bound v.u u
    have lim : (2*v.w_star+1+noTrigBCap v.b_star v.u v.v)/(v.u+1) ≤ (2*v.w_star+1+v.b_star)/(v.u+1) := by
      apply Nat.div_le_div_right; unfold noTrigBCap; split <;> omega
    have pay := red 0 (Nat.zero_le _) (by omega) (by simp only [Nat.sub_zero];omega)
    simp only [Nat.sub_zero] at pay
    omega
  · have hq := bound v.v v'
    have lim : (2*v.w_star+1+noTrigBCap v.b_star v.u v.v)/(v.v+1) ≤ (2*v.w_star+1+v.b_star)/(v.v+1) := by
      apply Nat.div_le_div_right; unfold noTrigBCap; split <;> omega
    have pay := blue 0 (Nat.zero_le _) (by omega) (by simp only [Nat.sub_zero];omega)
    simp only [Nat.sub_zero] at pay
    omega


private theorem unitFourDouble {c : CaseIICtx} {Y : ℕ} (v : TrappedWitness c 4)
    (u : 2≤v.u) (v' : 2≤v.v)
    (gain : layerW c.F 4 + ((Y+2-2*c.Bonus)/3) ≤ c.Δ+tauAB c.H (v.u-1) (v.v-1))
    (cost : layerW c.F 3 ≤ c.Δ+2*((Y+2-2*c.Bonus)/3)+c.Bonus)
    (low : ∀ h ∈ Icc 1 2, layerW c.F h ≤ c.Δ+layerW c.F' h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h) : c.Goal := by
  have suv : (v.u-1)+(v.v-1)=3 := by have := v.huv; omega
  have := v.hWh_sub_Δ.2
  by_cases above : ∀ h ∈ Icc 5 c.D, IsZOCovered c h
  · exact trig_close_double_tau_M2_zero_clean c suv low above (by omega)
  obtain ⟨s,hs,_,before⟩ := first_not_isZOCovered (by decide) above
  have ⟨lo,hi⟩ := mem_Icc.mp hs
  have a : layerW c.F s ≤ layerW c.F 4 := layerW_shiftFam_antitone c.hn c.hm c.hS (by decide) (by omega)
  apply trig_close_double_tau_M2_skip_clean c lo hi suv low before (fun _ => 0)
  · intro h hh
    simpa only [HasTauBound,add_zero] using allTau h
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega,(Finset.mem_Icc.mp hh).2⟩)
  · simp only [sum_const_zero,add_zero]; omega

private theorem unitSkip {c : CaseIICtx} {m s u v L : ℕ} (hm : 2≤m) (ms : m<s) (sd : s≤c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (suv : u+v=s-1) (sr : layerW c.F s+L≤c.Δ+tauAB c.H u v)
    (paid : layerW c.F m ≤ c.Δ+L+c.Bonus) : c.Goal := by
  refine trig_close_skip_M1_surp c (M:=m-1) (by omega) (by omega) low
    (fun h => if h=s then L else 0) ?_ ?_
  · intro h hh
    by_cases heq : h=s
    · subst h; exact ⟨u,v,suv,by simpa only [ite_true] using sr⟩
    obtain ⟨a,b,sum,le⟩ := allTau h (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)
    exact ⟨a,b,sum,by simpa only [if_neg heq,add_zero] using le⟩
  · simpa only [sum_ite_eq',if_pos (show s∈Icc (m-1+2) c.D by simp only [mem_Icc]; omega),
      Nat.sub_add_cancel (by omega : 1≤m)] using paid


private theorem unitCheap {c : CaseIICtx} {m s : ℕ} (w : TrappedWitness c m) (one : w.u=1)
    (ms : m<s) (sd : s≤c.D) (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h) (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (strong : (2*w.w_star+1+w.b_star)/(m+1)<w.y_v)
    (small : 3*(layerW c.F s-c.Δ)+1≤w.w_star+2*c.Bonus)
    (expensive : c.Δ+c.Bonus<layerW c.F s) (bd : w.b_star≤c.Bonus) : c.Goal := by
  have hm := w.hh_bounds.1
  let R := w.w_star-(2*w.w_star+1+w.b_star)/(m+1)
  have surp := bdry_y_gt_q_zo_surp w one strong
  have lim : (2*w.w_star+1+w.b_star)/(m+1) ≤ (2*w.w_star+1+w.b_star)/3 :=
    Nat.div_le_div_left (by omega) (by decide)
  have eq : m-1+1=m := by omega
  apply trig_close_skip_one_prefix_surplus c (M:=m-1) (s:=s) (by omega) (by omega) sd low
    (fun h => if h=m then R else 0) (fun _ => 0)
  · rw [eq]
    intro h hh
    by_cases e : h=m
    · subst h; exact ⟨0,m-1,Nat.zero_add _,Or.inl rfl,by simpa using surp⟩
    · simpa only [if_neg e,add_zero,IsZOCovered] using mid h hh
  · intro h hh
    simpa only [HasTauBound,add_zero] using allTau h
      (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1;omega,(mem_Icc.mp hh).2⟩)
  · rw [eq]
    simp only [sum_ite_eq',if_pos (show m∈Icc m (s-1) by simp only [mem_Icc];omega),sum_const_zero,add_zero]
    dsimp only [R]; omega

private theorem unitTrappedOriented {c : CaseIICtx} (top : CaseIITopData c)
    {m s : ℕ} (w : TrappedWitness c m) (one : w.u=1) (ms : m<s) (s4 : 4≤s) (s5 : s≤5)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (z : TrappedWitness c s) (same : z.K_star=w.K_star) (zu : 2≤z.u) (zv : 2≤z.v)
    (small : 3*(layerW c.F s-c.Δ)+1 ≤ w.w_star+2*c.Bonus)
    (notzo : ¬ IsZOCovered c s) (expensive : c.Δ+c.Bonus<layerW c.F s) : c.Goal := by
  have W : z.w_star=w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) same
  have bd : z.b_star=w.b_star := congrArg (bdryDef c.G c.D) same
  have hm := w.hh_bounds.1
  have hs := z.hh_bounds
  have f := fitBdry_k0_W1_le w top.hk0
  have x : w.x_u=w.a'.length := by simp only [TrappedWitness.x_u,one,countGe_one_eq_length w.ha']
  have xmax := bdry_a'_len_le_wstar top.hk0 w one
  have b : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have base := noTrig_layerW_le_add_tauAB c z.hhT z zu zv
  have suv : (z.u-1)+(z.v-1)=s-1 := by have := z.huv; omega
  have matchPaid {g} (pay : layerW c.F s+g ≤ c.Δ+tauAB c.H (z.u-1) (z.v-1))
      (first : layerW c.F 1 ≤ c.Δ+matchingNum c.H+c.Bonus+g) : c.Goal :=
    unitMatching allTau (mem_Icc.mpr hs) suv pay first
  by_cases easy : layerW c.F 1 ≤ c.Δ+matchingNum c.H+c.Bonus
  · exact matchPaid (g:=0) (by simpa only [add_zero] using base) (by simpa only [add_zero] using easy)
  have short : matchingNum c.H < w.b'.length := by omega
  have vol := (nu_vertex_isolation w.ha w.hb w.hArr w.hK w.hKs₁ (X:=c.X)
    (isValidSeq_length_pos w.ha') short).1
  change excessSum w.a'+2*w.a'.length+w.b'.length ≤ w.K_star.card+1+matchingNum c.H at vol
  rw [w.hK_card] at vol
  by_cases trigger : (2*w.w_star+1+w.b_star)/(m+1) < w.y_v
  · exact unitCheap w one ms hs.2 low mid allTau trigger small expensive b
  have qm : (2*w.w_star+1+w.b_star)/(m+1) ≤ (2*w.w_star+1+w.b_star)/3 :=
    Nat.div_le_div_left (by omega) (by decide)
  have wm := w.hWh_sub_Δ
  have finish (g : ℕ) (cash : w.y_v/2-c.Bonus ≤ g)
      (gain : layerW c.F s+g≤c.Δ+tauAB c.H (z.u-1) (z.v-1)) : c.Goal := by
    by_cases pay : layerW c.F m≤c.Δ+g+c.Bonus
    · exact unitSkip hm ms hs.2 low allTau suv gain pay
    · exact matchPaid gain (by omega)
  by_cases five : s=5
  · subst s
    have shape : (z.u=2 ∧ z.v=4) ∨ (z.u=4 ∧ z.v=2) := by
      have not33 : ¬(z.u=3 ∧ z.v=3) := by
        rintro ⟨a,t⟩; apply notzo
        exact ⟨_,_,suv,Or.inr (Or.inr ⟨by rw [a]; decide,by rw [t]; decide⟩),base⟩
      have := z.huv; omega
    apply finish (fiveTarget w.y_v c.Bonus) le_rfl
    exact fiveGain top z shape (by omega) expensive
  have four : s=4 := by omega
  subst s
  by_cases three : m=3
  · subst m
    have gain := fourGain top z (Y:=w.y_v) zu zv (by omega) expensive
    by_cases pay : layerW c.F 1 ≤ c.Δ+matchingNum c.H+c.Bonus+(w.y_v+2-2*c.Bonus)/3
    · exact matchPaid gain pay
    · exact unitFourDouble z zu zv gain (by omega) low allTau
  have m2 : m=2 := by omega
  subst m
  let R := countGe w.a' z.u
  let Y := countGe w.b' z.v
  have den : w.v=2 := by have := w.huv; omega
  have ym : Y≤w.y_v := by change Y≤countGe w.b' w.v; rw [den]; exact countGe_antitone_val _ zv
  have hi : w.y_v ≤ w.w_star := (trappedWitness_xy_le_wstar top.hk0 w).2
  have Rlen : R ≤ w.a'.length := (countGe_antitone_val _ (by omega : 1≤z.u)).trans_eq (countGe_one_eq_length w.ha')
  have mul := mul_countGe_le_excessSum w.ha' zu
  have weak : R ≤ excessSum w.a' :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < z.u-1)).trans mul
  have strong (three : 3≤z.u) : 2*R ≤ excessSum w.a' :=
    (Nat.mul_le_mul_right R (by omega : 2 ≤ z.u-1)).trans mul
  have width := z.hWh_sub_Δ
  have cross := witness_cross_countGe_sum_ge top.hk0 w z
  have cs : layerW c.F 4-c.Δ+w.w_star+1 ≤ R+Y := by dsimp only [R,Y]; omega
  let Q := (2*w.w_star+1+w.b_star)/(z.v+1)
  have q3 : Q ≤ (2*w.w_star+1+w.b_star)/3 := Nat.div_le_div_left (by omega) (by decide)
  have hit : Q < Y := by
    by_cases v3 : 3 ≤ z.v
    · have q4 : Q ≤ (2*w.w_star+1+w.b_star)/4 := Nat.div_le_div_left (by omega) (by decide)
      omega
    · have r := strong (by have := z.huv; omega)
      omega
  have rpos : 1≤R := by omega
  obtain ⟨gr,gb,_,_,blue⟩ := witness_cross_multi_smart_at top w zu zv cs base rpos (by change 1≤Y;omega)
  have gain := blue 0 (Nat.zero_le _) (by change 0<R+gr;omega)
    (by simpa only [Nat.sub_zero] using hit.trans_le (Nat.le_add_right Y gb))
  simp only [Nat.sub_zero] at gain
  change layerW c.F 4 + (w.w_star+gr+gb-Q) ≤ _ at gain
  exact finish _ (by omega) gain

theorem noTrig_trapped_unit_close {c : CaseIICtx} (top : CaseIITopData c)
    {m s : ℕ} (w : TrappedWitness c m) (unit : w.u=1 ∨ w.v=1) (ms : m<s) (s4 : 4≤s) (s5 : s≤5)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (z : TrappedWitness c s) (nz : IsNoTrigBounded z) (size : z.K_star.card≤w.K_star.card)
    (notzo : ¬ IsZOCovered c s) (expensive : c.Δ+c.Bonus<layerW c.F s) : c.Goal := by
  have W : z.w_star ≤ w.w_star := Nat.div_le_div_right size
  have b : z.b_star≤c.Bonus := top.hbdry_bonus _ z.hK
  have q (i : ℕ) (h : 2 ≤ i) : (2*z.w_star+1+z.b_star)/(i+1) ≤ (2*z.w_star+1+z.b_star)/3 :=
    Nat.div_le_div_left (by omega) (by decide)
  have x := nz.2.2.1.trans (q _ nz.1)
  have y := nz.2.2.2.trans (q _ nz.2.1)
  have eq := z.hWh_sub_Δ
  have small : 3*(layerW c.F s-c.Δ)+1≤w.w_star+2*c.Bonus := by omega
  obtain ⟨v,same,_,_,ur,vr,_⟩ := trappedWitness_transfer_to_larger_K z w.hK size
  have u : 2≤v.u := ur ▸ nz.1
  have t : 2≤v.v := vr ▸ nz.2.1
  rcases unit with left|right
  · exact unitTrappedOriented top w left ms s4 s5 low mid allTau v same u t small notzo expensive
  obtain ⟨w',wk,wu,_,_,_,_,_⟩ := trappedWitness_swap w
  obtain ⟨v',vk,vu,vv,_,_,_,_⟩ := trappedWitness_swap v
  apply (CaseIICtx.swap_goal_iff c).mp
  refine unitTrappedOriented top.swap w' (wu.trans right) ms s4 s5 ?_ ?_ ?_ v'
      (vk.trans (same.trans wk.symm)) (vu ▸ t) (vv ▸ u) ?_ ?_ ?_
  · intro h hh
    rw [swap_layerW_F,swap_layerW_F']; exact low h hh
  · exact fun h hh => (isZOCovered_swap_iff c h).mpr (mid h hh)
  · intro h hh
    obtain ⟨a,b,ab,le⟩ := allTau h hh
    exact ⟨a,b,ab,by rw [swap_layerW_F]; exact le⟩
  · rw [swap_layerW_F]; change _ ≤ w'.K_star.card/2+2*c.Bonus
    rw [wk]; exact small
  · exact fun h => notzo ((isZOCovered_swap_iff c s).mp h)
  · rw [swap_layerW_F]; exact expensive

end Erdos561
