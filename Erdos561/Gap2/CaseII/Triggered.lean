module

public import Erdos561.Gap2.CaseII.Gap2CaseIIMixedResidual

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiCaseAHelpers
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiStage1

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Internal edges of one selected component and the cost of its mixed residual family. -/
noncomputable def CaseIICtx.componentMixedBound (c : CaseIICtx) (K : Finset (Fin c.N)) (p : ℕ) : ℕ :=
  let w := K.card/2
  let b := bdryDef c.G c.D K
  let F := shiftFam (cappedRemQ c.n w b p) (cappedRemQ c.m w b p)
    (c.d+p) (finsetAdd c.S {0,p}) 0
  c.D*w+(c.D-b)/2+targetLFam F

/-- These residual families use the same extracted graph. -/
noncomputable def CaseIICtx.triggeredResiduals (c : CaseIICtx) (K : Finset (Fin c.N)) :=
  {c.F', c.F_red K, c.F_blue K} ∪ (Icc 1 (K.card/2)).image (c.F_mixed K)

private lemma red_trigger_defect_surplus {c : CaseIICtx} (top : CaseIITopData c)
    {t : ℕ} (w : TrappedWitness c t) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) :
    layerW c.F t + (w.w_star + (w.b_star+4)/6 - gap2Q w.w_star w.b_star w.u) ≤
      c.Δ + tauAB c.H (w.u-1) (w.v-1) := by
  obtain ⟨GR, GB, bR, bB, bd, credit, _, bank, _⟩ := witness_multi_smart_bRB_full top w hu hv
  have cap : (2*w.w_star+1+bR)/(w.u+1) ≤ gap2Q w.w_star w.b_star w.u :=
    Nat.div_le_div_right (by omega)
  have boost := bank 0 (Nat.zero_le _) (by have h : 2 ≤ w.y_v := w.hyv_lo; omega)
    (by simp only [Nat.sub_zero]; omega)
  simp only [Nat.sub_zero] at boost
  omega

private theorem tau_le_its_layer {N a b k : ℕ} (H : SimpleGraph (Fin N)) (sum : a+b=k) :
    tauAB H a b ≤ layerT H k := by
  have cap : a ∈ Icc 0 k := mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
  have le := Finset.le_sup (f:=fun i => tauAB H i (k-i)) cap
  rw [show k-a=b by omega] at le
  exact le

/-- The lower family and upper hitting numbers may each contribute some of the pivot's width. -/
private theorem close_paid_pivot {c : CaseIICtx} {R : Finset (List ℕ × List ℕ)}
    {s low high : ℕ} (s2 : 2 ≤ s) (sD : s ≤ c.D)
    (peel : familyPeelBound c R s ≤ c.H.edgeSet.ncard)
    (pre : (∑ h ∈ Icc 1 (s-1), layerW c.F h) + low ≤
      (s-1)*c.Δ + ∑ h ∈ Icc 1 (s-1), layerW R h)
    (post : (∑ h ∈ Icc (s+1) c.D, layerW c.F h) + high ≤
      (c.D-s)*c.Δ + ∑ h ∈ Icc (s+1) c.D, layerT c.H (h-1))
    (pay : layerW c.F s ≤ c.Δ+c.Bonus+low+high) : c.Goal := by
  have larger : (∑ h ∈ Icc 1 (s-1), layerW R h) ≤
      ∑ h ∈ Icc 1 (s-1), max (layerW R h) (layerT c.H (s-1)) :=
    sum_le_sum (fun _ _ => le_max_left ..)
  unfold familyPeelBound at peel
  have graph := c.he_tot
  change c.D*c.Δ + c.E_const + c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard at graph
  have reserve : c.Bonus+c.need=c.E_const := Nat.sub_add_cancel ((Nat.le_add_right _ _).trans c.hneed)
  have mult : (s-1)*c.Δ+c.Δ+(c.D-s)*c.Δ=c.D*c.Δ := by
    rw [← Nat.succ_mul,show (s-1).succ=s by omega,← Nat.add_mul, Nat.add_sub_of_le sD]
  unfold CaseIICtx.Goal
  rw [sum_Icc_split_at sD]
  have first := Finset.sum_Icc_succ_top (f:=layerW c.F) (a:=1) (b:=s-1) (by omega)
  rw [show s-1+1=s by omega] at first
  rw [first]
  omega

private theorem paid_suffix_with_donor {c : CaseIICtx} (noFit : ¬ HasFitBdry c)
    {s j credit : ℕ} (s1 : 1 ≤ s) (sj : s < j) (jD : j ≤ c.D)
    (donor : layerW c.F j + credit ≤ c.Δ + layerT c.H (j-1)) :
    (∑ h ∈ Icc (s+1) c.D, layerW c.F h) + credit ≤
      (c.D-s)*c.Δ + ∑ h ∈ Icc (s+1) c.D, layerT c.H (h-1) := by
  let tail := Icc (s+1) c.D
  have member : j ∈ tail := mem_Icc.mpr ⟨sj,jD⟩
  have high (h) (hh : h∈tail) : layerW c.F h + (if h=j then credit else 0) ≤ c.Δ+layerT c.H (h-1) := by
    by_cases same : h=j
    · simpa [same] using donor
    · rw [if_neg same,add_zero]
      have h2 := (mem_Icc.mp hh).1
      obtain ⟨a,b,split,le⟩ := trig_all_hasTauBound c noFit (mem_Icc.mpr ⟨by omega,(mem_Icc.mp hh).2⟩)
      exact le.trans (Nat.add_le_add_left (tau_le_its_layer c.H split) _)
  have total := sum_le_sum high
  simp only [sum_add_distrib,sum_ite_eq',if_pos member,sum_const,nsmul_eq_mul] at total
  have card : tail.card = c.D-s := by simp only [tail,Nat.card_Icc];omega
  rwa [card] at total

private theorem triggered_close_of_paid_prefix {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t s : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) {R : Finset (List ℕ × List ℕ)}
    (s2 : 2≤s) (st : s<t) (peel : familyPeelBound c R s ≤ c.H.edgeSet.ncard)
    (prefixSum : (∑ h∈Icc 1 (s-1), layerW c.F h) ≤ (s-1)*c.Δ+∑ h∈Icc 1 (s-1), layerW R h)
    (eligible : layerW c.F s+gap2Q w.w_star w.b_star w.u ≤ c.Δ+w.w_star+c.Bonus+(w.b_star+4)/6) :
    c.Goal := by
  let gain := w.w_star+(w.b_star+4)/6-gap2Q w.w_star w.b_star w.u
  have donor : layerW c.F t+gain ≤ c.Δ+layerT c.H (t-1) :=
    (red_trigger_defect_surplus top w hu hv red).trans (Nat.add_le_add_left
      (tau_le_its_layer c.H (by have := w.huv;omega)) _)
  exact close_paid_pivot (low:=0) (high:=gain) s2 (st.le.trans w.hh_bounds.2) peel
    (by simpa using prefixSum)
    (paid_suffix_with_donor noFit (by omega) st w.hh_bounds.2 donor) (by dsimp only [gain];omega)

private lemma red_close_two_matching_credits {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t r : ℕ} (w : TrappedWitness c t)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (r2 : 2 ≤ r) (rD : r ≤ c.D) (separate : r ≠ t) {R a b : ℕ} (ab : a+b=r-1)
    (early : layerW c.F r + R ≤ c.Δ + tauAB c.H a b)
    (paid : layerW c.F 1 + gap2Q w.w_star w.b_star w.u ≤
      c.Δ + matchingNum c.H + c.Bonus + w.w_star + (w.b_star+4)/6 + R) : c.Goal := by
  let T := w.w_star + (w.b_star+4)/6 - gap2Q w.w_star w.b_star w.u
  have es := red_trigger_defect_surplus top w hu hv red
  have td := w.hh_bounds.2
  apply caseII_close_matching_surplus (fun h => (if h=r then R else 0)+(if h=t then T else 0))
  · intro h hh
    by_cases eq : h=r
    · subst h
      simpa [separate] using
        (show ∃ a b, a+b=r-1 ∧ layerW c.F r+R ≤ c.Δ+tauAB c.H a b from ⟨a,b,ab,early⟩)
    by_cases atT : h=t
    · subst h
      simpa [eq,T] using (show ∃ a b, a+b=t-1 ∧ layerW c.F t+T ≤ c.Δ+tauAB c.H a b from
        ⟨w.u-1,w.v-1,by have := w.huv; omega,es⟩)
    · simpa [eq,atT,HasTauBound] using trig_all_hasTauBound c noFit hh
  · simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (mem_Icc.mpr ⟨r2,rD⟩),
      if_pos (mem_Icc.mpr ⟨(by have := w.huv; omega : 2 ≤ t),td⟩), T]
    omega

/-- A witness with a unit blue coordinate charges the missing first width to
the unused blue slots in its component. -/
private lemma unit_blue_matching {c : CaseIICtx} (top : CaseIITopData c) {r : ℕ}
    (z : TrappedWitness c r) (unit : z.v = 1) :
    layerW c.F 1 + z.b'.length ≤ c.Δ + matchingNum c.H + z.w_star + 1 := by
  have first := fitBdry_k0_W1_le z top.hk0
  have len : z.b'.length ≤ z.w_star := by
    have upper := (trappedWitness_xy_le_wstar top.hk0 z).2
    simpa only [TrappedWitness.y_v,unit,countGe_one_eq_length z.hb'] using upper
  by_cases le : z.a'.length ≤ matchingNum c.H
  · omega
  have small : matchingNum c.H < z.a'.length := by omega
  have vol := (nu_vertex_isolation_symm z.ha z.hb z.hArr z.hK z.hKs₁ (X := c.X)
    (isValidSeq_length_pos z.hb') small).1
  change excessSum z.b' + 2*z.b'.length + z.a'.length ≤ z.K_star.card + 1 + matchingNum c.H at vol
  rw [z.hK_card] at vol
  omega

private lemma unit_red_matching {c : CaseIICtx} (top : CaseIITopData c) {s : ℕ}
    (z : TrappedWitness c s) (unit : z.u = 1) :
    layerW c.F 1 + z.x_u ≤ c.Δ + matchingNum c.H + z.w_star + 1 := by
  have first := fitBdry_k0_W1_le z top.hk0
  have len := (trappedWitness_xy_le_wstar top.hk0 z).1
  have eq : z.x_u=z.a'.length := by simp [TrappedWitness.x_u,unit,countGe_one_eq_length z.ha']
  rw [eq] at len ⊢
  by_cases le : z.b'.length ≤ matchingNum c.H
  · omega
  have small : matchingNum c.H < z.b'.length := by omega
  have vol := (nu_vertex_isolation z.ha z.hb z.hArr z.hK z.hKs₁ (X := c.X)
    (isValidSeq_length_pos z.ha') small).1
  change excessSum z.a' + 2*z.a'.length + z.b'.length ≤ z.K_star.card + 1 + matchingNum c.H at vol
  rw [z.hK_card] at vol
  omega

/-- A unit-side trapped row can be skipped using the red trigger's surplus,
or its contribution to the matching already pays the first width. -/
private theorem unit_row_sharp_credit_or_goal {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬ HasFitBdry c)
    {t s : ℕ} (w : TrappedWitness c t) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) (sz : 2 ≤ s) (ne : s ≠ t)
    (maximal : ∀ L ∈ c.Ks, L.card ≤ w.K_star.card)
    (z₀ : TrappedWitness c s) (unit : z₀.u=1 ∨ z₀.v=1) :
    layerW c.F s + 1 + w.w_star + c.Bonus + (w.b_star+4)/6 ≤
      c.Δ + gap2Q w.w_star w.b_star s + gap2Q w.w_star w.b_star w.u ∨ c.Goal := by
  by_cases affordable : layerW c.F s + 1 + w.w_star + c.Bonus + (w.b_star+4)/6 ≤
      c.Δ + gap2Q w.w_star w.b_star s + gap2Q w.w_star w.b_star w.u
  · exact Or.inl affordable
  right
  obtain ⟨z,same,_,_,zu,zv,_⟩ := trappedWitness_transfer_to_larger_K z₀ w.hK (maximal _ z₀.hK)
  have sizes : z.w_star = w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) same
  have defs : z.b_star = w.b_star := congrArg (bdryDef c.G c.D) same
  have eq := z.hWh_sub_Δ.1
  have pos := z.hWh_sub_Δ.2
  obtain ⟨xcap,ycap⟩ := trappedWitness_xy_le_wstar top.hk0 z
  rw [sizes] at xcap ycap eq
  let R := w.w_star-gap2Q w.w_star w.b_star s
  have pay (unitN other : ℕ) (otherCap : other ≤ w.w_star)
      (sum : unitN + other = z.x_u + z.y_v)
      (match1 : layerW c.F 1 + unitN ≤ c.Δ + matchingNum c.H + w.w_star + 1)
      (row : gap2Q w.w_star w.b_star s < other → ∃ a b, a+b=s-1 ∧
        layerW c.F s + R ≤ c.Δ + tauAB c.H a b) : c.Goal := by
    by_cases large : gap2Q w.w_star w.b_star s < other
    · obtain ⟨a,b,add,hit⟩ := row large
      apply red_close_two_matching_credits top noFit w hu hv red (by omega) z.hh_bounds.2 ne add hit
      dsimp only [R]
      omega
    · obtain ⟨a,b,add,hit⟩ := trig_all_hasTauBound c noFit (mem_Icc.mpr z.hh_bounds)
      apply red_close_two_matching_credits top noFit w hu hv red (by omega) z.hh_bounds.2 ne (R:=0) add
        (by simpa using hit)
      omega
  rcases unit with one | one
  · have one' : z.u=1 := zu.trans one
    have match1 := unit_red_matching top z one'
    rw [sizes] at match1
    apply pay z.x_u z.y_v ycap rfl match1
    intro big
    have hit := bdry_y_gt_q_zo_surp z one' (by simpa [sizes,defs,gap2Q] using big)
    exact ⟨0,s-1,by omega,by simpa [R,gap2Q,sizes,defs] using hit⟩
  · have one' : z.v=1 := zv.trans one
    have match1 := unit_blue_matching top z one'
    have e : z.y_v = z.b'.length := by simp [TrappedWitness.y_v,one',countGe_one_eq_length z.hb']
    rw [sizes,←e] at match1
    apply pay z.y_v z.x_u xcap (Nat.add_comm ..) match1
    intro big
    have hit := bdry_x_gt_q_zo_surp z one' (by simpa [sizes,defs,gap2Q] using big)
    exact ⟨s-1,0,by omega,by simpa [R,gap2Q,sizes,defs] using hit⟩

/-- A boundary row is small enough to skip whenever matching alone has not settled the case. -/
private theorem unit_row_credit_or_goal {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬ HasFitBdry c)
    {t s : ℕ} (w : TrappedWitness c t) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) (ne : s ≠ t)
    (maximal : ∀ L ∈ c.Ks, L.card ≤ w.K_star.card)
    (z : TrappedWitness c s) (unit : z.u=1 ∨ z.v=1) :
    layerW c.F s + gap2Q w.w_star w.b_star w.u ≤
      c.Δ + w.w_star + c.Bonus + (w.b_star+4)/6 ∨ c.Goal := by
  rcases unit_row_sharp_credit_or_goal top noFit w hu hv red z.hh_bounds.1 ne maximal z unit with bound | done
  · left
    have bonus := top.hbdry_bonus _ w.hK
    change w.b_star ≤ c.Bonus at bonus
    have qb (i : ℕ) (hi : 2 ≤ i) : 3 * gap2Q w.w_star w.b_star i ≤ 2*w.w_star+1+w.b_star :=
      (Nat.mul_le_mul_right _ (by omega : 3 ≤ i + 1)).trans (Nat.mul_div_le ..)
    have := qb s z.hh_bounds.1
    have := qb w.u hu
    omega
  · exact Or.inr done

/-- Except at heights three and four with a degree-two original trigger,
a second unit-side trapped row settles the case using the matching number. -/
private theorem large_unit_row_closes {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬ HasFitBdry c)
    {t s : ℕ} (w : TrappedWitness c t) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) (sz : 3 ≤ s) (ne : s ≠ t)
    (maximal : ∀ L ∈ c.Ks, L.card ≤ w.K_star.card)
    (z : TrappedWitness c s) (unit : z.u=1 ∨ z.v=1) (high : 5 ≤ s ∨ 3 ≤ w.u) : c.Goal := by
  rcases unit_row_sharp_credit_or_goal top noFit w hu hv red (by omega) ne maximal z unit with bound | done
  · have bonus := top.hbdry_bonus _ w.hK
    change w.b_star ≤ c.Bonus at bonus
    have pos := (mem_trappedLayers_iff.mp z.hhT).2
    change c.Δ + layerW c.F' s < layerW c.F s at pos
    have mul (i a : ℕ) (le : a ≤ i+1) : a*gap2Q w.w_star w.b_star i ≤ 2*w.w_star+1+w.b_star :=
      (Nat.mul_le_mul_right _ le).trans (Nat.mul_div_le ..)
    rcases high with big | big
    · have := mul s 6 (by omega)
      have := mul w.u 3 (by omega)
      omega
    · have := mul s 4 (by omega)
      have := mul w.u 4 (by omega)
      omega
  · exact done


/-- A source with only a short forest on one side leaves a large matching after
all components are assigned to the opposite side. The trigger pays the missing stars. -/
private theorem triggered_close_of_small_rest_source {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t : ℕ} (w : TrappedWitness c t)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    {x : ℕ} (hx : x∈c.S_rest w.K_star) (rn : x<c.n.length) (bm : c.d+c.Δ_rest w.K_star-x<c.m.length)
    (short : min (c.n.length-x) (c.m.length-(c.d+c.Δ_rest w.K_star-x)) + gap2Q w.w_star w.b_star w.u ≤
      1+c.Bonus+w.w_star+(w.b_star+4)/6) : c.Goal := by
  let T := w.w_star+(w.b_star+4)/6-gap2Q w.w_star w.b_star w.u
  have high := red_trigger_defect_surplus top w hu hv red
  have tI : t∈Icc 2 c.D := mem_Icc.mpr w.hh_bounds
  apply caseII_close_matching_surplus (fun h => if h=t then T else 0)
  · intro h hh
    by_cases eq : h=t
    · subst h
      exact ⟨w.u-1,w.v-1,by have := w.huv; omega,by simpa [T] using high⟩
    · simpa only [if_neg eq, Nat.add_zero, HasTauBound] using trig_all_hasTauBound c noFit hh
  rw [Finset.sum_ite_eq',if_pos tI]
  have xd := c.hS_rest w.K_star x hx
  have budget := c.Δ_eq_Δ_rest_add w.hK
  change c.Δ=c.Δ_rest w.K_star+w.w_star at budget
  have len : layerW c.F 1 ≤ c.n.length+c.m.length-c.d-1 := by
    by_cases positive : 1 ≤ layerW c.F 1
    · obtain ⟨j,_,U,V,hu,hv,sum,_,_,eq⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS le_rfl positive
      rw [top.hk0] at sum
      simpa only [CaseIICtx.F,show U=1 by omega,show V=1 by omega,countGe_one_eq_length c.hn,
        countGe_one_eq_length c.hm] using eq.le
    · omega
  have small : min (c.n.length-x) (c.m.length-(c.d+c.Δ_rest w.K_star-x)) ≤ 1+c.Bonus+T := by dsimp only [T];omega
  obtain a|b := le_total (c.n.length-x) (c.m.length-(c.d+c.Δ_rest w.K_star-x))
  · rw [min_eq_left a] at small
    by_cases live : c.d+c.Δ-x<c.m.length
    · have inside : x∈c.S' := (c.mem_S'_iff_S_rest w.hK x).mpr (Or.inl hx)
      have matching := first_width_matching top inside rn live
      have := min_le_left (c.n.length-x) (c.m.length-(c.d+c.Δ-x))
      omega
    · omega
  · rw [min_eq_right b] at small
    by_cases live : x+w.w_star<c.n.length
    · have inside : x+w.w_star∈c.S' := (c.mem_S'_iff_S_rest w.hK _).mpr (Or.inr ⟨x,hx,rfl⟩)
      have blue : c.d+c.Δ-(x+w.w_star)=c.d+c.Δ_rest w.K_star-x := by omega
      have matching := first_width_matching top inside live (by simpa only [blue] using bm)
      rw [blue] at matching
      have := min_le_right (c.n.length-(x+w.w_star)) (c.m.length-(c.d+c.Δ_rest w.K_star-x))
      omega
    · omega

private lemma capped_q2_loss {n : List ℕ} (hn : IsValidSeq n) {W b p i : ℕ}
    (hp : 1 ≤ p) (pW : p ≤ W) (q2 : min W (gap2Q W b 2) ≤ p) (hi : 1 ≤ i) :
    countGe n i ≤ countGe (cappedRemQ n W b p) i + (if i=1 then W-p else 0) := by
  have spec := (cappedRemQ_spec hn W b p hp).2 i hi
  by_cases alive : 0<countGe n i
  · have raw := exactRemQKCount_ge_sub n W b 0 (v:=i) le_rfl (le_headD_of_countGe_pos hn alive)
    simp only [if_neg (by omega : ¬ i ≤ 0),Nat.sub_zero] at raw
    by_cases first : i=1
    · have := min_le_left W (gap2Q W b i)
      rw [spec,if_pos first]
      omega
    · have q := gap2Q_anti W b (by omega : 2 ≤ i)
      have := min_le_min_left W q
      rw [spec,if_neg first]
      omega
  · omega

/-- The degree-two capped family retains the ordinary extraction on every positive layer.
Only the first layer can lose an additional W-p. -/
theorem mixed_retains_extraction {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (hK : K ∈ c.Ks) {p : ℕ} (hp : 1 ≤ p) (pW : p ≤ K.card/2)
    (q2 : min (K.card/2) (gap2Q (K.card/2) (bdryDef c.G c.D K) 2) ≤ p)
    (deep : ∀ z∈c.S_rest K, z<c.n.length → c.d+c.Δ_rest K-z<c.m.length →
      K.card/2-p < min (c.n.length-z) (c.m.length-(c.d+c.Δ_rest K-z))) {h : ℕ} (hh : 1 ≤ h) :
    layerW c.F' h ≤ layerW (c.F_mixed K p) h + (if h=1 then K.card/2-p else 0) := by
  let W := K.card/2
  let b := bdryDef c.G c.D K
  let dn := c.d+c.Δ_rest K
  let a := cappedRemQ c.n W b p
  let d := cappedRemQ c.m W b p
  have va : IsValidSeq a := (cappedRemQ_spec c.hn W b p hp).1
  have vd : IsValidSeq d := (cappedRemQ_spec c.hm W b p hp).1
  have cap (z) (hz : z∈finsetAdd (c.S_rest K) {0,p}) : z≤dn+p := by
    obtain ⟨y,hy,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hz
    have := c.hS_rest K y hy
    simp only [mem_insert,mem_singleton] at hj
    dsimp only [dn];omega
  by_cases positive : 0 < layerW c.F' h
  · obtain ⟨z,hz,U,V,hU,hV,uv,na,mb,eq⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS' hh positive
    rw [top.hk0] at uv
    change layerW c.F' h = _ at eq
    have nk := capped_q2_loss c.hn hp pW q2 hU
    have mk := capped_q2_loss c.hm hp pW q2 hV
    change countGe c.n U ≤ countGe a U+(if U=1 then W-p else 0) at nk
    change countGe c.m V ≤ countGe d V+(if V=1 then W-p else 0) at mk
    have nlen : countGe c.n U ≤ c.n.length := List.length_filter_le ..
    have mlen : countGe c.m V ≤ c.m.length := List.length_filter_le ..
    have budget := c.Δ_eq_Δ_rest_add hK
    have fin : c.d+c.Δ=dn+W := by dsimp only [dn,W];omega
    rw [fin] at mb eq
    have nr (y) (_hy : y < c.n.length) (de : W-p < c.n.length-y) (n : y<countGe c.n U) : y<countGe a U := by
      by_cases one : U=1
      · rw [if_pos one,one,countGe_one_eq_length c.hn] at nk
        rw [one]
        omega
      · simp only [if_neg one,Nat.add_zero] at nk
        omega
    have mr (y) (_hy : y < c.m.length) (de : W-p < c.m.length-y) (n : y<countGe c.m V) : y<countGe d V := by
      by_cases one : V=1
      · rw [if_pos one,one,countGe_one_eq_length c.hm] at mk
        rw [one]
        omega
      · simp only [if_neg one,Nat.add_zero] at mk
        omega
    have cost : (if U=1 then W-p else 0)+(if V=1 then W-p else 0) ≤
        W-p+(if h=1 then W-p else 0) := by split_ifs <;> omega
    have pay (j) (mem : j∈finsetAdd (c.S_rest K) {0,p}) (hn : j<countGe a U) (hm : dn+p-j<countGe d V) :=
      layerW_shiftFam_ge_of_UV va vd (k:=0) cap mem hh hU hV (by omega : U+V=h+0+1) hn hm
    rcases (c.mem_S'_iff_S_rest hK z).mp hz with hz | ⟨y,hy,rfl⟩
    · have bound : z ≤ dn := c.hS_rest K z hz
      have big := deep z hz (by omega) (by change dn-z<c.m.length;omega)
      change W-p<min (c.n.length-z) (c.m.length-(dn-z)) at big
      have x := nr z (by omega) (by omega) na
      have m := pay z (mem_finsetAdd_iff.mpr ⟨z,hz,0,by simp,by omega⟩) x (by split_ifs at mk <;> omega)
      change countGe a U+countGe d V-(dn+p)-1 ≤ layerW (c.F_mixed K p) h at m
      change _ ≤ _ + (if h=1 then W-p else 0)
      omega
    · change y+W < countGe c.n U at na
      change dn+W-(y+W) < countGe c.m V at mb
      have bound : y ≤ dn := c.hS_rest K y hy
      have big := deep y hy (by omega) (by change dn-y<c.m.length;omega)
      change W-p<min (c.n.length-y) (c.m.length-(dn-y)) at big
      have yv := mr (dn-y) (by omega) (by omega) (by omega)
      have m := pay (y+p) (mem_finsetAdd_iff.mpr ⟨y,hy,p,by simp,rfl⟩)
        (by split_ifs at nk <;> omega) (by omega)
      change countGe a U+countGe d V-(dn+p)-1 ≤ layerW (c.F_mixed K p) h at m
      change _ ≤ _ + (if h=1 then W-p else 0)
      omega
  · omega

/-- Unless first-layer matching closes the branch, a degree-two cap preserves the ordinary
extraction at every higher layer, with at most a single first-layer loss. -/
theorem mixed_retains_of_triggered {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    {p : ℕ} (hp : 1≤p) (pW : p≤w.w_star) (q2 : min w.w_star (gap2Q w.w_star w.b_star 2)≤p)
    (openGoal : ¬c.Goal) {h : ℕ} (hh : 1≤h) :
    layerW c.F' h ≤ layerW (c.F_mixed w.K_star p) h + (if h=1 then w.w_star-p else 0) := by
  apply mixed_retains_extraction top w.hK hp pW q2 _ hh
  intro z hz nr mb
  have small := fun short => openGoal (triggered_close_of_small_rest_source top noFit w hu hv red hz nr mb short)
  have qmon := gap2Q_anti w.w_star w.b_star hu
  change w.w_star-p < _
  by_contra! barred
  apply small
  omega

/-- A supporting interior split keeps both cumulative counts under the degree-two cap.
Either endpoint that remains live consequently retains the entire mixed shift credit. -/
private theorem mixed_interior_of_endpoint {c : CaseIICtx} {K : Finset (Fin c.N)} {h p u v z : ℕ}
    (hp : 1≤p) (pW : p≤K.card/2) (q2 : min (K.card/2) (gap2Q (K.card/2) (bdryDef c.G c.D K) 2)≤p)
    (hz : z∈c.S_rest K) (hu : 2≤u) (hv : 2≤v) (uv : u+v=h+1)
    (rn : z<countGe c.n u) (bm : c.d+c.Δ_rest K-z<countGe c.m v)
    (endpt : z+p<countGe c.n u ∨ c.d+c.Δ_rest K-z+p<countGe c.m v) :
    countGe c.n u+countGe c.m v-(c.d+c.Δ_rest K+p)-1 ≤ layerW (c.F_mixed K p) h := by
  let W := K.card/2
  let b := bdryDef c.G c.D K
  let dn := c.d+c.Δ_rest K
  let a := cappedRemQ c.n W b p
  let m := cappedRemQ c.m W b p
  have va : IsValidSeq a := (cappedRemQ_spec c.hn W b p hp).1
  have vm : IsValidSeq m := (cappedRemQ_spec c.hm W b p hp).1
  have cap (y) (mem : y∈finsetAdd (c.S_rest K) {0,p}) : y≤dn+p := by
    obtain ⟨x,hx,i,hi,rfl⟩ := mem_finsetAdd_iff.mp mem
    have src := c.hS_rest K x hx
    simp only [mem_insert,mem_singleton] at hi
    dsimp only [dn];omega
  have nr := capped_q2_loss c.hn hp pW q2 (by omega : 1≤u)
  have mr := capped_q2_loss c.hm hp pW q2 (by omega : 1≤v)
  simp only [if_neg (by omega : ¬u=1),Nat.add_zero] at nr
  simp only [if_neg (by omega : ¬v=1),Nat.add_zero] at mr
  change countGe c.n u≤countGe a u at nr
  change countGe c.m v≤countGe m v at mr
  have zd : z≤dn := c.hS_rest K z hz
  change dn-z<countGe c.m v at bm
  change z+p<countGe c.n u ∨ dn-z+p<countGe c.m v at endpt
  obtain ⟨y,mem,ra,mb⟩ : ∃ y∈finsetAdd (c.S_rest K) {0,p}, y<countGe a u ∧ dn+p-y<countGe m v := by
    rcases endpt with red|blue
    · exact ⟨z+p,mem_finsetAdd_iff.mpr ⟨z,hz,p,by simp,rfl⟩,by omega,by omega⟩
    · exact ⟨z,mem_finsetAdd_iff.mpr ⟨z,hz,0,by simp,by omega⟩,by omega,by omega⟩
  have lower := layerW_shiftFam_ge_of_UV va vm (k:=0) cap mem (by omega : 1≤h)
    (by omega : 1≤u) (by omega : 1≤v) (by omega : u+v=h+0+1) ra mb
  change countGe a u + countGe m v - (dn+p) - 1 ≤ layerW (c.F_mixed K p) h at lower
  change _ - (dn+p) - 1 ≤ _
  omega

/-- At an interior trapped split, spending the shift on a sufficiently long side keeps
the full difference between the ordinary and mixed shifts as surplus. -/
private theorem mixed_interior_trapped_surplus {c : CaseIICtx} (top : CaseIITopData c)
    {s p : ℕ} (w : TrappedWitness c s) (hp : 1≤p) (pW : p≤w.w_star)
    (q2 : min w.w_star (gap2Q w.w_star w.b_star 2)≤p) (hu : 2≤w.u) (hv : 2≤w.v)
    (largeCounts : p<w.x_u ∨ p<w.y_v) :
    layerW c.F s+(w.w_star-p)≤c.Δ+layerW (c.F_mixed w.K_star p) s := by
  obtain ⟨x,hx,j,hj,_,_,_,_,na,mb⟩ := trappedWitness_to_UV w
  have jj : j=0 := by have k := top.hk0; omega
  subst j
  simp only [top.hk0,add_zero,Nat.sub_zero] at na mb
  have sum := w.huv
  have xp : c.X.card+2≤w.x_u := w.hxu_lo
  have yp : 2≤w.y_v := w.hyv_lo
  have bud := c.Δ_eq_Δ_rest_add w.hK
  have total := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at total
  change c.Δ=c.Δ_rest w.K_star+w.w_star at bud
  have xd := c.hS x hx
  let z := x+w.W₁
  have hz : z∈c.S_rest w.K_star := by
    apply mem_finsetAdd_iff.mpr ⟨x,hx,w.W₁,?_,rfl⟩
    apply mem_achievableSet_iff.mpr ⟨w.Ks₁,?_,0,Nat.zero_le _,by simp [TrappedWitness.W₁]⟩
    intro L hL
    exact List.mem_toFinset.mpr ((c.hnd.mem_erase_iff).mpr
      ⟨(Finset.mem_erase.mp (w.hKs₁ hL)).1, List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hL)).2⟩)
  have eq := w.hWh_sub_Δ.1
  have pos := w.hWh_sub_Δ.2
  have large : z+p<countGe c.n w.u ∨ c.d+c.Δ_rest w.K_star-z+p<countGe c.m w.v := by
    dsimp only [z];omega
  have lower := mixed_interior_of_endpoint hp pW q2 hz hu hv (by omega : w.u+w.v=s+1)
    (by dsimp only [z];omega) (by dsimp only [z];omega) large
  omega


private theorem early_large_trapped {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t h : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (maximal : ∀ L∈c.Ks, L.card≤w.K_star.card) (fail : ¬c.Goal)
    {p : ℕ} (hp : 1≤p) (pEq : p=min w.w_star (gap2Q w.w_star w.b_star 2))
    (ne : h≠t) (trapped : h∈c.T)
    (large : c.Δ+w.w_star+c.Bonus+(w.b_star+4)/6 < layerW c.F h+gap2Q w.w_star w.b_star w.u) :
    layerW c.F h + (w.w_star-p) ≤ c.Δ + layerW (c.F_mixed w.K_star p) h := by
  let z₀ := c.witness_of_mem_T trapped
  obtain ⟨z,same,_,_,_,_,_⟩ := trappedWitness_transfer_to_larger_K z₀ w.hK (maximal _ z₀.hK)
  have sizes : z.w_star = w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) same
  have defs : z.b_star = w.b_star := congrArg (bdryDef c.G c.D) same
  have interior : 2≤z.u ∧ 2≤z.v := by
    by_contra! small
    have unit : z.u=1 ∨ z.v=1 := by have := z.hu1;have := z.hv1;omega
    exact (unit_row_credit_or_goal top noFit w hu hv red ne maximal z unit).elim (by omega) fail
  have hit : p<z.x_u ∨ p<z.y_v := by
    by_contra! capped
    have eq := z.hWh_sub_Δ.1
    have pos := z.hWh_sub_Δ.2
    rw [sizes] at eq
    have bonus : w.b_star≤c.Bonus := top.hbdry_bonus _ w.hK
    have qle := gap2Q_anti w.w_star w.b_star hu
    have pq := min_le_right w.w_star (gap2Q w.w_star w.b_star 2)
    have mul : 3 * gap2Q w.w_star w.b_star 2 ≤ 2*w.w_star+1+w.b_star := Nat.mul_div_le ..
    omega
  have bound := mixed_interior_trapped_surplus top z hp
    (by rw [sizes,pEq];exact min_le_left ..) (by rw [sizes,defs,pEq]) interior.1 interior.2 hit
  simpa only [same,sizes] using bound

private theorem untrapped_mixed {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬HasFitBdry c)
    {t : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) (fail : ¬c.Goal)
    {p : ℕ} (hp : 1≤p) (pEq : p=min w.w_star (gap2Q w.w_star w.b_star 2))
    {h : ℕ} (h1 : 1≤h) (hD : h≤c.D) (outside : h∉c.T) :
    layerW c.F h ≤ c.Δ+layerW (c.F_mixed w.K_star p) h + (if h=1 then w.w_star-p else 0) := by
  have ordinary : layerW c.F h ≤ c.Δ+layerW c.F' h := by
    by_cases one : h=1
    · subst h;exact c.h1_untrapped
    · by_contra! short
      exact outside (mem_trappedLayers_iff.mpr ⟨mem_Icc.mpr ⟨by omega,hD⟩,short⟩)
  have retain := mixed_retains_of_triggered top noFit w hu hv red hp (by rw [pEq];exact min_le_left ..)
    pEq.ge fail h1
  omega

/-- Before the first affordable row the ordinary family pays every height, or
a trapped height in the mixed family also pays the loss at height one. -/
private theorem large_prefix_paid {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (maximal : ∀ L∈c.Ks, L.card≤w.K_star.card) (fail : ¬c.Goal)
    {p M : ℕ} (hp : 1≤p) (pEq : p=min w.w_star (gap2Q w.w_star w.b_star 2))
    (M1 : 1≤M) (before : M<t)
    (large : ∀ h ∈ Icc 2 M, c.Δ+w.w_star+c.Bonus+(w.b_star+4)/6 <
      layerW c.F h+gap2Q w.w_star w.b_star w.u) :
    ∃ R, (R=c.F' ∨ R=c.F_mixed w.K_star p) ∧
      (∑ h ∈ Icc 1 M, layerW c.F h) ≤ M*c.Δ + ∑ h ∈ Icc 1 M, layerW R h := by
  have tD := w.hh_bounds.2
  have trapped (h) (mem : h∈Icc 2 M) (hit : h∈c.T) :=
    early_large_trapped top noFit w hu hv red maximal fail hp pEq
      (by have := (mem_Icc.mp mem).2;omega) hit (large h mem)
  by_cases someRow : ∃ j∈Icc 2 M, j∈c.T
  · obtain ⟨j,hj,jT⟩ := someRow
    let d := w.w_star-p
    let R := c.F_mixed w.K_star p
    refine ⟨R,Or.inr rfl,?_⟩
    have j2 := (mem_Icc.mp hj).1
    have jmem : j∈Icc 1 M := mem_Icc.mpr ⟨by omega,(mem_Icc.mp hj).2⟩
    have oneMem : 1∈Icc 1 M := mem_Icc.mpr ⟨le_rfl,M1⟩
    have each (h) (mem : h∈Icc 1 M) : layerW c.F h+(if h=j then d else 0) ≤
        c.Δ+layerW R h+(if h=1 then d else 0) := by
      obtain ⟨h1,hM⟩ := mem_Icc.mp mem
      by_cases eq : h=j
      · subst h
        rw [if_pos rfl,if_neg (by omega : j≠1),add_zero];exact trapped j hj jT
      rw [if_neg eq,add_zero]
      by_cases inT : h∈c.T
      · have h2 := (mem_Icc.mp (mem_trappedLayers_iff.mp inT).1).1
        have pay := trapped h (mem_Icc.mpr ⟨h2,hM⟩) inT
        dsimp only [R,d]
        omega
      · exact untrapped_mixed top noFit w hu hv red fail hp pEq h1 (by omega) inT
    have sum := sum_le_sum each
    simpa only [sum_add_distrib,sum_ite_eq',if_pos jmem,if_pos oneMem,sum_const,nsmul_eq_mul,
      Nat.cast_id,Nat.cast_id,Nat.cast_id,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_le_add_iff_right] using sum
  · refine ⟨c.F',Or.inl rfl,?_⟩
    have each (h) (mem : h∈Icc 1 M) : layerW c.F h≤ c.Δ+layerW c.F' h := by
      obtain ⟨h1,hM⟩ := mem_Icc.mp mem
      by_cases eq : h=1
      · subst h;exact c.h1_untrapped
      by_contra! short
      exact someRow ⟨h,mem_Icc.mpr ⟨by omega,hM⟩,mem_trappedLayers_iff.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,short⟩⟩
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.cast_id,Nat.cast_id,Nat.card_Icc,Nat.add_sub_cancel] using sum_le_sum each

/-- The extraction reserve pays the difference between the two-count threshold
and the credit from one mixed row. -/
private theorem degree_two_small_budget {c : CaseIICtx} (top : CaseIITopData c)
    {t : ℕ} (w : TrappedWitness c t) :
    let p := min w.w_star (gap2Q w.w_star w.b_star 2)
    2*p-w.w_star-1 ≤ c.Bonus+(w.w_star-p) := by
  intro p
  have bonus : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have cap : p ≤ (2*w.w_star+1+w.b_star)/3 := min_le_right ..
  have small : p ≤ w.w_star := min_le_left ..
  omega

private theorem weak_trigger_row_budget {c : CaseIICtx} (top : CaseIITopData c)
    {t : ℕ} (w : TrappedWitness c t) {p : ℕ}
    (q : p=min w.w_star (gap2Q w.w_star w.b_star 2)) (red : w.x_u≤p) (blue : w.y_v≤p) :
    layerW c.F t ≤ c.Δ + c.Bonus + (w.w_star-p) := by
  have row := w.hWh_sub_Δ.1
  have budget := degree_two_small_budget top w
  rw [← q] at budget
  omega

/-- A mixed failure strictly above a trigger of height at least four is small
enough to skip using a single additional degree-two credit. -/
private theorem late_mixed_failure_budget {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬ HasFitBdry c)
    {s t p : ℕ} (w : TrappedWitness c t) (maximal : ∀ J∈c.Ks, J.card≤w.K_star.card)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (q : p=min w.w_star (gap2Q w.w_star w.b_star 2)) (noGoal : ¬ c.Goal)
    (ht : 4 ≤ t) (later : t<s) (hs : s∈Icc 2 c.D)
    (fail : c.Δ+layerW (c.F_mixed w.K_star p) s < layerW c.F s) :
    layerW c.F s ≤ c.Δ+c.Bonus+(w.w_star-p) := by
  have card := w.hK_card
  have dim := (c.hcomp _ w.hK).hge
  have hp : 1 ≤ p := by rw [q];unfold gap2Q;have := c.hD5;omega
  have pW : p ≤ w.w_star := q ▸ min_le_left ..
  have qp := q.ge
  have ordinary := mixed_retains_of_triggered top noFit w hu hv red hp pW qp noGoal (h:=s) (by omega)
  rw [if_neg (show ¬s=1 by omega), Nat.add_zero] at ordinary
  have trap : s∈c.T := mem_trappedLayers_iff.mpr ⟨hs,by omega⟩
  let original := c.witness_of_mem_T trap
  obtain ⟨v,same,_,_,_,_,_⟩ := trappedWitness_transfer_to_larger_K original w.hK (maximal _ original.hK)
  have num : v.w_star=w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) same
  have bnd : v.b_star=w.b_star := congrArg (bdryDef c.G c.D) same
  by_cases unit : v.u=1 ∨ v.v=1
  · exact (noGoal (large_unit_row_closes top noFit w hu hv red (by omega) (by omega) maximal v unit (.inl (by omega)))).elim
  have u1 := v.hu1
  have v1 := v.hv1
  have vq : p=min v.w_star (gap2Q v.w_star v.b_star 2) := by rw [num,bnd];exact q
  have small : v.x_u≤p ∧ v.y_v≤p := by
    by_contra! excess
    have high : p<v.x_u ∨ p<v.y_v := by omega
    have gain := mixed_interior_trapped_surplus top v hp (num.symm ▸ pW) vq.ge
      (by omega) (by omega) high
    rw [same] at gain
    omega
  have bound := weak_trigger_row_budget top v vq small.1 small.2
  simpa only [num] using bound


/-- A surplus at the trigger covers the first layer. A second surplus above it
covers the first layer missed by the mixed family, on either side of the pivot. -/
private theorem triggered_close_of_later_mixed_surplus {c : CaseIICtx} {R : Finset (List ℕ × List ℕ)}
    {t j C : ℕ} (t2 : 2≤t) (tj : t<j) (jD : j≤c.D)
    (first : layerW c.F 1≤c.Δ+layerW R 1+C)
    (early : ∀ h∈Icc 2 (t-1), layerW c.F h≤c.Δ+layerW R h)
    (trigger : layerW c.F t+C≤c.Δ+layerW R t)
    (mixed : layerW c.F j+C≤c.Δ+layerW R j)
    (hit : layerW c.F j+C≤c.Δ+layerT c.H (j-1))
    (fails : ∀ s∈Icc (t+1) c.D, c.Δ+layerW R s<layerW c.F s →
      layerW c.F s≤c.Δ+c.Bonus+C)
    (tail : ∀ h∈Icc 2 c.D, layerW c.F h≤c.Δ+layerT c.H (h-1))
    (mass : ∑ h∈Icc 1 c.D, layerW R h≤c.H.edgeSet.ncard)
    (pivot : ∀ s∈Icc 2 c.D, ∀ lo hi : ℕ,
      (∑ h∈Icc 1 (s-1), layerW c.F h)+lo≤(s-1)*c.Δ+∑ h∈Icc 1 (s-1), layerW R h →
      (∑ h∈Icc (s+1) c.D, layerW c.F h)+hi≤(c.D-s)*c.Δ+∑ h∈Icc (s+1) c.D, layerT c.H (h-1) →
      layerW c.F s≤c.Δ+c.Bonus+lo+hi → c.Goal) : c.Goal := by
  classical
  have prefixSum (k : ℕ) (tk : t≤k)
      (cover : ∀ h∈Icc (t+1) k, layerW c.F h≤c.Δ+layerW R h) :
      (∑ h∈Icc 1 k, layerW c.F h)+(if j≤k then C else 0) ≤ k*c.Δ+∑ h∈Icc 1 k, layerW R h := by
    have rows (h) (mem : h∈Icc 1 k) :
        layerW c.F h+(if h=t then C else 0)+(if h=j then C else 0) ≤
        c.Δ+layerW R h+(if h=1 then C else 0) := by
      obtain ⟨h1,hk⟩ := mem_Icc.mp mem
      by_cases one : h=1
      · subst h
        simpa [show 1≠t by omega,show 1≠j by omega] using first
      by_cases atT : h=t
      · subst h
        simpa [show t≠j by omega,one] using trigger
      by_cases atJ : h=j
      · subst h
        simpa [atT,one] using mixed
      simp only [if_neg atT,if_neg atJ,if_neg one,Nat.add_zero]
      by_cases e : h<t
      · exact early h (mem_Icc.mpr ⟨by omega,by omega⟩)
      · exact cover h (mem_Icc.mpr ⟨by omega,hk⟩)
    have sum := sum_le_sum rows
    simp only [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_id,
      if_pos (show t∈Icc 1 k from mem_Icc.mpr ⟨by omega,tk⟩),
      if_pos (show 1∈Icc 1 k from mem_Icc.mpr ⟨le_rfl,by omega⟩)] at sum
    have equ : j∈Icc 1 k ↔ j≤k := by simp only [mem_Icc];omega
    by_cases inside : j≤k
    · rw [if_pos inside]
      rw [if_pos (equ.mpr inside)] at sum
      omega
    · rw [if_neg inside]
      rw [if_neg (fun h => inside (equ.mp h))] at sum
      omega
  let bad := (Icc (t+1) c.D).filter (fun h => c.Δ+layerW R h<layerW c.F h)
  by_cases found : bad.Nonempty
  · let s := bad.min' found
    have ⟨between,gap⟩ := mem_filter.mp (min'_mem bad found)
    change s∈Icc (t+1) c.D at between
    change c.Δ+layerW R s<layerW c.F s at gap
    have ⟨ts,sD⟩ := mem_Icc.mp between
    have low := prefixSum (s-1) (by omega) (by
      intro h hh
      by_contra! fail
      have ⟨th,hs⟩ := mem_Icc.mp hh
      have mem : h∈bad := mem_filter.mpr ⟨mem_Icc.mpr ⟨th,by omega⟩,fail⟩
      have minS : s≤h := Finset.min'_le bad h mem
      omega)
    have hiRow (h) (mem : h∈Icc (s+1) c.D) :
        layerW c.F h+(if h=j then C else 0)≤c.Δ+layerT c.H (h-1) := by
      by_cases eq : h=j
      · subst h
        simpa using hit
      · simp only [if_neg eq,Nat.add_zero]
        exact tail h (mem_Icc.mpr ⟨by have := (mem_Icc.mp mem).1;omega,(mem_Icc.mp mem).2⟩)
    have hi := sum_le_sum hiRow
    simp only [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,Nat.card_Icc] at hi
    rw [show c.D+1-(s+1)=c.D-s by omega] at hi
    apply pivot s (mem_Icc.mpr ⟨by omega,sD⟩) _ _ low hi
    have small := fails s between gap
    have ne : s ≠ j := by rintro rfl;omega
    simp only [mem_Icc]
    split_ifs <;> omega
  · have low := prefixSum c.D (by omega) (by
      intro h hh
      by_contra! gap
      exact found ⟨h,mem_filter.mpr ⟨hh,gap⟩⟩)
    have graph := c.he_tot
    change c.D*c.Δ+c.E_const+c.H.edgeSet.ncard≤c.G.edgeSet.ncard at graph
    have save : c.need≤c.E_const := (Nat.le_add_right _ _).trans c.hneed
    unfold CaseIICtx.Goal
    omega


private lemma triggered_prefix_or_close {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (maximal : ∀ L∈c.Ks, L.card≤w.K_star.card) (fail : ¬c.Goal)
    {p : ℕ} (hp : 1≤p) (pEq : p=min w.w_star (gap2Q w.w_star w.b_star 2)) :
    (∃ R, (R=c.F' ∨ R=c.F_mixed w.K_star p) ∧
      (∑ h ∈ Icc 1 (t-1), layerW c.F h) ≤ (t-1)*c.Δ + ∑ h ∈ Icc 1 (t-1), layerW R h) ∧
    (∀ h∈Icc 2 (t-1), layerW c.F h ≤ c.Δ+layerW (c.F_mixed w.K_star p) h) := by
  have ⟨t2,tD⟩ := w.hh_bounds
  let cheap (s : ℕ) := layerW c.F s+gap2Q w.w_star w.b_star w.u ≤
    c.Δ+w.w_star+c.Bonus+(w.b_star+4)/6
  let rows := (Icc 2 (t-1)).filter cheap
  have none : ¬rows.Nonempty := by
    intro hasRow
    let s := rows.min' hasRow
    obtain ⟨sI,pay⟩ := mem_filter.mp (rows.min'_mem hasRow)
    change s∈Icc 2 (t-1) at sI
    change cheap s at pay
    obtain ⟨s2,st⟩ := mem_Icc.mp sI
    have sD : s≤c.D := by omega
    have large (h) (hh : h∈Icc 2 (s-1)) : ¬ cheap h := by
      obtain ⟨h2,hs⟩ := mem_Icc.mp hh
      intro small
      have mem : h∈rows := mem_filter.mpr ⟨mem_Icc.mpr ⟨h2,by omega⟩,small⟩
      have le : s≤h := rows.min'_le _ mem
      omega
    obtain ⟨R,which,prefixSum⟩ := large_prefix_paid top noFit w hu hv red maximal fail hp pEq
      (M:=s-1) (by omega) (by omega) (fun h mem => lt_of_not_ge (large h mem))
    have peel : familyPeelBound c R s ≤ c.H.edgeSet.ncard := by
      rcases which with rfl | rfl
      · exact familyPeelBound_le_edges c.hn c.hm c.hS' c.hH_arr c.hF'_lt s2 sD
      · have cap := mixed_residual_bound c top.hk0 w.hK hp
        exact (Finset.le_sup (f:=familyPeelBound c (c.F_mixed w.K_star p))
          (mem_Icc.mpr ⟨s2,sD⟩)).trans ((le_max_right ..).trans cap)
    exact fail (triggered_close_of_paid_prefix top noFit w hu hv red s2 (by omega) peel prefixSum pay)
  have large (h) (hh : h∈Icc 2 (t-1)) : ¬cheap h :=
    fun affordable => none ⟨h,mem_filter.mpr ⟨hh,affordable⟩⟩
  refine ⟨large_prefix_paid top noFit w hu hv red maximal fail hp pEq
    (by omega) (by omega) (fun h hh => lt_of_not_ge (large h hh)),?_⟩
  intro h hh
  obtain ⟨h2,ht⟩ := mem_Icc.mp hh
  by_cases trapped : h∈c.T
  · have pay := early_large_trapped top noFit w hu hv red maximal fail hp pEq
      (by omega) trapped (lt_of_not_ge (large h hh))
    omega
  · have pay := untrapped_mixed top noFit w hu hv red fail hp pEq (h:=h) (by omega) (by omega) trapped
    simpa only [if_neg (by omega : h≠1),Nat.add_zero] using pay

private theorem ordinary_nonZO_mixed_donor {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (hK : K∈c.Ks) {h : ℕ}
    (hh : h∈Icc 2 c.D) (untrapped : h∉c.T) (nonZO : ¬ IsZOCovered c h) :
    let p := min (K.card/2) (gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    layerW c.F h + (K.card/2-p) ≤ c.Δ + layerW (c.F_mixed K p) h := by
  let W := K.card/2
  let b := bdryDef c.G c.D K
  let p := min W (gap2Q W b 2)
  change layerW c.F h + (W-p) ≤ c.Δ + layerW (c.F_mixed K p) h
  have h2 : 2 ≤ h := (mem_Icc.mp hh).1
  have h1 : 1 ≤ h := by omega
  have paid : layerW c.F h ≤ c.Δ+layerW c.F' h := by
    by_contra! bad
    exact untrapped (mem_trappedLayers_iff.mpr ⟨hh,bad⟩)
  have high : c.Δ < layerW c.F h := by
    by_contra! small
    exact nonZO ⟨0,h-1,by omega,.inl rfl,by omega⟩
  obtain ⟨z,hz,U,V,hu,hv,sum,nu,mv,eq⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS' h1
    (h:=h) (k:=c.k) (show 0 < layerW c.F' h by omega)
  change layerW c.F' h = _ at eq
  have base := Erdos561.tauAB_ge_of_UV_F' c top.hk0 hz hu hv nu mv
  have both : 2 ≤ U ∧ 2 ≤ V := by
    rw [top.hk0] at sum
    by_contra! bad
    have axis : U-1=0 ∨ V-1=0 := by omega
    exact nonZO ⟨U-1,V-1,by omega,axis.elim Or.inl (fun x => Or.inr (Or.inl x)),by omega⟩
  have Wbig := (c.hcomp K hK).hge
  have Kodd := c.hodd K hK
  have ppos : 1 ≤ p := by dsimp [p,W,gap2Q];have := c.hD5;omega
  have pW : p ≤ W := min_le_left ..
  have rest := c.Δ_eq_Δ_rest_add hK
  change c.Δ=c.Δ_rest K+W at rest
  have uv : U+V=h+1 := by have := top.hk0;omega
  rcases (c.mem_S'_iff_S_rest hK z).mp hz with start | ⟨y,hy,rfl⟩
  · have bound := c.hS_rest K z start
    have low := mixed_interior_of_endpoint ppos pW le_rfl start both.1 both.2 uv nu
      (by omega) (.inr (by omega))
    omega
  · have bound := c.hS_rest K y hy
    change y+W<countGe c.n U at nu
    change c.d+c.Δ-(y+W)<countGe c.m V at mv
    have low := mixed_interior_of_endpoint ppos pW le_rfl hy both.1 both.2 uv
      (by omega) (by omega) (.inl (by omega))
    omega
/-- An ordinary untrapped row outside the zero-offset case gains the difference
between the component weight and its degree-two capacity. -/
theorem ordinary_nonZO_donor {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (hK : K∈c.Ks) {h : ℕ}
    (hh : h∈Icc 2 c.D) (untrapped : h∉c.T) (nonZO : ¬ IsZOCovered c h) :
    ∃ a b, a+b=h-1 ∧ layerW c.F h +
      (K.card/2-min (K.card/2) (gap2Q (K.card/2) (bdryDef c.G c.D K) 2)) ≤
        c.Δ + tauAB c.H a b := by
  let W := K.card/2
  let b := bdryDef c.G c.D K
  let p := min W (gap2Q W b 2)
  have both := ordinary_nonZO_mixed_donor top hK hh untrapped nonZO
  change layerW c.F h+(W-p)≤c.Δ+layerW (c.F_mixed K p) h at both
  have small := (c.hcomp K hK).hge
  have odd := c.hodd K hK
  have hp : 1 ≤ p := by dsimp [p,W,gap2Q];have := c.hD5;omega
  obtain ⟨ha,hb,_,arr,_⟩ := mixed_residual_induction c top.hk0 hK hp
  have valid : IsValidFam (c.F_mixed K p) := isValidFam_shiftFam ha hb _ _ _
  have pos : 1 ≤ layerW (c.F_mixed K p) h := by
    by_contra! zero
    exact nonZO ⟨0,h-1,by omega,.inl rfl,by omega⟩
  obtain ⟨a,b,eq,le⟩ := layerW_le_tauAB_of_arrowsFam valid arr (mem_Icc.mp hh).1 pos
  exact ⟨a,b,eq,by change layerW c.F h+(W-p)≤_;omega⟩


/-- An ordinary nonzero-offset row above the trigger gives the credit on either
side of any later peel. The trigger itself can be the pivot when both its counts are small. -/
private theorem triggered_close_of_later_ordinary_row {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t j p : ℕ} (w : TrappedWitness c t)
    (hu : 2≤w.u) (hv : 2≤w.v) (red : gap2Q w.w_star w.b_star w.u<w.x_u)
    (maximal : ∀ L∈c.Ks, L.card≤w.K_star.card) (fail : ¬c.Goal) (t4 : 4≤t)
    (hp : 1≤p) (pEq : p=min w.w_star (gap2Q w.w_star w.b_star 2))
    (tj : t<j) (jD : j≤c.D) (outside : j∉c.T) (nonZO : ¬IsZOCovered c j)
    (pre : ∃ R, (R=c.F' ∨ R=c.F_mixed w.K_star p) ∧
      (∑ h∈Icc 1 (t-1), layerW c.F h) ≤ (t-1)*c.Δ+∑ h∈Icc 1 (t-1), layerW R h)
    (early : ∀ h∈Icc 2 (t-1), layerW c.F h ≤ c.Δ+layerW (c.F_mixed w.K_star p) h) :
    c.Goal := by
  let M := c.F_mixed w.K_star p
  let C := w.w_star-p
  have jrange : j∈Icc 2 c.D := mem_Icc.mpr ⟨by omega,jD⟩
  have pW : p≤w.w_star := pEq ▸ min_le_left ..
  have mixedBound := mixed_residual_bound c top.hk0 w.hK hp
  have peel {s} (hs : s∈Icc 2 c.D) : familyPeelBound c M s≤c.H.edgeSet.ncard :=
    (Finset.le_sup (f:=familyPeelBound c M) hs).trans ((le_max_right ..).trans mixedBound)
  obtain ⟨a,b,ab,raw⟩ := ordinary_nonZO_donor top w.hK jrange outside nonZO
  have hit : layerW c.F j+C≤c.Δ+layerT c.H (j-1) := by
    change layerW c.F j+(w.w_star-min w.w_star (gap2Q w.w_star w.b_star 2)) ≤ _ at raw
    rw [←pEq] at raw
    exact raw.trans (Nat.add_le_add_left (tau_le_its_layer c.H ab) _)
  by_cases strong : p<w.x_u ∨ p<w.y_v
  · have atT := mixed_interior_trapped_surplus top w hp pW pEq.ge hu hv strong
    have jm := ordinary_nonZO_mixed_donor top w.hK jrange outside nonZO
    change layerW c.F j+(w.w_star-min w.w_star (gap2Q w.w_star w.b_star 2)) ≤
      c.Δ+layerW (c.F_mixed w.K_star (min w.w_star (gap2Q w.w_star w.b_star 2))) j at jm
    rw [←pEq] at jm
    have rawFirst := mixed_retains_of_triggered top noFit w hu hv red hp pW pEq.ge fail (h:=1) le_rfl
    have origFirst : layerW c.F 1≤c.Δ+layerW c.F' 1 := c.h1_untrapped
    have first : layerW c.F 1≤c.Δ+layerW M 1+C := by
      rw [if_pos rfl] at rawFirst
      change layerW c.F' 1≤layerW M 1+C at rawFirst
      omega
    apply triggered_close_of_later_mixed_surplus (by omega : 2≤t) tj jD first early atT jm hit
    · intro s hs gap
      obtain ⟨ts,sD⟩ := mem_Icc.mp hs
      exact late_mixed_failure_budget top noFit w maximal hu hv red pEq fail t4 ts
        (mem_Icc.mpr ⟨by omega,sD⟩) gap
    · intro h hh
      obtain ⟨a,b,ab,cover⟩ := trig_all_hasTauBound c noFit hh
      exact cover.trans (Nat.add_le_add_left (tau_le_its_layer c.H ab) _)
    · have valid : IsValidFam M := isValidFam_shiftFam
        (cappedRemQ_spec c.hn w.w_star w.b_star p hp).1
        (cappedRemQ_spec c.hm w.w_star w.b_star p hp).1 _ _ _
      exact (sum_layerW_Icc_le_targetLFam valid c.D).trans ((le_max_left ..).trans mixedBound)
    · intro s hs lo hi preSum postSum paid
      exact close_paid_pivot (mem_Icc.mp hs).1 (mem_Icc.mp hs).2 (peel hs) preSum postSum paid
  · obtain ⟨R,choice,low⟩ := pre
    have post := paid_suffix_with_donor noFit (by omega : 1≤t) tj jD hit
    have edge : familyPeelBound c R t ≤ c.H.edgeSet.ncard := by
      rcases choice with rfl | rfl
      · exact familyPeelBound_le_edges c.hn c.hm c.hS' c.hH_arr c.hF'_lt (by omega) (by omega)
      · exact peel (mem_Icc.mpr ⟨by omega,by omega⟩)
    have small := weak_trigger_row_budget top w pEq (by omega) (by omega)
    exact close_paid_pivot (by omega) (by omega) edge (low:=0) (by simpa using low)
      post (by simpa only [Nat.add_zero,C] using small)

private lemma local_component_reserve (c : CaseIICtx) {K : Finset (Fin c.N)} (hK : K∈c.Ks) :
    (c.D-bdryDef c.G c.D K)/2 ≤ c.Bonus+max 1 (bdryDef c.G c.D K) := by
  have perm := List.perm_cons_erase hK
  have le := (smallBdryComp_Ks_sum_bounds c.hD5 c.hα3 (c.Ks.erase K)
    (fun L hL => c.hcomp L (List.mem_of_mem_erase hL))).1
  have need := c.hneed_bdry
  have reserve := ((perm.map (fun L => (c.D-bdryDef c.G c.D L)/2)).sum_eq)
  have charge := ((perm.map (fun L => max 1 (bdryDef c.G c.D L))).sum_eq)
  simp only [List.map_cons,List.sum_cons] at reserve charge
  unfold CaseIICtx.Bonus CaseIICtx.E_const
  omega

private lemma trigger_tail_fee {W b B u v t D e : ℕ} (W3 : 3≤W) (t4 : 4≤t) (tD : t≤D)
    (dW : D≤2*W) (hb : b ≤ B) (hbD : 3*b < D) (hB : 1≤B) (B2 : b≠0 → 2≤B) (D5 : 5≤D) (not33 : ¬(u=3 ∧ v=3))
    (reserve : (D-b)/2 ≤ B+max 1 b) (even : (D-b)%2=0)
    (hu : 2≤u) (hv : 2≤v) (sum : u+v=t+1)
    (small : e=0 ∨ 1≤e ∧ 2*e+1≤b) :
    e+Nat.log 2 (t-1)+1+(if 3≤t-1 ∧ (u-1=1 ∨ v-1=1) then 0 else 1) + gap2Q W b u ≤
      W+(b+4)/6+B := by
  have q := gap2Q_mul_le W b u
  have q3 : 3 * gap2Q W b u ≤ 2*W+1+b := (Nat.mul_le_mul_right _ (by omega : 3 ≤ u+1)).trans q
  have q4 (uu : 3≤u) : 4 * gap2Q W b u ≤ 2*W+1+b := (Nat.mul_le_mul_right _ (by omega : 4 ≤ u+1)).trans q
  have logbound (k : ℕ) (limit : t-1 < 2^k) : Nat.log 2 (t-1) < k :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr limit
  have linear := nat_log2_add2_lin (M:=t-1) (w:=W+1) (by omega) (by omega)
  have positive : b = 0 ∧ (D-b)/2 ≤ B+1 ∨ 1≤b ∧ 2≤B ∧ (D-b)/2 ≤ B+b := by
    by_cases zero : b=0
    · left;exact ⟨zero,by simpa [zero] using reserve⟩
    · exact Or.inr ⟨by omega,B2 zero,by simpa [max_eq_right (by omega : 1 ≤ b)] using reserve⟩
  clear reserve B2
  split_ifs with cases
  · by_cases tiny : t≤8
    · have := logbound 3 (by norm_num; omega)
      by_cases t5 : t≤4
      · have := logbound 2 (by norm_num;omega)
        omega
      · omega
    by_cases half : t≤16
    · have := logbound 4 (by norm_num;omega)
      by_cases modest : W≤13
      · interval_cases W <;> try omega
        all_goals
          have smallB : b ≤ 8 := by omega
          interval_cases b <;> omega
      · omega
    by_cases large : t≤32
    · have := logbound 5 (by norm_num;omega)
      omega
    · omega
  · have high := q4 (by omega)
    by_cases tiny : t≤8
    · have := logbound 3 (by norm_num; omega)
      by_cases modest : W≤9
      · interval_cases W <;> omega
      · omega
    by_cases half : t≤16
    · have := logbound 4 (by norm_num;omega)
      by_cases modest : W≤13
      · interval_cases W <;> try omega
        all_goals
          have smallB : b ≤ 8 := by omega
          interval_cases b <;> omega
      · omega
    by_cases large : t≤32
    · have := logbound 5 (by norm_num;omega)
      omega
    · omega

private lemma trigger_five_fee {W b B u v i j x y : ℕ} (W3 : 3≤W) (hb : b≤B) (B1 : 1≤B)
    (hu : 2≤u) (hv : 2≤v) (splt : u+v=5) (hi : 2 ≤ i) (hj : 2 ≤ j) (ij : i+j=6)
    (xmax : x≤gap2Q W b i) (ymax : y≤gap2Q W b j) (e : 1≤x+y-1-W) :
    x+y-1-W+2+gap2Q W b u ≤ W+(b+4)/6+B := by
  have q3 : 3*gap2Q W b u ≤ 2*W+1+b := (Nat.mul_le_mul_right _ (by omega : 3 ≤ u+1)).trans (Nat.mul_div_le ..)
  have shapes : (i=2 ∧ j=4) ∨ (i=3 ∧ j=3) ∨ (i=4 ∧ j=2) := by omega
  rcases shapes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [gap2Q] at xmax ymax <;> omega

/-- When a smaller arrowed family pays the prefix below the trigger and every later
untrapped height is zero-offset covered, the peel inequalities pay for the tail. -/
theorem triggered_close_of_covered_untrapped_tail {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t : ℕ} (w : TrappedWitness c t) (t4 : 4 ≤ t)
    (notZO : ¬ IsZOCovered c t) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    {n m : List ℕ} {d k : ℕ} {S : Finset ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ z∈S, z≤d) (hk : k ≤ c.k) (arr : ArrowsFam c.H (shiftFam n m d S k))
    (smaller : targetLFam (shiftFam n m d S k) < c.L_bound)
    (lowSum : (∑ h ∈ Icc 1 (t-1), layerW c.F h) ≤ (t-1)*c.Δ + ∑ h ∈ Icc 1 (t-1), layerW (shiftFam n m d S k) h)
    (above : ∀ h ∈ c.T, t<h → IsZOCovered c h ∨ Nonempty (NoTrigSummary c w.K_star h))
    (clearTail : ∀ h ∈ Icc (t+1) c.D, h ∉ c.T → IsZOCovered c h) : c.Goal := by
  let M := t-1
  let W := w.w_star
  let b := w.b_star
  let B := c.Bonus
  let slack := Nat.log 2 M + 1 + if 3≤M ∧ (w.u-1=1 ∨ w.v-1=1) then 0 else 1
  have tD := w.hh_bounds.2
  have tEq : M+1=t := by dsimp [M];omega
  have ht : 2 ≤ M := by omega
  have degrees := w.huv
  have sum : w.u-1+(w.v-1)=M := by omega
  have W3 : 3 ≤ W := (c.hK_bounds w.hK).2.2.1
  have bB : b ≤ B := top.hbdry_bonus _ w.hK
  have bD : 3*b < c.D := (smallBdryComp_bounds c.hD5 c.hα3 (c.hcomp _ w.hK)).1
  have dW : c.D ≤ 2*W := by
    have card := (c.hcomp _ w.hK).hge
    have eq := w.hK_card
    change c.D ≤ 2*w.w_star
    omega
  have Bpos : 1≤B := c.hBonus_pos
  have parity : (c.D-b)%2=0 := (c.hcomp _ w.hK).hb_par
  have reserve : (c.D-b)/2≤B+max 1 b := local_component_reserve c w.hK
  have B2 : b≠0 → 2≤B := fun pos => bonus_ge2_of_bdry_pos c top w.hK (by change 1≤b;omega)
  have gain := red_trigger_defect_surplus top w hu hv red
  change layerW c.F t + (W+(b+4)/6-gap2Q W b w.u) ≤ c.Δ+tauAB c.H (w.u-1) (w.v-1) at gain
  have not33 : ¬(w.u=3 ∧ w.v=3) := by
    rintro ⟨ur,vr⟩
    apply notZO
    refine ⟨w.u-1,w.v-1,by omega,Or.inr (Or.inr ?_),by omega⟩
    rw [ur,vr];decide
  have baseFee (e : ℕ) (shape : e=0 ∨ 1≤e ∧ 2*e+1≤b) : e+slack+gap2Q W b w.u ≤ W+(b+4)/6+B := by
    simpa only [slack,M,Nat.add_assoc] using trigger_tail_fee W3 t4 tD dW bB bD Bpos B2 c.hD5 not33 reserve parity hu hv degrees shape
  let bad := (Icc (t+1) c.D).filter (fun h => ¬IsZOCovered c h)
  by_cases nonempty : bad.Nonempty
  · let s := bad.min' nonempty
    have mem : s ∈ bad := min'_mem bad nonempty
    obtain ⟨inS,ns⟩ := mem_filter.mp mem
    obtain ⟨ts,sD⟩ := mem_Icc.mp inS
    have yes : s ∈ c.T := by by_contra h;exact ns (clearTail s inS h)
    obtain ⟨z⟩ := (above s yes (by omega)).resolve_left ns
    have zo (h) (hh : h∈Icc (M+2) (s-1)) : IsZOCovered c h := by
      by_contra neg
      obtain ⟨hh0,hh1⟩ := mem_Icc.mp hh
      have := min'_le bad h (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,neg⟩)
      change s ≤ h at this
      omega
    have cover (h) (hh : h ∈ Icc (s+1) c.D) :
        ∃ a b, a+b=h-1 ∧ layerW c.F h+0 ≤ c.Δ+tauAB c.H a b := by
      simpa only [add_zero,HasTauBound] using trig_all_hasTauBound c noFit (mem_Icc.mpr
        ⟨by have := (mem_Icc.mp hh).1;omega,(mem_Icc.mp hh).2⟩)
    have fee : layerW c.F s-c.Δ+slack+gap2Q W b w.u ≤ W+(b+4)/6+B := by
      by_cases high : 6 ≤ s
      · have half := (z.hE_halfb high).1
        change layerW c.F s-c.Δ ≤ (b-1)/2 at half
        have pos := z.hE_pos
        exact baseFee _ (Or.inr ⟨pos,by omega⟩)
      · have tEq4 : t=4 := by omega
        have slEq : slack=2 := by
          have heads : w.u=2 ∨ w.v=2 := by omega
          have condition : 3≤M ∧ (w.u-1=1 ∨ w.v-1=1) := by omega
          simp only [slack,if_pos condition,add_zero]
          exact (congrArg (fun n => Nat.log 2 n+1) (by omega : M=3)).trans (by decide)
        have ex := z.hE_eq
        change layerW c.F s-c.Δ=z.x+z.y-1-W at ex
        rw [ex,slEq]
        have pos := z.hE_pos
        exact trigger_five_fee W3 bB Bpos hu hv (by omega) z.hu2 z.hv2 (by have := z.huv;omega)
          z.hx_hi z.hy_hi (by omega)
    apply prefix_topTau_skip c hn hm hS hk arr smaller ht (by omega : M+2≤s) sD (by omega : 1≤w.u-1) (by omega : 1≤w.v-1)
      sum (credit := 0) (by simpa only [add_zero] using lowSum) zo (fun _=>0) cover
    simp only [sum_const_zero,add_zero,tEq]
    change layerW c.F t+layerW c.F s+slack ≤ 2*c.Δ+tauAB c.H (w.u-1) (w.v-1)+B
    omega
  · have zo (h) (hh : h∈Icc (M+2) c.D) : IsZOCovered c h := by
      by_contra neg
      exact nonempty ⟨h,mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1;omega,(mem_Icc.mp hh).2⟩,neg⟩⟩
    apply prefix_topTau_zero c hn hm hS hk arr smaller ht (by omega : M+1≤c.D) (by omega : 1≤w.u-1) (by omega : 1≤w.v-1)
      sum (credit := 0) (by simpa only [add_zero] using lowSum) zo
    simp only [tEq,add_zero]
    have fee := baseFee 0 (Or.inl rfl)
    change layerW c.F t+slack ≤ c.Δ+tauAB c.H (w.u-1) (w.v-1)+B
    omega

/-- At height four and above, the ordinary or capped family pays the prefix.
A later uncovered ordinary row provides a second surplus; otherwise the
zero-offset peel and the bounded trapped summaries pay the tail. -/
theorem triggered_close_of_height_ge_four {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬HasFitBdry c)
    {t : ℕ} (w : TrappedWitness c t) (t4 : 4≤t) (maximal : ∀ L∈c.Ks, L.card≤w.K_star.card)
    (nz : ¬IsZOCovered c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u<w.x_u)
    (above : ∀ h∈c.T, t<h → IsZOCovered c h ∨ Nonempty (NoTrigSummary c w.K_star h)) : c.Goal := by
  by_contra fail
  apply fail
  let p := min w.w_star (gap2Q w.w_star w.b_star 2)
  have hp : 1 ≤ p := by
    have w3 : 3≤w.w_star := (c.hK_bounds w.hK).2.2.1
    dsimp [p,gap2Q]
    omega
  obtain ⟨pre,early⟩ := triggered_prefix_or_close top noFit w hu hv red maximal fail hp rfl
  by_cases future : ∃ j∈Icc (t+1) c.D, j∉c.T ∧ ¬ IsZOCovered c j
  · obtain ⟨j,hj,outside,nonZO⟩ := future
    obtain ⟨tj,jD⟩ := mem_Icc.mp hj
    exact triggered_close_of_later_ordinary_row top noFit w hu hv red maximal fail t4 hp rfl
      tj jD outside nonZO pre early
  have clear (h) (mem : h∈Icc (t+1) c.D) (outside : h∉c.T) : IsZOCovered c h :=
    by_contra fun nonZO => future ⟨h,mem,outside,nonZO⟩
  obtain ⟨R,which,low⟩ := pre
  rcases which with rfl|rfl
  · exact triggered_close_of_covered_untrapped_tail top noFit w t4 nz hu hv red
      c.hn c.hm c.hS' le_rfl c.hH_arr c.hF'_lt low above clear
  · obtain ⟨va,vb,bound,arr,lt⟩ := mixed_residual_induction c top.hk0 w.hK hp
    exact triggered_close_of_covered_untrapped_tail top noFit w t4 nz hu hv red
      va vb bound (Nat.zero_le _) arr lt low above clear

/-- The top width is at most one and the extraction contains a component with boundary zero. -/
def CaseIICtx.ThinTopWithZeroBoundary (c : CaseIICtx) : Prop :=
  c.need ≤ 1 ∧ ∃ K ∈ c.Ks, bdryDef c.G c.D K = 0

/-- A single live offset can be absorbed into the original forests before the mixed cut. -/
def CaseIICtx.HasSingleSourceMixedCut (c : CaseIICtx) : Prop :=
  c.ThinTopWithZeroBoundary ∧ (c.S.filter (fun x => x < c.n.length ∧ c.d - x < c.m.length)).card = 1

/-- The degree-three trigger uses the stage-one proof. At every larger height a
single mixed family and the complementary tail bounds close either orientation. -/
theorem caseII_triggered_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx)
    (hnotC1 : ¬ ∀ h ∈ Finset.Icc (ctx.T.min' ctx.hT_ne) ctx.D, IsZOCovered ctx h)
    (hexTrig : ∃ h ∈ ctx.T, ¬ IsZOCovered ctx h ∧ ∀ w : TrappedWitness ctx h, ¬ IsNoTrigBounded w) :
    ctx.Goal := by
  have oriented (c : CaseIICtx) : RedKmaxRemainder c := by
    intro params noFit K hK maximal t _ notZ later w hKw hu hv red hnt _ r hrlo hrD hne gap low bad _
    subst K
    by_cases tall : 4 ≤ t
    · exact triggered_close_of_height_ge_four params noFit w tall maximal notZ hu hv red (fun h hh high =>
        (later h hh high).imp_right (fun ⟨v,same,bounded⟩ => ⟨NoTrigSummary.of_witness params v same bounded⟩))
    have height : t=3 := by have := w.huv; omega
    subst t
    exact caseII_triggered_stage1_close c params noFit hK maximal later w rfl hu hv red hnt
      (triggered_k0_Fred_bounds c params.hk0 hK w rfl hu hv red).2.2 hrlo hrD hne gap low bad
  exact triggered_reduce_to_red_Kmax_or_swap ctx htop hnoFB hnotC1 hexTrig (oriented ctx) (oriented ctx.swap)

set_option linter.unusedVariables false in
/-- The orientation form of the Triggered closure. -/
theorem caseII_triggered_close_of_orientations (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx)
    (hnotC1 : ¬ ∀ h ∈ Finset.Icc (ctx.T.min' ctx.hT_ne) ctx.D, IsZOCovered ctx h)
    (hexTrig : ∃ h ∈ ctx.T, ¬ IsZOCovered ctx h ∧ ∀ w : TrappedWitness ctx h, ¬ IsNoTrigBounded w)
    (original : EarlyRedCaseAt ctx) (other : EarlyRedCaseAt ctx.swap) : ctx.Goal := by
  exact caseII_triggered_close ctx htop hnoFB hnotC1 hexTrig

end Erdos561
