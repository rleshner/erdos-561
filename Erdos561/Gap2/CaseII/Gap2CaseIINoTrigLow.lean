module

public import Erdos561.Gap2.CaseII.Gap2CaseIINoTrigB2
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiCore

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma three_no_fail {W b E B G : ℕ}
    (bound : 3*E+1 ≤ W+2*b) (bB : b≤B)
    (Bpos : 1≤B) (cash : B≤E) :
    ¬ PairFail22 W b (b/2) E G (E+1-B) := by
  intro fail
  rcases fail with first | ⟨_,second⟩ | ⟨_,third⟩ | ⟨_,fourth⟩ <;> omega

theorem noTrig_three_close {c : CaseIICtx} (top : CaseIITopData c)
    (w : TrappedWitness c 3) (nt : IsNoTrigBounded w)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h) : c.Goal := by
  have hu : w.u=2 := by have := w.huv; have := nt.1; have := nt.2.1; omega
  have hv : w.v=2 := by have := w.huv; have := nt.1; have := nt.2.1; omega
  let E := layerW c.F 3-c.Δ
  have ⟨ew,pw⟩ := w.hWh_sub_Δ
  change E=w.x_u+w.y_v-1-w.w_star at ew
  have pos : 0 < E := by dsimp only [E]; omega
  have base := noTrig_layerW_le_add_tauAB c w.hhT w nt.1 nt.2.1
  rw [hu,hv] at base
  change layerW c.F 3 ≤ c.Δ+tauAB c.H 1 1 at base
  have full : layerW c.F 3+(E+1-c.Bonus) ≤ c.Δ+tauAB c.H 1 1 := by
    by_cases cheap : E<c.Bonus
    · simpa only [Nat.sub_eq_zero_of_le cheap,add_zero] using base
    obtain ⟨r,b,_,_,red,blue,_,_⟩ := witness_multi_smart_full top w nt.1 nt.2.1
    rw [hu,hv] at red blue
    simp only [noTrigBCap,ite_true] at red blue
    have cap : w.b_star/2 ≤ 2*w.w_star+1 := by
      have le := c.hK_bounds w.hK
      change _ ≤ 2*(w.K_star.card/2)+1
      change bdryDef c.G c.D w.K_star/2 ≤ _
      omega
    have posX : 1≤w.x_u := by have lo : c.X.card+2≤w.x_u := w.hxu_lo; omega
    have posY : 1≤w.y_v := by have lo : 2≤w.y_v := w.hyv_lo; omega
    rcases smart_pair22_or_fail (b:=w.b_star) (bh:=w.b_star/2) (G_R:=r) (G_B:=b)
        (tgt:=E+1-c.Bonus) cap posX posY (by omega) with ⟨t,h1,h2,h3,h4⟩ | ⟨t,h1,h2,h3,h4⟩ | fail
    · exact (Nat.add_le_add_left h4 _).trans (red t h1 h2 h3)
    · exact (Nat.add_le_add_left h4 _).trans (blue t h1 h2 h3)
    · rw [← ew] at fail
      have hx : w.x_u ≤ (2*w.w_star+1+w.b_star)/3 := by simpa only [hu] using nt.2.2.1
      have hy : w.y_v ≤ (2*w.w_star+1+w.b_star)/3 := by simpa only [hv] using nt.2.2.2
      have vol : 3*E+1 ≤ w.w_star+2*w.b_star := by omega
      exact False.elim (three_no_fail vol (top.hbdry_bonus _ w.hK) c.hBonus_pos
        (Nat.le_of_not_gt cheap) fail)
  have cov2 := isZOCovered_at_two_of_hasTauBound c (allTau 2 (mem_Icc.mpr ⟨le_rfl,by have := c.hD5; omega⟩))
  by_cases above : ∀ h ∈ Icc 4 c.D, IsZOCovered c h
  · exact trig_close_M1_tau11_zero c cov2 above (by have := c.hBonus_pos; omega)
  obtain ⟨s,range,_,before⟩ := first_not_isZOCovered (by decide) above
  obtain ⟨hs,hd⟩ := mem_Icc.mp range
  refine trig_close_M1_tau11_skip c hs hd cov2 before (fun _ => 0)
    ?_ ?_
  · intro h hh
    have ran : h ∈ Icc 2 c.D := mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩
    simpa only [add_zero,HasTauBound] using allTau h ran
  have anti : layerW c.F s ≤ layerW c.F 3 := layerW_shiftFam_antitone c.hn c.hm c.hS (by decide) (by omega)
  simp only [sum_const_zero,add_zero]
  dsimp only [E] at full
  omega

private lemma low_bounded_excess {Z b B E x y u v s : ℕ}
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hs : 4 ≤ s)
    (sum : u+v=s+1) (econ : E+Z+1=x+y)
    (hx : x ≤ (2*Z+1+b)/(u+1)) (hy : y ≤ (2*Z+1+b)/(v+1))
    (hb : b ≤ B) : 12*E+5 ≤ 2*Z+7*B := by
  have aux {i t : ℕ} (h₁ : 2 ≤ i) (h₂ : 3 ≤ t) {p q : ℕ}
      (hp : p ≤ (2*Z+1+b)/(i+1)) (hq : q ≤ (2*Z+1+b)/(t+1))
      (add : E+Z+1=p+q) : 12*E+5 ≤ 2*Z+7*B := by
    have hp' := hp.trans (Nat.div_le_div_left (by omega : 3 ≤ i+1) (by decide))
    have hq' := hq.trans (Nat.div_le_div_left (by omega : 4 ≤ t+1) (by decide))
    omega
  rcases le_total u v with h | h
  · exact aux hu (by omega) hx hy econ
  · exact aux hv (by omega) hy hx (by omega)

/-- A trigger at the minimum trapped height pays for a later bounded witness at heights four or five. -/
theorem noTrig_low_trapped_after_trigger {c : CaseIICtx} (top : CaseIITopData c)
    (hall : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∃ z : TrappedWitness c h, IsNoTrigBounded z)
    {m s : ℕ} (w : TrappedWitness c m) (z : TrappedWitness c s) (nt : IsNoTrigBounded z)
    (size : z.w_star ≤ w.w_star) (ms : m < s) (s5 : s ≤ 5)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ + layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h)
    (cost : c.Δ + c.Bonus < layerW c.F s) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (hit : gap2Q w.w_star w.b_star w.u < w.x_u ∨ gap2Q w.w_star w.b_star w.v < w.y_v) :
    c.Goal := by
  have hm : 3 ≤ m := by have := w.huv; omega
  have bonus := c.hBonus_pos
  have bw : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have bz : z.b_star ≤ c.Bonus := top.hbdry_bonus _ z.hK
  let E := layerW c.F s - c.Δ
  have eb : c.Bonus < E := by dsimp [E]; omega
  have identity : E+z.w_star+1 = z.x_u+z.y_v := by
    have h := z.hWh_sub_Δ; dsimp [E]; omega
  have vol := low_bounded_excess nt.1 nt.2.1 (by omega) z.huv identity nt.2.2.1 nt.2.2.2 bz
  have vol' : 12*E+5 ≤ 2*z.w_star+7*z.b_star :=
    low_bounded_excess nt.1 nt.2.1 (by omega) z.huv identity nt.2.2.1 nt.2.2.2 le_rfl
  have smallB (one : c.Bonus = 1) : w.b_star=0 ∧ z.b_star=0 := by
    constructor <;> by_contra! pos
    · have h := bonus_ge2_of_bdry_pos c top w.hK (by change 1 ≤ w.b_star; omega); omega
    · have h := bonus_ge2_of_bdry_pos c top z.hK (by change 1 ≤ z.b_star; omega); omega
  have budget : E+3 ≤ w.w_star - (2*w.w_star+1+w.b_star)/3 + c.Bonus := by
    by_cases one : c.Bonus=1
    · obtain ⟨wb,zb⟩ := smallB one
      omega
    · omega
  obtain ⟨gR,gB,_,_,red,blue,_,_⟩ := witness_multi_smart_full top w hu hv
  let q (i : ℕ) := (2*w.w_star+1+noTrigBCap w.b_star w.u w.v)/(i+1)
  have cap (i : ℕ) : q i ≤ gap2Q w.w_star w.b_star i := by
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap; split <;> omega
  have credit (i : ℕ) (h : 2 ≤ i) : E+3 ≤ w.w_star+gR+gB - q i + c.Bonus := by
    have hd := (cap i).trans (Nat.div_le_div_left (by omega : 3 ≤ i+1) (by decide))
    omega
  have hs : layerW c.F m + (w.w_star+gR+gB - q w.u) ≤ c.Δ + tauAB c.H (w.u-1) (w.v-1) ∨
      layerW c.F m + (w.w_star+gR+gB - q w.v) ≤ c.Δ + tauAB c.H (w.u-1) (w.v-1) := by
    rcases hit with h | h
    · left
      have yp : 2 ≤ w.y_v := w.hyv_lo
      simpa only [q,Nat.sub_zero] using red 0 (Nat.zero_le _) (by omega)
        (by simp only [Nat.sub_zero]; have := (cap w.u).trans_lt h; dsimp [q] at this; omega)
    · right
      have xp : c.X.card+2 ≤ w.x_u := w.hxu_lo
      simpa only [q,Nat.sub_zero] using blue 0 (Nat.zero_le _) (by omega)
        (by simp only [Nat.sub_zero]; have := (cap w.v).trans_lt h; dsimp [q] at this; omega)
  have log : Nat.log 2 (m-1) ≤ 1 := (Nat.log_mono_right (by omega : m-1 ≤ 3)).trans (by decide)
  refine trig_close_topTau_skip_allM_exp c (M := m-1) (s := s)
    (α₀ := w.u-1) (β₀ := w.v-1) (by omega) (by omega) z.hh_bounds.2 (by omega) (by omega)
    (by have := w.huv; omega) low (fun h hh => mid h
      (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)) (fun _ => 0)
    (fun h hh => by
      simpa only [add_zero] using noTrig_any_layer_covered c hall
        (h := h) (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)) ?_
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ m),Finset.sum_const_zero,add_zero]
  have cu := credit w.u hu
  have cv := credit w.v hv
  dsimp only [E] at cu cv
  split <;> omega

end Erdos561
