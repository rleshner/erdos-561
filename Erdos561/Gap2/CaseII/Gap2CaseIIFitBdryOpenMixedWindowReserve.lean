module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowSuccessor
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetTail

public section

open Finset

namespace Erdos561

/-- The single-slice tail can pay either the raw successor width or the degree-peeling
fee at the last trigger. The same zero-offset choices work for both sums. -/
abbrev FitBdryMixedReserve {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) (J : ℕ) : Prop :=
  let I := Icc (J+2) c.D
  let p := w.w_star-gap2Q w.w_star w.b_star 3
  ∃ a b : ℕ → ℕ, (∀ h ∈ I, a h+b h=h-1 ∧ (a h=0 ∨ b h=0 ∨ (Even (a h) ∧ Even (b h)))) ∧
    layerW c.F (J+1)+p ≤ c.Δ+tauAB c.H 1 (J-1) ∧
    (∑ h ∈ I, layerW c.F h)+(if J=3 then 1 else J/2+1) ≤ I.card*c.Δ+(∑ h ∈ I, tauAB c.H (a h) (b h))+p ∧
    (∑ h ∈ I, layerW c.F h)+layerW c.F (J+1) ≤ I.card*c.Δ+(∑ h ∈ I, tauAB c.H (a h) (b h))+p+c.Δ

theorem fitBdry_open_mixed_reserve {c : CaseIICtx} (top : CaseIITopData c) {h₀ J : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hyw : countGe w.b' 2 ≤ w.w_star+1)
    (u : FitBdryHigherUnique w J) : FitBdryMixedReserve w J := by
  classical
  obtain ⟨hJ,hJ0,hit,_,_,_,size,hdom,hrest⟩ := u
  have hJ3 := (mem_Icc.mp hJ).1
  have hJ2 : 2 ≤ J := le_trans (by decide) hJ3
  let p := w.w_star-gap2Q w.w_star w.b_star 3
  let e := excessSum w.a'
  let k := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have he : e < k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hs1 := isValidSeq_length_pos w.ha'
  have hE : countGe w.a' 2 ≤ e := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have hyJ := (countGe_antitone_nat w.b' hJ2).trans hyw
  have hx : 1 ≤ countGe w.a' 2 := by linarith only [size,hyJ]
  have he1 := hx.trans hE
  have hpos := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' J)))
  have hraw : layerW c.F (J+1) ≤ c.Δ+e := by linarith only [hpos,hyJ,hdom,hE]
  have hb := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb
  have hbc : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hb,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),(c.hcomp w.K_star w.hK).hge,w.hK_card]
  have hq3 : 3*gap2Q w.w_star w.b_star 3 ≤ 2*w.w_star := by
    have hq : 12*gap2Q w.w_star w.b_star 3 ≤ 8*w.w_star+2 := by linarith only [hbc,gap2Q_mul_le w.w_star w.b_star 3]
    omega
  have hqw : gap2Q w.w_star w.b_star 3 ≤ w.w_star := by linarith only [hq3,Nat.zero_le w.w_star]
  have hthird : w.w_star ≤ 3*p := by dsimp only [p]; linarith only [hq3,Nat.sub_add_cancel hqw]
  have hτ := caseII_lemma43_q_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := c.X)
    w.hbstar_deg (by decide : 1 ≤ 2) hJ2 hx hit
  change countGe w.a' 2+countGe w.b' J ≤ gap2Q w.w_star w.b_star J+1+tauAB c.H 1 (J-1) at hτ
  have hcredit : layerW c.F (J+1)+p ≤ c.Δ+tauAB c.H 1 (J-1) := by
    dsimp only [p]
    linarith only [hdom,hpos,hτ,gap2Q_anti w.w_star w.b_star hJ3,Nat.sub_add_cancel hqw]
  let I := Icc (J+2) c.D
  let T := I.filter (fun h => ¬IsZOCovered c h)
  let a := fun h => if hz : IsZOCovered c h then hz.choose else 0
  let b := fun h => if hz : IsZOCovered c h then hz.choose_spec.choose else h-1
  let loss := fun h => min (k-e) (layerW c.F h-c.Δ)
  have ip (h : ℕ) (hh : h ∈ I) : h ∈ Icc 4 c.D :=
    mem_Icc.mpr ⟨by linarith only [(mem_Icc.mp hh).1,hJ3],(mem_Icc.mp hh).2⟩
  have pure (h : ℕ) (hh : h ∈ I) (hn : ¬IsZOCovered c h) := hrest h
    (mem_Icc.mpr ⟨le_trans (by decide) (mem_Icc.mp (ip h hh)).1,(mem_Icc.mp hh).2⟩) hn (by linarith only [(mem_Icc.mp hh).1])
  have hbase (h : ℕ) (hz : ¬IsZOCovered c h) : c.Δ < layerW c.F h :=
    Nat.lt_of_not_ge (fun hle => hz ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩)
  have total (h : ℕ) (hh : h ∈ I) : layerW c.F h ≤ c.Δ+tauAB c.H (a h) (b h)+(if ¬IsZOCovered c h then loss h else 0) := by
    by_cases hz : IsZOCovered c h
    · simp only [a,b,dif_pos hz,hz,not_true_eq_false,if_false,Nat.add_zero]
      exact hz.choose_spec.choose_spec.2.2
    simp only [a,b,dif_neg hz,hz,not_false_eq_true,if_true,loss]
    rw [← Nat.add_min_add_left]
    apply le_min
    · have hU := fitBdry_U_bound w o.hfitA (le_trans (by decide) (mem_Icc.mp (ip h hh)).1)
      change countGe w.b' h ≤ 2*k-e+_ at hU
      have he2 : e ≤ 2*k := by linarith only [he,Nat.zero_le k]
      linarith only [pure h hh hz,hk,hU,Nat.sub_add_cancel he.le,Nat.sub_add_cancel he2,
        Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))]
    · linarith only [Nat.sub_add_cancel (hbase h hz).le,Nat.zero_le (tauAB c.H 0 (h-1))]
  have hsum := sum_le_sum total
  simp only [sum_add_distrib,← Finset.sum_filter,sum_const,smul_eq_mul] at hsum
  change (∑ h ∈ I, layerW c.F h) ≤ I.card*c.Δ+(∑ h ∈ I, tauAB c.H (a h) (b h))+(∑ h ∈ T, loss h) at hsum
  have hfee : (if J=3 then 1 else J/2+1) ≤ J+1 := by split <;> omega
  have pay : (∑ h ∈ T,loss h)+e ≤ p ∧ (∑ h ∈ T,loss h)+(J+1) ≤ p := by
    by_cases hne : T.Nonempty
    · have costly (h : ℕ) (hh : h ∈ T) := pure h (mem_filter.mp hh).1 (mem_filter.mp hh).2
      have lower (h : ℕ) (hh : h ∈ T) : e+2*loss h ≤ countGe w.b' h := by
        have hl : loss h ≤ k-e := min_le_left ..
        have hr : loss h ≤ layerW c.F h-c.Δ := min_le_right ..
        linarith only [hl,hr,hk,Nat.sub_add_cancel he.le,Nat.sub_add_cancel (hbase h (mem_filter.mp hh).2).le,
          costly h hh,Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))]
      have upper (h : ℕ) (hh : h ∈ T) : loss h ≤ e := by
        have hh' := (mem_Icc.mp (mem_filter.mp hh).1).1
        have hm : layerW c.F h ≤ layerW c.F (J+1) := layerW_shiftFam_antitone c.hn c.hm c.hS (Nat.succ_pos _) (by omega)
        have hr : loss h ≤ layerW c.F h-c.Δ := min_le_right ..
        linarith only [hr,hraw,hm,Nat.sub_add_cancel (hbase h (mem_filter.mp hh).2).le]
      have sumL := sum_le_sum lower
      simp only [sum_add_distrib,sum_const,smul_eq_mul,←Finset.mul_sum] at sumL
      have sumE := sum_le_sum upper
      simp only [sum_const,smul_eq_mul] at sumE
      let r := T.min' hne
      have hr : r ∈ T := T.min'_mem hne
      have hrJ := (mem_Icc.mp (mem_filter.mp hr).1).1
      have hy : e+2 ≤ countGe w.b' r := by
        linarith only [costly r hr,hk,he,hbase r (mem_filter.mp hr).2,
          Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' r)))]
      have wa := Nat.mul_le_mul (show 3 ≤ r-1 by omega) hy
      have wb := Nat.mul_le_mul (show J+1 ≤ r-1 by omega) (show 3 ≤ countGe w.b' r by linarith only [hy,he1])
      have htot := fitBdry_open_budget_sum top w hs T (fun h hh => ip h (mem_filter.mp hh).1) hne
        (fun _ hh => (mem_filter.mp hh).2) costly
      change (r-1)*countGe w.b' r+_ ≤ _ at htot
      constructor <;> linarith only [htot,wa,wb,sumE,sumL,hthird]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty,Nat.zero_add,Nat.zero_add]
      obtain ⟨h3,hpack,_,_⟩ := fitBdry_open_anchor_large top w o big
      have hv : w.v=h₀ := by linarith only [w.huv,o.hu1]
      have hA : layerW c.F' h₀+w.w_star < countGe w.a' w.u+countGe w.b' w.v-1 := w.hW'_lt
      rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hA
      have hy : e+2 ≤ countGe w.b' h₀ := by
        linarith only [hA,hk,he,Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h₀))),Nat.zero_le (layerW c.F' h₀)]
      have wa := (Nat.mul_le_mul h3 hy).trans hpack
      have wb := (Nat.mul_le_mul hJ0.le (show 3 ≤ countGe w.b' h₀ by linarith only [hy,he1])).trans hpack
      constructor <;> linarith only [wa,wb,hthird]
  refine ⟨a,b,?_,hcredit,?_,?_⟩
  · intro h _
    by_cases hz : IsZOCovered c h
    · simp only [a,b,dif_pos hz]; exact ⟨hz.choose_spec.choose_spec.1,hz.choose_spec.choose_spec.2.1⟩
    · simp only [a,b,dif_neg hz,Nat.zero_add,true_or,true_and]
  · change (∑ h ∈ I,layerW c.F h)+_ ≤ I.card*c.Δ+(∑h ∈ I,tauAB c.H (a h) (b h))+p
    linarith only [hsum,pay.2,hfee]
  · change (∑ h ∈ I,layerW c.F h)+_ ≤ I.card*c.Δ+(∑h ∈ I,tauAB c.H (a h) (b h))+p+c.Δ
    linarith only [hsum,pay.1,hraw]

end Erdos561
