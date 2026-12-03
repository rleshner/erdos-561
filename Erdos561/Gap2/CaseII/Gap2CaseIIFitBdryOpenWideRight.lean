module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenWidePrefix
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBudgetRedClose

public section

open Finset
open scoped Classical

namespace Erdos561

/-- At a pure obstruction of height at least five, a second blue-assigned
component forces the distinguished boundary below a fifth of its capacity. -/
private lemma blue_other {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hj : 5 ≤ j) {K : Finset (Fin c.N)}
    (hK : K ∈ c.Ks.toFinset.erase w.K_star \ w.Ks₁) : 5*w.b_star ≤ w.w_star := by
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  let B := c.Ks.toFinset.erase w.K_star \ w.Ks₁
  let q := fun L : Finset (Fin c.N) => (L.card+bdryDef c.G c.D L)/(j+1)
  let Q := ∑ L ∈ B,q L
  let k := w.w_star+1-w.a'.length
  have hdom (L : Finset (Fin c.N)) (hL : L ∈ B) : q L ≤ L.card/2 :=
    (Nat.div_le_div_left (by omega : 3 ≤ j+1) (by decide)).trans
      (fitBdry_budget_q_other (List.mem_toFinset.mp (mem_of_mem_erase (mem_sdiff.mp hL).1)))
  have hQ : Q ≤ w.W₂ := Finset.sum_le_sum hdom
  have hR := Finset.sum_le_sum (s := B.erase K) (fun L hL => hdom L (mem_of_mem_erase hL))
  have hqsum := Finset.add_sum_erase B q hK
  have hwsum := Finset.add_sum_erase B (fun L => L.card/2) hK
  change q K+_=Q at hqsum
  change K.card/2+_=w.W₂ at hwsum
  have hG : K.card/2 ≤ w.W₂-Q+q K := by linarith only [hqsum,hwsum,hR,Nat.sub_add_cancel hQ]
  have cut := fitBdry_budget_blue_cutoff top w hsl (le_trans (by decide) hj) o.hnotZO (fitBdry_open_mixed_anchor_eq w o.hu1).le
  change (j+1)*(w.W₂-Q+k+1) ≤ w.w_star+1+k at cut
  have cut6 := (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj)).trans cut
  have q6 := (Nat.mul_le_mul_right (q K) (Nat.succ_le_succ hj)).trans (Nat.mul_div_le (K.card+bdryDef c.G c.D K) (j+1))
  have km := List.mem_toFinset.mp (mem_of_mem_erase (mem_sdiff.mp hK).1)
  have hbc := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hbc
  linarith only [cut6,q6,hG,c.hodd K km,(c.hcomp K km).hge,top.hbdry3 K km,hbc,
    Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),Nat.zero_le k]

private lemma charged_levels {w b q p n k f g A Y : ℕ} (hpositive : 1 ≤ n) (hb : w < 4*b)
    (hq : 3*q ≤ 2*w+1+b) (hp : p+q=w) (bound : 3*b+1 ≤ 2*w)
    (hg : b ≤ 6*g+1) (hkg : g+1 ≤ k)
    (pack : 4*Y+n*k+A ≤ w) (maximal : n*k+A ≤ n*Y)
    (red : n*(f+g)+A ≤ n*k) (excess : n*(2*f)+A ≤ n*k) : f+A ≤ p+1 := by
  have hk : 1 ≤ k := by linarith only [hkg,Nat.zero_le g]
  have hn : n ≤ 23 := by
    by_contra! large
    have ht := Nat.mul_le_mul_right k large
    linarith only [pack,ht,hg,hkg,hb,Nat.zero_le Y,Nat.zero_le A]
  interval_cases n <;> linarith only [pack,maximal,red,excess,hq,hp,bound,hg,hb,Nat.zero_le w,Nat.zero_le f,Nat.zero_le A]

private lemma skip_paid {c : CaseIICtx} {M p : ℕ} (hM : 3 ≤ M) (hD : M+1 ≤ c.D)
    (h3 : IsZOCovered c 3) (hmid : ∀ h ∈ Icc 4 M, IsZOCovered c h)
    (h2 : layerW c.F 2+p ≤ c.Δ+tauAB c.H 0 1)
    (pay : layerW c.F (M+1)+(∑ h ∈ (Icc (M+2) c.D).filter (fun h => ¬IsZOCovered c h),
      (layerW c.F h-(c.Δ+tauAB c.H 0 (h-1)))) ≤ c.Δ+p+1) : c.Goal := by
  classical
  let I := Icc (M+2) c.D
  let L := Icc 2 M
  let T := I.filter (fun h => ¬IsZOCovered c h)
  let cost := fun h => layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))
  let a := fun h => if h=2 then 0 else if hz : IsZOCovered c h then hz.choose else 0
  let b := fun h => if h=2 then 1 else if hz : IsZOCovered c h then hz.choose_spec.choose else h-1
  have offset (h : ℕ) : a h+b h=h-1 ∧ (a h=0 ∨ b h=0 ∨ (Even (a h) ∧ Even (b h))) := by
    by_cases he : h=2
    · subst h; simp only [a,b,if_pos rfl,Nat.zero_add,Nat.reduceSub,true_or,true_and]
    by_cases hz : IsZOCovered c h
    · simp only [a,b,if_neg he,dif_pos hz]; exact ⟨hz.choose_spec.choose_spec.1,hz.choose_spec.choose_spec.2.1⟩
    · simp only [a,b,if_neg he,dif_neg hz,Nat.zero_add,true_or,true_and]
  have low (h : ℕ) (hh : h ∈ L) : layerW c.F h+(if h=2 then p else 0) ≤ c.Δ+tauAB c.H (a h) (b h) := by
    by_cases he : h=2
    · subst h; simp only [a,b,if_pos rfl,if_true]; exact h2
    have hz : IsZOCovered c h := by
      by_cases e : h=3
      · exact e ▸ h3
      exact hmid h (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)
    simpa only [a,b,if_neg he,dif_pos hz,Nat.add_zero] using hz.choose_spec.choose_spec.2.2
  have high (h : ℕ) (hh : h ∈ I) : layerW c.F h ≤ c.Δ+tauAB c.H (a h) (b h)+(if ¬IsZOCovered c h then cost h else 0) := by
    have he : h≠2 := by have := (mem_Icc.mp hh).1; omega
    by_cases hz : IsZOCovered c h
    · rw [if_neg (not_not_intro hz),Nat.add_zero]
      simp only [a,b,if_neg he,dif_pos hz]
      exact hz.choose_spec.choose_spec.2.2
    · rw [if_pos hz]
      simp only [a,b,if_neg he,dif_neg hz,cost]
      omega
  have peel := degree_peel_sum_skip_one (M := 1) (s := M+1) le_rfl (by omega) hD c.hn c.hm c.hS'
    c.hH_arr c.hIH c.hF'_lt a b (fun h _ => offset h) (fun h _ => (offset h).1)
  simp only [Icc_self,sum_singleton,Nat.add_sub_cancel] at peel
  change layerW c.F' 1+(∑ h ∈ L,tauAB c.H (a h) (b h))+(∑ h ∈ I,tauAB c.H (a h) (b h)) ≤ c.H.edgeSet.ncard at peel
  have lo := sum_le_sum low
  have hi := sum_le_sum high
  have mem2 : 2 ∈ L := mem_Icc.mpr ⟨le_rfl,le_trans (by decide) hM⟩
  simp only [sum_add_distrib,sum_ite_eq',if_pos mem2,sum_const,smul_eq_mul] at lo
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←Finset.sum_filter] at hi
  change (∑ h ∈ I,layerW c.F h) ≤ I.card*c.Δ+(∑ h ∈ I,tauAB c.H (a h) (b h))+(∑ h ∈ T,cost h) at hi
  have hc : 1+L.card+1+I.card=c.D := by
    change 1+(Icc 2 M).card+1+(Icc (M+2) c.D).card=c.D
    rw [Nat.card_Icc,Nat.card_Icc]; omega
  have hm := congrArg (fun n => n*c.Δ) hc
  simp only [Nat.add_mul,Nat.one_mul] at hm
  have h1 : layerW c.F 1 ≤ c.Δ+layerW c.F' 1 := c.h1_untrapped
  have ee : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have ne : c.need+c.Bonus=c.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) c.hneed)
  have split := sum_Icc_split_skip (layerW c.F) (M := 1) le_rfl (by omega : 2 ≤ M+1) hD
  simp only [Icc_self,sum_singleton,Nat.add_sub_cancel] at split
  change (∑ h ∈ Icc 1 c.D,layerW c.F h)=layerW c.F 1+(∑ h ∈ L,layerW c.F h)+layerW c.F (M+1)+(∑ h ∈ I,layerW c.F h) at split
  change layerW c.F (M+1)+(∑ h ∈ T,cost h) ≤ _ at pay
  unfold CaseIICtx.Goal
  linarith only [split,peel,lo,hi,pay,hm,h1,ee,ne,c.hBonus_pos]

/-- The blue endpoint at height two pays a first wide violation, including
the pure layers above it, for all distinguished boundaries. -/
theorem fitBdry_open_wide_left_two_close {c : CaseIICtx} (top : CaseIITopData c) {j M U V : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (h3 : IsZOCovered c 3) (hM : 3 ≤ M) (hD : M+1 ≤ c.D)
    (hn : ¬IsZOCovered c (M+1)) (hmid : ∀ h ∈ Icc 4 M, IsZOCovered c h)
    (hU : 3 ≤ U) (hV : 2 ≤ V) (size : w.w_star+2 ≤ countGe w.a' U+countGe w.b' V)
    (dom : layerW c.F (M+1)+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1))
    (bad : c.Δ+(countGe w.b' (M+1)-(w.w_star+1-w.a'.length)) < layerW c.F (M+1))
    (left : layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1)) : c.Goal := by
  classical
  have hx : 1 ≤ countGe w.a' U := by linarith only [size,(countGe_antitone_nat w.b' hV).trans hw]
  obtain closed | ⟨hj,pure⟩ := fitBdry_open_wide_only_tail top w o hno big hit hw h3 hM hD hn hmid hU hV hx dom bad
  · exact closed
  let I := Icc (M+2) c.D
  let T := I.filter (fun h => ¬IsZOCovered c h)
  let d := fun h => layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))
  let k := w.w_star+1-w.a'.length
  let E := excessSum w.a'
  let f := countGe w.a' U
  let A := ∑ h ∈ T,d h
  let n := T.card
  let q := gap2Q w.w_star w.b_star 2
  let p := w.w_star-q
  have hq : 3*q ≤ 2*w.w_star+1+w.b_star := gap2Q_mul_le ..
  have hp : p+q=w.w_star := Nat.sub_add_cancel (by linarith only [hq,fitBdry_bstar_lt_wstar top w])
  have bc := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at bc
  have bw : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [bc,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),(c.hcomp w.K_star w.hK).hge,w.hK_card]
  have raw : layerW c.F (M+1) ≤ c.Δ+f := by
    dsimp only [f]
    linarith only [dom,(countGe_antitone_nat w.b' hV).trans hw,Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' V)))]
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsl)
  have he : E<k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hE : 2*f ≤ E :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ U-1)).trans (mul_countGe_le_excessSum w.ha' (le_trans (by decide) hU))
  have sub : T ⊆ I := filter_subset ..
  have sub4 : T ⊆ Icc 4 c.D := fun h hh => mem_Icc.mpr ⟨le_trans (by omega : 4 ≤ M+2) (mem_Icc.mp (sub hh)).1,(mem_Icc.mp (sub hh)).2⟩
  have hnt (h : ℕ) (hh : h ∈ T) := (mem_filter.mp hh).2
  have eq (h : ℕ) (hh : h ∈ T) : d h+(c.Δ+tauAB c.H 0 (h-1))=layerW c.F h :=
    Nat.sub_add_cancel (le_of_lt (Nat.lt_of_not_ge (fun le => hnt h hh ⟨0,_,Nat.zero_add _,Or.inl rfl,le⟩)))
  have positive (h : ℕ) (hh : h ∈ T) : 1 ≤ d h := by
    have hp : c.Δ+tauAB c.H 0 (h-1) < layerW c.F h := Nat.lt_of_not_ge (fun le => hnt h hh ⟨0,_,Nat.zero_add _,Or.inl rfl,le⟩)
    linarith only [eq h hh,hp]
  have drain (h : ℕ) (hh : h ∈ T) : k+d h+tauAB c.H 0 (h-1) ≤ countGe w.b' h := by
    have hsy := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
    linarith only [eq h hh,pure h (sub hh) (hnt h hh),hsy,hk]
  have bounded (h : ℕ) (hh : h ∈ T) : 2*f+d h ≤ k ∧ d h ≤ f := by
    have ht := fitBdry_U_bound w o.hfitA (le_trans (by decide) (mem_Icc.mp (sub4 hh)).1)
    change countGe w.b' h ≤ 2*k-E+_ at ht
    have he2 : E ≤ 2*k := by linarith only [he,Nat.zero_le k]
    have hm : layerW c.F h ≤ layerW c.F (M+1) := layerW_shiftFam_antitone c.hn c.hm c.hS (by omega) (le_trans (Nat.le_succ _) (mem_Icc.mp (sub hh)).1)
    constructor
    · linarith only [hE,ht,drain h hh,Nat.sub_add_cancel he2]
    · linarith only [eq h hh,hm,raw,Nat.zero_le (tauAB c.H 0 (h-1))]
  have ne : T.Nonempty := ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,w.hh_bounds.2⟩,o.hnotZO⟩⟩
  let r := T.min' ne
  let Y := countGe w.b' r
  have hr := T.min'_mem ne
  have leY (h : ℕ) (hh : h ∈ T) : countGe w.b' h ≤ Y := countGe_antitone_nat _ (T.min'_le h hh)
  have htot := fitBdry_open_budget_sum top w hsl T sub4 ne hnt (fun h hh => pure h (sub hh) (hnt h hh))
  change (r-1)*Y+_ ≤ w.w_star at htot
  have hres := Nat.mul_le_mul_right Y (by have := (mem_Icc.mp (sub hr)).1; omega : 4 ≤ r-1)
  have hsum := sum_le_sum (fun h hh => show k+d h ≤ countGe w.b' h by linarith only [drain h hh,Nat.zero_le (tauAB c.H 0 (h-1))])
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at hsum
  change n*k+A ≤ _ at hsum
  have pack : 4*Y+n*k+A ≤ w.w_star := by linarith only [hres,hsum,htot]
  apply skip_paid hM hD h3 hmid (fitBdry_blue_trig_single_slice_ZO top w le_rfl hit left).1
  change layerW c.F (M+1)+A ≤ c.Δ+p+1
  by_cases small : 4*w.b_star ≤ w.w_star
  · have h4 := sum_le_sum (fun h hh => show 4*d h ≤ countGe w.b' h by
      linarith only [(bounded h hh).1,(bounded h hh).2,drain h hh,Nat.zero_le (tauAB c.H 0 (h-1))])
    rw [←Finset.mul_sum] at h4
    change 4*A ≤ _ at h4
    have hY : f ≤ Y := by linarith only [(bounded r hr).1,drain r hr,positive r hr,Nat.zero_le f,Nat.zero_le (tauAB c.H 0 (r-1))]
    linarith only [hY,h4,htot,hres,raw,hq,hp,small]
  · have hb : 1 ≤ w.b_star := by omega
    have hm : w.b_star ∈ c.Ks.map (bdryDef c.G c.D) := List.mem_map.mpr ⟨_,w.hK,rfl⟩
    have hKs := top.hb_pos_Ks2 (le_trans hb (List.le_sum_of_mem hm))
    have hcard := Finset.card_erase_add_one (List.mem_toFinset.mpr w.hK)
    rw [List.toFinset_card_of_nodup c.hnd] at hcard
    have rest : (c.Ks.toFinset.erase w.K_star).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨K,hK⟩ := rest
    have red : K ∈ w.Ks₁ := by
      by_contra h
      have blue := blue_other top w o (by omega) (mem_sdiff.mpr ⟨hK,h⟩)
      linarith only [blue,Nat.lt_of_not_ge small,Nat.zero_le w.b_star]
    let g := K.card/2-(K.card+bdryDef c.G c.D K)/3
    have hg : w.b_star ≤ 6*g+1 := fitBdry_budget_red_gain w red
    have fx : f ≤ countGe w.a' 2 := countGe_antitone_nat _ (le_trans (by decide) hU)
    have good (h : ℕ) (hh : h ∈ T) : (f+g)+d h ≤ k := by
      have ht := fitBdry_budget_red_high w hsl red (hx.trans fx) (le_trans (by decide) (mem_Icc.mp (sub4 hh)).1)
      change countGe w.b' h ≤ 2*k-(countGe w.a' 2+g)+_ at ht
      have hcut : countGe w.a' 2+g ≤ 2*k := by
        by_contra! wrong
        rw [Nat.sub_eq_zero_of_le wrong.le,Nat.zero_add] at ht
        linarith only [ht,drain h hh,positive h hh,Nat.zero_le k]
      linarith only [ht,drain h hh,fx,Nat.sub_add_cancel hcut]
    have sr := sum_le_sum good
    have se := sum_le_sum (fun h hh => (bounded h hh).1)
    have max := sum_le_sum leY
    simp only [sum_add_distrib,sum_const,smul_eq_mul] at sr se max
    have gk : g+1 ≤ k := by linarith only [good r hr,positive r hr,Nat.zero_le f]
    have result := charged_levels (n := n) (A := A) (Y := Y) (Finset.card_pos.mpr ne) (Nat.lt_of_not_ge small)
      hq hp bw hg gk pack (hsum.trans max) (by simpa only [Nat.mul_add] using sr) se
    linarith only [result,raw]

end Erdos561
