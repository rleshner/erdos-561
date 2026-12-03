module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHigherAnchor
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBluePrefix

public section

open Finset

namespace Erdos561

/-- Strict failure of the pure width bound at a non-covered layer is equivalent
to strict failure after subtracting the component reserve. -/
theorem fitBdry_open_mixed_strict {c : CaseIICtx} {h₀ h : ℕ} (w : TrappedWitness c h₀)
    (o : FitBdryOneFitOverflow w) (hn : ¬ IsZOCovered c h)
    (bad : ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) < layerW c.F h := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hc := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hy := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
  have hW : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun he =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
  by_cases hp : w.w_star+1-w.a'.length ≤ countGe w.b' h
  · linarith only [Nat.lt_of_not_ge bad,hc,hy,Nat.sub_add_cancel hp]
  · simpa only [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hp)),Nat.add_zero] using hW

theorem fitBdry_open_mixed_anchor_eq {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀)
    (hu : w.u=1) : layerW c.F h₀+w.w_star=c.Δ+(w.a'.length+countGe w.b' h₀-1) := by
  have hv : w.v=h₀ := by linarith only [w.huv,hu]
  have hW := w.hWh
  change layerW c.F h₀=w.W₁+w.W₂+c.X.card+(countGe w.a' w.u+countGe w.b' w.v-1) at hW
  rw [hu,hv,countGe_one_eq_length w.ha'] at hW
  have hΔ : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  linarith only [hW,hΔ]

/-- For a height-three anchor, the mixed `(3,2)` slice at four pays for the
skipped anchor. A higher noncovered layer cannot meet its pure width bound. -/
theorem fitBdry_open_mixed_three_close {c : CaseIICtx} (top : CaseIITopData c)
    (w : TrappedWitness c 3) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (cap : 9*countGe w.b' 2 ≤ 8*w.w_star+2) (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (size : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (dom : layerW c.F 4+w.w_star ≤ c.Δ+(countGe w.a' 3+countGe w.b' 2-1)) : c.Goal := by
  classical
  have ⟨_,hpack,_,_⟩ := fitBdry_open_anchor_large top w o big
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have tiny : w.a'.length+excessSum w.a' ≤ w.w_star := by
    linarith only [fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO,Nat.sub_add_cancel (Nat.le_succ_of_le hs)]
  have hE : 2*countGe w.a' 3 ≤ excessSum w.a' := mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 3)
  have hx9 : w.w_star+16 ≤ 9*countGe w.a' 3 := by linarith only [cap,size]
  have hx3 : 1 ≤ countGe w.a' 3 := by linarith only [hx9,Nat.zero_le w.w_star]
  have hx2 := hx3.trans (countGe_antitone_nat w.a' (by decide : 2 ≤ 3))
  have hb := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb
  have hbc : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hb, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),
      (c.hcomp w.K_star w.hK).hge,w.hK_card]
  have hq2 : 9*gap2Q w.w_star w.b_star 2 ≤ 8*w.w_star+2 := by linarith only [hbc,gap2Q_mul_le w.w_star w.b_star 2]
  have hqw : gap2Q w.w_star w.b_star 2 ≤ w.w_star := by linarith only [hq2,hx9,hE,tiny]
  let p := w.w_star-gap2Q w.w_star w.b_star 2
  have hskip : layerW c.F 3 ≤ c.Δ + p := by
    dsimp only [p]
    linarith only [fitBdry_open_mixed_anchor_eq w o.hu1, hpack,tiny,hE,hx9,hq2,Nat.sub_add_cancel hqw,
      Nat.sub_le (w.a'.length+countGe w.b' 3) 1]
  have hτ := caseII_lemma43_q_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := c.X)
    w.hbstar_deg (by decide : 1 ≤ 3) (by decide : 2 ≤ 2) hx3 hit
  change countGe w.a' 3+countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2+1+tauAB c.H 2 1 at hτ
  have hgain : layerW c.F 4+p ≤ c.Δ+tauAB c.H 2 1 := by
    dsimp only [p]
    linarith only [dom,hτ,Nat.sub_add_cancel hqw,Nat.sub_add_cancel (le_trans hx3 (Nat.le_add_right _ (countGe w.b' 2)))]
  have high : ∀ h ∈ Icc 5 c.D, IsZOCovered c h := by
    intro h hh
    by_contra hn
    have h5h := (mem_Icc.mp hh).1
    have h2h : h ∈ Icc 2 c.D := mem_Icc.mpr ⟨le_trans (by decide) h5h,(mem_Icc.mp hh).2⟩
    have pure : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
      by_contra hbad
      obtain ⟨_,_,U,V,hu,hv,huv,hcases,hVlt,_⟩ := fitBdry_open_higher_anchor_slice_of_cap top w o hno cap
        le_rfl hpack h2h hn (fitBdry_open_mixed_strict w o hn hbad)
      rcases hcases with hu | ⟨hu,_,_⟩ <;> linarith only [hu,huv,hVlt,h5h]
    have hY := (fitBdry_open_filtered_mul w.b' h).trans
      (fitBdry_open_budget_pack_three top w hs (le_trans (by decide) h5h) hn pure)
    have hy5 := (Nat.mul_le_mul_right (countGe w.b' h) h5h).trans hY
    have hpos : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun he =>
      hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
    linarith only [pure,hpos,tiny,hE,hx9,hy5,Nat.sub_le (w.a'.length+countGe w.b' h) 1]
  have low := fitBdry_blue_prefix_le top w o.ht_gt (M := 2) le_rfl le_rfl hit (by linarith only [hqw]) (Or.inl hx2)
  obtain ⟨_,_,_,_,active,_⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w o.ht_gt
  let T := Icc 5 c.D
  let a := fun h => if hh : h ∈ T then (high h hh).choose else 2
  let b := fun h => if hh : h ∈ T then (high h hh).choose_spec.choose else 1
  have h4 : 4 ∉ T := by intro hh; have := (mem_Icc.mp hh).1; omega
  have eq4 : tauAB c.H (a 4) (b 4) = tauAB c.H 2 1 := by simp only [a,b,dif_neg h4]
  apply c.close_by_dpAB_remBlue_ctx w.hK active (M := 2) (by decide) (le_trans (by decide) c.hD5) a b
  · intro h hh
    by_cases he : h=4
    · subst h; simp only [a,b,dif_neg h4]
    · have hm : h ∈ T := mem_Icc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hh).1 (Ne.symm he),(mem_Icc.mp hh).2⟩
      simp only [a,b,dif_pos hm]; exact (high h hm).choose_spec.choose_spec.1
  have sumHi := sum_le_sum (fun h (hh : h ∈ T) => show layerW c.F h ≤ c.Δ+tauAB c.H (a h) (b h) from by
    simp only [a,b,dif_pos hh]; exact (high h hh).choose_spec.choose_spec.2.2)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at sumHi
  have sumLo := sum_le_sum low
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc,Nat.reduceAdd,Nat.reduceSub] at sumLo
  have split (f : ℕ → ℕ) : (∑ h ∈ Icc 4 c.D, f h) = f 4+∑ h ∈ T, f h := by
    have hset : Icc 4 c.D = insert 4 T := by
      ext h; change h ∈ Icc 4 c.D ↔ h ∈ insert 4 (Icc 5 c.D)
      simp only [mem_Icc,mem_insert]; have := c.hD5; omega
    rw [hset,Finset.sum_insert h4]
  have hc : 4+T.card=c.D := by change 4+(Icc 5 c.D).card = _; rw [Nat.card_Icc]; have := c.hD5; omega
  have hmul := congrArg (fun n => n*c.Δ) hc
  simp only [Nat.add_mul] at hmul
  rw [sum_Icc_split_M_M1 _ (by decide : 1 ≤ 2) (le_trans (by decide) c.hD5),split,split,eq4]
  have hneed := (Nat.le_add_right ..).trans c.hneed
  linarith only [sumLo,sumHi,hskip,hgain,hmul,hneed]

end Erdos561
