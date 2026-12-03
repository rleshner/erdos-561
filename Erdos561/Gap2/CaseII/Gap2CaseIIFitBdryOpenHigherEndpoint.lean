module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenHigherAnchor
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenBluePrefix
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenFacts
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMultiShift

public section

open Finset

namespace Erdos561

private lemma sub_price (a b : ℕ) : a ≤ a-b+b := by omega

private lemma width_exact {a b z d W : ℕ} (he : W = a+b-(d+z)-1) (hp : 1 ≤ W) :
    W+d+z+1=a+b := by
  rw [Nat.sub_sub] at he
  have hg : d+z+1 ≤ a+b := by
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at he
    linarith only [hp,he]
  linarith only [he,Nat.sub_add_cancel hg]

private lemma relative_counts {c : CaseIICtx} {h₀ : ℕ} (top : CaseIITopData c) (w : TrappedWitness c h₀)
    (o : FitBdryOneFitOverflow w) (U V : ℕ) :
    countGe c.n U + countGe c.m V + w.w_star ≤
      c.d + c.Δ + (countGe w.a' U + countGe w.b' V) := by
  obtain ⟨z,hz,ha,hb,_,_⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w o.ht_gt
  have hr := c.hS_rest w.K_star z hz
  have hx := sub_price (countGe c.n U) z
  have hy := sub_price (countGe c.m V) (c.d+c.Δ_rest w.K_star-z)
  rw [← ha] at hx
  rw [← hb] at hy
  have hD : c.Δ = c.Δ_rest w.K_star+w.w_star := c.Δ_eq_Δ_rest_add w.hK
  linarith only [hx,hy, Nat.sub_add_cancel hr,hD]

private lemma list_hd (l : List ℕ) (hl : 0 < l.length) : l.headD 0 = l[0] := by
  cases l with
  | nil => exact False.elim (Nat.not_lt_zero 0 hl)
  | cons _ _ => rfl

private lemma endpoint_trigger_size {w b : ℕ} {J : ℕ} (hJ : 3 ≤ J) (hb : 3*b+1 ≤ 2*w) :
    12*gap2Q w b J ≤ 8*w+2 := by
  have hm := gap2Q_mul_le w b J
  have h4 := Nat.mul_le_mul_right (gap2Q w b J) (Nat.succ_le_succ hJ)
  linarith only [hm,h4,hb]

private lemma component_b {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c) (r : TrappedWitness c h) :
    3*r.b_star+1 ≤ 2*r.w_star := by
  have hb := top.hbdry3 r.K_star r.hK
  change 3*r.b_star ≤ c.D-1 at hb
  linarith only [hb, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),
    (c.hcomp r.K_star r.hK).hge, r.hK_card]

private lemma endpoint_red_prefix {c : CaseIICtx} (top : CaseIITopData c) {J : ℕ}
    (r : TrappedWitness c J) (hJ : 3 ≤ J) (hu : r.u = J) (hv : r.v = 1)
    (hit : gap2Q r.w_star r.b_star J < r.x_u)
    (actual : ∀ h ∈ Icc 1 J, 1 ≤ layerW c.F h →
      layerW c.F h+c.d+1 = countGe c.n h+countGe c.m 1) :
    1 ≤ exactRemQKCount c.n r.w_star r.b_star c.k 1 ∧
    ∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ+layerW (c.F_red r.K_star) h := by
  obtain ⟨x,hx,k,hk,_,_,_,_,hn,hm⟩ := trappedWitness_to_UV r
  have he : k = 0 := Nat.eq_zero_of_le_zero (top.hk0 ▸ hk)
  subst k
  simp only [top.hk0, Nat.sub_zero, Nat.add_zero, hu, hv] at hn hm
  have hm1 : 2 ≤ r.y_v := r.hyv_lo
  have hnJ : 1 ≤ countGe c.n J := by linarith only [hn,hit,Nat.zero_le x,Nat.zero_le r.W₁,Nat.zero_le (gap2Q r.w_star r.b_star J)]
  have hhd : J ≤ c.n.headD 0 := by
    by_contra hbad
    have hnil : countGe c.n J = 0 := by
      rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hd := list_hd c.n (isValidSeq_length_pos c.hn)
      have hanti := isValidSeq_antitone c.hn
        (show (⟨0, isValidSeq_length_pos c.hn⟩ : Fin c.n.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
      intro hJx
      exact hbad ((hJx.trans hanti).trans_eq hd.symm)
    linarith only [hnJ,hnil]
  have hrem := exactRemQKCount_ge_sub c.n r.w_star r.b_star c.k (v := J) le_rfl hhd
  rw [top.hk0,if_neg (by linarith only [hJ] : ¬ J ≤ 0),Nat.sub_zero] at hrem
  have hmin := min_le_right r.w_star (gap2Q r.w_star r.b_star J)
  have hrpos : x+r.W₁ < exactRemQKCount c.n r.w_star r.b_star c.k J := by
    rw [top.hk0]
    linarith only [hrem,hn,hit,hmin,sub_price (countGe c.n J) (min r.w_star (gap2Q r.w_star r.b_star J))]
  have hxD := c.hS x hx
  have hrest := fitBdry_shift_mem_S_rest r hx
  have hsplit : r.W₁+r.w_star+r.W₂+c.X.card=c.Δ := r.hsumΔ
  have hD : c.Δ=c.Δ_rest r.K_star+r.w_star := c.Δ_eq_Δ_rest_add r.hK
  have hblue : c.d+c.Δ_rest r.K_star-(x+r.W₁) < countGe c.m 1 := by
    linarith only [Nat.sub_add_cancel (c.hS_rest r.K_star _ hrest), Nat.sub_add_cancel hxD,hm,hm1,hD,hsplit]
  refine ⟨le_trans (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hrpos))
    (exactRemQKCount_antitone _ _ _ _ (le_trans (by decide) hJ)), ?_⟩
  intro h hh
  by_cases hp : 1 ≤ layerW c.F h
  · have hu1 := (mem_Icc.mp hh).1
    have hraw := F_red_dominates_UV c r.hK hrest hrpos hblue (h := h) hu1 hu1 le_rfl
      (by rw [top.hk0,Nat.add_zero]) (mem_Icc.mp hh).2 le_rfl
    linarith only [actual h hh hp, hraw, Nat.zero_le
      (r.K_star.card/2 - if h ≤ c.k then r.K_star.card/2 else
        min (r.K_star.card/2) (gap2Q (r.K_star.card/2) (bdryDef c.G c.D r.K_star) (h-c.k)))]
  · rw [Nat.eq_zero_of_not_pos hp]
    exact Nat.zero_le _

/-- When every low layer above two exceeds its blue endpoint, it is attained at
the red endpoint. A common shift in the full residual or a triggered red component
then certifies that entire prefix. -/
theorem fitBdry_open_higher_endpoint_or_of_moderate {c : CaseIICtx} (top : CaseIITopData c) {h₀ J : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2) (hyw : countGe w.b' 2 ≤ w.w_star+1)
    (u : FitBdryHigherUnique w J)
    (fail : ¬ ∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ + layerW (c.F_blue w.K_star) h)
    (none : ∀ h ∈ Icc 3 J, ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    (∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ+layerW c.F' h) ∨
    ∃ K ∈ c.Ks, 1 ≤ exactRemQKCount c.n (K.card/2) (bdryDef c.G c.D K) c.k 1 ∧
      ∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ+layerW (c.F_red K) h := by
  classical
  obtain ⟨hj,hJ0,hit,_,_,_,hxy,_,_⟩ := u
  have hj3 := (mem_Icc.mp hj).1
  have hj2 : 2 ≤ J := le_trans (by decide) hj3
  have hb := component_b top w
  have hxpos : 1 ≤ countGe w.a' 2 := by linarith only [hxy, countGe_antitone_nat w.b' hj2, hyw]
  have hpre := fitBdry_blue_prefix_le top w o.ht_gt (M := J) le_rfl hj2 hit (by linarith only [hyw,hit])
  have hlong := Nat.lt_of_not_ge (fun h => fail (hpre (Or.inr h)))
  have hs1 := isValidSeq_length_pos w.ha'
  obtain ⟨_,hpack,hx0,_⟩ := fitBdry_open_anchor_large top w o hlarge
  have hpos0 : w.w_star+2 ≤ w.a'.length + countGe w.b' h₀ := by
    have hv0 : w.v = h₀ := by linarith only [w.huv,o.hu1]
    have htr := w.hW'_lt
    change layerW c.F' h₀+w.w_star < countGe w.a' w.u+countGe w.b' w.v-1 at htr
    rw [o.hu1,hv0,countGe_one_eq_length w.ha'] at htr
    linarith only [htr,Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h₀))),Nat.zero_le (layerW c.F' h₀)]
  have h5 := (Nat.mul_le_mul_right (countGe w.b' h₀) (show 5 ≤ h₀ by linarith only [hj3,hJ0])).trans hpack
  have hsxy : countGe w.a' 2 + countGe w.b' 2 ≤ w.a'.length+countGe w.b' J := by
    linarith only [hx0,h5,hpos0,hyw,hxy,Nat.zero_le (countGe w.b' h₀)]
  have interior {h U V : ℕ} (hh : h ≤ J) (hU : 1 ≤ U) (hV : 2 ≤ V) (hsum : U+V=h+1) :
      countGe w.a' U + countGe w.b' V ≤ w.a'.length + countGe w.b' h := by
    by_cases hu : U = 1
    · have he : V = h := by linarith only [hsum,hu]
      rw [hu,he,countGe_one_eq_length w.ha']
    · have hu2 : 2 ≤ U := lt_of_le_of_ne hU (Ne.symm hu)
      exact (Nat.add_le_add (countGe_antitone_nat _ hu2) (countGe_antitone_nat _ hV)).trans
        (hsxy.trans (Nat.add_le_add_left (countGe_antitone_nat _ hh) _))
  have bad (h : ℕ) (hh : h ∈ Icc 2 J) :
      ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
    by_cases he : h = 2
    · subst h
      have hw := fitBdry_open_slice_le w top.hk0 (h := 2) (U := 2) (V := 1)
        (by decide) (by decide) le_rfl rfl hxpos (by rw [countGe_one_eq_length w.hb']; exact isValidSeq_length_pos w.hb')
      rw [countGe_one_eq_length w.hb'] at hw
      have hs := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' 2)))
      have ht := Nat.sub_add_cancel (le_trans hxpos (Nat.le_add_right (countGe w.a' 2) w.b'.length))
      intro he
      linarith only [hw,hxy,hit,hlong,hyw,he,hs,ht,Nat.zero_le (countGe w.a' 2)]
    · exact none h (mem_Icc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hh).1 (Ne.symm he),(mem_Icc.mp hh).2⟩)
  have actual (h : ℕ) (hh : h ∈ Icc 1 J) (hp : 1 ≤ layerW c.F h) :
      layerW c.F h+c.d+1 = countGe c.n h+countGe c.m 1 := by
    obtain ⟨_,_,U,V,hu,hv,hs,_,_,hw⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS (mem_Icc.mp hh).1 hp
    rw [top.hk0,Nat.add_zero] at hs
    change layerW c.F h = countGe c.n U + countGe c.m V - c.d - 1 at hw
    have he := width_exact (z := 0) (by simpa only [Nat.add_zero] using hw) hp
    simp only [Nat.add_zero] at he
    by_cases hV : V = 1
    · have hU : U = h := by linarith only [hs,hV]
      simpa only [hV,hU] using he
    · have hv2 := lt_of_le_of_ne hv (Ne.symm hV)
      have hcomp := interior (mem_Icc.mp hh).2 hu hv2 hs
      have hrel := relative_counts top w o U V
      have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
      exact False.elim (bad h (mem_Icc.mpr ⟨by linarith only [hu,hv2,hs],(mem_Icc.mp hh).2⟩)
        (by linarith only [he,hcomp,hrel,hsy]))
  have hbad := Nat.lt_of_not_ge (none J (mem_Icc.mpr ⟨hj3, le_rfl⟩))
  have hsyj := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' J)))
  have hf : c.Δ < layerW c.F J := by linarith only [hsxy,hpos0,h5,hxy,hx0,hbad,hsyj,Nat.zero_le (countGe w.b' h₀)]
  by_cases tt : J ∈ c.T
  · right
    let r := c.witness_of_mem_T tt
    have comp := fitBdry_open_multi_compare_witness w r top.hk0
    have hv : r.v = 1 := by
      by_contra he
      have hv2 := lt_of_le_of_ne r.hv1 (Ne.symm he)
      have comp' := interior le_rfl r.hu1 hv2 r.huv
      linarith only [comp,comp',hbad,hsyj,sub_price (countGe w.a' r.u+countGe w.b' r.v) 1,
        Nat.sub_le (countGe w.a' r.u+countGe w.b' r.v) 1,
        Nat.sub_le_sub_right comp' 1]
    have hu : r.u = J := by linarith only [hv,r.huv]
    have hbound : layerW c.F J ≤ c.Δ+r.x_u := by
      have h := r.hWh
      change layerW c.F J = (r.W₁+r.W₂+c.X.card)+(r.x_u+r.y_v-1) at h
      have hrD : r.W₁+r.w_star+r.W₂+c.X.card=c.Δ := r.hsumΔ
      have hyv : r.y_v ≤ r.w_star := r.hyv_hi.trans (Nat.sub_le ..)
      linarith only [h,hrD,hyv,Nat.sub_le (r.x_u+r.y_v) 1]
    have hmax : r.w_star ≤ w.w_star :=
      Nat.div_le_div_right (o.hK_max r.K_star r.hK)
    have br := component_b top r
    have hqJ := gap2Q_mul_le r.w_star r.b_star J
    have hrhit : gap2Q r.w_star r.b_star J < r.x_u := by
      by_cases e : J = 3
      · have first := fitBdry_blue_prefix_le top w o.ht_gt (M := 2) hj2 hj2 hit
          (by linarith only [hyw,hit]) (Or.inl hxpos)
        have nope : c.Δ + layerW (c.F_blue w.K_star) J < layerW c.F J := by
          apply Nat.lt_of_not_ge
          intro cov
          apply fail
          intro h hh
          by_cases eq : h=J
          · exact eq ▸ cov
          · exact first h (mem_Icc.mpr ⟨(mem_Icc.mp hh).1,by have := (mem_Icc.mp hh).2; omega⟩)
        obtain ⟨x,hx,ha,hb'⟩ := fitBdry_k0_witness_shift w top.hk0
        obtain ⟨_,_,_,_,act,_⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w o.ht_gt
        rw [top.hk0] at act
        have hq' := endpoint_trigger_size hj3 hb
        have qle : gap2Q w.w_star w.b_star J ≤ w.w_star := by linarith only [hq',h5,hx0]
        have hjne : J ≠ 1 := by omega
        have hblue := fitBdry_F_blue_ge_uv w top.hk0 hx ha hb' act (h := J) (U := 1) (V := J)
          (j := J) (le_trans (by decide) hj3) le_rfl (le_trans (by decide) hj3)
          (Nat.add_comm 1 J) le_rfl ((countGe_one_eq_length w.ha') ▸ hs1)
          (by simpa only [if_neg hjne,min_eq_right qle] using Nat.succ_le_of_lt hit)
        simp only [countGe_one_eq_length w.ha',if_neg hjne,min_eq_right qle] at hblue
        have hyq := Nat.sub_add_cancel (Nat.le_of_lt hit)
        have hsub := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length
          (countGe w.b' J-gap2Q w.w_star w.b_star J)))
        linarith only [endpoint_trigger_size hj3 br,hmax,h5,hx0,hpos0,hxy, hblue,nope,hbound,hq',hyq,hsub]
      · have h5j := Nat.mul_le_mul_right (gap2Q r.w_star r.b_star J) (show 5 ≤ J+1 by omega)
        linarith only [br,hmax,hqJ,h5j,h5,hx0,hpos0,hxy,hbad,hsyj,hbound]
    exact ⟨r.K_star,r.hK,endpoint_red_prefix top r hj3 hu hv hrhit actual⟩
  · left
    have hcover : layerW c.F J ≤ c.Δ+layerW c.F' J :=
      Nat.le_of_not_gt (fun h => tt (mem_trappedLayers_iff.mpr ⟨mem_Icc.mpr ⟨hj2,(mem_Icc.mp hj).2⟩,h⟩))
    have hp : 1 ≤ layerW c.F' J := by linarith only [hcover,hf]
    obtain ⟨z,hz,U,V,hu,hv,hs,ha,hb',hw⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS' (le_trans (by decide) hj3) hp
    rw [top.hk0,Nat.add_zero] at hs
    change layerW c.F' J = countGe c.n U+countGe c.m V-(c.d+c.Δ)-1 at hw
    have he := width_exact hw hp
    have hV : V = 1 := by
      by_contra hv1
      have hrel := relative_counts top w o U V
      have hic := interior le_rfl hu (lt_of_le_of_ne hv (Ne.symm hv1)) hs
      linarith only [hrel,hic,hbad,hsyj,he,hcover]
    have hU : U = J := by linarith only [hs,hV]
    rw [hU] at ha
    rw [hV] at hb'
    intro h hh
    by_cases hpos : 1 ≤ layerW c.F h
    · have hlo := (mem_Icc.mp hh).1
      have real := layerW_shiftFam_ge_of_UV (k := c.k) c.hn c.hm c.hS' hz hlo hlo le_rfl (by rw [top.hk0, Nat.add_zero])
        (lt_of_lt_of_le ha (countGe_antitone_nat _ (mem_Icc.mp hh).2)) hb'
      change countGe c.n h+countGe c.m 1-(c.d+c.Δ)-1 ≤ layerW c.F' h at real
      linarith only [actual h hh hpos,real,sub_price (countGe c.n h+countGe c.m 1) (c.d+c.Δ),
        sub_price (countGe c.n h+countGe c.m 1-(c.d+c.Δ)) 1]
    · rw [Nat.eq_zero_of_not_pos hpos]
      exact Nat.zero_le _

end Erdos561
