module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenMixedWindowThree

public section

open Finset

namespace Erdos561

private lemma count_two_three (l : List ℕ) :
    countGe l 2+countGe l 3 ≤ excessSum l := by
  have weigh (h : ℕ) : countGe l h = ∑ i : Fin l.length, if h ≤ l[i] then 1 else 0 := by
    rw [countGe_eq_card_fin,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_one]
  rw [weigh,weigh,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases tall : 3 ≤ l[i]
  · rw [if_pos tall,if_pos ((by decide : 2 ≤ 3).trans tall)]
    omega
  · rw [if_neg tall,Nat.add_zero]
    split <;> omega

private lemma low_untriggered {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (dom : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    {V : ℕ} (hV : 3 ≤ V) (low : countGe w.b' V ≤ gap2Q w.w_star w.b_star V) :
    countGe w.a' 2+countGe w.b' V ≤ countGe w.b' 2 := by
  obtain ⟨hj,pack,_,_⟩ := fitBdry_open_anchor_large top w o big
  have th := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans pack
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have cnt := (count_two_three w.a').trans_lt (fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO)
  have pure := fitBdry_open_mixed_anchor_eq w o.hu1
  have trap := (mem_trappedLayers_iff.mp w.hhT).2
  have pos : 1 ≤ w.a'.length+countGe w.b' j := (isValidSeq_length_pos w.ha').trans (Nat.le_add_right ..)
  have counts : countGe w.a' 2+countGe w.a' 3 ≤ countGe w.b' j := by
    linarith only [cnt,Nat.sub_add_cancel (Nat.le_succ_of_le hs),pure,trap,Nat.sub_add_cancel pos,
      Nat.zero_le (layerW c.F' j)]
  have four := (Nat.mul_le_mul (Nat.succ_le_succ hV) low).trans (gap2Q_mul_le ..)
  have bbound := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at bbound
  have K := (c.hcomp w.K_star w.hK).hge
  linarith only [counts,th,dom,four,bbound,K,w.hK_card,Nat.sub_le c.D 1]

/-- If the second layer exceeds the pure blue bound, the right endpoint or a
triggering blue slice covers the full prefix through any surviving red degree. -/
theorem fitBdry_open_prefix_or_blue_two {c : CaseIICtx} (top : CaseIITopData c) {j M : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (dom : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) (hxM : 1 ≤ countGe w.a' M) :
    (∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h) ∨
      layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1) := by
  by_cases two : layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1)
  · exact Or.inr two
  left
  have hΔ : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  have hpos2 : 1 ≤ layerW c.F 2 := by
    by_contra hn
    have hz := Nat.eq_zero_of_not_pos hn
    apply two
    linarith only [hz,hΔ,Nat.zero_le w.W₁,Nat.zero_le w.W₂,Nat.zero_le c.X.card,Nat.zero_le (w.a'.length+countGe w.b' 2-1)]
  have hs := isValidSeq_length_pos w.ha'
  have ht := o.ht_gt
  have lenB := isValidSeq_length_pos w.hb'
  have lengths : w.a'.length+countGe w.b' 2 < countGe w.a' 2+w.b'.length := by
    obtain ⟨a,b,ha,hb,hab,le⟩ := fitBdry_k0_UV_le w top.hk0 (by decide : 1 ≤ 2) hpos2
    rcases (show a=1 ∧ b=2 ∨ a=2 ∧ b=1 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (two ((countGe_one_eq_length w.ha') ▸ le)).elim
    · rw [countGe_one_eq_length w.hb'] at le
      exact Nat.lt_of_not_ge (fun small => two (le.trans (Nat.add_le_add_left (Nat.sub_le_sub_right small 1) _)))
  obtain ⟨z,hz,ha,hb⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨_,_,_,_,active,_⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w ht
  rw [top.hk0] at active
  intro h hh
  obtain ⟨hlow,hM⟩ := mem_Icc.mp hh
  have xh := hxM.trans (countGe_antitone_nat w.a' hM)
  have right := fitBdry_F_blue_ge_uv w top.hk0 hz ha hb active (h := h) (U := h) (V := 1)
    (j := 1) hlow hlow le_rfl rfl le_rfl xh (by simpa only [if_true,countGe_one_eq_length w.hb'] using ht)
  simp only [if_true,countGe_one_eq_length w.hb'] at right
  have compare (le : layerW c.F h+w.w_star ≤ c.Δ+(countGe w.a' h+w.b'.length-1)) :
      layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h := by
    linarith only [le,right,Nat.sub_add_cancel (Nat.le_of_lt ht),Nat.sub_add_cancel (xh.trans (Nat.le_add_right (countGe w.a' h) w.b'.length)),
      Nat.sub_add_cancel (xh.trans (Nat.le_add_right (countGe w.a' h) (w.b'.length-w.w_star)))]
  by_cases hp : 1 ≤ layerW c.F h
  swap
  · rw [Nat.eq_zero_of_not_pos hp]
    exact Nat.zero_le _
  obtain ⟨U,V,hU,hV,huv,le⟩ := fitBdry_k0_UV_le w top.hk0 hlow hp
  by_cases one : V=1
  · subst V
    have u := Nat.add_right_cancel huv
    subst U
    exact compare ((countGe_one_eq_length w.hb') ▸ le)
  have v2 : 2 ≤ V := lt_of_le_of_ne hV (Ne.symm one)
  by_cases trigger : gap2Q w.w_star w.b_star V < countGe w.b' V
  · have xU := xh.trans (countGe_antitone_nat w.a' (show U ≤ h by omega))
    have qw : gap2Q w.w_star w.b_star V ≤ w.w_star := by
      have q := gap2Q_mul_le w.w_star w.b_star V
      have three := Nat.mul_le_mul_right (gap2Q w.w_star w.b_star V) (Nat.succ_le_succ v2)
      linarith only [q,three,fitBdry_bstar_lt_wstar top w]
    exact fitBdry_blue_lower_slice_surplus top w ht hlow hU hV huv le_rfl v2 xU trigger le
      (show 0+countGe w.b' V+gap2Q w.w_star w.b_star V ≤ _ by linarith only [qw])
  · have v3 : 3 ≤ V := lt_of_le_of_ne v2 (fun eq => trigger (eq ▸ hit))
    have small := low_untriggered top w o big dom v3 (le_of_not_gt trigger)
    have xu : countGe w.a' U ≤ w.a'.length := List.length_filter_le ..
    have bound : countGe w.a' U+countGe w.b' V ≤ countGe w.a' h+w.b'.length := by
      linarith only [small,lengths,xu,xh]
    exact compare (le.trans (Nat.add_le_add_left (Nat.sub_le_sub_right bound 1) _))

end Erdos561
