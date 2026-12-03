module

public import Erdos561.Gap3.Arith.Gap3Leaf2Sub3RegimeBounds

@[expose] public section

set_option linter.unusedVariables false

namespace Erdos561

/-- Subgoal 3a, Case 1+A, `3 ∈ C_T`. -/
theorem sub3a_case1A_arith_inCT
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC EA UA Sca : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC + g ≤ U + e)
    (hHCLOSE_nu : sp + t + EC + g ≤ U + nu + 1)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hTA : (EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨
           (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1))
    (hreg : Sub3TrappedRegimeBounds w r sp t g U nu_out b2 EC) :
    sp + 2 * t + c2 + EC + EA ≤ w + r + 2 * U + e + slack + 2 := by
  rcases hatop with ⟨hA1, hA2, hA3⟩ | ⟨hA1, hA2, hA3⟩ <;>
  rcases hTA with ⟨rfl, rfl, hT1⟩ | ⟨hT0, hT1⟩ <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ <;>
  linarith

/-- Subgoal 3a, Case 1+A, `3 ∉ C_T` and `3 ∈ T_A`. -/
theorem sub3a_case1A_arith_notCT_inTA
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC EA UA cb3 eb3 Sca : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hTA_pos : 1 ≤ EA) (hTA_sum : EA + UA + Dm2 + w + r ≤ t + Sca)
    (hU_UA : U ≤ UA) (h3_TA : w + r + U + 2 ≤ c3 + t)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 (w - g - 1)) :
    sp + 2 * t + c2 + EC + EA ≤ w + r + 2 * U + e + slack + 2 := by
  rcases hatop with ⟨hA1, hA2, hA3⟩ | ⟨hA1, hA2, hA3⟩ <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩ <;>
  linarith

/-- Subgoal 3a, Case 1+A, `3 ∉ C_T`, `3 ∉ T_A`, `a_top` `full`, `T_A = ∅`. -/
theorem sub3a_case1A_arith_notCT_notTA_full_empty
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC cb3 eb3 Sca W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3)
    (hA1 : c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2)
    (hA2 : nu + t ≤ r + U + e + 1) (hA3 : c3 + Sca ≤ 2 * w + 1)
    (hT1 : c3 + Dm2 ≤ Sca + 1)
    (hW3 : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 (w - g - 1)) :
    sp + 2 * t + c2 + W3 + EC ≤ 2 * w + 2 * r + 3 * U + e + slack + 2 := by
  have hwg : (w - g - 1) + g + 1 = w := by omega
  rcases hW3 with h3a | h3b | h3c <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩ <;>
  linarith

/-- Subgoal 3a, Case 1+A, `3 ∉ C_T`, `3 ∉ T_A`, `a_top` `full`, `T_A ≠ ∅`. -/
theorem sub3a_case1A_arith_notCT_notTA_full_ne
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC EA UA cb3 eb3 Sca W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3)
    (hA1 : c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2)
    (hA2 : nu + t ≤ r + U + e + 1) (hA3 : c3 + Sca ≤ 2 * w + 1)
    (hT0 : 1 ≤ EA) (hT1 : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hW3 : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 (w - g - 1)) :
    sp + 2 * t + c2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 2 := by
  rcases hW3 with h3a | h3b | h3c <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩ <;>
  linarith

/-- Subgoal 3a, Case 1+A, `3 ∉ C_T`, `3 ∉ T_A`, `a_top` `match`, `T_A = ∅`. -/
theorem sub3a_case1A_arith_notCT_notTA_match_empty
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC cb3 eb3 Sca W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3)
    (hA1 : c2 + Sca + sp + t ≤ r + 2 * U + e + 1)
    (hA2 : tau1 + t ≤ r + U + e + 1) (hA3 : 2 * c2 + Sca ≤ 2 * w + 1)
    (hT1 : c3 + Dm2 ≤ Sca + 1)
    (hW3 : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 (w - g - 1)) :
    sp + 2 * t + c2 + W3 + EC ≤ 2 * w + 2 * r + 3 * U + e + slack + 2 := by
  rcases hW3 with h3a | h3b | h3c <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩ <;>
  linarith

/-- Subgoal 3a, Case 1+A, `3 ∉ C_T`, `3 ∉ T_A`, `a_top` `match`, `T_A ≠ ∅`. -/
theorem sub3a_case1A_arith_notCT_notTA_match_ne
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC EA UA cb3 eb3 Sca W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3)
    (hA1 : c2 + Sca + sp + t ≤ r + 2 * U + e + 1)
    (hA2 : tau1 + t ≤ r + U + e + 1) (hA3 : 2 * c2 + Sca ≤ 2 * w + 1)
    (hT0 : 1 ≤ EA) (hT1 : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hW3 : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 (w - g - 1)) :
    sp + 2 * t + c2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 2 := by
  rcases hW3 with h3a | h3b | h3c <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩ <;>
  linarith

/-- Subgoal 3a, Case B (`r + g + U + nu + 2 ≤ w`). -/
theorem sub3a_caseB_arith
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC EA UA cb3 Sca W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3) (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (hB : r + g + U + nu + 2 ≤ w)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧
              nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hcase3 :
      (2 * g + 3 * sp + 3 * r + 2 * t + 2 * EC ≤ w + 1 + nu ∧
        W3 ≤ w + r + U ∧
        ((EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨
         (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1))) ∨
      (2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu ∧
        W3 ≤ w + r + U ∧
        1 ≤ EA ∧ EA + UA + Dm2 + w + r ≤ t + Sca ∧ U ≤ UA ∧ w + r + U + 2 ≤ c3 + t) ∨
      (2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu ∧
        (W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3) ∧
        ((EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨
         (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)))) :
    sp + 2 * t + c2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 2 := by
  rcases hatop with ⟨hA1, hAex, hA2t, hA2, hA3⟩ | ⟨hA1, hA2, hA3⟩ <;>
  rcases hcase3 with ⟨hB1, hW3, hTA⟩ | ⟨hB1, hW3, hT0, hT1, hU_UA, h3_TA⟩ | ⟨hB1, hW3, hTA⟩
  · rcases hTA with ⟨rfl, rfl, hT1⟩ | ⟨hT0, hT1⟩ <;> linarith
  · linarith
  · rcases hW3 with h3a | h3b | h3c <;> rcases hTA with ⟨rfl, rfl, hT1⟩ | ⟨hT0, hT1⟩ <;> linarith
  · rcases hTA with ⟨rfl, rfl, hT1⟩ | ⟨hT0, hT1⟩ <;> linarith
  · linarith
  · rcases hW3 with h3a | h3b | h3c <;> rcases hTA with ⟨rfl, rfl, hT1⟩ | ⟨hT0, hT1⟩ <;> linarith

end Erdos561
