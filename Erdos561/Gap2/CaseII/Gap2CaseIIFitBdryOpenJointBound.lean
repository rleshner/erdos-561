module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenJointColor

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

private lemma joint_split (b : List ℕ) (S : Finset (Fin b.length)) (h : ℕ) :
    (fitBdryJointLayer b S h).card+(fitBdryJointLayer b Sᶜ h).card = countGe b h := by
  rw [countGe_eq_card_fin]
  simpa only [fitBdryJointLayer,Finset.mem_compl] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun i : Fin b.length => h ≤ b[i]))
      (p := fun i => i ∈ S)

private lemma indicator_card {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, if p i then 1 else 0 : ℕ) = (s.filter p).card := by
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_one]

private lemma joint_weights (b : List ℕ) (S : Finset (Fin b.length)) (D : ℕ)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 D) :
    3*(fitBdryJointLayer b S 2).card + (∑ h ∈ T,(fitBdryJointLayer b S h).card) ≤
      ∑ i ∈ fitBdryJointLayer b S 2,(b[i]+1) := by
  let L := fitBdryJointLayer b S 2
  have hl (h) (hh : h ∈ T) : fitBdryJointLayer b S h=L.filter (fun i => h ≤ b[i]) := by
    ext i
    have hh2 := (show 2 ≤ 4 by decide).trans (Finset.mem_Icc.mp (hsub hh)).1
    simp only [fitBdryJointLayer,L,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨he,hi⟩ => ⟨⟨hh2.trans he,hi⟩,he⟩,fun ⟨⟨_,hi⟩,he⟩ => ⟨he,hi⟩⟩
  have hsum : (∑ h ∈ T,(fitBdryJointLayer b S h).card) =
      ∑ i ∈ L,(T.filter (fun h => h ≤ b[i])).card := by
    calc
      _ = ∑ h ∈ T,∑ i ∈ L,if h ≤ b[i] then 1 else 0 := Finset.sum_congr rfl (fun h hh => by
        rw [hl h hh,indicator_card])
      _ = ∑ i ∈ L,∑ h ∈ T,if h ≤ b[i] then 1 else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => indicator_card ..)
  have hconst : 3*L.card = ∑ _i ∈ L,3 := by
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  change 3*L.card+_ ≤ ∑ i ∈ L,(b[i]+1)
  rw [hsum,hconst,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hi2 : 2 ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hset : T.filter (fun h => h ≤ b[i]) ⊆ Icc 4 b[i] := by
    intro h hh
    obtain ⟨ht,hu⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub ht)).1,hu⟩
  have hc := Finset.card_le_card hset
  rw [Nat.card_Icc] at hc
  omega

/-- A joint bound from one blue copy. The layer-two count and all selected
higher layers share the same vertices and boundary incidences of K. -/
theorem fitBdry_open_joint_bound_at {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {U : ℕ} (hU : 1 ≤ U) (hx : 1 ≤ countGe w.a' U) (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) :
    3*(countGe w.a' U+countGe w.b' 2)+(∑ h ∈ T,countGe w.b' h) ≤
      w.K_star.card+w.b_star+3*(tauAB ctx.H (U-1) 1+1)+(∑ h ∈ T,tauAB ctx.H 0 (h-1)) := by
  obtain ⟨S,r,u,hr,hru,hout,hh,hvolume⟩ := fitBdry_open_joint_color w hU hx
  have hw := (joint_weights w.b' S ctx.D T hsub).trans hvolume
  have hs2 := joint_split w.b' S 2
  have hmin : countGe w.a' U-1 ≤ tauAB ctx.H (U-1) 1 := by
    by_contra hn
    have hru' : r=tauAB ctx.H (U-1) 1 := hr.trans (Nat.min_eq_left (le_of_not_ge hn))
    have hu : u=0 := by linarith only [hru,hru']
    have hquota : w.K_star.card+w.b_star < 3*countGe w.b' 2 := by
      rw [w.hK_card,Nat.mul_comm 3]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mp hy
    have hlow := (Nat.le_add_right (3*(fitBdryJointLayer w.b' S 2).card) _).trans hw
    linarith only [hu,hout,hlow,hs2,hquota]
  rw [min_eq_right hmin] at hr
  have hxeq : countGe w.a' U+u=tauAB ctx.H (U-1) 1+1 := by
    linarith only [Nat.sub_add_cancel hx,hr,hru]
  have houts := Finset.sum_le_sum (s := T) (fun h ht =>
    hh h ((show 2 ≤ 4 by decide).trans (Finset.mem_Icc.mp (hsub ht)).1))
  have hsum := Finset.sum_congr (s₁ := T) rfl (fun h _ => joint_split w.b' S h)
  rw [Finset.sum_add_distrib] at hsum
  linarith only [hw,hout,hs2,hxeq,houts,hsum]

/-- At the interior degree pair (2,2), the joint bound uses the third-layer threshold. -/
theorem fitBdry_open_joint_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hx : 1 ≤ countGe w.a' 2) (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) :
    3*(countGe w.a' 2+countGe w.b' 2)+(∑ h ∈ T,countGe w.b' h) ≤
      w.K_star.card+w.b_star+3*(tauAB ctx.H 1 1+1)+(∑ h ∈ T,tauAB ctx.H 0 (h-1)) :=
  fitBdry_open_joint_bound_at w (by decide : 1 ≤ 2) hx hy T hsub

end Erdos561
