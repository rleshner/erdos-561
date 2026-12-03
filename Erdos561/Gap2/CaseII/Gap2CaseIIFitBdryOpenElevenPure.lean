module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenFourNeighbors
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenOppositeBudget

public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos561

/-- At degree eleven, a pure penultimate row saves the combined cover discounts
of any three distinct odd components. -/
theorem fitBdry_eleven_pure {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) {A B : Finset (Fin c.N)}
    (a : A∈c.Ks.toFinset.erase w.K_star) (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (degree : c.D=11) (endpoint : layerW c.F 10≤tauAB c.G 9 0) :
    let gain := fun k : ℕ => k-(5*(2*k+1)/12+1)
    gain w.w_star+gain (A.card/2)+gain (B.card/2)≤fitBdrySplitSlack c 10 := by
  classical
  intro gain
  let S := c.Ks.toFinset
  have cover K (hk : K∈S) : ∃ Q⊆K, 12*Q.card≤5*K.card+12 ∧
      ∀ z∈K,z∉Q→2≤degIn c.G Q z := by
    have mem := List.mem_toFinset.mp hk
    have bound := (c.hK_bounds mem).2.2.2
    have defect := top.hbdry3 _ mem
    rw [degree] at bound defect
    exact fitBdry_two_neighbor_set_eleven c.G K (by omega) (by omega)
  let part := fun K => if mem : K∈S then (cover K mem).choose else ∅
  let Q := S.biUnion part
  have hit K (mem : K∈c.Ks) z (hz : z∈K) (out : z∉Q) : 2≤degIn c.G Q z := by
    have hk : K∈S := List.mem_toFinset.mpr mem
    have sub : (cover K hk).choose⊆Q := by
      intro y hy
      exact mem_biUnion.mpr ⟨K,hk,by simpa only [part,dif_pos hk] using hy⟩
    exact ((cover K hk).choose_spec.2.2 z hz (fun hy=>out (sub hy))).trans
      (card_le_card (filter_subset_filter _ sub))
  have tau := fitBdry_component_pure_tau (c:=c) (h:=9) Q hit (by omega)
  let saved := fun K : Finset (Fin c.N) => gain (K.card/2)
  have cost K (mem : K∈S) : saved K+(part K).card≤K.card/2 := by
    have hk := List.mem_toFinset.mp mem
    have bound := (c.hK_bounds hk).2.2.2
    have odd := c.hodd K hk
    have est := (cover K mem).choose_spec.2.1
    simp only [part,dif_pos mem,saved,gain]
    omega
  have total := sum_le_sum cost
  rw [sum_add_distrib] at total
  have wt : (∑ K∈S,K.card/2)+c.X.card=c.Δ := by rw [List.sum_toFinset _ c.hnd];rfl
  have small : Q.card≤∑K∈S,(part K).card := card_biUnion_le
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have am := mem_erase.mp a
  have bm := mem_erase.mp b
  have bm' := mem_erase.mp bm.2
  have sub : {B,A,w.K_star}⊆S := insert_subset bm'.2 (insert_subset am.2 (singleton_subset_iff.mpr star))
  have gain3 := sum_le_sum_of_subset_of_nonneg (f:=saved) sub (fun _ _ _ => Nat.zero_le _)
  simp only [sum_insert (show B∉{A,w.K_star} by simp [bm.1,bm'.1]),
    sum_insert (show A∉{w.K_star} by simp [am.1]),sum_singleton] at gain3
  change gain (B.card/2)+(gain (A.card/2)+gain w.w_star)≤_ at gain3
  have slack := fitBdry_split_slack (c:=c) (h:=10) (a:=9) (b:=0) rfl
  omega

end Erdos561
