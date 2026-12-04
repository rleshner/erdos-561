module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenFacts
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenContext
public import Erdos561.Gap2.CaseII.Gap2CaseIISwapRem

public section

open Finset

namespace Erdos561

private lemma length_of_drop {l a : List ℕ} {i : ℕ} (he : a = l.drop i) (hp : 1 ≤ a.length) :
    a.length+i=l.length := by
  rw [he,List.length_drop] at hp ⊢
  exact Nat.sub_add_cancel (by omega)

/-- Leaving exactly one original red entry is an unavailable shift in the
residual family at every trapped blue boundary. -/
theorem fitBdry_double_missing_last {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) (hu : w.u=1) : c.n.length-1 ∉ c.S' := by
  intro hz
  have hv : w.v=h := by linarith only [w.huv,hu]
  obtain ⟨i,hi,ha,hb⟩ := fitBdry_k0_witness_shift w hk
  have ea : w.a'=c.n.drop (i+w.W₁) := by change w.a.drop w.W₁=_; rw [ha,List.drop_drop]
  have eb : w.b'=c.m.drop ((c.d-i)+(w.W₂+c.X.card)) := by
    change w.b.drop (w.W₂+c.X.card)=_; rw [hb,List.drop_drop]
  have an := length_of_drop ea (isValidSeq_length_pos w.ha')
  have bp : 1 ≤ countGe w.b' h := by
    have H := w.hyv_lo; change 2 ≤ countGe w.b' w.v at H; rw [hv] at H; exact (by decide : 1≤2).trans H
  have bn : countGe w.b' h+((c.d-i)+(w.W₂+c.X.card))=countGe c.m h := by
    rw [eb,ns_countGe_drop_antitone c.hm.2.2] at bp ⊢
    exact Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp bp))
  have eq := w.hWh
  change layerW c.F h=(w.W₁+w.W₂+c.X.card)+(countGe w.a' w.u+countGe w.b' w.v-1) at eq
  rw [hu,hv,countGe_one_eq_length w.ha'] at eq
  have npos := isValidSeq_length_pos c.hn
  have W : layerW c.F h+c.d+1=c.n.length+countGe c.m h := by
    linarith only [an,bn,eq,Nat.sub_add_cancel (c.hS i hi),Nat.sub_add_cancel (bp.trans (Nat.le_add_left _ w.a'.length))]
  have trapped := (mem_trappedLayers_iff.mp w.hhT).2
  have hZ := c.hS' _ hz
  have B : c.d+c.Δ-(c.n.length-1)<countGe c.m h := by
    linarith only [W,trapped,Nat.sub_add_cancel npos,Nat.sub_add_cancel hZ,Nat.zero_le (layerW c.F' h)]
  have A : c.n.length-1<countGe c.n 1 := by rw [countGe_one_eq_length c.hn]; omega
  have gg := layerW_shiftFam_ge_of_UV c.hn c.hm c.hS' hz (k := c.k) (h := h)
    (le_trans (by decide : 1≤2) w.hh_bounds.1) le_rfl (le_trans (by decide) w.hh_bounds.1)
    (by rw [hk]; omega : 1+h=h+c.k+1) A B
  change countGe c.n 1+countGe c.m h-(c.d+c.Δ)-1 ≤ layerW c.F' h at gg
  rw [countGe_one_eq_length c.hn] at gg
  have ge : c.d+c.Δ<c.n.length+countGe c.m h := by linarith only [W,trapped,Nat.zero_le (layerW c.F' h)]
  have pos : 1 ≤ c.n.length+countGe c.m h-(c.d+c.Δ) := Nat.sub_pos_of_lt ge
  linarith only [gg,W,trapped,Nat.sub_add_cancel pos,Nat.sub_add_cancel (Nat.le_of_lt ge)]

lemma fitBdry_single_rest_zero {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h) (single : c.Ks.length=1) :
    w.W₁=0 ∧ w.W₂=0 := by
  obtain ⟨K,hK⟩ := List.length_eq_one_iff.mp single
  have eq : w.K_star=K := by have h := w.hK; simpa only [hK,List.mem_singleton] using h
  have ee : c.Ks.toFinset.erase w.K_star=∅ := by simp only [hK,eq,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,erase_singleton]
  have aa : w.Ks₁=∅ := Finset.subset_empty.mp (ee ▸ w.hKs₁)
  change (∑ K ∈ w.Ks₁, K.card/2)=0 ∧ (∑ K ∈ (c.Ks.toFinset.erase w.K_star) \ w.Ks₁,K.card/2)=0
  rw [ee,aa]
  exact ⟨rfl,rfl⟩

end Erdos561
