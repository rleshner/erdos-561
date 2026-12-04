module

public import Mathlib.Algebra.BigOperators.Intervals
public import Erdos561.Gap2.Core.Gap2Peel
public import Erdos561.Step3.Step3ClosedForm

public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos561

lemma layerW_one_le_lenFam (F : Finset (List ℕ × List ℕ)) :
    layerW F 1 ≤ lenFam F := by
  calc layerW F 1 ≤ (Finset.Icc 2 (lenFam F + 1)).card := Finset.card_filter_le ..
    _ = lenFam F := by rw [Nat.card_Icc]; omega

/-- Some split of `h - 1` has hitting number at least the width of layer `h`. -/
lemma exists_tauAB_ge_layerW {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ α β : ℕ, α + β = h - 1 ∧ layerW F h ≤ tauAB G α β := by
  by_cases hne : F.Nonempty
  · rw [layerW_eq_sup_singleton hF h (by omega)]
    obtain ⟨p, hpF, hpmax⟩ := Finset.exists_mem_eq_sup F hne (fun q => layerW {q} h)
    rw [hpmax]
    by_cases h0 : layerW {p} h = 0
    · exact ⟨h - 1, 0, by omega, by omega⟩
    · have hp1 := (hF p hpF).1
      have hp2 := (hF p hpF).2
      obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
        layerW_singleton_achieved hp1 hp2 (h := h) (by omega) (Nat.pos_of_ne_zero h0)
      have htau := tauAB_ge_of_arrows (hG p hpF) hu1 hv1 hAu hBv
      exact ⟨u - 1, v - 1, by omega, by rw [hWeq]; exact htau⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨h - 1, 0, by omega, ?_⟩
    simp [layerW, lenFam]

/-- Maximum `(α, β)`-hitting number across all partitions `α + β = k`. -/
@[expose] noncomputable def layerT {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) : ℕ :=
  (Finset.Icc 0 k).sup (fun α => tauAB G α (k - α))

lemma exists_tauAB_eq_layerT {N : ℕ} (H : SimpleGraph (Fin N)) (k : ℕ) :
    ∃ a b, a + b = k ∧ tauAB H a b = layerT H k := by
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup (Finset.Icc 0 k)
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩ (fun j => tauAB H j (k - j))
  exact ⟨a, k - a, Nat.add_sub_of_le (Finset.mem_Icc.mp ha).2, he.symm⟩

/-- The maximum hitting number over splits of `k` bounds the next layer width. -/
lemma layerW_succ_le_layerT {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (k : ℕ) (hk : 1 ≤ k) :
    layerW F (k + 1) ≤ layerT G k := by
  obtain ⟨α', β', hsum, hle⟩ := exists_tauAB_ge_layerW hF hG (h := k + 1) (by omega)
  have hβ' : β' = k - α' := by omega
  subst hβ'
  have hmem : α' ∈ Finset.Icc 0 k := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  exact le_trans hle (Finset.le_sup (f := fun α => tauAB G α (k - α)) hmem)

private lemma sum_succ_Icc (f : ℕ → ℕ) (D : ℕ) :
    ∑ h ∈ Finset.Icc 2 (D + 1), f h = ∑ k ∈ Finset.Icc 1 D, f (k + 1) := by
  simpa only [Finset.Ico_add_one_right_eq_Icc] using (Finset.sum_Ico_add' f 1 (D + 1) 1).symm

/-- The matching number and the largest hitting number in each layer share one edge bound. -/
theorem universal_tau_layer_le_edges {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) :
    matchingNum G + ∑ k ∈ Finset.Icc 1 D, layerT G k ≤ G.edgeSet.ncard := by
  choose a b hab hτ using exists_tauAB_eq_layerT G
  have bound := simultaneous_nu_tauAB_peel G (D + 1) (fun h => a (h - 1))
    (fun h => b (h - 1)) (fun h _ => hab (h - 1))
  simpa only [sum_succ_Icc, Nat.add_sub_cancel, hτ] using bound

/-- The matching number and all widths from layer two through `K` share one edge bound. -/
theorem arrowsFam_nu_add_sum_layerW_le_edges {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F) (K : ℕ) :
    matchingNum G + ∑ h ∈ Finset.Icc 2 K, layerW F h ≤ G.edgeSet.ncard := by
  cases K with
  | zero => simpa using universal_tau_layer_le_edges G 0
  | succ D =>
    rw [sum_succ_Icc]
    exact (Nat.add_le_add_left (Finset.sum_le_sum
      (fun k hk => layerW_succ_le_layerT hF hG k (Finset.mem_Icc.mp hk).1)) _).trans
        (universal_tau_layer_le_edges G D)

/-- Surplus hitting numbers pay for the difference between family length and matching number. -/
theorem dkFam_step3_universal_tau_layer_close {N D : ℕ}
    {G : SimpleGraph (Fin N)} {F : Finset (List ℕ × List ℕ)}
    (hF : IsValidFam F) (hG : ArrowsFam G F) (hell : ellFam F 2 = D + 1)
    (hslack : lenFam F - matchingNum G ≤
      ∑ k ∈ Finset.Icc 1 D, (layerT G k - layerW F (k + 1))) :
    targetLFam F ≤ G.edgeSet.ncard := by
  have hut := universal_tau_layer_le_edges G D
  rw [targetLFam_eq_sum_layerW hF, hell]
  have hsplit : Finset.Icc 1 (D + 1) = insert 1 (Finset.Icc 2 (D + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : 1 ∉ Finset.Icc 2 (D + 1) := by simp
  rw [hsplit, Finset.sum_insert hnot1]
  have hW1_le := layerW_one_le_lenFam F
  rw [sum_succ_Icc]
  have hT_eq : ∑ k ∈ Finset.Icc 1 D, layerT G k =
      (∑ k ∈ Finset.Icc 1 D, layerW F (k + 1)) +
        ∑ k ∈ Finset.Icc 1 D, (layerT G k - layerW F (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hle := layerW_succ_le_layerT hF hG k (Finset.mem_Icc.mp hk).1
    omega
  omega

end Erdos561
