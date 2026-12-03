module

public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenJointExtract
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryMb

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Stars of degree at least h whose indices belong to S. -/
@[expose] noncomputable def fitBdryJointLayer (a : List ℕ) (S : Finset (Fin a.length)) (h : ℕ) :=
  (Finset.univ.filter (fun i : Fin a.length => h ≤ a[i])).filter (fun i => i ∈ S)

private lemma leaves_le_degree {N : ℕ} {G H : SimpleGraph (Fin N)} {a : List ℕ} [DecidableRel H.Adj]
    (c : (starForestL a).Copy G) (i : Fin a.length)
    (hedge : ∀ j : Fin a[i], H.Adj (c ⟨i,0⟩) (c ⟨i,j.succ⟩)) :
    a[i] ≤ H.degree (c ⟨i,0⟩) := by
  have hsub : (Finset.univ : Finset (Fin a[i])).image (fun j => c ⟨i,j.succ⟩) ⊆
      H.neighborFinset (c ⟨i,0⟩) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact (mem_neighborFinset ..).mpr (hedge j)
  have hinj : Function.Injective (fun j : Fin a[i] => c ⟨i,j.succ⟩) := fun _ _ he =>
    Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective he)).2)
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin,
    H.card_neighborFinset_eq_degree] using hc

/-- A single colouring identifies the blue stars charged to the distinguished
component and the complementary stars whose edges belong to H. -/
theorem fitBdry_open_joint_color {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {U₀ : ℕ} (hU₀ : 1 ≤ U₀) (hx : 1 ≤ countGe w.a' U₀) :
    ∃ (S : Finset (Fin w.b'.length)) (r u : ℕ),
      r = min (tauAB ctx.H (U₀-1) 1) (countGe w.a' U₀-1) ∧ r+u=tauAB ctx.H (U₀-1) 1 ∧
      (fitBdryJointLayer w.b' Sᶜ 2).card ≤ u ∧
      (∀ h, 2 ≤ h → (fitBdryJointLayer w.b' Sᶜ h).card ≤ tauAB ctx.H 0 (h-1)) ∧
      ∑ i ∈ fitBdryJointLayer w.b' S 2,(w.b'[i]+1) ≤ w.K_star.card+w.b_star := by
  obtain ⟨G,hArr,hdel⟩ := fitBdry_joint_extract w
  have hHG : ctx.H ≤ G := hdel ▸ delIntEdges_le G w.K_star
  have hN : 0 < ctx.N := by
    have hcard : w.K_star.card ≤ ctx.N := by
      simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_univ w.K_star
    linarith only [w.hK_card,hcard]
  obtain ⟨U,⟨R₀,_,hRdeg,hBdeg⟩,hU⟩ := exists_min_tauAB ctx.H (U₀-1) 1
  obtain ⟨A,hA,hAsz⟩ := Finset.exists_subset_card_eq
    (s := U) (n := min U.card (countGe w.a' U₀-1)) (min_le_left ..)
  let B := U \ A
  have hAB : A.card+B.card=U.card := by
    rw [show B.card=U.card-A.card from Finset.card_sdiff_of_subset hA]
    exact Nat.add_sub_of_le (Finset.card_le_card hA)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun x y => ctx.H.Adj x y ∧ (x ∈ A ∨ y ∈ A ∨ R₀.Adj x y)
    symm := ⟨fun _ _ ⟨h,h'⟩ => ⟨h.symm,by
      rcases h' with h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
      · exact Or.inr (Or.inr h'.symm)⟩⟩
    loopless := ⟨fun x h => ctx.H.loopless.irrefl x h.1⟩ }
  have hRG : R ≤ G := fun _ _ h => hHG h.1
  have hnR : ¬ (starForestL w.a').IsContained R := by
    rintro ⟨c⟩
    let J := Finset.univ.filter (fun i : Fin w.a'.length => U₀ ≤ w.a'[i])
    have hhit (i) (hi : i ∈ J) : ∃ j : Fin (w.a'[i]+1),c ⟨i,j⟩ ∈ A := by
      by_contra ho
      push Not at ho
      have hd := leaves_le_degree (H := R₀) c i (fun j => by
        have he := c.toHom.map_rel (starForest_adj_center_leaf (s := w.a'.length)
          (n := fun k => w.a'[k]) i j)
        exact (he.2.resolve_left (ho 0)).resolve_left (ho j.succ))
      have hh : U₀ ≤ w.a'[i] := (Finset.mem_filter.mp hi).2
      linarith only [hd,hh,hRdeg (c ⟨i,0⟩),Nat.sub_add_cancel hU₀]
    have hc := card_stars_hitting_set_le_fb hN c J A hhit
    have hj : J.card=countGe w.a' U₀ := (countGe_eq_card_fin ..).symm
    have hless : countGe w.a' U₀ - 1 < countGe w.a' U₀ := Nat.sub_lt hx (by decide)
    exact (not_lt_of_ge (hj ▸ hc)) (hAsz ▸ (min_le_right ..).trans_lt hless)
  obtain ⟨c⟩ := (hArr R hRG).resolve_left hnR
  let S := Finset.univ.filter (fun i : Fin w.b'.length => c ⟨i,0⟩ ∈ w.K_star)
  have hout {h i} (hi : i ∈ fitBdryJointLayer w.b' Sᶜ h) : c ⟨i,0⟩ ∉ w.K_star := by
    have hh := Finset.mem_compl.mp (Finset.mem_filter.mp hi).2
    exact fun hk => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
  have hge {h i} {S' : Finset (Fin w.b'.length)} (hi : i ∈ fitBdryJointLayer w.b' S' h) :
      h ≤ w.b'[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hedge (i : Fin w.b'.length) (ho : c ⟨i,0⟩ ∉ w.K_star) (j : Fin w.b'[i]) :
      ctx.H.Adj (c ⟨i,0⟩) (c ⟨i,j.succ⟩) := by
    rw [← hdel,delIntEdges_adj]
    exact ⟨(c.toHom.map_rel (starForest_adj_center_leaf (s := w.b'.length)
      (n := fun k => w.b'[k]) i j)).1,fun hh => ho hh.1⟩
  refine ⟨S,A.card,B.card,hU ▸ hAsz,hAB.trans hU,?_,?_,?_⟩
  · apply card_stars_hitting_set_le_fb hN c
    intro i hi
    by_contra ho
    push Not at ho
    have hd := leaves_le_degree (H := deleteVertsEdges ctx.H U \ R₀) c i (fun j => by
      have he := hedge i (hout hi) j
      have hblue := (c.toHom.map_rel (starForest_adj_center_leaf (s := w.b'.length)
        (n := fun k => w.b'[k]) i j)).2
      have hcA : c ⟨i,0⟩ ∉ A := fun hc => hblue ⟨he,Or.inl hc⟩
      have hlA : c ⟨i,j.succ⟩ ∉ A := fun hl => hblue ⟨he,Or.inr (Or.inl hl)⟩
      exact ⟨⟨he,fun hc => ho 0 (Finset.mem_sdiff.mpr ⟨hc,hcA⟩),
        fun hl => ho j.succ (Finset.mem_sdiff.mpr ⟨hl,hlA⟩)⟩,
        fun hr => hblue ⟨he,Or.inr (Or.inr hr)⟩⟩)
    exact (by decide : ¬ (2 ≤ (1 : ℕ))) ((hge hi).trans (hd.trans (hBdeg (c ⟨i,0⟩))))
  · intro h hh
    rw [tauAB_comm ctx.H 0 (h-1)]
    exact disjoint_h_stars_in_H_le_tau_red hN hh c _ (fun _ hi => hge hi)
      (fun i hi => hedge i (hout hi))
  · have hvol := fitBdry_joint_center_volume (G := G) sdiff_le c w.K_star
        (fitBdryJointLayer w.b' S 2) (fun _ hi =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2)
    rw [hdel] at hvol
    exact hvol.trans (Nat.add_le_add_left (le_trans
      (Finset.sum_le_sum (fun x (_ : x ∈ w.K_star) => SimpleGraph.degree_le_of_le
        (deleteVertsEdges_le (delIntEdgesList ctx.G ctx.Ks) ctx.X))) w.hbstar_deg) _)

end Erdos561
