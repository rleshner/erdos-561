module
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigCore
public import Erdos561.Gap3.Leaf3.Gap3Leaf3PrefixCount

@[expose] public section
open SimpleGraph Finset
open scoped Classical
namespace Erdos561

/-- Exact `k = 0` Gap 2 (`Pure Branch I`, `D ≥ 5`, `(α, β)` with `3 ≤ α, 3 ≤ β`) residual on `shiftFam`. -/
def PureBranchIResidualShift : Prop :=
  ∀ {N D : ℕ}, 5 ≤ D → ∀ {G : SimpleGraph (Fin N)},
    (∀ v : Fin N, G.degree v ≤ D) →
    ∀ {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
      {d : ℕ} {S : Finset ℕ}, (∀ x ∈ S, x ≤ d) →
    ArrowsFam G (shiftFam n m d S 0) →
    ellFam (shiftFam n m d S 0) 2 = D + 1 →
    matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1 →
    IH_shift_k0 (targetLFam (shiftFam n m d S 0)) →
    ∀ (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0),
    3 ≤ a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) →
    3 ≤ b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) →
    a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) +
      b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = D + 2 →
    layerW (shiftFam n m d S 0) (D + 1) ≤
      tauAB G (a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) - 1)
              (b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) - 1) →
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard

/-- **Gap 2 Master Theorem (`pureBranchI_residual_shift`)**:
Discharges `PureBranchIResidualShift` at `k = 0` cleanly via Case I (`gap2_caseI_k0_of_extract`),
Case 0 (`T = ∅`), and Case II (`gap2_caseII_close`). -/
theorem pureBranchI_residual_shift_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal) : PureBranchIResidualShift := by
  intro N D hD G hdeg n m hn hm d S hS hG hell hnu hIH a_top b_top hmem ha3 hb3 hsum hWtop
  rcases gap2_caseI_k0_or_untrapped hD hdeg hn hm hS hG hell a_top b_top hmem ha3 hb3 hsum hWtop with
    done | ⟨e, h1_untrapped⟩
  · exact done
  let Ks := e.Ks
  let X := e.X
  let F := shiftFam n m d S 0
  let Δ := (Ks.map (fun K => K.card / 2)).sum + X.card
  let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hW_bd := hWtop.trans e.htau
  set T := trappedLayers D Δ F F'
  have hF_v := isValidFam_shiftFam hn hm d S 0
  have hWtop_ec : layerW F (D + 1) ≤ prefixCredit G D Ks :=
    hW_bd.trans ((Nat.le_add_right ..).trans e.hbudget)
  by_cases hbudget : ExtractionTrapBudget G D n m d S Ks X
  · have hWpos : 1 ≤ layerW F (D+1) := by
      have hpos : 1 ≤ a_top.length := isValidSeq_length_pos (hF_v _ hmem).1
      have hpos' : 1 ≤ b_top.length := isValidSeq_length_pos (hF_v _ hmem).2
      have hlen : a_top.length + b_top.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hmem
      exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨le_rfl,by omega⟩,hell.ge⟩⟩
    exact extraction_close_of_trap_budget (by omega) hn hm hS hG hell hIH e.hnd e.hdisj
      e.oddComponents e.hcover e.hedges hWpos hWtop_ec hbudget
  by_cases hT_ne : T.Nonempty
  · have hw_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      have hm := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun K : Finset (Fin N) => (K.card - 1) / 2) (List.head_mem e.hne))
      have hc := (e.oddComponents _ (List.head_mem e.hne)).hge
      exact (show 1 ≤ ((e.Ks.head e.hne).card - 1) / 2 by omega).trans hm
    have hF'_lt : targetLFam F' < targetLFam F := by
      dsimp only [F', Δ]
      rw [e.hweight]
      exact targetLFam_shiftFam_extract_lt (by omega : 3 ≤ D) hn hm hS hell e.hnd e.oddComponents
        (hw_pos.trans (Nat.le_add_right ..))
    have he_tot : D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
        (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard := by
      have hmul : D * Δ = D * (Ks.map (fun K => (K.card - 1) / 2)).sum + D * X.card := by
        dsimp only [Δ]; rw [e.hweight, Nat.mul_add]
      rw [hmul, e.hedges]
      linarith only [e.hcover]
    let ctx : CaseIICtx :=
      { N := N, D := D, L_bound := targetLFam F, α := e.α, β := e.β, need := layerW F (D + 1)
        hD5 := hD, hα3 := e.hα, hβ2 := e.hβ, hsum := e.hsum
        G := G, hdegG := hdeg
        n := n, m := m, hn := hn, hm := hm
        d := d, k := 0, S := S, hS := hS, hG := hG, hIH := hIH
        Ks := Ks, hnd := e.hnd, hdisj := e.hdisj, hne := e.hne
        hcomp := fun K hK => (e.hcomp K hK).toSmallBdryComp, X := X
        hdegH := e.hdeg, he_tot := he_tot
        hF'_lt := hF'_lt
        hFsub_lt := fun F_sub hFs hle hArr =>
          targetLFam_lt_of_deg_lt_ell (by omega : 2 ≤ D) e.hdeg hF_v hFs hArr hell hle
        hneed_bdry := hW_bd
        hWD1 := hW_bd
        h1_untrapped := h1_untrapped
        hT_ne := hT_ne }
    have htop : CaseIITopData ctx :=
      { hk0 := rfl
        hell := hell
        hnu := hnu
        hL_eq := rfl
        hneed_eq := rfl
        hb_pos_Ks2 := e.hmultiple
        hbdry_bonus := fun K hK => by
          change bdryDef G D K ≤ (e.Ks.map (fun C => (D - bdryDef G D C) / 2)).sum -
            layerW F (D + 1)
          have h₁ := e.hbdry3 K hK
          have h₂ := (Nat.add_le_add_right hWtop ((D - 1) / 3)).trans e.htau_reserve
          change layerW F (D + 1) + (D - 1) / 3 ≤ _ at h₂
          omega
        hbdry3 := e.hbdry3
        hbdry7 := e.hbdry7
        hfive_pair := fun degree three need => by
          have le := hWtop.trans_lt (e.htau_five_strict degree)
          change layerW F (D+1)<e.Ks.length at le
          change e.Ks.length=3 at three
          change layerW F (D+1)=3 at need
          omega
        hneed_count := fun B cap => (e.htau_count B cap).imp hWtop.trans
          (fun x => ⟨hWtop.trans x.1,x.2⟩)
        hneed_omit := fun K hK two => hWtop.trans (e.htau_omit K hK two)
        hsum_bd := e.hbudget
        hex_top := ⟨a_top, b_top, hmem, by omega, by omega, hsum, hWtop⟩ }
    rw [targetLFam_eq_sum_layerW_D hF_v hell, Finset.sum_Icc_succ_top (by omega)]
    exact dispatch ctx htop
  · rw [Finset.not_nonempty_iff_eq_empty] at hT_ne
    refine gap3_case0_close (by omega : 3 ≤ D) hn hm hS hG hell hIH Ks e.hnd e.hdisj e.hne
      e.oddComponents X e.hcover hWtop_ec (fun h hh => ?_)
    rw [← e.hweight]
    by_cases h1 : h = 1
    · subst h1; exact h1_untrapped
    · have hh2D : h ∈ Finset.Icc 2 D :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩
      by_contra hgt; push Not at hgt
      have hmemT : h ∈ T := mem_trappedLayers_iff.mpr ⟨hh2D, hgt⟩
      rw [hT_ne] at hmemT
      exact Finset.notMem_empty h hmemT

end Erdos561
