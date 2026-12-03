module

public import Mathlib.Algebra.BigOperators.Intervals
public import Erdos561.Gap2.Arith.Gap2CaseIITrigArith
public import Erdos561.Gap2.CaseII.Gap2CaseIIClassify

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Layer `h ∈ Icc 2 ctx.D` is zero-offset covered in `ctx.H`. -/
def IsZOCovered (ctx : CaseIICtx) (h : ℕ) : Prop :=
  ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
    layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H α β

/-- Layer `h ∈ Icc 2 ctx.D` admits a `tauAB` upper bound in `ctx.H` with `α + β = h - 1`. -/
def HasTauBound (ctx : CaseIICtx) (h : ℕ) : Prop :=
  ∃ α β : ℕ, α + β = h - 1 ∧ layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H α β

lemma IsZOCovered.toHasTauBound {ctx : CaseIICtx} {h : ℕ} (hzo : IsZOCovered ctx h) :
    HasTauBound ctx h := by
  rcases hzo with ⟨α, β, hsum, _, hle⟩
  exact ⟨α, β, hsum, hle⟩

lemma untrapped_hasTauBound (ctx : CaseIICtx) {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D)
    (hnotT : h ∉ ctx.T) : HasTauBound ctx h :=
  untrapped_layer_tauAB_ge ctx.hF'_val ctx.hH_arr hh hnotT

lemma untrapped_low_le (ctx : CaseIICtx) {M : ℕ}
    (hbelow : ∀ h ∈ Finset.Icc 2 M, h ∉ ctx.T) :
    ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := by
  intro h hh
  rcases Finset.mem_Icc.mp hh with ⟨h1, hM⟩
  by_cases heq1 : h = 1
  · subst heq1; exact ctx.h1_untrapped
  · have hnotT := hbelow h (Finset.mem_Icc.mpr ⟨by omega, hM⟩)
    by_contra hgt; push Not at hgt
    have hMD : M ≤ ctx.D := by
      by_contra hlt; push Not at hlt
      obtain ⟨t, ht⟩ := ctx.hT_ne
      have htD := (Finset.mem_Icc.mp (mem_trappedLayers_iff.mp ht).1).2
      have ht2 := (Finset.mem_Icc.mp (mem_trappedLayers_iff.mp ht).1).1
      exact hbelow t (Finset.mem_Icc.mpr ⟨ht2, by omega⟩) ht
    exact hnotT (mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩)

lemma isZOCovered_at_two_of_hasTauBound (ctx : CaseIICtx) (htau : HasTauBound ctx 2) :
    IsZOCovered ctx 2 := by
  rcases htau with ⟨α, β, hsum, hle⟩
  refine ⟨α, β, hsum, ?_, hle⟩
  by_cases h0 : α = 0
  · exact Or.inl h0
  · exact Or.inr (Or.inl (by omega))

/-- **Case C1 (`dpZ` at `M`)**: closes whenever `Icc 1 M` is untrapped and every
`h ∈ Icc (M + 1) D` is zero-offset covered. -/
theorem trig_close_C1 (ctx : CaseIICtx) {M : ℕ} (hM1 : 1 ≤ M) (hMD : M ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 1) ctx.D, IsZOCovered ctx h) : ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) ctx.D then (hzo h hh).choose else h - 1
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hspec : ∀ h ∈ Finset.Icc (M + 1) ctx.D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    have hsp := (hzo h hh).choose_spec.choose_spec
    exact ⟨hsp.1, hsp.2.1⟩
  have hhi : ∀ h ∈ Finset.Icc (M + 1) ctx.D,
      layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h) := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    exact (hzo h hh).choose_spec.choose_spec.2.2
  have hdp := degree_peel_sum_zeroOffset hM1 hMD ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH
    ctx.hF'_lt αf βf hspec
  have hBonus : ctx.need ≤ ctx.E_const := by have := ctx.hneed; omega
  have hgoal := trig_C1_dpZ_arith hMD hBonus (fun h => layerW ctx.F h) (fun h => layerW ctx.F' h)
    (fun h => tauAB ctx.H (αf h) (βf h)) hdp hlow hhi
  have he := ctx.he_tot
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega


/-- **Case C4 (`dpAB` at `M`)**: closes whenever `Icc 1 M` is untrapped and `M + 1` is paid for
by `Bonus` plus the `tauAB` surplus on `Icc (M + 2) D`. -/
theorem trig_close_C4_dpAB (ctx : CaseIICtx) {M : ℕ} (hM1 : 1 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (αf βf : ℕ → ℕ) (hsum : ∀ h ∈ Finset.Icc (M + 2) ctx.D, αf h + βf h = h - 1)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hpay : layerW ctx.F (M + 1) + (∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h) + ctx.need ≤
      (ctx.D - M) * ctx.Δ + ctx.E_const + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) :
    ctx.Goal := by
  have hdp := degree_peel_sum_tauAB ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt
    hM1 hMD αf βf hsum
  have hgoal := trig_C4_dpAB_arith hMD (fun h => layerW ctx.F h) (fun h => layerW ctx.F' h)
    (fun h => tauAB ctx.H (αf h) (βf h)) hdp hlow hpay
  have he := ctx.he_tot
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega

/-- Genuine top-level invariants carried from `PureBranchIResidualShift` + `iterated_lovasz_extraction`
into `CaseIICtx` (preserved under `ctx.swap`, with zero recursive callbacks). -/
structure CaseIITopData (ctx : CaseIICtx) : Prop where
  hk0 : ctx.k = 0
  hell : ellFam ctx.F 2 = ctx.D + 1
  hnu : matchingNum ctx.G ≤ lenFam ctx.F - 1
  hL_eq : ctx.L_bound = targetLFam ctx.F
  hneed_eq : ctx.need = layerW ctx.F (ctx.D + 1)
  hb_pos_Ks2 : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum → 2 ≤ ctx.Ks.length
  hbdry_bonus : ∀ K ∈ ctx.Ks, bdryDef ctx.G ctx.D K ≤ ctx.Bonus
  hbdry3 : ∀ K ∈ ctx.Ks, 3 * bdryDef ctx.G ctx.D K ≤ ctx.D - 1
  hbdry7 : ∀ K ∈ ctx.Ks, ctx.D ≤ 7 → bdryDef ctx.G ctx.D K ≤ 1
  hfive_pair : ctx.D=5 → ctx.Ks.length=3 → ctx.need=3 →
    ∃ A B, (A,B)∈ctx.F ∧ ((0<countGe A 5 ∧ 0<countGe B 2) ∨ (0<countGe A 2 ∧ 0<countGe B 5))
  hneed_count : ∀ B, (∀ K ∈ ctx.Ks, max 1 (bdryDef ctx.G ctx.D K) ≤ B) →
    ctx.need ≤ ctx.Ks.length ∨ ctx.need ≤ (ctx.Ks.length-1)*B ∧
      (Even ctx.D → ctx.D ≤ (ctx.β-ctx.α)*ctx.Ks.length)
  hneed_omit : ∀ K ∈ ctx.Ks, 2 ≤ ctx.Ks.length → ctx.need ≤
    ((ctx.Ks.erase K).map (fun J => (ctx.D - bdryDef ctx.G ctx.D J) / 2)).sum
  hsum_bd : (ctx.Ks.map (fun K => max 1 (bdryDef ctx.G ctx.D K))).sum + ctx.Ks.length ≤ ctx.E_const
  hex_top : ∃ (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ ctx.F),
    2 ≤ a_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).1) ∧
    2 ≤ b_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).2) ∧
    a_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).1) +
      b_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).2) = ctx.D + 2 ∧
    ctx.need ≤ tauAB ctx.G
      (a_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).1) - 1)
      (b_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).2) - 1)

lemma CaseIITopData.swap {ctx : CaseIICtx} (htop : CaseIITopData ctx) :
    CaseIITopData ctx.swap := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  refine
    { hk0 := htop.hk0
      hell := by rw [hF_sw, ellFam_image_swap]; exact htop.hell
      hnu := by rw [hF_sw, lenFam_image_swap]; exact htop.hnu
      hL_eq := by rw [hF_sw, targetLFam_image_swap]; exact htop.hL_eq
      hneed_eq := by rw [hF_sw, layerW_image_swap]; exact htop.hneed_eq
      hb_pos_Ks2 := htop.hb_pos_Ks2
      hbdry_bonus := htop.hbdry_bonus
      hbdry3 := htop.hbdry3
      hbdry7 := htop.hbdry7
      hfive_pair := fun degree three need => by
        obtain ⟨A,B,mem,pair⟩ := htop.hfive_pair degree three need
        exact ⟨B,A,hF_sw ▸ Finset.mem_image.mpr ⟨(A,B),mem,rfl⟩,
          pair.elim (fun h=>Or.inr h.symm) (fun h=>Or.inl h.symm)⟩
      hneed_count := htop.hneed_count
      hneed_omit := htop.hneed_omit
      hsum_bd := htop.hsum_bd
      hex_top := ?_ }
  rcases htop.hex_top with ⟨a_top, b_top, hmem, ha3, hb3, hsum, htau⟩
  have hmem_sw : (b_top, a_top) ∈ ctx.swap.F := by
    rw [hF_sw]; exact Finset.mem_image.mpr ⟨(a_top, b_top), hmem, rfl⟩
  refine ⟨b_top, a_top, hmem_sw, hb3, ha3, ?_, ?_⟩
  · change b_top[0]'_ + a_top[0]'_ = ctx.D + 2; omega
  · change ctx.need ≤ tauAB ctx.G _ _
    rwa [tauAB_comm]

/-- The exceptional degree-five width has a boundary top cell in the original shift coordinates. -/
theorem CaseIITopData.hfive_source {c : CaseIICtx} (top : CaseIITopData c)
    (degree : c.D=5) (three : c.Ks.length=3) (need : c.need=3) :
    (∃ t∈c.S,t<countGe c.n 5 ∧ c.d-t<countGe c.m 2) ∨
      ∃ t∈c.S,t<countGe c.n 2 ∧ c.d-t<countGe c.m 5 := by
  obtain ⟨A,B,mem,shape⟩ := top.hfive_pair degree three need
  obtain ⟨_,t,ts,i,hi,red,blue⟩ := mem_shiftFam_iff.mp mem
  have zi : i=0 := by have := top.hk0;omega
  simp only [zi,top.hk0,Nat.sub_zero] at red blue
  rw [dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))] at red
  rw [dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))] at blue
  change A=c.n.drop t at red
  change B=c.m.drop (c.d-t) at blue
  rw [red,blue] at shape
  simp only [ns_countGe_drop_antitone c.hn.2.2,ns_countGe_drop_antitone c.hm.2.2] at shape
  exact shape.elim (fun h=>Or.inl ⟨t,ts,by omega⟩) (fun h=>Or.inr ⟨t,ts,by omega⟩)

private lemma vertex_set_edge_counts {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    (∑ v ∈ U, G.degree v) + (deleteVertsEdges G U).edgeSet.ncard =
        G.edgeSet.ncard + (inducedOn G U).edgeSet.ncard ∧
      (inducedOn G U).edgeSet.ncard ≤ U.card.choose 2 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have empty : inducedOn G ∅ = ⊥ := by ext; simp [inducedOn]
    simp [empty, deleteVertsEdges_empty]
  | @insert v U hv ih =>
    let H := inducedOn G (insert v U)
    have outside : (deleteVertsEdges G U).neighborFinset v = G.neighborFinset v \ U := by
      ext u
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      change (_ ∧ v ∉ U ∧ _) ↔ _
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hv, h.2⟩⟩
    have inside : H.neighborFinset v = G.neighborFinset v ∩ U := by
      ext u
      simp only [H, SimpleGraph.mem_neighborFinset, inducedOn_adj, Finset.mem_insert,
        true_or, true_and, Finset.mem_inter]
      exact ⟨fun ⟨h, ha⟩ => ⟨ha, h.resolve_left ha.ne.symm⟩, fun ⟨ha, hu⟩ => ⟨Or.inr hu, ha⟩⟩
    have smaller : deleteVertexEdges H v = inducedOn G U := by
      ext x y; simp only [deleteVertexEdges, H, inducedOn_adj, Finset.mem_insert]
      exact ⟨fun ⟨⟨hx, hy, ha⟩, xne, yne⟩ => ⟨hx.resolve_left xne, hy.resolve_left yne, ha⟩,
        fun ⟨hx, hy, ha⟩ => ⟨⟨Or.inr hx, Or.inr hy, ha⟩, fun e => hv (e ▸ hx), fun e => hv (e ▸ hy)⟩⟩
    have split := Finset.card_sdiff_add_card_inter (G.neighborFinset v) U
    rw [← outside, ← inside, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree] at split
    have step := edgeSet_ncard_eq_degree_add_deleteVertexEdges H v
    rw [smaller] at step
    have cap : H.degree v ≤ U.card := by
      rw [← H.card_neighborFinset_eq_degree, inside]
      exact Finset.card_le_card Finset.inter_subset_right
    change _ = _ + H.edgeSet.ncard ∧ H.edgeSet.ncard ≤ _
    rw [Finset.sum_insert hv, deleteVertsEdges_insert, Finset.card_insert_of_notMem hv,
      Nat.choose_succ_succ, Nat.choose_one_right]
    exact ⟨by linarith only [ih.1, step, split,
      edgeSet_ncard_eq_degree_add_deleteVertexEdges (deleteVertsEdges G U) v],
      by linarith only [ih.2, cap, step]⟩

/-- The exact cost of a vertex deletion is the sum of the truncated layer widths.
Internal edges of the selected set are counted twice in its degree sum. -/
theorem shiftFam_vertex_set_bound {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    {U : Finset (Fin N)} (hne : U.Nonempty) :
    targetLFam (shiftFam n m d S k) + (∑ v ∈ U, G.degree v) ≤
      G.edgeSet.ncard + (inducedOn G U).edgeSet.ncard +
        ∑ h ∈ Finset.Icc 1 (ellFam (shiftFam n m d S k) 2), min U.card (layerW (shiftFam n m d S k) h) := by
  classical
  let F := shiftFam n m d S k
  let F' := shiftFam n m (d + U.card) (finsetAdd S (Finset.range (U.card + 1))) k
  let I := Finset.Icc 1 (ellFam F 2)
  let cost := ∑ h ∈ I, min U.card (layerW F h)
  change targetLFam F + _ ≤ _ + cost
  have edges := (vertex_set_edge_counts G U).1
  have full : targetLFam F' = ∑ h ∈ I, (layerW F h - U.card) :=
    targetLFam_shiftFam_full_shift hn hm d k hS U.card
  have layers : targetLFam F = ∑ h ∈ I, layerW F h :=
    targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S k)
  have total : targetLFam F' + cost = targetLFam F := by
    rw [full, layers, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => by omega)
  by_cases zero : cost = 0
  · have all := Finset.sum_eq_zero_iff.mp zero
    have u := Finset.card_pos.mpr hne
    have empty : targetLFam F = 0 := layers.trans (Finset.sum_eq_zero (fun h hh => by
      have := all h hh; omega))
    omega
  · have less : targetLFam F' < targetLFam F := by omega
    have residual : targetLFam F' ≤ (deleteVertsEdges G U).edgeSet.ncard := hIH le_rfl hn hm (finsetAdd_range_le hS)
      (arrowsFam_shiftFam_deleteVertsEdges hn hm hS hG U) less
    omega

/-- The degree sum of a nonempty set of degree-`D` vertices covers both the deleted
layers and the edges counted twice inside the set. -/
def CaseIICtx.HasDegreeCut (c : CaseIICtx) : Prop :=
  ∃ U : Finset (Fin c.N), U.Nonempty ∧ (∀ v ∈ U, c.G.degree v = c.D) ∧
    (∑ h ∈ Icc 1 (c.D + 1), min U.card (layerW c.F h)) + (inducedOn c.G U).edgeSet.ncard ≤
      U.card * c.D

lemma CaseIITopData.goal_iff {c : CaseIICtx} (top : CaseIITopData c) :
    c.Goal ↔ targetLFam c.F ≤ c.G.edgeSet.ncard := by
  rw [targetLFam_eq_sum_layerW_D c.hF_val top.hell, sum_Icc_succ_top (by omega)]
  simp only [CaseIICtx.Goal, top.hneed_eq]

theorem caseII_close_of_degree_cut (c : CaseIICtx) (top : CaseIITopData c)
    (pays : c.HasDegreeCut) : c.Goal := by
  classical
  obtain ⟨U, hne, hd, hpay⟩ := pays
  have bound := shiftFam_vertex_set_bound c.hn c.hm c.hS c.hG
    (show IH_shift_le c.k (targetLFam c.F) from top.hL_eq ▸ c.hIH) hne
  change targetLFam c.F + (∑ v ∈ U, c.G.degree v) ≤ c.G.edgeSet.ncard +
    (inducedOn c.G U).edgeSet.ncard + (∑ h ∈ Icc 1 (ellFam c.F 2), min U.card (layerW c.F h)) at bound
  rw [sum_congr rfl hd, sum_const, nsmul_eq_mul, top.hell] at bound
  exact top.goal_iff.mpr (by linarith only [bound, hpay])

/-- The extracted family can pay the whole target even when individual layers are trapped. -/
theorem caseII_close_of_extraction_cost (c : CaseIICtx) (top : CaseIITopData c)
    (pays : targetLFam c.F ≤ c.D * c.Δ + c.E_const + targetLFam c.F') : c.Goal := by
  have residual : targetLFam c.F' ≤ c.H.edgeSet.ncard :=
    c.hIH le_rfl c.hn c.hm c.hS' c.hH_arr c.hF'_lt
  exact top.goal_iff.mpr (pays.trans ((Nat.add_le_add_left residual _).trans c.he_tot))

/-- At a failure of Case II, removing any degree-`D` vertex realizes the smaller
target exactly, and the original graph falls short by exactly one edge. -/
theorem caseII_tight_after_vertex (c : CaseIICtx) (top : CaseIITopData c) (fail : ¬ c.Goal)
    {v : Fin c.N} (hv : c.G.degree v = c.D) :
    targetLFam c.F = c.G.edgeSet.ncard + 1 ∧
      targetLFam (step1Fam c.F) = (deleteVertexEdges c.G v).edgeSet.ncard := by
  obtain ⟨a, b, hm, _⟩ := top.hex_top
  let S := c.S ∪ c.S.image (· + 1)
  have next : step1Fam c.F = shiftFam c.n c.m (c.d + 1) S c.k := step1Fam_shiftFam c.hn c.hm c.hS
  have drop := targetLFam_step1Fam c.hF_val ⟨(a,b), hm⟩
  rw [top.hell] at drop
  have smaller : targetLFam (step1Fam c.F) < c.L_bound := by rw [top.hL_eq]; omega
  have arr := arrowsFam_deleteVertexEdges_step1 c.hF_val c.hG v
  rw [next] at arr smaller
  have hs : ∀ z ∈ S, z ≤ c.d + 1 := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact (c.hS z hz).trans (Nat.le_succ _)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact Nat.succ_le_succ (c.hS y hy)
  have bound := c.hIH le_rfl c.hn c.hm hs arr smaller
  rw [← next] at bound
  have edges := edgeSet_ncard_eq_degree_add_deleteVertexEdges c.G v
  rw [hv] at edges
  have miss : c.G.edgeSet.ncard < targetLFam c.F :=
    lt_of_not_ge (fun paid => fail (top.goal_iff.mpr paid))
  omega

/-- More than `(q-1)(D+1)` full-degree vertices yield a cut of exactly `q`
pairwise nonadjacent full-degree vertices. -/
theorem exists_independent_degree_cut {N D q : ℕ} {G : SimpleGraph (Fin N)} (hD : 1 ≤ D)
    (hd : ∀ v, G.degree v ≤ D) (V : Finset (Fin N)) (full : ∀ v ∈ V, G.degree v = D)
    (many : (q-1)*(D+1) < V.card) :
    ∃ U : Finset (Fin N), U.card = q ∧ (∀ v ∈ U, G.degree v = D) ∧
      (inducedOn G U).edgeSet.ncard = 0 := by
  classical
  obtain ⟨A,low,peak,edges⟩ := greedy_deg_extract G D hD
  have deg (v) (hv : v ∈ A) := (hd v).antisymm (peak v hv)
  have cap := many.trans_le (full_degree_count_of_cover hD hd low V full)
  have number := Nat.lt_of_mul_lt_mul_right cap
  obtain ⟨U,sub,size⟩ := Finset.exists_subset_card_eq (s := A) (n := q) (by omega)
  have totals := (vertex_set_edge_counts G A).1
  rw [sum_congr rfl deg, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm A.card D] at totals
  have empty : (inducedOn G A).edgeSet.ncard = 0 := by omega
  have le : inducedOn G U ≤ inducedOn G A := by
    intro i j hij
    obtain ⟨hi,hj,adj⟩ := (inducedOn_adj ..).mp hij
    exact (inducedOn_adj ..).mpr ⟨sub hi,sub hj,adj⟩
  have bound := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono le)
  exact ⟨U,size,fun v hv => deg v (sub hv),by omega⟩

/-- A width-only test. A component supplies at least `D+1` degree-`D` vertices,
and choosing any `q` of them costs at most `q.choose 2` internal edges. -/
theorem caseII_degree_cut_of_widths (c : CaseIICtx) {q : ℕ} (hq : q ∈ Icc 1 (c.D + 1))
    (hp : (∑ h ∈ Icc 1 (c.D + 1), min q (layerW c.F h)) + q.choose 2 ≤ q * c.D) :
    c.HasDegreeCut := by
  let K := c.Ks.head c.hne
  have hc := c.hcomp K (List.head_mem c.hne)
  obtain ⟨U, hsub, hcard⟩ := Finset.exists_subset_card_eq ((Finset.mem_Icc.mp hq).2.trans hc.hge)
  refine ⟨U, card_pos.mp ?_, fun v hv => hc.hdeg_G v (hsub hv), ?_⟩
  · rw [hcard]; exact (mem_Icc.mp hq).1
  · rw [hcard]
    exact (Nat.add_le_add_left (hcard ▸ (vertex_set_edge_counts c.G U).2) _).trans hp

private lemma two_vertex_cost (c : CaseIICtx) {p : ℕ} (hp : p ∈ Icc 1 (c.D + 1))
    (thin : layerW c.F p ≤ 1) :
    (∑ h ∈ Icc 1 (c.D + 1), min 2 (layerW c.F h)) ≤ c.D + p := by
  classical
  let I := Icc 1 (c.D + 1)
  have one (h) : min 2 (layerW c.F h) ≤ 1 + (if h < p then 1 else 0) := by
    split
    · exact min_le_left ..
    · rename_i hn
      exact (min_le_right ..).trans ((layerW_antitone_h c.F (Nat.le_of_not_gt hn)).trans thin)
  have count : I.filter (fun h => h < p) = Icc 1 (p - 1) := by
    ext h; simp only [I, mem_filter, mem_Icc]
    have := mem_Icc.mp hp; omega
  have bound := sum_le_sum (s := I) (fun h _ => one h)
  rw [sum_add_distrib, sum_const, sum_boole, count, nsmul_eq_mul, mul_one,
    Nat.cast_id, Nat.card_Icc] at bound
  simp only [I, Nat.card_Icc, Nat.cast_id, Nat.add_sub_cancel] at bound
  have := (mem_Icc.mp hp).1
  omega

/-- Two vertices suffice whenever the three highest layers have width at most one. -/
theorem caseII_degree_cut_of_thin_top (c : CaseIICtx) (thin : layerW c.F (c.D - 1) ≤ 1) :
    c.HasDegreeCut := by
  have hD := c.hD5
  apply caseII_degree_cut_of_widths c (q := 2) (mem_Icc.mpr ⟨by decide, by omega⟩)
  have h := two_vertex_cost c (mem_Icc.mpr ⟨by omega, by omega⟩) thin
  change _ + 1 ≤ 2 * c.D
  omega

/-- The two highest layers together pay for the extra row if their total
width is at most the size of an independent vertex cut. -/
theorem sum_layerW_min_le_of_last_two (F : Finset (List ℕ × List ℕ)) {D q : ℕ}
    (pos : 1 ≤ D) (two : layerW F D+layerW F (D+1) ≤ q) :
    (∑ h ∈ Icc 1 (D+1), min q (layerW F h)) ≤ q*D := by
  let f (h : ℕ) := min q (layerW F h)
  have low : (∑ h ∈ Icc 1 (D-1), f h) ≤ (D-1)*q := by
    calc _ ≤ ∑ _h ∈ Icc 1 (D-1), q := sum_le_sum (fun _ _ => min_le_left ..)
      _ = _ := by simp [Nat.card_Icc]
  have last := sum_Icc_succ_top (f := f) (a := 1) (b := D-1) (by omega)
  rw [Nat.sub_add_cancel pos] at last
  change (∑ h ∈ Icc 1 (D+1), f h) ≤ q*D
  rw [sum_Icc_succ_top (by omega),last]
  have hd : f D ≤ layerW F D := min_le_right ..
  have ht : f (D+1) ≤ layerW F (D+1) := min_le_right ..
  have prod : q*D = (D-1)*q+q := by
    conv_lhs => rw [← Nat.sub_add_cancel pos, mul_comm, Nat.add_mul, one_mul]
  omega

/-- Greedy degree-`D` deletions cover all degree-`D` vertices by their closed
neighborhoods. Enough such vertices pay for the two highest layers. -/
theorem caseII_degree_cut_of_many_vertices (c : CaseIICtx) (V : Finset (Fin c.N))
    (hd : ∀ v ∈ V, c.G.degree v = c.D)
    (many : (layerW c.F c.D + layerW c.F (c.D + 1) - 1) * (c.D + 1) < V.card) :
    c.HasDegreeCut := by
  let q := max 1 (layerW c.F c.D+layerW c.F (c.D+1))
  have enough : (q-1)*(c.D+1) < V.card := by
    have same : q-1 = layerW c.F c.D+layerW c.F (c.D+1)-1 := by dsimp [q]; omega
    rwa [same]
  obtain ⟨U,size,deg,empty⟩ := exists_independent_degree_cut (by have := c.hD5; omega)
    c.hdegG V hd enough
  have pos : 1 ≤ q := le_max_left ..
  refine ⟨U,card_pos.mp (by omega),deg,?_⟩
  rw [size,empty,add_zero]
  exact sum_layerW_min_le_of_last_two _ (by have := c.hD5; omega) (le_max_right ..)

/-- At odd degree every extracted component has more than `D+1` vertices. -/
theorem caseII_degree_cut_of_odd_thin_top (c : CaseIICtx) (odd : Odd c.D)
    (thin : layerW c.F c.D ≤ 1) : c.HasDegreeCut := by
  have hc := c.hcomp _ (List.head_mem c.hne)
  apply caseII_degree_cut_of_many_vertices c _ hc.hdeg_G
  have top : layerW c.F (c.D + 1) ≤ 1 := (layerW_antitone_h c.F (Nat.le_succ c.D)).trans thin
  have cap : layerW c.F c.D + layerW c.F (c.D + 1) - 1 ≤ 1 :=
    Nat.sub_le_sub_right (Nat.add_le_add thin top) 1
  have bound := Nat.mul_le_mul_right (c.D + 1) cap
  rw [one_mul] at bound
  exact bound.trans_lt (hc.hge_odd odd)

/-- Test the complete target loss for any nonempty sublist of the extracted components. -/
def CaseIICtx.HasComponentCut (c : CaseIICtx) : Prop :=
  ∃ L : List (Finset (Fin c.N)), L.Sublist c.Ks ∧ L ≠ [] ∧
    let w := (L.map (fun K => K.card / 2)).sum
    let R := shiftFam c.n c.m (c.d + w) (finsetAdd c.S (achievableSet L ∅)) c.k
    targetLFam c.F ≤ (L.map (fun K => (inducedOn c.G K).edgeSet.ncard)).sum + targetLFam R

theorem caseII_close_of_component_cut (c : CaseIICtx) (top : CaseIITopData c)
    (pays : c.HasComponentCut) : c.Goal := by
  obtain ⟨L, sub, ne, pay⟩ := pays
  have nd := c.hnd.sublist sub
  have disj := c.hdisj.sublist sub
  have comp (K) (hK : K ∈ L) := (c.hcomp K (sub.subset hK)).toOddDegDComp
  let w := (L.map (fun K => K.card / 2)).sum
  let A := finsetAdd c.S (achievableSet L ∅)
  let R := shiftFam c.n c.m (c.d + w) A c.k
  have weight : (L.map (fun K => (K.card - 1) / 2)).sum = w := by
    congr 1
    exact List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (comp K hK); omega)
  have wpos : 1 ≤ w := by
    have big := (comp _ (List.head_mem ne)).hge
    have member := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun K : Finset (Fin c.N) => K.card / 2) (List.head_mem ne))
    have := c.hD5
    exact (show 1 ≤ (L.head ne).card / 2 by omega).trans member
  have hD := c.hD5
  have small := targetLFam_shiftFam_extract_lt (by omega : 3 ≤ c.D) c.hn c.hm c.hS top.hell
    nd comp (X := ∅) (by simpa only [weight, card_empty, add_zero] using wpos)
  rw [weight, card_empty, add_zero] at small
  change targetLFam R < targetLFam c.F at small
  rw [← top.hL_eq] at small
  have arr := arrowsFam_shiftFam_of_oddDegD_extract c.hn c.hm c.hS c.hG L nd disj ∅
  have residual : ArrowsFam (delIntEdgesList c.G L) R := by
    simpa only [deleteVertsEdges_empty, card_empty, add_zero, R, A, w] using arr
  have valid : ∀ z ∈ A, z ≤ c.d + w := by
    intro z hz
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_finsetAdd_iff.mp hz
    have cap := achievableSet_le_delta nd ht
    simp only [card_empty, add_zero] at cap
    exact Nat.add_le_add (c.hS x hx) cap
  have ih := c.hIH le_rfl c.hn c.hm valid residual small
  have edge := delIntEdgesList_edges_sum c.G L disj
  exact top.goal_iff.mpr (pay.trans (edge ▸ Nat.add_le_add_left ih _))

end Erdos561
