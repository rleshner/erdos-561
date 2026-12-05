module

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiPack
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenDoubleTop

public section

namespace GapClosure

open Erdos561 Finset
open scoped Classical

/-- At an uncovered pure red endpoint, no positive blue remainder can survive
the selected component if every remaining component and every vertex of X fit on red. -/
theorem nonZO_pure_exactRem_zero {c : CaseIICtx} {K : Finset (Fin c.N)}
    (member : K ∈ c.Ks) {A B : List ℕ} (src : (A,B) ∈ c.F) {h : ℕ}
    (hh : 1 ≤ h) (long : c.Δ_rest K < A.length)
    (pure : layerW c.F h ≤ A.length + countGe B h - 1) (nonZO : ¬ IsZOCovered c h) :
    exactRemQCount B (K.card/2) (bdryDef c.G c.D K) h = 0 := by
  by_contra nonzero
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let others := c.Ks.toFinset.erase K
  let mass := ∑ L ∈ others, L.card/2
  have restEq : c.Δ_rest K = mass + c.X.card := by
    have eq : (c.Ks.erase K).toFinset = others := by
      ext L
      simp only [others, List.mem_toFinset, Finset.mem_erase, c.hnd.mem_erase_iff]
    dsimp [CaseIICtx.Δ_rest, mass]
    rw [← eq, List.sum_toFinset _ (c.hnd.erase K)]
  have va : IsValidSeq A := (c.hF_val _ src).1
  have vb : IsValidSeq B := (c.hF_val _ src).2
  have rPos : 1 ≤ exactRemQCount B k b h := Nat.one_le_iff_ne_zero.mpr nonzero
  have first := rPos.trans (exactRemQCount_antitone B k b hh)
  have dropValid : IsValidSeq (A.drop mass) := isValidSeq_drop va mass (by omega)
  have residual : Arrows (delIntEdgesList c.G c.Ks) (starForestL (A.drop mass))
      (starForestL (exactRemQ B k b)) := by
    have est := arrows_exactRemQ_single va vb (c.hG _ src) member (Ks₁:=others) (Subset.rfl)
      (X:=∅) (c.hodd _ member) (sum_degree_delIntEdgesList_le_bdryDef member (c.hcomp _ member))
      (show 1 ≤ (A.drop mass).length from isValidSeq_length_pos dropValid)
      (by simpa [others, Finset.sdiff_self] using isValidSeq_length_pos vb) (by simpa [others, Finset.sdiff_self] using first)
    have none : c.Ks.toFinset.erase K \ others = ∅ := Finset.sdiff_self _
    dsimp only at est
    rw [none, Finset.sum_empty, Finset.card_empty, Nat.add_zero, List.drop_zero,
      deleteVertsEdges_empty] at est
    exact est
  have finalGraph := arrows_symm (arrows_deleteVerts_drop dropValid (arrows_symm residual) c.X)
  have redCount : countGe ((A.drop mass).drop c.X.card) 1 = A.length - c.Δ_rest K := by
    rw [ns_countGe_drop_antitone dropValid.2.2, countGe_one_eq_length dropValid, List.length_drop]
    omega
  have hits := tauAB_ge_of_arrows finalGraph (u:=1) (v:=h) le_rfl hh
    (by rw [redCount]; omega) (by rwa [countGe_exactRemQ B k b hh])
  rw [redCount, countGe_exactRemQ B k b hh] at hits
  have count := exactRemQCount_ge_drop B vb k b hh
  rw [ns_countGe_drop_antitone vb.2.2] at count
  change _ ≤ tauAB c.H 0 (h-1) at hits
  have delta := c.Δ_eq_Δ_rest_add member
  change c.Δ = c.Δ_rest K + k at delta
  exact nonZO ⟨0,h-1,by omega,Or.inl rfl,by omega⟩

theorem nonZO_pure_all_taller {c : CaseIICtx} {K : Finset (Fin c.N)}
    (member : K ∈ c.Ks) {A B : List ℕ} (src : (A,B) ∈ c.F) {h : ℕ}
    (hh : 1 ≤ h) (long : c.Δ_rest K < A.length)
    (pure : layerW c.F h ≤ A.length + countGe B h - 1) (nonZO : ¬ IsZOCovered c h)
    {t : ℕ} (high : h ≤ t) :
    countGe B t ≤ min (K.card/2) (gap2Q (K.card/2) (bdryDef c.G c.D K) t) := by
  by_contra! missed
  have head := le_headD_of_countGe_pos (c.hF_val _ src).2 (show 0 < countGe B t by omega)
  have bound := exactRemQCount_ge_sub B (K.card/2) (bdryDef c.G c.D K) high head
  rw [nonZO_pure_exactRem_zero member src hh long pure nonZO] at bound
  omega

/-- Other offsets supporting the same pure cell have the same raw width. -/
theorem overflow_source_taller {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (hk : c.k = 0) (hu : w.u = 1) (nonZO : ¬ IsZOCovered c j)
    {A B : List ℕ} (src : (A,B) ∈ c.F) {K : Finset (Fin c.N)} (mem : K ∈ c.Ks)
    (long : c.Δ_rest K < A.length) {t : ℕ} (high : j ≤ t) :
    countGe B t ≤ min (K.card/2) (gap2Q (K.card/2) (bdryDef c.G c.D K) t) := by
  by_cases pos : 0 < countGe B j
  · apply nonZO_pure_all_taller mem src (by have := w.hh_bounds; omega) long _ nonZO high
    have hv : w.v = j := by have := w.huv; omega
    have raw := w.hWh
    change layerW c.F j = w.W₁+w.W₂+c.X.card+(countGe w.a' w.u+countGe w.b' w.v-1) at raw
    rw [hu,hv,countGe_one_eq_length w.ha'] at raw
    have redPos := isValidSeq_length_pos w.ha'
    have bluePos := w.hyv_lo
    change 2 ≤ countGe w.b' w.v at bluePos
    rw [hv] at bluePos
    dsimp only [TrappedWitness.a', TrappedWitness.b'] at raw redPos bluePos
    rw [ns_countGe_drop_antitone w.hb.2.2] at raw bluePos
    simp only [List.length_drop] at raw redPos
    obtain ⟨s,hs,as,bs⟩ := fitBdry_source_drops hk w.hmem
    obtain ⟨z,hz,az,bz⟩ := fitBdry_source_drops hk src
    have smax := c.hS _ hs
    have zmax := c.hS _ hz
    rw [as,List.length_drop] at raw redPos
    rw [bs,ns_countGe_drop_antitone c.hm.2.2] at raw bluePos
    rw [az,List.length_drop] at long ⊢
    rw [bz,ns_countGe_drop_antitone c.hm.2.2] at pos ⊢
    omega
  · have anti := countGe_antitone_val B high
    omega

/-- The opposite overflow witness supplies a long source for every selected
component, including the smaller one, even for witnesses at different source offsets. -/
theorem double_overflow_opposite_source_taller {c : CaseIICtx} {j l : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (hk : c.k = 0) (two : c.Ks.length = 2)
    {K : Finset (Fin c.N)} (mem : K ∈ c.Ks) {t : ℕ} (high : j ≤ t) :
    countGe v.a t ≤ min (K.card/2) (gap2Q (K.card/2) (bdryDef c.G c.D K) t) := by
  have src : (v.b,v.a) ∈ c.F := by
    have m := v.hmem
    rw [show c.swap.F = c.F.image Prod.swap from shiftFam_swap c.hS] at m
    obtain ⟨⟨A,B⟩,m,pair⟩ := mem_image.mp m
    change (B,A) = (v.a,v.b) at pair
    have left : B = v.a := congrArg Prod.fst pair
    have right : A = v.b := congrArg Prod.snd pair
    rwa [← left, ← right]
  apply overflow_source_taller w hk o.hu1 o.hnotZO src mem _ high
  have len : (c.Ks.erase K).length = 1 := by rw [List.length_erase_of_mem mem, two]
  obtain ⟨Q,hQ⟩ := List.length_eq_one_iff.mp len
  have member : Q ∈ c.Ks := List.mem_of_mem_erase (hQ ▸ List.mem_singleton_self _)
  have qle : Q.card/2 ≤ v.w_star := Nat.div_le_div_right (p.hK_max _ member)
  have length := p.ht_gt
  change v.w_star+1 ≤ (v.b.drop (v.W₂+c.X.card)).length at length
  rw [List.length_drop] at length
  simp [CaseIICtx.Δ_rest, hQ]
  omega

/-- In particular, the opposite source has zero surviving count at the boundary height. -/
theorem double_overflow_opposite_rem_zero {c : CaseIICtx} {j l : ℕ}
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (hk : c.k = 0) (two : c.Ks.length = 2) {K : Finset (Fin c.N)} (mem : K ∈ c.Ks) :
    exactRemQCount v.a (K.card/2) (bdryDef c.G c.D K) j = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro t ht
  exact Nat.le_zero.mpr (Nat.sub_eq_zero_of_le
    (double_overflow_opposite_source_taller w v o p hk two mem (Finset.mem_Icc.mp ht).1))

#print axioms double_overflow_opposite_rem_zero

end GapClosure
