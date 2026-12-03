module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenSelectiveLast
public section
namespace Erdos561
open Finset
open scoped Classical

private def bdryCap (D : ℕ) := (D-1)/3-(D-(D-1)/3)%2
private def narrowCertificate (D k : ℕ) : Prop :=
  let b := bdryCap D
  let n := max 2 b
  let e := (D-b)/2
  let bonus := 2*e-n
  let q := (2*k+1+b)/3
  let cap := max k (2*b-2)
  (D≤2*k →
    cap+2*(2*q-1) ≤ bonus+1+4*k ∧ b+1+2*(cap-k)≤2*(bonus+1) ∧
    ((2*q-1)+(cap-k)≤k+bonus+1 ∨ Nat.log 2 (D-1)+2+n+(2*k+1+b)/4≤k+e))

private instance (D k : ℕ) : Decidable (narrowCertificate D k) := by unfold narrowCertificate;infer_instance

set_option maxHeartbeats 1000000 in
private theorem narrow_certificate {D k : ℕ} (lo : 7≤D) (hi : D≤52) : narrowCertificate D k := by
  by_cases bounded : k<64
  · have tab : ∀ d : Fin 53, ∀ z : Fin 64, 7≤d.val → narrowCertificate d.val z.val := by decide +kernel
    exact tab ⟨D,by omega⟩ ⟨k,bounded⟩ lo
  have log : Nat.log 2 (D-1)≤5 := by
    exact (Nat.log_mono_right (show D-1≤51 by omega)).trans (by decide)
  have b := Nat.sub_le ((D-1)/3) ((D-(D-1)/3)%2)
  change bdryCap D≤(D-1)/3 at b
  unfold narrowCertificate
  dsimp only
  omega

private theorem local_tau_red {c : CaseIICtx} {K : Finset (Fin c.N)} (mem : K∈c.Ks)
    {A B : List ℕ} (src : (A,B)∈c.F) {U V : ℕ} (hu : 2≤U) (hv : 1≤V)
    (red : gap2Q (K.card/2) (bdryDef c.G c.D K) U < countGe A U) (blue : 1≤countGe B V) :
    countGe A U+countGe B V ≤ gap2Q (K.card/2) (bdryDef c.G c.D K) U+1+
      tauAB (delIntEdges c.G K) (U-1) (V-1) := by
  have member : K∈[K] := by simp
  have defect := sum_degree_delIntEdgesList_le_bdryDef member (c.hcomp _ mem)
  have est := lemma43_q_obstruction (c.hF_val _ src).1 (c.hF_val _ src).2 (c.hG _ src)
    (Ks:=[K]) member (Ks₁:=∅) (by simp) (X:=∅) defect hu hv (by simpa using red) (by simpa using blue)
  simpa [delIntEdgesList,deleteVertsEdges_empty] using est

private lemma narrow_local {c : CaseIICtx} {K : Finset (Fin c.N)} (mem : K∈c.Ks)
    {A B : List ℕ} (src : (A,B)∈c.F) {U V : ℕ} (hu : 2≤U) (hv : 2≤V)
    (tall : 8≤U+V)
    (rpos : 1≤countGe A U) (bpos : 1≤countGe B V)
    (smallA : countGe A U≤gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (smallB : countGe B V≤gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (large : 2*(K.card/2)+bdryDef c.G c.D K+1 < 2*(countGe A U+countGe B V-1)) :
    countGe A U+countGe B V ≤ gap2Q (K.card/2) (bdryDef c.G c.D K) 3+1+
      tauAB (delIntEdges c.G K) (U-1) (V-1) := by
  let k := K.card/2
  let b := bdryDef c.G c.D K
  have payR (g : 3≤U) (hit : gap2Q k b U<countGe A U) := by
    have bound := local_tau_red mem src hu (by omega : 1≤V) hit bpos
    exact bound.trans (Nat.add_le_add_right (Nat.add_le_add_right (gap2Q_anti k b g) 1) _)
  have payB (g : 3≤V) (hit : gap2Q k b V<countGe B V) := by
    have rev : (B,A)∈c.swap.F := by
      rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS]
      exact mem_image.mpr ⟨_,src,rfl⟩
    have bound := local_tau_red (c:=c.swap) mem rev hv (by omega : 1≤U) hit rpos
    have eq : tauAB (delIntEdges c.G K) (V-1) (U-1)=tauAB (delIntEdges c.G K) (U-1) (V-1) := tauAB_comm _ _ _
    change countGe B V+countGe A U≤gap2Q k b V+1+tauAB (delIntEdges c.G K) (V-1) (U-1) at bound
    rw [eq,Nat.add_comm (countGe B V)] at bound
    exact bound.trans (Nat.add_le_add_right (Nat.add_le_add_right (gap2Q_anti k b g) 1) _)
  change 2*k+b+1<_ at large
  change countGe A U≤gap2Q k b 2 at smallA
  change countGe B V≤gap2Q k b 2 at smallB
  by_cases u2 : U=2
  · apply payB (by omega)
    have high := gap2Q_anti k b (by omega : 6≤V)
    change countGe A U≤(2*k+1+b)/3 at smallA
    change gap2Q k b V≤(2*k+1+b)/7 at high
    omega
  by_cases v2 : V=2
  · apply payR (by omega)
    have high := gap2Q_anti k b (by omega : 6≤U)
    change countGe B V≤(2*k+1+b)/3 at smallB
    change gap2Q k b U≤(2*k+1+b)/7 at high
    omega
  by_cases enough : gap2Q k b U<countGe A U
  · exact payR (by omega) enough
  apply payB (by omega)
  have left := gap2Q_anti k b (by omega : 3≤U)
  have right := gap2Q_anti k b (by omega : 3≤V)
  change gap2Q k b U≤(2*k+1+b)/4 at left
  change gap2Q k b V≤(2*k+1+b)/4 at right
  omega
private theorem pair_inputs {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (lo : 7≤c.D) (hi : c.D≤52) (two : c.Ks.length=2)
    {K : Finset (Fin c.N)} (one : c.Ks.erase w.K_star=[K]) (fail : ¬c.Goal) :
    let k := K.card/2
    let b := bdryDef c.G c.D K
    3*k≤2*layerW c.F (c.D-1) ∧ 2*gap2Q k b 2≤layerW c.F (c.D-1) ∧
    (2*k+b+1<2*layerW c.F c.D) ∧
    (layerW c.F c.D<2*gap2Q k b 2 →
      Nat.log 2 (c.D-1)+2+c.need+gap2Q k b 3≤k+(c.D-b)/2) := by
  intro k b
  let B := bdryCap c.D
  let n := max 2 B
  let e := (c.D-B)/2
  let bonus := 2*e-n
  let q := (2*k+1+B)/3
  let t := max k (2*B-2)-k
  have cap (Q : Finset (Fin c.N)) (m : Q∈c.Ks) : bdryDef c.G c.D Q≤B := by
    have up := top.hbdry3 Q m
    have par := (c.hcomp Q m).hb_par
    dsimp [B,bdryCap]
    clear * - up par
    omega
  have km : K∈c.Ks := List.mem_of_mem_erase (one ▸ List.mem_singleton_self _)
  have dk : c.D≤2*k := (c.hK_bounds km).2.2.2
  have ksmall : k≤w.w_star := Nat.div_le_div_right (o.hK_max K km)
  have wb := cap _ w.hK
  have vb := cap _ v.hK
  have bk := cap K km
  change b≤B at bk
  change w.b_star≤B at wb
  change v.b_star≤B at vb
  have same : v.w_star=w.w_star :=
    congrArg (fun z : ℕ=>z/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have cn : c.need≤n := by
    obtain yes|⟨yes,_⟩ := top.hneed_count (max 1 B) (fun Q m => max_le_max_left _ (cap Q m))
    · dsimp [n];omega
    · rw [two] at yes
      change c.need≤1*(max 1 B) at yes
      dsimp [n];omega
  have mass : c.Δ=w.w_star+k+c.X.card := by
    have sum := ((List.perm_cons_erase w.hK).map (fun Q=>Q.card/2)).sum_eq
    rw [one] at sum
    change c.Δ= _
    unfold CaseIICtx.Δ
    change _=w.K_star.card/2+K.card/2+c.X.card
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using
      congrArg (fun z=>z+c.X.card) sum
  have real : c.E_const=(c.D-w.b_star)/2+(c.D-b)/2 := by
    have sum := ((List.perm_cons_erase w.hK).map (fun Q=>(c.D-bdryDef c.G c.D Q)/2)).sum_eq
    rw [one] at sum
    unfold CaseIICtx.E_const TrappedWitness.b_star b
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using sum
  have funded : bonus≤c.Bonus := by
    unfold CaseIICtx.Bonus
    rw [real]
    dsimp [bonus,e]
    clear * - cn bk wb
    omega
  let I := Icc 2 c.D
  let g h := c.Δ-layerW c.F h
  have dm : c.D∈I := mem_Icc.mpr ⟨by omega,le_rfl⟩
  have pm : c.D-1∈I.erase c.D := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have lower := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) pm
  have total := sum_erase_add I g dm
  have gap : c.Bonus+g (c.D-1)+g c.D+1<max w.w_star (2*B-2) := by
    by_contra! good
    apply fail (fitBdry_double_matching_budget top w v o p ?_)
    change _≤2*(c.Bonus+(∑h∈I,g h)+1)
    clear * - wb vb same good total lower
    omega
  have spread : max w.w_star (2*B-2) ≤ w.w_star+t := by dsimp [t];omega
  have cert := narrow_certificate (k:=k) lo hi
  change (c.D≤2*k → max k (2*B-2)+2*(2*q-1) ≤ bonus+1+4*k ∧
    B+1+2*t≤2*(bonus+1) ∧
    ((2*q-1)+t≤k+bonus+1 ∨ Nat.log 2 (c.D-1)+2+n+(2*k+1+B)/4≤k+e)) at cert
  obtain ⟨midCert,lowerCert,feeCert⟩ := cert dk
  have qbound : gap2Q k b 2≤q := Nat.div_le_div_right (Nat.add_le_add_left bk _)
  have g3 : gap2Q k b 3≤(2*k+1+B)/4 := Nat.div_le_div_right (Nat.add_le_add_left bk _)
  have mon := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  have last2 := fitBdry_double_last_slacks top w v o p fail
  dsimp only [g] at gap
  have tall : 3*k≤2*layerW c.F (c.D-1) := by clear * - mon last2 mass ksmall;omega
  have mid : 2*gap2Q k b 2≤layerW c.F (c.D-1) := by
    dsimp [t] at spread
    clear * - midCert mon mass gap ksmall funded spread qbound
    omega
  have last : 2*k+b+1<2*layerW c.F c.D := by
    clear * - gap spread lowerCert mass funded bk
    omega
  refine ⟨tall,mid,last,?_⟩
  intro low
  rcases feeCert with small|enough
  · clear * - small gap spread funded qbound mass low
    omega
  · dsimp [e] at enough
    clear * - enough cn bk g3
    omega


/-- At intermediate degrees, a mixed terminal cell either retains its whole
capped width or saves enough on the selected component to pay the peeling fee. -/
theorem fitBdry_double_pair_middle {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (two : c.Ks.length=2) (lo : 7≤c.D) (hi : c.D≤52) :
    c.Goal := by
  by_contra fail
  rcases fitBdry_width_endpoint_or_interior top (by omega : 2≤c.D) with pure |
      ⟨A,B,U,V,src,hu,hv,eq,rx,by_,_,width⟩
  · exact fail (fitBdry_double_pair_close top w v o p two (Or.inl pure))
  have perm := List.perm_cons_erase w.hK
  have len : (c.Ks.erase w.K_star).length=1 := by rw [List.length_erase_of_mem w.hK,two]
  obtain ⟨K,one⟩ := List.length_eq_one_iff.mp len
  have mem : K∈c.Ks := List.mem_of_mem_erase (one ▸ List.mem_singleton_self _)
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let q := gap2Q k b 2
  have mass : 2*k≤c.Δ := by
    have le : k≤w.w_star := Nat.div_le_div_right (o.hK_max _ mem)
    have weight : prefixMass c.Ks=w.w_star+prefixMass (c.Ks.erase w.K_star) :=
      (perm.map (fun L=>L.card/2)).sum_eq
    rw [one] at weight
    change prefixMass c.Ks=w.w_star+(k+0) at weight
    have total : prefixMass c.Ks≤c.Δ := Nat.le_add_right ..
    omega
  have price := top.hneed_omit _ w.hK (by omega)
  rw [one] at price
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at price
  obtain ⟨tall,mid,large,narrow⟩ := pair_inputs top w v o p lo hi two one fail
  by_cases hit : q<max (countGe A U) (countGe B V)
  · exact fail (fitBdry_pair_terminal_hit_close top w v o p K mem mass price tall mid src hu hv eq rx by_ width hit)
  have a : countGe A U≤q := by omega
  have y : countGe B V≤q := by omega
  have fund := narrow (by change _<2*q;omega)
  have localBound := narrow_local mem src hu hv (by omega) rx by_ a y (width ▸ large)
  obtain ⟨e,ep,lower⟩ := fitBdry_pair_prefix top w v o p K mem mass tall mid
  apply fail (fitBdry_pair_last_mixed_close top mem ep lower hu hv eq ?_)
  omega

end Erdos561
