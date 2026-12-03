module

public import Erdos561.Gap2.CaseII.Gap2CaseIIMixedResidual

public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiCaseAHelpers
public import Erdos561.Gap2.CaseII.Gap2CaseIITrigMultiStage1

public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Use the red packing remainder as the residual family below the pivot. -/
noncomputable def redPeelBound (c : CaseIICtx) (K : Finset (Fin c.N)) (s : ℕ) : ℕ :=
  familyPeelBound c (c.F_red K) s

lemma redPeelBound_le_edges (c : CaseIICtx) {K : Finset (Fin c.N)} (hK : K ∈ c.Ks)
    (hnt : 1 ≤ exactRemQKCount c.n (K.card / 2) (bdryDef c.G c.D K) c.k 1)
    {s : ℕ} (hs2 : 2 ≤ s) (hsD : s ≤ c.D) : redPeelBound c K s ≤ c.H.edgeSet.ncard :=
  familyPeelBound_le_edges (isValidSeq_exactRemQK c.n _ _ _ hnt) c.hm (c.hS_rest K)
    (c.arrows_F_red hK) (c.targetLFam_F_red_lt hK hnt) hs2 hsD

/-- Internal edges of one selected component and the cost of its mixed residual family. -/
noncomputable def CaseIICtx.componentMixedBound (c : CaseIICtx) (K : Finset (Fin c.N)) (p : ℕ) : ℕ :=
  let w := K.card/2
  let b := bdryDef c.G c.D K
  let F := shiftFam (cappedRemQ c.n w b p) (cappedRemQ c.m w b p)
    (c.d+p) (finsetAdd c.S {0,p}) 0
  c.D*w+(c.D-b)/2+targetLFam F

/-- Color only the chosen component and leave all other edges available to
the induction hypothesis. The positive shift strictly reduces every surviving row. -/
theorem one_component_mixed_bound (c : CaseIICtx) (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (hK : K ∈ c.Ks) {p : ℕ} (hp : 1 ≤ p) :
    c.componentMixedBound K p ≤ c.G.edgeSet.ncard := by
  let w := K.card/2
  let b := bdryDef c.G c.D K
  let F := shiftFam (cappedRemQ c.n w b p) (cappedRemQ c.m w b p)
    (c.d+p) (finsetAdd c.S {0,p}) 0
  change c.D*w+(c.D-b)/2+targetLFam F ≤ c.G.edgeSet.ncard
  let d := c.d
  let S := finsetAdd c.S {0,p}
  let A := cappedRemQ c.n w b p
  let B := cappedRemQ c.m w b p
  obtain ⟨ha,ca⟩ := cappedRemQ_spec c.hn w b p hp
  obtain ⟨hb,cb⟩ := cappedRemQ_spec c.hm w b p hp
  have red (u) (hu : 1≤u) : countGe A u ≤ countGe c.n u := (ca u hu).le.trans (min_le_left ..)
  have blue (v) (hv : 1≤v) : countGe B v ≤ countGe c.m v := (cb v hv).le.trans (min_le_left ..)
  have bound (x) (hx : x ∈ S) : x ≤ d+p := by
    obtain ⟨z,hz,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hx
    exact Nat.add_le_add (c.hS z hz) (by simp only [mem_insert,mem_singleton] at hi; omega)
  let H := delIntEdgesList c.G [K]
  have boundary : ∑ x ∈ K, H.degree x ≤ b :=
    sum_degree_delIntEdgesList_le_bdryDef (List.mem_singleton_self K) (c.hcomp K hK)
  have origin : ArrowsFam c.G (shiftFam c.n c.m c.d c.S 0) := by rw [← top.hk0]; exact c.hG
  have redArrow : ArrowsFam H (shiftFam (exactRemQK c.n w b 0) c.m c.d c.S 0) := by
    have h := arrowsFam_exactRemQK_shiftFam_red c.hn c.hm c.hS origin [K]
      (List.nodup_singleton K) (List.mem_singleton_self K) ∅ (c.hodd K hK) boundary
    simpa [H,w,achievableSet,finsetAdd,deleteVertsEdges_empty] using h
  have blueArrow : ArrowsFam H (shiftFam c.n (exactRemQK c.m w b 0) c.d c.S 0) := by
    have h := arrowsFam_exactRemQK_shiftFam_blue c.hn c.hm c.hS origin [K]
      (List.nodup_singleton K) (List.mem_singleton_self K) ∅ (c.hodd K hK) boundary
    simpa [H,w,achievableSet,finsetAdd,deleteVertsEdges_empty] using h
  have arr : ArrowsFam H F :=
    arrows_mixed_endpoints c.hn c.hm c.hS hp redArrow blueArrow
  have vf : IsValidFam F := isValidFam_shiftFam ha hb _ _ _
  have row (h) (hh : 1 ≤ h) (pos : 0 < layerW F h) : layerW F h+p ≤ layerW c.F h := by
    obtain ⟨x,hx,u,v,hu,hv,sum,na,mb,eq⟩ := layerW_shiftFam_achieved_UV ha hb bound hh pos
    obtain ⟨z,hz,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hx
    have nz := c.hS z hz
    have hiP : i ≤ p := by simp only [mem_insert,mem_singleton] at hi; omega
    have rn := red u hu
    have bm := blue v hv
    change layerW F h = _ at eq
    change z+i < countGe A u at na
    change c.d+p-(z+i) < countGe B v at mb
    have low := layerW_shiftFam_ge_of_UV c.hn c.hm c.hS hz hh hu hv
      (by have := top.hk0;omega : u+v=h+c.k+1) (by omega) (by omega)
    change _ ≤ layerW c.F h at low
    change layerW F h = countGe A u + countGe B v - (c.d+p) - 1 at eq
    omega
  have strict : targetLFam F < c.L_bound := by
    rw [top.hL_eq]
    by_cases zero : targetLFam F = 0
    · obtain ⟨a,b,mem,_⟩ := top.hex_top
      exact zero ▸ targetLFam_pos_of_nonempty c.hF_val ⟨(a,b),mem⟩
    let I := Icc 1 (ellFam F 2)
    have ex : ∃ h ∈ I, 0 < layerW F h := by
      by_contra! dead
      rw [targetLFam_eq_sum_layerW vf] at zero
      exact zero (sum_eq_zero (fun h hh => by have := dead h hh; omega))
    obtain ⟨h,mem,live⟩ := ex
    have less : (∑ h ∈ I, layerW F h) < ∑ h ∈ I, layerW c.F h := by
      apply sum_lt_sum
      · intro i hi
        by_cases pos : 0 < layerW F i
        · exact (Nat.le_add_right ..).trans (row i (mem_Icc.mp hi).1 pos)
        · omega
      · exact ⟨h,mem,by have := row h (mem_Icc.mp mem).1 live;omega⟩
    rw [targetLFam_eq_sum_layerW vf]
    exact less.trans_le (sum_layerW_Icc_le_targetLFam c.hF_val _)
  have ih := c.hIH (Nat.zero_le _) ha hb bound arr strict
  have cost := delIntEdgesList_edges_sum c.G [K] (by simp)
  have edges := oddDegDComp_edges (c.hcomp K hK).toOddDegDComp
  have size : (K.card-1)/2=w := by have := c.hodd K hK;dsimp [w];omega
  change targetLFam F ≤ H.edgeSet.ncard at ih
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,edges,size] at cost
  change c.G.edgeSet.ncard = c.D*w+(c.D-b)/2+H.edgeSet.ncard at cost
  omega

/-- These residual families use the same extracted graph. -/
noncomputable def CaseIICtx.triggeredResiduals (c : CaseIICtx) (K : Finset (Fin c.N)) :=
  {c.F', c.F_red K, c.F_blue K} ∪ (Icc 1 (K.card/2)).image (c.F_mixed K)

theorem triggered_residual_bound {c : CaseIICtx} (hk : c.k = 0) {K : Finset (Fin c.N)}
    (hK : K ∈ c.Ks) (hr : 1 ≤ exactRemQKCount c.n (K.card/2) (bdryDef c.G c.D K) c.k 1)
    (hb : 1 ≤ exactRemQKCount c.m (K.card/2) (bdryDef c.G c.D K) c.k 1)
    {F : Finset (List ℕ × List ℕ)} (hF : F ∈ c.triggeredResiduals K) :
    residualEdgeBound c F ≤ c.H.edgeSet.ncard := by
  simp only [CaseIICtx.triggeredResiduals, mem_union, mem_insert, mem_singleton, mem_image] at hF
  rcases hF with (rfl | rfl | rfl) | ⟨p, hp, rfl⟩
  · exact residualEdgeBound_le_edges c.hn c.hm c.hS' c.hH_arr c.hF'_lt
  · exact residualEdgeBound_le_edges (isValidSeq_exactRemQK _ _ _ _ hr) c.hm (c.hS_rest K)
      (c.arrows_F_red hK) (c.targetLFam_F_red_lt hK hr)
  · exact residualEdgeBound_le_edges c.hn (isValidSeq_exactRemQK _ _ _ _ hb) (c.hS_rest K)
      (c.arrows_F_blue hK) (c.targetLFam_F_blue_lt hK hb)
  · exact mixed_residual_bound c hk hK (mem_Icc.mp hp).1

/-- In a half-shift of a zero-boundary component, counts from level three on
are unchanged. An available degree-two remainder keeps both low levels supported. -/
private lemma balanced_capped_counts_at {n : List ℕ} (hn : IsValidSeq n) {p e : ℕ} (hp : 1 ≤ p) (he : e ≤ 1)
    (active : 1 ≤ exactRemQKCount n (2*p+e) 0 0 1) :
    (∀ i, 1 ≤ i → countGe n i ≤ countGe (cappedRemQ n (2*p+e) 0 p) i + balancedCountLoss p e i) ∧
    (∀ i, 1 ≤ i → (i=2 → 1 ≤ exactRemQKCount n (2*p+e) 0 0 2) → p < countGe n i → p < countGe (cappedRemQ n (2*p+e) 0 p) i) := by
  obtain ⟨_,counts⟩ := cappedRemQ_spec hn (2*p+e) 0 p hp
  have qbound {i : ℕ} (h : 3 ≤ i) : gap2Q (2*p+e) 0 i ≤ p := by
    have four := (Nat.mul_le_mul_right (gap2Q (2*p+e) 0 i) (by omega : 4 ≤ i+1)).trans
      (Nat.mul_div_le (2*(2*p+e)+1+0) (i+1))
    omega
  have loss (i : ℕ) (hi : 1 ≤ i) : countGe n i ≤ exactRemQKCount n (2*p+e) 0 0 i + p + balancedCountLoss p e i := by
    by_cases inside : i ≤ n.headD 0
    · have lo := exactRemQKCount_ge_sub n (2*p+e) 0 0 (v:=i) le_rfl inside
      simp only [if_neg (by omega : ¬i ≤ 0),Nat.sub_zero] at lo
      by_cases one : i=1
      · simp only [balancedCountLoss,one,if_pos] at *
        have := min_le_left (2*p+e) (gap2Q (2*p+e) 0 1)
        omega
      by_cases two : i=2
      · subst i
        simp [balancedCountLoss,gap2Q] at lo ⊢
        omega
      · have := qbound (by omega : 3 ≤ i)
        simp only [balancedCountLoss,if_neg one,if_neg two,add_zero]
        omega
    · have zero : countGe n i = 0 := by
        by_contra! pos
        exact inside (le_headD_of_countGe_pos hn (by omega))
      omega
  constructor
  · intro i hi
    rw [counts i hi]
    have := loss i hi
    omega
  · intro i hi two raw
    rw [counts i hi]
    apply lt_min raw
    by_cases low : i ≤ 2
    · rcases (by omega : i=1 ∨ i=2) with rfl | rfl
      · omega
      · have := two rfl
        omega
    · have := loss i hi
      simp [balancedCountLoss,show i≠1 by omega,show i≠2 by omega] at this
      omega

private theorem balanced_weak_support {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {p e : ℕ} (hp : 1 ≤ p) (he : e ≤ 1)
    (redActive : 1 ≤ exactRemQKCount n (2*p+e) 0 0 2)
    (blueOne : 2*p+e < countGe m 1)
    (redTwo : exactRemQKCount m (2*p+e) 0 0 2 = 0 → p < countGe n 2) (mHead : 2 ≤ m.headD 0) :
    let x := cappedRemQ n (2*p+e) 0 p
    let y := cappedRemQ m (2*p+e) 0 p
    let M := layerW (shiftFam x y p {0,p} 0)
    (∀ i, 1 ≤ i → countGe n i ≤ countGe x i + balancedCountLoss p e i) ∧
    (∀ j, 1 ≤ j → countGe m j ≤ countGe y j + balancedCountLoss p e j) ∧
    (∀ i j, 1 ≤ i → i ≤ n.headD 0 → 1 ≤ j → j ≤ m.headD 0 →
      p < countGe n i ∨ p < countGe m j →
      countGe x i + countGe y j ≤ M (i+j-1) + p+1 ∨
        (exactRemQKCount m (2*p+e) 0 0 2 = 0 ∧ j = 2 ∧ 3 ≤ i ∧ countGe n i ≤ p ∧ countGe m 2 ≤ p + (p+1+2*e)/3)) ∧
    (∀ i, 3 ≤ i → i < n.headD 0 → countGe n (i+1)+countGe m 1 ≤ M (i+1)+(2*p+e)+1) := by
  intro x y M
  obtain ⟨vx,cx⟩ := cappedRemQ_spec hn (2*p+e) 0 p hp
  obtain ⟨vy,cy⟩ := cappedRemQ_spec hm (2*p+e) 0 p hp
  have r1 := redActive.trans (exactRemQKCount_antitone n (2*p+e) 0 0 (by decide : 1 ≤ 2))
  have b1 : 1 ≤ exactRemQKCount m (2*p+e) 0 0 1 := by
    have b := exactRemQKCount_ge_sub m (2*p+e) 0 0 (v:=1) le_rfl (by omega : 1 ≤ m.headD 0)
    simp only [Nat.sub_zero,if_neg (by decide : ¬1 ≤ 0)] at b
    have := min_le_left (2*p+e) (gap2Q (2*p+e) 0 1)
    omega
  obtain ⟨lr,pr⟩ := balanced_capped_counts_at hn hp he r1
  obtain ⟨lb,pb⟩ := balanced_capped_counts_at hm hp he b1
  have rawPos {l : List ℕ} (v : IsValidSeq l) {i : ℕ} (hi : i ≤ l.headD 0) : 0<countGe l i := by
    have head : l[0]'(isValidSeq_length_pos v) = l.headD 0 := by
      cases l with
      | nil => exact False.elim (v.1 rfl)
      | cons a as => rfl
    exact (getElem_ge_iff_lt_countGe v.2.2 (isValidSeq_length_pos v) i).mp (head ▸ hi)
  have S (z) (hz : z∈({0,p}:Finset ℕ)) : z ≤ p := by simp only [mem_insert,mem_singleton] at hz; omega
  have atRow (i j z : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hz : z∈({0,p}:Finset ℕ))
      (rx : z < countGe x i) (by' : p-z < countGe y j) :
      countGe x i + countGe y j ≤ M (i+j-1)+p+1 := by
    have eq : i+j=(i+j-1)+0+1 := by omega
    have width := layerW_shiftFam_ge_of_UV vx vy (k:=0) S hz (by omega : 1 ≤ i+j-1) hi hj eq rx by'
    change countGe x i+countGe y j-p-1 ≤ M (i+j-1) at width
    omega
  refine ⟨lr,lb,?_,?_⟩
  · intro i j hi hiA hj hjB big
    by_cases red : p < countGe n i
    · have r := pr i hi (fun _ => redActive) red
      have b : 0 < countGe y j := by change 0 < countGe (cappedRemQ m _ _ _) j; rw [cy j hj]; have := rawPos hm hjB; omega
      exact Or.inl (atRow i j p hi hj (by simp) r (by simpa only [Nat.sub_self] using b))
    have blue := big.resolve_left red
    by_cases normal : j=2 → 1 ≤ exactRemQKCount m (2*p+e) 0 0 2
    · have b := pb j hj normal blue
      have r : 0 < countGe x i := by change 0 < countGe (cappedRemQ n _ _ _) i; rw [cx i hi]; have := rawPos hn hiA; omega
      exact Or.inl (atRow i j 0 hi hj (by simp) r (by simpa only [Nat.sub_zero] using b))
    · push Not at normal
      obtain ⟨rfl,notLive⟩ := normal
      have blueTwo : exactRemQKCount m (2*p+e) 0 0 2 = 0 := by omega
      have imin : 3 ≤ i := by
        by_contra! small
        exact red ((redTwo blueTwo).trans_le (countGe_antitone_val n (by omega)))
      have mass := exactRemQKCount_ge_sub m (2*p+e) 0 0 (v:=2) le_rfl mHead
      simp [blueTwo,gap2Q] at mass
      exact Or.inr ⟨blueTwo,rfl,imin,by omega,by omega⟩
  · intro i hi lt
    have r : 0 < countGe x (i+1) := by
      change 0 < countGe (cappedRemQ n _ _ _) (i+1)
      rw [cx _ (by omega)]
      have raw : 0 < countGe n (i+1) := rawPos hn (by omega)
      omega
    have b := pb 1 le_rfl (by omega) (by omega)
    have row := atRow (i+1) 1 0 (by omega) le_rfl (by simp) r (by simpa only [Nat.sub_zero] using b)
    change countGe x (i+1)+countGe y 1 ≤ M (i+1)+p+1 at row
    have ri := lr (i+1) (by omega)
    have bi := lb 1 le_rfl
    change countGe n (i+1) ≤ countGe x (i+1) + balancedCountLoss p e (i+1) at ri
    change countGe m 1 ≤ countGe y 1 + balancedCountLoss p e 1 at bi
    simp only [balancedCountLoss,if_neg (show ¬i+1=1 by omega),if_neg (show ¬i+1=2 by omega),Nat.add_zero] at ri
    change countGe m 1 ≤ countGe y 1 + (p+e) at bi
    omega

/-- With a single unshifted source, one zero-boundary component pays the
balanced remainder at the first crossed red failure, even in a longer extraction. -/
theorem balanced_trigger_component_close (c : CaseIICtx) (top : CaseIITopData c)
    {t : ℕ} (w : TrappedWitness c t) {L : Finset (Fin c.N)} (hL : L ∈ c.Ks)
    (small : L.card/2 ≤ w.w_star) (bd : bdryDef c.G c.D L = 0)
    (topcap : layerW c.F (c.D+1) ≤ 1) (unshifted : c.d = 0)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    {r z U V : ℕ} (early : r < t) (hzr : z ∈ c.S_rest w.K_star)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (UV : U+V=r+1)
    (blue : c.d+c.Δ-z < countGe c.m V)
    (cross : U < w.u ∧ w.v < V ∨ w.u < U ∧ V < w.v) :
    c.Goal := by
  let K := w.K_star
  let W := L.card/2
  let p := W/2
  let e := W%2
  have Ws : W = 2*p+e := by dsimp only [p,e]; omega
  have hp : 1 ≤ p := by
    have := (c.hcomp _ hL).hge
    have := c.hD5
    dsimp only [W,p]
    omega
  have he : e ≤ 1 := by dsimp [e]; omega
  have source : c.S={0} := by
    obtain ⟨z,hz,_⟩ := trappedWitness_to_UV w
    ext j
    simp only [mem_singleton]
    have := c.hS z hz
    constructor
    · intro hj
      have := c.hS j hj
      omega
    · rintro rfl
      have eq : z=0 := by omega
      simpa only [eq] using hz
  let A := c.n.headD 0
  let B := c.m.headD 0
  let x := cappedRemQ c.n (2*p+e) 0 p
  let y := cappedRemQ c.m (2*p+e) 0 p
  let F := shiftFam x y p {0,p} 0
  let M := layerW F
  have orig : c.F = shiftFam c.n c.m 0 {0} 0 := by simp only [CaseIICtx.F,unshifted,source,top.hk0]
  have orig0 : c.F = {(c.n,c.m)} := orig.trans (shiftFam_zero_singleton c.hn c.hm)
  have aok : IsValidSeq x := (cappedRemQ_spec c.hn (2*p+e) 0 p hp).1
  have bok : IsValidSeq y := (cappedRemQ_spec c.hm (2*p+e) 0 p hp).1
  have fv : IsValidFam F := isValidFam_shiftFam aok bok _ _ _
  have headEq {l : List ℕ} (v : IsValidSeq l) : l[0]'(isValidSeq_length_pos v)=l.headD 0 := by
    cases l with
    | nil => exact False.elim (v.1 rfl)
    | cons _ _ => rfl
  obtain ⟨ar,br,mem,ha2,hb2,heads,_⟩ := top.hex_top
  rw [orig0,mem_singleton] at mem
  cases mem
  have headSum : A+B=c.D+2 := by
    change c.n.headD 0 + c.m.headD 0 = _
    rw [← headEq c.hn,← headEq c.hm]
    exact heads
  have uA : 1 ≤ A := by rw [headEq c.hn] at ha2; change 1 ≤ c.n.headD 0; omega
  have uB : 1 ≤ B := by rw [headEq c.hm] at hb2; change 1 ≤ c.m.headD 0; omega
  have npos : 0<countGe c.n A := (getElem_ge_iff_lt_countGe c.hn.2.2 (isValidSeq_length_pos c.hn) A).mp
    (by exact (headEq c.hn).symm.le)
  have mpos : 0<countGe c.m B := (getElem_ge_iff_lt_countGe c.hm.2.2 (isValidSeq_length_pos c.hm) B).mp
    (by exact (headEq c.hm).symm.le)
  have peak := layerW_shiftFam_ge_of_UV c.hn c.hm (S:={0}) (d:=0) (by simp) (mem_singleton_self 0)
    (h:=c.D+1) (k:=0) (by omega) uA uB (by omega) npos mpos
  change _ ≤ layerW (shiftFam c.n c.m 0 {0} 0) _ at peak
  rw [← orig] at peak
  have drest := c.Δ_eq_Δ_rest_add w.hK
  change c.Δ=c.Δ_rest K+w.w_star at drest
  have zsum := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at zsum
  obtain ⟨z₀,hz,j,jk,_,_,nx,my,_,_⟩ := trappedWitness_to_UV w
  have j0 : j=0 := by have := top.hk0; omega
  have z0 : z₀=0 := by have := c.hS z₀ hz; omega
  simp only [j0,z0,Nat.add_zero,top.hk0,Nat.sub_self,unshifted,
    Nat.zero_add] at nx my
  have xn : 2 ≤ countGe c.n w.u := by
    have h : c.X.card+2 ≤ w.x_u := w.hxu_lo
    omega
  have ym : 2 ≤ countGe c.m w.v := by
    have h : 2 ≤ w.y_v := w.hyv_lo
    omega
  have ua : w.u ≤ A := le_headD_of_countGe_pos c.hn (by omega)
  have vb : w.v ≤ B := le_headD_of_countGe_pos c.hm (by omega)
  have ut : w.u+w.v=t+1 := w.huv
  have hn3 : 3 ≤ A := by
    by_contra! small
    rw [show w.u=A by omega] at xn
    omega
  have wide : 2*p+e < countGe c.m 1 := by
    have small := c.hS_rest K z hzr
    have mono := countGe_antitone_val c.m hV
    omega
  let active := 1 ≤ exactRemQKCount c.m (2*p+e) 0 0 2
  have v3 (weak : ¬active) : 3 ≤ w.v := by
    by_contra! small
    have high : 2 ≤ V := by rcases cross with l|r <;> omega
    have bound := c.hS_rest K z hzr
    have vB : V ≤ B := le_headD_of_countGe_pos c.hm (by omega)
    have mass := exactRemQKCount_ge_sub c.m (2*p+e) 0 0 high vB
    simp only [if_neg (by omega : ¬V ≤ 0),Nat.sub_zero] at mass
    have := min_le_left (2*p+e) (gap2Q (2*p+e) 0 V)
    exact weak (by dsimp [active]; omega)
  have vless : w.v < B := by
    by_contra! small
    rw [show w.v=B by omega] at ym
    omega
  have before : t<c.D := by
    by_contra! bad
    have : w.u=A ∨ w.v=B := by omega
    rcases this with l|r
    · rw [l] at xn
      omega
    · rw [r] at ym
      omega
  have trapped := (mem_trappedLayers_iff.mp w.hhT).2
  change c.Δ + layerW c.F' t < layerW c.F t at trapped
  have inside : layerW c.F t ≤ countGe c.n w.u + countGe c.m w.v - 1 := by
    have copyY : 2 ≤ w.y_v := w.hyv_lo
    have info := w.hWh
    change layerW c.F t = (w.W₁+w.W₂+c.X.card)+(w.x_u+w.y_v-1) at info
    omega
  have liveR : 1 ≤ exactRemQKCount c.n (2*p+e) 0 0 2 := by
    have cap := exactRemQKCount_ge_sub c.n (2*p+e) 0 0 hu ua
    simp only [if_neg (show ¬ w.u ≤ 0 by omega),Nat.sub_zero] at cap
    have q : gap2Q (2*p+e) 0 w.u ≤ gap2Q w.w_star w.b_star w.u := by
      unfold gap2Q
      apply Nat.div_le_div_right
      omega
    have := min_le_right (2*p+e) (gap2Q (2*p+e) 0 w.u)
    omega
  have attained (h) (hh : h ∈ Icc 1 c.D) : ∃ i j : ℕ, 1 ≤ i ∧ i ≤ A ∧ 1 ≤ j ∧ j ≤ B ∧ i+j=h+1 ∧
      layerW c.F h ≤ countGe c.n i + countGe c.m j - 1 := by
    have hlow := (mem_Icc.mp hh).1
    have pos : 1 ≤ layerW c.F h := by
      have last := layerW_antitone_h c.F (by have := (mem_Icc.mp hh).2; omega : h ≤ c.D+1)
      omega
    rw [orig] at pos ⊢
    obtain ⟨z,hz,i,j,hi,hj,add,ni,mj,eq⟩ := layerW_shiftFam_achieved_UV c.hn c.hm (S:={0}) (d:=0)
      (by simp) hlow pos
    exact ⟨i,j,hi,le_headD_of_countGe_pos c.hn (by omega),hj,le_headD_of_countGe_pos c.hm (by omega),
      by omega,by omega⟩
  have redTwo (dead : exactRemQKCount c.m (2*p+e) 0 0 2 = 0) : p < countGe c.n 2 := by
    have ge := exactRemQKCount_ge_sub c.m (2*p+e) 0 0 (v:=2) (by omega : 2 ≤ w.v) vb
    simp only [if_neg (show ¬ w.v ≤ 0 by omega),Nat.sub_zero] at ge
    have low := v3 (by dsimp [active]; omega)
    have vmul := (Nat.mul_le_mul_right (gap2Q (2*p+e) 0 w.v) (by omega : 4 ≤ w.v+1)).trans
      (Nat.mul_div_le (2*(2*p+e)+1+0) (w.v+1))
    have mono := countGe_antitone_val c.n hu
    omega
  obtain ⟨left,right,support,alternate⟩ := balanced_weak_support c.hn c.hm hp he liveR wide redTwo (by omega)
  have all := @sum_balanced_widths active p e A B c.D t hp he headSum hn3 (by omega)
    (fun neg => by have := v3 neg; omega) (by rcases cross with l|r <;> omega) before
    (countGe c.n) (countGe c.m) (countGe x) (countGe y) (layerW c.F) M (by omega) (by omega) topcap (by omega)
    attained ⟨w.u,w.v,hu,ua,hv,vb,ut,inside,v3⟩ left right (fun _ _ _ => countGe_antitone_val c.n)
    (fun _ => wide) (fun i j hi hiA hj hjB big => by
      rcases support i j hi hiA hj hjB big with row | ⟨dead,rest⟩
      · exact Or.inl row
      · exact Or.inr ⟨(by dsimp only [active];omega),rest⟩) (fun _ => alternate)
  have bound := sum_layerW_Icc_le_targetLFam fv (c.D+1)
  change (∑ h ∈ Icc 1 (c.D+1), M h) ≤ targetLFam F at bound
  have physical := one_component_mixed_bound c top hL hp
  unfold CaseIICtx.componentMixedBound at physical
  change c.D*W+(c.D-bdryDef c.G c.D L)/2+targetLFam (shiftFam
    (cappedRemQ c.n W (bdryDef c.G c.D L) p) (cappedRemQ c.m W (bdryDef c.G c.D L) p)
    (c.d+p) (finsetAdd c.S {0,p}) 0) ≤ c.G.edgeSet.ncard at physical
  have full : finsetAdd ({0} : Finset ℕ) {0,p}={0,p} := by simp [finsetAdd]
  rw [bd,unshifted,source,full,Nat.sub_zero,zero_add,Ws] at physical
  change c.D*(2*p+e)+c.D/2+targetLFam F ≤ c.G.edgeSet.ncard at physical
  have even := (c.hcomp L hL).hb_par
  rw [bd,Nat.sub_zero] at even
  have dim := c.hD5
  apply top.goal_iff.mpr
  rw [targetLFam_eq_sum_layerW c.hF_val,top.hell]
  omega

/-- A bounded witness at or above the fifth height pays the next skip, for any
red residual that dominates the lower prefix. -/
theorem red_close_bounded_ge5 {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬ HasFitBdry c)
    {K : Finset (Fin c.N)} (hK : K ∈ c.Ks)
    (hnt : 1 ≤ exactRemQKCount c.n (K.card / 2) (bdryDef c.G c.D K) c.k 1)
    {M : ℕ} (hm : 4 ≤ M) (hd : M + 2 ≤ c.D)
    (low : ∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ + layerW (c.F_red K) h)
    (z : TrappedWitness c (M + 1)) (nt : IsNoTrigBounded z) : c.Goal := by
  have hu := nt.1
  have hv := nt.2.1
  have huv := z.huv
  have anti : layerW c.F (M+2) ≤ layerW c.F (M+1) :=
    layerW_shiftFam_antitone c.hn c.hm c.hS (by omega) (by omega)
  have high (h : ℕ) (hh : h ∈ Icc (M+3) c.D) : HasTauBound c h :=
    trig_all_hasTauBound c noFit (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega, (mem_Icc.mp hh).2⟩)
  by_cases even : Even (z.u-1) ∧ Even (z.v-1)
  · let α := fun h ↦ if hh : h ∈ Icc (M+3) c.D then (high h hh).choose else z.u-1
    let β := fun h ↦ if hh : h ∈ Icc (M+3) c.D then (high h hh).choose_spec.choose else z.v-1
    let gain := fun h ↦ if h = M+1 then layerW c.F h-c.Δ else 0
    refine remRed_close_skip_one_surp c hK hnt (M := M) (s := M+2) (by omega) (by omega) hd
      (fun _ ↦ 0) gain low α β ?_ ?_ ?_
    · intro h hh
      have he : h = M+1 := by have := mem_Icc.mp hh; omega
      subst h
      have outside : M+1 ∉ Icc (M+3) c.D := by simp only [mem_Icc]; omega
      simp only [α, β, gain, dif_neg outside, if_pos rfl]
      exact ⟨by omega, Or.inr (Or.inr even), noTrig_ge5_surp_ge_E top (by omega) z nt⟩
    · intro h hh
      have ne : h ≠ M+1 := by have := (mem_Icc.mp hh).1; omega
      simpa only [α, β, gain, dif_pos hh, if_neg ne, add_zero] using
        (high h hh).choose_spec.choose_spec
    · simp only [gain, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_Icc]
      simp only [show M+2-1=M+1 by omega, le_refl, and_self, ↓reduceIte, add_zero]
      omega
  · refine remRed_close_topTau_skip_allM_exp c hK hnt (M := M) (s := M+2)
      (α₀ := z.u-1) (β₀ := z.v-1) (by omega) le_rfl hd (by omega) (by omega) (by omega)
      (fun _ ↦ 0) low (fun h hh => by have := mem_Icc.mp hh; omega) (fun _ ↦ 0) high ?_
    simp only [Finset.sum_const_zero, add_zero]
    by_cases hm4 : M = 4
    · subst M
      obtain ⟨hone, hp⟩ := bounded_skip_payment_five top z nt even
      have hh : 3 ≤ 4 ∧ (z.u-1=1 ∨ z.v-1=1) := ⟨by decide, by omega⟩
      rw [if_pos hh, show Nat.log 2 4 = 2 by decide]
      change layerW c.F 6 ≤ layerW c.F 5 at anti
      change layerW c.F 5 + layerW c.F 6 + 3 ≤ _
      omega
    · rcases bounded_skip_payment_ge6 top (by omega) z nt even with ⟨hone, hp⟩ | ⟨hu3, hv3, hm7, hp⟩
      · rw [if_pos (show 3 ≤ M ∧ (z.u-1=1 ∨ z.v-1=1) by omega)]
        have hl := Nat.log_lt_self 2 (x := M/2) (by omega)
        rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ M)]
        omega
      · rw [if_neg (show ¬ (3 ≤ M ∧ (z.u-1=1 ∨ z.v-1=1)) by omega)]
        have hl : Nat.log 2 M ≤ 2 :=
          (Nat.log_mono_right hm7).trans (by decide : Nat.log 2 7 ≤ 2)
        omega

/-- At height four the split boundary estimates pay the unit slack if a later
layer supplies at least one ninth of the witness half-size, up to rounding. -/
private lemma bounded_four_payment {c : CaseIICtx} (top : CaseIITopData c)
    (z : TrappedWitness c 4) (nt : IsNoTrigBounded z)
    (T : ℕ) (credit : z.w_star ≤ 9*T+1) :
    layerW c.F 4 + (layerW c.F 4-c.Δ+1-c.Bonus-T) ≤
      c.Δ + tauAB c.H (z.u-1) (z.v-1) := by
  obtain ⟨G, bR, bB, split, hG, _, hE, paid | failed⟩ :=
    w4_smart_bRB_or_fail top z nt (layerW c.F 4-c.Δ+1-c.Bonus-T)
  · exact paid
  · have hb : 3*z.b_star+2 ≤ 2*z.w_star := (hK_bounds_3b_add2_le c z.hK).1
    have hw : 3 ≤ z.w_star := (c.hK_bounds z.hK).2.2.1
    have hg : z.b_star ≤ 6*G+1 := by omega
    have bon := c.hBonus_pos
    unfold PairFail23 at failed
    rcases failed with h|h|h|h|h|h|h|h|h <;> omega

private lemma red_close_bounded_four_before_trigger {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t : ℕ} (w : TrappedWitness c t)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (later : 4 < t) (gap : c.Δ + layerW (c.F_red w.K_star) 4 < layerW c.F 4)
    (z : TrappedWitness c 4) (nt : IsNoTrigBounded z)
    (size : z.w_star ≤ w.w_star)
    (low : ∀ h ∈ Icc 1 3, layerW c.F h ≤ c.Δ + layerW (c.F_red w.K_star) h) : c.Goal := by
  let T := w.w_star - gap2Q w.w_star w.b_star w.u
  have qsmall : (2*w.w_star+1+noTrigBCap w.b_star w.u w.v)/(w.u+1) ≤ gap2Q w.w_star w.b_star w.u := by
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap
    split_ifs <;> omega
  have ht := (witness_multi_triggered_red w hu hv (qsmall.trans_lt red)).1
  have hτ : layerW c.F t + T ≤ c.Δ + tauAB c.H (w.u-1) (w.v-1) := by
    dsimp only [T]
    omega
  have hc : z.w_star ≤ 9*T+1 := by
    have q := (gap2Q_anti w.w_star w.b_star hu)
    have qb := gap2Q_mul_le w.w_star w.b_star 2
    have hb : 3*w.b_star+2 ≤ 2*w.w_star := (hK_bounds_3b_add2_le c w.hK).1
    change z.w_star ≤ 9*(w.w_star-gap2Q w.w_star w.b_star w.u)+1
    omega
  have pay := bounded_four_payment top z nt T hc
  have hu' := nt.1
  have hv' := nt.2.1
  have sum := z.huv
  have htD := w.hh_bounds.2
  have hnt := (triggered_k0_Fred_bounds c top.hk0 w.hK w rfl hu hv red).1
  refine remRed_close_topTau_skip_alpha1 c w.hK hnt (M := 3) (s := 5)
    (α₀ := z.u-1) (β₀ := z.v-1) (h_t := 1) (S_rem := 0)
    le_rfl le_rfl (by omega) (by omega) (by omega) le_rfl (by decide) low
    (low 1 (by decide)) (fun h hh => by have := mem_Icc.mp hh; omega) (fun h => if h=t then T else 0) ?_ ?_
  · intro h hh
    by_cases eq : h=t
    · subst h
      exact ⟨w.u-1, w.v-1, by have := w.huv; omega, by simpa using hτ⟩
    · simp only [eq]
      exact trig_all_hasTauBound c noFit
        (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega, (mem_Icc.mp hh).2⟩)
  · change layerW c.F 4 + layerW c.F 5 + 1 ≤ _
    by_cases afterFive : 6 ≤ t
    · have hmem : t ∈ Icc (5+1) c.D := mem_Icc.mpr ⟨afterFive, htD⟩
      simp only [add_zero, Finset.sum_ite_eq', hmem, ↓reduceIte]
      have anti : layerW c.F 5 ≤ layerW c.F 4 :=
        layerW_shiftFam_antitone c.hn c.hm c.hS (by decide : 1 ≤ 4) (by decide : 4 ≤ 5)
      omega
    · have atFive : t = 5 := by omega
      subst t
      have split := w.huv
      have carry := fred_layerW_ge_of_u_le c top.hk0 w.hK w rfl hu red
        (show w.u ≤ 4 by omega) (by decide : 4 ≤ 5)
      change layerW c.F 5 + T ≤ c.Δ + layerW (c.F_red w.K_star) 4 at carry
      simp only [add_zero, Finset.sum_ite_eq', show 5 ∉ Icc (5+1) c.D by simp, ↓reduceIte]
      omega

/-- A bounded witness at any earlier red-remainder failure closes the whole case.
At adjacent heights four and five the red remainder already records the trigger
surplus at height four, so the deficiency there pays for skipping height five. -/
theorem red_close_of_bounded_early {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t r : ℕ} (w : TrappedWitness c t)
    (maximal : ∀ L ∈ c.Ks, L.card ≤ w.K_star.card)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (earlier : r < t) (gap : c.Δ + layerW (c.F_red w.K_star) r < layerW c.F r)
    (low : ∀ h ∈ Icc 1 (r-1), layerW c.F h ≤ c.Δ + layerW (c.F_red w.K_star) h)
    (z : TrappedWitness c r) (nt : IsNoTrigBounded z) : c.Goal := by
  by_cases high : 5 ≤ r
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hnt := (triggered_k0_Fred_bounds c top.hk0 w.hK w rfl hu hv red).1
    exact red_close_bounded_ge5 top noFit w.hK hnt (by omega)
      (by have := w.hh_bounds.2; omega) (by simpa using low) z nt
  · obtain ⟨z', hK, _, _, huz, hvz, _⟩ :=
      trappedWitness_transfer_to_larger_K z w.hK (maximal _ z.hK)
    have cross := (fred_trapped_witness_u_ne c top.hk0 w.hK w rfl hu hv red gap z' hK).2
    rw [huz, hvz] at cross
    have r4 : r = 4 := by have := nt.1; have := nt.2.1; have := z.huv; omega
    subst r
    exact red_close_bounded_four_before_trigger top noFit w hu hv red earlier gap z nt
      (Nat.div_le_div_right (maximal _ z.hK)) low

/-- Two triggered witnesses on the same component pay the first failed layer
when their three packing quotients and the peel cost fit the two half-sizes. -/
theorem crossed_early_payment {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t r : ℕ} (w : TrappedWitness c t) (z : TrappedWitness c r)
    (same : z.K_star = w.K_star) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (zu : 2 ≤ z.u) (zv : 2 ≤ z.v) (blue : gap2Q z.w_star z.b_star z.v < z.y_v)
    (earlier : r < t) (gap : c.Δ + layerW (c.F_red w.K_star) r < layerW c.F r)
    (low : ∀ h ∈ Icc 1 (r-1), layerW c.F h ≤ c.Δ + layerW (c.F_red w.K_star) h)
    (budget : gap2Q w.w_star w.b_star z.u + gap2Q w.w_star w.b_star z.v +
      gap2Q w.w_star w.b_star w.u + Nat.log 2 (r-1) + 1 ≤ 2*w.w_star+c.Bonus) : c.Goal := by
  have sizes : z.w_star = w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) same
  have defects : z.b_star = w.b_star := congrArg (bdryDef c.G c.D) same
  have xu : z.x_u ≤ gap2Q z.w_star z.b_star z.u := by
    by_contra! a
    have h := fred_layerW_ge_of_u_le c top.hk0 z.hK z rfl zu a
      (show z.u ≤ r by have := z.huv; omega) (le_refl r)
    rw [same] at h
    omega
  have redC := witness_multi_triggered_red w hu hv (htrig := by
    apply lt_of_le_of_lt _ red; apply Nat.div_le_div_right; apply Nat.add_le_add_left
    unfold noTrigBCap; split_ifs <;> omega)
  have blueC := witness_multi_triggered_blue z zu zv (htrig := by
    apply lt_of_le_of_lt _ blue; apply Nat.div_le_div_right; apply Nat.add_le_add_left
    unfold noTrigBCap; split_ifs <;> omega)
  let T := w.w_star - gap2Q w.w_star w.b_star w.u
  have credit {b u v : ℕ} : (2*w.w_star+1+noTrigBCap b u v)/(u+1) ≤ gap2Q w.w_star b u := by
    apply Nat.div_le_div_right; apply Nat.add_le_add_left
    unfold noTrigBCap; split_ifs <;> omega
  have htau : layerW c.F t + T ≤ c.Δ + tauAB c.H (w.u-1) (w.v-1) := by
    have h := redC.1; have := credit (b := w.b_star) (u := w.u) (v := w.v)
    dsimp [T]; omega
  have bcap : (2*z.w_star+1+noTrigBCap z.b_star z.u z.v)/(z.v+1) ≤ gap2Q z.w_star z.b_star z.v := by
    apply Nat.div_le_div_right; apply Nat.add_le_add_left
    unfold noTrigBCap; split_ifs <;> omega
  have hz := blueC.1
  have wz := z.hWh_sub_Δ.1
  have yz : z.y_v ≤ z.w_star := (trappedWitness_xy_le_wstar top.hk0 z).2
  rw [sizes, defects] at bcap xu
  rw [sizes, defects] at hz
  rw [sizes] at wz yz
  have ze : layerW c.F r + 1 ≤ c.Δ + gap2Q w.w_star w.b_star z.u := by
    have pos := z.hWh_sub_Δ.2
    omega
  have zp : layerW c.F r + w.w_star ≤ c.Δ + tauAB c.H (z.u-1) (z.v-1) + gap2Q w.w_star w.b_star z.v := by omega
  have td := w.hh_bounds.2
  have zr := z.huv
  obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hnt := (triggered_k0_Fred_bounds c top.hk0 w.hK w rfl hu hv red).1
  refine remRed_close_topTau_skip_allM_exp c w.hK hnt (M := M) (s := M+2)
    (α₀ := z.u-1) (β₀ := z.v-1) (by omega) le_rfl (by omega)
    (by omega) (by omega) (by omega) (fun _ => 0) (by simpa using low)
    (fun h hh => by have := mem_Icc.mp hh; omega) (fun h => if h=t then T else 0) ?_ ?_
  · intro h hh
    by_cases eq : h=t
    · subst h; exact ⟨w.u-1,w.v-1,by have := w.huv; omega, by simpa using htau⟩
    · obtain ⟨a,b,sm,pa⟩ := trig_all_hasTauBound c noFit
        (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega, (mem_Icc.mp hh).2⟩ : h ∈ Icc 2 c.D)
      exact ⟨a,b,sm, by simpa [eq] using pa⟩
  · simp only [Finset.sum_const_zero, add_zero, Finset.sum_ite_eq']
    change _ + Nat.log 2 M + 1 ≤ _ at budget
    have pen : (if 3 ≤ M ∧ (z.u - 1 = 1 ∨ z.v - 1 = 1) then 0 else 1) ≤ 1 := by split_ifs <;> decide
    by_cases later : M+3 ≤ t
    · rw [if_pos (mem_Icc.mpr ⟨later,td⟩)]
      have anti : layerW c.F (M+2) ≤ layerW c.F (M+1) :=
        layerW_shiftFam_antitone c.hn c.hm c.hS (by omega : 1 ≤ M+1) (by omega : M+1 ≤ M+2)
      change layerW c.F (M+1) + 1 ≤ _ at ze
      change layerW c.F (M+1) + w.w_star ≤ _ at zp
      dsimp only [T]
      omega
    · have eq : t = M+2 := by omega
      subst t
      have h := fred_layerW_ge_of_u_le c top.hk0 w.hK w rfl hu red
        (show w.u ≤ M+1 by have := w.huv; omega) (by omega : M+1 ≤ M+2)
      change layerW c.F (M+1) + 1 ≤ _ at ze
      change layerW c.F (M+1) + w.w_star ≤ _ at zp
      change c.Δ + layerW (c.F_red w.K_star) (M+1) < layerW c.F (M+1) at gap
      rw [if_neg (show M+2 ∉ Icc (M+2+1) c.D by simp only [mem_Icc]; omega)]
      omega

set_option maxHeartbeats 6000000 in
private theorem smallcredit {r W b i j k B : ℕ}
    (r4 : 4 ≤ r) (r11 : r ≤ 11) (rb : r+1 ≤ 2*W) (defect : 3*b+2 ≤ 2*W)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (split : i+j=r+1)
    (cross : i=2 → 4 ≤ k) (extra : b ≤ B) (hb : 1 ≤ B) (hb2 : b≠0 → 2 ≤ B)
    (skip : W+B+2 ≤ gap2Q W b k + gap2Q W b i) :
    gap2Q W b i + gap2Q W b j + gap2Q W b k + Nat.log 2 (r-1) + 1 ≤ 2*W+B := by
  let C := 2*W+1+b
  change W+B+2 ≤ C/(k+1) + C/(i+1) at skip
  change C/(i+1) + C/(j+1) + C/(k+1) + Nat.log 2 (r-1) + 1 ≤ 2*W+B
  have k3 : C/(k+1) ≤ C/3 := Nat.div_le_div_left (by omega) (by omega)
  have k5 (eq : i=2) : C/(k+1) ≤ C/5 := Nat.div_le_div_left (by have := cross eq; omega) (by omega)
  have jit : j = r+1-i := by omega
  subst j
  have it : i ≤ r-1 := by omega
  have lg : Nat.log 2 (r-1) = if r ≤ 4 then 1 else if r ≤ 8 then 2 else 3 := by
    interval_cases r <;> decide
  rw [lg]
  clear lg
  interval_cases r <;> interval_cases i <;>
    first | omega | (
      try have kh := k5 rfl
      norm_num at *
      dsimp [C] at *
      omega)

private lemma red_trigger_defect_surplus {c : CaseIICtx} (top : CaseIITopData c)
    {t : ℕ} (w : TrappedWitness c t) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) :
    layerW c.F t + (w.w_star + (w.b_star+4)/6 - gap2Q w.w_star w.b_star w.u) ≤
      c.Δ + tauAB c.H (w.u-1) (w.v-1) := by
  obtain ⟨GR, GB, bR, bB, bd, credit, _, bank, _⟩ := witness_multi_smart_bRB_full top w hu hv
  have cap : (2*w.w_star+1+bR)/(w.u+1) ≤ gap2Q w.w_star w.b_star w.u :=
    Nat.div_le_div_right (by omega)
  have boost := bank 0 (Nat.zero_le _) (by have h : 2 ≤ w.y_v := w.hyv_lo; omega)
    (by simp only [Nat.sub_zero]; omega)
  simp only [Nat.sub_zero] at boost
  omega

private theorem tau_le_its_layer {N a b k : ℕ} (H : SimpleGraph (Fin N)) (sum : a+b=k) :
    tauAB H a b ≤ layerT H k := by
  have cap : a ∈ Icc 0 k := mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
  have le := Finset.le_sup (f:=fun i => tauAB H i (k-i)) cap
  rw [show k-a=b by omega] at le
  exact le

/-- The lower family and upper hitting numbers may each contribute some of the pivot's width. -/
private theorem close_paid_pivot {c : CaseIICtx} {R : Finset (List ℕ × List ℕ)}
    {s low high : ℕ} (s2 : 2 ≤ s) (sD : s ≤ c.D)
    (peel : familyPeelBound c R s ≤ c.H.edgeSet.ncard)
    (pre : (∑ h ∈ Icc 1 (s-1), layerW c.F h) + low ≤
      (s-1)*c.Δ + ∑ h ∈ Icc 1 (s-1), layerW R h)
    (post : (∑ h ∈ Icc (s+1) c.D, layerW c.F h) + high ≤
      (c.D-s)*c.Δ + ∑ h ∈ Icc (s+1) c.D, layerT c.H (h-1))
    (pay : layerW c.F s ≤ c.Δ+c.Bonus+low+high) : c.Goal := by
  have larger : (∑ h ∈ Icc 1 (s-1), layerW R h) ≤
      ∑ h ∈ Icc 1 (s-1), max (layerW R h) (layerT c.H (s-1)) :=
    sum_le_sum (fun _ _ => le_max_left ..)
  unfold familyPeelBound at peel
  have graph := c.he_tot
  change c.D*c.Δ + c.E_const + c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard at graph
  have reserve : c.Bonus+c.need=c.E_const := Nat.sub_add_cancel ((Nat.le_add_right _ _).trans c.hneed)
  have mult : (s-1)*c.Δ+c.Δ+(c.D-s)*c.Δ=c.D*c.Δ := by
    rw [← Nat.succ_mul,show (s-1).succ=s by omega,← Nat.add_mul, Nat.add_sub_of_le sD]
  unfold CaseIICtx.Goal
  rw [sum_Icc_split_at sD]
  have first := Finset.sum_Icc_succ_top (f:=layerW c.F) (a:=1) (b:=s-1) (by omega)
  rw [show s-1+1=s by omega] at first
  rw [first]
  omega

private theorem paid_suffix_with_donor {c : CaseIICtx} (noFit : ¬ HasFitBdry c)
    {s j credit : ℕ} (s1 : 1 ≤ s) (sj : s < j) (jD : j ≤ c.D)
    (donor : layerW c.F j + credit ≤ c.Δ + layerT c.H (j-1)) :
    (∑ h ∈ Icc (s+1) c.D, layerW c.F h) + credit ≤
      (c.D-s)*c.Δ + ∑ h ∈ Icc (s+1) c.D, layerT c.H (h-1) := by
  let tail := Icc (s+1) c.D
  have member : j ∈ tail := mem_Icc.mpr ⟨sj,jD⟩
  have high (h) (hh : h∈tail) : layerW c.F h + (if h=j then credit else 0) ≤ c.Δ+layerT c.H (h-1) := by
    by_cases same : h=j
    · simpa [same] using donor
    · rw [if_neg same,add_zero]
      have h2 := (mem_Icc.mp hh).1
      obtain ⟨a,b,split,le⟩ := trig_all_hasTauBound c noFit (mem_Icc.mpr ⟨by omega,(mem_Icc.mp hh).2⟩)
      exact le.trans (Nat.add_le_add_left (tau_le_its_layer c.H split) _)
  have total := sum_le_sum high
  simp only [sum_add_distrib,sum_ite_eq',if_pos member,sum_const,nsmul_eq_mul] at total
  have card : tail.card = c.D-s := by simp only [tail,Nat.card_Icc];omega
  rwa [card] at total

private theorem triggered_close_of_paid_prefix {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t s : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) {R : Finset (List ℕ × List ℕ)}
    (s2 : 2≤s) (st : s<t) (peel : familyPeelBound c R s ≤ c.H.edgeSet.ncard)
    (prefixSum : (∑ h∈Icc 1 (s-1), layerW c.F h) ≤ (s-1)*c.Δ+∑ h∈Icc 1 (s-1), layerW R h)
    (eligible : layerW c.F s+gap2Q w.w_star w.b_star w.u ≤ c.Δ+w.w_star+c.Bonus+(w.b_star+4)/6) :
    c.Goal := by
  let gain := w.w_star+(w.b_star+4)/6-gap2Q w.w_star w.b_star w.u
  have donor : layerW c.F t+gain ≤ c.Δ+layerT c.H (t-1) :=
    (red_trigger_defect_surplus top w hu hv red).trans (Nat.add_le_add_left
      (tau_le_its_layer c.H (by have := w.huv;omega)) _)
  exact close_paid_pivot (low:=0) (high:=gain) s2 (st.le.trans w.hh_bounds.2) peel
    (by simpa using prefixSum)
    (paid_suffix_with_donor noFit (by omega) st w.hh_bounds.2 donor) (by dsimp only [gain];omega)

/-- Spend the additional component packing credit at the trigger to skip an earlier
layer. This payment works for every kind of first red failure. -/
theorem red_close_of_early_defect_credit {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t r : ℕ} (w : TrappedWitness c t)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (r2 : 2 ≤ r) (earlier : r < t)
    (low : ∀ h ∈ Icc 1 (r-1), layerW c.F h ≤ c.Δ + layerW (c.F_red w.K_star) h)
    (paid : layerW c.F r + gap2Q w.w_star w.b_star w.u ≤
      c.Δ + w.w_star + c.Bonus + (w.b_star+4)/6) : c.Goal := by
  have hnt := (triggered_k0_Fred_bounds c top.hk0 w.hK w rfl hu hv red).1
  apply triggered_close_of_paid_prefix top noFit w hu hv red r2 earlier
    (redPeelBound_le_edges c w.hK hnt r2 (earlier.le.trans w.hh_bounds.2)) _ paid
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_id] using
    sum_le_sum low

set_option maxHeartbeats 4000000 in
private theorem interior_credit_above_eleven {r W b i j k B : ℕ} (r12 : 12 ≤ r)
    (rW : r+1 ≤ 2*W) (defect : 3*b+2 ≤ 2*W) (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (sum : i+j=r+1) (cross : i=2 → 4 ≤ k) (hb : 1 ≤ B) (hb2 : b≠0 → 2≤B)
    (skip : W+B+2+(b+4)/6 ≤ gap2Q W b k + gap2Q W b i) :
    gap2Q W b i + gap2Q W b j + gap2Q W b k + Nat.log 2 (r-1) + 1 ≤ 2*W+B := by
  have qb (n a : ℕ) (h : a ≤ n+1) : a*gap2Q W b n ≤ 2*W+1+b :=
    (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le ..)
  have qk := qb k 3 (by omega)
  have small : i ≤ 10 := by
    by_contra! large
    have qi := qb i 12 (by omega)
    omega
  have hj3 : 3 ≤ j := by omega
  by_cases big : 32 ≤ r
  · have qj := qb j 24 (by omega)
    have lg : Nat.log 2 (r-1) ≤ (r-1)/8+2 := by
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ r-1),
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ (r-1)/2),
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ (r-1)/2/2)]
      have := Nat.log_lt_self 2 (x := (r-1)/2/2/2) (by omega)
      omega
    by_cases eq : i=2
    · have qi := qb i 3 (by omega)
      have qk' := qb k 5 (by have := cross eq; omega)
      omega
    · have qi := qb i 4 (by omega)
      omega
  · have qk5 (eq : i=2) := qb k 5 (by have := cross eq; omega)
    have fact (low cost : ℕ) (hr : low ≤ r) (log : Nat.log 2 (r-1) ≤ cost)
        (est : gap2Q W b i + gap2Q W b (low+1-i) + gap2Q W b k + cost + 1 ≤ 2*W+B) :
        gap2Q W b i + gap2Q W b j + gap2Q W b k + Nat.log 2 (r-1) + 1 ≤ 2*W+B := by
      have mono := gap2Q_anti W b (by omega : low+1-i ≤ j)
      omega
    by_cases lo : r≤16
    · apply fact 12 3 r12 ((Nat.log_mono_right (by omega : r-1 ≤ 15)).trans (by decide))
      interval_cases i <;> (
        try have extra := qk5 rfl
        norm_num [gap2Q] at *
        omega)
    · apply fact 17 4 (by omega) ((Nat.log_mono_right (by omega : r-1 ≤ 31)).trans (by decide))
      interval_cases i <;> (
        try have extra := qk5 rfl
        norm_num [gap2Q] at *
        omega)

/-- If the early cut has any interior witness, two one-color trigger bounds
settle it whenever the component defect is covered by the extraction bonus,
or the cut lies at height 12 or higher. -/
theorem red_close_of_interior_early {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t r : ℕ} (w : TrappedWitness c t)
    (maximal : ∀ L ∈ c.Ks, L.card ≤ w.K_star.card)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (earlier : r < t) (gap : c.Δ + layerW (c.F_red w.K_star) r < layerW c.F r)
    (low : ∀ h ∈ Icc 1 (r-1), layerW c.F h ≤ c.Δ + layerW (c.F_red w.K_star) h)
    (_short : c.Δ + (w.w_star - (2*w.w_star+1+noTrigBCap w.b_star w.u w.v)/(w.u+1)) +
      c.Bonus < layerW c.F r)
    (z₀ : TrappedWitness c r) (intR : 2 ≤ z₀.u) (intB : 2 ≤ z₀.v)
    (regime : w.b_star ≤ c.Bonus ∨ 12 ≤ r) : c.Goal := by
  obtain ⟨z,same,_,_,hzu,hzv,_⟩ := trappedWitness_transfer_to_larger_K z₀ w.hK (maximal _ z₀.hK)
  have zu : 2 ≤ z.u := hzu ▸ intR
  have zv : 2 ≤ z.v := hzv ▸ intB
  by_cases bounded : IsNoTrigBounded z
  · exact red_close_of_bounded_early top noFit w maximal hu hv red earlier gap low z bounded
  have sizes : z.w_star = w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) same
  have defects : z.b_star = w.b_star := congrArg (bdryDef c.G c.D) same
  have xu : z.x_u ≤ gap2Q z.w_star z.b_star z.u := by
    by_contra! bigger
    have f := fred_layerW_ge_of_u_le c top.hk0 z.hK z rfl zu bigger (by have := z.huv; omega : z.u ≤ r) le_rfl
    rw [same] at f
    omega
  have blue : gap2Q z.w_star z.b_star z.v < z.y_v := by
    by_contra! small
    exact bounded ⟨zu,zv,xu,small⟩
  by_cases paid : layerW c.F r + gap2Q w.w_star w.b_star w.u ≤
      c.Δ + w.w_star + c.Bonus + (w.b_star+4)/6
  · exact red_close_of_early_defect_credit top noFit w hu hv red z.hh_bounds.1 earlier low paid
  apply crossed_early_payment top noFit w z same hu hv red zu zv blue earlier gap low
  have card := w.hK_card
  have Dbound := (c.hcomp _ w.hK).hge
  have defb := (hK_bounds_3b_add2_le c w.hK).1
  have rD := w.hh_bounds.2
  have split := z.huv
  have split' := w.huv
  have nonDom := (fred_trapped_witness_u_ne c top.hk0 w.hK w rfl hu hv red gap z same).2
  have atFour : 4 ≤ r := by omega
  have other : z.u=2 → 4 ≤ w.u := by
    intro eq
    have ne := (fred_trapped_witness_u_ne c top.hk0 w.hK w rfl hu hv red gap z same).1
    omega
  have wz := z.hWh_sub_Δ.1
  have yz := (trappedWitness_xy_le_wstar top.hk0 z).2
  rw [sizes,defects] at xu
  rw [sizes] at wz yz
  have rb : r+1 ≤ 2*w.w_star := by omega
  have two (pos : w.b_star≠0) : 2 ≤ c.Bonus :=
    bonus_ge2_of_bdry_pos c top w.hK (by change 1 ≤ w.b_star; omega)
  by_cases height : 12 ≤ r
  · exact interior_credit_above_eleven height rb defb zu zv hu split other c.hBonus_pos two (by omega)
  · exact smallcredit atFour (by omega) rb defb zu zv hu split other (regime.resolve_right height)
      c.hBonus_pos two (by omega)

/-- Sufficient numerical ranges for the two boundary packing quotients. -/
theorem boundary_early_quotients {W b r u B : ℕ}
    (defect : 3*b+2 ≤ 2*W) (u2 : 2 ≤ u)
    (range : (7 ≤ r ∧ 3 ≤ u) ∨ (5 ≤ r ∧ 4 ≤ u) ∨
      (b ≤ 2*B+2 ∧ (5 ≤ r ∨ 3 ≤ r ∧ 3 ≤ u))) :
    gap2Q W b r + gap2Q W b u ≤ W + B + 1 := by
  have qbound (i j : ℕ) (h : j ≤ i+1) : j*gap2Q W b i ≤ 2*W+1+b :=
    (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le ..)
  rcases range with ⟨h,k⟩ | ⟨h,k⟩ | ⟨d, h | ⟨h,k⟩⟩
  · have hr := qbound r 8 (by omega)
    have hu := qbound u 4 (by omega)
    omega
  · have hr := qbound r 6 (by omega)
    have hu := qbound u 5 (by omega)
    omega
  · have hr := qbound r 6 (by omega)
    have hu := qbound u 3 (by omega)
    omega
  · have hr := qbound r 4 (by omega)
    have hu := qbound u 4 (by omega)
    omega

private lemma first_width_blue_matching {c : CaseIICtx} (top : CaseIITopData c)
    {z : ℕ} (hz : z ∈ c.S') (red : z < c.n.length) (blue : c.d+c.Δ-z < c.m.length) :
    layerW c.F 1 + 1 ≤ c.Δ + matchingNum c.H + (c.n.length-z) :=
  (first_width_matching top hz red blue).trans (Nat.add_le_add_left (min_le_left ..) _)

private lemma red_close_two_matching_credits {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t r : ℕ} (w : TrappedWitness c t)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (r2 : 2 ≤ r) (rD : r ≤ c.D) (separate : r ≠ t) {R a b : ℕ} (ab : a+b=r-1)
    (early : layerW c.F r + R ≤ c.Δ + tauAB c.H a b)
    (paid : layerW c.F 1 + gap2Q w.w_star w.b_star w.u ≤
      c.Δ + matchingNum c.H + c.Bonus + w.w_star + (w.b_star+4)/6 + R) : c.Goal := by
  let T := w.w_star + (w.b_star+4)/6 - gap2Q w.w_star w.b_star w.u
  have es := red_trigger_defect_surplus top w hu hv red
  have td := w.hh_bounds.2
  apply caseII_close_matching_surplus (fun h => (if h=r then R else 0)+(if h=t then T else 0))
  · intro h hh
    by_cases eq : h=r
    · subst h
      simpa [separate] using
        (show ∃ a b, a+b=r-1 ∧ layerW c.F r+R ≤ c.Δ+tauAB c.H a b from ⟨a,b,ab,early⟩)
    by_cases atT : h=t
    · subst h
      simpa [eq,T] using (show ∃ a b, a+b=t-1 ∧ layerW c.F t+T ≤ c.Δ+tauAB c.H a b from
        ⟨w.u-1,w.v-1,by have := w.huv; omega,es⟩)
    · simpa [eq,atT,HasTauBound] using trig_all_hasTauBound c noFit hh
  · simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (mem_Icc.mpr ⟨r2,rD⟩),
      if_pos (mem_Icc.mpr ⟨(by have := w.huv; omega : 2 ≤ t),td⟩), T]
    omega

/-- At an untrapped early cut, the red sequence members below the red threshold
are the only loss when its shifted blue forest supplies the matching number. -/
theorem red_close_untrapped_short_stars {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t r : ℕ} (w : TrappedWitness c t)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (high : 11 ≤ r) (earlier : r < t) {z U V : ℕ} (hz : z ∈ c.S_rest w.K_star)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (sum : U+V=r+1)
    (redFit : z < countGe c.n U) (blueFit : c.d+c.Δ-z < countGe c.m V)
    (cut : layerW c.F r - c.Δ ≤ countGe c.n U + countGe c.m V - (c.d+c.Δ) - 1)
    (cap : countGe c.n U - z ≤ if U=1 then w.w_star else gap2Q w.w_star w.b_star U)
    (few : c.n.length-countGe c.n U ≤ (if z+w.w_star < c.n.length then w.w_star else 0) +
      (if V=1 then 0 else w.w_star/5)) : c.Goal := by
  let W := w.w_star
  let d := w.b_star
  let B := c.Bonus
  let g := (d+4)/6
  let q := gap2Q W d
  have defect : 3*d+2 ≤ 2*W := (hK_bounds_3b_add2_le c w.hK).1
  have qmul (i a : ℕ) (h : a ≤ i+1) : a*q i ≤ 2*W+1+d :=
    (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le ..)
  have qt := qmul w.u 3 (by omega)
  have H1 := countGe_antitone_val c.n hU
  have H2 := countGe_antitone_val c.m hV
  rw [countGe_one_eq_length c.hn] at H1
  rw [countGe_one_eq_length c.hm] at H2
  let extra := if z+W < c.n.length then W else 0
  have match1 : layerW c.F 1 + 1 ≤ c.Δ + matchingNum c.H + (c.n.length-z-extra) := by
    by_cases extended : z+W < c.n.length
    · have hzW : z+W ∈ c.S' := (c.mem_S'_iff_S_rest w.hK _).mpr (Or.inr ⟨z,hz,rfl⟩)
      have m := first_width_blue_matching top hzW extended (by omega)
      simp only [extra,if_pos extended]
      omega
    · simpa only [extra,if_neg extended,Nat.sub_zero] using
        first_width_blue_matching top (s_rest_mem_S' hz) (by omega) (by omega)
  have bon : 1 ≤ B := c.hBonus_pos
  have bon2 : d ≠ 0 → 2 ≤ B := fun h => bonus_ge2_of_bdry_pos c top w.hK (by change 1 ≤ d; omega)
  change countGe c.n U - z ≤ if U=1 then W else q U at cap
  change c.n.length-countGe c.n U ≤ extra + (if V=1 then 0 else W/5) at few
  have long : q r+q w.u ≤ W+B+g+1 := by
    have qr := qmul r 12 (by omega)
    dsimp only [g]
    omega
  by_cases onlyR : U=1
  · subst U
    have eqV : V=r := by omega
    subst V
    simp only [↓reduceIte,countGe_one_eq_length c.hn] at cap
    have ear := fred_notT_U1_zo_surp top.hk0 w.hK (by omega : 4≤r) hz redFit blueFit cut
    apply red_close_two_matching_credits top noFit w hu hv red (by omega) (earlier.le.trans w.hh_bounds.2) (by omega) (by omega : 0+(r-1)=r-1) ear
    change layerW c.F 1 + q w.u ≤ c.Δ + matchingNum c.H + B + W + g + (W-q r)
    omega
  rw [if_neg onlyR] at cap
  by_cases onlyB : V=1
  · have eqU : U=r := by omega
    subst U
    rw [if_pos onlyB] at few
    obtain ⟨a,b,ab,ear⟩ := trig_all_hasTauBound c noFit
      (mem_Icc.mpr ⟨(by omega : 2 ≤ r),lt_of_lt_of_le earlier w.hh_bounds.2 |>.le⟩)
    apply red_close_two_matching_credits top noFit w hu hv red (by omega) (earlier.le.trans w.hh_bounds.2) (by omega) ab (R:=0) (by simpa using ear)
    change layerW c.F 1 + q w.u ≤ c.Δ + matchingNum c.H + B + W + g + 0
    omega
  rw [if_neg onlyB] at few
  obtain ⟨G,credit,ear,_,_⟩ := s_rest_blue_pack_surp c top w.hK hz (by omega : 2≤U) (by omega : 2≤V) sum redFit blueFit cut
  change d=0 ∨ d≤6*G+1 at credit
  have mix : q U + q V + q w.u + W/5 ≤ 2*W+B+g+G+1 := by
    dsimp only [g]
    rcases le_total U V with h | h
    · by_cases eq : U=2
      · have qU := qmul U 3 (by omega)
        have qV := qmul V 11 (by omega)
        omega
      · have qU := qmul U 4 (by omega)
        have qV := qmul V 7 (by omega)
        omega
    · by_cases eq : V=2
      · have qV := qmul V 3 (by omega)
        have qU := qmul U 11 (by omega)
        omega
      · have qV := qmul V 4 (by omega)
        have qU := qmul U 7 (by omega)
        omega
  apply red_close_two_matching_credits top noFit w hu hv red (by omega) (earlier.le.trans w.hh_bounds.2) (by omega)
    (by omega : U-1+(V-1)=r-1) ear
  change layerW c.F 1 + q w.u ≤ c.Δ + matchingNum c.H + B + W + g + (W+G-q V)
  omega

/-- A witness with a unit blue coordinate charges the missing first width to
the unused blue slots in its component. -/
private lemma unit_blue_matching {c : CaseIICtx} (top : CaseIITopData c) {r : ℕ}
    (z : TrappedWitness c r) (unit : z.v = 1) :
    layerW c.F 1 + z.b'.length ≤ c.Δ + matchingNum c.H + z.w_star + 1 := by
  have first := fitBdry_k0_W1_le z top.hk0
  have len : z.b'.length ≤ z.w_star := by
    have upper := (trappedWitness_xy_le_wstar top.hk0 z).2
    simpa only [TrappedWitness.y_v,unit,countGe_one_eq_length z.hb'] using upper
  by_cases le : z.a'.length ≤ matchingNum c.H
  · omega
  have small : matchingNum c.H < z.a'.length := by omega
  have vol := (nu_vertex_isolation_symm z.ha z.hb z.hArr z.hK z.hKs₁ (X := c.X)
    (isValidSeq_length_pos z.hb') small).1
  change excessSum z.b' + 2*z.b'.length + z.a'.length ≤ z.K_star.card + 1 + matchingNum c.H at vol
  rw [z.hK_card] at vol
  omega

private lemma unit_red_matching {c : CaseIICtx} (top : CaseIITopData c) {s : ℕ}
    (z : TrappedWitness c s) (unit : z.u = 1) :
    layerW c.F 1 + z.x_u ≤ c.Δ + matchingNum c.H + z.w_star + 1 := by
  have first := fitBdry_k0_W1_le z top.hk0
  have len := (trappedWitness_xy_le_wstar top.hk0 z).1
  have eq : z.x_u=z.a'.length := by simp [TrappedWitness.x_u,unit,countGe_one_eq_length z.ha']
  rw [eq] at len ⊢
  by_cases le : z.b'.length ≤ matchingNum c.H
  · omega
  have small : matchingNum c.H < z.b'.length := by omega
  have vol := (nu_vertex_isolation z.ha z.hb z.hArr z.hK z.hKs₁ (X := c.X)
    (isValidSeq_length_pos z.ha') small).1
  change excessSum z.a' + 2*z.a'.length + z.b'.length ≤ z.K_star.card + 1 + matchingNum c.H at vol
  rw [z.hK_card] at vol
  omega

/-- A unit-side trapped row can be skipped using the red trigger's surplus,
or its contribution to the matching already pays the first width. -/
private theorem unit_row_sharp_credit_or_goal {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬ HasFitBdry c)
    {t s : ℕ} (w : TrappedWitness c t) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) (sz : 2 ≤ s) (ne : s ≠ t)
    (maximal : ∀ L ∈ c.Ks, L.card ≤ w.K_star.card)
    (z₀ : TrappedWitness c s) (unit : z₀.u=1 ∨ z₀.v=1) :
    layerW c.F s + 1 + w.w_star + c.Bonus + (w.b_star+4)/6 ≤
      c.Δ + gap2Q w.w_star w.b_star s + gap2Q w.w_star w.b_star w.u ∨ c.Goal := by
  by_cases affordable : layerW c.F s + 1 + w.w_star + c.Bonus + (w.b_star+4)/6 ≤
      c.Δ + gap2Q w.w_star w.b_star s + gap2Q w.w_star w.b_star w.u
  · exact Or.inl affordable
  right
  obtain ⟨z,same,_,_,zu,zv,_⟩ := trappedWitness_transfer_to_larger_K z₀ w.hK (maximal _ z₀.hK)
  have sizes : z.w_star = w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) same
  have defs : z.b_star = w.b_star := congrArg (bdryDef c.G c.D) same
  have eq := z.hWh_sub_Δ.1
  have pos := z.hWh_sub_Δ.2
  obtain ⟨xcap,ycap⟩ := trappedWitness_xy_le_wstar top.hk0 z
  rw [sizes] at xcap ycap eq
  let R := w.w_star-gap2Q w.w_star w.b_star s
  have pay (unitN other : ℕ) (otherCap : other ≤ w.w_star)
      (sum : unitN + other = z.x_u + z.y_v)
      (match1 : layerW c.F 1 + unitN ≤ c.Δ + matchingNum c.H + w.w_star + 1)
      (row : gap2Q w.w_star w.b_star s < other → ∃ a b, a+b=s-1 ∧
        layerW c.F s + R ≤ c.Δ + tauAB c.H a b) : c.Goal := by
    by_cases large : gap2Q w.w_star w.b_star s < other
    · obtain ⟨a,b,add,hit⟩ := row large
      apply red_close_two_matching_credits top noFit w hu hv red (by omega) z.hh_bounds.2 ne add hit
      dsimp only [R]
      omega
    · obtain ⟨a,b,add,hit⟩ := trig_all_hasTauBound c noFit (mem_Icc.mpr z.hh_bounds)
      apply red_close_two_matching_credits top noFit w hu hv red (by omega) z.hh_bounds.2 ne (R:=0) add
        (by simpa using hit)
      omega
  rcases unit with one | one
  · have one' : z.u=1 := zu.trans one
    have match1 := unit_red_matching top z one'
    rw [sizes] at match1
    apply pay z.x_u z.y_v ycap rfl match1
    intro big
    have hit := bdry_y_gt_q_zo_surp z one' (by simpa [sizes,defs,gap2Q] using big)
    exact ⟨0,s-1,by omega,by simpa [R,gap2Q,sizes,defs] using hit⟩
  · have one' : z.v=1 := zv.trans one
    have match1 := unit_blue_matching top z one'
    have e : z.y_v = z.b'.length := by simp [TrappedWitness.y_v,one',countGe_one_eq_length z.hb']
    rw [sizes,←e] at match1
    apply pay z.y_v z.x_u xcap (Nat.add_comm ..) match1
    intro big
    have hit := bdry_x_gt_q_zo_surp z one' (by simpa [sizes,defs,gap2Q] using big)
    exact ⟨s-1,0,by omega,by simpa [R,gap2Q,sizes,defs] using hit⟩

/-- A boundary row is small enough to skip whenever matching alone has not settled the case. -/
private theorem unit_row_credit_or_goal {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬ HasFitBdry c)
    {t s : ℕ} (w : TrappedWitness c t) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) (ne : s ≠ t)
    (maximal : ∀ L ∈ c.Ks, L.card ≤ w.K_star.card)
    (z : TrappedWitness c s) (unit : z.u=1 ∨ z.v=1) :
    layerW c.F s + gap2Q w.w_star w.b_star w.u ≤
      c.Δ + w.w_star + c.Bonus + (w.b_star+4)/6 ∨ c.Goal := by
  rcases unit_row_sharp_credit_or_goal top noFit w hu hv red z.hh_bounds.1 ne maximal z unit with bound | done
  · left
    have bonus := top.hbdry_bonus _ w.hK
    change w.b_star ≤ c.Bonus at bonus
    have qb (i : ℕ) (hi : 2 ≤ i) : 3 * gap2Q w.w_star w.b_star i ≤ 2*w.w_star+1+w.b_star :=
      (Nat.mul_le_mul_right _ (by omega : 3 ≤ i + 1)).trans (Nat.mul_div_le ..)
    have := qb s z.hh_bounds.1
    have := qb w.u hu
    omega
  · exact Or.inr done

/-- Except at heights three and four with a degree-two original trigger,
a second unit-side trapped row settles the case using the matching number. -/
private theorem large_unit_row_closes {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬ HasFitBdry c)
    {t s : ℕ} (w : TrappedWitness c t) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) (sz : 3 ≤ s) (ne : s ≠ t)
    (maximal : ∀ L ∈ c.Ks, L.card ≤ w.K_star.card)
    (z : TrappedWitness c s) (unit : z.u=1 ∨ z.v=1) (high : 5 ≤ s ∨ 3 ≤ w.u) : c.Goal := by
  rcases unit_row_sharp_credit_or_goal top noFit w hu hv red (by omega) ne maximal z unit with bound | done
  · have bonus := top.hbdry_bonus _ w.hK
    change w.b_star ≤ c.Bonus at bonus
    have pos := (mem_trappedLayers_iff.mp z.hhT).2
    change c.Δ + layerW c.F' s < layerW c.F s at pos
    have mul (i a : ℕ) (le : a ≤ i+1) : a*gap2Q w.w_star w.b_star i ≤ 2*w.w_star+1+w.b_star :=
      (Nat.mul_le_mul_right _ le).trans (Nat.mul_div_le ..)
    rcases high with big | big
    · have := mul s 6 (by omega)
      have := mul w.u 3 (by omega)
      omega
    · have := mul s 4 (by omega)
      have := mul w.u 4 (by omega)
      omega
  · exact done


set_option linter.unusedVariables false in
/-- The two one-color packing surpluses pay a singleton-side first failure. -/
theorem red_close_of_boundary_early {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t r : ℕ} (w : TrappedWitness c t)
    (maximal : ∀ L ∈ c.Ks, L.card ≤ w.K_star.card)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (earlier : r < t) (gap : c.Δ + layerW (c.F_red w.K_star) r < layerW c.F r)
    (low : ∀ h ∈ Icc 1 (r-1), layerW c.F h ≤ c.Δ + layerW (c.F_red w.K_star) h)
    (short : c.Δ + (w.w_star - (2*w.w_star+1+noTrigBCap w.b_star w.u w.v)/(w.u+1)) +
      c.Bonus < layerW c.F r)
    (z₀ : TrappedWitness c r) (bdry : z₀.u = 1 ∨ z₀.v = 1)
    (range : gap2Q w.w_star w.b_star r + gap2Q w.w_star w.b_star w.u ≤ w.w_star + c.Bonus + 1 ∨
      11 ≤ r) :
    c.Goal := by
  exact (unit_row_credit_or_goal top noFit w hu hv red (by omega) maximal z₀ bdry).elim
    (red_close_of_early_defect_credit top noFit w hu hv red z₀.hh_bounds.1 earlier low) id

/-- A first failure of the red remainder below its trigger closes Case II
whenever the same height is trapped by the ordinary extraction. -/
theorem red_close_of_trapped_first_failure {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t r : ℕ} (w : TrappedWitness c t)
    (maximal : ∀ L ∈ c.Ks, L.card ≤ w.K_star.card) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) (hrlo : min w.u w.v + 1 ≤ r)
    (hr : r < t) (gap : c.Δ + layerW (c.F_red w.K_star) r < layerW c.F r)
    (low : ∀ h ∈ Icc 1 (r-1), layerW c.F h ≤ c.Δ + layerW (c.F_red w.K_star) h)
    (skip : c.Δ + (w.w_star - (2*w.w_star+1+noTrigBCap w.b_star w.u w.v)/(w.u+1)) +
      c.Bonus < layerW c.F r) (inside : r ∈ c.T) : c.Goal := by
  let z := c.witness_of_mem_T inside
  have credit : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  by_cases unit : z.u = 1 ∨ z.v = 1
  · exact (unit_row_credit_or_goal top noFit w hu hv red (by omega) maximal z unit).elim
      (red_close_of_early_defect_credit top noFit w hu hv red (by omega) hr low) id
  · exact red_close_of_interior_early top noFit w maximal hu hv red hr gap low skip z
      (by have := z.hu1; omega) (by have := z.hv1; omega) (Or.inl credit)

/-- Every split that supports a failed red layer crosses a coordinate of the trigger.
Both residual lists at the trigger offset realize its entire lower rectangle. -/
theorem red_failure_support_crosses {c : CaseIICtx} {t r U V : ℕ} (k : c.k = 0)
    (w : TrappedWitness c t) (hu : 2 ≤ w.u) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (before : r < t) (hU : 1 ≤ U) (hV : 1 ≤ V) (add : U+V=r+1)
    (row : layerW c.F r-c.Δ ≤ countGe c.n U+countGe c.m V-(c.d+c.Δ)-1)
    (gap : c.Δ+layerW (c.F_red w.K_star) r < layerW c.F r) :
    U < w.u ∧ w.v < V ∨ w.u < U ∧ V < w.v := by
  obtain ⟨x,hx,j,hj,_,_,_,_,na,mb⟩ := trappedWitness_to_UV w
  have jj : j=0 := by omega
  subst j
  simp only [k,add_zero,Nat.sub_zero] at na mb
  have sum := w.huv
  have X : 2 ≤ w.x_u := by have f := w.hxu_lo; change _+2 ≤ w.x_u at f; omega
  have Y : 2 ≤ w.y_v := w.hyv_lo
  have rest := c.Δ_eq_Δ_rest_add w.hK
  have all := w.hsumΔ
  change w.W₁ + w.w_star + w.W₂ + c.X.card = c.Δ at all
  change c.Δ = c.Δ_rest w.K_star + w.w_star at rest
  have hp := c.hS x hx
  let z := x+w.W₁
  have inRest : z ∈ c.S_rest w.K_star := by
    apply mem_finsetAdd_iff.mpr ⟨x,hx,w.W₁,?_,rfl⟩
    apply mem_achievableSet_iff.mpr ⟨w.Ks₁,?_,0,Nat.zero_le _,by simp [TrappedWitness.W₁]⟩
    intro K hK
    exact List.mem_toFinset.mpr ((c.hnd.mem_erase_iff).mpr
      ⟨(Finset.mem_erase.mp (w.hKs₁ hK)).1, List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hK)).2⟩)
  have cz := c.hS_rest w.K_star z inRest
  have tall := exactRemQKCount_ge_sub c.n w.w_star w.b_star c.k (v:=w.u) (j:=w.u) le_rfl
    (le_headD_of_countGe_pos c.hn (by omega))
  rw [k,Nat.sub_zero,if_neg (by omega : ¬w.u≤0)] at tall
  have rpos : z < exactRemQKCount c.n w.w_star w.b_star c.k w.u := by rw [k]; dsimp only [z]; omega
  have bpos : c.d+c.Δ_rest w.K_star-z < countGe c.m w.v := by dsimp only [z];omega
  by_contra! bad
  have ud : U≤w.u := by omega
  have vd : V≤w.v := by omega
  have rr := rpos.trans_le (exactRemQKCount_antitone c.n w.w_star w.b_star c.k ud)
  have bb := bpos.trans_le (countGe_antitone_val c.m vd)
  have dom := F_red_dominates_UV c w.hK inRest rr bb (h:=r) (by omega) hU hV (by omega) le_rfl le_rfl
  rcases lt_or_ge (c.d+c.Δ+1) (countGe c.n U+countGe c.m V) with h|h <;> omega

set_option maxHeartbeats 2000000 in
/-- If the original blue sequence has few stars below the failed height, then a tall blue
star at the supporting offset gives a second hitting-number surplus. If none survives,
the red matching pays for the missing blue stars. -/
theorem red_close_untrapped_blue_at {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t r : ℕ} (w : TrappedWitness c t)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (r2 : 2 ≤ r) (earlier : r < t) (gap : c.Δ+layerW (c.F_red w.K_star) r < layerW c.F r)
    (credit : w.b_star ≤ c.Bonus) {z U V : ℕ} (hz : z ∈ c.S_rest w.K_star)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (add : U+V=r+1)
    (hA : z < countGe c.n U) (hB : c.d+c.Δ-z < countGe c.m V)
    (bound : layerW c.F r-c.Δ ≤ countGe c.n U+countGe c.m V-(c.d+c.Δ)-1)
    (cap : countGe c.n U-z ≤ if U=1 then w.w_star else gap2Q w.w_star w.b_star U)
    (hmt : 1 ≤ exactRemQKCount c.m w.w_star w.b_star c.k 1)
    (blueDom : layerW c.F r+(if V=1 then 0 else w.w_star-gap2Q w.w_star w.b_star V) ≤
      c.Δ+layerW (c.F_blue w.K_star) r)
    (few : U=1 ∨ c.m.length-countGe c.m r ≤ w.w_star/3) : c.Goal := by
  have hr : r ∈ Icc 2 c.D := mem_Icc.mpr ⟨r2,earlier.le.trans w.hh_bounds.2⟩
  have cross := red_failure_support_crosses top.hk0 w hu red earlier hU hV add bound gap
  have total := w.huv
  have r3 : 3 ≤ r := by rcases cross with x|x <;> omega
  let W := w.w_star
  let b := w.b_star
  let q := gap2Q W b
  let B := c.Bonus
  let g := (b+4)/6
  have geom : 3*b+2 ≤ 2*W := (hK_bounds_3b_add2_le c w.hK).1
  have bon : 1 ≤ B := c.hBonus_pos
  have qmul (i j : ℕ) (h : j ≤ i+1) : j*q i ≤ 2*W+1+b := (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le ..)
  have qt := qmul w.u 3 (by omega)
  change b ≤ B at credit
  have qr := qmul r 4 (by omega)
  have nz : z < c.n.length := hA.trans_le (List.length_filter_le ..)
  have mz : c.d+c.Δ-z < c.m.length := hB.trans_le (List.length_filter_le ..)
  have zs := c.hS' z (s_rest_mem_S' hz)
  have nu := first_width_matching top (s_rest_mem_S' hz) nz mz
  have enough (R) {a b' : ℕ} (s : a+b'=r-1)
      (row : layerW c.F r+R ≤ c.Δ+tauAB c.H a b')
      (paid : layerW c.F 1+q w.u ≤ c.Δ+matchingNum c.H+B+W+g+R) : c.Goal :=
    red_close_two_matching_credits top noFit w hu hv red (by omega) (earlier.le.trans w.hh_bounds.2) (by omega) s row paid
  change countGe c.n U-z ≤ if U=1 then W else q U at cap
  by_cases one : U=1
  · subst U
    have vr : V=r := by omega
    subst V
    rw [if_pos rfl,countGe_one_eq_length c.hn] at cap
    have u3 : 3 ≤ w.u := by rcases cross with x|x <;> omega
    have qt4 := qmul w.u 4 (by omega)
    rw [if_neg (by omega : ¬r=1)] at blueDom
    have pos : 1 ≤ layerW (c.F_blue w.K_star) r := by have := gap; omega
    obtain ⟨a,b',eq,row⟩ := layerW_le_tauAB_of_arrowsFam
      (isValidFam_shiftFam c.hn (isValidSeq_exactRemQK _ _ _ _ hmt) _ _ _) (c.arrows_F_blue w.hK) r2 pos
    change layerW (c.F_blue w.K_star) r ≤ tauAB c.H a b' at row
    apply enough (W-q r) eq (blueDom.trans (Nat.add_le_add_left row _))
    dsimp only [g]
    omega
  rw [if_neg one] at cap
  have few := few.resolve_left one
  change c.m.length-countGe c.m r ≤ W/3 at few
  have mix : 6*(q U+q r+q w.u) ≤ 5*(2*W+1+b) := by
    by_cases u3 : 3 ≤ w.u
    · have a := qmul w.u 4 (by omega)
      have b := qmul U 3 (by omega)
      omega
    · have three : 3 ≤ U := by rcases cross with x|x <;> omega
      have a := qmul U 4 (by omega)
      omega
  by_cases tall : c.d+c.Δ-z < countGe c.m r
  · have hs := c.hS_rest w.K_star z hz
    have rest := c.Δ_eq_Δ_rest_add w.hK
    change c.Δ = c.Δ_rest w.K_star + W at rest
    have mass := exactRemQKCount_ge_sub c.m W b c.k (v:=r) (j:=r) le_rfl
      (le_headD_of_countGe_pos c.hm (by omega))
    rw [top.hk0,if_neg (by omega : ¬ r≤0),Nat.sub_zero] at mass
    have br : c.d+c.Δ_rest w.K_star-z < exactRemQKCount c.m W b c.k r := by rw [top.hk0]; omega
    have dom := F_blue_dominates_UV c w.hK hz (U₀:=1) (V₀:=r)
      (by simpa [countGe_one_eq_length c.hn] using nz) br (h:=r) (by omega) le_rfl (by omega : 1 ≤ r)
      (by rw [top.hk0]; omega) le_rfl le_rfl
    rw [top.hk0,if_neg (by omega : ¬ r≤0),Nat.sub_zero,countGe_one_eq_length c.hn] at dom
    change c.n.length+countGe c.m r+(W-min W (q r)) ≤ c.d+c.Δ+1+layerW (c.F_blue w.K_star) r at dom
    have pos : 1 ≤ layerW (c.F_blue w.K_star) r := by omega
    obtain ⟨a,b',eq,row⟩ := layerW_le_tauAB_of_arrowsFam
      (isValidFam_shiftFam c.hn (isValidSeq_exactRemQK _ _ _ _ hmt) _ _ _) (c.arrows_F_blue w.hK)
      (by omega : 2 ≤ r) pos
    change layerW (c.F_blue w.K_star) r ≤ tauAB c.H a b' at row
    have redLen : countGe c.n U ≤ c.n.length := List.length_filter_le ..
    have qW : q r ≤ W := by omega
    rw [min_eq_right qW] at dom
    have smallB : countGe c.m V ≤ c.m.length := List.length_filter_le ..
    apply enough (tauAB c.H a b' + c.Δ - layerW c.F r) eq (by omega)
    dsimp only [g]
    omega
  · obtain ⟨a,b',eq,row⟩ := trig_all_hasTauBound c noFit hr
    apply enough 0 eq (by simpa using row)
    dsimp only [g]
    omega

/-- A source with only a short forest on one side leaves a large matching after
all components are assigned to the opposite side. The trigger pays the missing stars. -/
private theorem triggered_close_of_small_rest_source {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t : ℕ} (w : TrappedWitness c t)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    {x : ℕ} (hx : x∈c.S_rest w.K_star) (rn : x<c.n.length) (bm : c.d+c.Δ_rest w.K_star-x<c.m.length)
    (short : min (c.n.length-x) (c.m.length-(c.d+c.Δ_rest w.K_star-x)) + gap2Q w.w_star w.b_star w.u ≤
      1+c.Bonus+w.w_star+(w.b_star+4)/6) : c.Goal := by
  let T := w.w_star+(w.b_star+4)/6-gap2Q w.w_star w.b_star w.u
  have high := red_trigger_defect_surplus top w hu hv red
  have tI : t∈Icc 2 c.D := mem_Icc.mpr w.hh_bounds
  apply caseII_close_matching_surplus (fun h => if h=t then T else 0)
  · intro h hh
    by_cases eq : h=t
    · subst h
      exact ⟨w.u-1,w.v-1,by have := w.huv; omega,by simpa [T] using high⟩
    · simpa only [if_neg eq, Nat.add_zero, HasTauBound] using trig_all_hasTauBound c noFit hh
  rw [Finset.sum_ite_eq',if_pos tI]
  have xd := c.hS_rest w.K_star x hx
  have budget := c.Δ_eq_Δ_rest_add w.hK
  change c.Δ=c.Δ_rest w.K_star+w.w_star at budget
  have len : layerW c.F 1 ≤ c.n.length+c.m.length-c.d-1 := by
    by_cases positive : 1 ≤ layerW c.F 1
    · obtain ⟨j,_,U,V,hu,hv,sum,_,_,eq⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS le_rfl positive
      rw [top.hk0] at sum
      simpa only [CaseIICtx.F,show U=1 by omega,show V=1 by omega,countGe_one_eq_length c.hn,
        countGe_one_eq_length c.hm] using eq.le
    · omega
  have small : min (c.n.length-x) (c.m.length-(c.d+c.Δ_rest w.K_star-x)) ≤ 1+c.Bonus+T := by dsimp only [T];omega
  obtain a|b := le_total (c.n.length-x) (c.m.length-(c.d+c.Δ_rest w.K_star-x))
  · rw [min_eq_left a] at small
    by_cases live : c.d+c.Δ-x<c.m.length
    · have inside : x∈c.S' := (c.mem_S'_iff_S_rest w.hK x).mpr (Or.inl hx)
      have matching := first_width_matching top inside rn live
      have := min_le_left (c.n.length-x) (c.m.length-(c.d+c.Δ-x))
      omega
    · omega
  · rw [min_eq_right b] at small
    by_cases live : x+w.w_star<c.n.length
    · have inside : x+w.w_star∈c.S' := (c.mem_S'_iff_S_rest w.hK _).mpr (Or.inr ⟨x,hx,rfl⟩)
      have blue : c.d+c.Δ-(x+w.w_star)=c.d+c.Δ_rest w.K_star-x := by omega
      have matching := first_width_matching top inside live (by simpa only [blue] using bm)
      rw [blue] at matching
      have := min_le_right (c.n.length-(x+w.w_star)) (c.m.length-(c.d+c.Δ_rest w.K_star-x))
      omega
    · omega

private lemma capped_q2_loss {n : List ℕ} (hn : IsValidSeq n) {W b p i : ℕ}
    (hp : 1 ≤ p) (pW : p ≤ W) (q2 : min W (gap2Q W b 2) ≤ p) (hi : 1 ≤ i) :
    countGe n i ≤ countGe (cappedRemQ n W b p) i + (if i=1 then W-p else 0) := by
  have spec := (cappedRemQ_spec hn W b p hp).2 i hi
  by_cases alive : 0<countGe n i
  · have raw := exactRemQKCount_ge_sub n W b 0 (v:=i) le_rfl (le_headD_of_countGe_pos hn alive)
    simp only [if_neg (by omega : ¬ i ≤ 0),Nat.sub_zero] at raw
    by_cases first : i=1
    · have := min_le_left W (gap2Q W b i)
      rw [spec,if_pos first]
      omega
    · have q := gap2Q_anti W b (by omega : 2 ≤ i)
      have := min_le_min_left W q
      rw [spec,if_neg first]
      omega
  · omega

/-- The degree-two capped family retains the ordinary extraction on every positive layer.
Only the first layer can lose an additional W-p. -/
theorem mixed_retains_extraction {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (hK : K ∈ c.Ks) {p : ℕ} (hp : 1 ≤ p) (pW : p ≤ K.card/2)
    (q2 : min (K.card/2) (gap2Q (K.card/2) (bdryDef c.G c.D K) 2) ≤ p)
    (deep : ∀ z∈c.S_rest K, z<c.n.length → c.d+c.Δ_rest K-z<c.m.length →
      K.card/2-p < min (c.n.length-z) (c.m.length-(c.d+c.Δ_rest K-z))) {h : ℕ} (hh : 1 ≤ h) :
    layerW c.F' h ≤ layerW (c.F_mixed K p) h + (if h=1 then K.card/2-p else 0) := by
  let W := K.card/2
  let b := bdryDef c.G c.D K
  let dn := c.d+c.Δ_rest K
  let a := cappedRemQ c.n W b p
  let d := cappedRemQ c.m W b p
  have va : IsValidSeq a := (cappedRemQ_spec c.hn W b p hp).1
  have vd : IsValidSeq d := (cappedRemQ_spec c.hm W b p hp).1
  have cap (z) (hz : z∈finsetAdd (c.S_rest K) {0,p}) : z≤dn+p := by
    obtain ⟨y,hy,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hz
    have := c.hS_rest K y hy
    simp only [mem_insert,mem_singleton] at hj
    dsimp only [dn];omega
  by_cases positive : 0 < layerW c.F' h
  · obtain ⟨z,hz,U,V,hU,hV,uv,na,mb,eq⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS' hh positive
    rw [top.hk0] at uv
    change layerW c.F' h = _ at eq
    have nk := capped_q2_loss c.hn hp pW q2 hU
    have mk := capped_q2_loss c.hm hp pW q2 hV
    change countGe c.n U ≤ countGe a U+(if U=1 then W-p else 0) at nk
    change countGe c.m V ≤ countGe d V+(if V=1 then W-p else 0) at mk
    have nlen : countGe c.n U ≤ c.n.length := List.length_filter_le ..
    have mlen : countGe c.m V ≤ c.m.length := List.length_filter_le ..
    have budget := c.Δ_eq_Δ_rest_add hK
    have fin : c.d+c.Δ=dn+W := by dsimp only [dn,W];omega
    rw [fin] at mb eq
    have nr (y) (_hy : y < c.n.length) (de : W-p < c.n.length-y) (n : y<countGe c.n U) : y<countGe a U := by
      by_cases one : U=1
      · rw [if_pos one,one,countGe_one_eq_length c.hn] at nk
        rw [one]
        omega
      · simp only [if_neg one,Nat.add_zero] at nk
        omega
    have mr (y) (_hy : y < c.m.length) (de : W-p < c.m.length-y) (n : y<countGe c.m V) : y<countGe d V := by
      by_cases one : V=1
      · rw [if_pos one,one,countGe_one_eq_length c.hm] at mk
        rw [one]
        omega
      · simp only [if_neg one,Nat.add_zero] at mk
        omega
    have cost : (if U=1 then W-p else 0)+(if V=1 then W-p else 0) ≤
        W-p+(if h=1 then W-p else 0) := by split_ifs <;> omega
    have pay (j) (mem : j∈finsetAdd (c.S_rest K) {0,p}) (hn : j<countGe a U) (hm : dn+p-j<countGe d V) :=
      layerW_shiftFam_ge_of_UV va vd (k:=0) cap mem hh hU hV (by omega : U+V=h+0+1) hn hm
    rcases (c.mem_S'_iff_S_rest hK z).mp hz with hz | ⟨y,hy,rfl⟩
    · have bound : z ≤ dn := c.hS_rest K z hz
      have big := deep z hz (by omega) (by change dn-z<c.m.length;omega)
      change W-p<min (c.n.length-z) (c.m.length-(dn-z)) at big
      have x := nr z (by omega) (by omega) na
      have m := pay z (mem_finsetAdd_iff.mpr ⟨z,hz,0,by simp,by omega⟩) x (by split_ifs at mk <;> omega)
      change countGe a U+countGe d V-(dn+p)-1 ≤ layerW (c.F_mixed K p) h at m
      change _ ≤ _ + (if h=1 then W-p else 0)
      omega
    · change y+W < countGe c.n U at na
      change dn+W-(y+W) < countGe c.m V at mb
      have bound : y ≤ dn := c.hS_rest K y hy
      have big := deep y hy (by omega) (by change dn-y<c.m.length;omega)
      change W-p<min (c.n.length-y) (c.m.length-(dn-y)) at big
      have yv := mr (dn-y) (by omega) (by omega) (by omega)
      have m := pay (y+p) (mem_finsetAdd_iff.mpr ⟨y,hy,p,by simp,rfl⟩)
        (by split_ifs at nk <;> omega) (by omega)
      change countGe a U+countGe d V-(dn+p)-1 ≤ layerW (c.F_mixed K p) h at m
      change _ ≤ _ + (if h=1 then W-p else 0)
      omega
  · omega

/-- Unless first-layer matching closes the branch, a degree-two cap preserves the ordinary
extraction at every higher layer, with at most a single first-layer loss. -/
theorem mixed_retains_of_triggered {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    {p : ℕ} (hp : 1≤p) (pW : p≤w.w_star) (q2 : min w.w_star (gap2Q w.w_star w.b_star 2)≤p)
    (openGoal : ¬c.Goal) {h : ℕ} (hh : 1≤h) :
    layerW c.F' h ≤ layerW (c.F_mixed w.K_star p) h + (if h=1 then w.w_star-p else 0) := by
  apply mixed_retains_extraction top w.hK hp pW q2 _ hh
  intro z hz nr mb
  have small := fun short => openGoal (triggered_close_of_small_rest_source top noFit w hu hv red hz nr mb short)
  have qmon := gap2Q_anti w.w_star w.b_star hu
  change w.w_star-p < _
  by_contra! barred
  apply small
  omega

/-- A supporting interior split keeps both cumulative counts under the degree-two cap.
Either endpoint that remains live consequently retains the entire mixed shift credit. -/
private theorem mixed_interior_of_endpoint {c : CaseIICtx} {K : Finset (Fin c.N)} {h p u v z : ℕ}
    (hp : 1≤p) (pW : p≤K.card/2) (q2 : min (K.card/2) (gap2Q (K.card/2) (bdryDef c.G c.D K) 2)≤p)
    (hz : z∈c.S_rest K) (hu : 2≤u) (hv : 2≤v) (uv : u+v=h+1)
    (rn : z<countGe c.n u) (bm : c.d+c.Δ_rest K-z<countGe c.m v)
    (endpt : z+p<countGe c.n u ∨ c.d+c.Δ_rest K-z+p<countGe c.m v) :
    countGe c.n u+countGe c.m v-(c.d+c.Δ_rest K+p)-1 ≤ layerW (c.F_mixed K p) h := by
  let W := K.card/2
  let b := bdryDef c.G c.D K
  let dn := c.d+c.Δ_rest K
  let a := cappedRemQ c.n W b p
  let m := cappedRemQ c.m W b p
  have va : IsValidSeq a := (cappedRemQ_spec c.hn W b p hp).1
  have vm : IsValidSeq m := (cappedRemQ_spec c.hm W b p hp).1
  have cap (y) (mem : y∈finsetAdd (c.S_rest K) {0,p}) : y≤dn+p := by
    obtain ⟨x,hx,i,hi,rfl⟩ := mem_finsetAdd_iff.mp mem
    have src := c.hS_rest K x hx
    simp only [mem_insert,mem_singleton] at hi
    dsimp only [dn];omega
  have nr := capped_q2_loss c.hn hp pW q2 (by omega : 1≤u)
  have mr := capped_q2_loss c.hm hp pW q2 (by omega : 1≤v)
  simp only [if_neg (by omega : ¬u=1),Nat.add_zero] at nr
  simp only [if_neg (by omega : ¬v=1),Nat.add_zero] at mr
  change countGe c.n u≤countGe a u at nr
  change countGe c.m v≤countGe m v at mr
  have zd : z≤dn := c.hS_rest K z hz
  change dn-z<countGe c.m v at bm
  change z+p<countGe c.n u ∨ dn-z+p<countGe c.m v at endpt
  obtain ⟨y,mem,ra,mb⟩ : ∃ y∈finsetAdd (c.S_rest K) {0,p}, y<countGe a u ∧ dn+p-y<countGe m v := by
    rcases endpt with red|blue
    · exact ⟨z+p,mem_finsetAdd_iff.mpr ⟨z,hz,p,by simp,rfl⟩,by omega,by omega⟩
    · exact ⟨z,mem_finsetAdd_iff.mpr ⟨z,hz,0,by simp,by omega⟩,by omega,by omega⟩
  have lower := layerW_shiftFam_ge_of_UV va vm (k:=0) cap mem (by omega : 1≤h)
    (by omega : 1≤u) (by omega : 1≤v) (by omega : u+v=h+0+1) ra mb
  change countGe a u + countGe m v - (dn+p) - 1 ≤ layerW (c.F_mixed K p) h at lower
  change _ - (dn+p) - 1 ≤ _
  omega

/-- At an interior trapped split, spending the shift on a sufficiently long side keeps
the full difference between the ordinary and mixed shifts as surplus. -/
private theorem mixed_interior_trapped_surplus {c : CaseIICtx} (top : CaseIITopData c)
    {s p : ℕ} (w : TrappedWitness c s) (hp : 1≤p) (pW : p≤w.w_star)
    (q2 : min w.w_star (gap2Q w.w_star w.b_star 2)≤p) (hu : 2≤w.u) (hv : 2≤w.v)
    (largeCounts : p<w.x_u ∨ p<w.y_v) :
    layerW c.F s+(w.w_star-p)≤c.Δ+layerW (c.F_mixed w.K_star p) s := by
  obtain ⟨x,hx,j,hj,_,_,_,_,na,mb⟩ := trappedWitness_to_UV w
  have jj : j=0 := by have k := top.hk0; omega
  subst j
  simp only [top.hk0,add_zero,Nat.sub_zero] at na mb
  have sum := w.huv
  have xp : c.X.card+2≤w.x_u := w.hxu_lo
  have yp : 2≤w.y_v := w.hyv_lo
  have bud := c.Δ_eq_Δ_rest_add w.hK
  have total := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at total
  change c.Δ=c.Δ_rest w.K_star+w.w_star at bud
  have xd := c.hS x hx
  let z := x+w.W₁
  have hz : z∈c.S_rest w.K_star := by
    apply mem_finsetAdd_iff.mpr ⟨x,hx,w.W₁,?_,rfl⟩
    apply mem_achievableSet_iff.mpr ⟨w.Ks₁,?_,0,Nat.zero_le _,by simp [TrappedWitness.W₁]⟩
    intro L hL
    exact List.mem_toFinset.mpr ((c.hnd.mem_erase_iff).mpr
      ⟨(Finset.mem_erase.mp (w.hKs₁ hL)).1, List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hL)).2⟩)
  have eq := w.hWh_sub_Δ.1
  have pos := w.hWh_sub_Δ.2
  have large : z+p<countGe c.n w.u ∨ c.d+c.Δ_rest w.K_star-z+p<countGe c.m w.v := by
    dsimp only [z];omega
  have lower := mixed_interior_of_endpoint hp pW q2 hz hu hv (by omega : w.u+w.v=s+1)
    (by dsimp only [z];omega) (by dsimp only [z];omega) large
  omega


private theorem early_large_trapped {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t h : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (maximal : ∀ L∈c.Ks, L.card≤w.K_star.card) (fail : ¬c.Goal)
    {p : ℕ} (hp : 1≤p) (pEq : p=min w.w_star (gap2Q w.w_star w.b_star 2))
    (ne : h≠t) (trapped : h∈c.T)
    (large : c.Δ+w.w_star+c.Bonus+(w.b_star+4)/6 < layerW c.F h+gap2Q w.w_star w.b_star w.u) :
    layerW c.F h + (w.w_star-p) ≤ c.Δ + layerW (c.F_mixed w.K_star p) h := by
  let z₀ := c.witness_of_mem_T trapped
  obtain ⟨z,same,_,_,_,_,_⟩ := trappedWitness_transfer_to_larger_K z₀ w.hK (maximal _ z₀.hK)
  have sizes : z.w_star = w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) same
  have defs : z.b_star = w.b_star := congrArg (bdryDef c.G c.D) same
  have interior : 2≤z.u ∧ 2≤z.v := by
    by_contra! small
    have unit : z.u=1 ∨ z.v=1 := by have := z.hu1;have := z.hv1;omega
    exact (unit_row_credit_or_goal top noFit w hu hv red ne maximal z unit).elim (by omega) fail
  have hit : p<z.x_u ∨ p<z.y_v := by
    by_contra! capped
    have eq := z.hWh_sub_Δ.1
    have pos := z.hWh_sub_Δ.2
    rw [sizes] at eq
    have bonus : w.b_star≤c.Bonus := top.hbdry_bonus _ w.hK
    have qle := gap2Q_anti w.w_star w.b_star hu
    have pq := min_le_right w.w_star (gap2Q w.w_star w.b_star 2)
    have mul : 3 * gap2Q w.w_star w.b_star 2 ≤ 2*w.w_star+1+w.b_star := Nat.mul_div_le ..
    omega
  have bound := mixed_interior_trapped_surplus top z hp
    (by rw [sizes,pEq];exact min_le_left ..) (by rw [sizes,defs,pEq]) interior.1 interior.2 hit
  simpa only [same,sizes] using bound

private theorem untrapped_mixed {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬HasFitBdry c)
    {t : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u) (fail : ¬c.Goal)
    {p : ℕ} (hp : 1≤p) (pEq : p=min w.w_star (gap2Q w.w_star w.b_star 2))
    {h : ℕ} (h1 : 1≤h) (hD : h≤c.D) (outside : h∉c.T) :
    layerW c.F h ≤ c.Δ+layerW (c.F_mixed w.K_star p) h + (if h=1 then w.w_star-p else 0) := by
  have ordinary : layerW c.F h ≤ c.Δ+layerW c.F' h := by
    by_cases one : h=1
    · subst h;exact c.h1_untrapped
    · by_contra! short
      exact outside (mem_trappedLayers_iff.mpr ⟨mem_Icc.mpr ⟨by omega,hD⟩,short⟩)
  have retain := mixed_retains_of_triggered top noFit w hu hv red hp (by rw [pEq];exact min_le_left ..)
    pEq.ge fail h1
  omega

/-- Before the first affordable row the ordinary family pays every height, or
a trapped height in the mixed family also pays the loss at height one. -/
private theorem large_prefix_paid {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (maximal : ∀ L∈c.Ks, L.card≤w.K_star.card) (fail : ¬c.Goal)
    {p M : ℕ} (hp : 1≤p) (pEq : p=min w.w_star (gap2Q w.w_star w.b_star 2))
    (M1 : 1≤M) (before : M<t)
    (large : ∀ h ∈ Icc 2 M, c.Δ+w.w_star+c.Bonus+(w.b_star+4)/6 <
      layerW c.F h+gap2Q w.w_star w.b_star w.u) :
    ∃ R, (R=c.F' ∨ R=c.F_mixed w.K_star p) ∧
      (∑ h ∈ Icc 1 M, layerW c.F h) ≤ M*c.Δ + ∑ h ∈ Icc 1 M, layerW R h := by
  have tD := w.hh_bounds.2
  have trapped (h) (mem : h∈Icc 2 M) (hit : h∈c.T) :=
    early_large_trapped top noFit w hu hv red maximal fail hp pEq
      (by have := (mem_Icc.mp mem).2;omega) hit (large h mem)
  by_cases someRow : ∃ j∈Icc 2 M, j∈c.T
  · obtain ⟨j,hj,jT⟩ := someRow
    let d := w.w_star-p
    let R := c.F_mixed w.K_star p
    refine ⟨R,Or.inr rfl,?_⟩
    have j2 := (mem_Icc.mp hj).1
    have jmem : j∈Icc 1 M := mem_Icc.mpr ⟨by omega,(mem_Icc.mp hj).2⟩
    have oneMem : 1∈Icc 1 M := mem_Icc.mpr ⟨le_rfl,M1⟩
    have each (h) (mem : h∈Icc 1 M) : layerW c.F h+(if h=j then d else 0) ≤
        c.Δ+layerW R h+(if h=1 then d else 0) := by
      obtain ⟨h1,hM⟩ := mem_Icc.mp mem
      by_cases eq : h=j
      · subst h
        rw [if_pos rfl,if_neg (by omega : j≠1),add_zero];exact trapped j hj jT
      rw [if_neg eq,add_zero]
      by_cases inT : h∈c.T
      · have h2 := (mem_Icc.mp (mem_trappedLayers_iff.mp inT).1).1
        have pay := trapped h (mem_Icc.mpr ⟨h2,hM⟩) inT
        dsimp only [R,d]
        omega
      · exact untrapped_mixed top noFit w hu hv red fail hp pEq h1 (by omega) inT
    have sum := sum_le_sum each
    simpa only [sum_add_distrib,sum_ite_eq',if_pos jmem,if_pos oneMem,sum_const,nsmul_eq_mul,
      Nat.cast_id,Nat.cast_id,Nat.cast_id,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_le_add_iff_right] using sum
  · refine ⟨c.F',Or.inl rfl,?_⟩
    have each (h) (mem : h∈Icc 1 M) : layerW c.F h≤ c.Δ+layerW c.F' h := by
      obtain ⟨h1,hM⟩ := mem_Icc.mp mem
      by_cases eq : h=1
      · subst h;exact c.h1_untrapped
      by_contra! short
      exact someRow ⟨h,mem_Icc.mpr ⟨by omega,hM⟩,mem_trappedLayers_iff.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,short⟩⟩
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.cast_id,Nat.cast_id,Nat.card_Icc,Nat.add_sub_cancel] using sum_le_sum each

/-- The extraction reserve pays the difference between the two-count threshold
and the credit from one mixed row. -/
private theorem degree_two_small_budget {c : CaseIICtx} (top : CaseIITopData c)
    {t : ℕ} (w : TrappedWitness c t) :
    let p := min w.w_star (gap2Q w.w_star w.b_star 2)
    2*p-w.w_star-1 ≤ c.Bonus+(w.w_star-p) := by
  intro p
  have bonus : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have cap : p ≤ (2*w.w_star+1+w.b_star)/3 := min_le_right ..
  have small : p ≤ w.w_star := min_le_left ..
  omega

private theorem weak_trigger_row_budget {c : CaseIICtx} (top : CaseIITopData c)
    {t : ℕ} (w : TrappedWitness c t) {p : ℕ}
    (q : p=min w.w_star (gap2Q w.w_star w.b_star 2)) (red : w.x_u≤p) (blue : w.y_v≤p) :
    layerW c.F t ≤ c.Δ + c.Bonus + (w.w_star-p) := by
  have row := w.hWh_sub_Δ.1
  have budget := degree_two_small_budget top w
  rw [← q] at budget
  omega

/-- A mixed failure strictly above a trigger of height at least four is small
enough to skip using a single additional degree-two credit. -/
private theorem late_mixed_failure_budget {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬ HasFitBdry c)
    {s t p : ℕ} (w : TrappedWitness c t) (maximal : ∀ J∈c.Ks, J.card≤w.K_star.card)
    (hu : 2 ≤ w.u) (hv : 2 ≤ w.v) (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (q : p=min w.w_star (gap2Q w.w_star w.b_star 2)) (noGoal : ¬ c.Goal)
    (ht : 4 ≤ t) (later : t<s) (hs : s∈Icc 2 c.D)
    (fail : c.Δ+layerW (c.F_mixed w.K_star p) s < layerW c.F s) :
    layerW c.F s ≤ c.Δ+c.Bonus+(w.w_star-p) := by
  have card := w.hK_card
  have dim := (c.hcomp _ w.hK).hge
  have hp : 1 ≤ p := by rw [q];unfold gap2Q;have := c.hD5;omega
  have pW : p ≤ w.w_star := q ▸ min_le_left ..
  have qp := q.ge
  have ordinary := mixed_retains_of_triggered top noFit w hu hv red hp pW qp noGoal (h:=s) (by omega)
  rw [if_neg (show ¬s=1 by omega), Nat.add_zero] at ordinary
  have trap : s∈c.T := mem_trappedLayers_iff.mpr ⟨hs,by omega⟩
  let original := c.witness_of_mem_T trap
  obtain ⟨v,same,_,_,_,_,_⟩ := trappedWitness_transfer_to_larger_K original w.hK (maximal _ original.hK)
  have num : v.w_star=w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) same
  have bnd : v.b_star=w.b_star := congrArg (bdryDef c.G c.D) same
  by_cases unit : v.u=1 ∨ v.v=1
  · exact (noGoal (large_unit_row_closes top noFit w hu hv red (by omega) (by omega) maximal v unit (.inl (by omega)))).elim
  have u1 := v.hu1
  have v1 := v.hv1
  have vq : p=min v.w_star (gap2Q v.w_star v.b_star 2) := by rw [num,bnd];exact q
  have small : v.x_u≤p ∧ v.y_v≤p := by
    by_contra! excess
    have high : p<v.x_u ∨ p<v.y_v := by omega
    have gain := mixed_interior_trapped_surplus top v hp (num.symm ▸ pW) vq.ge
      (by omega) (by omega) high
    rw [same] at gain
    omega
  have bound := weak_trigger_row_budget top v vq small.1 small.2
  simpa only [num] using bound


/-- A surplus at the trigger covers the first layer. A second surplus above it
covers the first layer missed by the mixed family, on either side of the pivot. -/
private theorem triggered_close_of_later_mixed_surplus {c : CaseIICtx} {R : Finset (List ℕ × List ℕ)}
    {t j C : ℕ} (t2 : 2≤t) (tj : t<j) (jD : j≤c.D)
    (first : layerW c.F 1≤c.Δ+layerW R 1+C)
    (early : ∀ h∈Icc 2 (t-1), layerW c.F h≤c.Δ+layerW R h)
    (trigger : layerW c.F t+C≤c.Δ+layerW R t)
    (mixed : layerW c.F j+C≤c.Δ+layerW R j)
    (hit : layerW c.F j+C≤c.Δ+layerT c.H (j-1))
    (fails : ∀ s∈Icc (t+1) c.D, c.Δ+layerW R s<layerW c.F s →
      layerW c.F s≤c.Δ+c.Bonus+C)
    (tail : ∀ h∈Icc 2 c.D, layerW c.F h≤c.Δ+layerT c.H (h-1))
    (mass : ∑ h∈Icc 1 c.D, layerW R h≤c.H.edgeSet.ncard)
    (pivot : ∀ s∈Icc 2 c.D, ∀ lo hi : ℕ,
      (∑ h∈Icc 1 (s-1), layerW c.F h)+lo≤(s-1)*c.Δ+∑ h∈Icc 1 (s-1), layerW R h →
      (∑ h∈Icc (s+1) c.D, layerW c.F h)+hi≤(c.D-s)*c.Δ+∑ h∈Icc (s+1) c.D, layerT c.H (h-1) →
      layerW c.F s≤c.Δ+c.Bonus+lo+hi → c.Goal) : c.Goal := by
  classical
  have prefixSum (k : ℕ) (tk : t≤k)
      (cover : ∀ h∈Icc (t+1) k, layerW c.F h≤c.Δ+layerW R h) :
      (∑ h∈Icc 1 k, layerW c.F h)+(if j≤k then C else 0) ≤ k*c.Δ+∑ h∈Icc 1 k, layerW R h := by
    have rows (h) (mem : h∈Icc 1 k) :
        layerW c.F h+(if h=t then C else 0)+(if h=j then C else 0) ≤
        c.Δ+layerW R h+(if h=1 then C else 0) := by
      obtain ⟨h1,hk⟩ := mem_Icc.mp mem
      by_cases one : h=1
      · subst h
        simpa [show 1≠t by omega,show 1≠j by omega] using first
      by_cases atT : h=t
      · subst h
        simpa [show t≠j by omega,one] using trigger
      by_cases atJ : h=j
      · subst h
        simpa [atT,one] using mixed
      simp only [if_neg atT,if_neg atJ,if_neg one,Nat.add_zero]
      by_cases e : h<t
      · exact early h (mem_Icc.mpr ⟨by omega,by omega⟩)
      · exact cover h (mem_Icc.mpr ⟨by omega,hk⟩)
    have sum := sum_le_sum rows
    simp only [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_id,
      if_pos (show t∈Icc 1 k from mem_Icc.mpr ⟨by omega,tk⟩),
      if_pos (show 1∈Icc 1 k from mem_Icc.mpr ⟨le_rfl,by omega⟩)] at sum
    have equ : j∈Icc 1 k ↔ j≤k := by simp only [mem_Icc];omega
    by_cases inside : j≤k
    · rw [if_pos inside]
      rw [if_pos (equ.mpr inside)] at sum
      omega
    · rw [if_neg inside]
      rw [if_neg (fun h => inside (equ.mp h))] at sum
      omega
  let bad := (Icc (t+1) c.D).filter (fun h => c.Δ+layerW R h<layerW c.F h)
  by_cases found : bad.Nonempty
  · let s := bad.min' found
    have ⟨between,gap⟩ := mem_filter.mp (min'_mem bad found)
    change s∈Icc (t+1) c.D at between
    change c.Δ+layerW R s<layerW c.F s at gap
    have ⟨ts,sD⟩ := mem_Icc.mp between
    have low := prefixSum (s-1) (by omega) (by
      intro h hh
      by_contra! fail
      have ⟨th,hs⟩ := mem_Icc.mp hh
      have mem : h∈bad := mem_filter.mpr ⟨mem_Icc.mpr ⟨th,by omega⟩,fail⟩
      have minS : s≤h := Finset.min'_le bad h mem
      omega)
    have hiRow (h) (mem : h∈Icc (s+1) c.D) :
        layerW c.F h+(if h=j then C else 0)≤c.Δ+layerT c.H (h-1) := by
      by_cases eq : h=j
      · subst h
        simpa using hit
      · simp only [if_neg eq,Nat.add_zero]
        exact tail h (mem_Icc.mpr ⟨by have := (mem_Icc.mp mem).1;omega,(mem_Icc.mp mem).2⟩)
    have hi := sum_le_sum hiRow
    simp only [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,Nat.card_Icc] at hi
    rw [show c.D+1-(s+1)=c.D-s by omega] at hi
    apply pivot s (mem_Icc.mpr ⟨by omega,sD⟩) _ _ low hi
    have small := fails s between gap
    have ne : s ≠ j := by rintro rfl;omega
    simp only [mem_Icc]
    split_ifs <;> omega
  · have low := prefixSum c.D (by omega) (by
      intro h hh
      by_contra! gap
      exact found ⟨h,mem_filter.mpr ⟨hh,gap⟩⟩)
    have graph := c.he_tot
    change c.D*c.Δ+c.E_const+c.H.edgeSet.ncard≤c.G.edgeSet.ncard at graph
    have save : c.need≤c.E_const := (Nat.le_add_right _ _).trans c.hneed
    unfold CaseIICtx.Goal
    omega


private lemma triggered_prefix_or_close {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t : ℕ} (w : TrappedWitness c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    (maximal : ∀ L∈c.Ks, L.card≤w.K_star.card) (fail : ¬c.Goal)
    {p : ℕ} (hp : 1≤p) (pEq : p=min w.w_star (gap2Q w.w_star w.b_star 2)) :
    (∃ R, (R=c.F' ∨ R=c.F_mixed w.K_star p) ∧
      (∑ h ∈ Icc 1 (t-1), layerW c.F h) ≤ (t-1)*c.Δ + ∑ h ∈ Icc 1 (t-1), layerW R h) ∧
    (∀ h∈Icc 2 (t-1), layerW c.F h ≤ c.Δ+layerW (c.F_mixed w.K_star p) h) := by
  have ⟨t2,tD⟩ := w.hh_bounds
  let cheap (s : ℕ) := layerW c.F s+gap2Q w.w_star w.b_star w.u ≤
    c.Δ+w.w_star+c.Bonus+(w.b_star+4)/6
  let rows := (Icc 2 (t-1)).filter cheap
  have none : ¬rows.Nonempty := by
    intro hasRow
    let s := rows.min' hasRow
    obtain ⟨sI,pay⟩ := mem_filter.mp (rows.min'_mem hasRow)
    change s∈Icc 2 (t-1) at sI
    change cheap s at pay
    obtain ⟨s2,st⟩ := mem_Icc.mp sI
    have sD : s≤c.D := by omega
    have large (h) (hh : h∈Icc 2 (s-1)) : ¬ cheap h := by
      obtain ⟨h2,hs⟩ := mem_Icc.mp hh
      intro small
      have mem : h∈rows := mem_filter.mpr ⟨mem_Icc.mpr ⟨h2,by omega⟩,small⟩
      have le : s≤h := rows.min'_le _ mem
      omega
    obtain ⟨R,which,prefixSum⟩ := large_prefix_paid top noFit w hu hv red maximal fail hp pEq
      (M:=s-1) (by omega) (by omega) (fun h mem => lt_of_not_ge (large h mem))
    have peel : familyPeelBound c R s ≤ c.H.edgeSet.ncard := by
      rcases which with rfl | rfl
      · exact familyPeelBound_le_edges c.hn c.hm c.hS' c.hH_arr c.hF'_lt s2 sD
      · have cap := mixed_residual_bound c top.hk0 w.hK hp
        exact (Finset.le_sup (f:=familyPeelBound c (c.F_mixed w.K_star p))
          (mem_Icc.mpr ⟨s2,sD⟩)).trans ((le_max_right ..).trans cap)
    exact fail (triggered_close_of_paid_prefix top noFit w hu hv red s2 (by omega) peel prefixSum pay)
  have large (h) (hh : h∈Icc 2 (t-1)) : ¬cheap h :=
    fun affordable => none ⟨h,mem_filter.mpr ⟨hh,affordable⟩⟩
  refine ⟨large_prefix_paid top noFit w hu hv red maximal fail hp pEq
    (by omega) (by omega) (fun h hh => lt_of_not_ge (large h hh)),?_⟩
  intro h hh
  obtain ⟨h2,ht⟩ := mem_Icc.mp hh
  by_cases trapped : h∈c.T
  · have pay := early_large_trapped top noFit w hu hv red maximal fail hp pEq
      (by omega) trapped (lt_of_not_ge (large h hh))
    omega
  · have pay := untrapped_mixed top noFit w hu hv red fail hp pEq (h:=h) (by omega) (by omega) trapped
    simpa only [if_neg (by omega : h≠1),Nat.add_zero] using pay

private theorem ordinary_nonZO_mixed_donor {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (hK : K∈c.Ks) {h : ℕ}
    (hh : h∈Icc 2 c.D) (untrapped : h∉c.T) (nonZO : ¬ IsZOCovered c h) :
    let p := min (K.card/2) (gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    layerW c.F h + (K.card/2-p) ≤ c.Δ + layerW (c.F_mixed K p) h := by
  let W := K.card/2
  let b := bdryDef c.G c.D K
  let p := min W (gap2Q W b 2)
  change layerW c.F h + (W-p) ≤ c.Δ + layerW (c.F_mixed K p) h
  have h2 : 2 ≤ h := (mem_Icc.mp hh).1
  have h1 : 1 ≤ h := by omega
  have paid : layerW c.F h ≤ c.Δ+layerW c.F' h := by
    by_contra! bad
    exact untrapped (mem_trappedLayers_iff.mpr ⟨hh,bad⟩)
  have high : c.Δ < layerW c.F h := by
    by_contra! small
    exact nonZO ⟨0,h-1,by omega,.inl rfl,by omega⟩
  obtain ⟨z,hz,U,V,hu,hv,sum,nu,mv,eq⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS' h1
    (h:=h) (k:=c.k) (show 0 < layerW c.F' h by omega)
  change layerW c.F' h = _ at eq
  have base := Erdos561.tauAB_ge_of_UV_F' c top.hk0 hz hu hv nu mv
  have both : 2 ≤ U ∧ 2 ≤ V := by
    rw [top.hk0] at sum
    by_contra! bad
    have axis : U-1=0 ∨ V-1=0 := by omega
    exact nonZO ⟨U-1,V-1,by omega,axis.elim Or.inl (fun x => Or.inr (Or.inl x)),by omega⟩
  have Wbig := (c.hcomp K hK).hge
  have Kodd := c.hodd K hK
  have ppos : 1 ≤ p := by dsimp [p,W,gap2Q];have := c.hD5;omega
  have pW : p ≤ W := min_le_left ..
  have rest := c.Δ_eq_Δ_rest_add hK
  change c.Δ=c.Δ_rest K+W at rest
  have uv : U+V=h+1 := by have := top.hk0;omega
  rcases (c.mem_S'_iff_S_rest hK z).mp hz with start | ⟨y,hy,rfl⟩
  · have bound := c.hS_rest K z start
    have low := mixed_interior_of_endpoint ppos pW le_rfl start both.1 both.2 uv nu
      (by omega) (.inr (by omega))
    omega
  · have bound := c.hS_rest K y hy
    change y+W<countGe c.n U at nu
    change c.d+c.Δ-(y+W)<countGe c.m V at mv
    have low := mixed_interior_of_endpoint ppos pW le_rfl hy both.1 both.2 uv
      (by omega) (by omega) (.inl (by omega))
    omega
/-- An ordinary untrapped row outside the zero-offset case gains the difference
between the component weight and its degree-two capacity. -/
theorem ordinary_nonZO_donor {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (hK : K∈c.Ks) {h : ℕ}
    (hh : h∈Icc 2 c.D) (untrapped : h∉c.T) (nonZO : ¬ IsZOCovered c h) :
    ∃ a b, a+b=h-1 ∧ layerW c.F h +
      (K.card/2-min (K.card/2) (gap2Q (K.card/2) (bdryDef c.G c.D K) 2)) ≤
        c.Δ + tauAB c.H a b := by
  let W := K.card/2
  let b := bdryDef c.G c.D K
  let p := min W (gap2Q W b 2)
  have both := ordinary_nonZO_mixed_donor top hK hh untrapped nonZO
  change layerW c.F h+(W-p)≤c.Δ+layerW (c.F_mixed K p) h at both
  have small := (c.hcomp K hK).hge
  have odd := c.hodd K hK
  have hp : 1 ≤ p := by dsimp [p,W,gap2Q];have := c.hD5;omega
  obtain ⟨ha,hb,_,arr,_⟩ := mixed_residual_induction c top.hk0 hK hp
  have valid : IsValidFam (c.F_mixed K p) := isValidFam_shiftFam ha hb _ _ _
  have pos : 1 ≤ layerW (c.F_mixed K p) h := by
    by_contra! zero
    exact nonZO ⟨0,h-1,by omega,.inl rfl,by omega⟩
  obtain ⟨a,b,eq,le⟩ := layerW_le_tauAB_of_arrowsFam valid arr (mem_Icc.mp hh).1 pos
  exact ⟨a,b,eq,by change layerW c.F h+(W-p)≤_;omega⟩


/-- An ordinary nonzero-offset row above the trigger gives the credit on either
side of any later peel. The trigger itself can be the pivot when both its counts are small. -/
private theorem triggered_close_of_later_ordinary_row {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬HasFitBdry c) {t j p : ℕ} (w : TrappedWitness c t)
    (hu : 2≤w.u) (hv : 2≤w.v) (red : gap2Q w.w_star w.b_star w.u<w.x_u)
    (maximal : ∀ L∈c.Ks, L.card≤w.K_star.card) (fail : ¬c.Goal) (t4 : 4≤t)
    (hp : 1≤p) (pEq : p=min w.w_star (gap2Q w.w_star w.b_star 2))
    (tj : t<j) (jD : j≤c.D) (outside : j∉c.T) (nonZO : ¬IsZOCovered c j)
    (pre : ∃ R, (R=c.F' ∨ R=c.F_mixed w.K_star p) ∧
      (∑ h∈Icc 1 (t-1), layerW c.F h) ≤ (t-1)*c.Δ+∑ h∈Icc 1 (t-1), layerW R h)
    (early : ∀ h∈Icc 2 (t-1), layerW c.F h ≤ c.Δ+layerW (c.F_mixed w.K_star p) h) :
    c.Goal := by
  let M := c.F_mixed w.K_star p
  let C := w.w_star-p
  have jrange : j∈Icc 2 c.D := mem_Icc.mpr ⟨by omega,jD⟩
  have pW : p≤w.w_star := pEq ▸ min_le_left ..
  have mixedBound := mixed_residual_bound c top.hk0 w.hK hp
  have peel {s} (hs : s∈Icc 2 c.D) : familyPeelBound c M s≤c.H.edgeSet.ncard :=
    (Finset.le_sup (f:=familyPeelBound c M) hs).trans ((le_max_right ..).trans mixedBound)
  obtain ⟨a,b,ab,raw⟩ := ordinary_nonZO_donor top w.hK jrange outside nonZO
  have hit : layerW c.F j+C≤c.Δ+layerT c.H (j-1) := by
    change layerW c.F j+(w.w_star-min w.w_star (gap2Q w.w_star w.b_star 2)) ≤ _ at raw
    rw [←pEq] at raw
    exact raw.trans (Nat.add_le_add_left (tau_le_its_layer c.H ab) _)
  by_cases strong : p<w.x_u ∨ p<w.y_v
  · have atT := mixed_interior_trapped_surplus top w hp pW pEq.ge hu hv strong
    have jm := ordinary_nonZO_mixed_donor top w.hK jrange outside nonZO
    change layerW c.F j+(w.w_star-min w.w_star (gap2Q w.w_star w.b_star 2)) ≤
      c.Δ+layerW (c.F_mixed w.K_star (min w.w_star (gap2Q w.w_star w.b_star 2))) j at jm
    rw [←pEq] at jm
    have rawFirst := mixed_retains_of_triggered top noFit w hu hv red hp pW pEq.ge fail (h:=1) le_rfl
    have origFirst : layerW c.F 1≤c.Δ+layerW c.F' 1 := c.h1_untrapped
    have first : layerW c.F 1≤c.Δ+layerW M 1+C := by
      rw [if_pos rfl] at rawFirst
      change layerW c.F' 1≤layerW M 1+C at rawFirst
      omega
    apply triggered_close_of_later_mixed_surplus (by omega : 2≤t) tj jD first early atT jm hit
    · intro s hs gap
      obtain ⟨ts,sD⟩ := mem_Icc.mp hs
      exact late_mixed_failure_budget top noFit w maximal hu hv red pEq fail t4 ts
        (mem_Icc.mpr ⟨by omega,sD⟩) gap
    · intro h hh
      obtain ⟨a,b,ab,cover⟩ := trig_all_hasTauBound c noFit hh
      exact cover.trans (Nat.add_le_add_left (tau_le_its_layer c.H ab) _)
    · have valid : IsValidFam M := isValidFam_shiftFam
        (cappedRemQ_spec c.hn w.w_star w.b_star p hp).1
        (cappedRemQ_spec c.hm w.w_star w.b_star p hp).1 _ _ _
      exact (sum_layerW_Icc_le_targetLFam valid c.D).trans ((le_max_left ..).trans mixedBound)
    · intro s hs lo hi preSum postSum paid
      exact close_paid_pivot (mem_Icc.mp hs).1 (mem_Icc.mp hs).2 (peel hs) preSum postSum paid
  · obtain ⟨R,choice,low⟩ := pre
    have post := paid_suffix_with_donor noFit (by omega : 1≤t) tj jD hit
    have edge : familyPeelBound c R t ≤ c.H.edgeSet.ncard := by
      rcases choice with rfl | rfl
      · exact familyPeelBound_le_edges c.hn c.hm c.hS' c.hH_arr c.hF'_lt (by omega) (by omega)
      · exact peel (mem_Icc.mpr ⟨by omega,by omega⟩)
    have small := weak_trigger_row_budget top w pEq (by omega) (by omega)
    exact close_paid_pivot (by omega) (by omega) edge (low:=0) (by simpa using low)
      post (by simpa only [Nat.add_zero,C] using small)

private lemma local_component_reserve (c : CaseIICtx) {K : Finset (Fin c.N)} (hK : K∈c.Ks) :
    (c.D-bdryDef c.G c.D K)/2 ≤ c.Bonus+max 1 (bdryDef c.G c.D K) := by
  have perm := List.perm_cons_erase hK
  have le := (smallBdryComp_Ks_sum_bounds c.hD5 c.hα3 (c.Ks.erase K)
    (fun L hL => c.hcomp L (List.mem_of_mem_erase hL))).1
  have need := c.hneed_bdry
  have reserve := ((perm.map (fun L => (c.D-bdryDef c.G c.D L)/2)).sum_eq)
  have charge := ((perm.map (fun L => max 1 (bdryDef c.G c.D L))).sum_eq)
  simp only [List.map_cons,List.sum_cons] at reserve charge
  unfold CaseIICtx.Bonus CaseIICtx.E_const
  omega

private lemma trigger_tail_fee {W b B u v t D e : ℕ} (W3 : 3≤W) (t4 : 4≤t) (tD : t≤D)
    (dW : D≤2*W) (hb : b ≤ B) (hbD : 3*b < D) (hB : 1≤B) (B2 : b≠0 → 2≤B) (D5 : 5≤D) (not33 : ¬(u=3 ∧ v=3))
    (reserve : (D-b)/2 ≤ B+max 1 b) (even : (D-b)%2=0)
    (hu : 2≤u) (hv : 2≤v) (sum : u+v=t+1)
    (small : e=0 ∨ 1≤e ∧ 2*e+1≤b) :
    e+Nat.log 2 (t-1)+1+(if 3≤t-1 ∧ (u-1=1 ∨ v-1=1) then 0 else 1) + gap2Q W b u ≤
      W+(b+4)/6+B := by
  have q := gap2Q_mul_le W b u
  have q3 : 3 * gap2Q W b u ≤ 2*W+1+b := (Nat.mul_le_mul_right _ (by omega : 3 ≤ u+1)).trans q
  have q4 (uu : 3≤u) : 4 * gap2Q W b u ≤ 2*W+1+b := (Nat.mul_le_mul_right _ (by omega : 4 ≤ u+1)).trans q
  have logbound (k : ℕ) (limit : t-1 < 2^k) : Nat.log 2 (t-1) < k :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr limit
  have linear := nat_log2_add2_lin (M:=t-1) (w:=W+1) (by omega) (by omega)
  have positive : b = 0 ∧ (D-b)/2 ≤ B+1 ∨ 1≤b ∧ 2≤B ∧ (D-b)/2 ≤ B+b := by
    by_cases zero : b=0
    · left;exact ⟨zero,by simpa [zero] using reserve⟩
    · exact Or.inr ⟨by omega,B2 zero,by simpa [max_eq_right (by omega : 1 ≤ b)] using reserve⟩
  clear reserve B2
  split_ifs with cases
  · by_cases tiny : t≤8
    · have := logbound 3 (by norm_num; omega)
      by_cases t5 : t≤4
      · have := logbound 2 (by norm_num;omega)
        omega
      · omega
    by_cases half : t≤16
    · have := logbound 4 (by norm_num;omega)
      by_cases modest : W≤13
      · interval_cases W <;> try omega
        all_goals
          have smallB : b ≤ 8 := by omega
          interval_cases b <;> omega
      · omega
    by_cases large : t≤32
    · have := logbound 5 (by norm_num;omega)
      omega
    · omega
  · have high := q4 (by omega)
    by_cases tiny : t≤8
    · have := logbound 3 (by norm_num; omega)
      by_cases modest : W≤9
      · interval_cases W <;> omega
      · omega
    by_cases half : t≤16
    · have := logbound 4 (by norm_num;omega)
      by_cases modest : W≤13
      · interval_cases W <;> try omega
        all_goals
          have smallB : b ≤ 8 := by omega
          interval_cases b <;> omega
      · omega
    by_cases large : t≤32
    · have := logbound 5 (by norm_num;omega)
      omega
    · omega

private lemma trigger_five_fee {W b B u v i j x y : ℕ} (W3 : 3≤W) (hb : b≤B) (B1 : 1≤B)
    (hu : 2≤u) (hv : 2≤v) (splt : u+v=5) (hi : 2 ≤ i) (hj : 2 ≤ j) (ij : i+j=6)
    (xmax : x≤gap2Q W b i) (ymax : y≤gap2Q W b j) (e : 1≤x+y-1-W) :
    x+y-1-W+2+gap2Q W b u ≤ W+(b+4)/6+B := by
  have q3 : 3*gap2Q W b u ≤ 2*W+1+b := (Nat.mul_le_mul_right _ (by omega : 3 ≤ u+1)).trans (Nat.mul_div_le ..)
  have shapes : (i=2 ∧ j=4) ∨ (i=3 ∧ j=3) ∨ (i=4 ∧ j=2) := by omega
  rcases shapes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [gap2Q] at xmax ymax <;> omega

/-- When a smaller arrowed family pays the prefix below the trigger and every later
untrapped height is zero-offset covered, the peel inequalities pay for the tail. -/
theorem triggered_close_of_covered_untrapped_tail {c : CaseIICtx} (top : CaseIITopData c)
    (noFit : ¬ HasFitBdry c) {t : ℕ} (w : TrappedWitness c t) (t4 : 4 ≤ t)
    (notZO : ¬ IsZOCovered c t) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (red : gap2Q w.w_star w.b_star w.u < w.x_u)
    {n m : List ℕ} {d k : ℕ} {S : Finset ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ z∈S, z≤d) (hk : k ≤ c.k) (arr : ArrowsFam c.H (shiftFam n m d S k))
    (smaller : targetLFam (shiftFam n m d S k) < c.L_bound)
    (lowSum : (∑ h ∈ Icc 1 (t-1), layerW c.F h) ≤ (t-1)*c.Δ + ∑ h ∈ Icc 1 (t-1), layerW (shiftFam n m d S k) h)
    (above : ∀ h ∈ c.T, t<h → IsZOCovered c h ∨ Nonempty (NoTrigSummary c w.K_star h))
    (clearTail : ∀ h ∈ Icc (t+1) c.D, h ∉ c.T → IsZOCovered c h) : c.Goal := by
  let M := t-1
  let W := w.w_star
  let b := w.b_star
  let B := c.Bonus
  let slack := Nat.log 2 M + 1 + if 3≤M ∧ (w.u-1=1 ∨ w.v-1=1) then 0 else 1
  have tD := w.hh_bounds.2
  have tEq : M+1=t := by dsimp [M];omega
  have ht : 2 ≤ M := by omega
  have degrees := w.huv
  have sum : w.u-1+(w.v-1)=M := by omega
  have W3 : 3 ≤ W := (c.hK_bounds w.hK).2.2.1
  have bB : b ≤ B := top.hbdry_bonus _ w.hK
  have bD : 3*b < c.D := (smallBdryComp_bounds c.hD5 c.hα3 (c.hcomp _ w.hK)).1
  have dW : c.D ≤ 2*W := by
    have card := (c.hcomp _ w.hK).hge
    have eq := w.hK_card
    change c.D ≤ 2*w.w_star
    omega
  have Bpos : 1≤B := c.hBonus_pos
  have parity : (c.D-b)%2=0 := (c.hcomp _ w.hK).hb_par
  have reserve : (c.D-b)/2≤B+max 1 b := local_component_reserve c w.hK
  have B2 : b≠0 → 2≤B := fun pos => bonus_ge2_of_bdry_pos c top w.hK (by change 1≤b;omega)
  have gain := red_trigger_defect_surplus top w hu hv red
  change layerW c.F t + (W+(b+4)/6-gap2Q W b w.u) ≤ c.Δ+tauAB c.H (w.u-1) (w.v-1) at gain
  have not33 : ¬(w.u=3 ∧ w.v=3) := by
    rintro ⟨ur,vr⟩
    apply notZO
    refine ⟨w.u-1,w.v-1,by omega,Or.inr (Or.inr ?_),by omega⟩
    rw [ur,vr];decide
  have baseFee (e : ℕ) (shape : e=0 ∨ 1≤e ∧ 2*e+1≤b) : e+slack+gap2Q W b w.u ≤ W+(b+4)/6+B := by
    simpa only [slack,M,Nat.add_assoc] using trigger_tail_fee W3 t4 tD dW bB bD Bpos B2 c.hD5 not33 reserve parity hu hv degrees shape
  let bad := (Icc (t+1) c.D).filter (fun h => ¬IsZOCovered c h)
  by_cases nonempty : bad.Nonempty
  · let s := bad.min' nonempty
    have mem : s ∈ bad := min'_mem bad nonempty
    obtain ⟨inS,ns⟩ := mem_filter.mp mem
    obtain ⟨ts,sD⟩ := mem_Icc.mp inS
    have yes : s ∈ c.T := by by_contra h;exact ns (clearTail s inS h)
    obtain ⟨z⟩ := (above s yes (by omega)).resolve_left ns
    have zo (h) (hh : h∈Icc (M+2) (s-1)) : IsZOCovered c h := by
      by_contra neg
      obtain ⟨hh0,hh1⟩ := mem_Icc.mp hh
      have := min'_le bad h (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,neg⟩)
      change s ≤ h at this
      omega
    have cover (h) (hh : h ∈ Icc (s+1) c.D) :
        ∃ a b, a+b=h-1 ∧ layerW c.F h+0 ≤ c.Δ+tauAB c.H a b := by
      simpa only [add_zero,HasTauBound] using trig_all_hasTauBound c noFit (mem_Icc.mpr
        ⟨by have := (mem_Icc.mp hh).1;omega,(mem_Icc.mp hh).2⟩)
    have fee : layerW c.F s-c.Δ+slack+gap2Q W b w.u ≤ W+(b+4)/6+B := by
      by_cases high : 6 ≤ s
      · have half := (z.hE_halfb high).1
        change layerW c.F s-c.Δ ≤ (b-1)/2 at half
        have pos := z.hE_pos
        exact baseFee _ (Or.inr ⟨pos,by omega⟩)
      · have tEq4 : t=4 := by omega
        have slEq : slack=2 := by
          have heads : w.u=2 ∨ w.v=2 := by omega
          have condition : 3≤M ∧ (w.u-1=1 ∨ w.v-1=1) := by omega
          simp only [slack,if_pos condition,add_zero]
          exact (congrArg (fun n => Nat.log 2 n+1) (by omega : M=3)).trans (by decide)
        have ex := z.hE_eq
        change layerW c.F s-c.Δ=z.x+z.y-1-W at ex
        rw [ex,slEq]
        have pos := z.hE_pos
        exact trigger_five_fee W3 bB Bpos hu hv (by omega) z.hu2 z.hv2 (by have := z.huv;omega)
          z.hx_hi z.hy_hi (by omega)
    apply prefix_topTau_skip c hn hm hS hk arr smaller ht (by omega : M+2≤s) sD (by omega : 1≤w.u-1) (by omega : 1≤w.v-1)
      sum (credit := 0) (by simpa only [add_zero] using lowSum) zo (fun _=>0) cover
    simp only [sum_const_zero,add_zero,tEq]
    change layerW c.F t+layerW c.F s+slack ≤ 2*c.Δ+tauAB c.H (w.u-1) (w.v-1)+B
    omega
  · have zo (h) (hh : h∈Icc (M+2) c.D) : IsZOCovered c h := by
      by_contra neg
      exact nonempty ⟨h,mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1;omega,(mem_Icc.mp hh).2⟩,neg⟩⟩
    apply prefix_topTau_zero c hn hm hS hk arr smaller ht (by omega : M+1≤c.D) (by omega : 1≤w.u-1) (by omega : 1≤w.v-1)
      sum (credit := 0) (by simpa only [add_zero] using lowSum) zo
    simp only [tEq,add_zero]
    have fee := baseFee 0 (Or.inl rfl)
    change layerW c.F t+slack ≤ c.Δ+tauAB c.H (w.u-1) (w.v-1)+B
    omega

/-- At height four and above, the ordinary or capped family pays the prefix.
A later uncovered ordinary row provides a second surplus; otherwise the
zero-offset peel and the bounded trapped summaries pay the tail. -/
theorem triggered_close_of_height_ge_four {c : CaseIICtx} (top : CaseIITopData c) (noFit : ¬HasFitBdry c)
    {t : ℕ} (w : TrappedWitness c t) (t4 : 4≤t) (maximal : ∀ L∈c.Ks, L.card≤w.K_star.card)
    (nz : ¬IsZOCovered c t) (hu : 2≤w.u) (hv : 2≤w.v)
    (red : gap2Q w.w_star w.b_star w.u<w.x_u)
    (above : ∀ h∈c.T, t<h → IsZOCovered c h ∨ Nonempty (NoTrigSummary c w.K_star h)) : c.Goal := by
  by_contra fail
  apply fail
  let p := min w.w_star (gap2Q w.w_star w.b_star 2)
  have hp : 1 ≤ p := by
    have w3 : 3≤w.w_star := (c.hK_bounds w.hK).2.2.1
    dsimp [p,gap2Q]
    omega
  obtain ⟨pre,early⟩ := triggered_prefix_or_close top noFit w hu hv red maximal fail hp rfl
  by_cases future : ∃ j∈Icc (t+1) c.D, j∉c.T ∧ ¬ IsZOCovered c j
  · obtain ⟨j,hj,outside,nonZO⟩ := future
    obtain ⟨tj,jD⟩ := mem_Icc.mp hj
    exact triggered_close_of_later_ordinary_row top noFit w hu hv red maximal fail t4 hp rfl
      tj jD outside nonZO pre early
  have clear (h) (mem : h∈Icc (t+1) c.D) (outside : h∉c.T) : IsZOCovered c h :=
    by_contra fun nonZO => future ⟨h,mem,outside,nonZO⟩
  obtain ⟨R,which,low⟩ := pre
  rcases which with rfl|rfl
  · exact triggered_close_of_covered_untrapped_tail top noFit w t4 nz hu hv red
      c.hn c.hm c.hS' le_rfl c.hH_arr c.hF'_lt low above clear
  · obtain ⟨va,vb,bound,arr,lt⟩ := mixed_residual_induction c top.hk0 w.hK hp
    exact triggered_close_of_covered_untrapped_tail top noFit w t4 nz hu hv red
      va vb bound (Nat.zero_le _) arr lt low above clear

/-- The top width is at most one and the extraction contains a component with boundary zero. -/
def CaseIICtx.ThinTopWithZeroBoundary (c : CaseIICtx) : Prop :=
  c.need ≤ 1 ∧ ∃ K ∈ c.Ks, bdryDef c.G c.D K = 0

/-- A single live offset can be absorbed into the original forests before the mixed cut. -/
def CaseIICtx.HasSingleSourceMixedCut (c : CaseIICtx) : Prop :=
  c.ThinTopWithZeroBoundary ∧ (c.S.filter (fun x => x < c.n.length ∧ c.d - x < c.m.length)).card = 1

/-- The degree-three trigger uses the stage-one proof. At every larger height a
single mixed family and the complementary tail bounds close either orientation. -/
theorem caseII_triggered_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx)
    (hnotC1 : ¬ ∀ h ∈ Finset.Icc (ctx.T.min' ctx.hT_ne) ctx.D, IsZOCovered ctx h)
    (hexTrig : ∃ h ∈ ctx.T, ¬ IsZOCovered ctx h ∧ ∀ w : TrappedWitness ctx h, ¬ IsNoTrigBounded w) :
    ctx.Goal := by
  have oriented (c : CaseIICtx) : RedKmaxRemainder c := by
    intro params noFit K hK maximal t _ notZ later w hKw hu hv red hnt _ r hrlo hrD hne gap low bad _
    subst K
    by_cases tall : 4 ≤ t
    · exact triggered_close_of_height_ge_four params noFit w tall maximal notZ hu hv red (fun h hh high =>
        (later h hh high).imp_right (fun ⟨v,same,bounded⟩ => ⟨NoTrigSummary.of_witness params v same bounded⟩))
    have height : t=3 := by have := w.huv; omega
    subst t
    exact caseII_triggered_stage1_close c params noFit hK maximal later w rfl hu hv red hnt
      (triggered_k0_Fred_bounds c params.hk0 hK w rfl hu hv red).2.2 hrlo hrD hne gap low bad
  exact triggered_reduce_to_red_Kmax_or_swap ctx htop hnoFB hnotC1 hexTrig (oriented ctx) (oriented ctx.swap)

set_option linter.unusedVariables false in
/-- The orientation form of the Triggered closure. -/
theorem caseII_triggered_close_of_orientations (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx)
    (hnotC1 : ¬ ∀ h ∈ Finset.Icc (ctx.T.min' ctx.hT_ne) ctx.D, IsZOCovered ctx h)
    (hexTrig : ∃ h ∈ ctx.T, ¬ IsZOCovered ctx h ∧ ∀ w : TrappedWitness ctx h, ¬ IsNoTrigBounded w)
    (original : EarlyRedCaseAt ctx) (other : EarlyRedCaseAt ctx.swap) : ctx.Goal := by
  exact caseII_triggered_close ctx htop hnoFB hnotC1 hexTrig

/-- A fixed source offset can be absorbed into the two base sequences before any further shifts. -/
theorem shiftFam_recenter {n m : List ℕ} {d x e k : ℕ} (hx : x ≤ d)
    {J : Finset ℕ} (hJ : ∀ j ∈ J, j ≤ e) :
    shiftFam (n.drop x) (m.drop (d-x)) e J k =
      shiftFam n m (d+e) (finsetAdd {x} J) k := by
  classical
  ext ab
  rcases ab with ⟨a,b⟩
  rw [mem_shiftFam_iff,mem_shiftFam_iff]
  constructor
  · rintro ⟨valid,j,hj,i,hi,ra,rb⟩
    refine ⟨valid,x+j,mem_finsetAdd_iff.mpr ⟨x,mem_singleton_self _,j,hj,rfl⟩,i,hi,?_,?_⟩
    · simpa only [List.drop_drop] using ra
    · have corr : d-x+(e-j)=d+e-(x+j) := by have := hJ _ hj;omega
      simpa only [List.drop_drop,corr] using rb
  · rintro ⟨valid,z,hz,i,hi,ra,rb⟩
    obtain ⟨y,hy,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hz
    obtain rfl := mem_singleton.mp hy
    refine ⟨valid,j,hj,i,hi,?_,?_⟩
    · simpa only [List.drop_drop] using ra
    · have corr : d-y+(e-j)=d+e-(y+j) := by have := hJ _ hj;omega
      simpa only [List.drop_drop,corr] using rb

/-- An empty side at a source offset stays empty after every further shift. -/
theorem shiftFam_expand_live {n m : List ℕ} {d e k : ℕ} {S J : Finset ℕ}
    (hJ : ∀ j ∈ J, j ≤ e) :
    shiftFam n m (d+e) (finsetAdd S J) k =
      shiftFam n m (d+e) (finsetAdd (S.filter (fun x => x<n.length ∧ d-x<m.length)) J) k := by
  classical
  ext ab
  rw [mem_shiftFam_iff,mem_shiftFam_iff]
  constructor
  · rintro ⟨valid,z,hz,i,hi,ra,rb⟩
    obtain ⟨x,hx,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hz
    have n0 := List.length_pos_iff.mpr valid.1
    have m0 := List.length_pos_iff.mpr valid.2
    have ncap := dropSeqIter_length_le (n.drop (x+j)) i
    have mcap := dropSeqIter_length_le (m.drop (d+e-(x+j))) (k-i)
    rw [← ra,List.length_drop] at ncap
    rw [← rb,List.length_drop] at mcap
    have live : x<n.length ∧ d-x<m.length := by have := hJ _ hj;omega
    exact ⟨valid,x+j,mem_finsetAdd_iff.mpr ⟨x,mem_filter.mpr ⟨hx,live⟩,j,hj,rfl⟩,i,hi,ra,rb⟩
  · rintro ⟨valid,z,hz,i,hi,ra,rb⟩
    obtain ⟨x,hx,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hz
    exact ⟨valid,x+j,mem_finsetAdd_iff.mpr ⟨x,(mem_filter.mp hx).1,j,hj,rfl⟩,i,hi,ra,rb⟩

set_option maxHeartbeats 1000000 in
/-- A proof for unshifted sources covers every source set with exactly one live offset.
Normalizing the source preserves both families, every trapped witness, and the graph. -/
theorem caseII_triggered_single_live_source_of_unshifted (c : CaseIICtx) (top : CaseIITopData c)
    (thin : c.ThinTopWithZeroBoundary) (single : (c.S.filter (fun x => x<c.n.length ∧ c.d-x<c.m.length)).card = 1) (noFit : ¬ HasFitBdry c)
    (notC1 : ¬ ∀ h ∈ Icc (c.T.min' c.hT_ne) c.D, IsZOCovered c h)
    (trigger : ∃ h ∈ c.T, ¬ IsZOCovered c h ∧ ∀ w : TrappedWitness c h, ¬ IsNoTrigBounded w)
    (unshifted : ∀ d : CaseIICtx, CaseIITopData d → d.ThinTopWithZeroBoundary → d.d=0 → ¬ HasFitBdry d →
      (¬ ∀ h ∈ Icc (d.T.min' d.hT_ne) d.D, IsZOCovered d h) →
      (∃ h ∈ d.T, ¬ IsZOCovered d h ∧ ∀ w : TrappedWitness d h, ¬ IsNoTrigBounded w) → d.Goal) : c.Goal := by
  obtain ⟨x,source⟩ := Finset.card_eq_one.mp single
  have hx : x ∈ c.S.filter (fun j => j<c.n.length ∧ c.d-j<c.m.length) := source ▸ mem_singleton_self _
  obtain ⟨xs,xn,xm⟩ := mem_filter.mp hx
  let a := c.n.drop x
  let b := c.m.drop (c.d-x)
  have recenter (e : ℕ) (J : Finset ℕ) (le : ∀ j ∈ J, j ≤ e) :
      shiftFam a b e J c.k = shiftFam c.n c.m (c.d+e) (finsetAdd c.S J) c.k := by
    rw [shiftFam_recenter (c.hS x xs) le,← source]
    exact (shiftFam_expand_live le).symm
  let F := shiftFam a b 0 {0} c.k
  have orig : F = c.F := by
    have addZero (S : Finset ℕ) : finsetAdd S {0} = S := by ext; simp [mem_finsetAdd_iff]
    simpa only [F,CaseIICtx.F,Nat.add_zero,addZero] using recenter 0 {0} (by simp)
  let J := achievableSet c.Ks c.X
  let R := shiftFam a b (0+c.Δ) (finsetAdd {0} J) c.k
  have residual : R = c.F' := by
    have zeroAdd : finsetAdd {0} J=J := by simp [finsetAdd]
    simpa only [R,CaseIICtx.F',CaseIICtx.S',J,zero_add,zeroAdd] using recenter c.Δ J (fun _ h => achievableSet_le_delta c.hnd h)
  have T : trappedLayers c.D c.Δ F R = c.T := by rw [orig,residual];rfl
  let d : CaseIICtx := {c with
    n:=a, m:=b, hn:=isValidSeq_drop c.hn x xn, hm:=isValidSeq_drop c.hm (c.d-x) xm, d:=0, S:={0}, hS:=by simp
    hG:=by change ArrowsFam c.G F; rw [orig]; exact c.hG
    hF'_lt:=by change targetLFam R < c.L_bound;rw [residual];exact c.hF'_lt
    hFsub_lt:=fun L val rows arr => c.hFsub_lt L val (fun h hh => by change layerW L h ≤ layerW c.F h;rw [← orig];exact rows h hh) arr
    hWD1:=by change layerW F _ ≤ _;rw [orig];exact c.hWD1
    h1_untrapped:=by change layerW F 1 ≤ c.Δ+layerW R 1;rw [orig,residual];exact c.h1_untrapped
    hT_ne:=by change (trappedLayers c.D c.Δ F R).Nonempty;rw [T];exact c.hT_ne }
  have eqF : d.F=c.F := orig
  have eqR : d.F'=c.F' := residual
  have eqT : d.T=c.T := T
  have newTop : CaseIITopData d := {top with
    hell:=by rw [eqF];exact top.hell
    hnu:=by rw [eqF];exact top.hnu
    hL_eq:=by rw [eqF];exact top.hL_eq
    hneed_eq:=by rw [eqF];exact top.hneed_eq
    hfive_pair:=fun degree three need => eqF ▸ top.hfive_pair degree three need
    hex_top:=by
      obtain ⟨a,b,m,fa,fb,sm,nu⟩ := top.hex_top
      exact ⟨a,b,(eqF.symm ▸ m),fa,fb,sm,nu⟩ }
  let restore {h : ℕ} (v : TrappedWitness d h) : TrappedWitness c h := {v with
    hhT:=by rw [← eqT];exact v.hhT
    hmem:=by rw [← eqF];exact v.hmem
    hWh:=by rw [← eqF];exact v.hWh
    hW'_lt:=by rw [← eqR];exact v.hW'_lt
    hW'_w:=by rw [← eqR];exact v.hW'_w
    hWh_hi:=by rw [← eqF];exact v.hWh_hi }
  have sameZO (h : ℕ) : IsZOCovered d h ↔ IsZOCovered c h := by
    unfold IsZOCovered
    rw [eqF]
    rfl
  have minEq : d.T.min' d.hT_ne=c.T.min' c.hT_ne := by
    simp only [eqT]
  have closed : d.Goal := by
    apply unshifted d newTop thin rfl
    · rintro ⟨h,hh,missing,v,fit⟩
      exact noFit ⟨h,eqT ▸ hh,fun z => missing ((sameZO h).mpr z),restore v,fit⟩
    · intro all
      exact notC1 (fun h hh => (sameZO h).mp (all h (minEq.symm ▸ hh)))
    · obtain ⟨h,hh,zo,unbounded⟩ := trigger
      exact ⟨h,eqT.symm ▸ hh,fun z => zo ((sameZO h).mp z),fun v => unbounded (restore v)⟩
  unfold CaseIICtx.Goal at closed ⊢
  rw [← eqF]
  exact closed

set_option linter.unusedVariables false in
/-- One zero-boundary component pays the entire Triggered branch at top width one
when the original family has a single live offset. Other components may remain. -/
theorem caseII_triggered_thin_top_close (c : CaseIICtx) (top : CaseIITopData c)
    (thin : c.ThinTopWithZeroBoundary) (single : (c.S.filter (fun x => x < c.n.length ∧ c.d - x < c.m.length)).card = 1) (noFit : ¬ HasFitBdry c)
    (notC1 : ¬ ∀ h ∈ Icc (c.T.min' c.hT_ne) c.D, IsZOCovered c h)
    (trigger : ∃ h ∈ c.T, ¬ IsZOCovered c h ∧ ∀ w : TrappedWitness c h, ¬ IsNoTrigBounded w) : c.Goal := by
  exact caseII_triggered_close c top noFit notC1 trigger

set_option linter.unusedVariables false in
/-- A singleton extraction forces a zero-boundary component and top width at most one. -/
theorem caseII_triggered_singleton_close (c : CaseIICtx) (top : CaseIITopData c)
    (one : c.Ks.length = 1) (single : (c.S.filter (fun x => x < c.n.length ∧ c.d - x < c.m.length)).card = 1)
    (noFit : ¬ HasFitBdry c) (notC1 : ¬ ∀ h ∈ Icc (c.T.min' c.hT_ne) c.D, IsZOCovered c h)
    (trigger : ∃ h ∈ c.T, ¬ IsZOCovered c h ∧ ∀ w : TrappedWitness c h, ¬ IsNoTrigBounded w) :
    c.Goal := by
  exact caseII_triggered_close c top noFit notC1 trigger

end Erdos561
