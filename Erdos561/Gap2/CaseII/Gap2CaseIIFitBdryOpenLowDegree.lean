module
public import Erdos561.Gap2.CaseII.Gap2CaseIIFitBdryOpenShortAllocation
public section
open Finset SimpleGraph
open scoped Classical
namespace Erdos561

private def pure_row {c : CaseIICtx} {j} (w : TrappedWitness c j) (h : ℕ) :=
  layerW c.F h + w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)

private theorem anchor_row {c : CaseIICtx} {j} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) : pure_row w j := by
  have f := fitBdry_open_multi_compare_witness w w top.hk0
  rw [o.hu1,show w.v=j by have := w.huv; have := o.hu1; omega,countGe_one_eq_length w.ha'] at f
  exact f

private lemma tails {c : CaseIICtx} {j} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (low : c.D≤6) :
    j≤3 ∧ w.w_star+2≤2*w.a'.length ∧ (∀ h,j≤h → h*countGe w.b' h≤w.w_star) := by
  have sh : w.a'.length≤w.w_star := by have f := o.hfitA; rw [w.hK_card] at f; omega
  have bd : w.b_star≤1 := top.hbdry7 _ w.hK (by omega)
  have hj := w.hh_bounds.1
  have cut := fitBdry_open_anchor_cutoff w top o
  have src := anchor_row top w o
  have cap := fitBdry_open_budget_reserve w sh hj o.hnotZO src
  have hv := w.hyv_hi
  change countGe w.b' w.v≤w.w_star-c.X.card at hv
  rw [show w.v=j by have := w.huv; have := o.hu1; omega] at hv
  have pack : (w.b'.filter (fun x => decide (j≤x))).sum≤w.w_star := by omega
  have tail (l : List ℕ) {h t : ℕ} (ht : h≤t) :
      (l.filter (fun x => decide (t≤x))).sum≤(l.filter (fun x => decide (h≤x))).sum := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih =>
      by_cases high : t≤x
      · simpa only [List.filter_cons,high,ht.trans high,decide_true,if_true,List.sum_cons,Nat.add_le_add_iff_left] using ih
      · by_cases ok : h≤x
        · simpa only [List.filter_cons,high,ok,decide_false,decide_true,Bool.false_eq_true,if_false,if_true,List.sum_cons] using ih.trans (Nat.le_add_left _ x)
        · simpa only [List.filter_cons,high,ok,decide_false,Bool.false_eq_true,if_false] using ih
  have all (h) (up : j≤h) := (fitBdry_open_filtered_mul w.b' h).trans ((tail w.b' up).trans pack)
  have two := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans (all j le_rfl)
  have gt : c.Δ<layerW c.F j := by
    by_contra! le
    exact o.hnotZO ⟨0,j-1,zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩
  change layerW c.F j+w.w_star≤c.Δ+(w.a'.length+countGe w.b' j-1) at src
  exact ⟨by omega,by omega,all⟩

private theorem interior_row {c : CaseIICtx} {j h U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (low : c.D≤6)
    (hu : 2≤U) (hv : j≤V) (raw : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    layerW c.F h≤c.Δ ∧ (3≤V → 6*layerW c.F h+w.w_star≤6*c.Δ) := by
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  by_cases empty : layerW c.F h=0
  · omega
  have bound := fitBdry_realized_width top.hk0 w (show layerW c.F h+c.d+1=countGe c.n U+countGe c.m V by omega)
  have f : w.a'.length+countGe w.a' 2≤w.w_star := by
    have sh := o.hfitA
    rw [w.hK_card] at sh
    have fit := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
    have cnt := mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
    change 1*countGe w.a' 2≤excessSum w.a' at cnt
    omega
  have u := countGe_antitone_nat w.a' hu
  obtain ⟨_,half,tail⟩ := tails top w o low
  have y := tail V hv
  have two := Nat.mul_le_mul_right (countGe w.b' V) (w.hh_bounds.1.trans hv)
  refine ⟨by omega,fun three => ?_⟩
  have := Nat.mul_le_mul_right (countGe w.b' V) three
  omega

private lemma reverse_raw {c : CaseIICtx} {h u v : ℕ}
    (raw : layerW c.F h=countGe c.n u+countGe c.m v-c.d-1) :
    layerW c.swap.F h=countGe c.swap.n v+countGe c.swap.m u-c.swap.d-1 := by
  rw [swap_layerW_F]
  change layerW c.F h=countGe c.m v+countGe c.n u-c.d-1
  rwa [Nat.add_comm (countGe c.m v)]

private lemma pure_or {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k) (o : FitBdryOneFitOverflow w)
    (p : FitBdryOneFitOverflow v) (low : c.D≤6) (hi : 2≤h) (gt : c.Δ<layerW c.F h) :
    pure_row w h ∨ pure_row v h := by
  by_cases we : h=j
  · subst h; exact .inl (anchor_row top w o)
  by_cases ve : h=k
  · subst h; exact .inr (anchor_row top.swap v p)
  rcases fitBdry_signed_endpoints top (by omega : 1≤h) (by omega : 0<layerW c.F h) with l|r|⟨u,b,lu,lb,eq,raw⟩
  · exact .inl (fitBdry_raw_end_residual top w l)
  · exact .inr (fitBdry_raw_end_residual top.swap v r)
  have uj := (tails top w o low).1
  have vk := (tails top.swap v p low).1
  by_cases tall : j≤b
  · exact ((Nat.not_lt_of_ge (interior_row top w o low lu tall raw).1) gt).elim
  have other := (interior_row top.swap v p low lb (by omega : k≤u) (reverse_raw raw)).1
  rw [swap_layerW_F] at other
  exact ((Nat.not_lt_of_ge other) gt).elim

private lemma no_violation {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w h) : ¬ pure_row w h := by
  intro eq
  have fit := o.hfitA
  rw [w.hK_card] at fit
  change layerW c.F h+w.w_star≤c.Δ+(w.a'.length+countGe w.b' h-1) at eq
  have gt := z.hgt
  omega

private lemma nonzo_cut {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k) (o : FitBdryOneFitOverflow w)
    (p : FitBdryOneFitOverflow v) (low : c.D≤6) (hi : 2≤h) (hn : ¬IsZOCovered c h) :
    h≤3 := by
  have gt : c.Δ<layerW c.F h := by
    by_contra! le
    exact hn ⟨0,h-1,zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩
  have lim {s : CaseIICtx} {i : ℕ} (t : CaseIITopData s) (a : TrappedWitness s i)
      (f : FitBdryOneFitOverflow a) (deg : s.D≤6) (nz : ¬IsZOCovered s h) (ep : pure_row a h) : h≤3 := by
    have sh : a.a'.length≤a.w_star := by have fit := f.hfitA; rw [a.hK_card] at fit; omega
    have bd : a.b_star≤1 := t.hbdry7 _ a.hK (by omega)
    have bound := fitBdry_open_pure_cutoff a sh hi nz ep
    omega
  rcases pure_or top w v o p low hi gt with l|r
  · exact lim top w o low hn l
  · exact lim top.swap v p low (fun z => hn ((isZOCovered_swap_iff c h).mp z)) r


private theorem top_pure {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (low : c.D≤6) : 8*tauAB c.G (c.D-1) 0+w.w_star≤8*c.Δ := by
  classical
  let I := c.Ks.toFinset
  have cover (K : Finset (Fin c.N)) (hk : K∈I) :
      ∃ Q ⊆ K, 8*Q.card≤7*(K.card/2) ∧ ∀ z∈K,z∉Q → 1≤degIn c.G Q z := by
    have mem := List.mem_toFinset.mp hk
    have bd := top.hbdry7 K mem (by omega)
    obtain ⟨_,four,defect,_⟩ := fitBdry_K_deg_props c mem
    obtain ⟨Q,sub,dom,price⟩ := exists_dom_set_deg5 c.G K _ four defect
    have odd := c.hodd K mem
    have sz := (c.hK_bounds mem).2.2.1
    refine ⟨Q,sub,?_,?_⟩
    · by_cases large : 12≤K.card/2
      · omega
      · interval_cases h : K.card/2 <;> omega
    · intro z hz nz
      obtain ⟨v,hv,adj⟩ := (dom z hz).resolve_left nz
      rw [degIn_eq_card_nbrIn]
      exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,adj.symm⟩⟩
  let part (K : Finset (Fin c.N)) := if hk : K∈I then (cover K hk).choose else ∅
  let Q := I.biUnion part
  have bound (K : Finset (Fin c.N)) (hk : K∈I) : 8*(part K).card≤7*(K.card/2) := by
    simpa only [part,dif_pos hk] using (cover K hk).choose_spec.2.1
  have kept K (m : K∈c.Ks) z (hz : z∈K) (nz : z∉Q) : 1≤degIn c.G Q z := by
    have hk : K∈I := List.mem_toFinset.mpr m
    have sub : part K ⊆ Q := fun x hx => mem_biUnion.mpr ⟨K,hk,hx⟩
    have within : z∉part K := fun yes => nz (sub yes)
    simp only [part,dif_pos hk] at within
    have get := (cover K hk).choose_spec.2.2 z hz within
    apply get.trans (card_le_card (filter_subset_filter _ ?_))
    simpa only [part,dif_pos hk] using sub
  have d := c.hD5
  have tau := fitBdry_component_pure_tau Q kept (h:=c.D-1) (by omega)
  have zero : tauAB c.H (c.D-1) 0=0 := tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_right c.hdegH)
  rw [zero,Nat.add_zero] at tau
  have size := sum_le_sum bound
  rw [←Finset.mul_sum,←Finset.mul_sum] at size
  have sz := card_biUnion_le (s:=I) (t:=part)
  have included : w.w_star≤∑ K∈I,K.card/2 :=
    single_le_sum (f:=fun K : Finset (Fin c.N) => K.card/2) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr w.hK)
  have mass : (∑ K∈I,K.card/2)+c.X.card=c.Δ := by rw [List.sum_toFinset _ c.hnd]; rfl
  change Q.card≤_ at sz
  omega

private theorem top_saving {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k) (o : FitBdryOneFitOverflow w)
    (p : FitBdryOneFitOverflow v) (low : c.D≤6) :
    8*layerW c.F c.D+w.w_star≤8*c.Δ := by
  have d5 := c.hD5
  have ju := (tails top w o low).1
  have ku := (tails top.swap v p low).1
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  rcases fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega) with ep|⟨a,b,u,t,mem,lu,lt,eq,_,_,raw,_⟩
  · have bound := top_pure top w low
    omega
  · by_cases tall : 3≤t
    · have x := (interior_row top w o low lu (by omega : j≤t) raw).2 tall
      omega
    · have x := (interior_row top.swap v p low lt (by omega : k≤u) (reverse_raw raw)).2 (by omega)
      rw [swap_layerW_F,same,show c.swap.Δ=c.Δ from rfl] at x
      omega

private theorem charged {c : CaseIICtx} {j h} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hh : 2≤h) (hn : ¬IsZOCovered c h) (pure : pure_row w h)
    (bd : w.b_star≤1) :
    let g := layerW c.F h-c.Δ
    let d := layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))
    h*(g+d)≤w.w_star ∧ (h-1)*(g+d+c.X.card)≤excessSum w.b := by
  dsimp only
  have gt : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h := Nat.lt_of_not_ge
    (fun le => hn ⟨0,h-1,zero_add _,Or.inl rfl,le⟩)
  have sh : w.a'.length≤w.w_star := by have f := o.hfitA; rw [w.hK_card] at f; omega
  have cap := fitBdry_U_bound w o.hfitA hh
  change countGe w.b' h≤2*(w.w_star+1-w.a'.length)-excessSum w.a'+tauAB c.H 0 (h-1) at cap
  have pack := fitBdry_open_budget_reserve w sh hh hn pure
  have yl := fitBdry_countGe_le_wstar_of_not_ZO w hh hn (show _ by
    change layerW c.F h+w.w_star≤c.Δ+(w.a'.length+countGe w.b' h-1) at pure
    omega)
  have m := fitBdry_open_filtered_mul w.b' h
  have bound : h*countGe w.b' h≤w.w_star := by omega
  change layerW c.F h+w.w_star≤c.Δ+(w.a'.length+countGe w.b' h-1) at pure
  have pay : (layerW c.F h-c.Δ)+(layerW c.F h-(c.Δ+tauAB c.H 0 (h-1)))≤countGe w.b' h := by omega
  have full : (layerW c.F h-c.Δ)+(layerW c.F h-(c.Δ+tauAB c.H 0 (h-1)))+c.X.card≤countGe w.b h := by
    change _≤countGe (w.b.drop (w.W₂+c.X.card)) h at pay
    rw [ns_countGe_drop_antitone w.hb.2.2] at pay
    omega
  exact ⟨(Nat.mul_le_mul_left _ pay).trans bound,(Nat.mul_le_mul_left _ full).trans (mul_countGe_le_excessSum w.hb hh)⟩

set_option maxHeartbeats 800000 in
private theorem arithmetic (w X q E g₂ g₃ d₂ d₃ t₂ t₃ g₄ g₅ : ℕ)
    (h₂ : t₂+d₂=g₂) (h₃ : t₃+d₃=g₃)
    (fit : w≤2*(q+X)) (p₂ : 2*(g₂+d₂)≤w) (p₃ : 3*(g₃+d₃)≤w)
    (e₂ : g₂+d₂+X≤E) (e₃ : 2*(g₃+d₃+X)≤E) (p₄ : 4*g₄≤w) (p₅ : 5*g₅≤w) :
    4*(2*d₂+2*d₃+(t₂-q)+(t₃-q)+(g₄-q)+(g₅-q))≤4*E+w := by omega


/-- At degrees five and six the two opposite violations occupy the two
lowest nontrivial layers. The cost of both capped residual budgets fits in
the larger source forest together with the saving at the final layer. -/
theorem fitBdry_double_low_degree {c : CaseIICtx} {j k h r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k) (o : FitBdryOneFitOverflow w)
    (p : FitBdryOneFitOverflow v) (z : FitBdryViolatingSlice w h) (y : FitBdryViolatingSlice v r)
    (low : c.D≤6) : c.Goal := by
  let W := layerW c.F
  let T h := tauAB c.H 0 (h-1)
  let g h := W h-c.Δ
  let d h := W h-(c.Δ+T h)
  let E := max (excessSum w.b) (excessSum v.b)
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have nz : ¬IsZOCovered c r := fun t => y.hnotZO ((isZOCovered_swap_iff c r).mpr t)
  have hl := (mem_Icc.mp z.hh).1
  have rl := (mem_Icc.mp y.hh).1
  have first := nonzo_cut top w v o p low hl z.hnotZO
  have second := nonzo_cut top w v o p low rl nz
  have diff : h≠r := by
    rintro rfl
    have gt : c.Δ<W h := by change c.Δ<layerW c.F h; have := z.hgt; omega
    exact (pure_or top w v o p low hl gt).elim (no_violation w o z) (no_violation v p y)
  have bad (i : ℕ) (lo : 2≤ i) (up : i≤3) : ¬IsZOCovered c i := by
    rcases (show i=h ∨ i=r by omega) with e|e
    · exact e ▸ z.hnotZO
    · exact e ▸ nz
  have badrows (i : ℕ) (lo : 2≤ i) (up : i≤3) :
      c.Δ+T i<W i ∧ i*(g i+d i)≤w.w_star ∧ (i-1)*(g i+d i+c.X.card)≤E := by
    have hn := bad i lo up
    have gt : c.Δ+T i<W i := Nat.lt_of_not_ge (fun le => hn ⟨0,i-1,zero_add _,Or.inl rfl,le⟩)
    refine ⟨gt,?_⟩
    rcases pure_or top w v o p low lo (show c.Δ<W i by omega) with l|r
    · obtain ⟨a,b⟩ := charged w o lo hn l (top.hbdry7 _ w.hK (by omega))
      exact ⟨a,b.trans (le_max_left ..)⟩
    · have ns : ¬IsZOCovered c.swap i := fun z => hn ((isZOCovered_swap_iff c i).mp z)
      obtain ⟨a,b⟩ := charged v p lo ns r (top.swap.hbdry7 _ v.hK (by change c.D≤7; omega))
      simp only [swap_layerW_F,same] at a b
      exact ⟨a,b.trans (le_max_right ..)⟩
  obtain ⟨g2,p2,b2⟩ := badrows 2 (by decide) (by decide)
  obtain ⟨g3,p3,b3⟩ := badrows 3 (by decide) (by decide)
  have higher (i : ℕ) (hi : 4≤ i) : W i≤c.Δ+T i ∧ i*g i≤w.w_star := by
    have good : W i≤c.Δ+T i := by
      by_contra! gt
      have cut := nonzo_cut top w v o p low (by omega) (fitBdry_hits_not_zo gt)
      omega
    refine ⟨good,?_⟩
    by_cases gt : c.Δ<W i
    · have pay {t : CaseIICtx} {a : ℕ} (t0 : CaseIITopData t) (s : TrappedWitness t a)
          (oa : FitBdryOneFitOverflow s) (e : t.D≤6) (pr : pure_row s i) :
          i*(layerW t.F i-t.Δ)≤s.w_star := by
        have ⟨u,_,u2⟩ := tails t0 s oa e
        have sm : s.a'.length≤s.w_star := by have f := oa.hfitA; rw [s.hK_card] at f; omega
        change layerW t.F i+s.w_star≤t.Δ+(s.a'.length+countGe s.b' i-1) at pr
        exact (Nat.mul_le_mul_left i (by omega : layerW t.F i-t.Δ≤countGe s.b' i)).trans (u2 i (by omega))
      rcases pure_or top w v o p low (by omega) gt with l|r
      · exact pay top w o low l
      · simpa only [W,g,swap_layerW_F,same,show c.swap.Δ=c.Δ from rfl] using pay top.swap v p low r
    · change i*(W i-c.Δ)≤_
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt gt),mul_zero]
      exact Nat.zero_le _
  obtain ⟨good4,p4⟩ := higher 4 (by decide)
  obtain ⟨good5,p5⟩ := higher 5 (by decide)
  have finalRow := top_saving top w v o p low
  change 8*W c.D+w.w_star≤8*c.Δ at finalRow
  have d5 := c.hD5
  have ex (q : ℕ) (half : w.w_star≤2*(q+c.X.card))
      (vol : 2*W 1+E+(∑ i∈Icc 2 c.D,T i)+(∑ i∈Icc 2 c.D,min q (T i))
        ≤2*(c.Δ+c.H.edgeSet.ncard)+c.Ks.length) : c.Goal := by
    have e2 : T 2+d 2=g 2 := by dsimp [g,d]; omega
    have e3 : T 3+d 3=g 3 := by dsimp [g,d]; omega
    have deb := arithmetic _ _ _ _ _ _ _ _ _ _ _ _ e2 e3 half p2 p3
      (by omega : g 2+d 2+c.X.card≤E) (by omega : 2*(g 3+d 3+c.X.card)≤E) p4 p5
    have low2 : W 2=c.Δ+T 2+d 2 := by dsimp [d]; omega
    have low3 : W 3=c.Δ+T 3+d 3 := by dsimp [d]; omega
    have row4 : 2*W 4≤2*c.Δ+T 4+min q (T 4)+(g 4-q) := by dsimp [g]; omega
    have row5 : 2*W 5≤2*c.Δ+T 5+min q (T 5)+(g 5-q) := by dsimp [g]; omega
    have q2 : T 2≤min q (T 2)+(T 2-q) := by omega
    have q3 : T 3≤min q (T 3)+(T 3-q) := by omega
    have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard≤c.G.edgeSet.ncard := c.he_tot
    have nb := c.hneed
    change (∑i∈Icc 1 c.D,W i)+c.need≤c.G.edgeSet.ncard
    rw [show Icc 1 c.D=insert 1 (Icc 2 c.D) by ext i; simp only [mem_Icc,mem_insert]; omega,sum_insert (by simp)]
    rcases (show c.D=5 ∨ c.D=6 by omega) with eq|eq
    · have sum5 (f : ℕ → ℕ) : (∑ i∈Icc 2 5,f i)=f 2+f 3+f 4+f 5 := by
        rw [show Icc 2 5=({2,3,4,5} : Finset ℕ) by decide]; simp; omega
      rw [eq,sum5,sum5] at vol
      rw [eq] at finalRow he
      rw [eq,sum5]
      linarith only [vol,low2,low3,row4,q2,q3,deb,finalRow,he,nb,Nat.zero_le (g 5-q),
        Nat.zero_le (T 5),Nat.zero_le (min q (T 5))]
    · have sum6 (f : ℕ → ℕ) : (∑ i∈Icc 2 6,f i)=f 2+f 3+f 4+f 5+f 6 := by
        rw [show Icc 2 6=({2,3,4,5,6} : Finset ℕ) by decide]; simp; omega
      rw [eq,sum6,sum6] at vol
      rw [eq] at finalRow he
      rw [eq,sum6]
      linarith only [vol,low2,low3,row4,row5,q2,q3,deb,finalRow,he,nb,
        Nat.zero_le (T 6),Nat.zero_le (min q (T 6))]
  have volume {t : CaseIICtx} {a : ℕ} (t0 : CaseIITopData t) (s : TrappedWitness t a)
      (os : FitBdryOneFitOverflow s) :
      2*layerW t.F 1+excessSum s.b+(∑ i∈Icc 2 t.D,tauAB t.H 0 (i-1))+
        (∑ i∈Icc 2 t.D,min (s.a'.length-t.X.card-1) (tauAB t.H 0 (i-1)))≤
        2*(t.Δ+t.H.edgeSet.ncard)+t.Ks.length := by
    have v1 := fitBdry_source_volume t0 s os
    have n := card_le_card (sdiff_subset : t.Ks.toFinset \ s.Ks₁ ⊆ t.Ks.toFinset)
    rw [List.toFinset_card_of_nodup t.hnd] at n
    omega
  by_cases big : excessSum v.b≤excessSum w.b
  · refine ex (w.a'.length-c.X.card-1) ?_ ?_
    · have := (tails top w o low).2.1; omega
    · simpa only [E,max_eq_left big] using volume top w o
  · refine ex (v.a'.length-c.X.card-1) ?_ ?_
    · have := (tails top.swap v p low).2.1; omega
    · have z' := volume top.swap v p
      have sx : c.swap.X.card=c.X.card := rfl
      simp only [swap_layerW_F,sx] at z'
      change 2*W 1+excessSum v.b+(∑ i∈Icc 2 c.D,T i)+(∑ i∈Icc 2 c.D,min _ (T i))≤
        2*(c.Δ+c.H.edgeSet.ncard)+c.Ks.length at z'
      simpa only [E,max_eq_right (by omega : excessSum w.b≤excessSum v.b)] using z'

end Erdos561
