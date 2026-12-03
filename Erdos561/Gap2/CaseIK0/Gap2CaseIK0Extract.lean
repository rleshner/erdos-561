module

public import Erdos561.Step3.Step3Branch1
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0Layer
public import Erdos561.Gap2.CaseIK0.Gap2CaseIK0Dom
public import Erdos561.Gap2.Core.Gap2SymmGrid

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Branch I Oriented Lovász + Greedy Extraction -/

/-- The component list and greedy cover used on both sides of the first-layer split. -/
structure Branch1Extraction {N : ℕ} (G : SimpleGraph (Fin N)) (D a₁ b₁ : ℕ) where
  α : ℕ
  β : ℕ
  Ks : List (Finset (Fin N))
  X : Finset (Fin N)
  hα : 3 ≤ α
  hβ : 2 ≤ β
  hsum : α + β = D
  hnd : Ks.Nodup
  hdisj : Ks.Pairwise Disjoint
  hne : Ks ≠ []
  hcomp : ∀ K ∈ Ks, LovaszComp G D α β K
  hmultiple : 1 ≤ (Ks.map (bdryDef G D)).sum → 2 ≤ Ks.length
  hbdry3 : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1
  hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1
  hbdry_min : ∀ K ∈ Ks, min a₁ b₁ = 3 → bdryDef G D K ≤ 1
  hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K
  hweight : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum
  htau : tauAB G (a₁ - 1) (b₁ - 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum
  htau_reserve : tauAB G (a₁ - 1) (b₁ - 1) + (D - 1) / 3 ≤
    (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  htau_five_strict : D=5 → tauAB G (a₁-1) (b₁-1) < Ks.length
  htau_count : ∀ B, (∀ K ∈ Ks, max 1 (bdryDef G D K) ≤ B) →
    tauAB G (a₁-1) (b₁-1) ≤ Ks.length ∨
      tauAB G (a₁-1) (b₁-1) ≤ (Ks.length-1)*B ∧ (Even D → D ≤ (β-α)*Ks.length)
  htau_omit : ∀ J ∈ Ks, 2 ≤ Ks.length → tauAB G (a₁ - 1) (b₁ - 1) ≤
    ((Ks.erase J).map (fun K => (D - bdryDef G D K) / 2)).sum
  hbudget : (Ks.map (fun K => max 1 (bdryDef G D K))).sum + Ks.length ≤
    (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  hbudget_min : min a₁ b₁ = 3 → 2 * (Ks.map (fun K => max 1 (bdryDef G D K))).sum ≤
    (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  hedges : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
    (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard
  hdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1
  hcover : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
    (delIntEdgesList G Ks).edgeSet.ncard

lemma Branch1Extraction.oddComponents {N D a₁ b₁ : ℕ} {G : SimpleGraph (Fin N)}
    (e : Branch1Extraction G D a₁ b₁) (K) (hK : K ∈ e.Ks) : OddDegDComp G D K :=
  let hc := e.hcomp K hK
  ⟨hc.hconn, hc.hodd, hc.hge, hc.hge_odd, hc.hdeg_G, hc.hb_le, hc.hb_par⟩

theorem exists_branch1Extraction {N D a₁ b₁ : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hnoCol0 : ¬ HasABColoring G (a₁ - 1) (b₁ - 1)) :
    Nonempty (Branch1Extraction G D a₁ b₁) := by
  have hnotEE := not_even_even_of_not_hasABColoring (show (a₁ - 1) + (b₁ - 1) = D by omega) hdeg hnoCol0
  -- Orient `(α, β)` with `3 ≤ α`, `2 ≤ β`, `α + β = D`, `hpar_orient`, and `{α, β} = {a₁ - 1, b₁ - 1}`.
  have horient : ∃ α β : ℕ, 3 ≤ α ∧ 2 ≤ β ∧ α + β = D ∧
      tauAB G α β = tauAB G (a₁ - 1) (b₁ - 1) ∧
      ¬ HasABColoring G α β ∧
      ((Odd D → Odd α ∧ Even β) ∧ (Even D → Odd α ∧ Odd β ∧ α ≤ β)) ∧
      (min a₁ b₁ = 3 → α = D - 2) := by
    by_cases hD_odd : Odd D
    · by_cases ha_odd : Odd (a₁ - 1)
      · refine ⟨a₁ - 1, b₁ - 1, ?_, by omega, by omega, rfl, hnoCol0,
          ⟨fun _ => ⟨ha_odd, by rcases hD_odd with ⟨p, hp⟩; rcases ha_odd with ⟨q, hq⟩; exact ⟨p - q, by omega⟩⟩,
           fun hEv => absurd hEv (Nat.not_even_iff_odd.mpr hD_odd)⟩, ?_⟩
        · rcases ha_odd with ⟨q, hq⟩; omega
        · intro hm3
          have hb3 : b₁ = 3 := by
            by_contra hne
            have ha3 : a₁ = 3 := by omega
            rcases ha_odd with ⟨q, hq⟩; omega
          omega
      · have ha_ev : Even (a₁ - 1) := Nat.not_odd_iff_even.mp ha_odd
        have hb_odd : Odd (b₁ - 1) := by
          rcases hD_odd with ⟨p, hp⟩; rcases ha_ev with ⟨q, hq⟩; exact ⟨p - q, by omega⟩
        refine ⟨b₁ - 1, a₁ - 1, ?_, by omega, by omega, tauAB_comm G _ _,
          fun h => hnoCol0 ((hasABColoring_comm G _ _).mpr h),
          ⟨fun _ => ⟨hb_odd, ha_ev⟩, fun hEv => absurd hEv (Nat.not_even_iff_odd.mpr hD_odd)⟩, ?_⟩
        · rcases hb_odd with ⟨q, hq⟩; omega
        · intro hm3
          have ha3 : a₁ = 3 := by
            by_contra hne
            have hb3 : b₁ = 3 := by omega
            rcases hb_odd with ⟨q, hq⟩; omega
          omega
    · have hD_ev : Even D := Nat.not_odd_iff_even.mp hD_odd
      have ha_odd : Odd (a₁ - 1) := by
        by_contra hno; have ha_ev := Nat.not_odd_iff_even.mp hno
        have hb_ev : Even (b₁ - 1) := by rcases hD_ev with ⟨p, hp⟩; rcases ha_ev with ⟨q, hq⟩; exact ⟨p - q, by omega⟩
        exact hnotEE ⟨ha_ev, hb_ev⟩
      have hb_odd : Odd (b₁ - 1) := by
        rcases hD_ev with ⟨p, hp⟩; rcases ha_odd with ⟨q, hq⟩; exact ⟨p - q - 1, by omega⟩
      have hm3_imp : min a₁ b₁ = 3 → False := fun hm3 => by
        rcases ha_odd with ⟨q1, hq1⟩; rcases hb_odd with ⟨q2, hq2⟩; omega
      by_cases hle : a₁ ≤ b₁
      · refine ⟨a₁ - 1, b₁ - 1, by rcases ha_odd with ⟨q, hq⟩; omega, by omega, by omega, rfl, hnoCol0,
          ⟨fun hO => absurd hO hD_odd, fun _ => ⟨ha_odd, hb_odd, by omega⟩⟩, fun h => False.elim (hm3_imp h)⟩
      · refine ⟨b₁ - 1, a₁ - 1, by rcases hb_odd with ⟨q, hq⟩; omega, by omega, by omega, tauAB_comm G _ _,
          fun h => hnoCol0 ((hasABColoring_comm G _ _).mpr h),
          ⟨fun hO => absurd hO hD_odd, fun _ => ⟨hb_odd, ha_odd, by omega⟩⟩, fun h => False.elim (hm3_imp h)⟩
  obtain ⟨α, β, hα3, hβ2, hαβ, htau_eq, hnoCol, hpar, hm3_α⟩ := horient
  obtain ⟨Ks, hreserve, hnd, hdisj, hKne, hcomp, hrem_col, he_del, _, _, _, _, _, hmultiple⟩ :=
    iterated_lovasz_extraction_with_omit_reserve G D α β (by omega) (by omega) (by omega) hαβ hdeg hnoCol hpar
  obtain ⟨X, hH_deg, _, he_X⟩ := greedy_deg_extract (delIntEdgesList G Ks) D (by omega)
  have hbdry3 : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1 := fun K hK => by
    have := (branch1_lovaszComp_bounds hD hα3 (hcomp K hK)).1; omega
  have hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1 := fun K hK h7 => by
    have h1 := hbdry3 K hK; have h2 := (hcomp K hK).hb_par; omega
  have hbdry_m3 : ∀ K ∈ Ks, min a₁ b₁ = 3 → bdryDef G D K ≤ 1 := fun K hK hm3 => by
    have h1 := (hcomp K hK).hab_lt; rw [hm3_α hm3] at h1
    by_contra hgt; push Not at hgt
    have : 2 * (D - 2) ≤ (D - 2) * bdryDef G D K := by
      rw [mul_comm]; exact Nat.mul_le_mul_left (D - 2) (by omega)
    omega
  have hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K := fun K hK => by
    unfold bdryDef
    refine Finset.sum_le_sum (fun v hv => ?_)
    have hle : (delIntEdgesList G Ks).degree v ≤ (delIntEdges G K).degree v := by
      rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree,
          ← (delIntEdges G K).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun w hw => ?_)
      rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw
      rw [mem_neighborFinset, delIntEdges_adj]
      exact ⟨hw.1, fun ⟨h1, h2⟩ => hw.2 K hK ⟨h1, h2⟩⟩
    have hsp := delIntEdges_degree_inside G K v hv
    rw [(hcomp K hK).hdeg_G v hv] at hsp
    omega
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; refine List.map_congr_left (fun K hK => by have := lovaszComp_card_eq (hcomp K hK); omega)
  have htau_ub : tauAB G (a₁ - 1) (b₁ - 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum := by
    rw [← htau_eq]; exact tauAB_le_sum_max_one_bdry Ks hdisj hcomp hrem_col
  obtain ⟨L, hsub, hcol, hreserve, reserveOmit, spare⟩ := hreserve hα3 hD
  have htau_reserve := (Nat.add_le_add_right
    (tauAB_le_sum_max_one_bdry L (hdisj.sublist hsub)
      (fun K hK => hcomp K (hsub.subset hK)) hcol) ((D - 1) / 3)).trans hreserve
  rw [htau_eq] at htau_reserve
  have htau_omit (J) (mem : J∈Ks) (two : 2≤Ks.length) : tauAB G (a₁-1) (b₁-1) ≤
      ((Ks.erase J).map (fun K=>(D-bdryDef G D K)/2)).sum := by
    have bound := reserveOmit J mem two
    have pay := tauAB_le_sum_max_one_bdry L (hdisj.sublist hsub)
      (fun K hK => hcomp K (hsub.subset hK)) hcol
    rw [htau_eq] at pay
    have credit : (Ks.map (fun K=>(D-bdryDef G D K)/2)).sum = (D-bdryDef G D J)/2+
        ((Ks.erase J).map (fun K=>(D-bdryDef G D K)/2)).sum :=
      ((List.perm_cons_erase mem).map (fun K=>(D-bdryDef G D K)/2)).sum_eq
    omega
  have htau_five_strict (degree : D=5) : tauAB G (a₁-1) (b₁-1) < Ks.length := by
    have one (K) (mem : K∈Ks) : bdryDef G D K=1 := by
      have l := hbdry7 K mem (by omega)
      have p := (hcomp K mem).hb_par
      omega
    have short : L.length<Ks.length := by
      rcases spare with yes|no
      · exact yes
      · obtain ⟨K,mem⟩ := List.exists_mem_of_ne_nil _ hKne
        have := one K mem
        have := no K mem
        omega
    have charge : L.map (fun K=>max 1 (bdryDef G D K))=L.map (fun _=>1) :=
      List.map_congr_left fun K mem=>by simp [one K (hsub.subset mem)]
    have bound := tauAB_le_sum_max_one_bdry L (hdisj.sublist hsub)
      (fun K hK => hcomp K (hsub.subset hK)) hcol
    rw [htau_eq,charge] at bound
    have le : tauAB G (a₁-1) (b₁-1) ≤ L.length := by simpa using bound
    omega
  have htau_count (B) (cap : ∀ K∈Ks,max 1 (bdryDef G D K)≤B) :
      tauAB G (a₁-1) (b₁-1) ≤ Ks.length ∨
        tauAB G (a₁-1) (b₁-1) ≤ (Ks.length-1)*B ∧ (Even D → D ≤ (β-α)*Ks.length) := by
    by_cases positive : 1 ≤ (Ks.map (bdryDef G D)).sum
    · obtain short | zero := spare
      · right
        have charge (P : List (Finset (Fin N))) (sub : P.Sublist Ks) :
            (P.map (fun Q=>max 1 (bdryDef G D Q))).sum ≤ P.length*B := by
          induction P with
          | nil => simp
          | cons Q P ih =>
            have tail := ih ((List.sublist_cons_self ..).trans sub)
            have head := cap Q (sub.subset (List.mem_cons_self ..))
            simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
            omega
        have pay := tauAB_le_sum_max_one_bdry L (hdisj.sublist hsub)
          (fun K hK => hcomp K (hsub.subset hK)) hcol
        rw [htau_eq] at pay
        exact ⟨pay.trans ((charge L hsub).trans (Nat.mul_le_mul_right _ (by omega))),
          fun even => ((hmultiple positive).2.2 even).2⟩
      · have null : (Ks.map (bdryDef G D)).sum=0 :=
          List.sum_eq_zero (fun _ hx => by obtain ⟨K,mem,rfl⟩:=List.mem_map.mp hx;exact zero K mem)
        omega
    · have zero (Q) (mem : Q∈Ks) : bdryDef G D Q=0 := by
        have := List.le_sum_of_mem (List.mem_map_of_mem (f:=bdryDef G D) mem)
        omega
      have ones : Ks.map (fun K=>max 1 (bdryDef G D K))=Ks.map (fun _=>1) :=
        List.map_congr_left fun Q mem=>by simp [zero Q mem]
      left
      rw [ones] at htau_ub
      simpa using htau_ub
  have hsum_bd := (branch1_Ks_sum_bounds hD hα3 Ks hcomp).1
  have hm3_2e : min a₁ b₁ = 3 → 2 * (Ks.map (fun K => max 1 (bdryDef G D K))).sum ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := fun hm3 => by
    have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, bdryDef G D K ≤ 1 ∧ (D - bdryDef G D K) % 2 = 0) →
        2 * (L.map (fun K => max 1 (bdryDef G D K))).sum ≤ (L.map (fun K => (D - bdryDef G D K) / 2)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K L' ih =>
        intro hL
        have hK1 := hL K (List.mem_cons_self ..)
        have hih := ih (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        simp only [List.map_cons, List.sum_cons]; omega
    exact haux Ks (fun K hK => ⟨hbdry_m3 K hK hm3, (hcomp K hK).hb_par⟩)
  exact ⟨{ α, β, Ks, X, hα := hα3, hβ := hβ2, hsum := hαβ, hnd, hdisj, hne := hKne,
           hcomp, hmultiple := fun h => (hmultiple h).1, hbdry3, hbdry7, hbdry_min := hbdry_m3,
           hbdry_deg, hweight := hw_eq, htau := htau_ub, htau_reserve, htau_omit, htau_count, htau_five_strict, hbudget := hsum_bd, hbudget_min := hm3_2e,
           hedges := he_del, hdeg := hH_deg, hcover := he_X }⟩

/-- Oriented Branch I extraction (`5 ≤ D`, `3 ≤ a₁`, `3 ≤ b₁`, `a₁ + b₁ = D + 2`, `1 ≤ tauAB G (a₁ - 1) (b₁ - 1)`):
extracts `(Ks, X)` with all `OddDegDComp`, boundary, `tauAB`, `e_const`, and degree-`D` greedy bounds. -/
theorem branch1_lovasz_extract {N D a₁ b₁ : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (htau_pos : 1 ≤ tauAB G (a₁ - 1) (b₁ - 1)) :
    ∃ (Ks : List (Finset (Fin N))) (X : Finset (Fin N)),
      Ks.Nodup ∧
      Ks.Pairwise Disjoint ∧
      Ks ≠ [] ∧
      (∀ K ∈ Ks, OddDegDComp G D K) ∧
      (∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1) ∧
      (∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1) ∧
      (∀ K ∈ Ks, min a₁ b₁ = 3 → bdryDef G D K ≤ 1) ∧
      (∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
      let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
      (Ks.map (fun K => K.card / 2)).sum = w_tot ∧
      tauAB G (a₁ - 1) (b₁ - 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum ∧
      (Ks.map (fun K => max 1 (bdryDef G D K))).sum + Ks.length ≤ e_const ∧
      (min a₁ b₁ = 3 → 2 * (Ks.map (fun K => max 1 (bdryDef G D K))).sum ≤ e_const) ∧
      G.edgeSet.ncard = D * w_tot + e_const + (delIntEdgesList G Ks).edgeSet.ncard ∧
      (∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) ∧
      D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
        (delIntEdgesList G Ks).edgeSet.ncard := by
  have hnoCol0 : ¬ HasABColoring G (a₁ - 1) (b₁ - 1) := fun hcol => by
    have h0 : tauAB G (a₁ - 1) (b₁ - 1) ≤ (∅ : Finset (Fin N)).card := by
      apply tauAB_le_of_coloring; simpa [deleteVertsEdges] using hcol
    simp at h0; omega
  obtain ⟨e⟩ := exists_branch1Extraction hD hdeg ha₁ hb₁ hab hnoCol0
  exact ⟨e.Ks, e.X, e.hnd, e.hdisj, e.hne, e.oddComponents, e.hbdry3, e.hbdry7, e.hbdry_min,
    e.hbdry_deg, e.hweight, e.htau, e.hbudget, e.hbudget_min, e.hedges, e.hdeg, e.hcover⟩

/-! ### 2. Gap-Split Extraction from `1 ∈ T` (`k = 0`) -/

/-- **Gap-Split Extractor (`k = 0`, `1 ∈ T`)**:
When `Δ + layerW F' 1 < layerW F 1` (with `F' = shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0`),
extracts `K* ∈ Ks` and `Ks₁ ⊆ Ks.toFinset.erase K*` giving the symmetric gap-split bounds:
`X.card + 2 ≤ w*`, `W₁ + X.card + 2 ≤ a_top.length ≤ W₁ + w*`,
`W₂ + X.card + 2 ≤ b_top.length ≤ W₂ + w*`, `W₁ + W₂ + w* + X.card = Δ`,
and `w* + 2 ≤ (a_top.drop W₁).length + (b_top.drop (W₂ + X.card)).length`. -/
theorem gap2_k0_gap_split_of_one_in_T {N : ℕ}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (X : Finset (Fin N))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hW1 : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (h1T : ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 1 < layerW (shiftFam n m d S 0) 1) :
    ∃ K_star ∈ Ks, ∃ Ks₁ ⊆ Ks.toFinset.erase K_star,
      let w := K_star.card / 2
      let W₁ := ∑ K ∈ Ks₁, K.card / 2
      let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
      W₁ + W₂ + w + X.card = (Ks.map (fun K => K.card / 2)).sum + X.card ∧
      X.card + 2 ≤ w ∧
      W₁ + X.card + 2 ≤ a_top.length ∧ a_top.length ≤ W₁ + w ∧
      W₂ + X.card + 2 ≤ b_top.length ∧ b_top.length ≤ W₂ + w ∧
      w + 2 ≤ (a_top.drop W₁).length + (b_top.drop (W₂ + X.card)).length := by
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have ha_pos := isValidSeq_length_pos ha_val; have hb_pos := isValidSeq_length_pos hb_val
  obtain ⟨_, x0, hx0S, c0, hc0, hx0_a, hx0_b⟩ := mem_shiftFam_iff.mp hmem
  have hc0z : c0 = 0 := by omega
  subst hc0z; dsimp only at hx0_a hx0_b
  rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hx0_a
  rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hx0_b
  have hx0_le := hS x0 hx0S
  have ha_len : a_top.length = n.length - x0 := by rw [hx0_a, List.length_drop]
  have hb_len : b_top.length = m.length - (d - x0) := by rw [hx0_b, List.length_drop]
  -- Any `t_val ∈ achievableSet Ks X` with `t_val < a_top.length` and `Δ - t_val < b_top.length`
  -- puts `(a_top.drop t_val, b_top.drop (Δ - t_val)) ∈ F'`, contradicting `h1T`!
  have hmiss : ∀ t_val, t_val ∈ achievableSet Ks X → t_val < a_top.length → Δ - t_val < b_top.length → False := by
    intro t_val ht_ach ht_a ht_b
    have ht_le : t_val ≤ Δ := achievableSet_le_delta hnd ht_ach
    set a1 := n.drop (x0 + t_val)
    set b1 := m.drop (d + Δ - (x0 + t_val))
    have ha1_eq : a1 = a_top.drop t_val := by
      dsimp only [a1]; rw [hx0_a, List.drop_drop, add_comm]
    have hb1_eq : b1 = b_top.drop (Δ - t_val) := by
      have hidx : d + Δ - (x0 + t_val) = (d - x0) + (Δ - t_val) := by omega
      dsimp only [b1]; rw [hx0_b, List.drop_drop, hidx]
    have ha1_len : a1.length = a_top.length - t_val := by rw [ha1_eq, List.length_drop]
    have hb1_len : b1.length = b_top.length - (Δ - t_val) := by rw [hb1_eq, List.length_drop]
    have ha1_ne : a1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hb1_ne : b1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmem' : (a1, b1) ∈ F' := mem_shiftFam_iff.mpr
      ⟨⟨ha1_ne, hb1_ne⟩, x0 + t_val, mem_finsetAdd_iff.mpr ⟨x0, hx0S, t_val, ht_ach, rfl⟩, 0, le_rfl,
       by rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))],
       by rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]⟩
    have hlen' : a1.length + b1.length - 1 ≤ lenFam F' :=
      Finset.le_sup (f := fun p : List ℕ × List ℕ => p.1.length + p.2.length - 1) hmem'
    have hW1' : lenFam F' ≤ layerW F' 1 := by
      unfold layerW
      have hall : Finset.Icc 2 (lenFam F' + 1) ⊆
          (Finset.Icc 2 (lenFam F' + 1)).filter (fun j => 1 ≤ ellFam F' j) := by
        intro j hj; refine Finset.mem_filter.mpr ⟨hj, ?_⟩
        have hF'v := isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
        have hF'ne : F'.Nonempty := ⟨(a1, b1), hmem'⟩
        obtain ⟨q, hq, hqmax⟩ := Finset.exists_mem_eq_sup F' hF'ne (fun p => p.1.length + p.2.length - 1)
        have hq1 := isValidSeq_length_pos (hF'v q hq).1; have hq2 := isValidSeq_length_pos (hF'v q hq).2
        have hj2 := (Finset.mem_Icc.mp hj).1; have hjhi := (Finset.mem_Icc.mp hj).2
        have hlen_eq : lenFam F' = q.1.length + q.2.length - 1 := hqmax
        set i0 := min (q.1.length - 1) (j - 2); set k0 := j - 2 - i0
        have hi0 : i0 < q.1.length := by omega
        have hk0 : k0 < q.2.length := by omega
        have hpos1 : 1 ≤ q.1[i0]'hi0 := isValidSeq_pos (hF'v q hq).1 ⟨i0, hi0⟩
        have hpos2 : 1 ≤ q.2[k0]'hk0 := isValidSeq_pos (hF'v q hq).2 ⟨k0, hk0⟩
        have hle1 := le_ell_of_add (n := fun r => q.1[r]) (m := fun r => q.2[r]) (k := j) ⟨i0, hi0⟩ ⟨k0, hk0⟩ (by simp; omega)
        have hle2 : ellPair q.1 q.2 j ≤ ellFam F' j := Finset.le_sup (f := fun p => ellPair p.1 p.2 j) hq
        change q.1[i0]'hi0 + q.2[k0]'hk0 - 1 ≤ ellPair q.1 q.2 j at hle1
        omega
      calc lenFam F' = (Finset.Icc 2 (lenFam F' + 1)).card := by rw [Nat.card_Icc]; omega
        _ ≤ _ := Finset.card_le_card hall
    omega
  have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := List.sum_toFinset _ hnd
  have hΔ_mem : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks.toFinset, Finset.Subset.refl _, X.card, le_rfl, by rw [hsum_all]⟩
  have h0_mem : 0 ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
  have ha_le_Δ : a_top.length ≤ Δ := by
    by_contra hgt; push Not at hgt; exact hmiss Δ hΔ_mem hgt (by omega)
  have hb_le_Δ : b_top.length ≤ Δ := by
    by_contra hgt; push Not at hgt; exact hmiss 0 h0_mem ha_pos (by omega)
  have hnot_ach : a_top.length - 1 ∉ achievableSet Ks X := fun h => hmiss (a_top.length - 1) h (by omega) (by omega)
  obtain ⟨K_star, hK, Ks₁, hKs₁, hw_ge, hW1_lt, hW1_gt⟩ :=
    exists_gap_partition_of_not_achievable Ks hnd X (show a_top.length - 1 ≤ w_tot + X.card by omega) hnot_ach
  set w := K_star.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  have hW_sum : W₁ + W₂ + w + X.card = Δ := by
    have hK_fin : K_star ∈ Ks.toFinset := List.mem_toFinset.mpr hK
    have h1 : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
    have h2 : w + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K : Finset (Fin N) => K.card / 2) hK_fin
    omega
  have hW1X_ach : W₁ + X.card ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks₁, Finset.Subset.trans hKs₁ (Finset.erase_subset _ _), X.card, le_rfl, rfl⟩
  have hb_le : b_top.length ≤ W₂ + w := by
    by_contra hgt; push Not at hgt
    exact hmiss (W₁ + X.card) hW1X_ach (by omega) (by omega)
  refine ⟨K_star, hK, Ks₁, hKs₁, hW_sum, hw_ge, by omega, by omega, by omega, hb_le, ?_⟩
  rw [List.length_drop, List.length_drop]; omega

/-! ### 3. Universal Top-Star Bonus Bound (`countGe b' (D - 1) ≤ e_const - layerW F (D + 1)`) -/

/-- For ALL `3 ≤ a₁, 3 ≤ b₁, a₁ + b₁ = D + 2`, the `(D - 1)`-star count in `b'` never exceeds
`bonus := e_const - layerW F (D + 1)`. -/
lemma gap2_k0_countGe_Dm1_le_bonus {D a₁ b₁ W₂ Xcard e_const sumMax : ℕ}
    (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁)
    (hWD1_le : layerW (shiftFam n m d S 0) (D + 1) ≤ sumMax)
    (hm3_2e : min a₁ b₁ = 3 → 2 * sumMax ≤ e_const) :
    countGe (b_top.drop (W₂ + Xcard)) (D - 1) ≤ e_const - layerW (shiftFam n m d S 0) (D + 1) := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  by_cases hb1_eq : b₁ = D - 1
  · have hm3 : min a₁ b₁ = 3 := by omega
    have h2e := hm3_2e hm3
    have hcg_drop : countGe (b_top.drop (W₂ + Xcard)) (D - 1) ≤ countGe b_top (D - 1) := by
      rw [ns_countGe_drop_antitone hb_val.2.2]; exact Nat.sub_le _ _
    have hcg_a : 1 ≤ countGe a_top a₁ := by
      rw [countGe_eq_card_fin]
      exact Finset.card_pos.mpr ⟨⟨0, isValidSeq_length_pos ha_val⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq ha_head.symm⟩⟩
    have hcg_b : 1 ≤ countGe b_top b₁ := by
      rw [countGe_eq_card_fin]
      exact Finset.card_pos.mpr ⟨⟨0, isValidSeq_length_pos hb_val⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hb_head.symm⟩⟩
    have hWD1_ge : countGe a_top a₁ + countGe b_top b₁ - 1 ≤ layerW (shiftFam n m d S 0) (D + 1) := by
      rw [layerW_eq_sup_singleton hF_val (D + 1) (by omega)]
      refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (D + 1)) hmem)
      unfold layerW
      have hsub : Finset.Icc 2 (countGe a_top a₁ + countGe b_top b₁) ⊆
          (Finset.Icc 2 (lenFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) + 1)).filter
            (fun j => D + 1 ≤ ellFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) j) := by
        intro j hj
        have hj2 := (Finset.mem_Icc.mp hj).1; have hjhi := (Finset.mem_Icc.mp hj).2
        have hca_le : countGe a_top a₁ ≤ a_top.length := by
          rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin a_top.length => a₁ ≤ a_top[i]))
        have hcb_le : countGe b_top b₁ ≤ b_top.length := by
          rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b_top.length => b₁ ≤ b_top[i]))
        have hlen_eq : lenFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) = a_top.length + b_top.length - 1 := by
          unfold lenFam; simp
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, by omega⟩, ?_⟩
        unfold ellFam; simp only [Finset.sup_singleton]
        set i0 := min (countGe a_top a₁ - 1) (j - 2); set k0 := j - 2 - i0
        have hi0 : i0 < a_top.length := by omega
        have hk0 : k0 < b_top.length := by omega
        have hai := (getElem_ge_iff_lt_countGe ha_val.2.2 hi0 a₁).mpr (by omega)
        have hbk := (getElem_ge_iff_lt_countGe hb_val.2.2 hk0 b₁).mpr (by omega)
        have hle_ell := le_ell_of_add (n := fun r => a_top[r]) (m := fun r => b_top[r]) (k := j) ⟨i0, hi0⟩ ⟨k0, hk0⟩ (by simp; omega)
        change a_top[i0]'hi0 + b_top[k0]'hk0 - 1 ≤ ellPair a_top b_top j at hle_ell; omega
      calc countGe a_top a₁ + countGe b_top b₁ - 1 = (Finset.Icc 2 (countGe a_top a₁ + countGe b_top b₁)).card := by
            rw [Nat.card_Icc]; omega
        _ ≤ _ := Finset.card_le_card hsub
    rw [hb1_eq] at hWD1_ge; omega
  · have hzero : countGe (b_top.drop (W₂ + Xcard)) (D - 1) = 0 := by
      rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      have hle : (b_top.drop (W₂ + Xcard))[i] ≤ b₁ := by
        have hmem_l : (b_top.drop (W₂ + Xcard))[i] ∈ b_top := List.mem_of_mem_drop (List.getElem_mem ..)
        obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hmem_l
        rw [← hEq, ← hb_head]
        exact isValidSeq_antitone hb_val (show (⟨0, isValidSeq_length_pos hb_val⟩ : Fin b_top.length) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))
      omega
    rw [hzero]; exact Nat.zero_le _

/-! ### 4. Layer-Grid Builder `(f, u, v)` for `k = 0` -/

/-- Helper: in any `shiftFam n m d S 0`, for `(a_top, b_top) ∈ F`,
`countGe a_top u + countGe b_top v - 1 ≤ layerW F (u + v - 1)` whenever `1 ≤ countGe a_top u`, `1 ≤ countGe b_top v`. -/
lemma shiftFam_k0_layerW_ge_uv {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} {a_top b_top : List ℕ}
    (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hAu : 1 ≤ countGe a_top u) (hBv : 1 ≤ countGe b_top v) :
    countGe a_top u + countGe b_top v - 1 ≤ layerW (shiftFam n m d S 0) (u + v - 1) := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  rw [layerW_eq_sup_singleton hF_val (u + v - 1) (by omega)]
  refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (u + v - 1)) hmem)
  unfold layerW
  have hsub : Finset.Icc 2 (countGe a_top u + countGe b_top v) ⊆
      (Finset.Icc 2 (lenFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) + 1)).filter
        (fun j => u + v - 1 ≤ ellFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) j) := by
    intro j hj
    have hj2 := (Finset.mem_Icc.mp hj).1; have hjhi := (Finset.mem_Icc.mp hj).2
    have hca_le : countGe a_top u ≤ a_top.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin a_top.length => u ≤ a_top[i]))
    have hcb_le : countGe b_top v ≤ b_top.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b_top.length => v ≤ b_top[i]))
    have hlen_eq : lenFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) = a_top.length + b_top.length - 1 := by
      unfold lenFam; simp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, by omega⟩, ?_⟩
    unfold ellFam; simp only [Finset.sup_singleton]
    set i0 := min (countGe a_top u - 1) (j - 2); set k0 := j - 2 - i0
    have hi0 : i0 < a_top.length := by omega
    have hk0 : k0 < b_top.length := by omega
    have hai := (getElem_ge_iff_lt_countGe ha_val.2.2 hi0 u).mpr (by omega)
    have hbk := (getElem_ge_iff_lt_countGe hb_val.2.2 hk0 v).mpr (by omega)
    have hle_ell := le_ell_of_add (n := fun r => a_top[r]) (m := fun r => b_top[r]) (k := j) ⟨i0, hi0⟩ ⟨k0, hk0⟩ (by simp; omega)
    change a_top[i0]'hi0 + b_top[k0]'hk0 - 1 ≤ ellPair a_top b_top j at hle_ell; omega
  calc countGe a_top u + countGe b_top v - 1 = (Finset.Icc 2 (countGe a_top u + countGe b_top v)).card := by
        rw [Nat.card_Icc]; omega
    _ ≤ _ := Finset.card_le_card hsub

/-- **Layer-Grid Builder (`k = 0`)**:
Given `(a_top, b_top) ∈ shiftFam n m d S 0` and gap split `(K*, Ks₁, X)`, constructs `(f, u, v)`
on `Icc 1 D` with `f h = layerW F h - Δ'` satisfying all hypotheses of `Gap2CaseIK0NF` and `Gap2CaseIK0Sub1`. -/
theorem gap2_k0_build_layer_grid {N D w a₁ b₁ : ℕ} (hD : 5 ≤ D) (hw : D + 1 ≤ w)
    (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hWD1 : layerW (shiftFam n m d S 0) (D + 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁)
    (ha'_pos : 1 ≤ (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hb'_pos : 1 ≤ (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ' := W₁ + W₂ + X.card
    let a' := a_top.drop W₁
    let b' := b_top.drop (W₂ + X.card)
    let f : ℕ → ℕ := fun h => layerW (shiftFam n m d S 0) h - Δ'
    ∃ u v : ℕ → ℕ,
      (1 ≤ countGe a' 2 → countGe a' 2 + b'.length - 1 ≤ f 2) ∧
      (1 ≤ countGe b' 2 → a'.length + countGe b' 2 - 1 ≤ f 2) ∧
      (1 ≤ countGe a' 2 → 1 ≤ countGe b' 2 → countGe a' 2 + countGe b' 2 - 1 ≤ f 3) ∧
      (∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe a' (u h) + countGe b' (v h) - 1) ∧
      (∀ h ∈ Finset.Icc 4 D,
        (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
          f h ≤ countGe a' (u h) + countGe b' (v h) - 1) ∨
        (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe a' (u h) - 1) ∨
        (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧ f h ≤ countGe b' (v h) - 1)) ∧
      (u D = 1 → v D = 0 → 1 ≤ countGe a' 2 → f D ≤ (a'.length - countGe a' 2) + (w - 2) / 3) ∧
      (u D = 0 → v D = 1 → 1 ≤ countGe b' 2 → f D ≤ (b'.length - countGe b' 2) + (w - 2) / 3) ∧
      (u D = 1 → v D = 0 → ∃ x ∈ S,
        (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) D ∧
        layerW (shiftFam n m d S 0) D = (n.drop x).length + countGe (m.drop (d - x)) D - 1) := by
  intro W₁ W₂ Δ' a' b' f
  set F := shiftFam n m d S 0
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  change 1 ≤ a'.length at ha'_pos
  change 1 ≤ b'.length at hb'_pos
  have hcg_a' : ∀ k, countGe a' k = countGe a_top k - W₁ := fun k => ns_countGe_drop_antitone ha_val.2.2 W₁ k
  have hcg_b' : ∀ ℓ, countGe b' ℓ = countGe b_top ℓ - (W₂ + X.card) := fun ℓ =>
    ns_countGe_drop_antitone hb_val.2.2 (W₂ + X.card) ℓ
  have ha'_len : a'.length = a_top.length - W₁ := List.length_drop ..
  have hb'_len : b'.length = b_top.length - (W₂ + X.card) := List.length_drop ..
  have hcg_a1 : countGe a_top 1 = a_top.length := countGe_one_eq_length ha_val
  have hcg_b1 : countGe b_top 1 = b_top.length := countGe_one_eq_length hb_val
  have hcases := (shiftFam_k0_layer_cases ha₁ hb₁ hab hn hm hS hmem ha_head hb_head).2
  -- Extract `(u h, v h)` at each `h ∈ Icc 1 D` via Classical choice!
  have hex_uv : ∀ h : ℕ, ∃ p : ℕ × ℕ,
      (h ∈ Finset.Icc 1 3 → 1 ≤ p.1 ∧ p.1 ≤ a₁ ∧ 1 ≤ p.2 ∧ p.2 ≤ b₁ ∧ p.1 + p.2 = h + 1 ∧
        f h ≤ countGe a' p.1 + countGe b' p.2 - 1) ∧
      (h ∈ Finset.Icc 4 D →
        (1 ≤ p.1 ∧ p.1 ≤ a₁ ∧ 1 ≤ p.2 ∧ p.2 ≤ b₁ ∧ p.1 + p.2 = h + 1 ∧
          f h ≤ countGe a' p.1 + countGe b' p.2 - 1) ∨
        (1 ≤ p.1 ∧ p.1 ≤ a₁ ∧ p.2 = 0 ∧ b₁ < h ∧ f h ≤ countGe a' p.1 - 1 ∧
          (h = D → p.1 = 1 → (1 ≤ countGe a' 2 → f D ≤ (a'.length - countGe a' 2) + (w - 2) / 3) ∧
            ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧ 1 ≤ countGe (m.drop (d - x)) D ∧
              layerW F D = (n.drop x).length + countGe (m.drop (d - x)) D - 1)) ∨
        (p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ b₁ ∧ a₁ < h ∧ f h ≤ countGe b' p.2 - 1 ∧
          (h = D → p.2 = 1 → 1 ≤ countGe b' 2 → f D ≤ (b'.length - countGe b' 2) + (w - 2) / 3))) := by
    intro h
    by_cases hh : h ∈ Finset.Icc 1 D
    · have hhD : h ≤ D := (Finset.mem_Icc.mp hh).2
      rcases hcases h hh with ⟨u0, v0, hu1, hua, hv1, hvb, hsum, hWeq⟩ |
        ⟨x, hxS, u0, v0, hmem_x, hbh, hu1, hv1, hvb, hsum, _, hbxv, hWeq, hWle, _⟩ |
        ⟨x, hxS, u0, v0, hmem_x, hah, hu1, hv1, hua, hsum, haxu, _, hWeq, hWle, _⟩
      · refine ⟨(u0, v0), ?_, ?_⟩
        · intro _; refine ⟨hu1, hua, hv1, hvb, hsum, ?_⟩
          have := hcg_a' u0; have := hcg_b' v0; dsimp only [f]; omega
        · intro _; left; refine ⟨hu1, hua, hv1, hvb, hsum, ?_⟩
          have := hcg_a' u0; have := hcg_b' v0; dsimp only [f]; omega
      · have hh4 : 4 ≤ h := by omega
        have hua : u0 ≤ a₁ := by omega
        refine ⟨(u0, 0), fun h13 => absurd (Finset.mem_Icc.mp h13).2 (by omega), fun _ => Or.inr (Or.inl ?_)⟩
        refine ⟨hu1, hua, rfl, hbh, by have := hcg_a' u0; dsimp only [f]; omega, fun hD_eq hu_eq1 => ?_⟩
        dsimp only at hu_eq1
        rw [hD_eq] at hsum hWeq; rw [hu_eq1] at hsum hWeq
        have hvD : v0 = D := by omega
        rw [hvD] at hWeq hbxv
        have hax_len : countGe (n.drop x) 1 = (n.drop x).length := countGe_one_eq_length (hF_val _ hmem_x).1
        rw [hax_len] at hWeq
        refine ⟨fun hx2 => ?_, x, hxS, hmem_x, hbxv, hWeq⟩
        have hbd := shiftFam_k0_D_Cb_1D_bound hD hw hn hm hS hG hnd hdisj hcomp hbdry_le hbdry_deg
          hK hw_eq hKs₁ hH_deg hWD1 hmem hx2 hxS hmem_x hbxv hWeq
        change layerW (shiftFam n m d S 0) D ≤ Δ' + (a'.length - countGe a' 2) + (w - 2) / 3 at hbd
        dsimp only [f]; omega
      · have hh4 : 4 ≤ h := by omega
        have hvb : v0 ≤ b₁ := by omega
        refine ⟨(0, v0), fun h13 => absurd (Finset.mem_Icc.mp h13).2 (by omega), fun _ => Or.inr (Or.inr ?_)⟩
        refine ⟨rfl, hv1, hvb, hah, by have := hcg_b' v0; dsimp only [f]; omega, fun hD_eq hv_eq1 hy2 => ?_⟩
        dsimp only at hv_eq1
        rw [hD_eq] at hsum hWeq; rw [hv_eq1] at hsum hWeq
        have huD : u0 = D := by omega
        rw [huD] at hWeq haxu
        have hbx_len : countGe (m.drop (d - x)) 1 = (m.drop (d - x)).length := countGe_one_eq_length (hF_val _ hmem_x).2
        rw [hbx_len] at hWeq
        -- Apply `shiftFam_k0_D_Cb_1D_bound` on the swapped family `F_sw = shiftFam m n d (S.image (d - ·)) 0`!
        set S_sw := S.image (fun y => d - y)
        have hS_sw : ∀ y ∈ S_sw, y ≤ d := fun y hy => by rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩; omega
        have hF_sw : shiftFam m n d S_sw 0 = F.image Prod.swap := shiftFam_swap hS
        have hG_sw : ArrowsFam G (shiftFam m n d S_sw 0) := by rw [hF_sw]; exact arrowsFam_image_swap hG
        have hWD1_sw : layerW (shiftFam m n d S_sw 0) (D + 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum := by
          rw [hF_sw, layerW_image_swap]; exact hWD1
        have hmem_sw : (b_top, a_top) ∈ shiftFam m n d S_sw 0 := by
          rw [hF_sw]; exact Finset.mem_image.mpr ⟨(a_top, b_top), hmem, rfl⟩
        have hKs₂_sub : (Ks.toFinset.erase K_star) \ Ks₁ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
        have hdxS : d - x ∈ S_sw := Finset.mem_image.mpr ⟨x, hxS, rfl⟩
        have hddx : d - (d - x) = x := Nat.sub_sub_self (hS x hxS)
        have hmem_x_sw : (m.drop (d - x), n.drop (d - (d - x))) ∈ shiftFam m n d S_sw 0 := by
          rw [hddx, hF_sw]; exact Finset.mem_image.mpr ⟨(n.drop x, m.drop (d - x)), hmem_x, rfl⟩
        have hy2_sw : 1 ≤ countGe (b_top.drop W₂) 2 := by
          have h1 := ns_countGe_drop_antitone hb_val.2.2 W₂ 2
          have h2 := hcg_b' 2; omega
        have hWeq_sw : layerW (shiftFam m n d S_sw 0) D =
            (m.drop (d - x)).length + countGe (n.drop (d - (d - x))) D - 1 := by
          rw [hddx, hF_sw, layerW_image_swap, hWeq, add_comm]
        have hbd_sw := shiftFam_k0_D_Cb_1D_bound hD hw hm hn hS_sw hG_sw hnd hdisj hcomp hbdry_le hbdry_deg
          hK hw_eq hKs₂_sub hH_deg hWD1_sw hmem_sw hy2_sw hdxS hmem_x_sw (by rw [hddx]; exact haxu) hWeq_sw
        dsimp only at hbd_sw
        rw [hF_sw, layerW_image_swap] at hbd_sw
        have hsdiff_eq : (Ks.toFinset.erase K_star) \ ((Ks.toFinset.erase K_star) \ Ks₁) = Ks₁ := by
          ext K; simp only [Finset.mem_sdiff]; constructor
          · rintro ⟨h1, h2⟩; by_contra hnot; exact h2 ⟨h1, hnot⟩
          · intro h1; exact ⟨hKs₁ h1, fun h => h.2 h1⟩
        rw [hsdiff_eq] at hbd_sw
        have hdiff_eq : (b_top.drop W₂).length - countGe (b_top.drop W₂) 2 = b'.length - countGe b' 2 := by
          have h1 : 1 ≤ countGe b' 2 := hy2
          rw [List.length_drop, ns_countGe_drop_antitone hb_val.2.2 W₂ 2, hb'_len, hcg_b' 2]
          have hcb2_le : countGe b_top 2 ≤ b_top.length := by
            rw [← hcg_b1]; exact countGe_antitone_nat b_top (by decide)
          have h2 : countGe b' 2 = countGe b_top 2 - (W₂ + X.card) := hcg_b' 2
          omega
        change layerW (shiftFam n m d S 0) D ≤ W₂ + W₁ + X.card + ((b_top.drop W₂).length - countGe (b_top.drop W₂) 2) + (w - 2) / 3 at hbd_sw
        rw [hdiff_eq] at hbd_sw
        dsimp only [f, Δ']; omega
    · exact ⟨(0, 0), fun h13 => absurd (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h13).1, by have := (Finset.mem_Icc.mp h13).2; omega⟩) hh,
        fun h4D => absurd (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h4D).1; omega, (Finset.mem_Icc.mp h4D).2⟩) hh⟩
  choose uv huv using hex_uv
  refine ⟨fun h => (uv h).1, fun h => (uv h).2, ?_, ?_, ?_,
    fun h hh => (huv h).1 hh,
    fun h hh => (huv h).2 hh |>.imp id (fun h2 => h2.imp (fun hcb => ⟨hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1, hcb.2.2.2.2.1⟩)
      (fun hca => ⟨hca.1, hca.2.1, hca.2.2.1, hca.2.2.2.1, hca.2.2.2.2.1⟩)),
    ?_, ?_, ?_⟩
  · intro hx2
    have hge : countGe a_top 2 + countGe b_top 1 - 1 ≤ layerW (shiftFam n m d S 0) 2 :=
      shiftFam_k0_layerW_ge_uv hn hm hmem (u := 2) (v := 1) (by decide) le_rfl
        (by have := hcg_a' 2; omega) (by rw [hcg_b1]; omega)
    rw [hcg_b1] at hge; have := hcg_a' 2; dsimp only [f, Δ'] at *; omega
  · intro hy2
    have hge : countGe a_top 1 + countGe b_top 2 - 1 ≤ layerW (shiftFam n m d S 0) 2 :=
      shiftFam_k0_layerW_ge_uv hn hm hmem (u := 1) (v := 2) le_rfl (by decide)
        (by rw [hcg_a1]; omega) (by have := hcg_b' 2; omega)
    rw [hcg_a1] at hge; have := hcg_b' 2; dsimp only [f, Δ'] at *; omega
  · intro hx2 hy2
    have hge : countGe a_top 2 + countGe b_top 2 - 1 ≤ layerW (shiftFam n m d S 0) 3 :=
      shiftFam_k0_layerW_ge_uv hn hm hmem (u := 2) (v := 2) (by decide) (by decide)
        (by have := hcg_a' 2; omega) (by have := hcg_b' 2; omega)
    have := hcg_a' 2; have := hcg_b' 2; dsimp only [f, Δ'] at *; omega
  · intro hu1 hv0 hx2
    dsimp only at hu1 hv0
    rcases (huv D).2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with h1 | h2 | h3
    · have := h1.2.2.1; omega
    · exact (h2.2.2.2.2.2 rfl hu1).1 hx2
    · have := h3.1; omega
  · intro hu0 hv1 hy2
    dsimp only at hu0 hv1
    rcases (huv D).2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with h1 | h2 | h3
    · have := h1.1; omega
    · have := h2.1; omega
    · exact h3.2.2.2.2.2 rfl hv1 hy2
  · intro hu1 hv0
    dsimp only at hu1 hv0
    rcases (huv D).2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with h1 | h2 | h3
    · have := h1.2.2.1; omega
    · exact (h2.2.2.2.2.2 rfl hu1).2
    · have := h3.1; omega

/-! ### 5. `M_a = D - 1` (`∀ h ∈ Icc 1 D, u h = 1`) Layer-`D` `C_b` Extractor & `save_D` -/

/-- When `∀ h ∈ Icc 1 D, u h = 1` in `k = 0`, layer `D` is achieved in `C_b` at `(1, D)` by
some `(ax, bx) ∈ F` with `a_top.drop δ = ax`, `bx.drop δ = b_top`, `1 ≤ countGe bx D ≤ δ`,
`∑_{h=1}^D f h ≤ D * a'.length + (excessSum b' + b'.length) - D - save_D`, and
`7 ≤ D → a'.length ≤ domNumOn G K_star + gap2Q w (bdryDef G D K_star) D + save_D`! -/
theorem gap2_k0_cb_D_achiever_of_u_all_one {N D w a₁ b₁ : ℕ} (hD : 5 ≤ D)
    (ha₁ : 3 ≤ a₁) (_hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (_ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁)
    (ha'_pos : 1 ≤ (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hb'_pos : 1 ≤ (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (u v : ℕ → ℕ)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
        countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hCb_D : u D = 1 → v D = 0 → ∃ x ∈ S,
      (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
      1 ≤ countGe (m.drop (d - x)) D ∧
      layerW (shiftFam n m d S 0) D = (n.drop x).length + countGe (m.drop (d - x)) D - 1)
    (hu_all : ∀ h ∈ Finset.Icc 1 D, u h = 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ' := W₁ + W₂ + X.card
    let a' := a_top.drop W₁
    let b' := b_top.drop (W₂ + X.card)
    let f : ℕ → ℕ := fun h => layerW (shiftFam n m d S 0) h - Δ'
    let save_D := a'.length - 1 - f D
    (∑ h ∈ Finset.Icc 1 D, f h ≤ D * a'.length + (excessSum b' + b'.length) - D - save_D) ∧
    (7 ≤ D → a'.length ≤ domNumOn G K_star + gap2Q w (bdryDef G D K_star) D + save_D) ∧
    (f D = 0 ∨ ∃ ax bx : List ℕ, ∃ δ : ℕ,
      IsValidSeq ax ∧ IsValidSeq bx ∧ Arrows G (starForestL ax) (starForestL bx) ∧
      a_top.drop δ = ax ∧ bx.drop δ = b_top ∧ 1 ≤ countGe bx D ∧ countGe bx D ≤ δ ∧
      Δ' + a'.length - (ax.length + countGe bx D) ≤ save_D) := by
  intro W₁ W₂ Δ' a' b' f save_D
  set F := shiftFam n m d S 0
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  change 1 ≤ a'.length at ha'_pos
  change 1 ≤ b'.length at hb'_pos
  have ha'_val := isValidSeq_drop ha_val W₁ (by rw [List.length_drop] at ha'_pos; omega)
  have hb'_val := isValidSeq_drop hb_val (W₂ + X.card) (by rw [List.length_drop] at hb'_pos; omega)
  have hx1 : countGe a' 1 = a'.length := countGe_one_eq_length ha'_val
  have hdom_pos : 1 ≤ domNumOn G K_star := by
    obtain ⟨Q, hQ, hQc⟩ := exists_min_domSet G K_star
    have hKne : K_star.Nonempty := Finset.card_pos.mp (by have := (hcomp K_star hK).hge; omega)
    obtain ⟨v0, hv0⟩ := hKne
    rcases hQ.2 v0 hv0 with h | ⟨u0, hu0, _⟩
    · rw [← hQc]; exact Finset.card_pos.mpr ⟨v0, h⟩
    · rw [← hQc]; exact Finset.card_pos.mpr ⟨u0, hu0⟩
  have huD : u D = 1 := hu_all D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have ⟨hvD0, hfD_le⟩ : v D = 0 ∧ f D ≤ a'.length - 1 := by
    rcases h4D D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with h1 | h2 | h3
    · omega
    · rw [huD, hx1] at h2; exact ⟨h2.2.2.1, h2.2.2.2.2⟩
    · omega
  have hfh_le : ∀ h ∈ Finset.Icc 1 (D - 1), f h ≤ a'.length + countGe b' h - 1 := fun h hh => by
    have hh1 := (Finset.mem_Icc.mp hh).1; have hhDm := (Finset.mem_Icc.mp hh).2
    have huh := hu_all h (Finset.mem_Icc.mpr ⟨hh1, by omega⟩)
    by_cases h3 : h ≤ 3
    · have h1 := h123 h (Finset.mem_Icc.mpr ⟨hh1, h3⟩)
      rw [huh, show v h = h by omega, hx1] at h1; exact h1.2.2.2.2.2
    · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with h1 | h2 | h3'
      · rw [huh, show v h = h by omega, hx1] at h1; exact h1.2.2.2.2.2
      · rw [huh, hx1] at h2
        have hfle : f h ≤ a'.length - 1 := h2.2.2.2.2
        omega
      · omega
  have hb'_sum : ∑ h ∈ Finset.Icc 1 (D - 1), countGe b' h = excessSum b' + b'.length := by
    have hb_le : ∀ y ∈ b', y ≤ D - 1 := fun y hy => by
      obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hy)
      have h1 : b_top[j]'hj ≤ b_top[0]'(isValidSeq_length_pos hb_val) :=
        isValidSeq_antitone hb_val (show (⟨0, isValidSeq_length_pos hb_val⟩ : Fin b_top.length) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))
      rw [← hEq]; omega
    have haux : ∀ L : List ℕ, (∀ y ∈ L, 1 ≤ y ∧ y ≤ D - 1) →
        ∑ h ∈ Finset.Icc 1 (D - 1), countGe L h = excessSum L + L.length := by
      intro L; induction L with
      | nil => intro _; simp [countGe, excessSum]
      | cons y ys ih =>
        intro hL
        have ⟨hy1, hyD⟩ := hL y (List.mem_cons_self ..)
        have hih := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
        have hstep : ∀ h, countGe (y :: ys) h = (if h ≤ y then 1 else 0) + countGe ys h := fun h => by
          unfold countGe; simp only [List.filter_cons]; by_cases hhy : h ≤ y <;> simp [hhy, add_comm]
        simp_rw [hstep, Finset.sum_add_distrib, hih, Finset.sum_boole, Nat.cast_id]
        have hflt : (Finset.Icc 1 (D - 1)).filter (fun h => h ≤ y) = Finset.Icc 1 y := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have hex_cons : excessSum (y :: ys) = (y - 1) + excessSum ys := by
          unfold excessSum; exact Fin.sum_univ_succ (fun i : Fin (ys.length + 1) => (y :: ys)[i] - 1)
        rw [hflt, Nat.card_Icc, hex_cons, List.length_cons]; omega
    exact haux b' (fun y hy => ⟨hb_val.2.1 y (List.mem_of_mem_drop hy), hb_le y hy⟩)
  have hsum_le : ∑ h ∈ Finset.Icc 1 D, f h ≤ D * a'.length + (excessSum b' + b'.length) - D - save_D := by
    have hsplit : ∑ h ∈ Finset.Icc 1 D, f h = (∑ h ∈ Finset.Icc 1 (D - 1), f h) + f D := by
      have hEq : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hEq, Finset.sum_insert (by simp; omega), add_comm]
    have hpre : ∑ h ∈ Finset.Icc 1 (D - 1), f h ≤ (D - 1) * a'.length + (excessSum b' + b'.length) - (D - 1) := by
      have h1 : ∑ h ∈ Finset.Icc 1 (D - 1), (f h + 1) ≤ ∑ h ∈ Finset.Icc 1 (D - 1), (a'.length + countGe b' h) :=
        Finset.sum_le_sum (fun h hh => by have := hfh_le h hh; omega)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          Nat.card_Icc, smul_eq_mul, smul_eq_mul, mul_one, hb'_sum] at h1
      have hEq1 : D - 1 + 1 - 1 = D - 1 := by omega
      rw [hEq1] at h1
      have hge1 : D - 1 ≤ (D - 1) * a'.length := by
        calc D - 1 = (D - 1) * 1 := (mul_one _).symm
          _ ≤ (D - 1) * a'.length := Nat.mul_le_mul_left _ ha'_pos
      omega
    have hDa : (D - 1) * a'.length + a'.length = D * a'.length := by
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ D by omega), Nat.add_mul, one_mul]
    have hge : D - 1 ≤ (D - 1) * a'.length := by
      calc D - 1 = (D - 1) * 1 := (mul_one _).symm
        _ ≤ (D - 1) * a'.length := Nat.mul_le_mul_left _ ha'_pos
    have hsave_add : f D + save_D = a'.length - 1 := by dsimp only [save_D]; omega
    omega
  by_cases hfD0 : f D = 0
  · refine ⟨hsum_le, fun _ => by dsimp only [save_D]; rw [hfD0, Nat.sub_zero]; omega, Or.inl hfD0⟩
  · obtain ⟨x, hxS, hmem_x, hbxD, hWD_eq⟩ := hCb_D huD hvD0
    set ax := n.drop x; set bx := m.drop (d - x)
    have hax_val : IsValidSeq ax := (hF_val _ hmem_x).1
    have hbx_val : IsValidSeq bx := (hF_val _ hmem_x).2
    obtain ⟨_, x0, hx0S, c0, hc0, hx0_a, hx0_b⟩ := mem_shiftFam_iff.mp hmem
    have hc0z : c0 = 0 := by omega
    subst hc0z; dsimp only at hx0_a hx0_b
    rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hx0_a
    rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hx0_b
    have hx0_le := hS x0 hx0S; have hx_le := hS x hxS
    have hcb0 : countGe b_top D = 0 := by
      by_contra hne
      have hge := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) D).mpr (by omega)
      rw [hb_head] at hge; omega
    have hcg_m_le : countGe m D ≤ d - x0 := by
      have := ns_countGe_drop_antitone hm.2.2 (d - x0) D; rw [← hx0_b] at this; omega
    have hcg_bx : countGe bx D = countGe m D - (d - x) := ns_countGe_drop_antitone hm.2.2 (d - x) D
    have hx0_lt : x0 < x := by omega
    set δ := x - x0
    have hax_drop : a_top.drop δ = ax := by
      rw [hx0_a, List.drop_drop]; congr 1; omega
    have hbx_drop : bx.drop δ = b_top := by
      rw [hx0_b, List.drop_drop]; congr 1; omega
    have hcD_le : countGe bx D ≤ δ := by omega
    have hsave_eq : Δ' + a'.length - (ax.length + countGe bx D) ≤ save_D := by
      dsimp only [save_D, f] at hfD0 ⊢; rw [hWD_eq] at hfD0 ⊢; omega
    refine ⟨hsum_le, fun hD7 => ?_, Or.inr ⟨ax, bx, δ, hax_val, hbx_val, hG _ hmem_x, hax_drop, hbx_drop, hbxD, hcD_le, hsave_eq⟩⟩
    have hdom := shiftFam_k0_D_Cb_dom_bound hD7 hax_val hbx_val (hG _ hmem_x) hbxD hdisj hcomp hbdry_le hbdry7 hbdry_deg
      hK hw_eq hKs₁ hH_deg
    change ax.length + countGe bx D - 1 ≤ Δ' + domNumOn G K_star + gap2Q w (bdryDef G D K_star) D - 1 at hdom
    have hax_pos := isValidSeq_length_pos hax_val
    omega

end Erdos561
