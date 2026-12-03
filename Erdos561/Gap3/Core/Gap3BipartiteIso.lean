module

public import Erdos561.Step3.Step3NonShift
public import Erdos561.Engine.VDTutteBergeNu
public import Erdos561.Step3.NonShiftTools

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Every bipartite graph `G` with `Δ(G) ≤ D` (`3 ≤ D`) has `tauAB G 1 (D - 1) = 0`. -/
theorem tauAB_eq_zero_of_bipartite {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hbip : ∃ f : Fin N → Bool, ∀ x y, G.Adj x y → f x ≠ f y) :
    tauAB G 1 (D - 1) = 0 := by
  by_contra hne
  have hpos : 1 ≤ tauAB G 1 (D - 1) := by omega
  obtain ⟨Ks, _, _, hKne, hcomp, _, _, _, _⟩ := exists_vd_small_comps_nu hD hdeg hpos
  let K := Ks.head hKne
  have hK : OddDegDComp G D K := hcomp K (List.head_mem hKne)
  obtain ⟨f, hf⟩ := hbip
  let KT := K.filter (fun v => f v = true)
  let KF := K.filter (fun v => f v = false)
  have hpart : KT.card + KF.card = K.card := by
    have h := Finset.card_filter_add_card_filter_not (s := K) (p := fun v => f v = true)
    have heq : K.filter (fun v => ¬ f v = true) = KF := by
      ext v; simp only [Finset.mem_filter, KF]; cases f v <;> simp
    rw [heq] at h; exact h
  have hswap : ∑ v ∈ KT, degIn G K v = ∑ u ∈ KF, degIn G K u := by
    have h1 : ∀ v ∈ KT, degIn G K v = (KF.filter (G.Adj v)).card := fun v hv => by
      unfold degIn; congr 1; ext w; simp only [Finset.mem_filter, KT, KF] at hv ⊢
      refine ⟨fun ⟨hwK, hvw⟩ => ⟨⟨hwK, ?_⟩, hvw⟩, fun ⟨⟨hwK, _⟩, hvw⟩ => ⟨hwK, hvw⟩⟩
      have := hf v w hvw; rw [hv.2] at this; cases hfw : f w <;> simp_all
    have h2 : ∀ u ∈ KF, degIn G K u = (KT.filter (G.Adj u)).card := fun u hu => by
      unfold degIn; congr 1; ext w; simp only [Finset.mem_filter, KT, KF] at hu ⊢
      refine ⟨fun ⟨hwK, huw⟩ => ⟨⟨hwK, ?_⟩, huw⟩, fun ⟨⟨hwK, _⟩, huw⟩ => ⟨hwK, huw⟩⟩
      have := hf u w huw; rw [hu.2] at this; cases hfw : f w <;> simp_all
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by simp only [G.adj_comm v u]))
  have hdeg_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
    have hvd := hK.hdeg_G v hv; rw [← G.card_neighborFinset_eq_degree] at hvd
    have hsub : K.filter (G.Adj v) ⊆ G.neighborFinset v := fun w hw =>
      (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2
    have hcard := Finset.card_le_card hsub
    change degIn G K v ≤ (G.neighborFinset v).card at hcard; omega
  have hbdry_ge_sub : ∀ A ⊆ K, D * A.card - ∑ v ∈ A, degIn G K v ≤ bdryDef G D K := fun A hA => by
    have h1 : ∑ v ∈ A, (D - degIn G K v) ≤ bdryDef G D K := Finset.sum_le_sum_of_subset hA
    have h2 : ∑ v ∈ A, (D - degIn G K v) + ∑ v ∈ A, degIn G K v = D * A.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ A, ((D - degIn G K v) + degIn G K v) = ∑ _v ∈ A, D :=
            Finset.sum_congr rfl (fun v hv => by have := hdeg_le v (hA hv); omega)
        _ = D * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_le : ∀ A ⊆ K, ∑ v ∈ A, degIn G K v ≤ D * A.card := fun A hA => by
    calc ∑ v ∈ A, degIn G K v ≤ ∑ _v ∈ A, D := Finset.sum_le_sum (fun v hv => hdeg_le v (hA hv))
      _ = D * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbdry_le := hK.hb_le
  rcases hK.hodd with ⟨w, hw⟩
  by_cases hgt : KF.card < KT.card
  · have h1 := hbdry_ge_sub KT (Finset.filter_subset _ _)
    have h2 := hsum_le KF (Finset.filter_subset _ _)
    have h3 : D * KF.card + D ≤ D * KT.card := by
      have : KF.card + 1 ≤ KT.card := by omega
      calc D * KF.card + D = D * (KF.card + 1) := by rw [Nat.mul_add, mul_one]
        _ ≤ D * KT.card := Nat.mul_le_mul_left D this
    omega
  ·
    have h1 := hbdry_ge_sub KF (Finset.filter_subset _ _)
    have h2 := hsum_le KT (Finset.filter_subset _ _)
    have h3 : D * KT.card + D ≤ D * KF.card := by
      have : KT.card + 1 ≤ KF.card := by omega
      calc D * KT.card + D = D * (KT.card + 1) := by rw [Nat.mul_add, mul_one]
        _ ≤ D * KF.card := Nat.mul_le_mul_left D this
    omega

/-- Edge count of `starForestL a` equals `excessSum a + a.length`. -/
lemma starForestL_edgeCount {a : List ℕ} (ha : IsValidSeq a) :
    (starForestL a).edgeSet.ncard = excessSum a + a.length := by
  have h := starForest_edgeSet_ncard a.length (fun i => a[i])
  change (starForestL a).edgeSet.ncard = ∑ i : Fin a.length, a[i] at h
  rw [h]; unfold excessSum
  have hsum : ∑ i : Fin a.length, a[i] = ∑ i : Fin a.length, ((a[i] - 1) + 1) :=
    Finset.sum_congr rfl (fun i _ => by have := isValidSeq_pos ha i; omega)
  rw [hsum, Finset.sum_add_distrib]; simp

/-- Deleting an independent set `I` of degree-`D` vertices drops `G.edgeSet.ncard` by `D * I.card`. -/
private lemma deleteVertsEdges_indep_degD {N D : ℕ} {G : SimpleGraph (Fin N)}
    {I : Finset (Fin N)} (hI_deg : ∀ v ∈ I, G.degree v = D)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    G.edgeSet.ncard = D * I.card + (deleteVertsEdges G I).edgeSet.ncard := by
  induction I using Finset.induction_on generalizing G with
  | empty => simp [deleteVertsEdges_empty]
  | @insert v S hv ih =>
    rw [Finset.card_insert_of_notMem hv, deleteVertsEdges_insert_left]
    have hdeg_v := hI_deg v (Finset.mem_insert_self v S)
    have hev := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
    have hS_deg : ∀ u ∈ S, (deleteVertexEdges G v).degree u = D := fun u hu => by
      have hne : u ≠ v := fun h => hv (h ▸ hu)
      have hno : ¬ G.Adj v u := hI_indep v (Finset.mem_insert_self v S) u (Finset.mem_insert_of_mem hu)
      have heq : (deleteVertexEdges G v).neighborFinset u = G.neighborFinset u := by
        ext w; rw [mem_neighborFinset, mem_neighborFinset]; simp only [deleteVertexEdges]
        exact ⟨fun h => h.1, fun h => ⟨h, hne, fun hw => hno (hw ▸ h.symm)⟩⟩
      rw [← (deleteVertexEdges G v).card_neighborFinset_eq_degree, heq, G.card_neighborFinset_eq_degree]
      exact hI_deg u (Finset.mem_insert_of_mem hu)
    have hS_indep : ∀ u ∈ S, ∀ w ∈ S, ¬ (deleteVertexEdges G v).Adj u w := fun u hu w hw h =>
      hI_indep u (Finset.mem_insert_of_mem hu) w (Finset.mem_insert_of_mem hw) h.1
    have hih := ih hS_deg hS_indep
    have hmul : D * (S.card + 1) = D * S.card + D := by rw [Nat.mul_add, mul_one]
    omega

/-- **Theorem 2.5 Part 4 (`W_{D+1} = 1`, `B = C = ∅`)**:
If `3 ≤ D`, `Δ(G) ≤ D`, `1 ≤ tauAB G 1 (D - 1)`, `Arrows G (starForestL a) (starForestL b)`,
and `a[0] = D`, then `D * (b.length - 1) + excessSum a + a.length + 1 ≤ G.edgeSet.ncard`. -/
theorem partA_Wtop_one_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (htau_pos : 1 ≤ tauAB G 1 (D - 1))
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (ha0 : a[0]'(isValidSeq_length_pos ha) = D)
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    D * (b.length - 1) + excessSum a + a.length + 1 ≤ G.edgeSet.ncard := by
  let isIndepD : Finset (Fin N) → Prop := fun I =>
    (∀ v ∈ I, G.degree v = D) ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
  let cands := (Finset.univ : Finset (Finset (Fin N))).filter isIndepD
  have hcne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image cands Finset.card hcne
  have hI_prop := (Finset.mem_filter.mp hI_mem).2
  have hcopy_of_lt : ∀ J : Finset (Fin N), J.card < b.length →
      Nonempty ((starForestL a).Copy (deleteVertsEdges G J)) := fun J hJ => by
    let R := deleteVertsEdges G J
    have hRle : R ≤ G := deleteVertsEdges_le G J
    rcases hArr R hRle with hred | hblue
    · exact hred
    · exfalso; obtain ⟨c⟩ := hblue
      have hcov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
            x ∈ J ∨ y ∈ J ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
            (⊥ : SimpleGraph (Fin N)).Adj x y := fun x y ⟨hG, hnotR⟩ => by
        by_cases hx : x ∈ J
        · exact Or.inr (Or.inl hx)
        · by_cases hy : y ∈ J
          · exact Or.inr (Or.inr (Or.inl hy))
          · exact absurd ⟨hG, hx, hy⟩ hnotR
      have hle := blue_starForest_le_starCover (Ks₂ := ∅) (X := J) (U₂ := ∅) (H₂ := ⊥) hb hcov c
      simp at hle; omega
  have hI_ge : b.length ≤ I.card := by
    by_contra hlt; push Not at hlt
    obtain ⟨c⟩ := hcopy_of_lt I hlt
    let idx0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    let v0 := c ⟨idx0, 0⟩
    have hv0_degR : D ≤ (deleteVertsEdges G I).degree v0 := by
      rw [← (deleteVertsEdges G I).card_neighborFinset_eq_degree]
      let f : Fin a[idx0] → Fin N := fun l => c ⟨idx0, l.succ⟩
      have hfinj : Function.Injective f := fun l1 l2 h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hsub : (Finset.univ : Finset (Fin a[idx0])).image f ⊆ (deleteVertsEdges G I).neighborFinset v0 := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun i => a[i]) idx0 l))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hcard
      have ha0' : a[idx0] = D := ha0
      omega
    have hv0_degG : G.degree v0 = D := by
      have := hdeg v0; have := degree_le_of_le (deleteVertsEdges_le G I) (v := v0); omega
    have hv0_notI : v0 ∉ I := fun hvI => by
      have h0 : (deleteVertsEdges G I).degree v0 = 0 := by
        rw [← (deleteVertsEdges G I).card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact ((mem_neighborFinset ..).mp hw).2.1 hvI
      omega
    have hv0_noAdj : ∀ u ∈ I, ¬ G.Adj v0 u := fun u hu hvu => by
      have hsub : (deleteVertsEdges G I).neighborFinset v0 ⊆ (G.neighborFinset v0).erase u := fun w hw => by
        have h := (mem_neighborFinset ..).mp hw
        exact Finset.mem_erase.mpr ⟨fun hwu => h.2.2 (hwu ▸ hu), (mem_neighborFinset ..).mpr h.1⟩
      have hcard := Finset.card_le_card hsub
      rw [(deleteVertsEdges G I).card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr hvu), G.card_neighborFinset_eq_degree] at hcard
      omega
    have hins_mem : insert v0 I ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun u hu => (Finset.mem_insert.mp hu).elim (fun h => h ▸ hv0_degG) (hI_prop.1 u),
       fun u hu w hw => by
         rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hw with rfl | hw'
         · exact G.loopless.irrefl v0
         · exact hv0_noAdj w hw'
         · exact fun h => hv0_noAdj u hu' h.symm
         · exact hI_prop.2 u hu' w hw'⟩⟩
    have hle := hI_max (insert v0 I) hins_mem
    rw [Finset.card_insert_of_notMem hv0_notI] at hle; omega
  have hb_pos := isValidSeq_length_pos hb
  obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq (show b.length - 1 ≤ I.card by omega)
  have hI'_deg : ∀ v ∈ I', G.degree v = D := fun v hv => hI_prop.1 v (hI'sub hv)
  have hI'_indep : ∀ u ∈ I', ∀ v ∈ I', ¬ G.Adj u v := fun u hu v hv => hI_prop.2 u (hI'sub hu) v (hI'sub hv)
  have hG_split := deleteVertsEdges_indep_degD hI'_deg hI'_indep
  rw [hI'card] at hG_split
  obtain ⟨cA⟩ := hcopy_of_lt I' (by omega)
  have hcopy_le : ∀ (H : SimpleGraph (Fin N)) (c : (starForestL a).Copy H),
      excessSum a + a.length ≤ H.edgeSet.ncard := fun H c => by
    let imE := (starForestL a).edgeFinset.image (Sym2.map c)
    have him_sub : imE ⊆ H.edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
      induction e0 using Sym2.ind with | _ x y => rw [mem_edgeFinset] at he0 ⊢; exact c.toHom.map_rel he0
    have hle := Finset.card_le_card him_sub
    dsimp only [imE] at hle
    rw [Finset.card_image_of_injective _ (Sym2.map.injective (show Function.Injective c from c.injective))] at hle
    have h1 : (starForestL a).edgeFinset.card = (starForestL a).edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, (starForestL a).coe_edgeFinset]
    have h2 : H.edgeFinset.card = H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, H.coe_edgeFinset]
    rw [h1, starForestL_edgeCount ha, h2] at hle; exact hle
  have hA_edges := hcopy_le (deleteVertsEdges G I') cA
  by_cases hgt : excessSum a + a.length + 1 ≤ (deleteVertsEdges G I').edgeSet.ncard
  · omega
  · exfalso
    have hA_eq : (deleteVertsEdges G I').edgeSet.ncard = excessSum a + a.length := by omega
    have hsf_exact : ∀ (H : SimpleGraph (Fin N)) (c : (starForestL a).Copy H),
        H.edgeSet.ncard = excessSum a + a.length →
        ∀ u v, H.Adj u v → ∃ (i : Fin a.length) (l : Fin a[i]),
          (u = c ⟨i, 0⟩ ∧ v = c ⟨i, l.succ⟩) ∨ (v = c ⟨i, 0⟩ ∧ u = c ⟨i, l.succ⟩) := by
      intro H c hHeq u v huv
      let imE := (starForestL a).edgeFinset.image (Sym2.map c)
      have him_sub : imE ⊆ H.edgeFinset := by
        intro e he; rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
        induction e0 using Sym2.ind with | _ x y => rw [mem_edgeFinset] at he0 ⊢; exact c.toHom.map_rel he0
      have him_card : imE.card = H.edgeFinset.card := by
        dsimp only [imE]
        rw [Finset.card_image_of_injective _ (Sym2.map.injective (show Function.Injective c from c.injective))]
        have h1 : (starForestL a).edgeFinset.card = (starForestL a).edgeSet.ncard := by
          rw [← Set.ncard_coe_finset, (starForestL a).coe_edgeFinset]
        have h2 : H.edgeFinset.card = H.edgeSet.ncard := by
          rw [← Set.ncard_coe_finset, H.coe_edgeFinset]
        rw [h1, starForestL_edgeCount ha, h2, hHeq]
      have him_eq : imE = H.edgeFinset := Finset.eq_of_subset_of_card_le him_sub (by omega)
      have hmem : s(u, v) ∈ imE := by rw [him_eq, mem_edgeFinset]; exact huv
      rcases Finset.mem_image.mp hmem with ⟨e0, he0, hEq⟩
      induction e0 using Sym2.ind with | _ x y =>
        rw [mem_edgeFinset] at he0
        rcases x with ⟨i, lx⟩; rcases y with ⟨j, ly⟩
        have hxy : (c ⟨i, lx⟩ = u ∧ c ⟨j, ly⟩ = v) ∨ (c ⟨i, lx⟩ = v ∧ c ⟨j, ly⟩ = u) := Sym2.eq_iff.mp hEq
        have hne_xy : (⟨i, lx⟩ : Σ r : Fin a.length, Fin (a[r] + 1)) ≠ ⟨j, ly⟩ := he0.1
        have hrel : i = j ∧ (lx.val = 0 ∨ ly.val = 0) := by
          rcases he0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, h2⟩
          · exact ⟨h1.symm, h2.symm⟩
        rcases hrel with ⟨rfl, h0⟩
        have hne_l : lx ≠ ly := fun h => hne_xy (by rw [h])
        rcases h0 with hlx | hly
        · have hlx0 : lx = 0 := Fin.ext hlx
          have hly_pos : 0 < ly.val := by
            by_contra h0'; push Not at h0'; exact hne_l (hlx0.trans (Fin.ext (by omega)).symm)
          let l : Fin a[i] := ⟨ly.val - 1, by omega⟩
          have hly_eq : ly = l.succ := Fin.ext (by simp [l]; omega)
          refine ⟨i, l, ?_⟩
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by rw [← h1, hlx0], by rw [← h2, hly_eq]⟩
          · exact Or.inr ⟨by rw [← h1, hlx0], by rw [← h2, hly_eq]⟩
        · have hly0 : ly = 0 := Fin.ext hly
          have hlx_pos : 0 < lx.val := by
            by_contra h0'; push Not at h0'; exact hne_l ((Fin.ext (by omega)).trans hly0.symm)
          let l : Fin a[i] := ⟨lx.val - 1, by omega⟩
          have hlx_eq : lx = l.succ := Fin.ext (by simp [l]; omega)
          refine ⟨i, l, ?_⟩
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨by rw [← h2, hly0], by rw [← h1, hlx_eq]⟩
          · exact Or.inl ⟨by rw [← h2, hly0], by rw [← h1, hlx_eq]⟩
    let idx0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    let v0 := cA ⟨idx0, 0⟩
    have hv0_degR : D ≤ (deleteVertsEdges G I').degree v0 := by
      rw [← (deleteVertsEdges G I').card_neighborFinset_eq_degree]
      let f : Fin a[idx0] → Fin N := fun l => cA ⟨idx0, l.succ⟩
      have hfinj : Function.Injective f := fun l1 l2 h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
      have hsub : (Finset.univ : Finset (Fin a[idx0])).image f ⊆ (deleteVertsEdges G I').neighborFinset v0 := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        exact (mem_neighborFinset ..).mpr (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun i => a[i]) idx0 l))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hcard
      have ha0' : a[idx0] = D := ha0
      omega
    have hv0_degG : G.degree v0 = D := by
      have := hdeg v0; have := degree_le_of_le (deleteVertsEdges_le G I') (v := v0); omega
    have hv0_notI' : v0 ∉ I' := fun hv => by
      have h0 : (deleteVertsEdges G I').degree v0 = 0 := by
        rw [← (deleteVertsEdges G I').card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact ((mem_neighborFinset ..).mp hw).2.1 hv
      omega
    have hv0_noAdj : ∀ x ∈ I', ¬ G.Adj v0 x := fun x hx hvx => by
      have hsub : (deleteVertsEdges G I').neighborFinset v0 ⊆ (G.neighborFinset v0).erase x := fun w hw => by
        have h := (mem_neighborFinset ..).mp hw
        exact Finset.mem_erase.mpr ⟨fun hwx => h.2.2 (hwx ▸ hx), (mem_neighborFinset ..).mpr h.1⟩
      have hcard := Finset.card_le_card hsub
      rw [(deleteVertsEdges G I').card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr hvx), G.card_neighborFinset_eq_degree] at hcard
      omega
    let centersA : Finset (Fin N) := (Finset.univ : Finset (Fin a.length)).image (fun i => cA ⟨i, 0⟩)
    let P := I' ∪ centersA
    have hcA_notI' : ∀ (i : Fin a.length) (l : Fin (a[i] + 1)), cA ⟨i, l⟩ ∉ I' := fun i l hmem => by
      rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
      · let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
        exact (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)).2.1 hmem
      · exact (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l')).2.2 hmem
    have hno_center_adj : ∀ x ∈ I', ∀ i : Fin a.length, ¬ G.Adj x (cA ⟨i, 0⟩) := fun x hx i hxi => by
      by_cases hi0 : i = idx0
      · subst hi0; exact hv0_noAdj x hx hxi.symm
      · let I_star := insert v0 (I'.erase x)
        have hIs_card : I_star.card = b.length - 1 := by
          have hv0_not : v0 ∉ I'.erase x := fun h => hv0_notI' (Finset.mem_of_mem_erase h)
          have hposI' : 1 ≤ I'.card := Finset.card_pos.mpr ⟨x, hx⟩
          rw [Finset.card_insert_of_notMem hv0_not, Finset.card_erase_of_mem hx]; omega
        have hIs_deg : ∀ u ∈ I_star, G.degree u = D := fun u hu =>
          (Finset.mem_insert.mp hu).elim (fun h => h ▸ hv0_degG) (fun h => hI'_deg u (Finset.mem_of_mem_erase h))
        have hIs_indep : ∀ u ∈ I_star, ∀ w ∈ I_star, ¬ G.Adj u w := fun u hu w hw => by
          rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact G.loopless.irrefl v0
          · exact hv0_noAdj w (Finset.mem_of_mem_erase hw')
          · exact fun h => hv0_noAdj u (Finset.mem_of_mem_erase hu') h.symm
          · exact hI'_indep u (Finset.mem_of_mem_erase hu') w (Finset.mem_of_mem_erase hw')
        have hIs_split := deleteVertsEdges_indep_degD hIs_deg hIs_indep
        rw [hIs_card] at hIs_split
        have hIs_eq : (deleteVertsEdges G I_star).edgeSet.ncard = excessSum a + a.length := by omega
        obtain ⟨cB⟩ := hcopy_of_lt I_star (by omega)
        have hx_notIs : x ∉ I_star := fun h =>
          (Finset.mem_insert.mp h).elim (fun hx0 => hv0_notI' (hx0 ▸ hx)) (fun h' => (Finset.notMem_erase x I') h')
        have hci_notIs : cA ⟨i, 0⟩ ∉ I_star := fun h =>
          (Finset.mem_insert.mp h).elim (fun heq => hi0 (congrArg Sigma.fst (cA.injective heq)))
            (fun h' => hcA_notI' i 0 (Finset.mem_of_mem_erase h'))
        let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
        have hcl_notIs : cA ⟨i, l0.succ⟩ ∉ I_star := fun h =>
          (Finset.mem_insert.mp h).elim (fun heq => hi0 (congrArg Sigma.fst (cA.injective heq)))
            (fun h' => hcA_notI' i l0.succ (Finset.mem_of_mem_erase h'))
        have hx_degB : (deleteVertsEdges G I_star).degree x = D := by
          have heq : (deleteVertsEdges G I_star).neighborFinset x = G.neighborFinset x := by
            ext w; rw [mem_neighborFinset, mem_neighborFinset]; simp only [deleteVertsEdges]
            refine ⟨fun h => h.1, fun h => ⟨h, hx_notIs, fun hw => ?_⟩⟩
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hv0_noAdj x hx h.symm
            · exact hI'_indep x hx w (Finset.mem_of_mem_erase hw') h
          rw [← (deleteVertsEdges G I_star).card_neighborFinset_eq_degree, heq, G.card_neighborFinset_eq_degree]
          exact hI'_deg x hx
        have hadj1 : (deleteVertsEdges G I_star).Adj x (cA ⟨i, 0⟩) := ⟨hxi, hx_notIs, hci_notIs⟩
        have hadj2 : (deleteVertsEdges G I_star).Adj (cA ⟨i, 0⟩) (cA ⟨i, l0.succ⟩) :=
          ⟨(cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)).1,
            hci_notIs, hcl_notIs⟩
        obtain ⟨j1, l1, h1⟩ := hsf_exact _ cB hIs_eq _ _ hadj1
        obtain ⟨j2, l2, h2⟩ := hsf_exact _ cB hIs_eq _ _ hadj2
        have hx_center : x = cB ⟨j1, 0⟩ := by
          rcases h1 with ⟨hx1, _⟩ | ⟨_, hleaf⟩
          · exact hx1
          · exfalso
            have hsub : (deleteVertsEdges G I_star).neighborFinset x ⊆ {cB ⟨j1, 0⟩} := fun w hw => by
              rw [Finset.mem_singleton]
              obtain ⟨j3, l3, h3⟩ := hsf_exact _ cB hIs_eq x w ((mem_neighborFinset ..).mp hw)
              rcases h3 with ⟨hx3, _⟩ | ⟨hw3, hx3⟩
              · exfalso
                have heq := cB.injective (hleaf.symm.trans hx3)
                have hjEq : j1 = j3 := congrArg Sigma.fst heq
                subst hjEq
                exact Fin.succ_ne_zero l1 (eq_of_heq (Sigma.ext_iff.mp heq).2)
              · have heq := cB.injective (hleaf.symm.trans hx3)
                have hjEq : j1 = j3 := congrArg Sigma.fst heq
                rw [hw3, hjEq]
            have hle := Finset.card_le_card hsub
            rw [(deleteVertsEdges G I_star).card_neighborFinset_eq_degree, Finset.card_singleton] at hle
            omega
        have hci_leaf : cA ⟨i, 0⟩ = cB ⟨j1, l1.succ⟩ := by
          rcases h1 with ⟨_, hc1⟩ | ⟨_, hx1⟩
          · exact hc1
          · exfalso
            have heq := cB.injective (hx_center.symm.trans hx1)
            exact Fin.succ_ne_zero l1 (eq_of_heq (Sigma.ext_iff.mp heq).2).symm
        rcases h2 with ⟨hci2, _⟩ | ⟨hcl2, hci2⟩
        · have heq := cB.injective (hci_leaf.symm.trans hci2)
          have hjEq : j1 = j2 := congrArg Sigma.fst heq
          subst hjEq
          exact Fin.succ_ne_zero l1 (eq_of_heq (Sigma.ext_iff.mp heq).2)
        · have heq := cB.injective (hci_leaf.symm.trans hci2)
          have hjEq : j1 = j2 := congrArg Sigma.fst heq
          have hxl : x = cA ⟨i, l0.succ⟩ := hx_center.trans (by rw [hjEq, ← hcl2])
          exact hcA_notI' i l0.succ (hxl ▸ hx)
    have hbip : ∃ f : Fin N → Bool, ∀ u w, G.Adj u w → f u ≠ f w := by
      refine ⟨fun v => decide (v ∈ P), fun u w huw => ?_⟩
      by_cases huI : u ∈ I'
      · have hw_notI : w ∉ I' := fun hwI => hI'_indep u huI w hwI huw
        have hw_notC : w ∉ centersA := fun hwC => by
          rcases Finset.mem_image.mp hwC with ⟨i, _, rfl⟩
          exact hno_center_adj u huI i huw
        have huP : u ∈ P := Finset.mem_union_left _ huI
        have hwP : w ∉ P := fun h => (Finset.mem_union.mp h).elim hw_notI hw_notC
        simp [huP, hwP]
      · by_cases hwI : w ∈ I'
        · have hu_notC : u ∉ centersA := fun huC => by
            rcases Finset.mem_image.mp huC with ⟨i, _, rfl⟩
            exact hno_center_adj w hwI i huw.symm
          have huP : u ∉ P := fun h => (Finset.mem_union.mp h).elim huI hu_notC
          have hwP : w ∈ P := Finset.mem_union_left _ hwI
          simp [huP, hwP]
        · have hadjA : (deleteVertsEdges G I').Adj u w := ⟨huw, huI, hwI⟩
          obtain ⟨i, l, h1 | h2⟩ := hsf_exact _ cA hA_eq u w hadjA
          · have huP : u ∈ P := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h1.1.symm⟩)
            have hw_notC : w ∉ centersA := fun hwC => by
              rcases Finset.mem_image.mp hwC with ⟨j, _, hj⟩
              have heq := cA.injective (h1.2.symm.trans hj.symm)
              have hij : i = j := congrArg Sigma.fst heq
              subst hij
              exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp heq).2)
            have hwP : w ∉ P := fun h => (Finset.mem_union.mp h).elim hwI hw_notC
            simp [huP, hwP]
          · have hwP : w ∈ P := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h2.1.symm⟩)
            have hu_notC : u ∉ centersA := fun huC => by
              rcases Finset.mem_image.mp huC with ⟨j, _, hj⟩
              have heq := cA.injective (h2.2.symm.trans hj.symm)
              have hij : i = j := congrArg Sigma.fst heq
              subst hij
              exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp heq).2)
            have huP : u ∉ P := fun h => (Finset.mem_union.mp h).elim huI hu_notC
            simp [huP, hwP]
    have h0 := tauAB_eq_zero_of_bipartite hD hdeg hbip
    omega

/-- **Vertex-Isolation Bound with `U ⊆ K*`**:
When `τ_H := U₂.card + e(H - U₂) < t'` and `t' - 1 - τ_H ≤ K*.card`, coloring `U ⊆ K*` of size
`t' - 1 - τ_H` Blue yields `excessSum a' + 2 * a'.length + t' ≤ K*.card + 1 + τ_H`! -/
theorem vertex_isolation_bound_with_U {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (_hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U₂ : Finset (Fin N)}
    (htau_lt : U₂.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).edgeSet.ncard <
      b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))
    (hU_fit : (b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) - 1 -
      (U₂.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).edgeSet.ncard) ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let t' := b.length - (W₂ + X.card)
    let tau_H := U₂.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).edgeSet.ncard
    let a' := a.drop W₁
    excessSum a' + 2 * a'.length + t' ≤ K_star.card + 1 + tau_H := by
  intro W₁ W₂ t' tau_H a'
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U₂
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hU_fit
  let K_rem := K_star \ U
  have hKrem_card : K_rem.card + U.card = K_star.card := Finset.card_sdiff_add_card_eq_card hUsub
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_rem ∧ y ∈ K_rem))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := (⊥ : SimpleGraph (Fin N))) (Ks₁ := Ks₁) (K_star := K_rem)
      (fun x y hxy => by rcases hxy.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) ha c).2
      (fun v => by simp)
    have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K_rem = 0 := by unfold bdryEdgeCount; simp
    have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
    rw [hb0, he0] at h
    dsimp only [a', W₁, t', W₂, tau_H, Ks₂, H₂, H] at h htau_lt hUcard hKrem_card ⊢
    omega
  · exfalso; obtain ⟨c⟩ := hblue
    have hB_cov : ∀ x y, (G \ R).Adj x y →
        (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U₂ ∪ U ∨ y ∈ U₂ ∪ U ∨ H₂.Adj x y := by
      intro x y ⟨hG, hnotR⟩
      by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
      · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
        by_cases hEq : K = K_star
        · subst hEq
          by_cases hxU : x ∈ U
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hxU))))
          · by_cases hyU : y ∈ U
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hyU)))))
            · exact absurd ⟨hG, Or.inr ⟨Finset.mem_sdiff.mpr ⟨hxK, hxU⟩, Finset.mem_sdiff.mpr ⟨hyK, hyU⟩⟩⟩ hnotR
        · by_cases h1 : K ∈ Ks₁
          · exact absurd ⟨hG, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
          · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
      · have hGrem : (delIntEdgesList G Ks).Adj x y := by
          by_contra hn
          exact hexK (adj_sdiff_delIntEdgesList (G := G) (Ks := Ks) ⟨hG, hn⟩).2
        by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
        by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
        by_cases hxU : x ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hxU))))
        by_cases hyU : y ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hyU)))))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩))))
    have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U₂ ∪ U) (H₂ := H₂) hb hB_cov c
    have hun := Finset.card_union_le U₂ U
    dsimp only [Ks₂, H₂, H] at hle htau_lt hUcard hun
    omega

/-- Any `starForestL b` copy inside `E(Ks₂) ∪ Inc(X ∪ U₂) ∪ E(H₂)` with `Δ(H₂) ≤ 1` has
`countGe b 2 ≤ (∑ K ∈ Ks₂, K.card / 2) + X.card + U₂.card` (ZERO stars of size `≥ 2` in `H₂`!). -/
lemma blue_countGe2_le_starCover {N : ℕ} {B H₂ : SimpleGraph (Fin N)}
    (hH₂_deg : ∀ v : Fin N, H₂.degree v ≤ 1)
    {Ks₂ : Finset (Finset (Fin N))} {X U₂ : Finset (Fin N)} {b : List ℕ}
    (hB_cov : ∀ x y, B.Adj x y →
      (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U₂ ∨ y ∈ U₂ ∨ H₂.Adj x y)
    (c : (starForestL b).Copy B) :
    countGe b 2 ≤ (∑ K ∈ Ks₂, K.card / 2) + X.card + U₂.card := by
  let I2 := (Finset.univ : Finset (Fin b.length)).filter (fun i => 2 ≤ b[i])
  have hI2_card : I2.card = countGe b 2 := (countGe_eq_card_fin b 2).symm
  let I_X := I2.filter (fun i => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
  let I_U := (I2 \ I_X).filter (fun i => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U₂)
  let I_K := I2 \ (I_X ∪ I_U)
  have hIX : I_X.card ≤ X.card := by
    have hex : ∀ i : {i // i ∈ I_X}, ∃ l : Fin (b[i.1] + 1), c ⟨i.1, l⟩ ∈ X := fun i => (Finset.mem_filter.mp i.2).2
    choose fl hfl using hex
    let g : {i // i ∈ I_X} → Fin N := fun i => c ⟨i.1, fl i⟩
    have hginj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
    calc I_X.card = Fintype.card {i // i ∈ I_X} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ X.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfl i)
  have hIU : I_U.card ≤ U₂.card := by
    have hex : ∀ i : {i // i ∈ I_U}, ∃ l : Fin (b[i.1] + 1), c ⟨i.1, l⟩ ∈ U₂ := fun i => (Finset.mem_filter.mp i.2).2
    choose fl hfl using hex
    let g : {i // i ∈ I_U} → Fin N := fun i => c ⟨i.1, fl i⟩
    have hginj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
    calc I_U.card = Fintype.card {i // i ∈ I_U} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ U₂.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfl i)
  have hIK : I_K.card ≤ ∑ K ∈ Ks₂, K.card / 2 := by
    let RK : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    have hsub : I_K ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], RK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
      intro i hi
      have hi2 : i ∈ I2 := (Finset.mem_sdiff.mp hi).1
      have hbi : 2 ≤ b[i] := (Finset.mem_filter.mp hi2).2
      have hnot := (Finset.mem_sdiff.mp hi).2
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_left _ h)
      have hnotU : i ∉ I_U := fun h => hnot (Finset.mem_union_right _ h)
      have hnoXU : ∀ l : Fin (b[i] + 1), c ⟨i, l⟩ ∉ X ∧ c ⟨i, l⟩ ∉ U₂ := fun l =>
        ⟨fun h => hnotX (Finset.mem_filter.mpr ⟨hi2, l, h⟩),
         fun h => hnotU (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi2, hnotX⟩, l, h⟩)⟩
      let l0 : Fin b[i] := ⟨0, by omega⟩
      let l1 : Fin b[i] := ⟨1, by omega⟩
      have hadj0 := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l0)
      have hadj1 := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l1)
      rcases hB_cov _ _ hadj0 with hK | hxX | hyX | hxU | hyU | hH0
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0, hadj0, hK⟩
      · exact absurd hxX (hnoXU 0).1
      · exact absurd hyX (hnoXU l0.succ).1
      · exact absurd hxU (hnoXU 0).2
      · exact absurd hyU (hnoXU l0.succ).2
      · rcases hB_cov _ _ hadj1 with hK | hxX | hyX | hxU | hyU | hH1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l1, hadj1, hK⟩
        · exact absurd hxX (hnoXU 0).1
        · exact absurd hyX (hnoXU l1.succ).1
        · exact absurd hxU (hnoXU 0).2
        · exact absurd hyU (hnoXU l1.succ).2
        · exfalso
          have hne : c ⟨i, l0.succ⟩ ≠ c ⟨i, l1.succ⟩ := fun h => by
            have := eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
            have := congrArg Fin.val this; simp [l0, l1] at this
          have h2le : 2 ≤ H₂.degree (c ⟨i, 0⟩) := by
            rw [← H₂.card_neighborFinset_eq_degree]
            have hs : ({c ⟨i, l0.succ⟩, c ⟨i, l1.succ⟩} : Finset (Fin N)) ⊆ H₂.neighborFinset (c ⟨i, 0⟩) := by
              intro z hz; rw [mem_neighborFinset]
              rcases Finset.mem_insert.mp hz with rfl | hz2
              · exact hH0
              · rw [Finset.mem_singleton.mp hz2]; exact hH1
            have := Finset.card_le_card hs; rw [Finset.card_pair hne] at this; exact this
          have := hH₂_deg (c ⟨i, 0⟩); omega
    have h2 := star_absorb_le_half_sum (R_K := RK) c (fun _ _ h => h.2)
    have h1 := Finset.card_le_card hsub
    have h3 : (Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], RK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ ∑ K ∈ Ks₂, K.card / 2 := by
      convert h2
    exact le_trans h1 h3
  have hcov : I2 ⊆ I_X ∪ I_U ∪ I_K := fun i hi => by
    by_cases h : i ∈ I_X ∪ I_U
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  have hle := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le (I_X ∪ I_U) I_K
  have hu2 := Finset.card_union_le I_X I_U
  omega

/-- **Degree-2 Vertex-Isolation Bound**:
When `Δ(H - U₂) ≤ 1` and `U₂.card < countGe b' 2`, coloring `U ⊆ K*` of size `countGe b' 2 - 1 - U₂.card`
Blue gives `excessSum a' + 2 * a'.length + countGe b' 2 ≤ K*.card + 1 + U₂.card` (ZERO `e(H₂)` loss!). -/
theorem vertex_isolation_bound_with_U_deg2 {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (_hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U₂ : Finset (Fin N)}
    (hH₂_deg : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).degree v ≤ 1)
    (hk2_lt : U₂.card < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)
    (hU_fit : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 -
      U₂.card ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    excessSum a' + 2 * a'.length + countGe b' 2 ≤ K_star.card + 1 + U₂.card := by
  intro W₁ W₂ a' b'
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U₂
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hU_fit
  let K_rem := K_star \ U
  have hKrem_card : K_rem.card + U.card = K_star.card := Finset.card_sdiff_add_card_eq_card hUsub
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_rem ∧ y ∈ K_rem))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := (⊥ : SimpleGraph (Fin N))) (Ks₁ := Ks₁) (K_star := K_rem)
      (fun x y hxy => by rcases hxy.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) ha c).2
      (fun v => by simp)
    have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K_rem = 0 := by unfold bdryEdgeCount; simp
    have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
    rw [hb0, he0] at h
    dsimp only [a', b', W₁, W₂, Ks₂, H₂, H] at h hk2_lt hUcard hKrem_card ⊢
    omega
  · exfalso; obtain ⟨c⟩ := hblue
    have hB_cov : ∀ x y, (G \ R).Adj x y →
        (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U₂ ∪ U ∨ y ∈ U₂ ∪ U ∨ H₂.Adj x y := by
      intro x y ⟨hG, hnotR⟩
      by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
      · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
        by_cases hEq : K = K_star
        · subst hEq
          by_cases hxU : x ∈ U
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hxU))))
          · by_cases hyU : y ∈ U
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hyU)))))
            · exact absurd ⟨hG, Or.inr ⟨Finset.mem_sdiff.mpr ⟨hxK, hxU⟩, Finset.mem_sdiff.mpr ⟨hyK, hyU⟩⟩⟩ hnotR
        · by_cases h1 : K ∈ Ks₁
          · exact absurd ⟨hG, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
          · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
      · have hGrem : (delIntEdgesList G Ks).Adj x y := by
          by_contra hn
          exact hexK (adj_sdiff_delIntEdgesList (G := G) (Ks := Ks) ⟨hG, hn⟩).2
        by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
        by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
        by_cases hxU : x ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hxU))))
        by_cases hyU : y ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hyU)))))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩))))
    have hle := blue_countGe2_le_starCover hH₂_deg (Ks₂ := Ks₂) (X := X) (U₂ := U₂ ∪ U) (H₂ := H₂) hB_cov c
    have hun := Finset.card_union_le U₂ U
    have hcg : countGe b' 2 = countGe b 2 - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) 2
    dsimp only [b', W₂, Ks₂, H₂, H] at hle hk2_lt hUcard hun hcg
    omega

end Erdos561
