module

public import Erdos561.Gap2.CaseII.Gap2CaseIIPeelDrop
public import Erdos561.Gap2.CaseII.Gap2CaseIIClassify

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-! ### 1. Per-Layer Max-Degree Peeling Down to `Δ ≤ 1` (`peel_deg_gt_1_layers`) -/

lemma deg_le_one_edgeSet_ncard_le_matchingNum {N : ℕ} {H₀ H : SimpleGraph (Fin N)}
    (hle : H₀ ≤ H) (hdeg1 : ∀ v : Fin N, H₀.degree v ≤ 1) :
    H₀.edgeSet.ncard ≤ matchingNum H := by
  have hm : HasMatchingOfSize H H₀.edgeSet.ncard :=
    ⟨H₀, hle, by intro _ v; convert hdeg1 v, rfl⟩
  exact le_matchingNum_of_hasMatchingOfSize hm

/-- In the max-degree peel, every selected vertex contributes at height two,
and the edges left at the end form a matching in the original graph. -/
theorem peel_deg_gt_1_layers_z2 {N D : ℕ} (hD2 : 2 ≤ D) (H : SimpleGraph (Fin N))
    (hH_deg : ∀ v : Fin N, H.degree v ≤ D - 1) :
    ∃ (Z : Finset (Fin N)) (z : ℕ → ℕ),
      (∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ 1) ∧
      (∀ u ∈ Z, 2 ≤ H.degree u) ∧
      z 2 = Z.card ∧
      (deleteVertsEdges H Z).edgeSet.ncard ≤ matchingNum H ∧
      (deleteVertsEdges H Z).edgeSet.ncard + Z.card + (∑ h ∈ Finset.Icc 2 D, z h) = H.edgeSet.ncard ∧
      (∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB H α β ≤ z h) ∧
      (∀ (b : List ℕ) (G : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G)
        (J : Finset (Fin b.length)),
        (∀ i ∈ J, ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
        (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
        ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      (∀ v : Fin N, G.degree v ≤ D - 1) →
      ∃ (Z : Finset (Fin N)) (z : ℕ → ℕ),
        (∀ v : Fin N, (deleteVertsEdges G Z).degree v ≤ 1) ∧
        (∀ u ∈ Z, 2 ≤ G.degree u) ∧
        z 2 = Z.card ∧
        (deleteVertsEdges G Z).edgeSet.ncard + Z.card + (∑ h ∈ Finset.Icc 2 D, z h) = G.edgeSet.ncard ∧
        (∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ, α + β = h - 1 →
          (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB G α β ≤ z h) ∧
        (∀ (b : List ℕ) (G' : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G')
          (J : Finset (Fin b.length)),
          (∀ i ∈ J, ∀ l : Fin b[i], G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
          (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
          ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) by
    obtain ⟨Z, z, h1, h2, h3, h4, h5, h6⟩ := hmain H.edgeSet.ncard H rfl hH_deg
    have hleH : deleteVertsEdges H Z ≤ H := fun _ _ h => h.1
    exact ⟨Z, z, h1, h2, h3, deg_le_one_edgeSet_ncard_le_matchingNum hleH h1, h4, h5, h6⟩
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he hdegG
    by_cases hle1 : ∀ v : Fin N, G.degree v ≤ 1
    · refine ⟨∅, fun _ => 0, ?_, by simp, rfl, ?_, ?_, ?_⟩
      · intro v; convert hle1 v; ext x y; simp [deleteVertsEdges]
      · have hEq : deleteVertsEdges G ∅ = G := by ext x y; simp [deleteVertsEdges]
        rw [hEq]; simp
      · intro h hh α β hsum hzo
        have hh2 := (Finset.mem_Icc.mp hh).1
        rw [tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset (fun v => by have := hle1 v; omega) hzo)]
      · intro b G' cB J _ hZ h _
        have hJ0 : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by
          obtain ⟨_, hl⟩ := hZ i hi; exact Finset.notMem_empty _ hl)
        simp [hJ0]
    · push Not at hle1
      obtain ⟨v₀, hv₀⟩ := hle1
      obtain ⟨v, _, hv_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun u => G.degree u) ⟨v₀, Finset.mem_univ v₀⟩
      have hdv_ge : 2 ≤ G.degree v := lt_of_lt_of_le hv₀ (hv_max v₀ (Finset.mem_univ v₀))
      have hdv_le : G.degree v ≤ D - 1 := hdegG v
      set G₁ := deleteVertexEdges G v
      have he_eq : G.edgeSet.ncard = G.degree v + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      have hdeg_le : ∀ u : Fin N, G₁.degree u ≤ G.degree u := fun u => by
        rw [← G₁.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun y hy => (mem_neighborFinset ..).mpr
          ((mem_neighborFinset ..).mp hy).1)
      have hG₁_deg : ∀ u : Fin N, G₁.degree u ≤ D - 1 := fun u => le_trans (hdeg_le u) (hdegG u)
      obtain ⟨Z₁, z₁, hZ₁_deg, hZ₁_ge2, hZ₁_z2, hZ₁_e, hZ₁_tau, hZ₁_hit⟩ :=
        ih G₁.edgeSet.ncard (by omega) G₁ rfl hG₁_deg
      have hv_deg0 : G₁.degree v = 0 := by
        rw [← G₁.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy; exact ((mem_neighborFinset ..).mp hy).2.1 rfl
      have hv_notZ₁ : v ∉ Z₁ := fun hm => by have := hZ₁_ge2 v hm; omega
      set Z := insert v Z₁
      have hdel_eq : deleteVertsEdges G Z = deleteVertsEdges G₁ Z₁ := by
        ext x y; simp only [deleteVertsEdges, Z, G₁, deleteVertexEdges, Finset.mem_insert, not_or]
        tauto
      set z : ℕ → ℕ := fun h => (if h ≤ G.degree v then 1 else 0) + z₁ h
      refine ⟨Z, z, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdel_eq]; exact hZ₁_deg
      · intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu1
        · exact hdv_ge
        · exact le_trans (hZ₁_ge2 u hu1) (hdeg_le u)
      · dsimp only [z]; rw [if_pos hdv_ge, Finset.card_insert_of_notMem hv_notZ₁, hZ₁_z2]; omega
      · rw [hdel_eq, Finset.card_insert_of_notMem hv_notZ₁]
        have hsum_z : ∑ h ∈ Finset.Icc 2 D, z h = (G.degree v - 1) + ∑ h ∈ Finset.Icc 2 D, z₁ h := by
          dsimp only [z]; rw [Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_boole, Nat.cast_id]
          have hfeq : (Finset.Icc 2 D).filter (fun h => h ≤ G.degree v) = Finset.Icc 2 (G.degree v) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hfeq, Nat.card_Icc]; omega
        omega
      · intro h hh α β hsum hzo
        dsimp only [z]
        by_cases hle : h ≤ G.degree v
        · simp only [hle, ↓reduceIte]
          have hstep := tauAB_le_deleteVertexEdges_succ G v α β
          have hih_t := hZ₁_tau h hh α β hsum hzo
          change tauAB G α β ≤ tauAB G₁ α β + 1 at hstep; omega
        · simp only [hle, ↓reduceIte, zero_add]
          have h0 : tauAB G α β = 0 := tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun u => by have := hv_max u (Finset.mem_univ u); omega) hzo)
          omega
      · intro b G' cB J hJ_adj hJ_hit h hh
        dsimp only [z]
        let J_v := J.filter (fun i => ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ = v)
        let J' := J \ J_v
        have hJv_card : J_v.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro i₁ hi₁ i₂ hi₂
          obtain ⟨l₁, hl₁⟩ := (Finset.mem_filter.mp hi₁).2
          obtain ⟨l₂, hl₂⟩ := (Finset.mem_filter.mp hi₂).2
          exact congrArg Sigma.fst (cB.injective (hl₁.trans hl₂.symm))
        have hJv_filt : (J_v.filter (fun i => h ≤ b[i])).card ≤ if h ≤ G.degree v then 1 else 0 := by
          by_cases hle : h ≤ G.degree v
          · simp only [hle, ↓reduceIte]; exact le_trans (Finset.card_le_card (Finset.filter_subset ..)) hJv_card
          · simp only [hle, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro i hi
            have hiJ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            have hbi : h ≤ b[i] := (Finset.mem_filter.mp hi).2
            have hdeg_ci : b[i] ≤ G.degree (cB ⟨i, 0⟩) := by
              rw [← G.card_neighborFinset_eq_degree]
              have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) :=
                fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
              calc b[i] = ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).card := by
                      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
                _ ≤ (G.neighborFinset (cB ⟨i, 0⟩)).card := Finset.card_le_card (fun w hw => by
                      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
                      exact (mem_neighborFinset ..).mpr (hJ_adj i hiJ l))
            have hmax_c := hv_max (cB ⟨i, 0⟩) (Finset.mem_univ _)
            omega
        have hJ'_adj : ∀ i ∈ J', ∀ l : Fin b[i], G₁.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
          intro i hi l
          have hiJ := (Finset.mem_sdiff.mp hi).1
          have hnotv : ¬ ∃ l' : Fin (b[i] + 1), cB ⟨i, l'⟩ = v := fun hex =>
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiJ, hex⟩)
          exact ⟨hJ_adj i hiJ l, fun h0 => hnotv ⟨0, h0⟩, fun hl => hnotv ⟨l.succ, hl⟩⟩
        have hJ'_hit : ∀ i ∈ J', ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z₁ := by
          intro i hi
          have hiJ := (Finset.mem_sdiff.mp hi).1
          have hnotv : ¬ ∃ l' : Fin (b[i] + 1), cB ⟨i, l'⟩ = v := fun hex =>
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiJ, hex⟩)
          obtain ⟨l, hl⟩ := hJ_hit i hiJ
          rcases Finset.mem_insert.mp hl with hlv | hl1
          · exact absurd ⟨l, hlv⟩ hnotv
          · exact ⟨l, hl1⟩
        have hJ'_filt := hZ₁_hit b G' cB J' hJ'_adj hJ'_hit h hh
        have hpart : J.filter (fun i => h ≤ b[i]) =
            J_v.filter (fun i => h ≤ b[i]) ∪ J'.filter (fun i => h ≤ b[i]) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, J_v, J']
          tauto
        rw [hpart]
        exact le_trans (Finset.card_union_le ..) (Nat.add_le_add hJv_filt hJ'_filt)

/-- Max-degree peeling of `H` (`∀ v, H.degree v ≤ D - 1`) down to `Δ(H₀) ≤ 1`, tracking exact
per-layer peel counts `z : ℕ → ℕ` that simultaneously bound `tauAB H α β` for all zero-offset/even-even
pairs AND the number of vertex-disjoint `H`-stars of size `≥ h` touching `Z`. -/
theorem peel_deg_gt_1_layers {N D : ℕ} (hD2 : 2 ≤ D) (H : SimpleGraph (Fin N))
    (hH_deg : ∀ v : Fin N, H.degree v ≤ D - 1) :
    ∃ (Z : Finset (Fin N)) (z : ℕ → ℕ),
      (∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ 1) ∧
      (∀ u ∈ Z, 2 ≤ H.degree u) ∧
      (deleteVertsEdges H Z).edgeSet.ncard + Z.card + (∑ h ∈ Finset.Icc 2 D, z h) = H.edgeSet.ncard ∧
      (∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB H α β ≤ z h) ∧
      (∀ (b : List ℕ) (G : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G)
        (J : Finset (Fin b.length)),
        (∀ i ∈ J, ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
        (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
        ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) := by
  obtain ⟨Z, z, degree, selected, _, _, edges, tau, stars⟩ := peel_deg_gt_1_layers_z2 hD2 H hH_deg
  exact ⟨Z, z, degree, selected, edges, tau, stars⟩

/-! ### 2. Shared Helpers & Blue-Copy Extraction -/

def redGraph_fbm {N : ℕ} (G : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N)))
    (H : SimpleGraph (Fin N)) (Z_R : Finset (Fin N)) (S_e : Finset (Sym2 (Fin N))) :
    SimpleGraph (Fin N) where
  Adj u v := (G.Adj u v ∧ ∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨
    (H.Adj u v ∧ (u ∈ Z_R ∨ v ∈ Z_R)) ∨ (H.Adj u v ∧ s(u, v) ∈ S_e)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, K, hK, hu, hv⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, K, hK, hv, hu⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, by rwa [Sym2.eq_swap]⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact G.loopless.irrefl x h1
    · exact H.loopless.irrefl x h1
    · exact H.loopless.irrefl x h1⟩

lemma edgeFinset_card_eq_ncard_fbm {N : ℕ} (G : SimpleGraph (Fin N)) :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card' G.edgeSet]; congr 1

lemma countGe_drop_le_filter_card {b : List ℕ} (k h : ℕ) (J : Finset (Fin b.length))
    (hJ : b.length - k ≤ J.card) (hb_anti : b.Pairwise (· ≥ ·)) :
    countGe (b.drop k) h ≤ (J.filter (fun i => h ≤ b[i])).card := by
  rw [ns_countGe_drop_antitone hb_anti k h, countGe_eq_card_fin]
  have h1 : (Finset.univ.filter (fun i : Fin b.length => h ≤ b[i])).card ≤
      (J.filter (fun i => h ≤ b[i])).card + (Finset.univ \ J).card := by
    have hsub : Finset.univ.filter (fun i : Fin b.length => h ≤ b[i]) ⊆
        J.filter (fun i => h ≤ b[i]) ∪ (Finset.univ \ J) := by
      intro i hi
      by_cases hiJ : i ∈ J
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiJ, (Finset.mem_filter.mp hi).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiJ⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
  have h2 : (Finset.univ \ J).card + J.card = b.length := by
    simpa [Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
  omega

lemma sum_filter_le_sum_sub_one {b : List ℕ} (hb : IsValidSeq b) (D : ℕ)
    (J : Finset (Fin b.length)) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 2 D) :
    ∑ h ∈ T, (J.filter (fun i => h ≤ b[i])).card ≤ ∑ i ∈ J, (b[i] - 1) := by
  have h1 : ∑ h ∈ T, (J.filter (fun i => h ≤ b[i])).card =
      ∑ i ∈ J, (T.filter (fun h => h ≤ b[i])).card := by
    calc ∑ h ∈ T, (J.filter (fun i => h ≤ b[i])).card
        = ∑ h ∈ T, ∑ i ∈ J, if h ≤ b[i] then 1 else 0 :=
          Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_boole, Nat.cast_id])
      _ = ∑ i ∈ J, ∑ h ∈ T, if h ≤ b[i] then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ J, (T.filter (fun h => h ≤ b[i])).card :=
          Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_boole, Nat.cast_id])
  rw [h1]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hsub : T.filter (fun h => h ≤ b[i]) ⊆ Finset.Icc 2 b[i] := fun h hh => by
    have ⟨hhT, hle⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hT hhT)).1, hle⟩
  have hpos : 1 ≤ b[i] := hb.2.1 _ (List.getElem_mem _)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc; omega

/-- Any `(Z_R, S_e)` with `|Z_R| + |S_e| ≤ w.a'.length - 1` cannot support a Red `w.a` in `redGraph_fbm`,
so `w.hArr` yields a Blue copy `cB` of `w.b` in `ctx.G \ redGraph_fbm`. -/
lemma fitBdry_red_gives_blue {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (Z_R : Finset (Fin ctx.N)) (S_e : Finset (Sym2 (Fin ctx.N)))
    (hcard : Z_R.card + S_e.card ≤ w.a'.length - 1) :
    Nonempty ((starForestL w.b).Copy (ctx.G \ redGraph_fbm ctx.G w.Ks₁ ctx.H Z_R S_e)) := by
  set R := redGraph_fbm ctx.G w.Ks₁ ctx.H Z_R S_e
  have hR_le : R ≤ ctx.G := fun u v h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact (delIntEdgesList_le ctx.G ctx.Ks) ((deleteVertsEdges_le _ _) h1)
    · exact (delIntEdgesList_le ctx.G ctx.Ks) ((deleteVertsEdges_le _ _) h1)
  rcases w.hArr R hR_le with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · exfalso
    let pickV : Sym2 (Fin ctx.N) → Fin ctx.N := fun e => e.out.1
    have hpick_mem : ∀ e : Sym2 (Fin ctx.N), pickV e ∈ e := fun e => by
      have h1 : s(e.out.1, e.out.2) = e := Quot.out_eq e
      have h2 : e.out.1 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_left ..
      rwa [h1] at h2
    let U_R := Z_R ∪ S_e.image pickV
    have hUR_le : U_R.card ≤ w.a'.length - 1 :=
      le_trans (Finset.card_union_le ..) (by have := Finset.card_image_le (s := S_e) (f := pickV); omega)
    have hJ₁ : (Finset.univ.filter (fun i : Fin w.a.length =>
        ∃ K ∈ w.Ks₁, ∃ l : Fin w.a[i], cA ⟨i, 0⟩ ∈ K ∧ cA ⟨i, l.succ⟩ ∈ K)).card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => ctx.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cA (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨K, hK, l, h0, hl⟩
      have hadj : ctx.G.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) :=
        hR_le (cA.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l))
      exact ⟨l, hadj, K, hK, h0, hl⟩
    have hJ₂ : (Finset.univ.filter (fun i : Fin w.a.length =>
        ∃ l : Fin (w.a[i] + 1), cA ⟨i, l⟩ ∈ U_R)).card ≤ U_R.card :=
      stars_touching_le_card cA U_R
    have hcov : (Finset.univ : Finset (Fin w.a.length)) ⊆
        Finset.univ.filter (fun i : Fin w.a.length =>
          ∃ K ∈ w.Ks₁, ∃ l : Fin w.a[i], cA ⟨i, 0⟩ ∈ K ∧ cA ⟨i, l.succ⟩ ∈ K) ∪
        Finset.univ.filter (fun i : Fin w.a.length =>
          ∃ l : Fin (w.a[i] + 1), cA ⟨i, l⟩ ∈ U_R) := by
      intro i _
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      let l₀ : Fin w.a[i] := ⟨0, hpos⟩
      have hRadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l₀.succ⟩) :=
        cA.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l₀)
      rcases hRadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, hZ⟩ | ⟨_, hSe⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l₀, h0, hl⟩)
      · rcases hZ with h0 | hl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, Finset.mem_union_left _ hl⟩)
      · have hmem_pick := hpick_mem s(cA ⟨i, 0⟩, cA ⟨i, l₀.succ⟩)
        have hmemU : pickV s(cA ⟨i, 0⟩, cA ⟨i, l₀.succ⟩) ∈ U_R :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hSe, rfl⟩)
        rcases Sym2.mem_iff.mp hmem_pick with h0 | hl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0 ▸ hmemU⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, hl ▸ hmemU⟩)
    have hcard_a : w.a.length ≤ w.W₁ + U_R.card := by
      calc w.a.length = (Finset.univ : Finset (Fin w.a.length)).card := by simp
        _ ≤ _ := Finset.card_le_card hcov
        _ ≤ _ := Finset.card_union_le ..
        _ ≤ w.W₁ + U_R.card := Nat.add_le_add hJ₁ hJ₂
    have hslen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
    have hspos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
    omega
  · exact ⟨cB⟩

/-- When `w.b'` does not fit inside `w.K_star`, coloring all of `Z` and `H₀.edgeFinset` Red would
force `w.b'` into `w.K_star`, contradiction; hence `w.a'.length - 1 ≤ Z.card + H₀.edgeSet.ncard`. -/
lemma fitBdry_notfit_implies_s_le_ZH₀ {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (Z : Finset (Fin ctx.N)) :
    w.a'.length - 1 ≤ Z.card + (deleteVertsEdges ctx.H Z).edgeSet.ncard := by
  set H₀ := deleteVertsEdges ctx.H Z
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  by_contra hlt; push Not at hlt
  rw [← edgeFinset_card_eq_ncard_fbm H₀] at hlt
  obtain ⟨cB⟩ := fitBdry_red_gives_blue w Z H₀.edgeFinset (by omega)
  set R := redGraph_fbm ctx.G w.Ks₁ ctx.H Z H₀.edgeFinset
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  let J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ ctx.X.card := stars_touching_le_card cB ctx.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => ctx.G.Adj u v ∧ ∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    have hadj : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    exact ⟨l, hadj, K, hK, h0, hl⟩
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have h1 : J_rem.card + (J_X ∪ J_K2).card = w.b.length := by
      simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    have h2 := Finset.card_union_le J_X J_K2
    have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
    omega
  have hJrem_inK : ∀ i ∈ J_rem, ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.K_star := by
    intro i hi l
    have hnotu := (Finset.mem_sdiff.mp hi).2
    have hnotX : ∀ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∉ ctx.X := fun l' hm =>
      hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hm⟩))
    have hnotK2 : ∀ K ∈ Ks₂, ∀ l' : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K) :=
      fun K hK l' h => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l', h⟩))
    have hpos : 0 < w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
    have hedge_inK : ∀ l' : Fin w.b[i], cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l'.succ⟩ ∈ w.K_star := by
      intro l'
      have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l')
      have hG : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) := hadj.1
      have hnotR : ¬ R.Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) := hadj.2
      by_contra hnot
      have hHadj : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) := by
        refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, fun K hKm hK2 => ?_⟩,
          hnotX 0, hnotX l'.succ⟩
        by_cases hKe : K = w.K_star
        · exact hnot (hKe ▸ hK2)
        · by_cases hK1 : K ∈ w.Ks₁
          · exact hnotR (Or.inl ⟨hG, K, hK1, hK2.1, hK2.2⟩)
          · exact hnotK2 K (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩) l' hK2
      by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l'.succ⟩ ∈ Z
      · exact hnotR (Or.inr (Or.inl ⟨hHadj, hZ⟩))
      · push Not at hZ
        exact hnotR (Or.inr (Or.inr ⟨hHadj, mem_edgeFinset.mpr ⟨hHadj, hZ.1, hZ.2⟩⟩))
    cases l using Fin.cases with
    | zero => exact (hedge_inK ⟨0, hpos⟩).1
    | succ l' => exact (hedge_inK l').2
  have hpack : ∑ i ∈ J_rem, (w.b[i] + 1) ≤ w.K_star.card := by
    let Vstar : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)
    have hdisj : (J_rem : Set (Fin w.b.length)).PairwiseDisjoint Vstar := by
      intro i₁ _ i₂ _ hne; change Disjoint (Vstar i₁) (Vstar i₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    have hsub : J_rem.biUnion Vstar ⊆ w.K_star := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨l, _, rfl⟩; exact hJrem_inK i hi l
    have hcard_i : ∀ i ∈ J_rem, (Vstar i).card = w.b[i] + 1 := fun i _ => by
      have hinj : Function.Injective (fun l : Fin (w.b[i] + 1) => cB ⟨i, l⟩) :=
        fun _ _ heq => eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    calc ∑ i ∈ J_rem, (w.b[i] + 1)
        = ∑ i ∈ J_rem, (Vstar i).card := (Finset.sum_congr rfl hcard_i).symm
      _ = (J_rem.biUnion Vstar).card := (Finset.card_biUnion hdisj).symm
      _ ≤ w.K_star.card := Finset.card_le_card hsub
  have hexc_le : excessSum w.b' ≤ ∑ i ∈ J_rem, (w.b[i] - 1) := by
    rw [← excessAbove_one_eq_excessSum]
    exact excessAbove_drop_le_sum w.hb.2.2 (w.W₂ + ctx.X.card) 1 J_rem hJrem_ge
  have hsum_eq : ∑ i ∈ J_rem, (w.b[i] + 1) = 2 * J_rem.card + ∑ i ∈ J_rem, (w.b[i] - 1) := by
    have : ∀ i ∈ J_rem, w.b[i] + 1 = 2 + (w.b[i] - 1) := fun i _ => by
      have hpos : 1 ≤ w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end Erdos561
