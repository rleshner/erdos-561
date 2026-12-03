module

public import Erdos561.Step3.NonShiftTools
public import Erdos561.Gap2.CaseII.Gap2CaseIIZeroPeel

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

/-- Upper-tail excess of a star-size list `b` above threshold `M`: `∑ i, (b[i] - M)`. -/
def excessAbove (b : List ℕ) (M : ℕ) : ℕ :=
  (b.map (fun x => x - M)).sum

lemma excessAbove_one_eq_excessSum (b : List ℕ) : excessAbove b 1 = excessSum b := by
  unfold excessAbove excessSum
  rw [← List.sum_ofFn]; congr 1
  apply List.ext_getElem <;> simp

lemma excessAbove_eq_sum_countGe (b : List ℕ) (M D : ℕ) (hmax : ∀ x ∈ b, x ≤ D) :
    excessAbove b M = ∑ h ∈ Finset.Icc (M + 1) D, countGe b h := by
  induction b with
  | nil => simp [excessAbove, countGe]
  | cons x xs ih =>
    have hx : x ≤ D := hmax x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hmax y (List.mem_cons_of_mem _ hy))
    simp only [excessAbove, List.map_cons, List.sum_cons] at hxs ⊢
    have hstep : ∀ h, countGe (x :: xs) h = (if h ≤ x then 1 else 0) + countGe xs h := fun h => by
      by_cases hle : h ≤ x <;> simp [countGe, hle, Nat.add_comm]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← hxs]
    have hcard : ∑ h ∈ Finset.Icc (M + 1) D, (if h ≤ x then 1 else 0) = x - M := by
      rw [Finset.sum_boole, Nat.cast_id]
      have heq : (Finset.Icc (M + 1) D).filter (fun h => h ≤ x) = Finset.Icc (M + 1) x := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [heq, Nat.card_Icc]; omega
    omega

/-- Vertex-disjoint star-excess property for a peeling `(Z, E_Z)` of `H` at threshold `M`:
for any family of pairwise vertex-disjoint stars `(ctr i, leaves i)` in `H`,
if every vertex of `leaves i` is adjacent to `ctr i` in `H` and no star lies in `H₀`?
Wait: even cleaner — if `Δ(H₀) ≤ M`, then ALL stars satisfy `∑ i, ((leaves i).card - M) ≤ E_Z`! -/
def StarExcessLe {N : ℕ} (H : SimpleGraph (Fin N)) (M E_Z : ℕ) : Prop :=
  ∀ {s : ℕ} (ctr : Fin s → Fin N) (leaves : Fin s → Finset (Fin N)),
    (∀ i, ctr i ∉ leaves i) →
    (∀ i j, i ≠ j → Disjoint (insert (ctr i) (leaves i)) (insert (ctr j) (leaves j))) →
    (∀ i, ∀ w ∈ leaves i, H.Adj (ctr i) w) →
    ∑ i : Fin s, ((leaves i).card - M) ≤ E_Z

/-- **Bounded Sequential Degree-Peeling (`peel_deg_gt_M_bounded`)**:
Peels a set `Z` of at most `lim` vertices of residual degree `≥ M + 1` from `H`,
stopping either when `Z.card = lim` or when `Δ(deleteVertsEdges H Z) ≤ M`. -/
theorem peel_deg_gt_M_bounded {N D M : ℕ} (hM1 : 1 ≤ M) (H : SimpleGraph (Fin N)) (lim : ℕ) :
    ∃ (Z : Finset (Fin N)) (E_Z : ℕ),
      Z.card ≤ lim ∧
      (Z.card = lim ∨ ∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ M) ∧
      Z.card ≤ E_Z ∧
      (deleteVertsEdges H Z).edgeSet.ncard + M * Z.card + E_Z = H.edgeSet.ncard ∧
      (∑ h ∈ Finset.Icc (M + 1) D, tauAB H 0 (h - 1)) ≤
        E_Z + ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges H Z) 0 (h - 1) ∧
      (∑ h ∈ Finset.Icc (M + 1) D, tauAB H (h - 1) 0) ≤
        E_Z + ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges H Z) (h - 1) 0 ∧
      (∀ {s : ℕ} (ctr : Fin s → Fin N) (leaves : Fin s → Finset (Fin N)),
        (∀ i, ctr i ∉ leaves i) →
        (∀ i j, i ≠ j → Disjoint (insert (ctr i) (leaves i)) (insert (ctr j) (leaves j))) →
        (∀ i, ∀ w ∈ leaves i, H.Adj (ctr i) w) →
        (∀ i, ∀ w ∈ leaves i, ¬ (deleteVertsEdges H Z).Adj (ctr i) w → True) →
        (∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ M) →
        ∑ i : Fin s, ((leaves i).card - M) ≤ E_Z) := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e → ∀ lim : ℕ,
      ∃ (Z : Finset (Fin N)) (E_Z : ℕ),
        Z.card ≤ lim ∧
        (Z.card = lim ∨ ∀ v : Fin N, (deleteVertsEdges G Z).degree v ≤ M) ∧
        (∀ v ∈ Z, 1 ≤ G.degree v) ∧
        Z.card ≤ E_Z ∧
        (deleteVertsEdges G Z).edgeSet.ncard + M * Z.card + E_Z = G.edgeSet.ncard ∧
        (∑ h ∈ Finset.Icc (M + 1) D, tauAB G 0 (h - 1)) ≤
          E_Z + ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges G Z) 0 (h - 1) ∧
        (∑ h ∈ Finset.Icc (M + 1) D, tauAB G (h - 1) 0) ≤
          E_Z + ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges G Z) (h - 1) 0 ∧
        ((∀ v : Fin N, (deleteVertsEdges G Z).degree v ≤ M) → StarExcessLe G M E_Z) by
    obtain ⟨Z, E_Z, h1, h2, _, h3, h4, h5, h6, h7⟩ := hmain H.edgeSet.ncard H rfl lim
    exact ⟨Z, E_Z, h1, h2, h3, h4, h5, h6, fun ctr leaves hc hd ha _ hdeg => h7 hdeg ctr leaves hc hd ha⟩
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he lim
    by_cases hlim0 : lim = 0
    · have hEq : deleteVertsEdges G ∅ = G := by ext x y; simp [deleteVertsEdges]
      refine ⟨∅, 0, by simp, Or.inl (by simp [hlim0]), by simp, by simp,
        by rw [hEq]; simp, by rw [hEq]; simp, by rw [hEq]; simp, ?_⟩
      intro hdeg s ctr leaves _ _ hadj
      rw [hEq] at hdeg
      have h0 : ∀ i : Fin s, (leaves i).card - M = 0 := fun i => by
        have hsub : leaves i ⊆ G.neighborFinset (ctr i) := fun w hw => (mem_neighborFinset ..).mpr (hadj i w hw)
        have hc := Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree] at hc
        have := hdeg (ctr i); omega
      simp [h0]
    · by_cases hdegM : ∀ v : Fin N, G.degree v ≤ M
      · have hEq : deleteVertsEdges G ∅ = G := by ext x y; simp [deleteVertsEdges]
        refine ⟨∅, 0, by simp, Or.inr (by rw [hEq]; exact hdegM),
          by simp, by simp, by rw [hEq]; simp, by rw [hEq]; simp, by rw [hEq]; simp, ?_⟩
        intro _ s ctr leaves _ _ hadj
        have h0 : ∀ i : Fin s, (leaves i).card - M = 0 := fun i => by
          have hsub : leaves i ⊆ G.neighborFinset (ctr i) := fun w hw => (mem_neighborFinset ..).mpr (hadj i w hw)
          have hc := Finset.card_le_card hsub
          rw [G.card_neighborFinset_eq_degree] at hc
          have := hdegM (ctr i); omega
        simp [h0]
      · push Not at hdegM
        obtain ⟨v₀, hv₀⟩ := hdegM
        have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
        obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun u => G.degree u) huniv
        have hdv : M + 1 ≤ G.degree v := lt_of_lt_of_le hv₀ (hvmax v₀ (Finset.mem_univ v₀))
        let G₁ := deleteVertexEdges G v
        have he_eq : G.edgeSet.ncard = G.degree v + G₁.edgeSet.ncard :=
          edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
        have he_lt : G₁.edgeSet.ncard < e := by omega
        obtain ⟨Z', E', hZ'lim, hZ'stop, hZ'pos, hZ'leE, he1, htauB1, htauR1, hex1⟩ :=
          ih G₁.edgeSet.ncard he_lt G₁ rfl (lim - 1)
        have hv_notZ' : v ∉ Z' := fun hvZ => by
          have h1 := hZ'pos v hvZ
          have h0 : G₁.degree v = 0 := by
            rw [← G₁.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 rfl
          omega
        have hdel_eq : deleteVertsEdges G (insert v Z') = deleteVertsEdges G₁ Z' := by
          ext x y
          simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or, G₁]
          tauto
        have hcard_ins : (insert v Z').card = Z'.card + 1 := Finset.card_insert_of_notMem hv_notZ'
        have htau_step : ∀ (dir : Bool),
            ∑ h ∈ Finset.Icc (M + 1) D, (if dir then tauAB G 0 (h - 1) else tauAB G (h - 1) 0) ≤
            (G.degree v - M) + ∑ h ∈ Finset.Icc (M + 1) D,
              (if dir then tauAB G₁ 0 (h - 1) else tauAB G₁ (h - 1) 0) := by
          intro dir
          have hper : ∀ h ∈ Finset.Icc (M + 1) D,
              (if dir then tauAB G 0 (h - 1) else tauAB G (h - 1) 0) ≤
              (if h ≤ G.degree v then 1 else 0) +
                (if dir then tauAB G₁ 0 (h - 1) else tauAB G₁ (h - 1) 0) := by
            intro h hh
            by_cases hle : h ≤ G.degree v
            · simp only [hle, ↓reduceIte]
              cases dir <;> simp only [↓reduceIte, Bool.false_eq_true]
              · have := tauAB_le_deleteVertexEdges_succ G v (h - 1) 0; dsimp only [G₁]; omega
              · have := tauAB_le_deleteVertexEdges_succ G v 0 (h - 1); dsimp only [G₁]; omega
            · simp only [hle, ↓reduceIte, zero_add]
              have hdeg_lt : ∀ u : Fin N, G.degree u ≤ h - 1 := fun u => by
                have := hvmax u (Finset.mem_univ u); omega
              cases dir <;> simp only [↓reduceIte, Bool.false_eq_true]
              · have h0 : tauAB G (h - 1) 0 = 0 := tauAB_eq_zero_of_hasABColoring
                  (hasABColoring_zeroOffset (fun u => by have := hdeg_lt u; omega) (Or.inr (Or.inl rfl)))
                omega
              · have h0 : tauAB G 0 (h - 1) = 0 := tauAB_eq_zero_of_hasABColoring
                  (hasABColoring_zeroOffset (fun u => by have := hdeg_lt u; omega) (Or.inl rfl))
                omega
          calc ∑ h ∈ Finset.Icc (M + 1) D, (if dir then tauAB G 0 (h - 1) else tauAB G (h - 1) 0)
              ≤ ∑ h ∈ Finset.Icc (M + 1) D, ((if h ≤ G.degree v then 1 else 0) +
                  (if dir then tauAB G₁ 0 (h - 1) else tauAB G₁ (h - 1) 0)) := Finset.sum_le_sum hper
            _ = (∑ h ∈ Finset.Icc (M + 1) D, if h ≤ G.degree v then 1 else 0) +
                ∑ h ∈ Finset.Icc (M + 1) D, (if dir then tauAB G₁ 0 (h - 1) else tauAB G₁ (h - 1) 0) :=
                  Finset.sum_add_distrib
            _ ≤ (G.degree v - M) + ∑ h ∈ Finset.Icc (M + 1) D,
                  (if dir then tauAB G₁ 0 (h - 1) else tauAB G₁ (h - 1) 0) := by
                gcongr
                rw [Finset.sum_boole, Nat.cast_id]
                have hsub : (Finset.Icc (M + 1) D).filter (fun h => h ≤ G.degree v) ⊆
                    Finset.Icc (M + 1) (G.degree v) := fun h hh =>
                  Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
                have hc := Finset.card_le_card hsub
                rw [Nat.card_Icc] at hc; omega
        refine ⟨insert v Z', (G.degree v - M) + E', by omega, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
        · rcases hZ'stop with hlim_eq | hdeg_le
          · exact Or.inl (by omega)
          · exact Or.inr (by rw [hdel_eq]; exact hdeg_le)
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · omega
          · have := hZ'pos u hu'
            have hle : G₁.degree u ≤ G.degree u := by
              rw [← G₁.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
              exact Finset.card_le_card (fun w hw => by
                rw [mem_neighborFinset] at hw ⊢; exact hw.1)
            omega
        · rw [hdel_eq, hcard_ins]
          have hmul : M * (Z'.card + 1) = M * Z'.card + M := by ring
          omega
        · rw [hdel_eq]
          have hB := htau_step true; simp only [↓reduceIte] at hB; omega
        · rw [hdel_eq]
          have hR := htau_step false; simp only [Bool.false_eq_true, ↓reduceIte] at hR; omega
        · rw [hdel_eq]
          intro hdeg s ctr leaves hctr_not hdisj hadj
          let leaves' : Fin s → Finset (Fin N) := fun i => if ctr i = v then ∅ else (leaves i).erase v
          have hih_ex : ∑ i : Fin s, ((leaves' i).card - M) ≤ E' := by
            refine hex1 hdeg ctr leaves' (fun i => ?_) (fun i j hij => ?_) (fun i w hw => ?_)
            · dsimp only [leaves']; split_ifs
              · exact Finset.notMem_empty _
              · exact fun h => hctr_not i (Finset.mem_of_mem_erase h)
            · refine Disjoint.mono ?_ ?_ (hdisj i j hij)
              · intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
                · exact Finset.mem_insert_self ..
                · dsimp only [leaves'] at h2; split_ifs at h2
                  · exact absurd h2 (Finset.notMem_empty _)
                  · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h2)
              · intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
                · exact Finset.mem_insert_self ..
                · dsimp only [leaves'] at h2; split_ifs at h2
                  · exact absurd h2 (Finset.notMem_empty _)
                  · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h2)
            · dsimp only [leaves'] at hw; split_ifs at hw with hcv
              · exact absurd hw (Finset.notMem_empty _)
              · exact ⟨hadj i w (Finset.mem_of_mem_erase hw), hcv, (Finset.mem_erase.mp hw).1⟩
          -- At most ONE index `i₀ : Fin s` has `v ∈ insert (ctr i₀) (leaves i₀)`!
          by_cases hexv : ∃ i₀ : Fin s, v ∈ insert (ctr i₀) (leaves i₀)
          · obtain ⟨i₀, hi₀⟩ := hexv
            have hother : ∀ i : Fin s, i ≠ i₀ → leaves' i = leaves i := fun i hne => by
              have hnotv : v ∉ insert (ctr i) (leaves i) :=
                Finset.disjoint_right.mp (hdisj i i₀ hne) hi₀
              have hcv : ctr i ≠ v := fun h => hnotv (h ▸ Finset.mem_insert_self ..)
              have hlv : v ∉ leaves i := fun h => hnotv (Finset.mem_insert_of_mem h)
              dsimp only [leaves']; rw [if_neg hcv, Finset.erase_eq_of_notMem hlv]
            have hi₀_bound : (leaves i₀).card - M ≤ (G.degree v - M) + ((leaves' i₀).card - M) := by
              by_cases hcv : ctr i₀ = v
              · have hsub : leaves i₀ ⊆ G.neighborFinset v := fun w hw =>
                  (mem_neighborFinset ..).mpr (hcv ▸ hadj i₀ w hw)
                have hc := Finset.card_le_card hsub
                rw [G.card_neighborFinset_eq_degree] at hc
                omega
              · have hcard_er : (leaves i₀).card ≤ ((leaves i₀).erase v).card + 1 := by
                  have hlv : v ∈ leaves i₀ := by
                    rcases Finset.mem_insert.mp hi₀ with h | h
                    · exact absurd h.symm hcv
                    · exact h
                  have := Finset.card_erase_add_one hlv; omega
                dsimp only [leaves']; rw [if_neg hcv]; omega
            have hsum_split : ∑ i : Fin s, ((leaves i).card - M) ≤
                (G.degree v - M) + ∑ i : Fin s, ((leaves' i).card - M) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              have hrest : ∑ i ∈ Finset.univ.erase i₀, ((leaves i).card - M) =
                  ∑ i ∈ Finset.univ.erase i₀, ((leaves' i).card - M) :=
                Finset.sum_congr rfl (fun i hi => by rw [hother i (Finset.mem_erase.mp hi).1])
              omega
            omega
          · push Not at hexv
            have hall_eq : ∀ i : Fin s, leaves' i = leaves i := fun i => by
              have hnotv := hexv i
              have hcv : ctr i ≠ v := fun h => hnotv (h ▸ Finset.mem_insert_self ..)
              have hlv : v ∉ leaves i := fun h => hnotv (Finset.mem_insert_of_mem h)
              dsimp only [leaves']; rw [if_neg hcv, Finset.erase_eq_of_notMem hlv]
            have heq_sum : ∑ i : Fin s, ((leaves i).card - M) = ∑ i : Fin s, ((leaves' i).card - M) :=
              Finset.sum_congr rfl (fun i _ => by rw [hall_eq i])
            omega

/-- **Unbounded Sequential Degree-Peeling (`peel_deg_gt_M`)**:
Peels `Z` from `H` until `∀ v, (deleteVertsEdges H Z).degree v ≤ M`. -/
theorem peel_deg_gt_M {N D M : ℕ} (hM1 : 1 ≤ M) (H : SimpleGraph (Fin N)) :
    ∃ (Z : Finset (Fin N)) (E_Z : ℕ),
      (∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ M) ∧
      Z.card ≤ E_Z ∧
      (deleteVertsEdges H Z).edgeSet.ncard + M * Z.card + E_Z = H.edgeSet.ncard ∧
      (∑ h ∈ Finset.Icc (M + 1) D, tauAB H 0 (h - 1)) ≤ E_Z ∧
      (∑ h ∈ Finset.Icc (M + 1) D, tauAB H (h - 1) 0) ≤ E_Z ∧
      StarExcessLe H M E_Z := by
  obtain ⟨Z, E_Z, hZle, hstop, hZleE, he, htauB, htauR, hex⟩ :=
    peel_deg_gt_M_bounded (D := D) hM1 H (N + 1)
  have hdeg : ∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ M := by
    rcases hstop with hlim | hdeg
    · have : Z.card ≤ N := by simpa using Finset.card_le_univ Z
      omega
    · exact hdeg
  have htauB0 : ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges H Z) 0 (h - 1) = 0 :=
    Finset.sum_eq_zero (fun h hh => tauAB_eq_zero_of_hasABColoring
      (hasABColoring_zeroOffset (fun v => by have := hdeg v; have := (Finset.mem_Icc.mp hh).1; omega) (Or.inl rfl)))
  have htauR0 : ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges H Z) (h - 1) 0 = 0 :=
    Finset.sum_eq_zero (fun h hh => tauAB_eq_zero_of_hasABColoring
      (hasABColoring_zeroOffset (fun v => by have := hdeg v; have := (Finset.mem_Icc.mp hh).1; omega) (Or.inr (Or.inl rfl))))
  rw [htauB0, add_zero] at htauB
  rw [htauR0, add_zero] at htauR
  exact ⟨Z, E_Z, hdeg, hZleE, he, htauB, htauR, fun ctr leaves hc hd ha => hex ctr leaves hc hd ha (fun _ _ _ _ => trivial) hdeg⟩

end Erdos561
