module

public import Mathlib.Tactic.FieldSimp
public import Erdos561.Core.EdgeColoring

@[expose] public section

open SimpleGraph Finset

namespace Erdos561

open scoped Classical

lemma card_neighborFinset_eq_two {N : ℕ} {G : SimpleGraph (Fin N)} {v : Fin N}
    (hv : G.degree v = 2) :
    ∃ a b : Fin N, a ≠ b ∧ G.neighborFinset v = {a, b} := by
  have hc : (G.neighborFinset v).card = 2 := by rw [G.card_neighborFinset_eq_degree]; exact hv
  exact Finset.card_eq_two.mp hc

lemma other_neighbor_of_deg_two {N : ℕ} {G : SimpleGraph (Fin N)} {v u : Fin N}
    (hv : G.degree v = 2) (huv : G.Adj v u) :
    ∃ w : Fin N, w ≠ u ∧ G.Adj v w ∧ ∀ x, G.Adj v x → x = u ∨ x = w := by
  obtain ⟨a, b, hab, hnb⟩ := card_neighborFinset_eq_two hv
  have hu_mem : u ∈ ({a, b} : Finset (Fin N)) := by rw [← hnb, mem_neighborFinset]; exact huv
  rcases Finset.mem_insert.mp hu_mem with rfl | hub
  · refine ⟨b, hab.symm, (mem_neighborFinset G v b).mp (by rw [hnb]; simp), fun x hx => ?_⟩
    have hx' : x ∈ ({u, b} : Finset (Fin N)) := by rw [← hnb, mem_neighborFinset]; exact hx
    simpa using hx'
  · have heq : u = b := Finset.mem_singleton.mp hub; subst heq
    refine ⟨a, hab, (mem_neighborFinset G v a).mp (by rw [hnb]; simp), fun x hx => ?_⟩
    have hx' : x ∈ ({a, u} : Finset (Fin N)) := by rw [← hnb, mem_neighborFinset]; exact hx
    rcases Finset.mem_insert.mp hx' with rfl | hx2
    · exact Or.inr rfl
    · exact Or.inl (Finset.mem_singleton.mp hx2)

/-- In a graph where every vertex has degree `0` or `2`, any vertex `v₀` of degree `2` lies on a
closed simple cycle `f : Fin m → Fin N` (`3 ≤ m`). -/
theorem exists_cycle_from_deg_two {N : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v = 0 ∨ G.degree v = 2)
    {v₀ : Fin N} (hv₀ : G.degree v₀ = 2) :
    ∃ (m : ℕ) (f : Fin m → Fin N) (hm3 : 3 ≤ m), Function.Injective f ∧
      (∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin m, ∀ x : Fin N, G.Adj (f i) x →
        x = f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
        x = f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨a₀, _, _, hnb₀⟩ := card_neighborFinset_eq_two hv₀
  have ha₀_adj : G.Adj v₀ a₀ := (mem_neighborFinset G v₀ a₀).mp (by rw [hnb₀]; simp)
  let step : Fin N × Fin N → Fin N × Fin N := fun p =>
    if h : G.degree p.2 = 2 ∧ G.Adj p.2 p.1 then
      (p.2, (other_neighbor_of_deg_two h.1 h.2).choose)
    else p
  let seq : ℕ → Fin N × Fin N := fun k => step^[k] (v₀, a₀)
  let w : ℕ → Fin N := fun k => (seq k).1
  have hstep_eq : ∀ p : Fin N × Fin N, (hc : G.degree p.2 = 2 ∧ G.Adj p.2 p.1) →
      step p = (p.2, (other_neighbor_of_deg_two hc.1 hc.2).choose) := fun p hc => dif_pos hc
  have hinv : ∀ k : ℕ, G.degree (seq k).1 = 2 ∧ G.degree (seq k).2 = 2 ∧
      G.Adj (seq k).1 (seq k).2 := by
    intro k
    induction k with
    | zero =>
      change G.degree v₀ = 2 ∧ G.degree a₀ = 2 ∧ G.Adj v₀ a₀
      have ha_pos : 0 < G.degree a₀ := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v₀, (mem_neighborFinset G a₀ v₀).mpr ha₀_adj.symm⟩
      rcases hdeg a₀ with h0 | h2
      · omega
      · exact ⟨hv₀, h2, ha₀_adj⟩
    | succ k ih =>
      have hseq : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k (v₀, a₀)
      have hc : G.degree (seq k).2 = 2 ∧ G.Adj (seq k).2 (seq k).1 := ⟨ih.2.1, ih.2.2.symm⟩
      have hval : seq (k + 1) = ((seq k).2, (other_neighbor_of_deg_two hc.1 hc.2).choose) :=
        hseq.trans (hstep_eq (seq k) hc)
      have h1 : (seq (k + 1)).1 = (seq k).2 := congrArg Prod.fst hval
      have h2 : (seq (k + 1)).2 = (other_neighbor_of_deg_two hc.1 hc.2).choose := congrArg Prod.snd hval
      have hsp := (other_neighbor_of_deg_two hc.1 hc.2).choose_spec
      have hpos : 0 < G.degree (other_neighbor_of_deg_two hc.1 hc.2).choose := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨(seq k).2, (mem_neighborFinset ..).mpr hsp.2.1.symm⟩
      have hdeg2 : G.degree (other_neighbor_of_deg_two hc.1 hc.2).choose = 2 := by
        rcases hdeg (other_neighbor_of_deg_two hc.1 hc.2).choose with h0 | h2'
        · omega
        · exact h2'
      refine ⟨h1 ▸ hc.1, h2 ▸ hdeg2, ?_⟩
      rw [h1, h2]; exact hsp.2.1
  have hnext : ∀ k : ℕ, w (k + 1) = (seq k).2 := fun k => by
    have hseq : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k (v₀, a₀)
    have hc : G.degree (seq k).2 = 2 ∧ G.Adj (seq k).2 (seq k).1 := ⟨(hinv k).2.1, (hinv k).2.2.symm⟩
    exact congrArg Prod.fst (hseq.trans (hstep_eq (seq k) hc))
  have hadj : ∀ k : ℕ, G.Adj (w k) (w (k + 1)) := fun k => by rw [hnext k]; exact (hinv k).2.2
  have hne2 : ∀ k : ℕ, w (k + 2) ≠ w k := fun k => by
    have h1 : w (k + 2) = (seq (k + 1)).2 := hnext (k + 1)
    have hseq : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k (v₀, a₀)
    have hc : G.degree (seq k).2 = 2 ∧ G.Adj (seq k).2 (seq k).1 := ⟨(hinv k).2.1, (hinv k).2.2.symm⟩
    have h2 : (seq (k + 1)).2 = (other_neighbor_of_deg_two hc.1 hc.2).choose :=
      congrArg Prod.snd (hseq.trans (hstep_eq (seq k) hc))
    rw [h1, h2]; exact (other_neighbor_of_deg_two hc.1 hc.2).choose_spec.1
  have hrep : ∃ t : ℕ, ∃ s < t, w s = w t := by
    by_contra hno; push Not at hno
    have hinj : Function.Injective (fun i : Fin (N + 1) => w i.val) := by
      intro i j hij; by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hno j.val i.val hlt hij
      · exact hno i.val j.val hgt hij.symm
    have := Fintype.card_le_of_injective _ hinj; simp at this
  let t := Nat.find hrep
  have ht_spec : ∃ s < t, w s = w t := Nat.find_spec hrep
  have ht_min : ∀ t' < t, ∀ s < t', w s ≠ w t' := fun t' ht' => by
    have hnot := Nat.find_min hrep ht'; push Not at hnot; exact hnot
  obtain ⟨s, hst, hws⟩ := ht_spec
  set m := t - s
  have hm3 : 3 ≤ m := by
    by_contra hlt; push Not at hlt
    have hcases : t = s + 1 ∨ t = s + 2 := by omega
    rcases hcases with ht1 | ht2
    · have h1 := hadj s; rw [← ht1, ← hws] at h1; exact G.loopless.irrefl _ h1
    · exact hne2 s (by rw [← ht2]; exact hws.symm)
  let f : Fin m → Fin N := fun i => w (s + i.val)
  have hf_inj : Function.Injective f := by
    intro i j hij; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ht_min (s + j.val) (by omega) (s + i.val) (by omega) hij
    · exact ht_min (s + i.val) (by omega) (s + j.val) (by omega) hij.symm
  have hf_adj : ∀ i : Fin m, G.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlast : i.val + 1 = m
    · have hmod : (i.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
      dsimp only [f]; simp only [hmod, add_zero]
      have hst_eq : s + i.val + 1 = t := by omega
      rw [hws, ← hst_eq]; exact hadj (s + i.val)
    · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only [f]; simp only [hmod]
      rw [← Nat.add_assoc]; exact hadj (s + i.val)
  have hf_nb : ∀ i : Fin m, ∀ x : Fin N, G.Adj (f i) x →
      x = f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      x = f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i x hx
    have hdeg_fi : G.degree (f i) = 2 := (hinv (s + i.val)).1
    let ip : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let im : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hadj_p : G.Adj (f i) (f ip) := hf_adj i
    have hadj_m : G.Adj (f i) (f im) := by
      have h1 := hf_adj im
      have heq : (im.val + 1) % m = i.val := by
        dsimp only [im]
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have h2 : (i.val + m - 1) % m = i.val - 1 := by
            have : i.val + m - 1 = (i.val - 1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h2, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]
      have him_eq : (⟨(im.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := Fin.ext heq
      rw [him_eq] at h1; exact h1.symm
    have hne_pm : f ip ≠ f im := fun heq => by
      have hval := congrArg Fin.val (hf_inj heq); dsimp only [ip, im] at hval
      by_cases hi0 : i.val = 0
      · rw [hi0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      · by_cases hil : i.val + 1 = m
        · have h1 : (i.val + 1) % m = 0 := by rw [hil, Nat.mod_self]
          have h2 : (i.val + m - 1) % m = i.val - 1 := by
            have : i.val + m - 1 = (i.val - 1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hval; omega
        · have h1 : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (i.val + m - 1) % m = i.val - 1 := by
            have : i.val + m - 1 = (i.val - 1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hval; omega
    obtain ⟨w', _, _, hw'_all⟩ := other_neighbor_of_deg_two hdeg_fi hadj_p
    have hw'_eq : f im = w' := (hw'_all (f im) hadj_m).elim (fun h => absurd h hne_pm.symm) id
    exact (hw'_all x hx).elim Or.inl (fun h => Or.inr (h.trans hw'_eq.symm))
  exact ⟨m, f, hm3, hf_inj, hf_adj, hf_nb⟩

/-- Any closed even cycle admits a `(1, 1)`-coloring. -/
lemma hasABColoring_cycle_even {N m : ℕ} {G : SimpleGraph (Fin N)}
    (f : Fin m → Fin N) (hm3 : 3 ≤ m) (heven : Even m) (hinj : Function.Injective f)
    (hnb : ∀ i : Fin m, ∀ x, G.Adj (f i) x →
      x = f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      x = f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hG_in : ∀ u v, G.Adj u v → (∃ i, f i = u) ∧ (∃ j, f j = v)) :
    HasABColoring G 1 1 := by
  let R : SimpleGraph (Fin N) := {
    Adj := fun u v => G.Adj u v ∧ ∃ i : Fin m, Even i.val ∧
      ((f i = u ∧ f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = v) ∨
       (f i = v ∧ f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = u))
    symm := ⟨fun _ _ ⟨h1, i, hi, h2⟩ => ⟨h1.symm, i, hi, h2.symm⟩⟩
    loopless := ⟨fun x ⟨h1, _⟩ => G.loopless.irrefl x h1⟩
  }
  refine ⟨R, fun _ _ h => h.1, fun u => ?_, fun u => ?_⟩
  · rw [← R.card_neighborFinset_eq_degree]
    by_cases hu : ∃ i : Fin m, f i = u
    · obtain ⟨i, rfl⟩ := hu
      by_cases hi : Even i.val
      · refine le_trans (Finset.card_le_card (t := {f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩}) (fun x hx => ?_)) (by simp)
        rcases (mem_neighborFinset R _ x).mp hx with ⟨_, j, hj, hcase⟩
        simp only [Finset.mem_singleton]
        rcases hcase with ⟨hfi, rfl⟩ | ⟨rfl, hfj⟩
        · have hij := hinj hfi; subst hij; rfl
        · have hmod := congrArg Fin.val (hinj hfj); dsimp only at hmod
          rcases heven with ⟨k, hk⟩; rcases hi with ⟨a, ha⟩; rcases hj with ⟨b, hb⟩
          by_cases hj1 : j.val + 1 = m
          · rw [hj1, Nat.mod_self] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · refine le_trans (Finset.card_le_card (t := {f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩}) (fun x hx => ?_)) (by simp)
        rcases (mem_neighborFinset R _ x).mp hx with ⟨_, j, hj, hcase⟩
        simp only [Finset.mem_singleton]
        rcases hcase with ⟨hfi, rfl⟩ | ⟨rfl, hfj⟩
        · have hij := hinj hfi; subst hij; exact absurd hj hi
        · have hmod := congrArg Fin.val (hinj hfj); dsimp only at hmod
          have hj_eq : j.val = (i.val + m - 1) % m := by
            by_cases hj1 : j.val + 1 = m
            · rw [hj1, Nat.mod_self] at hmod; rw [← hmod, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hmod
              have h2 : i.val + m - 1 = j.val + m := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          congr 1; exact Fin.ext hj_eq
    · have hemp : R.neighborFinset u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx =>
        hu (hG_in u x ((mem_neighborFinset R u x).mp hx).1).1)
      rw [hemp]; simp
  · rw [← (G \ R).card_neighborFinset_eq_degree]
    by_cases hu : ∃ i : Fin m, f i = u
    · obtain ⟨i, rfl⟩ := hu
      by_cases hi : Even i.val
      · refine le_trans (Finset.card_le_card (t := {f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩}) (fun x hx => ?_)) (by simp)
        rcases (mem_neighborFinset (G \ R) _ x).mp hx with ⟨hadj, hnotR⟩
        simp only [Finset.mem_singleton]
        exact (hnb i x hadj).elim (fun h => absurd ⟨hadj, i, hi, Or.inl ⟨rfl, h.symm⟩⟩ hnotR) id
      · refine le_trans (Finset.card_le_card (t := {f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩}) (fun x hx => ?_)) (by simp)
        rcases (mem_neighborFinset (G \ R) _ x).mp hx with ⟨hadj, hnotR⟩
        simp only [Finset.mem_singleton]
        rcases hnb i x hadj with rfl | rfl
        · rfl
        · let im : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          have him_ev : Even im.val := by
            rcases heven with ⟨k, hk⟩
            have hi_odd : i.val % 2 = 1 := (Nat.not_even_iff_odd.mp hi).elim (fun a ha => by omega)
            have : (i.val + m - 1) % m = i.val - 1 := by
              have h2 : i.val + m - 1 = (i.val - 1) + m := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            dsimp only [im]; rw [this]; exact ⟨(i.val - 1) / 2, by omega⟩
          have him_next : (im.val + 1) % m = i.val := by
            have hi_pos : 1 ≤ i.val := by by_contra h0; exact hi ⟨0, by omega⟩
            have : (i.val + m - 1) % m = i.val - 1 := by
              have h2 : i.val + m - 1 = (i.val - 1) + m := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            dsimp only [im]; rw [this, Nat.sub_add_cancel hi_pos, Nat.mod_eq_of_lt i.isLt]
          exact absurd ⟨hadj, im, him_ev, Or.inr ⟨rfl, congrArg f (Fin.ext him_next)⟩⟩ hnotR
    · have hemp : (G \ R).neighborFinset u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx =>
        hu (hG_in u x ((mem_neighborFinset (G \ R) u x).mp hx).1).1)
      rw [hemp]; simp

end Erdos561
