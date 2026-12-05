module

public import Erdos561.Gap2.Core.Gap2SymmGrid
public import Erdos561.Gap3.Core.ShiftFamK0
public import Erdos561.Gap2.CaseII.Gap2CaseIIRemW

public section

open Erdos561 SimpleGraph Finset
open scoped Classical

namespace GapClosure

private lemma weaker_pair {N : Nat} {H : SimpleGraph (Fin N)} {a b r s : List Nat}
    (ha : IsValidSeq a) (hb : IsValidSeq b) (hr : IsValidSeq r) (hs : IsValidSeq s)
    (hR : ∀ j, 1 ≤ j → countGe r j ≤ countGe a j)
    (hB : ∀ j, 1 ≤ j → countGe s j ≤ countGe b j)
    (arr : Arrows H (starForestL a) (starForestL b)) : Arrows H (starForestL r) (starForestL s) := by
  intro C hC
  rcases arr C hC with red | blue
  · exact Or.inl (starForestL_isContained_of_countGe_le hr ha hR red)
  · exact Or.inr (starForestL_isContained_of_countGe_le hs hb hB blue)

/-- A list of certified pairs for one graph implies a shift family whenever each
shifted pair fits inside its designated certificate, threshold by threshold. -/
theorem shift_of_certificates {N d : Nat} {H : SimpleGraph (Fin N)} {S : Finset Nat}
    {n m : List Nat} (hn : IsValidSeq n) (hm : IsValidSeq m)
    (cert : ∀ x ∈ S, ∃ a b, IsValidSeq a ∧ IsValidSeq b ∧ Arrows H (starForestL a) (starForestL b) ∧
      (∀ j, 1 ≤ j → countGe n j ≤ countGe a j + x) ∧
      (∀ j, 1 ≤ j → countGe m j ≤ countGe b j + (d-x))) :
    ArrowsFam H (shiftFam n m d S 0) := by
  intro p hp
  have valid := isValidFam_shiftFam hn hm d S 0 p hp
  obtain ⟨_, x, hx, k, hk, left, right⟩ := mem_shiftFam_iff.mp hp
  have k0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  simp only [Nat.sub_zero, dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy)),
    dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at left right
  obtain ⟨a,b,ha,hb,arr,ca,cb⟩ := cert x hx
  apply weaker_pair ha hb valid.1 valid.2 _ _ arr
  · intro j hj
    rw [left, ns_countGe_drop_antitone hn.2.2]
    exact Nat.sub_le_of_le_add (ca j hj)
  · intro j hj
    rw [right, ns_countGe_drop_antitone hm.2.2]
    exact Nat.sub_le_of_le_add (cb j hj)

/-- Threshold counts of the largest common parent for a full certificate and a
certificate reached after dropping `d` stars. -/
def clippedCount (a r : List Nat) (d j : Nat) := min (countGe a j) (countGe r j + d)

def clippedSeq (a r : List Nat) (d : Nat) := seqOfCounts (a.headD 0) (clippedCount a r d)

private lemma clip_spec_pos {a r : List Nat} (ha : IsValidSeq a) (d : Nat) (positive : 1 ≤ countGe r 1 + d) :
    IsValidSeq (clippedSeq a r d) ∧ ∀ j, 1 ≤ j → countGe (clippedSeq a r d) j = clippedCount a r d j := by
  have anti (x y : Nat) (_ : 1 ≤ x) (hxy : x ≤ y) : clippedCount a r d y ≤ clippedCount a r d x :=
    min_le_min (countGe_antitone_nat a hxy) (Nat.add_le_add_right (countGe_antitone_nat r hxy) _)
  have zero (x : Nat) (hx : a.headD 0 < x) : clippedCount a r d x = 0 := by
    have hx' : a[0]'(isValidSeq_length_pos ha) < x := by
      cases a with
      | nil => exact False.elim (ha.1 rfl)
      | cons y ys => exact hx
    simp only [clippedCount, countGe_eq_zero_of_head_lt ha hx', Nat.zero_min]
  have pos : 1 ≤ clippedCount a r d 1 := by
    rw [clippedCount, countGe_one_eq_length ha]
    exact le_min (isValidSeq_length_pos ha) positive
  exact ⟨isValidSeq_seqOfCounts anti zero pos, countGe_seqOfCounts anti zero⟩

private lemma clip_spec {a r : List Nat} (ha : IsValidSeq a) (hr : IsValidSeq r) (d : Nat) :
    IsValidSeq (clippedSeq a r d) ∧ ∀ j, 1 ≤ j → countGe (clippedSeq a r d) j = clippedCount a r d j :=
  clip_spec_pos ha d (by rw [countGe_one_eq_length hr]; exact (isValidSeq_length_pos hr).trans (Nat.le_add_right ..))

/-- Combine certified red and blue residuals into one shift family. Any shift whose
red drop reaches `p` or whose blue drop reaches `q` is admissible. -/
theorem clipped_shifts {N d p q : Nat} {H : SimpleGraph (Fin N)} {S : Finset Nat}
    {a b r s : List Nat} (ha : IsValidSeq a) (hb : IsValidSeq b) (hr : IsValidSeq r) (hs : IsValidSeq s)
    (left : Arrows H (starForestL r) (starForestL b)) (right : Arrows H (starForestL a) (starForestL s))
    (cover : ∀ x ∈ S, p ≤ x ∨ q ≤ d - x) :
    ArrowsFam H (shiftFam (clippedSeq a r p) (clippedSeq b s q) d S 0) := by
  obtain ⟨va, ca⟩ := clip_spec ha hr p
  obtain ⟨vb, cb⟩ := clip_spec hb hs q
  apply shift_of_certificates va vb
  intro x hx
  rcases cover x hx with hp | hq
  · refine ⟨r,b,hr,hb,left,?_,?_⟩
    · intro j hj
      rw [ca j hj]; exact (min_le_right ..).trans (Nat.add_le_add_left hp _)
    · intro j hj
      rw [cb j hj]; exact (min_le_left ..).trans (Nat.le_add_right ..)
  · refine ⟨a,s,ha,hs,right,?_,?_⟩
    · intro j hj
      rw [ca j hj]; exact (min_le_left ..).trans (Nat.le_add_right ..)
    · intro j hj
      rw [cb j hj]; exact (min_le_right ..).trans (Nat.add_le_add_left hq _)

/-- Apply the existing strict induction directly to the combined family. -/
theorem clipped_lower_bound {N d p q L : Nat} {H : SimpleGraph (Fin N)} {S : Finset Nat}
    {a b r s : List Nat} (ha : IsValidSeq a) (hb : IsValidSeq b) (hr : IsValidSeq r) (hs : IsValidSeq s)
    (left : Arrows H (starForestL r) (starForestL b)) (right : Arrows H (starForestL a) (starForestL s))
    (hS : ∀ x ∈ S, x ≤ d) (cover : ∀ x ∈ S, p ≤ x ∨ q ≤ d - x) (ih : IH_shift_k0 L)
    (smaller : targetLFam (shiftFam (clippedSeq a r p) (clippedSeq b s q) d S 0) < L) :
    targetLFam (shiftFam (clippedSeq a r p) (clippedSeq b s q) d S 0) ≤ H.edgeSet.ncard :=
  ih le_rfl (clip_spec ha hr p).1 (clip_spec hb hs q).1 hS (clipped_shifts ha hb hr hs left right cover) smaller


/-- Compute a layer from two cumulative star counts. -/
private def cellWidth (A B : Nat → Nat) (d : Nat) (S : Finset Nat) (h : Nat) :=
  (Icc 1 h).sup fun u => S.sup fun x =>
    let v := h + 1 - u
    if x < A u ∧ d - x < B v then A u + B v - d - 1 else 0

/-- For each layer, a legal combined shift draws its width from one of the
two monochromatic residuals. The choice may depend on the layer. -/
private theorem clipped_cell_le_max (A B R Q : Nat → Nat) {d e p q h : Nat} {S T : Finset Nat}
    (hS : ∀ x ∈ S, x ≤ d) (hT : ∀ y ∈ T, y ≤ e) (cover : ∀ y ∈ T, p ≤ y ∨ q ≤ e-y) :
    cellWidth (fun u => min (A u) (R u+p)) (fun v => min (B v) (Q v+q))
      (d+e) (finsetAdd S T) h ≤ max (cellWidth R B d S h) (cellWidth A Q d S h) := by
  unfold cellWidth
  refine Finset.sup_le fun u hu => Finset.sup_le fun z hz => ?_
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_finsetAdd_iff.mp hz
  let v := h+1-u
  change (if x+y < min (A u) (R u+p) ∧ d+e-(x+y) < min (B v) (Q v+q)
    then min (A u) (R u+p) + min (B v) (Q v+q) - (d+e) - 1 else 0) ≤ _
  split
  · rename_i hits
    have dx := hS x hx
    have ey := hT y hy
    have lower (P M : Nat → Nat) (red : x < P u) (blue : d-x < M v) :
        P u + M v - d - 1 ≤ cellWidth P M d S h := by
      let f (i z : Nat) := if z < P i ∧ d-z < M (h+1-i) then P i + M (h+1-i) - d - 1 else 0
      have at₁ : f u x ≤ S.sup (f u) := Finset.le_sup hx
      have at₂ : S.sup (f u) ≤ (Icc 1 h).sup (fun i => S.sup (f i)) := Finset.le_sup (f := fun i => S.sup (f i)) hu
      simpa [f,v,cellWidth,red,blue] using at₁.trans at₂
    rcases cover y hy with left | right
    · apply le_trans _ (le_max_left _ _)
      apply le_trans _ (lower R B (by omega) (by omega))
      omega
    · apply le_trans _ (le_max_right _ _)
      apply le_trans _ (lower A Q (by omega) (by omega))
      omega
  · exact Nat.zero_le _

private lemma cell_width_eq {a b : List Nat} (ha : IsValidSeq a) (hb : IsValidSeq b)
    {A B : Nat → Nat} (ca : ∀ j, 1 ≤ j → countGe a j = A j)
    (cb : ∀ j, 1 ≤ j → countGe b j = B j) {d h : Nat} (hh : 1 ≤ h)
    {S : Finset Nat} (hS : ∀ x ∈ S, x ≤ d) :
    layerW (shiftFam a b d S 0) h = cellWidth A B d S h := by
  apply Nat.le_antisymm
  · by_cases positive : 1 ≤ layerW (shiftFam a b d S 0) h
    · obtain ⟨x,hx,u,v,hu,hv,hs,hr,hb',eq⟩ := layerW_shiftFam_achieved_UV ha hb hS hh positive
      rw [ca u hu] at hr eq
      rw [cb v hv] at hb' eq
      have uv : h + 1 - u = v := by omega
      have ui : u ∈ Icc 1 h := mem_Icc.mpr ⟨hu,by omega⟩
      let f := fun (i z : Nat) => if z < A i ∧ d-z < B (h+1-i) then A i + B (h+1-i)-d-1 else 0
      have bound : f u x ≤ cellWidth A B d S h := (le_sup (f := f u) hx).trans
        (le_sup (f := fun i => S.sup (f i)) ui)
      simpa only [f, uv, hr, hb', and_self, if_true, eq] using bound
    · omega
  · unfold cellWidth
    apply Finset.sup_le
    intro u hu
    apply Finset.sup_le
    intro x hx
    dsimp only
    split
    · rename_i hc
      obtain ⟨u1, uh⟩ := mem_Icc.mp hu
      have v1 : 1 ≤ h+1-u := by omega
      have bound := layerW_shiftFam_ge_of_UV (k := 0) ha hb hS hx hh u1 v1
        (show u+(h+1-u)=h+0+1 by omega)
        (show x < countGe a u by simpa only [ca u u1] using hc.1)
        (show d-x < countGe b (h+1-u) by simpa only [cb _ v1] using hc.2)
      simpa only [ca u u1, cb _ v1] using bound
    · exact Nat.zero_le _

private lemma target_from_counts {a b : List Nat} (ha : IsValidSeq a) (hb : IsValidSeq b)
    {A B : Nat → Nat} (ca : ∀ j, 1 ≤ j → countGe a j = A j) (cb : ∀ j, 1 ≤ j → countGe b j = B j)
    {d : Nat} {S : Finset Nat} (hS : ∀ x ∈ S, x ≤ d) {m n : Nat}
    (zeroA : ∀ u, m < u → A u = 0) (zeroB : ∀ v, n < v → B v = 0) :
    targetLFam (shiftFam a b d S 0) = ∑ h ∈ Icc 1 (m+n-1), cellWidth A B d S h := by
  let F := shiftFam a b d S 0
  have valid := isValidFam_shiftFam ha hb d S 0
  rw [targetLFam_eq_sum_layerW valid]
  change (∑ h ∈ Icc 1 (ellFam F 2), layerW F h) = _
  calc _ = ∑ h ∈ Icc 1 (m+n-1), layerW F h := by
         apply Finset.sum_congr_of_eq_on_inter
         · intro h hh ho
           have hp := (mem_Icc.mp hh).1
           have gt : m+n-1 < h := by by_contra! he; exact ho (mem_Icc.mpr ⟨hp,he⟩)
           by_contra! pos
           obtain ⟨x,_,u,v,hu,hv,e,h1,h2,_⟩ := layerW_shiftFam_achieved_UV ha hb hS hp (by omega : 1 ≤ layerW F h)
           rw [ca u hu] at h1
           rw [cb v hv] at h2
           have um : u ≤ m := by by_contra! g; rw [zeroA u g] at h1; omega
           have vn : v ≤ n := by by_contra! g; rw [zeroB v g] at h2; omega
           omega
         · intro h hh ho
           have hp := (mem_Icc.mp hh).1
           apply layerW_eq_zero_of_ellFam_lt valid
           by_contra! he; exact ho (mem_Icc.mpr ⟨hp,he⟩)
         · intro _ _ _; rfl
       _ = _ := sum_congr rfl (fun h hh => cell_width_eq ha hb ca cb (mem_Icc.mp hh).1 hS)

/-- Add the larger of the two monochromatic widths at each height to bound
every legal combined family, even when a monochromatic remainder is empty. -/
private theorem clipped_target_ceiling {a b r s : List Nat} (ha : IsValidSeq a) (hb : IsValidSeq b)
    {d e p q m n : Nat} {S T : Finset Nat} (pp : 1 ≤ p) (qq : 1 ≤ q)
    (hS : ∀ x ∈ S, x ≤ d) (hT : ∀ y ∈ T, y ≤ e) (cover : ∀ y ∈ T, p ≤ y ∨ q ≤ e-y)
    (za : ∀ j, m < j → countGe a j = 0) (zb : ∀ j, n < j → countGe b j = 0) :
    targetLFam (shiftFam (clippedSeq a r p) (clippedSeq b s q) (d+e) (finsetAdd S T) 0) ≤
      ∑ h ∈ Icc 1 (m+n-1), max (cellWidth (countGe r) (countGe b) d S h)
        (cellWidth (countGe a) (countGe s) d S h) := by
  obtain ⟨va,ca⟩ := clip_spec_pos (r := r) ha p (by omega)
  obtain ⟨vb,cb⟩ := clip_spec_pos (r := s) hb q (by omega)
  have bound (z) (hz : z ∈ finsetAdd S T) : z ≤ d+e := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_finsetAdd_iff.mp hz
    exact Nat.add_le_add (hS x hx) (hT y hy)
  rw [target_from_counts va vb ca cb bound (m := m) (n := n)
    (fun j hj => by simp [clippedCount,za j hj]) (fun j hj => by simp [clippedCount,zb j hj])]
  exact sum_le_sum (fun h _ => clipped_cell_le_max _ _ _ _ hS hT cover)

private theorem transfer_shift {N d e x y : Nat} {H : SimpleGraph (Fin N)} {S : Finset Nat}
    {n m a b : List Nat} (hn : IsValidSeq n) (hm : IsValidSeq m) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (arr : ArrowsFam H (shiftFam a b d S 0)) (hx : x ∈ S) (hx' : x ≤ d) (hy : y ≤ e)
    (ca : ∀ j, 1 ≤ j → countGe n j ≤ countGe a j + y)
    (cb : ∀ j, 1 ≤ j → countGe m j ≤ countGe b j + (e-y))
    {l r : List Nat} (hl : IsValidSeq l) (hr : IsValidSeq r)
    (el : l = n.drop (x+y)) (er : r = m.drop ((d+e)-(x+y))) :
    Arrows H (starForestL l) (starForestL r) := by
  have lc (j) (hj : 1 ≤ j) : countGe l j ≤ countGe (a.drop x) j := by
    rw [el, ns_countGe_drop_antitone hn.2.2, ns_countGe_drop_antitone ha.2.2]
    have := ca j hj; omega
  have rc (j) (hj : 1 ≤ j) : countGe r j ≤ countGe (b.drop (d-x)) j := by
    rw [er, ns_countGe_drop_antitone hm.2.2, ns_countGe_drop_antitone hb.2.2]
    have := cb j hj; omega
  have length_bound {i : Nat} {base slim : List Nat} (v : IsValidSeq slim) (w : IsValidSeq base)
      (hc : countGe slim 1 ≤ countGe (base.drop i) 1) : i < base.length := by
    rw [countGe_one_eq_length v, ns_countGe_drop_antitone w.2.2, countGe_one_eq_length w] at hc
    have := isValidSeq_length_pos v; omega
  have ra := isValidSeq_drop ha x (length_bound hl ha (lc 1 le_rfl))
  have rb := isValidSeq_drop hb (d-x) (length_bound hr hb (rc 1 le_rfl))
  have mem : (a.drop x,b.drop (d-x)) ∈ shiftFam a b d S 0 := mem_shiftFam_iff.mpr
    ⟨⟨ra.1,rb.1⟩, x,hx,0,le_rfl,(dropSeqIter_zero ra.2.1).symm,(dropSeqIter_zero rb.2.1).symm⟩
  exact weaker_pair ra rb hl hr lc rc (arr _ mem)

/-- Combine two *families* of residual certificates, retaining the existing shift
set `S` from the source and the components already extracted. -/
theorem clipped_shift_families {N d e p q : Nat} {H : SimpleGraph (Fin N)} {S T : Finset Nat}
    {a b r s : List Nat} (ha : IsValidSeq a) (hb : IsValidSeq b) (hr : r ≠ [] → IsValidSeq r) (hs : s ≠ [] → IsValidSeq s)
    (pp : 1 ≤ p) (qq : 1 ≤ q)
    (left : ArrowsFam H (shiftFam r b d S 0)) (right : ArrowsFam H (shiftFam a s d S 0))
    (hS : ∀ x ∈ S, x ≤ d) (hT : ∀ y ∈ T, y ≤ e) (cover : ∀ y ∈ T, p ≤ y ∨ q ≤ e-y) :
    ArrowsFam H (shiftFam (clippedSeq a r p) (clippedSeq b s q) (d+e) (finsetAdd S T) 0) := by
  obtain ⟨va, ca⟩ := clip_spec_pos (r := r) ha p (by omega)
  obtain ⟨vb, cb⟩ := clip_spec_pos (r := s) hb q (by omega)
  intro pair hp
  have valid := isValidFam_shiftFam va vb _ _ _ pair hp
  obtain ⟨_, z,hz,k,hk,el,er⟩ := mem_shiftFam_iff.mp hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_finsetAdd_iff.mp hz
  have k0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  simp only [Nat.sub_zero,dropSeqIter_zero (fun j hj => va.2.1 j (List.mem_of_mem_drop hj)),
    dropSeqIter_zero (fun j hj => vb.2.1 j (List.mem_of_mem_drop hj))] at el er
  have nonempty {src rest picked : List Nat} {budget off : Nat} (pos : IsValidSeq picked)
      (vbase : IsValidSeq (clippedSeq src rest budget)) (he : picked = (clippedSeq src rest budget).drop off)
      (cnt : countGe (clippedSeq src rest budget) 1 = clippedCount src rest budget 1) (fits : budget ≤ off) :
      rest ≠ [] := by
    intro empty
    have len := congrArg List.length he
    simp only [List.length_drop] at len
    rw [countGe_one_eq_length vbase] at cnt
    have capcount := cnt.le.trans (min_le_right (countGe src 1) (countGe rest 1 + budget))
    rw [empty] at capcount len
    simp only [countGe, List.filter_nil, List.length_nil, Nat.zero_add] at capcount
    have := isValidSeq_length_pos pos
    omega
  rcases cover y hy with h | h
  · have good := hr (nonempty valid.1 va el (ca 1 le_rfl) (by omega))
    apply transfer_shift va vb good hb left hx (hS x hx) (hT y hy) _ _ valid.1 valid.2 el er
    · intro j hj
      rw [ca j hj]; exact (min_le_right ..).trans (Nat.add_le_add_left h _)
    · intro j hj
      rw [cb j hj]; exact (min_le_left ..).trans (Nat.le_add_right ..)
  · have hh := hS x hx
    have hh' := hT y hy
    have good := hs (nonempty valid.2 vb er (cb 1 le_rfl) (by omega))
    apply transfer_shift va vb ha good right hx (hS x hx) (hT y hy) _ _ valid.1 valid.2 el er
    · intro j hj
      rw [ca j hj]; exact (min_le_left ..).trans (Nat.le_add_right ..)
    · intro j hj
      rw [cb j hj]; exact (min_le_right ..).trans (Nat.add_le_add_left h _)

/-- Combine both colors of the selected component with every shift already allowed
by the source and the other extracted components. -/
noncomputable def clippedExtraction {N : Nat} (G : SimpleGraph (Fin N)) (D : Nat)
    (n m : List Nat) (d : Nat) (S : Finset Nat) (Ks : List (Finset (Fin N))) (K X : Finset (Fin N))
    (p q e : Nat) (T : Finset Nat) : Finset (List Nat × List Nat) :=
  let w := K.card/2
  let b := bdryDef G D K
  let delta := ((Ks.erase K).map (fun C => C.card/2)).sum + X.card
  shiftFam (clippedSeq n (exactRemQK n w b 0) p) (clippedSeq m (exactRemQK m w b 0) q)
    ((d+delta)+e) (finsetAdd (finsetAdd S (achievableSet (Ks.erase K) X)) T) 0

/-- The lower bound for the combined family needs only an odd full-degree component
and the degree drop of the residual graph. Both extraction branches supply these. -/
theorem clipped_extraction_bound {N D d : Nat} {G : SimpleGraph (Fin N)} {n m : List Nat} {S : Finset Nat}
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d) (hD : 2 ≤ D)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D+1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (nd : Ks.Nodup) {K X : Finset (Fin N)} (member : K ∈ Ks)
    (oddComp : OddDegDComp G D K) (low : ∀ v, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D-1)
    {e p q : Nat} (pp : 1 ≤ p) (qq : 1 ≤ q) {T : Finset Nat} (cap : ∀ y ∈ T, y ≤ e) (cover : ∀ y ∈ T, p ≤ y ∨ q ≤ e-y) :
    targetLFam (clippedExtraction G D n m d S Ks K X p q e T) ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  let w := K.card/2
  let b := bdryDef G D K
  let r := exactRemQK n w b 0
  let s := exactRemQK m w b 0
  let a := clippedSeq n r p
  let a' := clippedSeq m s q
  let delta := ((Ks.erase K).map (fun C => C.card/2)).sum + X.card
  let U := finsetAdd S (achievableSet (Ks.erase K) X)
  let F := clippedExtraction G D n m d S Ks K X p q e T
  have validRest (l : List Nat) (hne : exactRemQK l w b 0 ≠ []) : IsValidSeq (exactRemQK l w b 0) :=
    ⟨hne,fun j hj => (mem_seqOfCounts_bounds _ _ hj).1,seqOfCounts_pairwise_ge ..⟩
  obtain ⟨va,ca⟩ := clip_spec_pos (r := r) hn p (by omega)
  obtain ⟨vb,cb⟩ := clip_spec_pos (r := s) hm q (by omega)
  have oddCard : K.card = 2*(K.card/2)+1 := by obtain ⟨j,hj⟩ := oddComp.hodd; omega
  have bd := sum_degree_delIntEdgesList_le_bdryDef member
    (show SmallBdryComp G D 0 K from ⟨oddComp,by rw [Nat.zero_mul]; omega⟩)
  have left := arrowsFam_exactRemQK_shiftFam_red hn hm hS hG Ks nd member X oddCard bd
  have right := arrowsFam_exactRemQK_shiftFam_blue hn hm hS hG Ks nd member X oddCard bd
  have subcap (z) (hz : z ∈ U) : z ≤ d+delta := by
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_finsetAdd_iff.mp hz
    exact Nat.add_le_add (hS x hx) (achievableSet_le_delta (nd.erase K) ht)
  have arr : ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) F :=
    clipped_shift_families hn hm (validRest n) (validRest m) pp qq left right subcap cap cover
  have bound (z) (hz : z ∈ finsetAdd U T) : z ≤ d+delta+e := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_finsetAdd_iff.mp hz
    exact Nat.add_le_add (subcap x hx) (cap y hy)
  change targetLFam F ≤ _
  apply ih le_rfl va vb bound arr
  apply targetLFam_lt_of_deg_lt_ell hD low (isValidFam_shiftFam hn hm _ _ _)
    (isValidFam_shiftFam va vb _ _ _) arr hell
  intro h hh
  by_cases pos : 1 ≤ layerW F h
  · obtain ⟨z,hz,u,v,hu,hv,uv,cr,cs,weq⟩ := layerW_shiftFam_achieved_UV va vb bound hh pos
    obtain ⟨z',hz',y,hy,rfl⟩ := mem_finsetAdd_iff.mp hz
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_finsetAdd_iff.mp hz'
    have ht' : t ≤ delta := achievableSet_le_delta (nd.erase K) ht
    have hy' := cap y hy
    have hx' := hS x hx
    have cn : countGe a u ≤ countGe n u := (ca u hu).le.trans (min_le_left ..)
    have cm : countGe a' v ≤ countGe m v := (cb v hv).le.trans (min_le_left ..)
    change _ < countGe a u at cr
    change _ < countGe a' v at cs
    have old := layerW_shiftFam_ge_of_UV (k := 0) hn hm hS hx hh hu hv uv
      (show x < countGe n u by omega) (show d-x < countGe m v by omega)
    change layerW F h = countGe a u + countGe a' v - (d+delta+e) - 1 at weq
    change layerW F h ≤ _
    rw [weq]
    refine le_trans ?_ old
    have leD : d ≤ d+delta+e := (Nat.le_add_right ..).trans (Nat.le_add_right _ e)
    exact Nat.sub_le_sub_right ((Nat.sub_le_sub_right (Nat.add_le_add cn cm) _).trans
      (Nat.sub_le_sub_left leD _)) 1
  · change layerW F h ≤ _; omega

#print axioms clipped_extraction_bound

/-- All legal offsets for the two certified monochromatic remainders. -/
def clipOffsets (p q e : Nat) : Finset Nat :=
  (range (e+1)).filter fun y => p ≤ y ∨ q ≤ e-y

private lemma clipOffsets_spec {p q e y : Nat} :
    y ∈ clipOffsets p q e ↔ y ≤ e ∧ (p ≤ y ∨ q ≤ e-y) := by
  simp [clipOffsets]

private lemma normalize_offsets (p q e : Nat) :
    ∃ f, (f=p ∨ f=q) ∧ ∀ y, y ≤ e → (p ≤ y ∨ q ≤ e-y) →
      ∃ z ∈ clipOffsets p q f, z ≤ y ∧ f-z ≤ e-y := by
  let f := if max p q ≤ e then max p q else if p ≤ e then p else q
  refine ⟨f, by dsimp [f]; split_ifs <;> omega, ?_⟩
  intro y hy h
  rcases h with red | blue
  · refine ⟨min y f, clipOffsets_spec.mpr ⟨min_le_right .., Or.inl ?_⟩, min_le_left .., ?_⟩ <;>
      dsimp [f] <;> split_ifs <;> omega
  · refine ⟨min y (f-q), clipOffsets_spec.mpr ⟨?_, Or.inr ?_⟩, min_le_left .., ?_⟩ <;>
      dsimp [f] <;> split_ifs <;> omega

private lemma target_mono_offsets {n m a b : List Nat} {d f : Nat} {S T : Finset Nat}
    (hn : IsValidSeq n) (hm : IsValidSeq m) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (red : ∀ j, 1 ≤ j → countGe n j ≤ countGe a j)
    (blue : ∀ j, 1 ≤ j → countGe m j ≤ countGe b j)
    (hS : ∀ x ∈ S, x ≤ d) (hT : ∀ y ∈ T, y ≤ f)
    (covers : ∀ x ∈ S, ∃ y ∈ T, y ≤ x ∧ f-y ≤ d-x) :
    targetLFam (shiftFam n m d S 0) ≤ targetLFam (shiftFam a b f T 0) := by
  rw [targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm _ _ _)]
  refine le_trans ?_ (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam ha hb f T 0) (ellFam (shiftFam n m d S 0) 2))
  apply sum_le_sum
  intro h hh
  have pos := (mem_Icc.mp hh).1
  by_cases wide : 1 ≤ layerW (shiftFam n m d S 0) h
  · obtain ⟨x,hx,u,v,hu,hv,eq,r,s,width⟩ := layerW_shiftFam_achieved_UV hn hm hS pos wide
    obtain ⟨y,hy,yr,yb⟩ := covers x hx
    have ru := red u hu
    have bv := blue v hv
    have w := layerW_shiftFam_ge_of_UV (k := 0) ha hb hT hy pos hu hv eq (by omega) (by omega)
    have := hS x hx
    have := hT y hy
    omega
  · omega

private lemma cap_counts {n : List Nat} (hn : IsValidSeq n) (w b p j : Nat) (hj : 1 ≤ j) :
    clippedCount n (exactRemQK n w b 0) p j =
    clippedCount n (exactRemQK n w b 0) (min p w) j := by
  have keep := exactRemQKCount_ge_drop n hn w b 0 (v := j)
  rw [ns_countGe_drop_antitone hn.2.2, ←countGe_exactRemQK n w b 0 hj] at keep
  unfold clippedCount
  omega

/-- For each component of half-size (w), at most (2w^2) choices suffice:
cap both thresholds at (w), choose one of them as the total shift, and use
all allowed offsets. This dominates every legal choice, for all layers together. -/
theorem clipped_extraction_normal_form {N D d : Nat} {G : SimpleGraph (Fin N)}
    {n m : List Nat} (hn : IsValidSeq n) (hm : IsValidSeq m) {S : Finset Nat} (hS : ∀ x ∈ S, x ≤ d)
    {Ks : List (Finset (Fin N))} (nd : Ks.Nodup) {K X : Finset (Fin N)} (hw : 1 ≤ K.card/2)
    {p q e : Nat} (pp : 1 ≤ p) (qq : 1 ≤ q) {T : Finset Nat}
    (cap : ∀ y ∈ T, y ≤ e) (cover : ∀ y ∈ T, p ≤ y ∨ q ≤ e-y) :
    let P := min p (K.card/2)
    let Q := min q (K.card/2)
    ∃ f, (f=P ∨ f=Q) ∧ targetLFam (clippedExtraction G D n m d S Ks K X p q e T) ≤
      targetLFam (clippedExtraction G D n m d S Ks K X P Q f (clipOffsets P Q f)) := by
  intro P Q
  let w := K.card/2
  let b := bdryDef G D K
  obtain ⟨f,choice,reduce⟩ := normalize_offsets P Q e
  refine ⟨f,choice,?_⟩
  have compare {a : List Nat} (ha : IsValidSeq a) {s : Nat} (hs : 1 ≤ s) :
      let A := exactRemQK a w b 0
      IsValidSeq (clippedSeq a A s) ∧ IsValidSeq (clippedSeq a A (min s w)) ∧
      ∀ j, 1 ≤ j → countGe (clippedSeq a A s) j ≤ countGe (clippedSeq a A (min s w)) j := by
    intro A
    obtain ⟨ok,h⟩ := clip_spec_pos (r:=A) ha s (by omega)
    obtain ⟨ok',h'⟩ := clip_spec_pos (r:=A) ha (min s w) (by dsimp [w]; omega)
    exact ⟨ok,ok',fun j hj => (h j hj).le.trans ((cap_counts ha w b s j hj).trans (h' j hj).symm).le⟩
  obtain ⟨vn,va,cr⟩ := compare hn pp
  obtain ⟨vm,vb,cb⟩ := compare hm qq
  let U := finsetAdd S (achievableSet (Ks.erase K) X)
  have base (a) (ha : a ∈ U) : a ≤ d + (((Ks.erase K).map (fun C => C.card/2)).sum + X.card) := by
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_finsetAdd_iff.mp ha
    exact Nat.add_le_add (hS x hx) (achievableSet_le_delta (nd.erase K) ht)
  have total {g : Nat} {V : Finset Nat} (bounds : ∀ y ∈ V, y ≤ g) (z) (hz : z ∈ finsetAdd U V) :
      z ≤ d + (((Ks.erase K).map (fun C => C.card/2)).sum + X.card) + g := by
    obtain ⟨a,ha,y,hy,rfl⟩ := mem_finsetAdd_iff.mp hz
    exact Nat.add_le_add (base a ha) (bounds y hy)
  apply target_mono_offsets vn vm va vb cr cb (total cap) (total (fun _ hy => (clipOffsets_spec.mp hy).1))
  intro z hz
  obtain ⟨a,ha,y,hy,rfl⟩ := mem_finsetAdd_iff.mp hz
  have legal : P ≤ y ∨ Q ≤ e-y := (cover y hy).imp ((min_le_left ..).trans ·) ((min_le_left ..).trans ·)
  obtain ⟨v,hv,leR,leB⟩ := reduce y (cap y hy) legal
  refine ⟨a+v,mem_finsetAdd_iff.mpr ⟨a,ha,v,hv,rfl⟩, Nat.add_le_add_left leR a,?_⟩
  have := base a ha
  have := cap y hy
  have := (clipOffsets_spec.mp hv).1
  omega

#print axioms clipped_extraction_normal_form

private def thresholds (f : Fin 6 → Nat) (j : Nat) : Nat :=
  if hj : j-1 < 6 then f ⟨j-1,hj⟩ else 0

private def forestSeq (f : Fin 6 → Nat) := seqOfCounts 6 (thresholds f)

private lemma table_zero (f : Fin 6 → Nat) (j : Nat) (hj : 6 < j) : thresholds f j = 0 :=
  dif_neg (by omega)

private lemma forest_table (f : Fin 6 → Nat) (anti : Antitone f) (pos : 1 ≤ f 0) :
    IsValidSeq (forestSeq f) ∧ ∀ j, 1 ≤ j → countGe (forestSeq f) j = thresholds f j := by
  have decreasing (i j : Nat) (_ : 1 ≤ i) (ij : i ≤ j) : thresholds f j ≤ thresholds f i := by
    by_cases hj : j-1 < 6
    · have hi : i-1 < 6 := by omega
      simp only [thresholds, dif_pos hi, dif_pos hj]
      apply anti; change i-1 ≤ j-1; omega
    · simp only [thresholds, dif_neg hj, Nat.zero_le]
  exact ⟨isValidSeq_seqOfCounts decreasing (table_zero f) pos, countGe_seqOfCounts decreasing (table_zero f)⟩

private def red : Fin 6 → Nat := fun i => [800,126,52,44,1,1][i.val]!
private def blue : Fin 6 → Nat := fun i => [322,286,136,118,106,1][i.val]!
private def redRest : Fin 6 → Nat := fun i => [694,55,2,2,0,0][i.val]!
private def blueRest : Fin 6 → Nat := fun i => [216,215,83,76,71,0][i.val]!

private def combined (f r : Fin 6 → Nat) (j : Nat) := min (thresholds f j) (thresholds r j + 53)

set_option maxRecDepth 4096 in
/-- On this instance the two certified monochromatic remainders together force at
least 5,485 residual edges using the same induction as the main proof. -/
private theorem degree_ten_example {N : Nat} {H : SimpleGraph (Fin N)} (ih : IH_shift_k0 6423)
    (left : Arrows H (starForestL (forestSeq redRest)) (starForestL (forestSeq blue)))
    (right : Arrows H (starForestL (forestSeq red)) (starForestL (forestSeq blueRest))) :
    5485 ≤ H.edgeSet.ncard := by
  obtain ⟨ha, ca⟩ := forest_table red (by decide) (by decide)
  obtain ⟨hb, cb⟩ := forest_table blue (by decide) (by decide)
  obtain ⟨hr, cr⟩ := forest_table redRest (by decide) (by decide)
  obtain ⟨hs, cs⟩ := forest_table blueRest (by decide) (by decide)
  obtain ⟨va, cca⟩ := clip_spec ha hr 53
  obtain ⟨vb, ccb⟩ := clip_spec hb hs 53
  let S : Finset Nat := {0,53}
  have hS (x) (hx : x ∈ S) : x ≤ 53 := by simp only [S, mem_insert, mem_singleton] at hx; omega
  have cover (x) (hx : x ∈ S) : 53 ≤ x ∨ 53 ≤ 53-x := by simp only [S, mem_insert, mem_singleton] at hx; omega
  have countsA (j) (hj : 1 ≤ j) := (cca j hj).trans (show clippedCount _ _ 53 j = combined red redRest j by rw [clippedCount,ca _ hj,cr _ hj]; rfl)
  have countsB (j) (hj : 1 ≤ j) := (ccb j hj).trans (show clippedCount _ _ 53 j = combined blue blueRest j by rw [clippedCount,cb _ hj,cs _ hj]; rfl)
  have zero (f r : Fin 6 → Nat) (j) (hj : 6 < j) : combined f r j = 0 := by rw [combined, table_zero _ _ hj, Nat.zero_min]
  have price := target_from_counts va vb countsA countsB hS (zero red redRest) (zero blue blueRest)
  have computed : (∑ h ∈ Icc 1 (6+6-1), cellWidth (combined red redRest) (combined blue blueRest) 53 S h) = 5485 := by
    change (∑ h ∈ Icc 1 11, cellWidth (combined red redRest) (combined blue blueRest) 53 {0,53} h) = 5485
    decide
  rw [computed] at price
  have lower := clipped_lower_bound ha hb hr hs left right hS cover ih (by rw [price]; decide)
  rwa [price] at lower

#print axioms degree_ten_example

private lemma validSeq_of_checks {a : List Nat}
    (checks : a ≠ [] ∧ a.all (fun j => decide (1 ≤ j)) ∧ a.Pairwise (· ≥ ·)) : IsValidSeq a :=
  ⟨checks.1,fun j hj => of_decide_eq_true (List.all_eq_true.mp checks.2.1 j hj),checks.2.2⟩

namespace TwoComponentExample

private def redStars := [8,8,7,3,3] ++ List.replicate 47 1
private def blueStars := [10,6,5,5,4,4,2,2,2,2,2] ++ List.replicate 41 1

private theorem redValid : IsValidSeq redStars := validSeq_of_checks (by decide)
private theorem blueValid : IsValidSeq blueStars := validSeq_of_checks (by decide)

private lemma above {a : List Nat} (ha : IsValidSeq a)
    {H : Nat} (head : a[0]'(isValidSeq_length_pos ha) = H) {j : Nat} (hj : H < j) :
    countGe a j = 0 := countGe_eq_zero_of_head_lt ha (head ▸ hj)

/-- For either component, every legal clip has residual target at most 71.
The original forest pair attaining height eleven has heads eight and four. -/
private theorem every_clip {w k p q e : Nat} {T : Finset Nat}
    (components : w=27 ∧ k=20 ∨ w=20 ∧ k=27) (pp : 1 ≤ p) (qq : 1 ≤ q)
    (hT : ∀ y ∈ T, y ≤ e) (cover : ∀ y ∈ T, p ≤ y ∨ q ≤ e-y) :
    let S := finsetAdd ({0,5} : Finset Nat) {0,k}
    let r := exactRemQK redStars w 2 0
    let s := exactRemQK blueStars w 2 0
    targetLFam (shiftFam (clippedSeq redStars r p) (clippedSeq blueStars s q)
      (5+k+e) (finsetAdd S T) 0) ≤ 71 := by
  intro S r s
  have bound (x) (hx : x ∈ S) : x ≤ 5+k := by
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hx
    simp only [mem_insert,mem_singleton] at hi hj
    omega
  apply (clipped_target_ceiling (r:=r) (s:=s) redValid blueValid pp qq bound hT cover
    (fun _ => above redValid (H:=8) rfl) (fun _ => above blueValid (H:=10) rfl)).trans
  rcases components with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +revert

/-- The source target is 551. Removing both components pays 478. Removing
only the half-size 27 component pays 274 and leaves an ordinary target of 279. -/
private theorem costs :
    targetLFam (shiftFam redStars blueStars 5 {0,5} 0) = 551 ∧
    10*27+(10-2)/2 + (10*20+(10-2)/2) = 478 ∧
    targetLFam (shiftFam redStars blueStars 32 {0,5,27,32} 0) = 279 := by
  have table {d : Nat} {S : Finset Nat} (cap : ∀ x ∈ S, x ≤ d) :=
    target_from_counts redValid blueValid (fun _ _ => rfl) (fun _ _ => rfl) cap
      (m:=8) (n:=10) (fun _ => above redValid (H:=8) rfl) (fun _ => above blueValid (H:=10) rfl)
  rw [table (fun x hx => by simp only [mem_insert,mem_singleton] at hx; omega),
    table (fun x hx => by simp only [mem_insert,mem_singleton] at hx; omega)]
  decide

#print axioms every_clip
#print axioms costs

end TwoComponentExample

namespace PaidExample

set_option maxRecDepth 16384

private def reds := List.replicate 22 9 ++ List.replicate 2 4 ++
  List.replicate 14 2 ++ List.replicate 204 1
private def blues := [8] ++ List.replicate 21 5 ++ List.replicate 107 2 ++ List.replicate 113 1
private def blueClip := [8] ++ List.replicate 55 2 ++ List.replicate 77 1

private theorem validR : IsValidSeq reds := validSeq_of_checks (by decide)
private theorem validB : IsValidSeq blues := validSeq_of_checks (by decide)
private theorem validC : IsValidSeq blueClip := validSeq_of_checks (by decide)

/-- At degree ten, two components of half-size 110 and defect two remove 2208
edges. The two equal singleton cuts and the full ordinary cut miss. A legal
blue remainder supplies the missing edges. All four numbers are family targets. -/
private theorem paid :
    targetLFam (shiftFam reds blues 22 {0,22} 0) = 2630 ∧
    targetLFam (shiftFam reds blues 132 {0,22,110,132} 0) = 1510 ∧
    targetLFam (shiftFam reds blues 242 {0,22,110,132,220,242} 0) = 415 ∧
    targetLFam (shiftFam (clippedSeq reds (exactRemQK reds 110 2 0) 110)
      (clippedSeq blues (exactRemQK blues 110 2 0) 1) 133 {0,22,110,132} 0) = 451 := by
  have red_eq : clippedSeq reds (exactRemQK reds 110 2 0) 110 = reds := by decide
  have blue_eq : clippedSeq blues (exactRemQK blues 110 2 0) 1 = blueClip := by decide
  rw [red_eq,blue_eq]
  have table {b : List Nat} (hb : IsValidSeq b) (head : b[0]'(isValidSeq_length_pos hb) = 8)
      {d : Nat} {S : Finset Nat} (cap : ∀ x ∈ S, x ≤ d) :=
    target_from_counts validR hb (fun _ _ => rfl) (fun _ _ => rfl) cap (m:=9) (n:=8)
      (fun _ hj => countGe_eq_zero_of_head_lt validR hj)
      (fun _ hj => countGe_eq_zero_of_head_lt hb (head ▸ hj))
  rw [table validB rfl (d:=22) (fun x hx => by simp only [mem_insert,mem_singleton] at hx; omega),
      table validB rfl (d:=132) (fun x hx => by simp only [mem_insert,mem_singleton] at hx; omega),
      table validB rfl (d:=242) (fun x hx => by simp only [mem_insert,mem_singleton] at hx; omega),
      table validC rfl (d:=133) (fun x hx => by simp only [mem_insert,mem_singleton] at hx; omega)]
  decide

#print axioms paid

end PaidExample

end GapClosure
