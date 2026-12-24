/-
Step 8 of the lemma on the projected walk: the tilted chain has a stationary law, this law has no
drift, and the variance of the martingale increment in a unit direction is `1/d` up to `O(1/d²)`.

The stationary law comes from the contraction of `h` steps. Being unique, it is invariant under the
signed permutations of the axes. Invariance kills the drift and reduces the correlations of the
steps to the probability that two vertices of a state use the same axis, which is `O(1/d)`.
-/
import HighDimSeeded.Cuts.Oriented
import HighDimSeeded.Proofs.Moment
import HighDimSeeded.Proofs.VStep
import HighDimSeeded.Proofs.Shared.Stationary

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal Matrix

namespace ArwHighDim.Seeded

namespace TiltVar

open Stationary

/-! ## Signed permutations of the axes -/

section Sym

variable {d h : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)

private def dmap : Fin d × Bool ≃ Fin d × Bool where
  toFun p := (σ p.1, xor p.2 (ε p.1))
  invFun p := (σ.symm p.1, xor p.2 (ε (σ.symm p.1)))
  left_inv p := by simp
  right_inv p := by simp

private def smap (x : Site d) : Site d := fun b =>
  if ε (σ.symm b) then -x (σ.symm b) else x (σ.symm b)

private lemma smap_zero : smap σ ε (0 : Site d) = 0 := by
  funext b; simp [smap]

private lemma smap_add (x y : Site d) : smap σ ε (x + y) = smap σ ε x + smap σ ε y := by
  funext b
  simp only [smap, Pi.add_apply]
  split
  · exact neg_add _ _
  · rfl

private lemma smap_inj : Function.Injective (smap σ ε) := by
  intro x y hxy
  funext a
  have := congrFun hxy (σ a)
  simp only [smap, Equiv.symm_apply_apply] at this
  split at this
  · exact neg_inj.1 this
  · exact this

private lemma smap_nbr (p : Fin d × Bool) :
    smap σ ε (nbr (0 : Site d) p) = nbr (0 : Site d) (dmap σ ε p) := by
  funext b
  by_cases hb : b = σ p.1
  · subst hb
    simp only [smap, nbr, dmap, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Function.update_self,
      Pi.zero_apply, zero_add]
    have key : ∀ a b : Bool, (if a = true then -(if b = true then (1 : ℤ) else -1)
        else if b = true then 1 else -1) = if (b ^^ a) = true then 1 else -1 := by decide
    exact key _ _
  · have h1 : σ.symm b ≠ p.1 := fun e => hb (by rw [← e, Equiv.apply_symm_apply])
    simp only [smap, nbr, dmap, Equiv.coe_fn_mk, Function.update_of_ne h1,
      Function.update_of_ne hb, Pi.zero_apply, neg_zero, ite_self]

private def nmap : ONode d → ONode d := Prod.map (dmap σ ε) id

private def fmap (F : OForest d) : OForest d := fun k => (F k).map (nmap σ ε)

private lemma opos_fmap (F : OForest d) (k : ℕ) : opos (fmap σ ε F) k = smap σ ε (opos F k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp only [opos, smap_zero]
    | succ k =>
      rw [opos, opos, ih (parent (k + 1)) (by unfold parent; omega), smap_add]
      congr 1
      unfold fmap
      cases F (k + 1) with
      | none => simp [smap_zero]
      | some n => simp [nmap, smap_nbr]

private def oldOf (F : OForest d) (P : Finset ℕ) (b : Bool) : Bool :=
  if hp : P.Nonempty then (F (P.max' hp)).elim false (fun n => n.2.2.1) else b

open scoped Classical in
private noncomputable def prior (F : OForest d) (x : Site d) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun j => (F j).isSome = true ∧ opos F j = x

private noncomputable def node (F : OForest d) (P : Finset ℕ) (c : (Fin d × Bool) × Bool × Bool) :
    ONode d :=
  (c.1, oldOf F P c.2.2, c.2.1, !decide P.Nonempty, !(c.2.1 && !oldOf F P c.2.2),
    oldOf F P c.2.2 && !c.2.1)

private lemma oAdd_eq (F : OForest d) (k : ℕ) (c : (Fin d × Bool) × Bool × Bool) :
    oAdd F k c = Function.update F k
      (some (node F (prior F (opos F (parent k) + nbr (0 : Site d) c.1) k) c)) := by
  unfold oAdd node oldOf prior
  congr!

private lemma oAdd_fmap (F : OForest d) (k : ℕ) (c : (Fin d × Bool) × Bool × Bool) :
    oAdd (fmap σ ε F) k (dmap σ ε c.1, c.2) = fmap σ ε (oAdd F k c) := by
  have hx : opos (fmap σ ε F) (parent k) + nbr (0 : Site d) (dmap σ ε c.1)
      = smap σ ε (opos F (parent k) + nbr (0 : Site d) c.1) := by
    rw [opos_fmap, smap_add, smap_nbr]
  have hP : ∀ x, prior (fmap σ ε F) (smap σ ε x) k = prior F x k := by
    intro x
    unfold prior
    refine Finset.filter_congr fun j _ => ?_
    rw [opos_fmap, (smap_inj σ ε).eq_iff]
    simp [fmap]
  have hold : ∀ P b, oldOf (fmap σ ε F) P b = oldOf F P b := by
    intro P b
    unfold oldOf
    split
    · unfold fmap
      cases F _ <;> rfl
    · rfl
  rw [oAdd_eq, oAdd_eq]
  dsimp only
  rw [hx, hP]
  funext i
  by_cases hi : i = k
  · subst hi
    simp only [Function.update_self, fmap, Option.map_some, node, hold, nmap, Prod.map, id]
  · simp only [Function.update_of_ne hi, fmap]

private lemma oPending_fmap (F : OForest d) (k : ℕ) :
    oPending (fmap σ ε F) k = oPending F k := by
  unfold oPending fmap
  cases F (parent k) <;> rfl

private lemma gExplore_fmap (lam r : ℝ) (Φ : OForest d → ℝ) :
    ∀ ks F, gExplore oAdd lam r Φ ks (fmap σ ε F)
      = gExplore oAdd lam r (fun G => Φ (fmap σ ε G)) ks F := by
  intro ks
  induction ks with
  | nil => intro F; rfl
  | cons k ks ih =>
    intro F
    simp only [gExplore, oPending_fmap]
    split
    · rw [← Equiv.sum_comp (Equiv.prodCongr (dmap σ ε) (Equiv.refl (Bool × Bool)))]
      refine Finset.sum_congr rfl fun c _ => ?_
      have e : Equiv.prodCongr (dmap σ ε) (Equiv.refl (Bool × Bool)) c
          = (dmap σ ε c.1, c.2) := rfl
      rw [e, oAdd_fmap, ih]
      rfl
    · exact ih F

private def sEquiv : OState d h ≃ OState d h :=
  Equiv.piCongrRight fun _ => (Equiv.prodCongr (dmap σ ε) (Equiv.refl _)).optionCongr

private lemma sEquiv_apply (t : OState d h) (j : Fin (2 ^ h - 1)) :
    sEquiv σ ε t j = (t j).map (nmap σ ε) := rfl

private lemma oForest_sEquiv (t : OState d h) :
    oForest (sEquiv σ ε t) = fmap σ ε (oForest t) := by
  funext k
  by_cases hk : k < 2 ^ h - 1 <;> simp [oForest, fmap, hk, sEquiv_apply]

private lemma oMat_sEquiv (lam r : ℝ) (t t' : OState d h) :
    oMat d h lam r (sEquiv σ ε t) (sEquiv σ ε t') = oMat d h lam r t t' := by
  classical
  unfold oMat
  rw [oExplore_eq_gExplore, oExplore_eq_gExplore, oForest_sEquiv, gExplore_fmap]
  congr 1
  funext F
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : (fun j : Fin (2 ^ h - 1) => fmap σ ε F (subIx w.val j.val))
      = sEquiv σ ε (fun j => F (subIx w.val j.val)) := rfl
  have e1 : (fmap σ ε F (w.val + 1)).isSome = (F (w.val + 1)).isSome := by simp [fmap]
  simp only [e, e1, (sEquiv σ ε).injective.eq_iff]
  split_ifs <;> rfl

/-! ### The class does not see the symmetry -/

private def csame (F : OForest d) (a : Fin d) (j : ℕ) : Finset ℕ :=
  (Finset.range (j + 1)).filter fun i =>
    i ≠ 0 ∧ (F i).elim false (fun m => decide (m.1.1 = a)) = true

private def ci0 (F : OForest d) (a : Fin d) (j : ℕ) : ℕ :=
  if hs : (csame F a j).Nonempty then (csame F a j).min' hs else j

private def cused (F : OForest d) (i0 : ℕ) : Finset (Fin d) :=
  ((Finset.range i0).filter fun i => i ≠ 0).biUnion fun i => (F i).elim ∅ (fun m => {m.1.1})

private def cnode (F : OForest d) (j : ℕ) (n : ONode d) : (Fin (2 ^ (h + 1)) × Bool) ×
    Bool × Bool × Bool × Bool × Bool :=
  if j = 0 then ((0, true), n.2)
  else ((Fin.ofNat (2 ^ (h + 1)) (cused F (ci0 F n.1.1 j)).card,
    decide ((F (ci0 F n.1.1 j)).elim true (fun m => m.1.2) = n.1.2)), n.2)

private lemma oCanon_eq (t : OState d h) (j : Fin (2 ^ h - 1)) :
    oCanon t j = (t j).map (cnode (h := h) (oForest t) j.val) := rfl

private lemma cnode_fmap (F : OForest d) (j : ℕ) (n : ONode d) (hj : F j = some n) :
    cnode (h := h) (fmap σ ε F) j (nmap σ ε n) = cnode (h := h) F j n := by
  unfold cnode
  by_cases h0 : j = 0
  · simp [h0, nmap]
  rw [ite_eq_right h0, ite_eq_right h0]
  have hn1 : (nmap σ ε n).1.1 = σ n.1.1 := rfl
  have hsame : csame (fmap σ ε F) (σ n.1.1) j = csame F n.1.1 j := by
    unfold csame
    refine Finset.filter_congr fun i _ => ?_
    unfold fmap
    cases F i with
    | none => simp
    | some m => simp [nmap, dmap, σ.injective.eq_iff]
  have hi0 : ci0 (fmap σ ε F) (σ n.1.1) j = ci0 F n.1.1 j := by
    unfold ci0
    simp only [hsame]
  have hne : (csame F n.1.1 j).Nonempty := ⟨j, by simp [csame, h0, hj]⟩
  have hmem : ci0 F n.1.1 j ∈ csame F n.1.1 j := by
    unfold ci0
    rw [dite_eq_left hne]
    exact Finset.min'_mem _ _
  obtain ⟨m, hm, hma⟩ : ∃ m, F (ci0 F n.1.1 j) = some m ∧ m.1.1 = n.1.1 := by
    have h2 := (Finset.mem_filter.1 hmem).2.2
    cases hF : F (ci0 F n.1.1 j) with
    | none => rw [hF] at h2; simp at h2
    | some m => rw [hF] at h2; exact ⟨m, rfl, by simpa using h2⟩
  have hused : cused (fmap σ ε F) (ci0 F n.1.1 j) = (cused F (ci0 F n.1.1 j)).image σ := by
    unfold cused
    rw [Finset.biUnion_image]
    refine Finset.biUnion_congr rfl fun i _ => ?_
    unfold fmap
    cases F i with
    | none => simp
    | some m => simp [nmap, dmap]
  rw [hn1, hi0, hused, Finset.card_image_of_injective _ σ.injective]
  have hsign : decide ((fmap σ ε F (ci0 F n.1.1 j)).elim true (fun m => m.1.2)
        = (nmap σ ε n).1.2)
      = decide ((F (ci0 F n.1.1 j)).elim true (fun m => m.1.2) = n.1.2) := by
    refine decide_eq_decide.2 ?_
    simp only [fmap, hm, Option.map_some, Option.elim_some, nmap, Prod.map, dmap,
      Equiv.coe_fn_mk, hma]
    cases m.1.2 <;> cases n.1.2 <;> cases ε n.1.1 <;> simp
  rw [hsign]
  rfl

private lemma oCanon_sEquiv (t : OState d h) : oCanon (sEquiv σ ε t) = oCanon t := by
  funext j
  rw [oCanon_eq, oCanon_eq, oForest_sEquiv, sEquiv_apply]
  cases ht : t j with
  | none => rfl
  | some n =>
    have hj : oForest t j.val = some n := by simp [oForest, j.isLt, ht]
    simp only [Option.map_some, cnode_fmap σ ε (oForest t) j.val n hj]

private lemma oV_sEquiv (V : State h → ℝ) (t : OState d h) : oV V (sEquiv σ ε t) = oV V t := by
  classical
  have e : ∀ u : OState d h, oV V u
      = (fun c : RawState h => if hc : IsState c then V ⟨c, hc⟩ else 0) (oCanon u) := fun _ => rfl
  rw [e, e, oCanon_sEquiv]

private def tsEquiv (V : State h → ℝ) : TS (d := d) V ≃ TS (d := d) V :=
  (sEquiv σ ε).subtypeEquiv fun t => by rw [oV_sEquiv]

private lemma tiltMat_tsEquiv (lam r γ : ℝ) (V : State h → ℝ) (s t : TS (d := d) V) :
    tiltMat d h lam r γ V (tsEquiv σ ε V s) (tsEquiv σ ε V t) = tiltMat d h lam r γ V s t := by
  have e : ∀ u : TS (d := d) V, (tsEquiv σ ε V u).1 = sEquiv σ ε u.1 := fun _ => rfl
  unfold tiltMat
  rw [e, e, oMat_sEquiv, oV_sEquiv, oV_sEquiv]

/-! ### The root step along one axis -/

private def chi (a : Fin d) (F : OForest d) : ℝ :=
  (F 0).elim 0 fun n => if n.1.1 = a then (if n.1.2 then 1 else -1) else 0

private lemma chi_fmap (a : Fin d) (F : OForest d) :
    chi (σ a) (fmap σ ε F) = (if ε a then -1 else 1) * chi a F := by
  unfold chi fmap
  cases F 0 with
  | none => simp
  | some n =>
    simp only [Option.map_some, Option.elim_some, nmap, Prod.map, dmap, Equiv.coe_fn_mk,
      σ.injective.eq_iff]
    by_cases hn : n.1.1 = a
    · subst hn
      cases n.1.2 <;> cases ε n.1.1 <;> simp
    · simp [hn]

end Sym

/-! ## Two vertices on the same axis -/

section Coll

variable {d h : ℕ} {lam r : ℝ}

open scoped Classical in
private noncomputable def coll (i j : ℕ) (F : OForest d) : ℝ :=
  if ∃ n m, F i = some n ∧ F j = some m ∧ n.1.1 = m.1.1 then 1 else 0

private lemma coll_nonneg (i j : ℕ) (F : OForest d) : 0 ≤ coll i j F := by
  unfold coll; split <;> norm_num

/-- A bound at all forests which agree outside the explored vertices bounds the exploration. -/
private lemma gExplore_le (hlam : 0 < lam) (hd : 1 ≤ d) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (Φ : OForest d → ℝ) (c : ℝ) : ∀ (ks : List ℕ) (F : OForest d),
    (∀ G : OForest d, (∀ i ∉ ks, G i = F i) → Φ G ≤ c) → gExplore oAdd lam r Φ ks F ≤ c := by
  intro ks
  induction ks with
  | nil => intro F hF; exact hF F fun _ _ => rfl
  | cons k ks ih =>
    intro F hF
    simp only [gExplore]
    split
    · calc _ ≤ ∑ x : (Fin d × Bool) × Bool × Bool, oWeight d lam r x * c := by
            refine Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (ih _ fun G hG => hF G fun i hi => ?_)
                (oWeight_nonneg hlam hr x)
            rw [List.mem_cons, not_or] at hi
            rw [hG i hi.2, oAdd_eq, Function.update_of_ne hi.1]
        _ = c := by rw [← Finset.sum_mul, oWeight_sum hd, one_mul]
    · refine ih F fun G hG => hF G fun i hi => ?_
      rw [List.mem_cons, not_or] at hi
      exact hG i hi.2

private lemma weight_axis (hd : 1 ≤ d) (a : Fin d) :
    ∑ c : (Fin d × Bool) × Bool × Bool, oWeight d lam r c * (if a = c.1.1 then 1 else 0)
      = 1 / d := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have h1 : ∀ x : Fin d × Bool,
      ∑ y : Bool × Bool, oWeight d lam r (x, y) * (if a = x.1 then 1 else 0)
        = (1 / (2 * d)) * (if a = x.1 then 1 else 0) := by
    intro x
    simp only [oWeight, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_false,
      ite_true]
    ring
  rw [Fintype.sum_prod_type]
  simp only [h1]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  ring

/-- A newly explored vertex takes the axis of an earlier one with probability at most `1/d`. -/
private lemma gExplore_coll (hlam : 0 < lam) (hd : 1 ≤ d) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (j k : ℕ) (hjk : j < k) : ∀ (ks : List ℕ) (F : OForest d), ks.Pairwise (· < ·) → k ∈ ks →
    F k = none → gExplore oAdd lam r (coll j k) ks F ≤ 1 / d := by
  intro ks
  induction ks with
  | nil => intro F _ hk; simp at hk
  | cons m ks ih =>
    intro F hp hk hF
    rw [List.pairwise_cons] at hp
    have hd0 : (0 : ℝ) ≤ 1 / d := by positivity
    by_cases hmk : m = k
    · subst hmk
      simp only [gExplore]
      split
      · cases hj : F j with
        | none =>
          refine le_trans (Finset.sum_nonpos fun c _ => ?_) hd0
          refine mul_nonpos_of_nonneg_of_nonpos (oWeight_nonneg hlam hr c)
            (gExplore_le hlam hd hr _ 0 _ _ fun G hG => ?_)
          have hjm : j ∉ ks := fun e => by have := hp.1 j e; omega
          unfold coll
          rw [ite_eq_right]
          rintro ⟨n, m', hn, -, -⟩
          rw [hG j hjm, oAdd_eq, Function.update_of_ne (by omega), hj] at hn
          exact Option.some_ne_none n hn.symm
        | some n =>
          rw [← weight_axis (lam := lam) (r := r) hd n.1.1]
          refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
            (gExplore_le hlam hd hr _ _ _ _ fun G hG => ?_) (oWeight_nonneg hlam hr c)
          have hjm : j ∉ ks := fun e => by have := hp.1 j e; omega
          have hmm : m ∉ ks := fun e => by have := hp.1 m e; omega
          have e1 : G j = some n := by
            rw [hG j hjm, oAdd_eq, Function.update_of_ne (by omega), hj]
          have e2 : G m = some (node F (prior F (opos F (parent m) + nbr (0 : Site d) c.1) m) c) :=
            by rw [hG m hmm, oAdd_eq, Function.update_self]
          unfold coll
          split
          · rename_i hc
            obtain ⟨n', m', hn, hm', heq⟩ := hc
            rw [e1, Option.some.injEq] at hn
            rw [e2, Option.some.injEq] at hm'
            have : n.1.1 = c.1.1 := by rw [hn, heq, ← hm']; rfl
            rw [ite_eq_left this]
          · split <;> norm_num
      · refine le_trans (gExplore_le hlam hd hr _ 0 _ _ fun G hG => ?_) hd0
        have hmm : m ∉ ks := fun e => by have := hp.1 m e; omega
        unfold coll
        rw [ite_eq_right]
        rintro ⟨n, m', -, hm', -⟩
        rw [hG m hmm, hF] at hm'
        exact Option.some_ne_none m' hm'.symm
    · have hk' : k ∈ ks := (List.mem_cons.1 hk).resolve_left (Ne.symm hmk)
      simp only [gExplore]
      split
      · calc _ ≤ ∑ x : (Fin d × Bool) × Bool × Bool, oWeight d lam r x * (1 / d) := by
              refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                (ih _ hp.2 hk' ?_) (oWeight_nonneg hlam hr x)
              rw [oAdd_eq, Function.update_of_ne (Ne.symm hmk), hF]
          _ = 1 / d := by rw [← Finset.sum_mul, oWeight_sum hd, one_mul]
      · exact ih F hp.2 hk' hF

private lemma subIx_lt (w i j : ℕ) (hij : i < j) : subIx w i < subIx w j := by
  unfold subIx
  exact Nat.add_lt_add_of_lt_of_le hij
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Index.gen_mono hij.le)))

/-- One generation: the two vertices come from the state, or the later one is new. -/
private lemma oMat_coll (hlam : 0 < lam) (hd : 1 ≤ d) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (s : OState d h) (i j : ℕ) (hij : i < j) (hj : j < 2 ^ h - 1) :
    (oMat d h lam r).mulVec (fun t => coll i j (oForest t)) s
      ≤ ∑ w : Fin 2, (if gen j + 1 < h then coll (subIx w.val i) (subIx w.val j) (oForest s)
          else 1 / d) := by
  rw [oMat_mulVec]
  have hkids : ∀ G : OForest d, oKids (fun t : OState d h => coll i j (oForest t)) G
      ≤ ∑ w : Fin 2, coll (subIx w.val i) (subIx w.val j) G * 1 := by
    intro G
    unfold oKids
    refine Finset.sum_le_sum fun w _ => ?_
    rw [mul_one]
    split
    · have hi : i < 2 ^ h - 1 := hij.trans hj
      have e : coll i j (oForest (fun k : Fin (2 ^ h - 1) => G (subIx w.val k.val)))
          = coll (subIx w.val i) (subIx w.val j) G := by
        have out : ∀ x, x < 2 ^ h - 1 →
            oForest (fun k : Fin (2 ^ h - 1) => G (subIx w.val k.val)) x = G (subIx w.val x) :=
          fun x hx => by simp [oForest, hx]
        unfold coll
        rw [out i hi, out j hj]
      exact e.le
    · exact coll_nonneg _ _ _
  refine (gExplore_mono hlam hr hkids _ _).trans ?_
  rw [gExplore_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [mul_one]
  have hgj : gen (subIx w.val j) = gen j + 1 := VStep.gen_subIx _ _ w.isLt
  split
  · rename_i hlt
    refine gExplore_le hlam hd hr _ _ _ _ fun G hG => ?_
    have hsj : subIx w.val j < 2 ^ h - 1 := by rw [VStep.gen_lt_iff, hgj]; exact hlt
    have hsi : subIx w.val i < 2 ^ h - 1 := (subIx_lt _ _ _ hij).trans hsj
    have out : ∀ x, x < 2 ^ h - 1 → G x = oForest s x := fun x hx => hG x fun e => by
      rw [List.mem_range'_1] at e
      omega
    have e : coll (subIx w.val i) (subIx w.val j) G
        = coll (subIx w.val i) (subIx w.val j) (oForest s) := by
      unfold coll
      rw [out _ hsi, out _ hsj]
    exact e.le
  · rename_i hge
    have hgj' : gen j < h := (VStep.gen_lt_iff _ _).1 hj
    have h1 : ¬ subIx w.val j < 2 ^ h - 1 := by rw [VStep.gen_lt_iff, hgj]; omega
    have h2 : subIx w.val j < 2 ^ (h + 1) - 1 := by
      rw [VStep.gen_lt_iff, hgj]; omega
    have h3 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
    have h4 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    refine gExplore_coll hlam hd hr _ _ (subIx_lt _ _ _ hij) _ _ (List.pairwise_lt_range' ..)
      ?_ ?_
    · rw [List.mem_range'_1]
      omega
    · unfold oForest
      rw [dite_eq_right h1]

/-- Under a stationary law two vertices of a state use the same axis with probability
`O(1/d)`. -/
private lemma stationary_coll (hlam : 0 < lam) (hd : 1 ≤ d) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (V : State h → ℝ) (T : Matrix (TS (d := d) V) (TS (d := d) V) ℝ)
    (K : ℝ) (hK : 1 ≤ K) (hTK : ∀ s t, T s t ≤ K * oMat d h lam r s.1 t.1)
    (ϖ : TS (d := d) V → ℝ) (h0 : ∀ s, 0 ≤ ϖ s) (h1 : ∑ s, ϖ s = 1)
    (hst : ∀ t, ∑ s, ϖ s * T s t = ϖ t) (i j : ℕ) (hij : i < j) (hj : j < 2 ^ h - 1) :
    ∑ s, ϖ s * coll i j (oForest s.1) ≤ (2 * K) ^ h / d := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have step : ∀ i j, i < j → j < 2 ^ h - 1 → ∑ s, ϖ s * coll i j (oForest s.1)
      ≤ K * ∑ w : Fin 2, ∑ s : TS (d := d) V, ϖ s *
        (if gen j + 1 < h then coll (subIx w.val i) (subIx w.val j) (oForest s.1)
          else 1 / d) := by
    intro i j hij hj
    have e := Moment.stationary_pow ϖ hst (fun t => coll i j (oForest t.1)) 1
    rw [pow_one] at e
    rw [← e, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.mul_sum, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (h0 s)
    have h2 : ∑ t : TS (d := d) V, oMat d h lam r s.1 t.1 * coll i j (oForest t.1)
        ≤ (oMat d h lam r).mulVec (fun t => coll i j (oForest t)) s.1 := by
      classical
      rw [← Finset.sum_subtype (Finset.univ.filter fun u : OState d h => 0 < oV V u)
        (p := fun u => 0 < oV V u) (by simp) (fun u => oMat d h lam r s.1 u * coll i j (oForest u))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ =>
        mul_nonneg (oMat_nonneg hlam hd hr _ _) (coll_nonneg _ _ _)
    rw [Moment.mulVec_eq]
    calc ∑ t, T s t * coll i j (oForest t.1)
        ≤ ∑ t : TS (d := d) V, K * (oMat d h lam r s.1 t.1 * coll i j (oForest t.1)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hTK s t) (coll_nonneg _ _ _)
      _ ≤ K * _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (h2.trans (oMat_coll hlam hd hr s.1 i j hij hj)) hK0
  have key : ∀ m i j, i < j → j < 2 ^ h - 1 → gen j + m + 1 = h →
      ∑ s, ϖ s * coll i j (oForest s.1) ≤ (2 * K) ^ (m + 1) / d := by
    intro m
    induction m with
    | zero =>
      intro i j hij hj hm
      refine (step i j hij hj).trans (le_of_eq ?_)
      simp only [ite_eq_right (show ¬ gen j + 1 < h by omega), ← Finset.sum_mul, h1, one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    | succ m ih =>
      intro i j hij hj hm
      refine (step i j hij hj).trans ?_
      simp only [ite_eq_left (show gen j + 1 < h by omega)]
      have h2 : ∀ w : Fin 2, ∑ s : TS (d := d) V, ϖ s *
          coll (subIx w.val i) (subIx w.val j) (oForest s.1) ≤ (2 * K) ^ (m + 1) / d := by
        intro w
        have hg : gen (subIx w.val j) = gen j + 1 := VStep.gen_subIx _ _ w.isLt
        refine ih _ _ (subIx_lt _ _ _ hij) ?_ (by omega)
        rw [VStep.gen_lt_iff, hg]
        omega
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => h2 w) hK0).trans
        (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        pow_succ (2 * K) (m + 1)]
      push_cast
      ring
  have hgj : gen j < h := (VStep.gen_lt_iff _ _).1 hj
  refine (key (h - 1 - gen j) i j hij hj (by omega)).trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega))
    (Nat.cast_nonneg d)

/-- A child state is read from the state below one child of the root. -/
private lemma oMat_support (hlam : 0 < lam) (hd : 1 ≤ d) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (s u : OState d h) (hne : oMat d h lam r s u ≠ 0) :
    ∃ w : Fin 2, ∀ k, k < 2 ^ h - 1 → subIx w.val k < 2 ^ h - 1 →
      oForest u k = oForest s (subIx w.val k) := by
  classical
  by_contra hcon
  apply hne
  refine le_antisymm ?_ (oMat_nonneg hlam hd hr _ _)
  unfold oMat
  rw [oExplore_eq_gExplore]
  refine gExplore_le hlam hd hr _ _ _ _ fun G hG => Finset.sum_nonpos fun w _ => ?_
  split
  · rename_i hw
    refine absurd ⟨w, fun k hk hsk => ?_⟩ hcon
    have e : oForest u k = u ⟨k, hk⟩ := by simp [oForest, hk]
    have out : G (subIx w.val k) = oForest s (subIx w.val k) := hG _ fun e => by
      rw [List.mem_range'_1] at e
      omega
    rw [e, ← hw.2, ← out]
  · exact le_rfl

end Coll

/-! ## The variance -/

private theorem sum_split (f : ℕ → ℝ) (h : ℕ) (hh : 1 ≤ h) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i, |f i| ≤ (if i + 1 < h then A else 0) + B * (1 / 2) ^ ((i + 1) / h)) :
    |∑' i, f i| ≤ h * A + B * (2 * h) := by
  have hbound : ∀ n, ∑ i ∈ Finset.range n, |f i| ≤ h * A + B * (2 * h) := by
    intro n
    refine (Finset.sum_le_sum fun i _ => hf i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hB)
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hA
      have : (Finset.filter (fun i => i + 1 < h) (Finset.range n)) ⊆ Finset.range h := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_range]
        omega
      exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range h).le
    · refine le_trans ?_ (Moment.sum_half_le h (n + 1) hh)
      rw [Finset.sum_range_succ']
      exact le_add_of_nonneg_right (by positivity)
  have hs : Summable fun i => |f i| :=
    summable_of_sum_range_le (fun _ => abs_nonneg _) hbound
  exact (norm_tsum_le_tsum_norm (f := f) hs).trans
    (Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hbound)

/-- The variance of the increment is the variance of the step plus twice the correlations. -/
private theorem var_eq {S : Type} [Fintype S] [DecidableEq S] {T : Matrix S S ℝ}
    (hT1 : ∀ s, ∑ t, T s t = 1) (ξ : S → ℤ × ℤ) (θ : ℝ × ℝ) (ϖ : S → ℝ)
    (hst : ∀ t, ∑ s, ϖ s * T s t = ϖ t)
    (hsum : ∀ s, Summable fun i => (T ^ i).mulVec (Moment.drift T ξ θ) s) :
    ∑ s, ϖ s * bvar T ξ θ s = ∑ s, ϖ s * vdot θ (ξ s) ^ 2
      + 2 * ∑' i, ∑ s, ϖ s * vdot θ (ξ s) * (T ^ (i + 1)).mulVec (fun t => vdot θ (ξ t)) s := by
  set g := corr T ξ θ with hg
  set ψ : S → ℝ := fun t => vdot θ (ξ t) with hψ
  have hge : ∀ t, g t = ∑' i, (T ^ i).mulVec (Moment.drift T ξ θ) t := fun _ => rfl
  have hdr : ∀ i, (T ^ i).mulVec (Moment.drift T ξ θ) = (T ^ (i + 1)).mulVec ψ := by
    intro i
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    rfl
  have hpois : ∀ s, ∑ t, T s t * (ψ t + g t) = g s := by
    intro s
    have e : g s = Moment.drift T ξ θ s + T.mulVec g s := by
      rw [hge, (hsum s).tsum_eq_zero_add, Moment.mulVec_eq T g]
      congr 1
      · simp
      simp only [hge, ← tsum_mul_left]
      rw [← Summable.tsum_finsetSum fun t _ => (hsum t).mul_left _]
      exact tsum_congr fun i => by rw [Moment.pow_succ_mulVec, Moment.mulVec_eq]
    rw [e, Moment.mulVec_eq]
    simp only [Moment.drift, hψ, mul_add, Finset.sum_add_distrib]
  have hb : ∀ s, bvar T ξ θ s = (∑ t, T s t * (ψ t + g t) ^ 2) - g s ^ 2 := by
    intro s
    have e : ∀ t, T s t * (vdot θ (ξ t) + corr T ξ θ t - corr T ξ θ s) ^ 2
        = T s t * (ψ t + g t) ^ 2 - 2 * g s * (T s t * (ψ t + g t)) + g s ^ 2 * T s t := by
      intro t
      simp only [hψ, hg]
      ring
    unfold bvar
    rw [Finset.sum_congr rfl fun t _ => e t]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hpois, hT1]
    ring
  have hmove : ∑ s, ϖ s * ∑ t, T s t * (ψ t + g t) ^ 2 = ∑ t, ϖ t * (ψ t + g t) ^ 2 := by
    have := Moment.stationary_pow ϖ hst (fun t => (ψ t + g t) ^ 2) 1
    rw [pow_one] at this
    exact this
  have hcross : ∑ s, ϖ s * ψ s * g s
      = ∑' i, ∑ s, ϖ s * ψ s * (T ^ (i + 1)).mulVec ψ s := by
    have e : ∀ s, ϖ s * ψ s * g s = ∑' i, ϖ s * ψ s * (T ^ (i + 1)).mulVec ψ s := by
      intro s
      rw [hge, ← tsum_mul_left]
      exact tsum_congr fun i => by rw [hdr]
    rw [Finset.sum_congr rfl fun s _ => e s, Summable.tsum_finsetSum]
    intro s _
    refine Summable.mul_left _ ((hsum s).congr fun i => by rw [hdr])
  calc ∑ s, ϖ s * bvar T ξ θ s
      = (∑ s, ϖ s * ∑ t, T s t * (ψ t + g t) ^ 2) - ∑ s, ϖ s * g s ^ 2 := by
        simp only [hb, mul_sub, Finset.sum_sub_distrib]
    _ = ∑ t, ϖ t * (ψ t + g t) ^ 2 - ∑ s, ϖ s * g s ^ 2 := by rw [hmove]
    _ = ∑ s, ϖ s * ψ s ^ 2 + 2 * ∑ s, ϖ s * ψ s * g s := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by rw [hcross]

end TiltVar

open TiltVar Stationary in
theorem TiltVarStmt_holds : TiltVarStmt := by
  intro hmix _ lam hlam h hh
  obtain ⟨C₁, ρ, d₁, hC₁, hρ, hmix⟩ := hmix lam hlam h hh
  have hh1 : 1 ≤ h := by omega
  have hs0 : 0 < sOf lam := sOf_pos' hlam
  have hs1 : sOf lam < 1 := sOf_lt_one' hlam
  set K : ℝ := 2 ^ (h + 4) with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  set Kc : ℝ := 2 ^ h * (2 * K) ^ h with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨min ρ (min (sOf lam) (1 - sOf lam)),
    max d₁ (max 2 (max ⌈C₁⌉₊ ⌈4 * (h * Kc + 8 * h * C₁)⌉₊)),
    lt_min hρ (lt_min hs0 (by linarith)), ?_⟩
  intro d hd r hr γ V hP
  have hd1 : d₁ ≤ d := le_trans (le_max_left _ _) hd
  have hd2 : 2 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hdC : C₁ ≤ d := by
    refine le_trans (Nat.le_ceil _) (Nat.cast_le.2 ?_)
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hd
  have hdK : 4 * (h * Kc + 8 * h * C₁) ≤ d := by
    refine le_trans (Nat.le_ceil _) (Nat.cast_le.2 ?_)
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hr.trans (min_le_right _ _))
    have h2 := min_le_left (sOf lam) (1 - sOf lam)
    have h3 := min_le_right (sOf lam) (1 - sOf lam)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨hne, hT0, hT1, hco⟩ := hmix d hd1 r (hr.trans (min_le_left _ _)) γ V hP
  set T := tiltMat d h lam r γ V with hT
  set δ : ℝ := C₁ / (2 * d) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδ, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨ϖ, hϖ0, hϖ1, hst⟩ := exists_stationary hT0 hT1 h hh1 δ hδ0 hδ2 hco
  -- the law is invariant under the signed permutations of the axes
  have hinv : ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (F : TS (d := d) V → ℝ),
      ∑ s, ϖ s * F s = ∑ s, ϖ s * F (tsEquiv σ ε V s) := by
    intro σ ε F
    rw [← Equiv.sum_comp (tsEquiv σ ε V) (fun s => ϖ s * F s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [stationary_equiv hT0 hT1 h hh1 δ hδ0 hδ2 hco ϖ hϖ0 hϖ1 hst (tsEquiv σ ε V)
      (fun a b => tiltMat_tsEquiv σ ε lam r γ V a b) s]
  set a0 : Fin d := ⟨0, by omega⟩ with ha0
  set a1 : Fin d := ⟨1, by omega⟩ with ha1
  have ha01 : a0 ≠ a1 := by
    rw [ha0, ha1, Ne, Fin.mk.injEq]
    exact zero_ne_one
  set X : Fin d → TS (d := d) V → ℝ := fun a s => chi a (oForest s.1) with hX
  have hXmap : ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (a : Fin d) (s : TS (d := d) V),
      X (σ a) (tsEquiv σ ε V s) = (if ε a then -1 else 1) * X a s := by
    intro σ ε a s
    have e : (tsEquiv σ ε V s).1 = sEquiv σ ε s.1 := rfl
    simp only [hX]
    rw [e, oForest_sEquiv, chi_fmap]
  have hroot : ∀ s : TS (d := d) V, ∃ n, oForest s.1 0 = some n := by
    intro s
    have h0 : 0 < 2 ^ h - 1 := by
      have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh1
      omega
    have hpos := s.2
    unfold oV at hpos
    split at hpos
    · rename_i hc
      have h1 := hc.1 ⟨0, h0⟩
      rw [ite_eq_left rfl, oCanon_eq, Option.isSome_map] at h1
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h1
      exact ⟨n, by simp [oForest, h0, hn]⟩
    · exact absurd hpos (lt_irrefl 0)
  have hstep : ∀ (θ : ℝ × ℝ) (s : TS (d := d) V),
      vdot θ (tiltStep V s) = θ.1 * X a0 s + θ.2 * X a1 s := by
    intro θ s
    obtain ⟨n, hn⟩ := hroot s
    have e0 : (n.1.1.val = 0) = (n.1.1 = a0) := by rw [ha0, Fin.ext_iff]
    have e1 : (n.1.1.val = 1) = (n.1.1 = a1) := by rw [ha1, Fin.ext_iff]
    simp only [vdot, tiltStep, hX, chi, hn, Option.elim_some, e0, e1]
    push_cast
    ring
  -- the law of the root axis
  have hsq : ∀ (a : Fin d) (s : TS (d := d) V),
      X a s ^ 2 = if (oForest s.1 0).elim false (fun n => decide (n.1.1 = a)) then 1 else 0 := by
    intro a s
    obtain ⟨n, hn⟩ := hroot s
    simp only [hX, chi, hn, Option.elim_some, decide_eq_true_eq]
    split
    · cases n.1.2 <;> norm_num
    · norm_num
  have hXsq : ∀ a, ∑ s, ϖ s * X a s ^ 2 = 1 / d := by
    have hsame : ∀ a, ∑ s, ϖ s * X a s ^ 2 = ∑ s, ϖ s * X a0 s ^ 2 := by
      intro a
      rw [hinv (Equiv.swap a0 a) (fun _ => false) (fun s => X a s ^ 2)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have e := hXmap (Equiv.swap a0 a) (fun _ => false) a0 s
      rw [Equiv.swap_apply_left] at e
      simp only [e, Bool.false_eq_true, ite_false, one_mul]
    have htot : ∑ a, ∑ s, ϖ s * X a s ^ 2 = 1 := by
      rw [Finset.sum_comm, ← hϖ1]
      refine Finset.sum_congr rfl fun s _ => ?_
      obtain ⟨n, hn⟩ := hroot s
      simp only [← Finset.mul_sum, hsq, hn, Option.elim_some, decide_eq_true_eq,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
    intro a
    rw [hsame a]
    rw [Finset.sum_congr rfl fun a _ => hsame a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at htot
    field_simp
    linarith
  -- repeated axes
  have hTK : ∀ s t : TS (d := d) V, T s t ≤ K * oMat d h lam r s.1 t.1 := by
    intro s t
    have hγ : 1 / 2 ≤ γ := by simpa using (hP.2.2.2 1 (by omega)).1
    have hVt : oV V t.1 ≤ 2 ^ (h + 2) := by
      have h1 := t.2
      unfold oV at h1 ⊢
      split at h1
      · rename_i hc
        rw [dite_eq_left hc]
        have h2 := (hP.2.2.1 ⟨_, hc⟩).2
        have h3 := stateWidth_le (⟨_, hc⟩ : State h)
        have h4 : (2 : ℝ) ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [pow_succ]; ring
        linarith
      · exact absurd h1 (lt_irrefl 0)
    have hVs : 1 / 2 ≤ oV V s.1 := by
      have h1 := s.2
      unfold oV at h1 ⊢
      split at h1
      · rename_i hc
        rw [dite_eq_left hc]
        have h2 := hP.2.2.1 ⟨_, hc⟩
        have h3 : 0 < oW s.1 := by
          rw [← stateWidth_oCanon s.1 hc]
          linarith [h2.2]
        have h4 : 1 ≤ oW s.1 := by
          unfold oW at h3 ⊢
          exact_mod_cast Nat.cast_pos.1 h3
        rw [← stateWidth_oCanon s.1 hc] at h4
        linarith [h2.1]
      · exact absurd h1 (lt_irrefl 0)
    have hM := oMat_nonneg hlam (show 1 ≤ d by omega) hr' s.1 t.1
    have hden : 1 / 4 ≤ γ * oV V s.1 := by
      have := mul_le_mul hγ hVs (by norm_num) (le_trans (by norm_num) hγ)
      linarith
    change oMat d h lam r s.1 t.1 * oV V t.1 / (γ * oV V s.1) ≤ K * oMat d h lam r s.1 t.1
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
    have e : K = 2 ^ (h + 2) * 4 := by rw [hK, pow_add, pow_add]; ring
    calc oMat d h lam r s.1 t.1 * oV V t.1 ≤ oMat d h lam r s.1 t.1 * 2 ^ (h + 2) :=
          mul_le_mul_of_nonneg_left hVt hM
      _ = K * oMat d h lam r s.1 t.1 * (1 / 4) := by rw [e]; ring
      _ ≤ K * oMat d h lam r s.1 t.1 * (γ * oV V s.1) :=
          mul_le_mul_of_nonneg_left hden (mul_nonneg (le_trans zero_le_one hK1) hM)
  set W : TS (d := d) V → ℝ := fun s =>
    ∑ v ∈ Finset.Ico 1 (2 ^ h - 1), coll 0 v (oForest s.1) with hW
  have hW0 : ∀ s, 0 ≤ W s := fun s => Finset.sum_nonneg fun _ _ => coll_nonneg _ _ _
  have hEW : ∑ s, ϖ s * W s ≤ Kc / d := by
    have h1 : ∀ v ∈ Finset.Ico 1 (2 ^ h - 1),
        ∑ s, ϖ s * coll 0 v (oForest s.1) ≤ (2 * K) ^ h / d := by
      intro v hv
      rw [Finset.mem_Ico] at hv
      exact stationary_coll hlam (by omega) hr' V T K hK1 hTK ϖ hϖ0 hϖ1 hst 0 v
        (by omega) hv.2
    have e : ∑ s, ϖ s * W s
        = ∑ v ∈ Finset.Ico 1 (2 ^ h - 1), ∑ s, ϖ s * coll 0 v (oForest s.1) := by
      simp only [hW, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hKc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.le_trans (Nat.sub_le (2 ^ h - 1) 1) (Nat.sub_le (2 ^ h) 1)
  have hsupp : ∀ k, k ≤ h - 1 → ∀ s t : TS (d := d) V, (T ^ k) s t ≠ 0 →
      ∃ v, gen v = k ∧ oForest t.1 0 = oForest s.1 v := by
    intro k
    induction k with
    | zero =>
      intro _ s t hne
      have hst' : s = t := by
        by_contra hc
        exact hne (by rw [pow_zero, Matrix.one_apply_ne hc])
      exact ⟨0, VStep.gen_eq 0 0 (by norm_num) (by norm_num), by rw [hst']⟩
    | succ k ih =>
      intro hk s t hne
      rw [pow_succ', Matrix.mul_apply] at hne
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨v, hv, hvt⟩ := ih (by omega) u t (right_ne_zero_of_mul hu)
      have hsu : oMat d h lam r s.1 u.1 ≠ 0 := by
        intro e0
        apply left_ne_zero_of_mul hu
        change oMat d h lam r s.1 u.1 * oV V u.1 / (γ * oV V s.1) = 0
        rw [e0, zero_mul, zero_div]
      obtain ⟨w, hw⟩ := oMat_support hlam (by omega) hr' s.1 u.1 hsu
      have hgv : gen (subIx w.val v) = k + 1 := by rw [VStep.gen_subIx _ _ w.isLt, hv]
      refine ⟨subIx w.val v, hgv, ?_⟩
      rw [hvt]
      refine hw v ?_ ?_
      · rw [VStep.gen_lt_iff]; omega
      · rw [VStep.gen_lt_iff]; omega
  -- the correlations over less than `h` generations
  have hXX : ∀ k, 1 ≤ k → k < h → ∀ s t : TS (d := d) V, (T ^ k) s t ≠ 0 →
      |∑ a, X a s * X a t| ≤ W s := by
    intro k hk1 hk s t hne
    obtain ⟨v, hv, hvt⟩ := hsupp k (by omega) s t hne
    have hv0 : v ≠ 0 := by
      intro e
      rw [e, VStep.gen_eq 0 0 (by norm_num) (by norm_num)] at hv
      omega
    have hv1 : v < 2 ^ h - 1 := by rw [VStep.gen_lt_iff]; omega
    have h1 : |∑ a, X a s * X a t| ≤ coll 0 v (oForest s.1) := by
      obtain ⟨n, hn⟩ := hroot s
      obtain ⟨m, hm⟩ := hroot t
      have e : ∑ a, X a s * X a t = if n.1.1 = m.1.1 then
          (if n.1.2 then (1 : ℝ) else -1) * (if m.1.2 then 1 else -1) else 0 := by
        simp only [hX, chi, hn, hm, Option.elim_some]
        rw [Finset.sum_eq_single n.1.1]
        · rw [ite_eq_left rfl]
          by_cases hnm : n.1.1 = m.1.1
          · rw [ite_eq_left hnm.symm, ite_eq_left hnm]
          · rw [ite_eq_right (Ne.symm hnm), ite_eq_right hnm, mul_zero]
        · intro a _ ha
          rw [ite_eq_right (Ne.symm ha), zero_mul]
        · intro hc
          exact absurd (Finset.mem_univ _) hc
      rw [e]
      split
      · rename_i hnm
        have : coll 0 v (oForest s.1) = 1 := by
          unfold coll
          rw [ite_eq_left ⟨n, m, hn, by rw [← hvt, hm], hnm⟩]
        rw [this]
        cases n.1.2 <;> cases m.1.2 <;> simp
      · rw [abs_zero]
        exact coll_nonneg _ _ _
    exact h1.trans (Finset.single_le_sum (f := fun v => coll 0 v (oForest s.1))
      (fun _ _ => coll_nonneg _ _ _) (Finset.mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 hv0, hv1⟩))
  set R : ℕ → Fin d → Fin d → ℝ := fun k a b =>
    ∑ s, ϖ s * X a s * (T ^ k).mulVec (X b) s with hR
  have hRmap : ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (k : ℕ) (a b : Fin d),
      R k (σ a) (σ b) = (if ε a then -1 else 1) * (if ε b then -1 else 1) * R k a b := by
    intro σ ε k a b
    have h1 : R k (σ a) (σ b) = ∑ s, ϖ s * (X (σ a) (tsEquiv σ ε V s)
        * (T ^ k).mulVec (X (σ b)) (tsEquiv σ ε V s)) := by
      simp only [hR, mul_assoc]
      exact hinv σ ε (fun s => X (σ a) s * (T ^ k).mulVec (X (σ b)) s)
    have h2 : ∀ s, (T ^ k).mulVec (X (σ b)) (tsEquiv σ ε V s)
        = (if ε b then -1 else 1) * (T ^ k).mulVec (X b) s := by
      intro s
      rw [pow_equiv (tsEquiv σ ε V) (fun a b => tiltMat_tsEquiv σ ε lam r γ V a b)]
      have e : (fun t => X (σ b) (tsEquiv σ ε V t))
          = (if ε b then (-1 : ℝ) else 1) • X b := by
        funext t
        rw [hXmap, Pi.smul_apply, smul_eq_mul]
      rw [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [h1]
    simp only [hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h2, hXmap]
    ring
  have hRdiag : ∀ k a, R k a a = R k a0 a0 := by
    intro k a
    have := hRmap (Equiv.swap a0 a) (fun _ => false) k a0 a0
    simpa using this
  have hRcross : ∀ k, R k a0 a1 = 0 ∧ R k a1 a0 = 0 := by
    intro k
    have h1 := hRmap (Equiv.refl _) (fun a => decide (a = a0)) k a0 a1
    have h2 := hRmap (Equiv.refl _) (fun a => decide (a = a0)) k a1 a0
    simp only [Equiv.refl_apply, decide_true, decide_eq_false (Ne.symm ha01),
      Bool.false_eq_true, ite_true, ite_false, mul_one, one_mul, neg_mul] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hRsmall : ∀ k, 1 ≤ k → k < h → |R k a0 a0| ≤ Kc / d / d := by
    intro k hk1 hk
    have htot : ∑ a, R k a a = ∑ s, ϖ s * ∑ t, (T ^ k) s t * ∑ a, X a s * X a t := by
      simp only [hR]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Moment.mulVec_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => by ring
    have hpow0 : ∀ s t : TS (d := d) V, 0 ≤ (T ^ k) s t := by
      intro s t
      have e : (T ^ k).mulVec (Pi.single t 1) s = (T ^ k) s t := by
        rw [Matrix.mulVec_single_one, Matrix.col_apply]
      rw [← e]
      exact Moment.le_pow hT0 hT1 _ 0 (fun u => by
        rw [Pi.single_apply]; split <;> norm_num) _ _
    have hpow1 : ∀ s : TS (d := d) V, ∑ t, (T ^ k) s t = 1 := by
      intro s
      have e : (T ^ k).mulVec (fun _ => (1 : ℝ)) s = ∑ t, (T ^ k) s t := by
        simp only [Moment.mulVec_eq, mul_one]
      rw [← e]
      exact le_antisymm (Moment.pow_le hT0 hT1 _ 1 (fun _ => le_rfl) _ _)
        (Moment.le_pow hT0 hT1 _ 1 (fun _ => le_rfl) _ _)
    have h1 : |∑ a, R k a a| ≤ ∑ s, ϖ s * W s := by
      rw [htot]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [abs_mul, abs_of_nonneg (hϖ0 s)]
      refine mul_le_mul_of_nonneg_left ?_ (hϖ0 s)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t, |(T ^ k) s t * ∑ a, X a s * X a t| ≤ ∑ t, (T ^ k) s t * W s := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul, abs_of_nonneg (hpow0 s t)]
            by_cases h0 : (T ^ k) s t = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (hXX k hk1 hk s t h0) (hpow0 s t)
        _ = W s := by rw [← Finset.sum_mul, hpow1, one_mul]
    rw [Finset.sum_congr rfl fun a _ => hRdiag k a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast] at h1
    rw [le_div_iff₀ hd0, mul_comm]
    exact h1.trans hEW
  refine ⟨ϖ, hϖ0, hϖ1, hst, fun θ => ?_, fun θ hθ => ?_⟩
  · -- no drift
    have h1 := Moment.stationary_pow ϖ hst (fun t => vdot θ (tiltStep V t)) 1
    rw [pow_one] at h1
    change ∑ s, ϖ s * T.mulVec (fun t => vdot θ (tiltStep V t)) s = 0
    rw [h1]
    have h2 := hinv (Equiv.refl _) (fun _ => true) (fun t => vdot θ (tiltStep V t))
    have h3 : ∀ s : TS (d := d) V,
        vdot θ (tiltStep V (tsEquiv (Equiv.refl (Fin d)) (fun _ => true) V s))
          = -vdot θ (tiltStep V s) := by
      intro s
      have e : ∀ a, X a (tsEquiv (Equiv.refl _) (fun _ => true) V s) = -X a s := by
        intro a
        simpa using hXmap (Equiv.refl _) (fun _ => true) a s
      rw [hstep, hstep, e, e]
      ring
    simp only [h3, mul_neg, Finset.sum_neg_distrib] at h2
    linarith
  · -- the variance
    set ψ : TS (d := d) V → ℝ := fun t => vdot θ (tiltStep V t) with hψ
    have hθ1 : |θ.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg θ.2])
    have hθ2 : |θ.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg θ.1])
    have hψX : ψ = θ.1 • X a0 + θ.2 • X a1 := by
      funext s
      simp only [hψ, hstep, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hX01 : ∀ s, X a0 s * X a1 s = 0 := by
      intro s
      obtain ⟨n, hn⟩ := hroot s
      simp only [hX, chi, hn, Option.elim_some]
      by_cases h0 : n.1.1 = a0
      · rw [ite_eq_right (show ¬ n.1.1 = a1 by rw [h0]; exact ha01), mul_zero]
      · rw [ite_eq_right h0, zero_mul]
    have hψsq : ∀ s, ψ s ^ 2 = θ.1 ^ 2 * X a0 s ^ 2 + θ.2 ^ 2 * X a1 s ^ 2 := by
      intro s
      rw [hψX]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (2 * θ.1 * θ.2) * hX01 s
    have hEψ2 : ∑ s, ϖ s * ψ s ^ 2 = 1 / d := by
      simp only [hψsq, mul_add, Finset.sum_add_distrib, mul_left_comm (ϖ _), ← Finset.mul_sum,
        hXsq]
      rw [← add_mul, hθ, one_mul]
    have hXabs : ∀ a s, |X a s| = X a s ^ 2 := by
      intro a s
      obtain ⟨n, hn⟩ := hroot s
      simp only [hX, chi, hn, Option.elim_some]
      split
      · cases n.1.2 <;> norm_num
      · norm_num
    have hψabs : ∀ s, |ψ s| ≤ X a0 s ^ 2 + X a1 s ^ 2 := by
      intro s
      rw [hψX]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, hXabs, hXabs]
      exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) hθ1)
        (mul_le_of_le_one_left (sq_nonneg _) hθ2)
    have hEψ : ∑ s, ϖ s * |ψ s| ≤ 2 / d := by
      refine (Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hψabs s) (hϖ0 s)).trans (le_of_eq ?_)
      simp only [mul_add, Finset.sum_add_distrib, hXsq]
      ring
    have hψ1 : ∀ s, |ψ s| ≤ 1 := by
      intro s
      refine Moment.abs_vdot_le θ hθ _ ?_
      obtain ⟨n, hn⟩ := hroot s
      simp only [tiltStep, hn, Option.elim_some]
      by_cases h0 : n.1.1.val = 0
      · rw [ite_eq_left h0, ite_eq_right (show ¬ n.1.1.val = 1 by omega)]
        cases n.1.2 <;> decide
      · rw [ite_eq_right h0]
        by_cases h1 : n.1.1.val = 1
        · rw [ite_eq_left h1]
          cases n.1.2 <;> decide
        · rw [ite_eq_right h1]
          decide
    have hmean : ∑ s, ϖ s * ψ s = 0 := by
      have h2 := hinv (Equiv.refl _) (fun _ => true) ψ
      have h3 : ∀ s, ψ (tsEquiv (Equiv.refl _) (fun _ => true) V s) = -ψ s := by
        intro s
        have e : ∀ a, X a (tsEquiv (Equiv.refl _) (fun _ => true) V s) = -X a s := by
          intro a
          simpa using hXmap (Equiv.refl _) (fun _ => true) a s
        simp only [hψ]
        rw [hstep, hstep, e, e]
        ring
      simp only [h3, mul_neg, Finset.sum_neg_distrib] at h2
      linarith
    have hoscψ : osc ψ ≤ 2 := Moment.osc_le _ _ fun a b => by
      linarith [(abs_le.1 (hψ1 a)).2, (abs_le.1 (hψ1 b)).1]
    have htail : ∀ k s, |(T ^ k).mulVec ψ s| ≤ δ ^ (k / h) * 2 := by
      intro k s
      have h1 := Moment.abs_pow_sub_le ϖ hϖ0 hϖ1 hst ψ k s
      rw [hmean, sub_zero] at h1
      exact h1.trans ((Moment.osc_contract hT0 hT1 h δ hδ0 hco ψ k).trans
        (mul_le_mul_of_nonneg_left hoscψ (pow_nonneg hδ0 _)))
    have hsum : ∀ s, Summable fun i => (T ^ i).mulVec (Moment.drift T (tiltStep V) θ) s := by
      intro s
      have hdr : ∀ i, (T ^ i).mulVec (Moment.drift T (tiltStep V) θ)
          = (T ^ (i + 1)).mulVec ψ := by
        intro i
        rw [pow_succ, ← Matrix.mulVec_mulVec]
        rfl
      refine Summable.of_abs (summable_of_sum_range_le (c := 2 * (2 * h))
        (fun _ => abs_nonneg _) fun n => ?_)
      have h1 : ∀ i, |(T ^ i).mulVec (Moment.drift T (tiltStep V) θ) s|
          ≤ 2 * (1 / 2) ^ ((i + 1) / h) := by
        intro i
        rw [hdr, mul_comm]
        exact (htail _ s).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0 hδ2 _)
          (by norm_num))
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine le_trans ?_ (Moment.sum_half_le h (n + 1) hh1)
      rw [Finset.sum_range_succ']
      exact le_add_of_nonneg_right (by positivity)
    have hQ : ∀ k, 1 ≤ k → |∑ s, ϖ s * ψ s * (T ^ k).mulVec ψ s|
        ≤ (if k < h then Kc / d / d else 0) + (4 * C₁ / d / d) * (1 / 2) ^ (k / h) := by
      intro k hk1
      have hpos : 0 ≤ (4 * C₁ / d / d) * (1 / 2 : ℝ) ^ (k / h) := by positivity
      split
      · rename_i hk
        have e : ∑ s, ϖ s * ψ s * (T ^ k).mulVec ψ s = R k a0 a0 := by
          have h1 : ∑ s, ϖ s * ψ s * (T ^ k).mulVec ψ s
              = θ.1 ^ 2 * R k a0 a0 + θ.1 * θ.2 * R k a0 a1 + θ.1 * θ.2 * R k a1 a0
                + θ.2 ^ 2 * R k a1 a1 := by
            simp only [hR, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hψX, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [h1, (hRcross k).1, (hRcross k).2, hRdiag k a1]
          linear_combination (R k a0 a0) * hθ
        rw [e]
        exact le_add_of_le_of_nonneg (hRsmall k hk1 hk) hpos
      · rename_i hk
        rw [zero_add]
        have hm : 1 ≤ k / h := (Nat.one_le_div_iff (by omega)).2 (by omega)
        have hpow : δ ^ (k / h) ≤ 2 * δ * (1 / 2) ^ (k / h) := by
          obtain ⟨m, hm'⟩ : ∃ m, k / h = m + 1 := ⟨k / h - 1, by omega⟩
          rw [hm', pow_succ, pow_succ]
          have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0 hδ2 m) hδ0
          linarith
        calc |∑ s, ϖ s * ψ s * (T ^ k).mulVec ψ s|
            ≤ ∑ s, ϖ s * |ψ s| * (2 * δ * (1 / 2) ^ (k / h) * 2) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
              rw [abs_mul, abs_mul, abs_of_nonneg (hϖ0 s)]
              exact mul_le_mul_of_nonneg_left ((htail k s).trans
                (mul_le_mul_of_nonneg_right hpow (by norm_num)))
                (mul_nonneg (hϖ0 s) (abs_nonneg _))
          _ ≤ 2 / d * (2 * δ * (1 / 2) ^ (k / h) * 2) := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right hEψ (by positivity)
          _ = (4 * C₁ / d / d) * (1 / 2) ^ (k / h) := by
              rw [hδ]
              field_simp
              ring
    have hS := sum_split (fun i => ∑ s, ϖ s * ψ s * (T ^ (i + 1)).mulVec ψ s) h hh1
      (Kc / d / d) (4 * C₁ / d / d) (by positivity) (by positivity)
      (fun i => hQ (i + 1) (by omega))
    have hsmall : h * (Kc / d / d) + 4 * C₁ / d / d * (2 * h) ≤ 1 / d / 4 := by
      have e : h * (Kc / d / d) + 4 * C₁ / d / d * (2 * h)
          = (4 * (h * Kc + 8 * h * C₁)) / d * (1 / d / 4) := by
        field_simp
        ring
      rw [e]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one hd0]
      exact hdK
    have hv := var_eq hT1 (tiltStep V) θ ϖ hst hsum
    have e3 : (3 : ℝ) / (2 * d) = 1 / d + 1 / d / 2 := by ring
    have e1 : (1 : ℝ) / (2 * d) = 1 / d - 1 / d / 2 := by ring
    have h5 := abs_le.1 (hS.trans hsmall)
    rw [hv, hEψ2, e1, e3]
    exact ⟨by linarith [h5.1], by linarith [h5.2]⟩

end ArwHighDim.Seeded
