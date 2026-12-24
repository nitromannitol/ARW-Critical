/-
Second cut of `ManyToOneStmt` (many-to-one and step 9 of Lemma P).

`StateTreeStmt` is about classes of states, which forget the directions, so positions cannot be read
from it. The pieces redo its two halves for the states which keep their directions:
* `OClassStmt` (deterministic): the class of the oriented state of a vertex is its state `vraw`;
* `OReadStmt` (deterministic): the oriented states of the children are read off the exploration of
  the next generation from the oriented state of the parent;
* `OLawStmt` (probability): the new marks, integrated out, give `oExplore`;
together with the common piece `OLumpStmt` and the tail piece `VStepStmt`.

The assembly `manyToOne_of_cut` proves `ManyToOneStmt` from them.

Compiled as the module `HighDimSeeded.Cuts.ManyToOne`.
-/
import HighDimSeeded.Cuts.Oriented

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal Matrix

namespace ArwHighDim.Seeded

/-! ## Definitions -/

/-- The number in the heap of the vertex `k` of the subtree of `v`. -/
def osub (v k : ℕ) : ℕ := k + v * 2 ^ gen k

/-- The direction of a step to a nearest neighbour. -/
noncomputable def odir {d : ℕ} [NeZero d] (x : Site d) : Fin d × Bool :=
  @Classical.epsilon (Fin d × Bool) ⟨(0, true)⟩ fun e => nbr (0 : Site d) e = x

/-- What the exploration reads from a mark. -/
noncomputable def ocmark {d : ℕ} [NeZero d] (m : Mark d) : (Fin d × Bool) × Bool × Bool :=
  (odir m.1, m.2.1, m.2.2.1)

/-- The exploration of the vertices `ks` with the marks `c`. -/
def oRun {d : ℕ} (c : ℕ → (Fin d × Bool) × Bool × Bool) (ks : List ℕ) (F : OForest d) :
    OForest d :=
  ks.foldl (fun F k => if oPending F k then oAdd F k (c k) else F) F

open scoped Classical in
/-- The oriented state of the vertex `v`, read from the tree: its subtree through depth `h - 1`,
with the true directions. -/
noncomputable def ostate {d : ℕ} [NeZero d] (h : ℕ) (ω : Marks d) (v : ℕ) : OState d h :=
  fun j =>
    let k := osub v j.val
    if Alive false h ω k then
      some (odir (ω k).1, (data false h ω k).2, (ω k).2.1, decide (IsNew false h ω k),
        decide (Alive false h ω (2 * k + 1)), decide (Alive false h ω (2 * k + 2)))
    else none

/-- Every step is a step to a neighbour and no jump is killed. This holds almost surely. -/
def OGood {d : ℕ} (ω : Marks d) : Prop :=
  ∀ k, (∃ e, (ω k).1 = nbr (0 : Site d) e) ∧ (ω k).2.2.2 = true

/-! ## The pieces -/

/-- Renumbering the axes of the oriented state of `v` in the order of first appearance gives the
pattern `vraw`. -/
def OClassStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (h : ℕ), 4 ≤ h → ∀ ω : Marks d, OGood ω → ∀ v : ℕ,
    oCanon (ostate h ω v) = fun j => vraw h false h ω v j.val

/-- One generation is read from the tree: explore the depth `h` below `v` from the oriented state
of `v` with the marks of those vertices; the children of `v` and their states are what is found. -/
def OReadStmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (h : ℕ), 4 ≤ h → ∀ ω : Marks d, OGood ω → ∀ v : ℕ,
    Alive false h ω v → ∀ w : Fin 2,
      let F := oRun (fun k => ocmark (ω (osub v k))) (List.range' (2 ^ h - 1) (2 ^ h))
        (oForest (ostate h ω v))
      (Alive false h ω (2 * v + 1 + w.val) ↔ (F (w.val + 1)).isSome = true) ∧
      (Alive false h ω (2 * v + 1 + w.val) →
        ostate h ω (2 * v + 1 + w.val) = fun j => F (subIx w.val j.val))

/-- The marks of the explored vertices are independent of everything which does not read them, and
have the weights of `oExplore`. -/
def OLawStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (d : ℕ) [NeZero d], ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ ks : List ℕ, ks.Nodup →
    ∀ ι : ℕ → ℕ, Function.Injective ι → ∀ (F : OForest d) (Φ : OForest d → ℝ), (∀ G, 0 ≤ Φ G) →
    ∀ H : Marks d → ℝ≥0∞, Measurable H →
      (∀ ω ω' : Marks d, (∀ i, (∀ k ∈ ks, i ≠ ι k) → ω i = ω' i) → H ω = H ω') →
      ∫⁻ ω, H ω * ENNReal.ofReal (Φ (oRun (fun k => ocmark (ω (ι k))) ks F)) ∂marksLaw d lam r 1
        = (∫⁻ ω, H ω ∂marksLaw d lam r 1) * ENNReal.ofReal (oExplore lam r Φ ks F)

/-! ## The heap -/

lemma gen_eq_iff (k g : ℕ) : gen k = g ↔ 2 ^ g ≤ k + 1 ∧ k + 1 < 2 ^ (g + 1) := by
  unfold gen
  rw [Nat.log2_eq_log_two, Nat.log_eq_iff (Or.inr ⟨one_lt_two, Nat.succ_ne_zero k⟩)]

lemma gen_spec (k : ℕ) : 2 ^ gen k ≤ k + 1 ∧ k + 1 < 2 ^ (gen k + 1) := (gen_eq_iff k _).1 rfl

lemma mem_genSet (k g : ℕ) : k ∈ genSet g ↔ gen k = g := by
  rw [gen_eq_iff]
  unfold genSet
  have h1 := Nat.one_le_two_pow (n := g)
  have h2 := Nat.one_le_two_pow (n := g + 1)
  rw [Finset.mem_Ico]
  omega

lemma gen_zero : gen 0 = 0 := by rw [gen_eq_iff]; norm_num

lemma gen_child (j : ℕ) (w : Fin 2) : gen (2 * j + 1 + w.val) = gen j + 1 := by
  have h := gen_spec j
  have hw := w.isLt
  rw [gen_eq_iff, pow_succ, pow_succ]
  rw [pow_succ] at h
  omega

lemma child_parent {k : ℕ} (hk : k ≠ 0) :
    ∃ w : Fin 2, k = 2 * parent k + 1 + w.val := by
  refine ⟨⟨(k - 1) % 2, Nat.mod_lt _ two_pos⟩, ?_⟩
  unfold parent
  simp only
  omega

lemma mto_gen_parent {k : ℕ} (hk : k ≠ 0) : gen k = gen (parent k) + 1 := by
  obtain ⟨w, hw⟩ := child_parent hk
  conv_lhs => rw [hw]
  exact gen_child _ _

lemma gen_osub {m v : ℕ} (hv : gen v = m) (k : ℕ) : gen (osub v k) = m + gen k := by
  have h1 := gen_spec v
  have h2 := gen_spec k
  rw [hv] at h1
  rw [gen_eq_iff]
  unfold osub
  rw [pow_succ] at h1 h2
  rw [pow_succ, pow_add]
  set a := 2 ^ m
  set b := 2 ^ gen k
  have h3 : a * b ≤ (v + 1) * b := Nat.mul_le_mul_right _ h1.1
  have h4 : (v + 2) * b ≤ a * 2 * b := Nat.mul_le_mul_right _ (by omega)
  have e1 : (v + 1) * b = v * b + b := by ring
  have e2 : (v + 2) * b = v * b + b + b := by ring
  have e3 : a * 2 * b = a * b * 2 := by ring
  omega

lemma osub_zero (v : ℕ) : osub v 0 = v := by simp [osub, gen_zero]

lemma osub_child (v j : ℕ) (w : Fin 2) :
    osub v (2 * j + 1 + w.val) = 2 * osub v j + 1 + w.val := by
  unfold osub
  rw [gen_child, pow_succ]
  ring

lemma parent_child (a : ℕ) (w : Fin 2) : parent (2 * a + 1 + w.val) = a := by
  have := w.isLt
  unfold parent
  omega

lemma parent_osub (v : ℕ) {k : ℕ} (hk : k ≠ 0) : parent (osub v k) = osub v (parent k) := by
  obtain ⟨w, hw⟩ := child_parent hk
  conv_lhs => rw [hw]
  rw [osub_child, parent_child]

lemma osub_ne_zero (v : ℕ) {k : ℕ} (hk : k ≠ 0) : osub v k ≠ 0 := by unfold osub; omega

lemma parent_iter_osub (v k : ℕ) : ∀ i ≤ gen k,
    parent^[i] (osub v k) = osub v (parent^[i] k) ∧ gen (parent^[i] k) = gen k - i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h0 : parent^[i] k ≠ 0 := by
        intro h0
        rw [h0, gen_zero] at h2
        omega
      simp only [Function.iterate_succ_apply']
      refine ⟨by rw [h1, parent_osub v h0], ?_⟩
      have := mto_gen_parent h0
      omega

lemma parent_iter_osub_top {v k g : ℕ} (hk : gen k = g) : parent^[g] (osub v k) = v := by
  obtain ⟨h1, h2⟩ := parent_iter_osub v k g (by omega)
  have h3 : parent^[g] k = 0 := by
    have h4 := (gen_eq_iff (parent^[g] k) 0).1 (by omega)
    have : (2 : ℕ) ^ (0 + 1) = 2 := rfl
    omega
  rw [h1, h3, osub_zero]

lemma sum_genSet_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (g : ℕ) :
    ∑ k ∈ genSet (g + 1), f k = ∑ j ∈ genSet g, ∑ w : Fin 2, f (2 * j + 1 + w.val) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => 2 * p.1 + 1 + p.2.val) (fun p hp => ?_) (fun p _ q _ e => ?_)
    (fun k hk => ?_) (fun p _ => rfl)
  · rw [Finset.mem_product, mem_genSet] at hp
    rw [mem_genSet, gen_child, hp.1]
  · have h1 := p.2.isLt
    have h2 := q.2.isLt
    exact Prod.ext (by omega) (Fin.ext (by omega))
  · rw [mem_genSet] at hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [gen_zero] at hk
      omega
    obtain ⟨w, hw⟩ := child_parent hk0
    refine ⟨(parent k, w), ?_, hw.symm⟩
    rw [Finset.mem_product, mem_genSet]
    refine ⟨?_, Finset.mem_univ _⟩
    have := mto_gen_parent hk0
    show gen (parent k) = g
    omega

/-! ## Dependence on finitely many marks -/

section

variable {d : ℕ}

lemma measurable_of_dep {β : Type*} [MeasurableSpace β] (N : ℕ) (f : Marks d → β)
    (hf : ∀ ω ω' : Marks d, (∀ i < N, ω i = ω' i) → f ω = f ω') : Measurable f := by
  let ext : (Fin N → Mark d) → Marks d :=
    fun a i => if h : i < N then a ⟨i, h⟩ else (0, false, false, true)
  have e : f = (fun a => f (ext a)) ∘ (fun ω (i : Fin N) => ω i) := by
    funext ω
    exact hf _ _ fun i hi => by simp [ext, hi]
  rw [e]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun i => measurable_pi_apply _)

lemma pos_step (ω : Marks d) {c : ℕ} (hc : c ≠ 0) : pos ω c = pos ω (parent c) + (ω c).1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  rw [pos]

lemma parent_lt {k : ℕ} (hk : k ≠ 0) : parent k < k := by unfold parent; omega

lemma mto_pos_congr (ω ω' : Marks d) : ∀ k, (∀ i ≤ k, ω i = ω' i) → pos ω k = pos ω' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e
    by_cases hk : k = 0
    · subst hk; simp [pos]
    · have hp := parent_lt hk
      rw [pos_step ω hk, pos_step ω' hk, ih _ hp fun i hi => e i (by omega), e k le_rfl]

lemma mto_data_congr (h : ℕ∞) : ∀ k, ∀ ω ω' : Marks d, (∀ i ≤ k, ω i = ω' i) →
    data false h ω k = data false h ω' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ω ω' e
    have hpos : ∀ j ≤ k, pos ω j = pos ω' j := fun j hj =>
      mto_pos_congr ω ω' j fun i hi => e i (hi.trans hj)
    have hprior : ((((Finset.range k).attach.filter fun j =>
          (data false h ω j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω j.1 = pos ω k).map
          ⟨Subtype.val, Subtype.val_injective⟩) : Finset ℕ)
        = (((Finset.range k).attach.filter fun j =>
          (data false h ω' j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω' j.1 = pos ω' k).map
          ⟨Subtype.val, Subtype.val_injective⟩) := by
      congr 1
      refine Finset.filter_congr fun j _ => ?_
      have hj := Finset.mem_range.1 j.2
      rw [ih j.1 hj ω ω' fun i hi => e i (by omega), hpos j.1 hj.le, hpos k le_rfl]
    have hlt : ∀ (s : Finset {x // x ∈ Finset.range k}) (hs : (s.map
        ⟨Subtype.val, Subtype.val_injective⟩).Nonempty),
        (s.map ⟨Subtype.val, Subtype.val_injective⟩).max' hs ≤ k := by
      intro s hs
      refine Finset.max'_le _ _ _ fun y hy => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hy
      exact (Finset.mem_range.1 j.2).le
    rw [data.eq_def false h ω k, data.eq_def false h ω' k]
    refine Prod.ext ?_ ?_
    · dsimp only
      by_cases hk : k = 0
      · simp only [dite_eq_left hk]
      · have hp := parent_lt hk
        simp only [dite_eq_right hk]
        rw [ih _ hp ω ω' fun i hi => e i (by omega), e k le_rfl, e (parent k) hp.le]
    · dsimp only
      simp only [hprior]
      split
      · rename_i hne
        exact congrArg (fun m : Mark d => m.2.1) (e _ (hlt _ hne))
      · simp [e k le_rfl]

/-- Whether a child exists reads only the retention of its own mark. -/
lemma alive_child_congr (h : ℕ∞) {c : ℕ} (hc : c ≠ 0) (ω ω' : Marks d)
    (e : ∀ i ≤ parent c, ω i = ω' i) (er : (ω c).2.2.2 = (ω' c).2.2.2) :
    Alive false h ω c ↔ Alive false h ω' c := by
  unfold Alive
  rw [data.eq_def false h ω c, data.eq_def false h ω' c]
  dsimp only
  rw [dite_eq_right hc, dite_eq_right hc, mto_data_congr h (parent c) ω ω' e, er, e _ le_rfl]

lemma mto_alive_congr (h : ℕ∞) (k : ℕ) (ω ω' : Marks d) (e : ∀ i ≤ k, ω i = ω' i) :
    Alive false h ω k ↔ Alive false h ω' k := by
  unfold Alive
  rw [mto_data_congr h k ω ω' e]

lemma alive_parent (h : ℕ∞) (ω : Marks d) {c : ℕ} (hc : c ≠ 0) (ha : Alive false h ω c) :
    Alive false h ω (parent c) := by
  unfold Alive at ha ⊢
  rw [data.eq_def false h ω c] at ha
  dsimp only at ha
  rw [dite_eq_right hc] at ha
  simp only [Bool.and_eq_true] at ha
  exact ha.1.1

lemma alive_zero (h : ℕ∞) (ω : Marks d) : Alive false h ω 0 := by
  unfold Alive
  rw [data]
  simp

lemma isNew_congr (h : ℕ∞) (k : ℕ) (ω ω' : Marks d) (e : ∀ i ≤ k, ω i = ω' i) :
    IsNew false h ω k ↔ IsNew false h ω' k := by
  unfold IsNew
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [mto_alive_congr h j ω ω' fun i hi => e i (by omega),
    mto_pos_congr ω ω' j fun i hi => e i (by omega), mto_pos_congr ω ω' k e]

/-- The oriented state of `v` reads the marks below `N`, and at later ones only the retention. -/
lemma ostate_congr [NeZero d] {h N v : ℕ} (hN : ∀ j < 2 ^ h - 1, osub v j < N)
    (ω ω' : Marks d) (e : ∀ i < N, ω i = ω' i) (er : ∀ i, (ω i).2.2.2 = (ω' i).2.2.2) :
    ostate h ω v = ostate h ω' v := by
  funext j
  have hk := hN j.val j.isLt
  unfold ostate
  dsimp only
  set k := osub v j.val with hkdef
  have e' : ∀ i ≤ k, ω i = ω' i := fun i hi => e i (by omega)
  have hc : ∀ c, c ≠ 0 → parent c = k → (Alive false h ω c ↔ Alive false h ω' c) :=
    fun c hc0 hp => alive_child_congr _ hc0 ω ω' (fun i hi => e' i (hp ▸ hi)) (er c)
  have c1 := hc (2 * k + 1) (by omega) (by unfold parent; omega)
  have c2 := hc (2 * k + 2) (by omega) (by unfold parent; omega)
  rw [mto_alive_congr h k ω ω' e', mto_data_congr h k ω ω' e', isNew_congr h k ω ω' e', c1, c2,
    e' k le_rfl]

/-! ## Positions in the plane -/

/-- The projection on the first two coordinates, in integers. -/
def pz (hd : 2 ≤ d) (x : Site d) : ℤ × ℤ := (x ⟨0, by omega⟩, x ⟨1, by omega⟩)

lemma pz_add (hd : 2 ≤ d) (x y : Site d) : pz hd (x + y) = pz hd x + pz hd y := rfl

lemma proj2_add_pz (hd : 2 ≤ d) (x y : Site d) :
    proj2 (x + y) = proj2 x + (((pz hd y).1 : ℝ), ((pz hd y).2 : ℝ)) := by
  unfold proj2 pz
  rw [dite_eq_left hd, dite_eq_left hd]
  simp

/-- The projected step of an oriented state. -/
def ostep {h : ℕ} (t : OState d h) : ℤ × ℤ :=
  (oForest t 0).elim 0 fun n =>
    (if n.1.1.val = 0 then (if n.1.2 then 1 else -1) else 0,
     if n.1.1.val = 1 then (if n.1.2 then 1 else -1) else 0)

lemma pz_nbr (hd : 2 ≤ d) (e : Fin d × Bool) :
    pz hd (nbr (0 : Site d) e)
      = (if e.1.val = 0 then (if e.2 then 1 else -1) else 0,
         if e.1.val = 1 then (if e.2 then 1 else -1) else 0) := by
  unfold pz nbr
  simp only [Function.update_apply, Pi.zero_apply, zero_add, Fin.ext_iff, eq_comm]

lemma odir_spec [NeZero d] {x : Site d} (hx : ∃ e, x = nbr (0 : Site d) e) :
    nbr (0 : Site d) (odir x) = x := by
  obtain ⟨e, he⟩ := hx
  exact Classical.epsilon_spec (p := fun e => nbr (0 : Site d) e = x) ⟨e, he.symm⟩

lemma ostep_ostate [NeZero d] (hd : 2 ≤ d) {h c : ℕ} (hh : 1 ≤ h) {ω : Marks d} (hω : OGood ω)
    (hc : Alive false h ω c) : ostep (ostate h ω c) = pz hd (ω c).1 := by
  have h0 : 0 < 2 ^ h - 1 := by
    have := Nat.pow_le_pow_right two_pos hh
    omega
  have e : oForest (ostate h ω c) 0 = ostate h ω c ⟨0, h0⟩ := by
    unfold oForest; rw [dite_eq_left h0]
  unfold ostep
  rw [e]
  unfold ostate
  dsimp only
  rw [osub_zero, ite_eq_left hc]
  simp only [Option.elim_some]
  conv_rhs => rw [← odir_spec (hω c).1]
  rw [pz_nbr]

/-- Positions below `v` are within the depth of the position of `v`. -/
lemma pos_bound (_hd : 2 ≤ d) {ω : Marks d} (hω : OGood ω) (v : ℕ) (i : Fin d) :
    ∀ k, |pos ω (osub v k) i - pos ω v i| ≤ (gen k : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k = 0
    · subst hk; simp [osub_zero, gen_zero]
    · have h1 := ih _ (parent_lt hk)
      rw [pos_step ω (osub_ne_zero v hk), parent_osub v hk, mto_gen_parent hk]
      have h2 : |(ω (osub v k)).1 i| ≤ 1 := by
        obtain ⟨e, he⟩ := (hω (osub v k)).1
        rw [he]
        unfold nbr
        simp only [Function.update_apply, Pi.zero_apply, zero_add]
        split
        · split <;> norm_num
        · simp
      have e : pos ω (osub v (parent k)) i + (ω (osub v k)).1 i - pos ω v i
          = (pos ω (osub v (parent k)) i - pos ω v i) + (ω (osub v k)).1 i := by ring
      rw [Pi.add_apply, e]
      push_cast
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

end

/-! ## The law of the marks -/

lemma ae_good {d : ℕ} [NeZero d] (lam r : ℝ) : ∀ᵐ ω ∂marksLaw d lam r 1, OGood (d := d) ω := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have h1 : ∀ᵐ x ∂stepLaw d, ∃ e, x = nbr (0 : Site d) e := by
    rw [ae_iff]
    unfold stepLaw
    rw [ite_eq_left hd]
    simp only [Measure.coe_smul, Pi.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      smul_eq_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => ?_)
    rw [Measure.dirac_apply' _ (Set.to_countable _).measurableSet, Set.indicator_of_notMem]
    exact fun hn => hn ⟨e, rfl⟩
  have h2 : ∀ᵐ b ∂coin01 1, b = true := by
    rw [ae_iff]
    have e : {b : Bool | ¬b = true} = {false} := by
      ext b; simp
    rw [e]
    simp [coin01, coin]
  have h3 : ∀ᵐ m ∂markLaw d lam r 1, (∃ e, m.1 = nbr (0 : Site d) e) ∧ m.2.2.2 = true := by
    unfold markLaw
    refine Filter.Eventually.and (Measure.quasiMeasurePreserving_fst.ae h1) ?_
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun m : Bool × Bool × Bool => m.2.2 = true) ?_
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun m : Bool × Bool => m.2 = true) ?_
    exact Measure.quasiMeasurePreserving_snd.ae (p := fun m : Bool => m = true) h2
  unfold OGood
  rw [ae_all_iff]
  intro k
  have hk : MeasurePreserving (fun ω : Marks d => ω k) (marksLaw d lam r 1) (markLaw d lam r 1) :=
    ⟨measurable_pi_apply k, Measure.infinitePi_map_eval _ k⟩
  exact hk.quasiMeasurePreserving.ae h3

/-- The fresh bits along the leftmost line are all `0` with probability `(1 - s)^h`. -/
lemma line_prob (d h : ℕ) (lam r : ℝ) (hlam : 0 < lam) :
    marksLaw d lam r 1 {ω | ∀ i < h, (ω (2 ^ i - 1)).2.1 = false}
      = ENNReal.ofReal ((1 - sOf lam) ^ h) := by
  have hs0 := (sOf_pos' hlam).le
  have hs1 := (sOf_lt_one' hlam).le
  have hinj : Function.Injective (fun i : ℕ => 2 ^ i - 1) := by
    intro i j e
    have h1 := Nat.one_le_two_pow (n := i)
    have h2 := Nat.one_le_two_pow (n := j)
    exact Nat.pow_right_injective (le_refl 2) (show 2 ^ i = 2 ^ j by simp only at e; omega)
  set A : Set (Mark d) := {m | m.2.1 = false} with hA
  have hAm : MeasurableSet A := (Set.to_countable _).measurableSet
  have e : {ω : Marks d | ∀ i < h, (ω (2 ^ i - 1)).2.1 = false}
      = Set.pi ((Finset.range h).image fun i => 2 ^ i - 1) fun _ => A := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Finset.coe_range,
      Set.forall_mem_image, Set.mem_Iio, hA]
  have h1 : markLaw d lam r 1 A = ENNReal.ofReal (1 - sOf lam) := by
    have e1 : A = Set.univ ×ˢ (({false} : Set Bool) ×ˢ (Set.univ : Set (Bool × Bool))) := by
      ext m; simp [hA]
    have e2 : max 0 (min (sOf lam) 1) = sOf lam := by
      rw [min_eq_left hs1, max_eq_right hs0]
    rw [e1]
    unfold markLaw
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
    unfold coin01 coin
    rw [e2]
    simp
  rw [e]
  unfold marksLaw
  rw [Measure.infinitePi_pi _ (fun _ _ => hAm), Finset.prod_image fun i _ j _ e => hinj e]
  simp only [h1, Finset.prod_const, Finset.card_range]
  rw [ENNReal.ofReal_pow (by linarith)]

/-! ## Assembly -/

lemma walkE_nonneg {S : Type} [Fintype S] (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ) (G : ℤ × ℤ → Prop)
    (Φ : S → ℤ × ℤ → ℝ) (hT : ∀ s t, 0 ≤ T s t) (hΦ : ∀ s x, 0 ≤ Φ s x) :
    ∀ k s x, 0 ≤ walkE T ξ G Φ k s x := by
  classical
  intro k
  induction k with
  | zero =>
      intro s x
      simp only [walkE]
      split
      · exact hΦ _ _
      · exact le_rfl
  | succ k ih =>
      intro s x
      simp only [walkE]
      split
      · exact Finset.sum_nonneg fun t _ => mul_nonneg (hT _ _) (ih _ _)
      · exact le_rfl

set_option maxHeartbeats 1600000 in
theorem manyToOne_of_cut (hV : VStepStmt) (hL : OLumpStmt) (hC : OClassStmt) (hR : OReadStmt)
    (hW : OLawStmt) : ManyToOneStmt := by
  classical
  intro _ lam hlam h hh
  set u : ℝ := 1 - sOf lam with hu
  have hu0 : 0 < u := by rw [hu]; linarith [sOf_lt_one' hlam]
  refine ⟨u ^ h / 8, min (sOf lam) (1 - sOf lam), 1, 2 ^ (h + 1), by positivity,
    lt_min (sOf_pos' hlam) hu0, one_pos, ?_⟩
  intro d hd r hr γ V hP n L q hLdef hL1 x w w' hx hw' hq
  have hd1 : 1 ≤ d := le_trans Nat.one_le_two_pow hd
  have hd2 : 2 ≤ d := le_trans (by
    have := Nat.pow_le_pow_right two_pos (show 1 ≤ h + 1 by omega)
    omega) hd
  have : NeZero d := ⟨by omega⟩
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 hr
    have h2 : min (sOf lam) (1 - sOf lam) ≤ sOf lam := min_le_left _ _
    have h3 : min (sOf lam) (1 - sOf lam) ≤ 1 - sOf lam := min_le_right _ _
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨hγ, heig, hVW, hγi⟩ := hP
  obtain ⟨hlump, _, _⟩ := hL lam hlam h hh d hd r
  have hhd : h ≤ d := by
    have h1 : h + 1 < 2 ^ (h + 1) := Nat.lt_two_pow_self
    omega
  have hhn : h ≤ n := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n / d) := hLdef ▸ hL1
    have h2 : (1 : ℝ) ≤ n / d := by
      by_contra hc
      have h3 := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ n / d by positivity) (not_le.1 hc)
      rw [Real.sqrt_one] at h3
      linarith
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [le_div_iff₀ hdR, one_mul] at h2
    have h4 : d ≤ n := by exact_mod_cast h2
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + h := ⟨n - h, by omega⟩
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  rcases le_or_gt q 0 with hq0 | hq0
  · have : u ^ h / 8 * γ ^ (m + h) * q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hq0
    rw [ENNReal.ofReal_of_nonpos this]
    exact zero_le
  rw [show m + h - h = m by omega] at hq
  -- the chain, on all oriented states
  set y : ℝ × ℝ := w' - proj2 x with hy
  set Gd : ℤ × ℤ → Prop := fun z => nrm (((z.1 : ℝ), (z.2 : ℝ)) - y) ≤ 17 * L with hGd
  set Φ0 : TS (d := d) V → ℤ × ℤ → ℝ :=
    fun _ z => if nrm (((z.1 : ℝ), (z.2 : ℝ)) - y) ≤ L / 2 - h then 1 else 0 with hΦ0
  set U : ℕ → TS (d := d) V → ℤ × ℤ → ℝ :=
    fun j s z => walkE (tiltMat d h lam r γ V) (tiltStep V) Gd Φ0 j s z with hU
  set W : ℕ → OState d h → ℤ × ℤ → ℝ :=
    fun j t z => if ht : 0 < oV V t then oV V t * U j ⟨t, ht⟩ z else 0 with hWdef
  have hoV0 : ∀ t : OState d h, 0 ≤ oV V t := by
    intro t
    unfold oV
    split
    · rename_i ht
      have h1 := (hVW ⟨_, ht⟩).1
      rw [stateWidth_oCanon t ht] at h1
      have : (0 : ℝ) ≤ oW t := by unfold oW; positivity
      linarith
    · exact le_rfl
  have htilt0 : ∀ s t : TS (d := d) V, 0 ≤ tiltMat d h lam r γ V s t := fun s t =>
    div_nonneg (mul_nonneg (oMat_nonneg hlam hd1 hr01 _ _) (hoV0 _))
      (mul_nonneg hγ.le (hoV0 _))
  have hU0 : ∀ j s z, 0 ≤ U j s z := fun j s z =>
    walkE_nonneg _ _ _ _ htilt0 (fun _ _ => by simp only [hΦ0]; split <;> norm_num) _ _ _
  have hW0 : ∀ j t z, 0 ≤ W j t z := fun j t z => by
    simp only [hWdef]
    split
    · exact mul_nonneg (hoV0 _) (hU0 _ _ _)
    · exact le_rfl
  have hrec : ∀ (j : ℕ) (t : OState d h) (z : ℤ × ℤ), IsState (oCanon t) →
      (if Gd z then ∑ t', oMat d h lam r t t' * W j t' (z + ostep t') else 0)
        = γ * W (j + 1) t z := by
    intro j t z ht
    have heigt : (oMat d h lam r).mulVec (oV V) t = γ * oV V t := by
      have e : oV V t = V ⟨_, ht⟩ := by unfold oV; rw [dite_eq_left ht]
      rw [hlump V t ht, heig, e]
      rfl
    by_cases hs : 0 < oV V t
    · have hsum : ∑ t', oMat d h lam r t t' * W j t' (z + ostep t')
          = γ * oV V t * ∑ s' : TS (d := d) V,
              tiltMat d h lam r γ V ⟨t, hs⟩ s' * U j s' (z + tiltStep V s') := by
        rw [Finset.mul_sum]
        symm
        refine Fintype.sum_of_injective (fun s' : TS (d := d) V => s'.1) Subtype.val_injective
          _ _ (fun t' ht' => ?_) (fun s' => ?_)
        · have h0 : ¬ 0 < oV V t' := fun hp => ht' ⟨⟨t', hp⟩, rfl⟩
          simp only [hWdef, dite_eq_right h0, mul_zero]
        · have hne : γ * oV V t ≠ 0 := mul_ne_zero hγ.ne' hs.ne'
          have e : W j s'.1 (z + ostep s'.1) = oV V s'.1 * U j s' (z + tiltStep V s') := by
            simp only [hWdef, dite_eq_left s'.2]
            rfl
          rw [e]
          unfold tiltMat
          rw [← mul_assoc, mul_div_cancel₀ _ hne, mul_assoc]
      have hstep : U (j + 1) ⟨t, hs⟩ z = if Gd z then ∑ s' : TS (d := d) V,
          tiltMat d h lam r γ V ⟨t, hs⟩ s' * U j s' (z + tiltStep V s') else 0 := by
        simp only [hU, walkE]
      have e : W (j + 1) t z = oV V t * U (j + 1) ⟨t, hs⟩ z := by simp only [hWdef, dite_eq_left hs]
      rw [e, hstep, hsum]
      split_ifs <;> ring
    · have h0 : oV V t = 0 := le_antisymm (not_lt.1 hs) (hoV0 t)
      have e : W (j + 1) t z = 0 := by simp only [hWdef, dite_eq_right hs]
      rw [h0, mul_zero] at heigt
      have hz : ∀ t', oMat d h lam r t t' * oV V t' = 0 := fun t' =>
        (Finset.sum_eq_zero_iff_of_nonneg fun t' _ =>
          mul_nonneg (oMat_nonneg hlam hd1 hr01 _ _) (hoV0 _)).1 heigt t' (Finset.mem_univ _)
      rw [e, mul_zero]
      split
      · refine Finset.sum_eq_zero fun t' _ => ?_
        simp only [hWdef]
        split
        · rename_i ht'
          rw [← mul_assoc, hz t', zero_mul]
        · rw [mul_zero]
      · rfl
  -- states of vertices are states
  have hstate : ∀ (ω : Marks d), OGood ω → ∀ v, Alive false h ω v →
      IsState (oCanon (ostate h ω v)) := by
    intro ω hω v hv
    have h1 := (hV d false h ω v (by omega) hd).1.2 hv
    rw [hC d h hh ω hω v]
    unfold vstate at h1
    dsimp only at h1
    rw [ite_eq_left hv] at h1
    split at h1
    · assumption
    · simp at h1
  -- the tree side
  set Pth : ℕ → Marks d → ℕ → Prop :=
    fun k ω v => ∀ i, 1 ≤ i → i ≤ k → Gd (pz hd2 (pos ω (parent^[i] v))) with hPth
  set f : ℕ → Marks d → ℕ → ℝ≥0∞ := fun k ω v =>
    if Alive false h ω v ∧ Pth k ω v then
      ENNReal.ofReal (W (m - k) (ostate h ω v) (pz hd2 (pos ω v))) else 0 with hf
  have hPcongr : ∀ (k v : ℕ) (ω ω' : Marks d), (∀ i ≤ v, ω i = ω' i) →
      (Pth k ω v ↔ Pth k ω' v) := by
    intro k v ω ω' e
    have hle : ∀ i, parent^[i] v ≤ v := by
      intro i
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
          rw [Function.iterate_succ_apply']
          exact le_trans (by unfold parent; omega) ih
    refine forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [mto_pos_congr ω ω' _ fun j hj => e j (hj.trans (hle i))]
  have hfmeas : ∀ k v, Measurable fun ω => f k ω v := by
    intro k v
    set M : ℕ := (Finset.range (2 ^ h)).sup (osub v) with hM
    refine measurable_of_dep (2 * M + 3 + v) _ fun ω ω' e => ?_
    have hM' : ∀ j < 2 ^ h - 1, osub v j ≤ M := fun j hj =>
      Finset.le_sup (f := osub v) (Finset.mem_range.2 (by omega))
    have ev : ∀ i ≤ v, ω i = ω' i := fun i hi => e i (by omega)
    have eo : ostate h ω v = ostate h ω' v := by
      funext j
      have hk := hM' j.val j.isLt
      unfold ostate
      dsimp only
      set k' := osub v j.val
      have e' : ∀ c ≤ 2 * k' + 2, ∀ i ≤ c, ω i = ω' i := fun c hc i hi => e i (by omega)
      have ek := e' k' (by omega)
      simp only [mto_alive_congr h k' ω ω' ek, mto_data_congr h k' ω ω' ek, isNew_congr h k' ω ω' ek,
        mto_alive_congr h (2 * k' + 1) ω ω' (e' _ (by omega)),
        mto_alive_congr h (2 * k' + 2) ω ω' (e' _ le_rfl), ek k' le_rfl]
    simp only [hf, mto_alive_congr h v ω ω' ev, hPcongr k v ω ω' ev, eo, mto_pos_congr ω ω' v ev]
  set A : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω, ∑ v ∈ genSet k, f k ω v ∂marksLaw d lam r 1 with hAdef
  -- one generation
  have hone : ∀ k < m, ∀ v ∈ genSet k,
      ∫⁻ ω, ∑ w : Fin 2, f (k + 1) ω (2 * v + 1 + w.val) ∂marksLaw d lam r 1
        = ENNReal.ofReal γ * ∫⁻ ω, f k ω v ∂marksLaw d lam r 1 := by
    intro k hk v hv
    rw [mem_genSet] at hv
    set ks : List ℕ := List.range' (2 ^ h - 1) (2 ^ h) with hks
    set N : ℕ := 2 ^ (k + h) - 1 with hN
    have hks_gen : ∀ j ∈ ks, gen j = h := by
      intro j hj
      rw [hks, List.mem_range'_1] at hj
      rw [gen_eq_iff, pow_succ]
      have := Nat.one_le_two_pow (n := h)
      omega
    have hnew : ∀ j ∈ ks, N ≤ osub v j := by
      intro j hj
      have h1 := (gen_spec (osub v j)).1
      rw [gen_osub hv, hks_gen j hj] at h1
      omega
    have hvN : v < N := by
      have h1 := (gen_spec v).2
      rw [hv] at h1
      have h2 : 2 ^ (k + 1) ≤ 2 ^ (k + h) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    have hoN : ∀ j < 2 ^ h - 1, osub v j < N := by
      intro j hj
      have hg : gen j < h := by
        by_contra hc
        have h1 := (gen_spec j).1
        have h2 : 2 ^ h ≤ 2 ^ gen j := Nat.pow_le_pow_right two_pos (not_lt.1 hc)
        omega
      have h1 := (gen_spec (osub v j)).2
      rw [gen_osub hv] at h1
      have h2 : 2 ^ (k + gen j + 1) ≤ 2 ^ (k + h) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    set trunc : Marks d → Marks d :=
      fun ω i => if i < N then ω i else (0, false, false, true) with htr
    set H : OState d h × (ℤ × ℤ) → Marks d → ℝ≥0∞ := fun κ ω =>
      if Alive false h (trunc ω) v ∧ Pth k (trunc ω) v ∧ ostate h (trunc ω) v = κ.1
          ∧ pz hd2 (pos (trunc ω) v) = κ.2 then 1 else 0 with hH
    set g : OState d h × (ℤ × ℤ) → OState d h → ℝ := fun κ t' =>
      if Gd κ.2 then W (m - k - 1) t' (κ.2 + ostep t') else 0 with hg
    have hg0 : ∀ κ t', 0 ≤ g κ t' := fun κ t' => by
      simp only [hg]; split
      · exact hW0 _ _ _
      · exact le_rfl
    have hkids0 : ∀ κ F, 0 ≤ oKids (g κ) F := fun κ F =>
      Finset.sum_nonneg fun w _ => by split; exacts [hg0 _ _, le_rfl]
    have htr_dep : ∀ ω ω' : Marks d, (∀ i < N, ω i = ω' i) → trunc ω = trunc ω' := by
      intro ω ω' e
      funext i
      simp only [htr]
      split
      · exact e i ‹_›
      · rfl
    have hHmeas : ∀ κ, Measurable (H κ) := fun κ =>
      measurable_of_dep N _ fun ω ω' e => by simp only [hH, htr_dep ω ω' e]
    have hHind : ∀ κ (ω ω' : Marks d), (∀ i, (∀ j ∈ ks, i ≠ osub v j) → ω i = ω' i) →
        H κ ω = H κ ω' := by
      intro κ ω ω' e
      have : trunc ω = trunc ω' := htr_dep ω ω' fun i hi => e i fun j hj => by
        have := hnew j hj; omega
      simp only [hH, this]
    -- on good marks the truncation is not seen
    have hsee : ∀ ω : Marks d, OGood ω → ∀ κ, H κ ω = if Alive false h ω v ∧ Pth k ω v
        ∧ ostate h ω v = κ.1 ∧ pz hd2 (pos ω v) = κ.2 then 1 else 0 := by
      intro ω hω κ
      have e1 : ∀ i < N, trunc ω i = ω i := fun i hi => by simp only [htr, ite_eq_left hi]
      have e2 : ∀ i ≤ v, trunc ω i = ω i := fun i hi => e1 i (by omega)
      have er : ∀ i, (trunc ω i).2.2.2 = (ω i).2.2.2 := fun i => by
        simp only [htr]
        split
        · rfl
        · exact (hω i).2.symm
      simp only [hH, mto_alive_congr h v _ _ e2, hPcongr k v _ _ e2, mto_pos_congr _ _ v e2,
        ostate_congr hoN _ _ e1 er]
    set key : Marks d → OState d h × (ℤ × ℤ) :=
      fun ω => (ostate h ω v, pz hd2 (pos ω v)) with hkey
    have hpick : ∀ ω : Marks d, OGood ω → ∀ X : OState d h × (ℤ × ℤ) → ℝ≥0∞,
        ∑' κ, H κ ω * X κ
          = if Alive false h ω v ∧ Pth k ω v then X (key ω) else 0 := by
      intro ω hω X
      rw [tsum_eq_single (key ω)]
      · rw [hsee ω hω]
        simp only [hkey, and_true, ite_mul, one_mul, zero_mul]
      · intro κ hκ
        rw [hsee ω hω, ite_eq_right, zero_mul]
        rintro ⟨_, _, h1, h2⟩
        exact hκ (Prod.ext h1.symm h2.symm)
    -- the children, read off the exploration
    have hkids : ∀ᵐ ω ∂marksLaw d lam r 1,
        ∑ w : Fin 2, f (k + 1) ω (2 * v + 1 + w.val)
          = ∑' κ, H κ ω * ENNReal.ofReal
              (oKids (g κ) (oRun (fun j => ocmark (ω (osub v j))) ks (oForest κ.1))) := by
      filter_upwards [ae_good (d := d) lam r] with ω hω
      rw [hpick ω hω]
      have hpar : ∀ w : Fin 2, ∀ i, parent^[i + 1] (2 * v + 1 + w.val) = parent^[i] v := by
        intro w i
        rw [Function.iterate_succ_apply, parent_child]
      have hPc : ∀ w : Fin 2, Pth (k + 1) ω (2 * v + 1 + w.val)
          ↔ Gd (pz hd2 (pos ω v)) ∧ Pth k ω v := by
        intro w
        constructor
        · intro hp
          refine ⟨?_, fun i hi1 hik => ?_⟩
          · have := hp 1 le_rfl (by omega)
            rwa [show (1 : ℕ) = 0 + 1 from rfl, hpar] at this
          · have := hp (i + 1) (by omega) (by omega)
            rwa [hpar] at this
        · rintro ⟨h1, h2⟩ i hi1 hik
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [hpar]
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · simpa using h1
          · exact h2 j hj (by omega)
      by_cases hv' : Alive false h ω v
      swap
      · rw [ite_eq_right (fun hc => hv' hc.1)]
        refine Finset.sum_eq_zero fun w _ => ?_
        simp only [hf]
        rw [ite_eq_right]
        rintro ⟨hc, _⟩
        have := alive_parent h ω (by omega) hc
        rw [parent_child] at this
        exact hv' this
      by_cases hp : Pth k ω v
      swap
      · rw [ite_eq_right (fun hc => hp hc.2)]
        refine Finset.sum_eq_zero fun w _ => ?_
        simp only [hf]
        rw [ite_eq_right]
        rintro ⟨_, hc⟩
        exact hp ((hPc w).1 hc).2
      rw [ite_eq_left ⟨hv', hp⟩]
      unfold oKids
      rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => by split; exacts [hg0 _ _, le_rfl])]
      refine Finset.sum_congr rfl fun w _ => ?_
      obtain ⟨hal, hst⟩ := hR d h hh ω hω v hv' w
      set c : ℕ := 2 * v + 1 + w.val with hc
      set F := oRun (fun j => ocmark (ω (osub v j))) ks (oForest (key ω).1) with hF
      by_cases hac : Alive false h ω c
      swap
      · have h1 : ¬ (F (w.val + 1)).isSome = true := fun h1 => hac (hal.2 h1)
        simp only [hf]
        rw [ite_eq_right h1, ite_eq_right (fun hcc => hac hcc.1), ENNReal.ofReal_zero]
      rw [ite_eq_left (show (F (w.val + 1)).isSome = true from hal.1 hac)]
      have hF' : (fun j : Fin (2 ^ h - 1) => F (subIx w.val j.val)) = ostate h ω c :=
        (hst hac).symm
      have hz : pz hd2 (pos ω c) = pz hd2 (pos ω v) + ostep (ostate h ω c) := by
        rw [ostep_ostate hd2 (by omega) hω hac, pos_step ω (by omega : c ≠ 0), hc, parent_child,
          pz_add]
      rw [hF']
      simp only [hf, hg, hkey]
      by_cases hG : Gd (pz hd2 (pos ω v))
      · rw [ite_eq_left ⟨hac, (hPc w).2 ⟨hG, hp⟩⟩, ite_eq_left hG, hz, Nat.sub_add_eq]
      · rw [ite_eq_right (fun hcc => hG ((hPc w).1 hcc.2).1), ite_eq_right hG, ENNReal.ofReal_zero]
    -- integrate the new marks
    have hint : ∀ κ, ∫⁻ ω, H κ ω * ENNReal.ofReal
          (oKids (g κ) (oRun (fun j => ocmark (ω (osub v j))) ks (oForest κ.1)))
            ∂marksLaw d lam r 1
        = ENNReal.ofReal γ * ∫⁻ ω, H κ ω * ENNReal.ofReal (W (m - k) κ.1 κ.2)
            ∂marksLaw d lam r 1 := by
      intro κ
      have hinj : Function.Injective (osub v) := by
        intro a b e
        have hg' : gen a = gen b := by
          have h1 := gen_osub hv a
          have h2 := gen_osub hv b
          rw [e] at h1
          omega
        unfold osub at e
        rw [hg'] at e
        omega
      rw [hW lam hlam d r hr01 ks List.nodup_range' (osub v) hinj (oForest κ.1) (oKids (g κ))
        (hkids0 κ) (H κ) (hHmeas κ) (hHind κ), lintegral_mul_const _ (hHmeas κ)]
      by_cases hex : ∃ ω : Marks d, OGood ω ∧ H κ ω ≠ 0
      · obtain ⟨ω, hω, h1⟩ := hex
        rw [hsee ω hω] at h1
        have h2 : Alive false h ω v ∧ Pth k ω v ∧ ostate h ω v = κ.1
            ∧ pz hd2 (pos ω v) = κ.2 := by
          by_contra h2
          exact h1 (ite_eq_right h2)
        have hs : IsState (oCanon κ.1) := h2.2.2.1 ▸ hstate ω hω v h2.1
        have e : oExplore lam r (oKids (g κ)) ks (oForest κ.1)
            = γ * W (m - k) κ.1 κ.2 := by
          rw [oExplore_eq_gExplore, hks, ← oMat_mulVec]
          have e1 : m - k = m - k - 1 + 1 := by omega
          conv_rhs => rw [e1]
          rw [← hrec (m - k - 1) κ.1 κ.2 hs]
          simp only [Matrix.mulVec, dotProduct, hg]
          split_ifs
          · rfl
          · simp
        rw [e, ENNReal.ofReal_mul hγ.le]
        ring
      · have h0 : ∫⁻ ω, H κ ω ∂marksLaw d lam r 1 = 0 := by
          rw [lintegral_eq_zero_iff (hHmeas κ)]
          filter_upwards [ae_good (d := d) lam r] with ω hω
          by_contra h1
          exact hex ⟨ω, hω, h1⟩
        rw [h0, zero_mul, zero_mul, mul_zero]
    have hmeas1 : ∀ κ : OState d h × (ℤ × ℤ), Measurable fun ω => H κ ω * ENNReal.ofReal
        (oKids (g κ) (oRun (fun j => ocmark (ω (osub v j))) ks (oForest κ.1))) := by
      intro κ
      refine (hHmeas κ).mul ?_
      refine measurable_of_dep (ks.toFinset.sup (osub v) + 1) _ fun ω ω' e => ?_
      have : ∀ (l : List ℕ) (F : OForest d), (∀ j ∈ l, j ∈ ks) →
          oRun (fun j => ocmark (ω (osub v j))) l F
            = oRun (fun j => ocmark (ω' (osub v j))) l F := by
        intro l
        induction l with
        | nil => intro F _; rfl
        | cons a l ih =>
            intro F hl
            have ha : osub v a ≤ ks.toFinset.sup (osub v) :=
              Finset.le_sup (f := osub v) (List.mem_toFinset.2 (hl a (by simp)))
            unfold oRun
            simp only [List.foldl_cons, e (osub v a) (by omega)]
            exact ih _ fun j hj => hl j (by simp [hj])
      rw [this ks _ fun _ hj => hj]
    have hmeas2 : ∀ κ : OState d h × (ℤ × ℤ),
        Measurable fun ω => H κ ω * ENNReal.ofReal (W (m - k) κ.1 κ.2) := fun κ =>
      (hHmeas κ).mul_const _
    rw [lintegral_congr_ae hkids, lintegral_tsum fun κ => (hmeas1 κ).aemeasurable]
    simp only [hint]
    rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun κ => (hmeas2 κ).aemeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good (d := d) lam r] with ω hω
    rw [hpick ω hω]
  have hA : ∀ k < m, A (k + 1) = ENNReal.ofReal γ * A k := by
    intro k hk
    have e : A (k + 1) = ∑ v ∈ genSet k,
        ∫⁻ ω, ∑ w : Fin 2, f (k + 1) ω (2 * v + 1 + w.val) ∂marksLaw d lam r 1 := by
      simp only [hAdef]
      rw [← lintegral_finsetSum _ fun v _ =>
        Finset.measurable_sum _ fun w _ => hfmeas (k + 1) _]
      exact lintegral_congr fun ω => sum_genSet_succ _ _
    rw [e, Finset.sum_congr rfl (hone k hk)]
    simp only [hAdef]
    rw [← Finset.mul_sum, lintegral_finsetSum _ fun v _ => hfmeas k v]
  have hAm : ∀ k ≤ m, A k = ENNReal.ofReal γ ^ k * A 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [hA k (by omega), ih (by omega), pow_succ']
        ring
  -- the root
  have hA0 : ENNReal.ofReal (q / 2) * ENNReal.ofReal (u ^ h) ≤ A 0 := by
    set E : Set (Marks d) := {ω | ∀ i < h, (ω (2 ^ i - 1)).2.1 = false} with hE
    have hEm : MeasurableSet E := by
      have : E = ⋂ i ∈ Finset.range h, {ω : Marks d | (ω (2 ^ i - 1)).2.1 = false} := by
        ext ω; simp [hE]
      rw [this]
      exact Finset.measurableSet_biInter _ fun i _ => measurableSet_eq_fun
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _))) measurable_const
    rw [hu, ← line_prob d h lam r hlam, ← hE, ← lintegral_indicator_const hEm]
    simp only [hAdef]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_good (d := d) lam r] with ω hω
    by_cases hωE : ω ∈ E
    swap
    · rw [Set.indicator_of_notMem hωE]; exact zero_le
    rw [Set.indicator_of_mem hωE]
    have hline : ∀ i ≤ h, Alive false h ω (2 ^ i - 1) := by
      intro i
      induction i with
      | zero => intro _; exact alive_zero _ _
      | succ i ih =>
          intro hi
          have h1 := Nat.one_le_two_pow (n := i)
          have h2 : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
          set c : ℕ := 2 ^ (i + 1) - 1 with hc
          have hc0 : c ≠ 0 := by omega
          have hpc : parent c = 2 ^ i - 1 := by unfold parent; omega
          have hch : childNo c = 0 := by unfold childNo; omega
          have ha := ih (by omega)
          unfold Alive at ha ⊢
          rw [data]
          dsimp only
          rw [dite_eq_right hc0, hpc, ha, hch, (hω c).2, hωE i (by omega)]
          simp
    have h1h := Nat.one_le_two_pow (n := h - 1)
    have h2h : (2 : ℕ) ^ h = 2 * 2 ^ (h - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    set j0 : ℕ := 2 ^ (h - 1) - 1 with hj0
    have hj0lt : j0 < 2 ^ h - 1 := by
      have : 2 ^ 1 ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    have hs := hstate ω hω 0 (alive_zero _ _)
    have hW1 : (1 : ℝ) ≤ oW (ostate h ω 0) := by
      have hgj : gen j0 = h - 1 := by
        rw [gen_eq_iff, pow_succ]
        omega
      have hkid : Alive false h ω (2 * j0 + 1) := by
        have e : 2 * j0 + 1 = 2 ^ h - 1 := by omega
        rw [e]
        exact hline h le_rfl
      have hent : ∃ n, ostate h ω 0 ⟨j0, hj0lt⟩ = some n ∧ n.2.2.2.2.1 = true := by
        have e : osub 0 j0 = j0 := by simp [osub]
        have ha : Alive false h ω j0 := hline (h - 1) (by omega)
        unfold ostate
        simp only [e, ite_eq_left ha]
        exact ⟨_, rfl, by simpa using hkid⟩
      obtain ⟨nd, hnd, hk1⟩ := hent
      unfold oW
      have : 1 ≤ ∑ k : Fin (2 ^ h - 1), if gen k.val = h - 1 then
          (ostate h ω 0 k).elim 0 (fun n => n.2.2.2.2.1.toNat + n.2.2.2.2.2.toNat) else 0 := by
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨j0, hj0lt⟩ : Fin (2 ^ h - 1))))
        rw [ite_eq_left hgj, hnd]
        simp only [Option.elim_some, hk1, Bool.toNat_true]
        omega
      exact_mod_cast this
    have hV2 : 1 / 2 ≤ oV V (ostate h ω 0) := by
      have h1 := (hVW ⟨_, hs⟩).1
      rw [stateWidth_oCanon _ hs] at h1
      have e : oV V (ostate h ω 0) = V ⟨_, hs⟩ := by unfold oV; rw [dite_eq_left hs]
      rw [e]
      linarith
    have hpos : 0 < oV V (ostate h ω 0) := lt_of_lt_of_le (by norm_num) hV2
    have h0 : f 0 ω 0 = ENNReal.ofReal (W m (ostate h ω 0) 0) := by
      have hP0 : Pth 0 ω 0 := fun i hi1 hi0 => by omega
      have e : pz hd2 (pos ω 0) = 0 := by
        rw [pos]
        rfl
      simp only [hf, ite_eq_left (And.intro (alive_zero (d := d) h ω) hP0), e, Nat.sub_zero]
    have hg0 : genSet 0 = {0} := rfl
    rw [hg0, Finset.sum_singleton, h0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : W m (ostate h ω 0) 0 = oV V (ostate h ω 0) * U m ⟨_, hpos⟩ 0 := by
      simp only [hWdef, dite_eq_left hpos]
    have h1 : q ≤ U m ⟨_, hpos⟩ 0 := hq ⟨_, hpos⟩
    rw [e]
    have := mul_le_mul hV2 h1 hq0.le (hoV0 _)
    linarith
  -- the count in the generation `m + h`
  set cnt : Marks d → Finset ℕ := fun ω => (genSet (m + h)).filter fun k =>
    Alive false h ω k ∧ nrm (proj2 (x + pos ω k) - w') ≤ L ∧
      ∀ i ≤ m + h, nrm (proj2 (x + pos ω (parent^[i] k)) - w) ≤ 27 * L with hcnt
  have hfinal : A m ≤ 2 * ∫⁻ ω, ((cnt ω).card : ℝ≥0∞) ∂marksLaw d lam r 1 := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    simp only [hAdef]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_good (d := d) lam r] with ω hω
    set D : ℕ → Finset ℕ := fun v => (genSet h).filter fun k =>
      Alive false h ω (osub v k) ∧ Alive false h ω v ∧ Pth m ω v ∧
        nrm ((((pz hd2 (pos ω v)).1 : ℝ), ((pz hd2 (pos ω v)).2 : ℝ)) - y) ≤ L / 2 - h
          ∧ Gd (pz hd2 (pos ω v)) with hD
    have hterm : ∀ v ∈ genSet m, f m ω v ≤ 2 * ((D v).card : ℝ≥0∞) := by
      intro v _
      simp only [hf, Nat.sub_self]
      split
      swap
      · exact zero_le
      rename_i hv
      set z := pz hd2 (pos ω v) with hz
      have hs := hstate ω hω v hv.1
      by_cases hok : nrm (((z.1 : ℝ), (z.2 : ℝ)) - y) ≤ L / 2 - h ∧ Gd z
      swap
      · have : W 0 (ostate h ω v) z = 0 := by
          simp only [hWdef]
          split
          swap
          · rfl
          rename_i ht
          have : U 0 ⟨_, ht⟩ z = 0 := by
            simp only [hU, hΦ0, walkE]
            split_ifs with h1 h2
            · exact absurd ⟨h2, h1⟩ hok
            · rfl
            · rfl
          rw [this, mul_zero]
        rw [this, ENNReal.ofReal_zero]
        exact zero_le
      have hWle : W 0 (ostate h ω v) z ≤ oV V (ostate h ω v) := by
        simp only [hWdef]
        split
        swap
        · exact hoV0 _
        rename_i ht
        refine mul_le_of_le_one_right (hoV0 _) ?_
        simp only [hU, hΦ0, walkE]
        split_ifs <;> norm_num
      have hVle : oV V (ostate h ω v) ≤ 2 * oW (ostate h ω v) := by
        have h1 := (hVW ⟨_, hs⟩).2
        rw [stateWidth_oCanon _ hs] at h1
        have e : oV V (ostate h ω v) = V ⟨_, hs⟩ := by unfold oV; rw [dite_eq_left hs]
        rw [e]; exact h1
      have hcard : oW (ostate h ω v) ≤ (D v).card := by
        have h1h : (2 : ℕ) ^ h = 2 * 2 ^ (h - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        have e1 : (D v).card = ∑ j ∈ genSet (h - 1), ∑ w : Fin 2,
            (if Alive false h ω (osub v (2 * j + 1 + w.val)) then 1 else 0) := by
          have e0 : D v = (genSet h).filter fun k => Alive false h ω (osub v k) := by
            refine Finset.filter_congr fun k _ => ?_
            exact ⟨fun hc => hc.1, fun hc => ⟨hc, hv.1, hv.2, hok.1, hok.2⟩⟩
          rw [e0, Finset.card_filter]
          have e2 : genSet h = genSet (h - 1 + 1) := by
            congr 1
            omega
          rw [e2, sum_genSet_succ]
        set a : ℕ → ℕ := fun j => if gen j = h - 1 then
          (oForest (ostate h ω v) j).elim 0 (fun n => n.2.2.2.2.1.toNat + n.2.2.2.2.2.toNat)
            else 0 with ha
        have e3 : (∑ k : Fin (2 ^ h - 1), if gen k.val = h - 1 then
            (ostate h ω v k).elim 0 (fun n => n.2.2.2.2.1.toNat + n.2.2.2.2.2.toNat) else 0)
              = ∑ j ∈ genSet (h - 1), a j := by
          have e4 : ∀ k : Fin (2 ^ h - 1), (if gen k.val = h - 1 then
              (ostate h ω v k).elim 0 (fun n => n.2.2.2.2.1.toNat + n.2.2.2.2.2.toNat) else 0)
                = a k.val := by
            intro k
            have : oForest (ostate h ω v) k.val = ostate h ω v k := by simp [oForest, k.isLt]
            simp only [ha, this]
          rw [Finset.sum_congr rfl fun k _ => e4 k, Fin.sum_univ_eq_sum_range a]
          have e5 : genSet (h - 1) ⊆ Finset.range (2 ^ h - 1) := by
            intro j hj
            unfold genSet at hj
            rw [Finset.mem_Ico, show h - 1 + 1 = h by omega] at hj
            exact Finset.mem_range.2 hj.2
          refine (Finset.sum_subset e5 fun j _ hj => ?_).symm
          rw [mem_genSet] at hj
          simp only [ha, ite_eq_right hj]
        have e6 : ∀ j ∈ genSet (h - 1), a j ≤ ∑ w : Fin 2,
            (if Alive false h ω (osub v (2 * j + 1 + w.val)) then 1 else 0) := by
          intro j hj
          rw [mem_genSet] at hj
          have hjlt : j < 2 ^ h - 1 := by
            have := (gen_spec j).2
            rw [hj, show h - 1 + 1 = h by omega] at this
            omega
          have e7 : oForest (ostate h ω v) j = ostate h ω v ⟨j, hjlt⟩ := by
            unfold oForest; rw [dite_eq_left hjlt]
          simp only [ha, ite_eq_left hj, e7, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
          rw [show 2 * j + 1 + 0 = 2 * j + 1 from rfl]
          have c1 := osub_child v j 0
          have c2 := osub_child v j 1
          simp only [Fin.val_zero, Fin.val_one, add_zero] at c1 c2
          unfold ostate
          dsimp only
          split
          swap
          · simp
          simp only [Option.elim_some, c1, c2, show 2 * osub v j + 1 + 1 = 2 * osub v j + 2 from rfl,
            show 2 * j + 1 + 1 = 2 * j + 2 from rfl]
          refine add_le_add ?_ ?_ <;> split_ifs <;> simp_all
        have e8 : (∑ k : Fin (2 ^ h - 1), if gen k.val = h - 1 then
            (ostate h ω v k).elim 0 (fun n => n.2.2.2.2.1.toNat + n.2.2.2.2.2.toNat) else 0)
              ≤ (D v).card := by
          rw [e3, e1]
          exact Finset.sum_le_sum e6
        unfold oW
        exact_mod_cast e8
      calc ENNReal.ofReal (W 0 (ostate h ω v) z)
          ≤ ENNReal.ofReal (2 * (D v).card) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = 2 * ((D v).card : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    -- the descendants counted are good vertices, each once
    have hsum : ∑ v ∈ genSet m, (D v).card ≤ (cnt ω).card := by
      have hinj : ∀ v ∈ genSet m, Set.InjOn (osub v) (D v) := by
        intro v hv a ha b hb e
        rw [mem_genSet] at hv
        have ga := (mem_genSet _ _).1 (Finset.mem_filter.1 ha).1
        have gb := (mem_genSet _ _).1 (Finset.mem_filter.1 hb).1
        unfold osub at e
        rw [ga, gb] at e
        omega
      have hdisj : (genSet m : Set ℕ).PairwiseDisjoint fun v => (D v).image (osub v) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro c hca hcb
        obtain ⟨i, hi, e1⟩ := Finset.mem_image.1 hca
        obtain ⟨j, hj, e2⟩ := Finset.mem_image.1 hcb
        have gi := (mem_genSet _ _).1 (Finset.mem_filter.1 hi).1
        have gj := (mem_genSet _ _).1 (Finset.mem_filter.1 hj).1
        exact hab (by rw [← parent_iter_osub_top (v := a) gi, e1, ← e2,
          parent_iter_osub_top gj])
      rw [← Finset.sum_congr rfl fun v hv => Finset.card_image_of_injOn (hinj v hv),
        ← Finset.card_biUnion hdisj]
      refine Finset.card_le_card fun c hc => ?_
      obtain ⟨v, hv, hc⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
      rw [mem_genSet] at hv
      obtain ⟨hkg, hac, hav, hpth, hend, hG⟩ := Finset.mem_filter.1 hk
      rw [mem_genSet] at hkg
      set z := pz hd2 (pos ω v) with hz
      -- descendants of `v` stay within `h` of it
      have hnear : ∀ i ≤ h, nrm (proj2 (x + pos ω (parent^[i] (osub v k))) - w') ≤ L / 2 := by
        intro i hi
        obtain ⟨h1, h2⟩ := parent_iter_osub v k i (by omega)
        set k' := parent^[i] k with hk'
        have hb : ∀ a : Fin d, |((pos ω (osub v k') a : ℝ)) - (pos ω v a : ℝ)| ≤ h := by
          intro a
          have := pos_bound hd2 hω v a k'
          have hle : (gen k' : ℤ) ≤ h := by omega
          exact_mod_cast le_trans this hle
        have e : proj2 (x + pos ω (parent^[i] (osub v k))) - w'
            = ((((z.1 : ℝ), (z.2 : ℝ)) - y))
              + ((((pz hd2 (pos ω (osub v k'))).1 : ℝ) - z.1),
                  (((pz hd2 (pos ω (osub v k'))).2 : ℝ) - z.2)) := by
          rw [h1, proj2_add_pz hd2, hy]
          ext <;> simp <;> ring
        rw [e]
        have hnz := hend
        unfold nrm at hnz ⊢
        have b0 := hb ⟨0, by omega⟩
        have b1 := hb ⟨1, by omega⟩
        refine max_le ?_ ?_
        · refine le_trans (abs_add_le _ _) ?_
          have := le_trans (le_max_left _ _) hnz
          have b : |((pz hd2 (pos ω (osub v k'))).1 : ℝ) - z.1| ≤ h := b0
          simp only at this ⊢
          linarith
        · refine le_trans (abs_add_le _ _) ?_
          have := le_trans (le_max_right _ _) hnz
          have b : |((pz hd2 (pos ω (osub v k'))).2 : ℝ) - z.2| ≤ h := b1
          simp only at this ⊢
          linarith
      have htri : ∀ a b c : ℝ × ℝ, nrm (a - c) ≤ nrm (a - b) + nrm (b - c) := by
        intro a b c
        unfold nrm
        refine max_le ?_ ?_
        · refine le_trans (abs_sub_le _ b.1 _) (add_le_add (le_max_left _ _) (le_max_left _ _))
        · refine le_trans (abs_sub_le _ b.2 _) (add_le_add (le_max_right _ _) (le_max_right _ _))
      refine Finset.mem_filter.2 ⟨?_, hac, ?_, fun i hi => ?_⟩
      · rw [mem_genSet, gen_osub hv, hkg]
      · have := hnear 0 (Nat.zero_le _)
        simp only [Function.iterate_zero, id_eq] at this
        linarith
      · rcases le_or_gt i h with hih | hih
        · have h1 := hnear i hih
          have h2 := htri (proj2 (x + pos ω (parent^[i] (osub v k)))) w' w
          linarith
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + h := ⟨i - h, by omega⟩
          rw [Function.iterate_add_apply, parent_iter_osub_top hkg]
          have h1 : Gd (pz hd2 (pos ω (parent^[j] v))) := hpth j (by omega) (by omega)
          have e : proj2 (x + pos ω (parent^[j] v)) - w'
              = (((pz hd2 (pos ω (parent^[j] v))).1 : ℝ),
                  ((pz hd2 (pos ω (parent^[j] v))).2 : ℝ)) - y := by
            rw [proj2_add_pz hd2, hy]
            abel
          have h2 := htri (proj2 (x + pos ω (parent^[j] v))) w' w
          rw [e] at h2
          simp only [hGd] at h1
          linarith
    calc ∑ v ∈ genSet m, f m ω v
        ≤ ∑ v ∈ genSet m, 2 * ((D v).card : ℝ≥0∞) := Finset.sum_le_sum hterm
      _ = 2 * ((∑ v ∈ genSet m, (D v).card : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ 2 * ((cnt ω).card : ℝ≥0∞) := by gcongr
  -- conclusion
  have hchain : ENNReal.ofReal (γ ^ m * (q / 2 * u ^ h))
      ≤ 2 * ∫⁻ ω, ((cnt ω).card : ℝ≥0∞) ∂marksLaw d lam r 1 := by
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_right hA0 (ENNReal.ofReal γ ^ m))
      (le_trans (le_of_eq (hAm m le_rfl).symm) hfinal))
    rw [ENNReal.ofReal_mul (pow_nonneg hγ.le _), ENNReal.ofReal_pow hγ.le,
      ENNReal.ofReal_mul (by positivity)]
  have hle : u ^ h / 8 * γ ^ (m + h) * q ≤ γ ^ m * (q / 2 * u ^ h) / 2 := by
    have h1 := (hγi h (by omega)).2
    have h2 : 0 ≤ u ^ h * γ ^ m * q := by
      have := hγ.le
      positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    rw [pow_add]
    linear_combination h3 / 8
  show _ ≤ ∫⁻ ω, ((cnt ω).card : ℝ≥0∞) ∂marksLaw d lam r 1
  refine le_trans (ENNReal.ofReal_le_ofReal hle) ?_
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine ENNReal.div_le_of_le_mul ?_
  exact hchain.trans_eq (mul_comm _ _)

end ArwHighDim.Seeded
