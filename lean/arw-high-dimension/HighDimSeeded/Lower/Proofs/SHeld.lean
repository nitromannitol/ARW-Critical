/-
A late delivery with a set held is at most a constant times a late delivery with nothing held
(o.306-318, the first claim of `rel:lem:late`).

The release up to the depth `b₀` is read as a tree, and there the bit is required at every delivery
to the held set, which makes the held run and the free run give the
same pending deliveries. From the
depth `b₀` on the instructions are fresh, and there holding nothing gives more deliveries.
-/
import HighDimSeeded.Lower.Pieces3
import HighDimSeeded.Lower.Cuts.Redirect
import HighDimSeeded.Lower.Cuts.Interp
import HighDimSeeded.Lower.Proofs.Shared.RunTree
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw
import HighDimSeeded.Lower.Proofs.Shared.ReleaseFib
import HighDimSeeded.Lower.Proofs.Shared.OneDelivery
import HighDimSeeded.Lower.Proofs.FixedFresh
import HighDimSeeded.Lower.Proofs.RunLocal
import HighDimSeeded.Lower.Proofs.Shift
import HighDimSeeded.Lower.Proofs.HeldState
import HighDimSeeded.Lower.Proofs.HeldRead
import HighDimSeeded.Lower.Proofs.Fresh
import HighDimSeeded.Lower.Proofs.Meas
import HighDimSeeded.Lower.Proofs.Rows
import HighDimSeeded.Lower.Proofs.Shared.LevelList
import HighDimSeeded.Lower.Proofs.Shared.DeliveryHistory
import HighDimSeeded.Lower.Proofs.Shared.ContEnds
import HighDimSeeded.Proofs.LeastW
import HighDimSeeded.Proofs.Shared.Counts

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open LowerCut (cutI measurable_cutI)

open LowerCut

/-! ## The held run and the free run on a tree -/

section Tree
variable {V : Type} [DecidableEq V] {b : ℕ}

/-- The free run has a sleeper where the held run has an awake particle at
a held site; elsewhere the
two agree. The free run has at most one particle at a site, asleep. -/
def SHeldSim (S : Finset V) (c c' : Conf V) : Prop :=
  ∀ y, (c' y = none ∨ c' y = some 0) ∧ (c y = c' y ∨ y ∈ S ∧ c y = some 1 ∧ c' y = none)

/-- Require the bit at every address whose site is held. -/
private def force (π : List (Fin 2) → V) (S : Finset V) (D : LowerCut.Node b → NodeDatum) (w
    : LowerCut.Node b) :
    NodeDatum :=
  if π w.1 ∈ S then (true, (D w).2) else D w

private lemma sim_update {S : Finset V} {c c' : Conf V} (h : SHeldSim S c c') (y : V)
    {v v' : Option ℕ}
    (h1 : v' = none ∨ v' = some 0) (h2 : v = v' ∨ y ∈ S ∧ v = some 1 ∧ v' = none) :
    SHeldSim S (Function.update c y v) (Function.update c' y v') := by
  intro x
  by_cases hx : x = y
  · subst hx
    simpa only [Function.update_self] using ⟨h1, h2⟩
  · simpa only [Function.update_of_ne hx] using h x

private lemma deliver_sim (π : List (Fin 2) → V) (S : Finset V) (D : LowerCut.Node b → NodeDatum)
    (w : List (Fin 2)) (hw : w.length ≤ b) (q q' : Conf V × List (List (Fin 2)))
    (h : SHeldSim S q.1 q'.1) (h2 : q'.2 = q.2) :
    SHeldSim S (runDeliver π S (extD D) q w).1 (runDeliver π ∅ (extD (force π S D)) q' w).1 ∧
      (runDeliver π ∅ (extD (force π S D)) q' w).2 = (runDeliver π S (extD D) q w).2 := by
  have e : extD D w = D ⟨w, hw⟩ := dite_eq_left hw
  have e' : extD (force π S D) w = force π S D ⟨w, hw⟩ := dite_eq_left hw
  unfold runDeliver
  rw [ite_eq_right (Finset.notMem_empty (π w))]
  by_cases hS : π w ∈ S
  · have f : extD (force π S D) w = (true, (D ⟨w, hw⟩).2) := e'.trans (ite_eq_left hS)
    rw [ite_eq_left hS, e, f]
    refine ⟨sim_update h _ (Or.inl rfl) (Or.inr ⟨hS, rfl, rfl⟩), ?_⟩
    have k : (1 + (if q'.1 (π w) = none then 1 else 0) - if true = true then 1 else 0)
        = (if q.1 (π w) = some 0 then 0 else 1 : ℕ) := by
      rcases h (π w) with ⟨h1, h3 | ⟨-, h3, h4⟩⟩
      · rcases h1 with h1 | h1 <;> simp [h3, h1]
      · simp [h3, h4]
    change q'.2 ++ runKids w (D ⟨w, hw⟩) _ = q.2 ++ runKids w (D ⟨w, hw⟩) _
    rw [h2, k]
  · have f : extD (force π S D) w = D ⟨w, hw⟩ := e'.trans (ite_eq_right hS)
    rw [ite_eq_right hS, e, f]
    have hq : q.1 (π w) = q'.1 (π w) := (h (π w)).2.resolve_right fun hc => hS hc.1
    refine ⟨sim_update h _ ?_ (Or.inl rfl), ?_⟩
    · cases (D ⟨w, hw⟩).1 <;> simp
    · change q'.2 ++ _ = q.2 ++ _
      rw [h2, hq]

private lemma fold_sim (π : List (Fin 2) → V) (S : Finset V) (D : LowerCut.Node b → NodeDatum)
    (l : List (List (Fin 2))) (hl : ∀ w ∈ l, w.length ≤ b) (q q' : Conf V × List (List (Fin 2)))
    (h : SHeldSim S q.1 q'.1) (h2 : q'.2 = q.2) :
    SHeldSim S (l.foldl (runDeliver π S (extD D)) q).1
        (l.foldl (runDeliver π ∅ (extD (force π S D))) q').1 ∧
      (l.foldl (runDeliver π ∅ (extD (force π S D))) q').2
        = (l.foldl (runDeliver π S (extD D)) q).2 := by
  induction l generalizing q q' with
  | nil => exact ⟨h, h2⟩
  | cons w l ih =>
    have h3 := deliver_sim π S D w (hl w List.mem_cons_self) q q' h h2
    exact ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)) _ _ h3.1 h3.2

private lemma level_sim (π : List (Fin 2) → V) (S : Finset V) (D : LowerCut.Node b → NodeDatum)
    (j : V)
    (hπ : π [] = j) (hj : j ∉ S) (E : Finset V) (hE : E ⊆ insert j S) (a : V → Bool) (k : ℕ)
    (hk : k + 1 ≤ b) :
    SHeldSim S (runLevels π S (extD D) (hitV E a) k).1
        (runLevels π ∅ (extD (force π S D)) (hitV {j} fun y => a y || decide (y ∈ E)) k).1 ∧
      (runLevels π ∅ (extD (force π S D)) (hitV {j} fun y => a y || decide (y ∈ E)) k).2
        = (runLevels π S (extD D) (hitV E a) k).2 := by
  induction k with
  | zero =>
    have h0 : ([] : List (Fin 2)).length ≤ b := Nat.zero_le _
    have e : extD D [] = D ⟨[], h0⟩ := dite_eq_left h0
    have e' : extD (force π S D) [] = D ⟨[], h0⟩ :=
      (dite_eq_left h0).trans (ite_eq_right (by rw [hπ]; exact hj))
    unfold runLevels
    rw [e, e', hπ]
    refine ⟨fun y => ?_, rfl⟩
    by_cases hy : y = j
    · subst hy
      simp only [Function.update_self]
      refine ⟨?_, by simp⟩
      cases (D ⟨[], h0⟩).1 <;> simp
    · simp only [Function.update_of_ne hy, hitV, Finset.mem_singleton, ite_eq_right hy]
      by_cases hyE : y ∈ E
      · have hyS : y ∈ S := (Finset.mem_insert.1 (hE hyE)).resolve_left hy
        simp [hyE, hyS]
      · simp only [ite_eq_right hyE, decide_eq_false hyE, Bool.or_false]
        refine ⟨?_, by simp⟩
        cases a y <;> simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hl : ∀ w ∈ (runLevels π S (extD D) (hitV E a) k).2, w.length ≤ b := fun w hw => by
      rw [runLevels_length π S (extD D) (hitV E a) k w hw]; omega
    unfold runLevels
    dsimp only
    rw [h2]
    exact fold_sim π S D _ hl (_, []) (_, []) h1 rfl

end Tree

/-! ## The cost of requiring the bits -/

private lemma force_le {ι : Type*} [Fintype ι] {s p : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (A : ι → Prop) [DecidablePred A] (G : (ι → NodeDatum) → ℝ≥0∞) :
    ∫⁻ D, G (fun w => if A w then (true, (D w).2) else D w)
        ∂(Measure.pi fun _ : ι => (coin s).prod (Measure.pi fun _ : Fin 2 => coin01 p))
      ≤ (ENNReal.ofReal s)⁻¹ ^ Fintype.card ι *
        ∫⁻ D, G D
            ∂(Measure.pi fun _ : ι => (coin s).prod (Measure.pi fun _ : Fin 2 => coin01 p)) := by
  classical
  have := TreeLaw.isProbabilityMeasure_coin (Set.Ioo_subset_Icc_self hs)
  set ν : Measure NodeDatum := (coin s).prod (Measure.pi fun _ : Fin 2 => coin01 p) with hν
  set g : ι → NodeDatum → NodeDatum := fun w c => if A w then (true, c.2) else c with hg
  have hgm : ∀ w, Measurable (g w) := fun w => measurable_of_finite _
  set c : ℝ≥0∞ := (ENNReal.ofReal s)⁻¹ with hc
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs.1).ne'
  have h1c : 1 ≤ c := ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 hs.2.le)
  have hsing : ∀ w z, (ν.map (g w)) {z} ≤ c * ν {z} := by
    intro w z
    by_cases hw : A w
    swap
    · have : g w = id := funext fun x => ite_eq_right hw
      rw [this, Measure.map_id]
      exact le_mul_of_one_le_left' h1c
    rw [Measure.map_apply (hgm w) (measurableSet_singleton z)]
    set P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 => coin01 p with hP
    have hsub : g w ⁻¹' {z} ⊆ Set.univ ×ˢ {z.2} := by
      intro x hx
      have : g w x = z := hx
      rw [hg] at this
      simp only [ite_eq_left hw] at this
      have h2 := congrArg Prod.snd this
      exact ⟨Set.mem_univ _, h2⟩
    by_cases hz : z.1 = true
    swap
    · have : g w ⁻¹' {z} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => hz ?_
        have : g w x = z := hx
        rw [hg] at this
        simp only [ite_eq_left hw] at this
        exact (congrArg Prod.fst this).symm
      rw [this, measure_empty]
      exact zero_le
    have e : ({z} : Set NodeDatum) = {true} ×ˢ {z.2} := by
      rw [Set.singleton_prod_singleton, ← hz]
    have hz' : ν {z} = ENNReal.ofReal s * P {z.2} := by
      rw [e, hν, Measure.prod_prod]
      congr 1
      simp [coin]
    calc ν (g w ⁻¹' {z}) ≤ ν (Set.univ ×ˢ {z.2}) := measure_mono hsub
      _ = P {z.2} := by rw [hν, Measure.prod_prod, measure_univ, one_mul]
      _ = c * ν {z} := by
        rw [hz', hc, ← mul_assoc, ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top, one_mul]
  have : ∀ w, IsProbabilityMeasure (ν.map (g w)) := fun w =>
    (Measure.isProbabilityMeasure_map_iff (hgm w).aemeasurable).2 inferInstance
  have hmap : (Measure.pi fun _ : ι => ν).map (fun D w => g w (D w))
      = Measure.pi fun w => ν.map (g w) :=
    Measure.pi_map_pi fun w => (hgm w).aemeasurable
  have e : ∫⁻ D, G (fun w => g w (D w)) ∂(Measure.pi fun _ : ι => ν)
      = ∫⁻ D, G D ∂(Measure.pi fun w => ν.map (g w)) := by
    rw [← hmap, lintegral_map (measurable_of_finite _) (measurable_of_finite _)]
  change ∫⁻ D, G (fun w => g w (D w)) ∂(Measure.pi fun _ : ι => ν) ≤ _
  rw [e, lintegral_fintype, lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum fun D _ => ?_
  rw [mul_left_comm]
  gcongr
  rw [Measure.pi_singleton, Measure.pi_singleton, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun w _ => hsing w (D w)

/-! ## The continuation on fresh stacks -/

variable {d n : ℕ}

/-- One generation. -/
private noncomputable def genW (H : Set (Torus d n)) (κ : KEnvV (Torus d n) d)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) :
    (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) :=
  q.2.foldl (deliverW tstep κ H) (q.1, [])

/-- `x` receives a delivery in the continuation from `c` with `l` pending, `H` held. -/
private def Hit (H : Set (Torus d n)) (x : Torus d n) (c : Conf (Torus d n))
    (l : List (Torus d n)) : Set (Ins d n) :=
  {i | ∃ k, x ∈ ((genW H (envOf i))^[k] ((c, fun _ => 0), l)).2}

/-- `x` receives a delivery at a depth `≥ b₀` of the release of `j` from `c`. -/
private def Lat (H : Set (Torus d n)) (j x : Torus d n) (b₀ : ℕ) (c : Conf (Torus d n)) :
    Set (Ins d n) :=
  {i | ∃ k, b₀ ≤ k ∧ x ∈ (levelW tstep (envOf i) H j (c, fun _ => 0) k).2}

private lemma levelW_shift (H : Set (Torus d n)) (κ : KEnvV (Torus d n) d) (j : Torus d n)
    (c : Conf (Torus d n)) (m : Torus d n → ℕ) (k : ℕ) :
    levelW tstep κ H j (c, m) k
      = (((levelW tstep (envOf (shiftK κ m)) H j (c, fun _ => 0) k).1.1,
          m + (levelW tstep (envOf (shiftK κ m)) H j (c, fun _ => 0) k).1.2),
        (levelW tstep (envOf (shiftK κ m)) H j (c, fun _ => 0) k).2) :=
  ShiftStmt_holds (Torus d n) d tstep κ H j c m (fun _ => false) k

private lemma levelW_ins (H : Set (Torus d n)) (κ : KEnvV (Torus d n) d) (j : Torus d n)
    (c : Conf (Torus d n)) (k : ℕ) :
    levelW tstep κ H j (c, fun _ => 0) k
      = levelW tstep (envOf (insOf κ)) H j (c, fun _ => 0) k := by
  rw [levelW_shift H κ j c (fun _ => 0) k]
  have : shiftK κ (fun _ => 0) = insOf κ := by
    unfold shiftK insOf; simp
  rw [this]
  have : ((fun _ => 0 : Torus d n → ℕ)
      + (levelW tstep (envOf (insOf κ)) H j (c, fun _ => 0) k).1.2)
      = (levelW tstep (envOf (insOf κ)) H j (c, fun _ => 0) k).1.2 := zero_add _
  rw [this]

private lemma iter_counts (H : Set (Torus d n)) (k : ℕ) :
    ∀ (κ : KEnvV (Torus d n) d) (c : Conf (Torus d n)) (m : Torus d n → ℕ) (l : List (Torus d n)),
      ((genW H κ)^[k] ((c, m), l)).2
        = ((genW H (envOf (shiftK κ m)))^[k] ((c, fun _ => 0), l)).2 := by
  have key : ∀ (k : ℕ) (κ : KEnvV (Torus d n) d) (c : Conf (Torus d n)) (m : Torus d n → ℕ)
      (l : List (Torus d n)),
      (genW H κ)^[k] ((c, m), l)
        = ((((genW H (envOf (shiftK κ m)))^[k] ((c, fun _ => 0), l)).1.1,
            m + ((genW H (envOf (shiftK κ m)))^[k] ((c, fun _ => 0), l)).1.2),
          ((genW H (envOf (shiftK κ m)))^[k] ((c, fun _ => 0), l)).2) := by
    intro k
    induction k with
    | zero =>
      intro κ c m l
      exact Prod.ext (Prod.ext rfl (add_zero m).symm) rfl
    | succ k ih =>
      intro κ c m l
      set t := genW H (envOf (shiftK κ m)) ((c, fun _ => 0), l) with ht
      have h1 : genW H κ ((c, m), l) = ((t.1.1, m + t.1.2), t.2) :=
          foldW_shift ShiftStmt_holds H l κ c m []
      have h2 : t = ((t.1.1, t.1.2), t.2) := rfl
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ← ht, ih κ]
      conv_rhs => rw [h2, ih (envOf (shiftK κ m))]
      simp only [shiftK_shiftK, add_assoc]
  intro κ c m l
  rw [key k κ c m l]

/-- From the depth `b₀` on the release is the continuation on the unused instructions. -/
private lemma lat_iff (H : Set (Torus d n)) (κ : KEnvV (Torus d n) d) (j x : Torus d n) (b₀ : ℕ)
    (c : Conf (Torus d n)) :
    (∃ k, b₀ ≤ k ∧ x ∈ (levelW tstep κ H j (c, fun _ => 0) k).2) ↔
      shiftK κ (levelW tstep κ H j (c, fun _ => 0) b₀).1.2 ∈
        Hit H x (levelW tstep κ H j (c, fun _ => 0) b₀).1.1
          (levelW tstep κ H j (c, fun _ => 0) b₀).2 := by
  have h1 : ∀ k, levelW tstep κ H j (c, fun _ => 0) (k + b₀)
      = (genW H κ)^[k] (levelW tstep κ H j (c, fun _ => 0) b₀) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_add]; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih, Nat.add_right_comm]
      rfl
  set q := levelW tstep κ H j (c, fun _ => 0) b₀ with hq
  have h2 : ∀ k, (levelW tstep κ H j (c, fun _ => 0) (k + b₀)).2
      = ((genW H (envOf (shiftK κ q.1.2)))^[k] ((q.1.1, fun _ => 0), q.2)).2 := fun k => by
    rw [h1 k]
    exact iter_counts H k κ q.1.1 q.1.2 q.2
  constructor
  · rintro ⟨k, hk, hx⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + b₀ := ⟨k - b₀, by omega⟩
    exact ⟨k', h2 k' ▸ hx⟩
  · rintro ⟨k, hx⟩
    exact ⟨k + b₀, Nat.le_add_left _ _, (h2 k).symm ▸ hx⟩

/-! ## Measurability -/

private lemma measurableSet_lat (H : Set (Torus d n)) (j x : Torus d n) (b₀ : ℕ)
    (c : Conf (Torus d n)) : MeasurableSet (Lat (d := d) H j x b₀ c) := by
  have e : Lat (d := d) H j x b₀ c = ⋃ k, ⋃ _ : b₀ ≤ k,
      envOf ⁻¹' ⋃ q ∈ {q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) | x ∈ q.2},
        {κ : KEnvV (Torus d n) d | levelW tstep κ H j (c, fun _ => 0) k = q} := by
    ext i
    simp [Lat]
  rw [e]
  refine .iUnion fun k => .iUnion fun _ => measurable_envOf ?_
  exact .biUnion (Set.to_countable _) fun q _ => measurableSet_levelW tstep H j _ k q

private lemma measurableSet_gen (H : Set (Torus d n)) (s : Conf (Torus d n) × (Torus d n → ℕ))
    (l : List (Torus d n)) (k : ℕ) :
    ∀ q, MeasurableSet {κ : KEnvV (Torus d n) d | (genW H κ)^[k] (s, l) = q} := by
  induction k with
  | zero => exact fun q => MeasurableSet.const ((s, l) = q)
  | succ k ih =>
    intro q
    simp only [Function.iterate_succ_apply']
    exact measurableSet_bind ih (g := fun t (κ : KEnvV (Torus d n) d) => genW H κ t)
      (fun t q => measurableSet_foldW tstep H t.2 (t.1, []) q) q

private lemma measurableSet_hit (H : Set (Torus d n)) (x : Torus d n) (c : Conf (Torus d n))
    (l : List (Torus d n)) : MeasurableSet (Hit (d := d) H x c l) := by
  have e : Hit (d := d) H x c l = ⋃ k,
      envOf ⁻¹' ⋃ q ∈ {q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) | x ∈ q.2},
        {κ : KEnvV (Torus d n) d | (genW H κ)^[k] ((c, fun _ => 0), l) = q} := by
    ext i
    simp [Hit]
  rw [e]
  refine .iUnion fun k => measurable_envOf ?_
  exact .biUnion (Set.to_countable _) fun q _ => measurableSet_gen H _ l k q

/-! ## Independence above fixed counts -/

variable {lam r p : ℝ}

private lemma fixed_set (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (m : Torus d n → ℕ) (A : Set (KEnvV (Torus d n) d))
    (hA : MeasurableSet A)
    (hdep : ∀ κ κ' : KEnvV (Torus d n) d, κ'.1.1 = κ.1.1 → AgreeBelow m (insOf κ) (insOf κ') →
      κ ∈ A → κ' ∈ A)
    (G : Set (Ins d n)) (hG : MeasurableSet G) :
    lawT d n lam r p (A ∩ {κ | shiftK κ m ∈ G})
      = lawT d n lam r p A * lawT d n lam r p {κ | insOf κ ∈ G} := by
  have h := FixedFreshStmt_holds d n lam r p hd hlam hr hp m A hA hdep (G.indicator 1)
    (measurable_one.indicator hG)
  have h1 : MeasurableSet {κ : KEnvV (Torus d n) d | shiftK κ m ∈ G} := measurable_shiftK m hG
  have h2 : MeasurableSet {κ : KEnvV (Torus d n) d | insOf κ ∈ G} := measurable_insOf hG
  have e1 : (fun κ : KEnvV (Torus d n) d => G.indicator (1 : Ins d n → ℝ≥0∞) (shiftK κ m))
      = {κ | shiftK κ m ∈ G}.indicator 1 := rfl
  have e2 : (fun κ : KEnvV (Torus d n) d => G.indicator (1 : Ins d n → ℝ≥0∞) (insOf κ))
      = {κ | insOf κ ∈ G}.indicator 1 := rfl
  rw [e1, e2, lintegral_indicator_one h1, lintegral_indicator_one h2,
    Measure.restrict_apply h1, Set.inter_comm] at h
  exact h

/-! ## The restart at the depth `b₀` -/

private lemma restart (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) (H : Set (Torus d n))
    (j : Torus d n) (st : Conf (Torus d n)) (b : ℕ)
    (G : Conf (Torus d n) → List (Torus d n) → Set (Ins d n)) (hG : ∀ c l, MeasurableSet (G c l)) :
    lawT d n lam r p {κ | shiftK κ (levelW tstep κ H j (st, fun _ => 0) b).1.2 ∈
        G (levelW tstep κ H j (st, fun _ => 0) b).1.1 (levelW tstep κ H j (st, fun _ => 0) b).2}
      = ∫⁻ κ, lawT d n lam r p {κ' | insOf κ' ∈
          G (levelW tstep κ H j (st, fun _ => 0) b).1.1 (levelW tstep κ H j (st, fun _ => 0) b).2}
        ∂lawT d n lam r p := by
  set μ := lawT d n lam r p with hμ
  set T := (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)
  set Q : KEnvV (Torus d n) d → T := fun κ => levelW tstep κ H j (st, fun _ => 0) b with hQ
  change μ {κ | shiftK κ (Q κ).1.2 ∈ G (Q κ).1.1 (Q κ).2}
    = ∫⁻ κ, μ {κ' | insOf κ' ∈ G (Q κ).1.1 (Q κ).2} ∂μ
  let _ : MeasurableSpace T := ⊤
  have hAm : ∀ q : T, MeasurableSet {κ | Q κ = q} := fun q =>
    measurableSet_levelW tstep H j _ b q
  have hQm : Measurable Q := measurable_to_countable' hAm
  set F : T → ℝ≥0∞ := fun q => μ {κ' | insOf κ' ∈ G q.1.1 q.2} with hF
  have hR : ∫⁻ κ, F (Q κ) ∂μ = ∑' q, F q * μ {κ | Q κ = q} := by
    rw [← lintegral_map (measurable_of_countable F) hQm, lintegral_countable']
    exact tsum_congr fun q => by rw [Measure.map_apply hQm (measurableSet_singleton q)]; rfl
  change _ = ∫⁻ κ, F (Q κ) ∂μ
  have hset : {κ | shiftK κ (Q κ).1.2 ∈ G (Q κ).1.1 (Q κ).2}
      = ⋃ q : T, {κ | Q κ = q} ∩ {κ | shiftK κ q.1.2 ∈ G q.1.1 q.2} := by
    ext κ
    simp
  have hdisj : Pairwise (Function.onFun Disjoint
      fun q : T => {κ | Q κ = q} ∩ {κ | shiftK κ q.1.2 ∈ G q.1.1 q.2}) := by
    intro q q' h
    exact Set.disjoint_left.2 fun κ h1 h2 => h (h1.1.symm.trans h2.1)
  rw [hR, hset, measure_iUnion hdisj fun q => (hAm q).inter (measurable_shiftK _ (hG _ _))]
  refine tsum_congr fun q => ?_
  rw [mul_comm, hF]
  have e : Fin d × Bool := (⟨0, hd⟩, true)
  set D : Set (KEnvV (Torus d n) d) :=
    {κ | levelW tstep (envOf (cutI e q.1.2 (insOf κ))) H j (st, fun _ => 0) b = q} with hD
  have hDm : MeasurableSet D :=
    (measurable_envOf.comp ((measurable_cutI e q.1.2).comp measurable_insOf)) (hAm q)
  have hgood := (RunLocalStmt_holds d n).1 lam r p hd hlam hr hp
  have hAD : {κ | Q κ = q} =ᵐ[μ] D := by
    refine Filter.eventuallyEqSet_iff.2 (hgood.mono fun κ hκ => ?_)
    have hcut : ManyJumps (cutI e q.1.2 (insOf κ)) := by
      intro x N
      refine ⟨max N (q.1.2 x), le_max_left _ _, ?_⟩
      simp [cutI]
    change Q κ = q ↔ levelW tstep (envOf (cutI e q.1.2 (insOf κ))) H j (st, fun _ => 0) b = q
    have hQκ : Q κ = levelW tstep (envOf (insOf κ)) H j (st, fun _ => 0) b :=
      levelW_ins H κ j st b
    constructor
    · intro h
      have h' : levelW tstep (envOf (insOf κ)) H j (st, fun _ => 0) b = q := hQκ ▸ h
      refine Eq.trans ?_ h'
      refine levelW_below tstep (κ := envOf (insOf κ)) (κ' := envOf (cutI e q.1.2 (insOf κ)))
        (m := q.1.2) (fun x k hk => ?_) hκ
        H j (st, fun _ => 0) b (by rw [h'])
      simp [envOf, cutI, hk]
    · intro h
      rw [hQκ, ← h]
      refine levelW_below tstep (κ := envOf (cutI e q.1.2 (insOf κ))) (κ' := envOf (insOf κ))
        (m := q.1.2) (fun x k hk => ?_) hcut
        H j (st, fun _ => 0) b (by rw [h])
      simp [envOf, cutI, hk]
  rw [measure_congr (hAD.inter (Filter.EventuallyEq.refl _ _)), measure_congr hAD]
  refine fixed_set hd hlam hr hp q.1.2 D hDm ?_ _ (hG _ _)
  intro κ κ' _ hag h
  have : cutI e q.1.2 (insOf κ') = cutI e q.1.2 (insOf κ) := by
    refine Prod.ext (funext fun x => funext fun k => ?_) (funext fun x => funext fun k => ?_)
    · by_cases hk : k < q.1.2 x
      · simp only [cutI, hk, ite_true]
        exact (hag x k hk).1
      · simp only [cutI, hk, ite_false]
    · by_cases hk : k < q.1.2 x
      · simp only [cutI, hk, ite_true]
        exact (hag x k hk).2
      · simp only [cutI, hk, ite_false]
  change levelW tstep (envOf (cutI e q.1.2 (insOf κ'))) H j (st, fun _ => 0) b = q
  rw [this]
  exact h

/-! ## The release up to the depth `b₀` as a tree -/

private lemma bitLaw_ne_zero (hr : r ∈ Set.Ioo (0 : ℝ) 1) (a : Torus d n → Bool) :
    bitLaw d n r {a} ≠ 0 := by
  unfold bitLaw
  rw [Measure.pi_singleton, Finset.prod_ne_zero_iff]
  intro x _
  rw [← TreeLaw.coin_eq_coin01 (Set.Ioo_subset_Icc_self hr)]
  cases a x <;> simp [coin, hr.1, hr.2]

private lemma read (held : HeldReadStmt) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) (H E : Finset (Torus d n))
    (j : Torus d n) (hjH : j ∉ H) (hjE : j ∈ E) (hE : E ⊆ insert j H) (a : Torus d n → Bool)
    (b₀ : ℕ) (h : Conf (Torus d n) → List (Torus d n) → ℝ≥0∞) :
    ∫⁻ κ, h (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).1.1
          (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).2 ∂lawT d n lam r p
      = (∑ σ : LowerCut.Steps d (b₀ + 1), ∫⁻ D,
            h (runSeen (addrSite tstep σ j) H (extD D) (hitV E a) b₀ (Fin.last b₀)).1
              (runSeen (addrSite tstep σ j) H (extD D) (hitV E a) b₀ (Fin.last b₀)).2
            ∂(Measure.pi fun _ : LowerCut.Node (b₀ + 1) =>
                (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => coin01 p)))
          / Fintype.card (LowerCut.Steps d (b₀ + 1)) := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have := TreeLaw.isProbabilityMeasure_coin_sOf hlam
  have := prob_lawT (n := n) (p := p) hd hlam hr'
  have hcard : (Fintype.card (LowerCut.Steps d (b₀ + 1)) : ℝ≥0∞) ≠ 0 := by
    have : Nonempty (LowerCut.Steps d (b₀ + 1)) := ⟨fun _ => (⟨0, hd⟩, true)⟩
    exact_mod_cast Fintype.card_ne_zero
  set A : Set (KEnvV (Torus d n) d) := {κ | κ.1.1 = a} with hAdef
  have hA : MeasurableSet A :=
    (measurable_fst.comp measurable_fst) (measurableSet_singleton a)
  -- the identity with the bits fixed to `a`
  have key : ∀ g : Conf (Torus d n) → List (Torus d n) → ℝ≥0∞,
      ∫⁻ κ in A, g (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).1.1
            (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).2 ∂lawT d n lam r p
        = (∑ σ : LowerCut.Steps d (b₀ + 1), bitLaw d n r {a} * ∫⁻ D,
              g (runSeen (addrSite tstep σ j) H (extD D) (hitV E a) b₀ (Fin.last b₀)).1
                (runSeen (addrSite tstep σ j) H (extD D) (hitV E a) b₀ (Fin.last b₀)).2
              ∂(Measure.pi fun _ : LowerCut.Node (b₀ + 1) =>
                  (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => coin01 p)))
            / Fintype.card (LowerCut.Steps d (b₀ + 1)) := by
    intro g
    have hh := held b₀ d n lam r p hd hlam hr' hp H E j hjH hjE hE
      (fun a'' lv => ({a} : Set (Torus d n → Bool)).indicator
        (fun _ => g (lv (Fin.last b₀)).1 (lv (Fin.last b₀)).2) a'')
    have l : (fun κ : KEnvV (Torus d n) d => ({a} : Set (Torus d n → Bool)).indicator
          (fun _ => g (levelW tstep κ ↑H j (hitState E κ.1.1, fun _ => 0) (Fin.last b₀ : ℕ)).1.1
            (levelW tstep κ ↑H j (hitState E κ.1.1, fun _ => 0) (Fin.last b₀ : ℕ)).2) κ.1.1)
        = A.indicator fun κ => g (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).1.1
            (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).2 := by
      funext κ
      by_cases hκ : κ.1.1 = a
      · rw [Set.indicator_of_mem (show κ.1.1 ∈ ({a} : Set _) from hκ),
          Set.indicator_of_mem (show κ ∈ A from hκ), hκ, Fin.val_last]
      · rw [Set.indicator_of_notMem (show κ.1.1 ∉ ({a} : Set _) from hκ),
          Set.indicator_of_notMem (show κ ∉ A from hκ)]
    rw [l, lintegral_indicator hA] at hh
    rw [hh]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [lintegral_fintype, Finset.sum_eq_single a]
    · simp only [Set.indicator_of_mem (Set.mem_singleton a)]
      rw [mul_comm]
    · intro a'' _ h''
      simp [Set.indicator_of_notMem (show a'' ∉ ({a} : Set _) from h'')]
    · exact fun h'' => absurd (Finset.mem_univ a) h''
  have hmass : lawT d n lam r p A = bitLaw d n r {a} := by
    have h1 := key fun _ _ => 1
    have := TreeLaw.isProbabilityMeasure_bitLaw (d := d) (n := n) (r := r)
    simp only [one_mul, lintegral_const, measure_univ, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Measure.restrict_apply_univ] at h1
    rw [h1, mul_comm, ENNReal.mul_div_cancel_right hcard (ENNReal.natCast_ne_top _)]
  -- the bits are independent of the instructions
  have indep : ∫⁻ κ in A, h (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).1.1
        (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).2 ∂lawT d n lam r p
      = bitLaw d n r {a} * ∫⁻ κ, h (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).1.1
          (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).2 ∂lawT d n lam r p := by
    set g : Ins d n → ℝ≥0∞ := fun i =>
      h (levelW tstep (envOf i) ↑H j (hitState E a, fun _ => 0) b₀).1.1
        (levelW tstep (envOf i) ↑H j (hitState E a, fun _ => 0) b₀).2 with hg
    have eg : ∀ κ : KEnvV (Torus d n) d,
        h (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).1.1
          (levelW tstep κ ↑H j (hitState E a, fun _ => 0) b₀).2 = g (insOf κ) := fun κ => by
      simp only [hg, ← levelW_ins]
    have gm : Measurable g :=
      measurable_bind'
        (f := fun i : Ins d n =>
          levelW tstep (envOf i) (↑H : Set (Torus d n)) j (hitState E a, fun _ => 0) b₀)
        (fun q => measurable_envOf
          (measurableSet_levelW tstep (↑H : Set (Torus d n)) j (hitState E a, fun _ => 0) b₀ q))
        (g := fun q _ => h q.1.1 q.2) fun _ => measurable_const
    have hf := FixedFreshStmt_holds d n lam r p hd hlam hr' hp (fun _ => 0) A hA
      (fun κ κ' e _ hκ => e.trans hκ) g gm
    have e0 : ∀ κ : KEnvV (Torus d n) d, shiftK κ (fun _ => 0) = insOf κ := fun κ => by
      unfold shiftK insOf; simp
    simp only [e0] at hf
    simp only [eg]
    rw [hf, hmass]
  rw [key h, ← Finset.mul_sum, mul_div_assoc] at indep
  exact ((ENNReal.mul_right_inj (bitLaw_ne_zero hr a) (measure_ne_top _ _)).1 indep).symm

/-! ## Held against free, with the sleepers left by the weak stabilization -/

/-- The awake particles of the held sites are put to sleep. -/
private def slept (S : Finset (Torus d n)) (c : Conf (Torus d n)) : Conf (Torus d n) :=
  fun y => if y ∈ S ∧ c y = some 1 then none else c y

/-- From fresh instructions, holding nothing gives more deliveries. -/
private def SHeldDom (d n : ℕ) (lam r p : ℝ) : Prop :=
  ∀ (S : Finset (Torus d n)) (c c' : Conf (Torus d n)) (l : List (Torus d n)) (x : Torus d n),
    SHeldSim S c c' →
      lawT d n lam r p {κ | insOf κ ∈ Hit ↑S x c l}
        ≤ lawT d n lam r p {κ | insOf κ ∈ Hit ∅ x c' l}

/-! ## Holding nothing gives more deliveries -/

section Sim
variable {V : Type} [DecidableEq V] {d : ℕ} (nxt : V → Fin d × Bool → V) (κ : KEnvV V d)

/-- As `SHeldSim`, without the condition on the second state: for states with particles added. -/
private def Near (S : Finset V) (η η' : Conf V) : Prop :=
  ∀ y, η y = η' y ∨ y ∈ S ∧ η y = some 1 ∧ η' y = none

private lemma near_update {S : Finset V} {η η' : Conf V} (h : Near S η η') (y : V)
    (v : Option ℕ) : Near S (Function.update η y v) (Function.update η' y v) := by
  intro x
  by_cases hx : x = y
  · subst hx
    simp
  · simpa only [Function.update_of_ne hx] using h x

private lemma near_arrive {S : Finset V} {η η' : Conf V} (h : Near S η η') (y : V) :
    Near S (Function.update η y (arrive (η y))) (Function.update η' y (arrive (η' y))) := by
  have e : arrive (η y) = arrive (η' y) := by
    rcases h y with h1 | ⟨-, h1, h2⟩
    · rw [h1]
    · rw [h1, h2]; rfl
  rw [e]
  exact near_update h _ _

/-- A list which is legal with `S` held is legal with nothing held from a state close by, and it
uses the same instructions. -/
private lemma list_sim (S : Finset V) {s s' : Conf V × (V → ℕ)} (h : Near S s.1 s'.1)
    (h2 : s'.2 = s.2) (m : List V) (hm : LegalFrom nxt ↑S κ s m) :
    LegalFrom nxt ∅ κ s' m ∧
      Near S (m.foldl (toppleK nxt κ) s).1 (m.foldl (toppleK nxt κ) s').1 ∧
      (m.foldl (toppleK nxt κ) s').2 = (m.foldl (toppleK nxt κ) s).2 := by
  induction m using List.reverseRecOn with
  | nil => exact ⟨fun k hk => absurd hk (by simp), h, h2⟩
  | append_singleton m y ih =>
    rw [legalFrom_snoc] at hm
    obtain ⟨h3, h4, h5⟩ := ih hm.1
    set t := m.foldl (toppleK nxt κ) s with ht
    set t' := m.foldl (toppleK nxt κ) s' with ht'
    have hy : t.1 y = t'.1 y := by
      rcases h4 y with h6 | ⟨h6, h7, -⟩
      · exact h6
      · have h8 := hm.2
        rw [h7] at h8
        simp [keepsW, h6, actives] at h8
    refine ⟨?_, ?_⟩
    · rw [legalFrom_snoc, ← ht', ← hy]
      exact ⟨h3, lt_of_le_of_lt (by simp [keepsW]) hm.2⟩
    · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ← ht, ← ht']
      refine ⟨?_, by simp only [toppleK, h5]⟩
      simp only [toppleK, h5]
      cases κ.1.2 y (t.2 y) with
      | none =>
        simp only [useK, ← hy]
        exact near_update h4 _ _
      | some e =>
        simp only [useK, ← hy]
        split
        · exact near_arrive (near_update h4 _ _) _
        · exact near_update h4 _ _

end Sim

/-- The generations of the continuation, with the pending particles added, are reached by legal
lists. -/
private lemma gen_rep (H : Set (Torus d n)) (κ : KEnvV (Torus d n) d) (c : Conf (Torus d n))
    (l : List (Torus d n)) : ∀ k, ∃ m,
    LevelRep tstep H κ (fun x => arrive^[l.count x] (c x), fun _ => 0)
      ((genW H κ)^[k] ((c, fun _ => 0), l)).1 ((genW H κ)^[k] ((c, fun _ => 0), l)).2 m
  | 0 => ⟨[], levelRep_nil tstep H κ (c, fun _ => 0) l⟩
  | k + 1 => by
    obtain ⟨m, h1⟩ := gen_rep H κ c l k
    rw [Function.iterate_succ_apply']
    obtain ⟨m', h2, -, -⟩ := foldW_rep tstep H κ ((genW H κ)^[k] ((c, fun _ => 0), l)).2
      ((genW H κ)^[k] ((c, fun _ => 0), l)).1 [] m (by simpa using h1)
    exact ⟨m ++ m', h2⟩

private lemma contW_gen (κ : KEnvV (Torus d n) d) (c : Conf (Torus d n)) (l : List (Torus d n))
    (k : ℕ) : contW κ c l k = (genW ∅ κ)^[k] ((c, fun _ => 0), l) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

private lemma dom (least : LeastStmt) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) : SHeldDom d n lam r p := by
  intro S c c' l x hsim
  have hc' : ∀ y, c' y = none ∨ c' y = some 0 := fun y => (hsim y).1
  have h0 : ∀ y, actives (c' y) = 0 := fun y => by
    rcases hc' y with h | h <;> rw [h] <;> rfl
  refine measure_mono_ae ?_
  filter_upwards [cont_ends_ae (n := n) least hd hlam hr hp,
    explo_jumps_ae n hd (p := p) hlam hr] with κ hE hJ
  obtain ⟨K, hK⟩ := hE c' l h0
  rintro ⟨k, hk⟩
  change x ∈ ((genW ↑S κ)^[k] ((c, fun _ => 0), l)).2 at hk
  change ∃ k, x ∈ ((genW ∅ κ)^[k] ((c', fun _ => 0), l)).2
  set α : Torus d n →₀ ℕ := Multiset.toFinsupp (l : Multiset (Torus d n)) with hα
  have hαx : ∀ y, α y = l.count y := fun y => by simp [hα]
  set κ' : KEnvV (Torus d n) d := ((fun y => decide (c' y = none), κ.1.2), κ.2) with hκ'
  set s0 : Conf (Torus d n) × (Torus d n → ℕ) :=
    (fun y => arrive^[l.count y] (c y), fun _ => 0) with hs0
  set s0' : Conf (Torus d n) × (Torus d n → ℕ) :=
    (fun y => arrive^[l.count y] (c' y), fun _ => 0) with hs0'
  have hinit : (initK α κ'.1.1, fun _ => 0) = s0' := by
    refine Prod.ext (funext fun y => ?_) rfl
    change arrive^[α y] (if decide (c' y = none) then none else some 0) = arrive^[l.count y] (c' y)
    rw [hαx]
    congr 1
    rcases hc' y with h | h <;> simp [h]
  have hnear : Near S s0.1 s0'.1 := by
    intro y
    rcases (hsim y).2 with h | ⟨h1, h2, h3⟩
    · exact Or.inl (by simp only [hs0, hs0', h])
    · change arrive^[l.count y] (c y) = arrive^[l.count y] (c' y) ∨ y ∈ S ∧
        arrive^[l.count y] (c y) = some 1 ∧ arrive^[l.count y] (c' y) = none
      rw [h2, h3]
      cases l.count y with
      | zero => exact Or.inr ⟨h1, rfl, rfl⟩
      | succ i =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact Or.inl rfl
  -- the held run as a list, which is legal for the free run
  obtain ⟨m, hm⟩ := gen_rep ↑S κ c l k
  obtain ⟨hm1, -, hm3⟩ := list_sim tstep κ S hnear (s' := s0') rfl m hm.1
  have hlm : LegalW tstep Set.univ ∅ α κ' m :=
    (legalW_iff_legalFrom tstep ∅ κ' α m).2 (hinit ▸ hm1)
  have hcm : ∀ y, ((genW ↑S κ)^[k] ((c, fun _ => 0), l)).1.2 y = m.count y := by
    intro y
    have h1 : (m.foldl (toppleK tstep κ) s0).2 = ((genW ↑S κ)^[k] ((c, fun _ => 0), l)).1.2 := by
      have := congrArg Prod.snd hm.2
      exact this
    rw [← h1, ← hm3, ← hinit, ← Counts.run_count (nxt := tstep) (α := α) κ' m y]
    rfl
  -- the free run up to its end as a list, which is stable
  obtain ⟨L, hL⟩ := contW_rep κ c' l K
  have hL1 : LegalW tstep Set.univ ∅ α κ' L :=
    (legalW_iff_legalFrom tstep ∅ κ' α L).2 (hinit ▸ hL.1)
  have hrun : runListK tstep α κ' L = L.foldl (toppleK tstep κ) s0' := by
    rw [← hinit]
    rfl
  have hstab : StableW tstep Set.univ ∅ α κ' L := by
    intro y _
    rw [hrun, hL.2]
    change actives (arrive^[(contW κ c' l K).2.count y] ((contW κ c' l K).1.1 y)) ≤ _
    rw [hK, List.count_nil, Function.iterate_zero_apply]
    rw [cont_stable hJ h0 l K y]
    exact Nat.zero_le _
  have hcL : ∀ y, (contW κ c' l K).1.2 y = L.count y := by
    intro y
    have h1 : (L.foldl (toppleK tstep κ) s0').2 = (contW κ c' l K).1.2 := by
      have := congrArg Prod.snd hL.2
      exact this
    rw [← h1, ← hrun, Counts.run_count]
  have hle := (LeastWStmt_holds (Torus d n) d tstep Set.univ ∅ α κ' L hL1 hstab).1 m hlm
  -- every retained jump into `x` of the held run is one of the free run
  have h1 := (cont_hist (nxt := tstep) (κ := κ) (j := x) (H := ↑S)
    (fun k => (genW ↑S κ)^[k] ((c, fun _ => 0), l))
    (fun k => by rw [Function.iterate_succ_apply']; rfl) k).1 ⟨k, le_rfl, hk⟩
  have h2 := (cont_hist (nxt := tstep) (κ := κ) (j := x) (H := ∅)
    (fun k => (genW ∅ κ)^[k] ((c', fun _ => 0), l))
    (fun k => by rw [Function.iterate_succ_apply']; rfl) K).2 (by
      rcases h1 with h1 | ⟨y, i, -, h3, h4⟩
      · exact Or.inl h1
      · refine Or.inr ⟨y, i, Nat.zero_le _, h3.trans_le ?_, h4⟩
        change _ ≤ ((genW ∅ κ)^[K] ((c', fun _ => 0), l)).1.2 y
        rw [← contW_gen, hcm, hcL]
        exact hle y)
  obtain ⟨k', -, hk'⟩ := h2
  exact ⟨k', hk'⟩

private lemma compare (least : LeastStmt) (held : HeldReadStmt)
    (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (S E : Finset (Torus d n)) (j x : Torus d n) (hj : j ∉ S) (hjE : j ∈ E)
    (hE : E ⊆ insert j S) (a : Torus d n → Bool) (b₀ : ℕ) :
    lawT d n lam r p {κ | insOf κ ∈ Lat ↑S j x b₀ (hitState E a)}
      ≤ (ENNReal.ofReal (sOf lam))⁻¹ ^ Fintype.card (LowerCut.Node (b₀ + 1)) *
        lawT d n lam r p {κ | insOf κ ∈ Lat ∅ j x b₀ (slept S (hitState E a))} := by
  have hr' := Set.Ioo_subset_Icc_self hr
  set a' : Torus d n → Bool := fun y => a y || decide (y ∈ E) with ha'
  have hsl : slept S (hitState E a) = hitState {j} a' := by
    funext y
    by_cases hy : y = j
    · subst hy
      simp [slept, hitState, hj, hjE]
    · by_cases hyE : y ∈ E
      · have hyS : y ∈ S := (Finset.mem_insert.1 (hE hyE)).resolve_left hy
        simp [slept, hitState, hyE, hyS, hy, ha']
      · have h1 : hitState E a y ≠ some 1 := by
          unfold hitState
          rw [ite_eq_right hyE]
          cases a y <;> simp
        rw [slept, ite_eq_right fun h => h1 h.2]
        simp [hitState, hyE, hy, ha']
  rw [hsl]
  -- both sides through the restart at the depth `b₀`
  have side : ∀ (H : Finset (Torus d n)) (c : Conf (Torus d n)),
      lawT d n lam r p {κ | insOf κ ∈ Lat ↑H j x b₀ c}
        = ∫⁻ κ, lawT d n lam r p {κ' | insOf κ' ∈
            Hit ↑H x (levelW tstep κ ↑H j (c, fun _ => 0) b₀).1.1
              (levelW tstep κ ↑H j (c, fun _ => 0) b₀).2} ∂lawT d n lam r p := by
    intro H c
    rw [← restart hd hlam hr' hp ↑H j c b₀ (Hit ↑H x) fun c l => measurableSet_hit _ _ _ _]
    congr 1
    ext κ
    have e : (insOf κ ∈ Lat ↑H j x b₀ c)
        = (∃ k, b₀ ≤ k ∧ x ∈ (levelW tstep κ ↑H j (c, fun _ => 0) k).2) := by
      simp only [Lat, Set.mem_ofPred_eq, ← levelW_ins]
    change insOf κ ∈ Lat ↑H j x b₀ c ↔ _
    rw [e]
    exact lat_iff ↑H κ j x b₀ c
  have h0 := side ∅ (hitState {j} a')
  simp only [Finset.coe_empty] at h0
  rw [side S, h0]
  have rS := read held hd hlam hr hp S E j hj hjE hE a b₀ fun c l =>
    lawT d n lam r p {κ' | insOf κ' ∈ Hit ↑S x c l}
  have r0 := read held hd hlam hr hp ∅ {j} j (Finset.notMem_empty j) (Finset.mem_singleton_self j)
    (by simp) a' b₀ fun c l => lawT d n lam r p {κ' | insOf κ' ∈ Hit ∅ x c l}
  simp only [Finset.coe_empty] at r0
  rw [rS, r0, ← mul_div_assoc, Finset.mul_sum]
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun σ _ => ?_) _
  set π := addrSite (b := b₀ + 1) tstep σ j with hπ
  have hπ0 : π [] = j := rfl
  refine le_trans (lintegral_mono fun D => ?_) (force_le (p := p) (TreeLaw.sOf_mem hlam)
    (fun w : LowerCut.Node (b₀ + 1) => π w.1 ∈ S) fun D =>
      lawT d n lam r p {κ' | insOf κ' ∈ Hit ∅ x
        (runSeen π ∅ (extD D) (hitV {j} a') b₀ (Fin.last b₀)).1
        (runSeen π ∅ (extD D) (hitV {j} a') b₀ (Fin.last b₀)).2})
  have h := level_sim π S D j hπ0 hj E hE a b₀ le_rfl
  have eF : (fun w : LowerCut.Node (b₀ + 1) => if π w.1 ∈ S then (true, (D w).2) else D w)
      = force π S D := rfl
  rw [eF]
  unfold runSeen
  rw [Fin.val_last, ha', h.2]
  exact dom least hd hlam hr' hp S _ _ _ x h.1

/-! ## Some first unused instructions are sleeps -/

private lemma sleep_prob (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (F : Finset (Torus d n)) :
    ENNReal.ofReal (sOf lam) ^ F.card ≤ lawT d n lam r p {κ | ∀ y ∈ F, κ.1.2 y 0 = none} := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have := TreeLaw.isProbabilityMeasure_coin hr
  have : IsProbabilityMeasure (coin01 p) := TreeLaw.isProbabilityMeasure_coin
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have e : {κ : KEnvV (Torus d n) d | ∀ y ∈ F, κ.1.2 y 0 = none}
      = (Set.univ ×ˢ Set.pi ↑F fun _ => {f : ℕ → Instr d | f 0 = none}) ×ˢ Set.univ := by
    ext κ
    simp [Set.mem_prod, Set.mem_pi]
  have m0 : MeasurableSet {f : ℕ → Instr d | f 0 = none} :=
    (measurable_pi_apply (X := fun _ : ℕ => Instr d) 0)
      (show MeasurableSet ({none} : Set (Instr d)) from trivial)
  have h0 : (Measure.infinitePi fun _ : ℕ => instrLaw d lam) {f | f 0 = none}
      = ENNReal.ofReal (sOf lam) := by
    have hm := measurePreserving_eval_infinitePi (fun _ : ℕ => instrLaw d lam) 0
    have h := hm.measure_preimage (s := {none})
      (show MeasurableSet ({none} : Set (Instr d)) from trivial).nullMeasurableSet
    refine h.trans ?_
    unfold instrLaw sOf
    simp [Measure.dirac_apply' _ (show MeasurableSet ({none} : Set (Instr d)) from trivial)]
  rw [e]
  unfold lawT lawKV
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul,
    Measure.infinitePi_pi _ fun _ _ => m0]
  simp [h0]

/-! ## Putting the held sites to sleep -/

private lemma sleeps (H : Set (Torus d n)) (α : Torus d n →₀ ℕ) (κ : KEnvV (Torus d n) d)
    (F : List (Torus d n)) (hF : F.Nodup) (h0 : ∀ y ∈ F, keepsW H y = 0) :
    ∀ l : List (Torus d n), LegalW tstep Set.univ H α κ l →
      (∀ y ∈ F, (runListK tstep α κ l).1 y = some 1) →
      (∀ y ∈ F, κ.1.2 y ((runListK tstep α κ l).2 y) = none) →
      LegalW tstep Set.univ H α κ (l ++ F) ∧
        runListK tstep α κ (l ++ F)
          = (fun y => if y ∈ F then none else (runListK tstep α κ l).1 y,
            fun y => (runListK tstep α κ l).2 y + if y ∈ F then 1 else 0) := by
  induction F with
  | nil =>
    intro l hl _ _
    exact ⟨by rwa [List.append_nil], by simp⟩
  | cons y F ih =>
    intro l hl h1 h2
    obtain ⟨hy, hF'⟩ := List.nodup_cons.1 hF
    have hy1 := h1 y List.mem_cons_self
    have hstep : runListK tstep α κ (l ++ [y])
        = (Function.update (runListK tstep α κ l).1 y none,
          Function.update (runListK tstep α κ l).2 y ((runListK tstep α κ l).2 y + 1)) := by
      have e : runListK tstep α κ (l ++ [y]) = toppleK tstep κ (runListK tstep α κ l) y := by
        unfold runListK
        rw [List.foldl_append]
        rfl
      rw [e]
      unfold toppleK
      rw [h2 y List.mem_cons_self]
      unfold useK
      dsimp only
      rw [hy1]
      rfl
    have hl' : LegalW tstep Set.univ H α κ (l ++ [y]) := by
      intro k hk
      rcases Nat.lt_or_ge k l.length with h | h
      · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
        exact hl k h
      · obtain rfl : k = l.length := by
          rw [List.length_append, List.length_singleton] at hk
          omega
        rw [List.getElem_append_right le_rfl, List.take_left]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        refine ⟨Set.mem_univ _, ?_⟩
        rw [h0 y List.mem_cons_self, hy1]
        exact Nat.one_pos
    have hne : ∀ z ∈ F, z ≠ y := fun z hz h => hy (h ▸ hz)
    obtain ⟨g1, g2⟩ := ih hF' (fun z hz => h0 z (List.mem_cons_of_mem _ hz)) (l ++ [y]) hl'
      (fun z hz => by
        rw [hstep]
        dsimp only
        rw [Function.update_of_ne (hne z hz)]
        exact h1 z (List.mem_cons_of_mem _ hz))
      (fun z hz => by
        rw [hstep]
        dsimp only
        rw [Function.update_of_ne (hne z hz)]
        exact h2 z (List.mem_cons_of_mem _ hz))
    have ea : l ++ y :: F = l ++ [y] ++ F := by simp
    refine ⟨ea ▸ g1, ?_⟩
    rw [ea, g2, hstep]
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
    · by_cases hz : z = y
      · subst hz
        simp [hy]
      · simp [hz]
    · by_cases hz : z = y
      · subst hz
        simp [hy]
      · simp [hz]

/-! ## The release after a weak stabilization -/

private lemma measurableSet_held (meas : MeasStmt) (α : Torus d n →₀ ℕ) (S : Finset (Torus d n))
    (j : Torus d n) (G : Conf (Torus d n) → Set (Ins d n)) (hG : ∀ c, MeasurableSet (G c)) :
    MeasurableSet {κ : KEnvV (Torus d n) d |
      κ ∈ visT α S j ∧ shiftK κ (holdT α S κ).2 ∈ G (holdT α S κ).1} := by
  have e : {κ : KEnvV (Torus d n) d |
        κ ∈ visT α S j ∧ shiftK κ (holdT α S κ).2 ∈ G (holdT α S κ).1}
      = visT α S j ∩ ⋃ q : Conf (Torus d n) × (Torus d n → ℕ),
          {κ | holdT α S κ = q} ∩ (fun κ => shiftK κ q.2) ⁻¹' G q.1 := by
    ext κ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
    refine and_congr_right fun _ => ⟨fun h => ⟨_, rfl, h⟩, ?_⟩
    rintro ⟨q, rfl, h⟩
    exact h
  rw [e]
  refine (meas d n α 0 S j j).1.inter (.iUnion fun q => ?_)
  exact ((meas d n α 0 S j j).2.2.2.2.2 q.1 q.2).inter (measurable_shiftK q.2 (hG q.1))

private lemma fresh_vis (fresh : FreshStmt) (meas : MeasStmt) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) (α : Torus d n →₀ ℕ)
    (S : Finset (Torus d n)) (j : Torus d n) (G : Conf (Torus d n) → Set (Ins d n))
    (hG : ∀ c, MeasurableSet (G c)) :
    lawT d n lam r p {κ | κ ∈ visT α S j ∧ shiftK κ (holdT α S κ).2 ∈ G (holdT α S κ).1}
      = ∫⁻ κ, (visT α S j).indicator
          (fun κ => lawT d n lam r p {κ' | insOf κ' ∈ G (holdT α S κ).1}) κ
          ∂lawT d n lam r p := by
  classical
  let f : Conf (Torus d n) → (Torus d n → Bool) → Ins d n → ℝ≥0∞ := fun c v i =>
    if v j = true then (G c).indicator 1 i else 0
  have hf : ∀ c v, Measurable fun i => f c v i := by
    intro c v
    by_cases hv : v j = true
    · simp only [f, ite_eq_left hv]
      exact measurable_one.indicator (hG c)
    · simp only [f, ite_eq_right hv]
      exact measurable_const
  have key := fresh d n lam r p hd hlam hr hp α S f hf (fun κ x => decide (κ ∈ visT α S x))
    (fun κ x => by simp)
  rw [← lintegral_indicator_one (measurableSet_held meas α S j G hG)]
  refine Eq.trans (lintegral_congr fun κ => ?_) (key.trans (lintegral_congr fun κ => ?_))
  · by_cases hv : κ ∈ visT α S j
    · simp [f, hv, Set.indicator_apply]
    · simp [f, hv, Set.indicator_apply]
  · by_cases hv : κ ∈ visT α S j
    · rw [Set.indicator_of_mem hv, show {κ' : KEnvV (Torus d n) d | insOf κ' ∈ G (holdT α S κ).1}
          = insOf ⁻¹' G (holdT α S κ).1 from rfl,
        ← lintegral_indicator_one (measurable_insOf (hG _))]
      simp [f, hv]
      rfl
    · rw [Set.indicator_of_notMem hv]
      simp [f, hv]

/-! ## The claim -/

private lemma main (least : LeastStmt) (meas : MeasStmt) (fresh : FreshStmt) (held : HeldReadStmt)
    (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1) (α : Torus d n →₀ ℕ)
    (S : Finset (Torus d n)) (j x : Torus d n) (hj : j ∉ S) (b₀ : ℕ) :
    lawT d n lam r p (lateEv α b₀ S j x)
      ≤ (ENNReal.ofReal (sOf lam))⁻¹ ^ Fintype.card (LowerCut.Node (b₀ + 1)) *
          (ENNReal.ofReal (sOf lam))⁻¹ ^ S.card * lawT d n lam r p (lateEv α b₀ ∅ j x) := by
  classical
  have hr' := Set.Ioo_subset_Icc_self hr
  have hs := TreeLaw.sOf_mem hlam
  set s : ℝ≥0∞ := ENNReal.ofReal (sOf lam) with hsdef
  have hs0 : s ≠ 0 := (ENNReal.ofReal_pos.2 hs.1).ne'
  have hsT : s ≠ ⊤ := ENNReal.ofReal_ne_top
  set μ := lawT d n lam r p with hμ
  set S' := insert j S with hS'
  set F : Conf (Torus d n) → Finset (Torus d n) := fun c => S.filter fun y => c y = some 1 with hF
  set ι : Finset (Torus d n) → Torus d n → ℕ := fun E y => if y ∈ E then 1 else 0 with hι
  set W : Conf (Torus d n) → Set (Ins d n) := fun c =>
    {i | ∀ y ∈ F c, i.1 y 0 = none} ∩
      (fun i => shiftK (envOf i) (ι (F c))) ⁻¹' Lat ∅ j x b₀ (slept S c) with hW
  have sm : ∀ E : Finset (Torus d n),
      MeasurableSet {i : Ins d n | ∀ y ∈ E, i.1 y 0 = none} := by
    intro E
    have e : {i : Ins d n | ∀ y ∈ E, i.1 y 0 = none} = ⋂ y ∈ E, {i | i.1 y 0 = none} := by
      ext i
      simp
    rw [e]
    refine E.measurableSet_biInter fun y _ => ?_
    have m : Measurable fun i : Ins d n => i.1 y 0 :=
      (measurable_pi_apply (X := fun _ : ℕ => Instr d) 0).comp
        ((measurable_pi_apply y).comp measurable_fst)
    exact m (show MeasurableSet ({none} : Set (Instr d)) from trivial)
  have hWm : ∀ c, MeasurableSet (W c) := fun c =>
    (sm (F c)).inter
      (((measurable_shiftK (ι (F c))).comp measurable_envOf) (measurableSet_lat _ _ _ _ _))
  -- the left side
  have eA : lateEv α b₀ S j x
      = {κ : KEnvV (Torus d n) d |
          κ ∈ visT α S' j ∧ shiftK κ (holdT α S' κ).2 ∈ Lat ↑S j x b₀ (holdT α S' κ).1} := by
    ext κ
    unfold lateEv
    rw [Set.mem_inter_iff]
    refine and_congr_right fun _ => ?_
    change (∃ k, b₀ ≤ k ∧ x ∈ (levelW tstep κ ↑S j
        ((holdT α S' κ).1, (holdT α S' κ).2) k).2) ↔ _
    simp only [levelW_shift (↑S) κ j (holdT α S' κ).1 (holdT α S' κ).2]
    rfl
  -- what is left for nothing held is inside the right side
  have hB : μ {κ | κ ∈ visT α S' j ∧ shiftK κ (holdT α S' κ).2 ∈ W (holdT α S' κ).1}
      ≤ μ (lateEv α b₀ ∅ j x) := by
    refine measure_mono_ae ?_
    filter_upwards [least d n lam r p hd hlam hr' hp α S', least d n lam r p hd hlam hr' hp α {j}]
      with κ h1 h2
    rintro ⟨hv, hW1, hW2⟩
    obtain ⟨l, hl, hst, hq, -, -, -⟩ := h1
    obtain ⟨-, -, -, -, -, huniq, -⟩ := h2
    have mono : ∀ l', LegalW tstep Set.univ ↑S' α κ l' →
        LegalW tstep Set.univ ↑({j} : Finset (Torus d n)) α κ l' := by
      intro l' h k hk
      refine ⟨(h k hk).1, lt_of_le_of_lt ?_ (h k hk).2⟩
      unfold keepsW
      by_cases hz : l'[k] ∈ (↑({j} : Finset (Torus d n)) : Set (Torus d n))
      · have : l'[k] ∈ (↑S' : Set (Torus d n)) := by
          rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
          rw [hz, hS']
          exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
        rw [ite_eq_left hz, ite_eq_left this]
      · rw [ite_eq_right hz]
        exact Nat.zero_le _
    have hjv : κ ∈ visT α {j} j := by
      obtain ⟨-, l', hl', hpos⟩ := hv
      exact ⟨Set.mem_univ _, l', mono l' hl', hpos⟩
    set c := (holdT α S' κ).1 with hc
    set m := (holdT α S' κ).2 with hm
    have hrun : runListK tstep α κ l = (c, m) := hq.symm
    have hFj : ∀ y ∈ F c, y ≠ j := fun y hy h => hj (h ▸ (Finset.mem_filter.1 hy).1)
    have keep0 : ∀ z, z ≠ j → keepsW (↑({j} : Finset (Torus d n))) z = 0 := fun z hz => by
      unfold keepsW
      rw [ite_eq_right]
      simpa using hz
    obtain ⟨g1, g2⟩ := sleeps (↑({j} : Finset (Torus d n))) α κ (F c).toList (F c).nodup_toList
      (fun y hy => keep0 y (hFj y (Finset.mem_toList.1 hy))) l (mono l hl)
      (fun y hy => by
        rw [hrun]
        exact (Finset.mem_filter.1 (Finset.mem_toList.1 hy)).2)
      (fun y hy => by
        rw [hrun]
        exact hW1 y (Finset.mem_toList.1 hy))
    have hfin : runListK tstep α κ (l ++ (F c).toList) = (slept S c, m + ι (F c)) := by
      rw [g2, hrun]
      refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
      · simp only [Finset.mem_toList, hF, Finset.mem_filter, slept]
      · simp only [Finset.mem_toList, hι, Pi.add_apply]
    have hstab : StableW tstep Set.univ ↑({j} : Finset (Torus d n)) α κ (l ++ (F c).toList) := by
      intro z _
      rw [hfin]
      change actives (slept S c z) ≤ _
      have hz' : actives (c z) ≤ keepsW ↑S' z := by
        have := hst z (Set.mem_univ z)
        rwa [hrun] at this
      by_cases hz : z = j
      · subst hz
        have e1 : slept S c z = c z := ite_eq_right fun h => hj h.1
        have e2 : keepsW (↑({z} : Finset (Torus d n))) z = 1 := ite_eq_left (by simp)
        have e3 : keepsW (↑S') z = 1 :=
          ite_eq_left (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
        rw [e1, e2]
        exact e3 ▸ hz'
      · rw [keep0 z hz]
        unfold slept
        by_cases h : z ∈ S ∧ c z = some 1
        · rw [ite_eq_left h]
          exact Nat.le_refl 0
        · rw [ite_eq_right h]
          by_cases hzS : z ∈ S
          · have h1 : actives (c z) ≤ 1 := by
              refine hz'.trans ?_
              unfold keepsW
              split <;> omega
            have h2 : c z ≠ some 1 := fun e => h ⟨hzS, e⟩
            rcases hcz : c z with _ | k
            · exact Nat.le_refl 0
            · rw [hcz] at h1 h2
              change k ≤ 1 at h1
              change k ≤ 0
              have : k ≠ 1 := fun e => h2 (by rw [e])
              omega
          · have : keepsW (↑S') z = 0 := by
              refine ite_eq_right ?_
              rw [Finset.mem_coe, hS', Finset.mem_insert]
              exact fun h => h.elim hz hzS
            exact this ▸ hz'
    have hhold : holdT α {j} κ = (slept S c, m + ι (F c)) :=
      (huniq _ g1 hstab).symm.trans hfin
    have e0 : (insert j ∅ : Finset (Torus d n)) = {j} := insert_empty_eq j
    refine ⟨by rwa [e0], ?_⟩
    change ∃ k, b₀ ≤ k ∧ x ∈ (levelW tstep κ ↑(∅ : Finset (Torus d n)) j
      (holdT α (insert j ∅) κ) k).2
    rw [e0, hhold, Finset.coe_empty]
    simp only [levelW_shift ∅ κ j (slept S c) (m + ι (F c))]
    change shiftK (envOf (shiftK κ m)) (ι (F c)) ∈ Lat ∅ j x b₀ (slept S c) at hW2
    rw [shiftK_shiftK] at hW2
    exact hW2
  -- the comparison, state by state
  have key : ∀ c : Conf (Torus d n),
      s ^ (F c).card * μ {κ' | insOf κ' ∈ Lat ∅ j x b₀ (slept S c)}
        ≤ μ {κ' | insOf κ' ∈ W c} := by
    intro c
    set A : Set (KEnvV (Torus d n) d) := {κ | ∀ y ∈ F c, κ.1.2 y 0 = none} with hA
    have hAm : MeasurableSet A := measurable_insOf (sm (F c))
    have e : {κ' : KEnvV (Torus d n) d | insOf κ' ∈ W c}
        = A ∩ {κ | shiftK κ (ι (F c)) ∈ Lat ∅ j x b₀ (slept S c)} := rfl
    rw [e, hμ, fixed_set hd hlam hr' hp (ι (F c)) A hAm ?_ _ (measurableSet_lat _ _ _ _ _)]
    · exact mul_le_mul' (sleep_prob hd hlam hr' (F c)) le_rfl
    · intro κ κ' _ hag h y hy
      have h0 : 0 < ι (F c) y := by
        rw [hι]
        dsimp only
        rw [ite_eq_left hy]
        exact Nat.one_pos
      exact ((hag y 0 h0).1).trans (h y hy)
  have hcard : ∀ c, (1 : ℝ≥0∞) ≤ s⁻¹ ^ S.card * s ^ (F c).card := by
    intro c
    have h1 : (1 : ℝ≥0∞) ≤ s⁻¹ :=
      ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 hs.2.le)
    calc (1 : ℝ≥0∞) = s⁻¹ ^ (F c).card * s ^ (F c).card := by
          rw [← mul_pow, ENNReal.inv_mul_cancel hs0 hsT, one_pow]
      _ ≤ s⁻¹ ^ S.card * s ^ (F c).card :=
          mul_le_mul' (pow_le_pow_right₀ h1 (Finset.card_filter_le _ _)) le_rfl
  set K := s⁻¹ ^ Fintype.card (LowerCut.Node (b₀ + 1)) * s⁻¹ ^ S.card with hK
  have hKT : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hs0))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hs0))
  refine le_trans ?_ (mul_le_mul' le_rfl hB)
  rw [eA, hμ, fresh_vis fresh meas hd hlam hr' hp α S' j (fun c => Lat ↑S j x b₀ c)
      (fun c => measurableSet_lat _ _ _ _ _),
    fresh_vis fresh meas hd hlam hr' hp α S' j _ hWm, ← hμ, ← lintegral_const_mul' K _ hKT]
  refine lintegral_mono_ae ?_
  filter_upwards [HeldStateStmt_holds least d n lam r p hd hlam hr' hp α S'] with κ hκ
  by_cases hv : κ ∈ visT α S' j
  swap
  · rw [Set.indicator_of_notMem hv]
    exact zero_le
  rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
  set c := (holdT α S' κ).1 with hc
  have hE : j ∈ hitE α S' κ := (mem_hitE α S' κ j).2 ⟨Finset.mem_insert_self _ _, hv⟩
  have hsub : hitE α S' κ ⊆ insert j S := fun i hi => ((mem_hitE α S' κ i).1 hi).1
  have h := compare least held hd hlam hr hp S (hitE α S' κ) j x hj hE hsub
    (sleepB α S' κ) b₀
  rw [← hκ, ← hμ, ← hsdef] at h
  refine h.trans ?_
  rw [hK, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  calc μ {κ' | insOf κ' ∈ Lat ∅ j x b₀ (slept S c)}
      ≤ (s⁻¹ ^ S.card * s ^ (F c).card) * μ {κ' | insOf κ' ∈ Lat ∅ j x b₀ (slept S c)} :=
        le_mul_of_one_le_left' (hcard c)
    _ ≤ s⁻¹ ^ S.card * μ {κ' | insOf κ' ∈ W c} := by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (key c)

/-- A late delivery with `S` held is at most a constant times a late delivery with nothing held
(o.306-318). -/
theorem SHeldStmt_of (least : LeastStmt) (meas : MeasStmt) (fresh : FreshStmt)
    (held : HeldReadStmt) : SHeldStmt := by
  intro lam hlam b₀ m p₀ hp₀
  have hs := TreeLaw.sOf_mem hlam
  have hmin : 0 < min (sOf lam) (1 - sOf lam) := lt_min hs.1 (by linarith [hs.2])
  refine ⟨(sOf lam)⁻¹ ^ Fintype.card (LowerCut.Node (b₀ + 1)) * (sOf lam)⁻¹ ^ m,
    ⌊(min (sOf lam) (1 - sOf lam))⁻¹⌋₊ + 1, fun d hd => ⟨0, fun n _ => ?_⟩⟩
  intro z p hz hp α S j x hS hj
  dsimp only
  have hd0 : 0 < d := lt_of_lt_of_le (Nat.succ_pos _) hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hinv : (d : ℝ)⁻¹ < min (sOf lam) (1 - sOf lam) := by
    have h1 : (min (sOf lam) (1 - sOf lam))⁻¹ < d := by
      refine (Nat.lt_floor_add_one _).trans_le ?_
      exact_mod_cast hd
    exact inv_lt_of_inv_lt₀ hmin h1
  have hzt : |z * tauOf d| ≤ (d : ℝ)⁻¹ := by
    have ht : (0 : ℝ) ≤ tauOf d := by unfold tauOf; positivity
    rw [abs_mul, abs_of_nonneg ht]
    calc |z| * tauOf d ≤ 2 * tauOf d := mul_le_mul_of_nonneg_right hz ht
      _ = (d : ℝ)⁻¹ := by
        unfold tauOf
        field_simp
  have hr : sOf lam + z * tauOf d ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 := abs_lt.1 (hzt.trans_lt hinv)
    have h2 := min_le_left (sOf lam) (1 - sOf lam)
    have h3 := min_le_right (sOf lam) (1 - sOf lam)
    constructor <;> linarith [h1.1, h1.2]
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  set r := sOf lam + z * tauOf d with hrdef
  have h := main (lam := lam) (r := r) (p := p) least meas fresh held hd0 hlam hr hp' α S j x hj b₀
  have := prob_lawT (n := n) (p := p) hd0 hlam (Set.Ioo_subset_Icc_self hr)
  have hs0 : ENNReal.ofReal (sOf lam) ≠ 0 := (ENNReal.ofReal_pos.2 hs.1).ne'
  have h1 : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (sOf lam))⁻¹ :=
    ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 hs.2.le)
  have h' := h.trans (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_right₀ h1 hS)) le_rfl)
  have hT : (ENNReal.ofReal (sOf lam))⁻¹ ^ Fintype.card (LowerCut.Node (b₀ + 1)) *
      (ENNReal.ofReal (sOf lam))⁻¹ ^ m * lawT d n lam r p (lateEv α b₀ ∅ j x) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hs0))
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hs0))) (measure_ne_top _ _)
  have h2 := ENNReal.toReal_mono hT h'
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hs.1.le] at h2
  exact h2

theorem SHeldStmt_holds : SHeldStmt :=
  SHeldStmt_of LeastStmt_holds MeasStmt_holds (FreshStmt_of LeastStmt_holds MeasStmt_holds)
    HeldReadStmt_holds

#print axioms SHeldStmt_holds

end ArwHighDim.Seeded.Lower
