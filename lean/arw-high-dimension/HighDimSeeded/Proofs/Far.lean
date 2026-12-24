/-
Far relatives do not meet (l.206). If two vertices are at genealogical distance more than `8S`,
the last `4S` steps of the later one are independent of its ancestor `a` at that depth, of the
other vertex, and of which vertices of the earlier generations exist. So `a` and the ancestor of
the other vertex are chosen by their ranks among the existing vertices, and the point bound for
the walk of `4S` steps is applied to each of the at most `(2d+1)^S` points within distance `S`.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.PointBound
import HighDimSeeded.Proofs.BranchLaplace
import HighDimSeeded.Proofs.Shared.Index

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory ArwMonotonicity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace FarProof

variable {d : ℕ}

/-! ## The `ℓ¹` ball -/

/-- No step, or a unit step. -/
def unit (o : Option (Fin d × Bool)) : Site d :=
  o.elim 0 fun t => Pi.single t.1 (if t.2 then 1 else -1)

/-- The points reached by `S` such steps. -/
def ball (d : ℕ) : ℕ → Finset (Site d)
  | 0 => {0}
  | S + 1 => ((ball d S) ×ˢ (Finset.univ : Finset (Option (Fin d × Bool)))).image
      fun p => p.1 + unit p.2

lemma card_ball (S : ℕ) : (ball d S).card ≤ (2 * d + 1) ^ S := by
  induction S with
  | zero => simp [ball]
  | succ S ih =>
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_succ]
    refine Nat.mul_le_mul ih (le_of_eq ?_)
    simp [mul_comm]

lemma mem_ball (S : ℕ) (x : Site d) (hx : ∑ i, (x i).natAbs ≤ S) : x ∈ ball d S := by
  induction S generalizing x with
  | zero =>
    have : x = 0 := by
      funext i
      have := Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      omega
    simp [ball, this]
  | succ S ih =>
    rw [ball, Finset.mem_image]
    by_cases h0 : x = 0
    · subst h0
      exact ⟨(0, none), Finset.mem_product.2 ⟨ih 0 (by simp), Finset.mem_univ _⟩, by simp [unit]⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    rw [Pi.zero_apply] at hi
    set o : Option (Fin d × Bool) := some (i, decide (0 < x i)) with ho
    refine ⟨(x - unit o, o), Finset.mem_product.2 ⟨ih (x - unit o) ?_, Finset.mem_univ _⟩,
      by simp⟩
    have hlt : ∑ j, ((x - unit o) j).natAbs < ∑ j, (x j).natAbs := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · by_cases hj : j = i
        · subst hj
          simp only [ho, unit, Option.elim_some, Pi.sub_apply, Pi.single_eq_same,
            decide_eq_true_eq]
          split_ifs <;> omega
        · simp [ho, unit, hj]
      · simp only [ho, unit, Option.elim_some, Pi.sub_apply, Pi.single_eq_same,
          decide_eq_true_eq]
        split_ifs <;> omega
    omega

/-! ## The tree -/

lemma iter_succ (k m : ℕ) (hm : m ≤ gen k) : parent^[m] k + 1 = (k + 1) / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := ih (by omega)
    have h2 : 2 ≤ (k + 1) / 2 ^ m := by
      rw [Nat.le_div_iff_mul_le (by positivity), ← pow_succ']
      exact (Nat.pow_le_pow_right two_pos hm).trans (VStep.gen_bounds k).1
    rw [← e] at h2
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← e, Function.iterate_succ_apply']
    change (parent^[m] k - 1) / 2 + 1 = (parent^[m] k + 1) / 2
    omega

lemma gen_iter (k m : ℕ) (_hm : m ≤ gen k) : gen (parent^[m] k) = gen k - m :=
  Index.gen_iterate m k

lemma iter_gen (k : ℕ) : parent^[gen k] k = 0 :=
  Index.iterate_parent_gen k

lemma gen_desc (a m w : ℕ) (hw : w < 2 ^ m) : gen (descIx a m w) = gen a + m := by
  have h2 := VStep.gen_bounds a
  have h1 : 1 ≤ (a + 1) * 2 ^ m := Nat.mul_pos (by omega) (by positivity)
  have e : descIx a m w + 1 = (a + 1) * 2 ^ m + w := by unfold descIx; omega
  refine VStep.gen_eq _ _ ?_ ?_
  · rw [e, pow_add]
    exact (Nat.mul_le_mul_right _ h2.1).trans (Nat.le_add_right _ _)
  · rw [e, show gen a + m + 1 = (gen a + 1) + m by omega, pow_add]
    calc (a + 1) * 2 ^ m + w < (a + 2) * 2 ^ m := by
          rw [show (a + 2) * 2 ^ m = (a + 1) * 2 ^ m + 2 ^ m by ring]; omega
      _ ≤ 2 ^ (gen a + 1) * 2 ^ m := Nat.mul_le_mul_right _ (by omega)

lemma iter_desc (a m w : ℕ) (hw : w < 2 ^ m) : parent^[m] (descIx a m w) = a := by
  have h1 : 1 ≤ (a + 1) * 2 ^ m := Nat.mul_pos (by omega) (by positivity)
  have e : descIx a m w + 1 = w + (a + 1) * 2 ^ m := by unfold descIx; omega
  have := iter_succ (descIx a m w) m (by rw [gen_desc a m w hw]; omega)
  rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hw] at this
  omega

lemma exists_desc (v m : ℕ) (hm : m ≤ gen v) : ∃ w < 2 ^ m, v = descIx (parent^[m] v) m w := by
  refine ⟨(v + 1) % 2 ^ m, Nat.mod_lt _ (by positivity), ?_⟩
  unfold descIx
  rw [iter_succ v m hm]
  have := Nat.div_add_mod (v + 1) (2 ^ m)
  rw [mul_comm] at this
  omega

lemma mem_genSet (g k : ℕ) : k ∈ genSet g ↔ gen k = g :=
  Index.mem_genSet k g

lemma pos_sum (ω : Marks d) (v m : ℕ) (hm : m ≤ gen v) :
    pos ω v = pos ω (parent^[m] v) + ∑ t ∈ Finset.range m, (ω (parent^[t] v)).1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hg := gen_iter v m (by omega)
    have h0 : parent^[m] v ≠ 0 := by
      intro h
      rw [h] at hg
      have : gen 0 = 0 := by simp [gen, Nat.log2_eq_log_two]
      omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have e : pos ω (parent^[m] v)
        = pos ω (parent^[m + 1] v) + (ω (parent^[m] v)).1 := by
      rw [Function.iterate_succ_apply', hn, pos]
    rw [ih (by omega), e, Finset.sum_range_succ]
    abel

lemma pos_congr (ω ω' : Marks d) (v : ℕ)
    (h : ∀ t < gen v, ω (parent^[t] v) = ω' (parent^[t] v)) : pos ω v = pos ω' v := by
  rw [pos_sum ω v _ le_rfl, pos_sum ω' v _ le_rfl, iter_gen, pos, pos]
  congr 1
  exact Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_range.1 ht)]

lemma alive_iter (ω : Marks d) (v m : ℕ) (h : Alive true ⊤ ω v) :
    Alive true ⊤ ω (parent^[m] v) :=
  Index.alive_parent_iterate true ⊤ ω m v h

/-! ## Choosing a vertex by its rank -/

open scoped Classical in
/-- The number of existing vertices of the generation `g` before `a`. -/
noncomputable def rk (ω : Marks d) (g a : ℕ) : ℕ :=
  ((genSet g).filter fun j => j < a ∧ Alive true ⊤ ω j).card

/-- `a` is the existing vertex of rank `r` of the generation `g`. -/
def Ranked (ω : Marks d) (g r a : ℕ) : Prop := a ∈ genSet g ∧ Alive true ⊤ ω a ∧ rk ω g a = r

lemma ranked_unique {ω : Marks d} {g r a b : ℕ} (ha : Ranked ω g r a) (hb : Ranked ω g r b) :
    a = b := by
  classical
  have key : ∀ x y, Ranked ω g r x → Ranked ω g r y → ¬ x < y := by
    intro x y hx hy hxy
    have : rk ω g x < rk ω g y := by
      refine Finset.card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
      · rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.1.trans hxy, hj.2.2⟩
      · have := hsub (Finset.mem_filter.2 ⟨hx.1, hxy, hx.2.1⟩)
        exact lt_irrefl _ (Finset.mem_filter.1 this).2.1
    rw [hx.2.2, hy.2.2] at this
    exact lt_irrefl _ this
  have h1 := key a b ha hb
  have h2 := key b a hb ha
  omega

lemma rk_lt_Ng (ω : Marks d) (g a : ℕ) (hg : a ∈ genSet g) (ha : Alive true ⊤ ω a) :
    rk ω g a < Ng ω g := by
  classical
  refine Finset.card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.2⟩
  · have := hsub (Finset.mem_filter.2 ⟨hg, ha⟩)
    exact lt_irrefl _ (Finset.mem_filter.1 this).2.1

/-- Ranks depend only on the marks of the generations up to `g`. -/
lemma ranked_congr (ω ω' : Marks d) (g r a : ℕ) (h : ∀ j, gen j ≤ g → ω j = ω' j) :
    Ranked ω g r a ↔ Ranked ω' g r a := by
  classical
  have A : ∀ j ∈ genSet g, (Alive true ⊤ ω j ↔ Alive true ⊤ ω' j) := by
    intro j hj
    rw [mem_genSet] at hj
    have H := BranchLaplace.agree_pos_data true ⊤ ω ω' j fun i hi => by
      refine h i ?_
      have h1 := (VStep.gen_lt_iff j (g + 1)).2 (by omega)
      have h2 := (VStep.gen_lt_iff i (g + 1)).1 (by omega)
      omega
    unfold Alive
    rw [H.2]
  unfold Ranked
  refine and_congr_right fun ha => ?_
  rw [A a ha]
  refine and_congr_right fun _ => ?_
  have : rk ω g a = rk ω' g a := by
    unfold rk
    refine congrArg _ (Finset.filter_congr fun j hj => ?_)
    rw [A j hj]
  rw [this]

lemma measurableSet_ranked (g r a : ℕ) : MeasurableSet {ω : Marks d | Ranked ω g r a} := by
  refine measurableSet_setOfPred.2 (BranchLaplace.measurable_of_agree _ (2 ^ (g + 1)) ?_)
  intro ω ω' h
  refine propext (ranked_congr ω ω' g r a fun j hj => h j ?_)
  have := (VStep.gen_lt_iff j (g + 1)).2 (by omega)
  omega

/-! ## Independence -/

/-- A bound under the condition `Z = z`, for independent `Z` and `Y`. -/
lemma cond_bound {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] [Countable β] [MeasurableSingletonClass β]
    {μ : Measure Ω} {Z : Ω → α} {Y : Ω → β} (hZ : Measurable Z) (hY : Measurable Y)
    (hind : IndepFun Z Y μ) (Φ : α → Prop) (B : α → Set β) (c : ℝ≥0∞)
    (hc : ∀ z, Φ z → μ (Y ⁻¹' B z) ≤ c) :
    μ {ω | Φ (Z ω) ∧ Y ω ∈ B (Z ω)} ≤ c * μ {ω | Φ (Z ω)} := by
  have e1 : {ω | Φ (Z ω) ∧ Y ω ∈ B (Z ω)}
      = ⋃ z : {z // Φ z}, Z ⁻¹' {z.1} ∩ Y ⁻¹' B z.1 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Subtype.exists, exists_prop]
    exact ⟨fun h => ⟨_, h.1, rfl, h.2⟩, fun ⟨z, h1, h2, h3⟩ => h2 ▸ ⟨h1, h3⟩⟩
  have e2 : {ω | Φ (Z ω)} = ⋃ z : {z // Φ z}, Z ⁻¹' {z.1} := by
    ext ω
    simp
  have hm : ∀ z : α, MeasurableSet (Z ⁻¹' {z}) := fun z => hZ (measurableSet_singleton z)
  have hd : Pairwise (Function.onFun Disjoint fun z : {z // Φ z} => Z ⁻¹' {z.1}) := by
    intro x y hxy
    refine Disjoint.preimage _ (Set.disjoint_singleton.2 fun h => hxy (Subtype.ext h))
  rw [e1, e2, measure_iUnion hd fun z => hm _, ← ENNReal.tsum_mul_left,
    measure_iUnion (fun x y hxy => (hd hxy).mono Set.inter_subset_left Set.inter_subset_left)
      fun z => (hm _).inter (hY (Set.to_countable _).measurableSet)]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
    (Set.to_countable _).measurableSet, mul_comm]
  exact mul_le_mul_left (hc _ z.2) _

variable (lam r : ℝ)

instance (p : ℝ) : IsProbabilityMeasure (marksLaw d lam r p) := by
  unfold marksLaw; infer_instance

/-- The steps at distinct vertices are independent steps. -/
lemma map_steps {m : ℕ} (e : Fin m → ℕ) (he : Function.Injective e) :
    (marksLaw d lam r 1).map (fun ω t => (ω (e t)).1) = Measure.pi fun _ : Fin m => stepLaw d := by
  have hco : iIndepFun (fun (i : ℕ) (ω : Marks d) => ω i) (marksLaw d lam r 1) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h2 : iIndepFun (fun (t : Fin m) (ω : Marks d) => (ω (e t)).1) (marksLaw d lam r 1) :=
    (hco.precomp he).comp (fun _ x => x.1) fun _ => measurable_fst
  have hm : ∀ t : Fin m, Measurable fun ω : Marks d => (ω (e t)).1 := fun t =>
    measurable_fst.comp (measurable_pi_apply (e t))
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun t => (hm t).aemeasurable).1 h2]
  congr 1
  funext t
  have h3 : (marksLaw d lam r 1).map (fun ω => ω (e t)) = markLaw d lam r 1 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r 1) (e t)).map_eq
  rw [show (fun ω : Marks d => (ω (e t)).1) = Prod.fst ∘ fun ω => ω (e t) from rfl,
    ← Measure.map_map measurable_fst (by fun_prop), h3, markLaw, Measure.map_fst_prod,
    measure_univ, one_smul]

/-- The last `m` steps below `a` miss `u`: the event that they lead within distance `S` of `u`. -/
lemma pair_bound {S m g g' ra rb a b w u : ℕ} (hw : w < 2 ^ m) (ha : gen a = g) (hg' : g' ≤ g)
    (hu : gen u ≤ g + m) (hbel : ¬ Below a u) (c : ℝ≥0∞)
    (hc : ∀ x : Site d,
      (Measure.pi fun _ : Fin m => stepLaw d) {e | ∑ t, e t = x} ≤ c) :
    marksLaw d lam r 1 {ω | (Ranked ω g ra a ∧ Ranked ω g' rb b) ∧
        dist1 (pos ω u) (pos ω (descIx a m w)) ≤ S}
      ≤ (2 * d + 1 : ℕ) ^ S * c
        * marksLaw d lam r 1 {ω | Ranked ω g ra a ∧ Ranked ω g' rb b} := by
  classical
  set v := descIx a m w with hv
  have hgv : gen v = g + m := by rw [hv, gen_desc a m w hw, ha]
  have hav : parent^[m] v = a := iter_desc a m w hw
  set e : Fin m → ℕ := fun t => parent^[t.1] v with hedef
  have hge : ∀ t : Fin m, gen (e t) = g + m - t.1 := fun t => by
    rw [hedef]
    exact hgv ▸ gen_iter v t.1 (by omega)
  have he : Function.Injective e := by
    intro s t hst
    have h1 := hge s
    rw [hst, hge t] at h1
    ext
    omega
  set P : Finset ℕ := Finset.univ.image e with hP
  set T : Finset ℕ := (Finset.range (2 ^ (g + m + 1) - 1)).filter fun j => j ∉ P with hT
  have hPT : Disjoint P T :=
    Finset.disjoint_left.2 fun j hj hj' => (Finset.mem_filter.1 hj').2 hj
  have hmemT : ∀ j, gen j ≤ g + m → j ∉ P → j ∈ T := fun j hj hjP =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 ((VStep.gen_lt_iff _ _).2 (by omega)), hjP⟩
  have hlow : ∀ j, gen j ≤ g → j ∈ T := by
    intro j hj
    refine hmemT j (by omega) fun h => ?_
    obtain ⟨t, _, ht⟩ := Finset.mem_image.1 h
    have := hge t
    rw [ht] at this
    omega
  have hmemu : ∀ t < gen u, parent^[t] u ∈ T := by
    intro t ht
    have h1 := gen_iter u t ht.le
    refine hmemT _ (by omega) fun h => ?_
    obtain ⟨s, _, hs⟩ := Finset.mem_image.1 h
    have h2 := hge s
    rw [hs, h1] at h2
    have h3 : parent^[m - s.1 + t] u = a := by
      rw [Function.iterate_add_apply, ← hs, hedef]
      dsimp only
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel s.2.le, hav]
    have h4 := gen_iter u (m - s.1 + t) (by omega)
    rw [h3, ha] at h4
    refine hbel ⟨by omega, ?_⟩
    rw [ha, show gen u - g = m - s.1 + t by omega, h3]
  set Z : Marks d → (T → Mark d) := fun ω j => ω j.1 with hZdef
  set Y : Marks d → (Fin m → Site d) := fun ω t => (ω (e t)).1 with hYdef
  set ext : (T → Mark d) → Marks d :=
    fun z j => if h : j ∈ T then z ⟨j, h⟩ else (0, false, false, false) with hext
  have hZ : Measurable Z := Measurable.of_eval fun j => measurable_pi_apply _
  have hY : Measurable Y := by
    refine Measurable.of_eval fun t => ?_
    fun_prop
  have hind : IndepFun Z Y (marksLaw d lam r 1) := by
    have hco : iIndepFun (fun (i : ℕ) (ω : Marks d) => ω i) (marksLaw d lam r 1) :=
      iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
    have h1 := hco.indepFun_finset T P hPT.symm fun i => measurable_pi_apply i
    have hφ : Measurable fun (y : P → Mark d) (t : Fin m) =>
        (y ⟨e t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩).1 :=
      Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply _)
    exact h1.comp measurable_id hφ
  have hagree : ∀ ω : Marks d, ∀ j ∈ T, ω j = ext (Z ω) j := by
    intro ω j hj
    rw [hext]
    simp only [dite_eq_left hj, hZdef]
  have hR : ∀ ω : Marks d, (Ranked ω g ra a ∧ Ranked ω g' rb b)
      ↔ (Ranked (ext (Z ω)) g ra a ∧ Ranked (ext (Z ω)) g' rb b) := fun ω =>
    and_congr (ranked_congr _ _ _ _ _ fun j hj => hagree ω j (hlow j hj))
      (ranked_congr _ _ _ _ _ fun j hj => hagree ω j (hlow j (hj.trans hg')))
  have hpu : ∀ ω : Marks d, pos ω u = pos (ext (Z ω)) u := fun ω =>
    pos_congr _ _ _ fun t ht => hagree ω _ (hmemu t ht)
  have hpa : ∀ ω : Marks d, pos ω a = pos (ext (Z ω)) a := by
    intro ω
    refine pos_congr _ _ _ fun t ht => hagree ω _ (hlow _ ?_)
    rw [gen_iter a t ht.le]
    omega
  have hpv : ∀ ω : Marks d, pos ω v = pos ω a + ∑ t, Y ω t := by
    intro ω
    rw [pos_sum ω v m (by omega), hav,
      ← Fin.sum_univ_eq_sum_range (fun t => (ω (parent^[t] v)).1) m]
  set Φ : (T → Mark d) → Prop :=
    fun z => Ranked (ext z) g ra a ∧ Ranked (ext z) g' rb b with hΦ
  set B : (T → Mark d) → Set (Fin m → Site d) :=
    fun z => {f | dist1 (pos (ext z) u) (pos (ext z) a + ∑ t, f t) ≤ S} with hB
  have e1 : {ω : Marks d | (Ranked ω g ra a ∧ Ranked ω g' rb b) ∧
        dist1 (pos ω u) (pos ω v) ≤ S}
      = {ω | Φ (Z ω) ∧ Y ω ∈ B (Z ω)} := by
    ext ω
    refine and_congr (hR ω) ?_
    rw [hpv ω, hpu ω, hpa ω]
    rfl
  have e2 : {ω : Marks d | Ranked ω g ra a ∧ Ranked ω g' rb b} = {ω | Φ (Z ω)} := by
    ext ω
    exact hR ω
  rw [e1, e2]
  refine cond_bound hZ hY hind Φ B _ fun z _ => ?_
  have hlaw : marksLaw d lam r 1 (Y ⁻¹' B z) = (Measure.pi fun _ : Fin m => stepLaw d) (B z) := by
    rw [← map_steps (d := d) lam r e he, Measure.map_apply hY (Set.to_countable _).measurableSet]
  rw [hlaw]
  set x0 : Site d := pos (ext z) u - pos (ext z) a with hx0
  have hsub : B z ⊆ ⋃ y ∈ ball d S, {f : Fin m → Site d | ∑ t, f t = x0 + y} := by
    intro f hf
    refine Set.mem_iUnion₂.2 ⟨(∑ t, f t) - x0, mem_ball _ _ ?_, ?_⟩
    · refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hf
      simp only [hx0, Pi.sub_apply, Pi.add_apply]
      omega
    · simp
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun y _ => hc (x0 + y)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_left ?_ _
  exact_mod_cast card_ball (d := d) S

/-! ## The union over the choices -/

/-- One choice of the generations of the two ancestors, their ranks and the two paths. -/
def Choice (S m : ℕ) (ω : Marks d) (g g' ra rb l w w' : ℕ) : Prop :=
  ∃ a ∈ genSet g, ∃ b ∈ genSet g',
    w < 2 ^ m ∧ g' ≤ g ∧ gen (descIx b l w') ≤ g + m ∧ ¬ Below a (descIx b l w') ∧
      (Ranked ω g ra a ∧ Ranked ω g' rb b) ∧
      dist1 (pos ω (descIx b l w')) (pos ω (descIx a m w)) ≤ S

lemma choice_bound (S m g g' ra rb l w w' : ℕ) (c : ℝ≥0∞)
    (hc : ∀ x : Site d,
      (Measure.pi fun _ : Fin m => stepLaw d) {e | ∑ t, e t = x} ≤ c) :
    marksLaw d lam r 1 {ω | Choice S m ω g g' ra rb l w w'} ≤ (2 * d + 1 : ℕ) ^ S * c := by
  classical
  set μ := marksLaw d lam r 1 with hμ
  set K : ℝ≥0∞ := (2 * d + 1 : ℕ) ^ S * c with hK
  set E : ℕ × ℕ → Set (Marks d) := fun p => {ω | Ranked ω g ra p.1 ∧ Ranked ω g' rb p.2} with hE
  set F : ℕ × ℕ → Set (Marks d) := fun p =>
    {ω | w < 2 ^ m ∧ g' ≤ g ∧ gen (descIx p.2 l w') ≤ g + m ∧ ¬ Below p.1 (descIx p.2 l w') ∧
      (Ranked ω g ra p.1 ∧ Ranked ω g' rb p.2) ∧
      dist1 (pos ω (descIx p.2 l w')) (pos ω (descIx p.1 m w)) ≤ S} with hF
  have hsub : {ω | Choice S m ω g g' ra rb l w w'} ⊆ ⋃ p ∈ genSet g ×ˢ genSet g', F p := by
    rintro ω ⟨a, ha, b, hb, h⟩
    exact Set.mem_iUnion₂.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, h⟩
  have hF_le : ∀ p ∈ genSet g ×ˢ genSet g', μ (F p) ≤ K * μ (E p) := by
    intro p hp
    by_cases hQ : w < 2 ^ m ∧ g' ≤ g ∧ gen (descIx p.2 l w') ≤ g + m ∧
        ¬ Below p.1 (descIx p.2 l w')
    · refine (measure_mono fun ω h => ?_).trans (pair_bound (d := d) lam r (S := S) (m := m)
        (g := g) (g' := g') (ra := ra) (rb := rb) (a := p.1) (b := p.2) (w := w)
        (u := descIx p.2 l w') hQ.1 ((mem_genSet _ _).1 (Finset.mem_product.1 hp).1) hQ.2.1
        hQ.2.2.1 hQ.2.2.2 c hc)
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
    · have : F p = ∅ := Set.eq_empty_of_forall_notMem fun ω h =>
        hQ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      rw [this, measure_empty]
      exact zero_le
  have hE1 : ∑ p ∈ genSet g ×ˢ genSet g', μ (E p) ≤ 1 := by
    rw [← measure_univ (μ := μ)]
    refine sum_measure_le_measure_univ (fun p _ => ?_) fun p _ q _ hpq => ?_
    · exact ((measurableSet_ranked (d := d) g ra p.1).inter
        (measurableSet_ranked g' rb p.2)).nullMeasurableSet
    · refine (Set.disjoint_left.2 fun ω h1 h2 => hpq ?_).aedisjoint
      exact Prod.ext (ranked_unique h1.1 h2.1) (ranked_unique h1.2 h2.2)
  calc μ {ω | Choice S m ω g g' ra rb l w w'}
      ≤ ∑ p ∈ genSet g ×ˢ genSet g', μ (F p) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ p ∈ genSet g ×ˢ genSet g', K * μ (E p) := Finset.sum_le_sum hF_le
    _ = K * ∑ p ∈ genSet g ×ˢ genSet g', μ (E p) := by rw [Finset.mul_sum]
    _ ≤ K * 1 := mul_le_mul_right hE1 _
    _ = K := mul_one _

/-- A far meeting is one of the choices with `m = 4 S`. -/
lemma cover (S m N M : ℕ) (hm : m = 4 * S) (hm0 : 0 < m) (ω : Marks d) (i u v : ℕ) (hi : i ≤ N)
    (hsmall : ∀ j < i, Ng ω j ≤ M) (hv : gen v = i) (hu : gen u ≤ i)
    (hau : Alive true ⊤ ω u) (hav : Alive true ⊤ ω v) (hfar : ¬ Close (8 * S) u v)
    (hdist : dist1 (pos ω u) (pos ω v) ≤ S) :
    ∃ g ≤ N, ∃ g' ≤ N, ∃ ra < M, ∃ rb < M, ∃ l ≤ m, ∃ w < 2 ^ m, ∃ w' < 2 ^ m,
      Choice S m ω g g' ra rb l w w' := by
  have hmi : m < i := by
    by_contra h
    have h0 : ∀ x, Below 0 x := fun x => by
      have : gen 0 = 0 := by simp [gen, Nat.log2_eq_log_two]
      exact ⟨by omega, by rw [this, Nat.sub_zero, iter_gen]⟩
    refine hfar ⟨0, h0 u, h0 v, ?_⟩
    have : gen 0 = 0 := by simp [gen, Nat.log2_eq_log_two]
    omega
  set g := i - m with hg
  set a := parent^[m] v with ha
  have hga : gen a = g := by rw [ha, gen_iter v m (by omega), hv]
  obtain ⟨w, hw, hvw⟩ := exists_desc v m (by omega)
  rw [← ha] at hvw
  have haa : Alive true ⊤ ω a := alive_iter ω v m hav
  have hnb : ¬ Below a u := by
    intro h
    refine hfar ⟨a, h, ⟨by omega, ?_⟩, by omega⟩
    rw [hga, ha, show gen v - g = m by omega]
  have hga' : a ∈ genSet g := (mem_genSet _ _).2 hga
  have hra : rk ω g a < M := (rk_lt_Ng ω g a hga' haa).trans_le (hsmall g (by omega))
  obtain ⟨b, g', l, w', hg', hgb, hab, hl, hw', hub⟩ : ∃ b g' l w', g' ≤ g ∧ gen b = g' ∧
      Alive true ⊤ ω b ∧ l ≤ m ∧ w' < 2 ^ m ∧ u = descIx b l w' := by
    by_cases h : gen u ≤ g
    · refine ⟨u, gen u, 0, 0, h, rfl, hau, by omega, by positivity, ?_⟩
      simp [descIx]
    · obtain ⟨w', hw', huw⟩ := exists_desc u (gen u - g) (by omega)
      refine ⟨parent^[gen u - g] u, g, gen u - g, w', le_rfl, ?_, alive_iter ω u _ hau,
        by omega, hw'.trans_le (Nat.pow_le_pow_right two_pos (by omega)), huw⟩
      rw [gen_iter u _ (by omega)]
      omega
  have hgb' : b ∈ genSet g' := (mem_genSet _ _).2 hgb
  have hrb : rk ω g' b < M := (rk_lt_Ng ω g' b hgb' hab).trans_le (hsmall g' (by omega))
  refine ⟨g, by omega, g', by omega, rk ω g a, hra, rk ω g' b, hrb, l, hl, w, hw, w', hw',
    a, hga', b, hgb', hw, hg', ?_, ?_, ⟨⟨hga', haa, rfl⟩, ⟨hgb', hab, rfl⟩⟩, ?_⟩
  · rw [← hub]; omega
  · rw [← hub]; exact hnb
  · rw [← hub, ← hvw]; exact hdist

/-- The bound for the event of a far meeting, with all sizes as parameters. -/
lemma meet_bound (S m N M : ℕ) (hm : m = 4 * S) (hm0 : 0 < m) (c : ℝ≥0∞)
    (hc : ∀ x : Site d,
      (Measure.pi fun _ : Fin m => stepLaw d) {e | ∑ t, e t = x} ≤ c) :
    marksLaw d lam r 1 {ω | ∃ i ≤ N, (∀ j < i, Ng ω j ≤ M) ∧ ∃ u v : ℕ, gen v = i ∧ gen u ≤ i ∧
        Alive true ⊤ ω u ∧ Alive true ⊤ ω v ∧ ¬ Close (8 * S) u v ∧
        dist1 (pos ω u) (pos ω v) ≤ S}
      ≤ ((N + 1) * (N + 1) * M * M * (m + 1) * 2 ^ m * 2 ^ m : ℕ)
        * ((2 * d + 1 : ℕ) ^ S * c) := by
  set Par := Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range M ×ˢ Finset.range M
    ×ˢ Finset.range (m + 1) ×ˢ Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ m) with hPar
  have hcard : Par.card = (N + 1) * (N + 1) * M * M * (m + 1) * 2 ^ m * 2 ^ m := by
    simp only [hPar, Finset.card_product, Finset.card_range, mul_assoc]
  refine (measure_mono (t := ⋃ p ∈ Par,
    {ω | Choice S m ω p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2})
    ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
  · rintro ω ⟨i, hi, hsmall, u, v, hv, hu, hau, hav, hfar, hdist⟩
    obtain ⟨g, hg, g', hg', ra, hra, rb, hrb, l, hl, w, hw, w', hw', h⟩ :=
      cover S m N M hm hm0 ω i u v hi hsmall hv hu hau hav hfar hdist
    refine Set.mem_iUnion₂.2 ⟨(g, g', ra, rb, l, w, w'), ?_, h⟩
    simp only [hPar, Finset.mem_product, Finset.mem_range]
    omega
  · rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p _ => choice_bound lam r S m _ _ _ _ _ _ _ c hc

end FarProof

open FarProof in
theorem FarStmt_holds : FarStmt := by
  intro point k h _ _ hh
  set S := Sh h with hS
  have hS1 : S = 1000 * h := by rw [hS]; unfold Sh Hh; omega
  have hS0 : 0 < S := by omega
  set m := 4 * S with hm
  obtain ⟨C, hC0, hC⟩ := point (2 * S)
  refine ⟨((h : ℝ) + 2) ^ 2 * ((m : ℝ) + 1) * (2 ^ m) ^ 2 * 6 ^ S * C, 1, fun d hd lam r => ?_⟩
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  set c : ℝ := C / (d : ℝ) ^ (2 * S) with hc
  have hc0 : 0 ≤ c := div_nonneg hC0.le (by positivity)
  have hstep : ∀ x : Site d,
      (Measure.pi fun _ : Fin m => stepLaw d) {e | ∑ t, e t = x} ≤ ENNReal.ofReal c := by
    intro x
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc0]
    exact hC d hd0 m (by omega) x
  set N := (2 * d) ^ a₀ k + h with hN
  set M := (2 * d) ^ m₀ k with hM
  have H := meet_bound (d := d) lam r S m N M hm (by omega) _ hstep
  have H' : (marksLaw d lam r 1).real {ω | FarMeet k h ω}
      ≤ (((N + 1) * (N + 1) * M * M * (m + 1) * 2 ^ m * 2 ^ m : ℕ) : ℝ)
        * (((2 * d + 1 : ℕ) : ℝ) ^ S * c) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        ENNReal.ofReal_ne_top)) H
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc0] at this
  refine H'.trans ?_
  set D : ℝ := 2 * (d : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hNR : ((N : ℝ) + 1) ≤ ((h : ℝ) + 2) * D ^ a₀ k := by
    have h1 : (1 : ℝ) ≤ D ^ a₀ k := one_le_pow₀ hD1
    have e : (N : ℝ) = D ^ a₀ k + h := by rw [hN, hD]; push_cast; ring
    have h2 : (h : ℝ) * 1 ≤ h * D ^ a₀ k := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    rw [e]
    nlinarith
  have hMR : (M : ℝ) = D ^ m₀ k := by rw [hM, hD]; push_cast; ring
  have hstepR : ((2 * d + 1 : ℕ) : ℝ) ^ S * c ≤ 6 ^ S * C / D ^ S := by
    have h1 : ((2 * d + 1 : ℕ) : ℝ) ^ S ≤ (3 * (d : ℝ)) ^ S := by
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_right h1 hc0).trans (le_of_eq ?_)
    rw [hc, hD, show (6 : ℝ) = 3 * 2 by norm_num, two_mul S, pow_add, mul_pow, mul_pow, mul_pow]
    field_simp
  have htau : tauOf d = D⁻¹ := by rw [tauOf, hD, one_div]
  have hexp : D ^ (2 * a₀ k + 2 * m₀ k) / D ^ S ≤ tauOf d ^ (k + 1) := by
    rw [htau, inv_pow, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity), ← pow_add]
    refine pow_le_pow_right₀ hD1 ?_
    unfold a₀ m₀
    omega
  have hcount : (((N + 1) * (N + 1) * M * M * (m + 1) * 2 ^ m * 2 ^ m : ℕ) : ℝ)
      ≤ ((h : ℝ) + 2) ^ 2 * ((m : ℝ) + 1) * (2 ^ m) ^ 2 * D ^ (2 * a₀ k + 2 * m₀ k) := by
    have e : (((N + 1) * (N + 1) * M * M * (m + 1) * 2 ^ m * 2 ^ m : ℕ) : ℝ)
        = ((N : ℝ) + 1) ^ 2 * ((M : ℝ) ^ 2 * (((m : ℝ) + 1) * (2 ^ m) ^ 2)) := by
      push_cast
      ring
    rw [e, hMR]
    have h1 : ((N : ℝ) + 1) ^ 2 ≤ (((h : ℝ) + 2) * D ^ a₀ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hNR 2
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
    rw [pow_add, two_mul (a₀ k), two_mul (m₀ k), pow_add, pow_add]
    ring
  calc _ ≤ (((h : ℝ) + 2) ^ 2 * ((m : ℝ) + 1) * (2 ^ m) ^ 2 * D ^ (2 * a₀ k + 2 * m₀ k))
        * (6 ^ S * C / D ^ S) :=
        mul_le_mul hcount hstepR (mul_nonneg (by positivity) hc0) (by positivity)
    _ = (((h : ℝ) + 2) ^ 2 * ((m : ℝ) + 1) * (2 ^ m) ^ 2 * 6 ^ S * C)
        * (D ^ (2 * a₀ k + 2 * m₀ k) / D ^ S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (mul_nonneg (by positivity) hC0.le)

end ArwHighDim.Seeded
