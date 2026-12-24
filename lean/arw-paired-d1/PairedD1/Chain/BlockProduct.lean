/-
`BlockProduct`: the law of the terminal bits on an interval is at most a constant
times the product of the laws on the blocks of a partition.

The law of the terminal bits is that of the time-zero bits under the conditioning by the reverse
test. The reverse test on the interval implies the reverse tests on the blocks, the data on
disjoint blocks are independent before conditioning, and the reverse test on `m` sites has
probability `(m + 1) / 2 ^ m`.
-/
import PairedD1.Chain.LineTransient
import ArwStacks.RestLine
import ArwStacks.ShiftBijection
import ArwStacks.SelectionProb
import ArwStacks.ShiftsPreserve
import ArwStacks.CountCocycle
import ArwStacks.AllMeasurable
import ArwStacks.RestrictIndep
import Mathlib.Probability.Independence.InfinitePi

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwHyper
open scoped Topology ENNReal NNReal

namespace ArwPaired

namespace BlockAux

/-- The stacks of an interval of `n` sites. -/
abbrev Stacks (n : ℕ) := Env (fun _ : Fin n => Bool)

/-- The law of the two stacks before conditioning. -/
noncomputable abbrev full (M : Model) (n : ℕ) : Measure (Stacks n) := (lineZ n).law (M.all (Fin n))

/-- The time-zero bits. -/
def bits0 {n : ℕ} (e : Stacks n) : Fin n → Bool := fun i => e.2 i 0

/-- The site `a + j`. -/
def emb {n m a : ℕ} (h : a + m ≤ n) (j : Fin m) : Fin n := ⟨a + j.1, by have := j.2; omega⟩

/-- The stacks of the block of `m` sites after `a` sites. -/
def sub {n m a : ℕ} (h : a + m ≤ n) (e : Stacks n) : Stacks m :=
  (fun j => e.1 (emb h j), fun j => e.2 (emb h j))

lemma measurable_bits0 (n : ℕ) : Measurable (bits0 (n := n)) :=
  Measurable.of_eval fun i => (measurable_pi_apply (0 : ℤ)).comp
    ((measurable_pi_apply i).comp measurable_snd)

lemma measurable_sub {n m a : ℕ} (h : a + m ≤ n) : Measurable (sub h) :=
  (Measurable.of_eval fun j => (measurable_pi_apply (emb h j)).comp measurable_fst).prodMk
    (Measurable.of_eval fun j => (measurable_pi_apply (emb h j)).comp measurable_snd)

lemma emb_injective {n m a : ℕ} (h : a + m ≤ n) : Function.Injective (emb h) := by
  intro j k hjk
  simp only [emb, Fin.mk.injEq] at hjk
  exact Fin.ext (by omega)

lemma count_zero (s : ℤ → Bool) (S : Set Bool) : ArwStacks.count s S 0 = 0 := by
  simp [ArwStacks.count]

lemma count_nonpos (s : ℤ → Bool) (S : Set Bool) {ℓ : ℤ} (h : ℓ ≤ 0) :
    ArwStacks.count s S ℓ ≤ 0 := by
  classical
  unfold ArwStacks.count
  rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, zero_sub, neg_nonpos]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num

/-- Where a jump on the line lands. -/
lemma head_iff {N : ℕ} (i j : Fin N) (b : Bool) :
    (lineZ N).head i b = some j ↔ (if b then j.1 = i.1 + 1 else j.1 + 1 = i.1) := by
  have hj := j.2
  have hi := i.2
  cases b
  · change (if i.1 = 0 then none else some (⟨i.1 - 1, by omega⟩ : Fin N)) = some j ↔ j.1 + 1 = i.1
    split_ifs with h0
    · simp only [false_iff]
      omega
    · rw [Option.some.injEq, Fin.ext_iff]
      change i.1 - 1 = j.1 ↔ _
      omega
  · change (if h : i.1 + 1 < N then some (⟨i.1 + 1, h⟩ : Fin N) else none) = some j ↔ j.1 = i.1 + 1
    split_ifs with h0
    · rw [Option.some.injEq, Fin.ext_iff]
      change i.1 + 1 = j.1 ↔ _
      omega
    · simp only [false_iff]
      omega

/-- The reverse test on an interval implies the reverse test on each of its blocks. -/
lemma sub_mem_Gev {n m a : ℕ} (h : a + m ≤ n) {e : Stacks n} (he : e ∈ (lineZ n).Gev) :
    sub h e ∈ (lineZ m).Gev := by
  intro w hw
  set w' : Fin n → ℕ := Function.extend (emb h) w 0 with hw'
  have hinj := emb_injective h
  have hw'e : ∀ j, w' (emb h j) = w j := fun j => hinj.extend_apply _ _ _
  have hw'o : ∀ i, (¬ ∃ j, emb h j = i) → w' i = 0 := fun i hi =>
    Function.extend_apply' _ _ _ hi
  have hne : w' ≠ 0 := fun h0 => hw (funext fun j => by rw [← hw'e, h0]; rfl)
  obtain ⟨j, hj⟩ := he w' hne
  set y : Fin n → ℤ := dep e.2 (fun i => -(w' i : ℤ)) - dep e.2 0 with hy
  have hy0 : ∀ i, w' i = 0 → y i = 0 := fun i hi => by
    simp [hy, dep, bit, hi]
  have hyle : ∀ i, y i ≤ 0 := by
    intro i
    rcases Nat.eq_zero_or_pos (w' i) with h0 | h0
    · exact (hy0 i h0).le
    · simp only [hy, dep, bit, Pi.sub_apply, Pi.zero_apply]
      split_ifs <;> omega
  have harr : (lineZ n).arr e.1 y j ≤ 0 :=
    Finset.sum_nonpos fun i _ => count_nonpos _ _ (hyle i)
  obtain ⟨j₀, rfl⟩ : ∃ j₀, emb h j₀ = j := by
    by_contra hc
    rw [hw'o j hc] at hj
    omega
  refine ⟨j₀, ?_⟩
  have key : (lineZ m).arr (sub h e).1
      (dep (sub h e).2 (fun i => -(w i : ℤ)) - dep (sub h e).2 0) j₀
        = (lineZ n).arr e.1 y (emb h j₀) := by
    refine Fintype.sum_of_injective (emb h) hinj _ _ (fun i hi => ?_) fun k => ?_
    · rw [hy0 i (hw'o i hi), count_zero]
    · have hyk : (dep (sub h e).2 (fun i => -(w i : ℤ)) - dep (sub h e).2 0) k
          = y (emb h k) := by
        simp only [hy, dep, bit, sub, Pi.sub_apply, Pi.zero_apply, hw'e]
      have hset : {b | (lineZ m).head k b = some j₀}
          = {b | (lineZ n).head (emb h k) b = some (emb h j₀)} := by
        ext b
        change (lineZ m).head k b = some j₀ ↔ (lineZ n).head (emb h k) b = some (emb h j₀)
        rw [head_iff, head_iff]
        cases b
        · change j₀.1 + 1 = k.1 ↔ a + j₀.1 + 1 = a + k.1
          omega
        · change j₀.1 = k.1 + 1 ↔ a + j₀.1 = a + k.1 + 1
          omega
      rw [hyk, hset]
      rfl
  rw [key, ← hw'e]
  exact hj

/-- Keeping an injective family of coordinates of a product of equal laws. -/
lemma map_comp_pi {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) :
    (Measure.pi fun _ : Fin n => μ).map (fun x => x ∘ f) = Measure.pi fun _ : Fin m => μ := by
  have hm : Measurable fun x : Fin n → α => x ∘ f :=
    Measurable.of_eval fun j => measurable_pi_apply (f j)
  refine (Measure.pi_eq fun t ht => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
  have e : (fun x : Fin n → α => x ∘ f) ⁻¹' Set.univ.pi t
      = Set.univ.pi (Function.extend f t fun _ => Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro h i
      by_cases hi : ∃ j, f j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hf.extend_apply]
        exact h j
      · rw [Function.extend_apply' _ _ _ hi]
        trivial
    · intro h j
      have := h (f j)
      rwa [hf.extend_apply] at this
  rw [e, Measure.pi_pi]
  refine (Fintype.prod_of_injective f hf (fun j => μ (t j)) _ (fun i hi => ?_) fun j => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hi), measure_univ]
  · rw [hf.extend_apply]

/-- A block of an i.i.d. family over an interval. -/
lemma map_comp_infinitePi (μ : Measure (ℤ → Bool)) [IsProbabilityMeasure μ] {m n : ℕ}
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    (Measure.infinitePi fun _ : Fin n => μ).map (fun x => x ∘ f)
      = Measure.infinitePi fun _ : Fin m => μ := by
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
  exact map_comp_pi μ f hf

lemma full_prob (M : Model) (n : ℕ) : IsProbabilityMeasure (full M n) := by
  have : IsProbabilityMeasure (M.all (Fin n)) := by unfold Model.all; infer_instance
  have : IsProbabilityMeasure (lineZ n).dirLaw := by unfold Net.dirLaw; infer_instance
  unfold full Net.law
  infer_instance

/-- A block of the stacks has the law of the stacks of an interval of its length. -/
lemma map_sub (M : Model) {n m a : ℕ} (h : a + m ≤ n) : (full M n).map (sub h) = full M m := by
  have e : sub h = Prod.map (fun x : Fin n → ℤ → Bool => x ∘ emb h)
      (fun x : Fin n → ℤ → Bool => x ∘ emb h) := rfl
  have hm : Measurable fun x : Fin n → ℤ → Bool => x ∘ emb h :=
    Measurable.of_eval fun j => measurable_pi_apply (emb h j)
  have h1 : IsProbabilityMeasure (M.all (Fin n)) := by unfold Model.all; infer_instance
  have h2 : IsProbabilityMeasure (lineZ n).dirLaw := by unfold Net.dirLaw; infer_instance
  have hd : (lineZ n).dirLaw.map (fun x : Fin n → ℤ → Bool => x ∘ emb h) = (lineZ m).dirLaw :=
    map_comp_infinitePi (Measure.infinitePi fun _ : ℤ => (coin (1 / 2)).toMeasure) (emb h)
      (emb_injective h)
  have hb : (M.all (Fin n)).map (fun x : Fin n → ℤ → Bool => x ∘ emb h) = M.all (Fin m) :=
    map_comp_infinitePi M.bits (emb h) (emb_injective h)
  change ((lineZ n).dirLaw.prod (M.all (Fin n))).map (sub h)
    = (lineZ m).dirLaw.prod (M.all (Fin m))
  rw [e, ← hd, ← hb]
  exact (Measure.map_prod_map _ _ hm hm).symm

/-- The data on disjoint sets of sites are independent under a product bit law. -/
lemma indep_restrict {n h : ℕ} (net : Net (Fin n) fun _ => Bool) (ρ : Fin n → Measure (ℤ → Bool))
    [∀ i, IsProbabilityMeasure (ρ i)] (S : Fin h → Finset (Fin n))
    (hS : Pairwise fun k l => Disjoint (S k) (S l)) :
    iIndepFun (fun k (ω : Stacks n) => restrictEnv (S k) ω) (net.law (Measure.infinitePi ρ)) := by
  let P : Fin n → Measure ((ℤ → Bool) × (ℤ → Bool)) := fun i =>
    (Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure).prod (ρ i)
  have hE : MeasurePreserving (fun (ω : Stacks n) i => (ω.1 i, ω.2 i))
      (net.law (Measure.infinitePi ρ)) (Measure.infinitePi P) := by
    have h := ArwStacks.Indep.pairs
      (fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure) ρ
    unfold Net.law Net.dirLaw
    rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
    exact h
  have hg : ∀ k, Measurable fun x : (i : S k) → (ℤ → Bool) × (ℤ → Bool) =>
      ((fun i => (x i).1, fun i => (x i).2) : Env fun _ : S k => Bool) := fun k => by fun_prop
  have h := (ArwStacks.Indep.blocks P S hS).comp _ hg
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro T s hs
  have hm : ∀ k ∈ T, MeasurableSet
      ((fun (x : Fin n → (ℤ → Bool) × (ℤ → Bool)) =>
        ((fun i => (x i.1).1, fun i => (x i.1).2) : Env fun _ : S k => Bool)) ⁻¹' s k) :=
    fun k hk => (show Measurable fun (x : Fin n → (ℤ → Bool) × (ℤ → Bool)) =>
      ((fun i => (x i.1).1, fun i => (x i.1).2) : Env fun _ : S k => Bool) by fun_prop) (hs k hk)
  have e : (⋂ k ∈ T, (restrictEnv (S k) : Stacks n → _) ⁻¹' s k)
      = (fun (ω : Stacks n) i => (ω.1 i, ω.2 i)) ⁻¹' ⋂ k ∈ T,
        (fun (x : Fin n → (ℤ → Bool) × (ℤ → Bool)) =>
          ((fun i => (x i.1).1, fun i => (x i.1).2) : Env fun _ : S k => Bool)) ⁻¹' s k := by
    simp only [Set.preimage_iInter]
    rfl
  rw [e]
  refine Eq.trans (hE.measure_preimage (Finset.measurableSet_biInter T hm).nullMeasurableSet)
    ((h T hs).trans (Finset.prod_congr rfl fun k hk => ?_))
  exact (hE.measure_preimage (hm k hk).nullMeasurableSet).symm

/-- The probability of the reverse test on `n` sites. -/
noncomputable abbrev cst (n : ℕ) : ℝ := ((n : ℝ) + 1) * (1 / 2) ^ n

/-- The law of the terminal bits through the time-zero bits on the event of the reverse test. -/
lemma key (M : Model) (n : ℕ) (hstat : Stationary (M.all (Fin n))) (A : Set (Fin n → Bool)) :
    (full M n).real ((lineZ n).Gev ∩ bits0 ⁻¹' A)
      = ((lineZ n).stat (M.all (Fin n))).real A * cst n := by
  have htr := LineAux.transient_lineZ n
  have hP := full_prob M n
  have hmeas : AllMeasurable (lineZ n) := AllMeasurable_holds _
  have hG : MeasurableSet (lineZ n).Gev := hmeas.2.1
  have hsel := SelectionProb_holds (net := lineZ n) (ν := M.all (Fin n)) hstat htr
  have hline : full M n (lineZ n).Fev = ((n : ℝ≥0∞) + 1) / 2 ^ n := by
    refine LineProb_holds n (lineZ n) (M.all (Fin n)) hstat (fun i b => ?_) (fun i => rfl)
      fun i => rfl
    have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have h3 : min (2⁻¹ : ℝ≥0∞) 1 = 2⁻¹ := min_eq_left (ENNReal.inv_le_one.2 one_le_two)
    cases b <;> simp only [lineZ, coin, PMF.ofFintype_apply, Bool.cond_true, Bool.cond_false, h2, h3,
      ENNReal.one_sub_inv_two]
  have hGev : full M n (lineZ n).Gev = ((n : ℝ≥0∞) + 1) / 2 ^ n := by
    rw [← hline]
    exact hsel.2.2.trans hsel.2.1.symm
  have hGreal : (full M n).real (lineZ n).Gev = cst n := by
    rw [measureReal_def, hGev, ENNReal.toReal_div, ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    unfold cst
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hG0 : full M n (lineZ n).Gev ≠ 0 := by
    rw [hGev]
    exact (ENNReal.div_pos (by simp) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).ne'
  -- the terminal bits are the time-zero bits after the shift
  set F : Set (Stacks n) := bits0 ⁻¹' A with hF
  have hFm : MeasurableSet F := measurable_bits0 n (MeasurableSet.of_discrete)
  have hmap : Measure.map ((lineZ n).Phi 1) ((lineZ n).lawF (M.all (Fin n)))
      = (lineZ n).lawG (M.all (Fin n)) :=
    ShiftBijection_holds CountCocycle_holds (ShiftsPreserve_holds _ _) hmeas hstat htr 1
  have hPhi : AEMeasurable ((lineZ n).Phi 1) ((lineZ n).lawF (M.all (Fin n))) :=
    (ArwStacks.Bij.measure_inter_preimage_Phi (net := lineZ n) (ν := M.all (Fin n))
      CountCocycle_holds (ShiftsPreserve_holds _ _) hmeas hstat htr 1).1.aemeasurable
  have hpre : (lineZ n).Phi 1 ⁻¹' F = (fun e => (lineZ n).eta e 1) ⁻¹' A := by
    ext e
    have : bits0 ((lineZ n).Phi 1 e) = (lineZ n).eta e 1 := by
      funext i
      simp only [bits0, Net.Phi, ArwStacks.shift, shiftBits, Net.eta, add_zero]
    simp only [hF, Set.mem_preimage, this]
  have heta : Measurable fun e : Stacks n => (lineZ n).eta e 1 := by
    have hz := hmeas.2.2.1 1
    refine Measurable.of_eval fun i => ?_
    have h2 : Measurable fun p : Stacks n × ℤ => p.1.2 i p.2 :=
      measurable_from_prod_countable_left fun k => (measurable_pi_apply k).comp
        ((measurable_pi_apply i).comp measurable_snd)
    exact h2.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hz))
  have hcond : ((lineZ n).lawG (M.all (Fin n))).real F
      = ((lineZ n).stat (M.all (Fin n))).real A := by
    unfold Net.stat
    rw [map_measureReal_apply heta (MeasurableSet.of_discrete), ← hmap, measureReal_def,
      measureReal_def, Measure.map_apply_of_aemeasurable hPhi hFm, hpre]
  rw [← hcond, ← hGreal]
  unfold Net.lawG
  rw [measureReal_def, measureReal_def, measureReal_def, cond_apply hG, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  have : (full M n (lineZ n).Gev).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hG0, measure_ne_top _ _⟩
  unfold full at this ⊢
  field_simp

end BlockAux

open BlockAux in
/-- The product inequality for the law of the terminal bits. -/
theorem BlockProduct_holds : AllStationary → BlockProduct := by
  intro hst M h s h0 hstep E
  have hmono : ∀ j ≤ h, ∀ i ≤ j, s i ≤ s j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.of_le_succ hi with hi | hi
      · exact (ih (by omega) i hi).trans (hstep j (by omega))
      · rw [hi]
  have hsum : ∀ k ≤ h, ∑ i ∈ Finset.range k, (s (i + 1) - s i) = s k := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      have := hstep k (by omega)
      omega
  have hle : ∀ i : Fin h, s i + (s (i.1 + 1) - s i) ≤ s h := by
    intro i
    have h1 := hstep i.1 i.2
    have h2 := hmono h le_rfl (i.1 + 1) i.2
    omega
  set N := s h with hN
  set A : Set (Fin N → Bool) := {x | ∀ i < h, block (s i) (s (i + 1) - s i) x ∈ E i} with hA
  have hP := full_prob M N
  -- independence of the blocks
  set S : Fin h → Finset (Fin N) := fun i => Finset.univ.image (emb (hle i)) with hS
  have hdisj : Pairwise fun k l => Disjoint (S k) (S l) := by
    intro k l hkl
    refine Finset.disjoint_left.2 fun x hk hl => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hl
    simp only [emb, Fin.mk.injEq] at hb
    have ha := a.2
    have hb' := b.2
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · have := hmono l.1 l.2.le (k.1 + 1) hlt
      omega
    · have := hmono k.1 k.2.le (l.1 + 1) hlt
      omega
  have hind : iIndepFun (fun i => sub (hle i)) (full M N) := by
    have h1 := indep_restrict (lineZ N) (fun _ => M.bits) S hdisj
    have hmem : ∀ (i : Fin h) j, emb (hle i) j ∈ S i := fun i j =>
      Finset.mem_image_of_mem _ (Finset.mem_univ j)
    refine h1.comp (fun i ρ => (fun j => ρ.1 ⟨emb (hle i) j, hmem i j⟩,
      fun j => ρ.2 ⟨emb (hle i) j, hmem i j⟩)) fun i => ?_
    exact (Measurable.of_eval fun j => (measurable_pi_apply
        (⟨emb (hle i) j, hmem i j⟩ : S i)).comp measurable_fst).prodMk
      (Measurable.of_eval fun j => (measurable_pi_apply
        (⟨emb (hle i) j, hmem i j⟩ : S i)).comp measurable_snd)
  set C : (i : Fin h) → Set (Stacks (s (i.1 + 1) - s i)) := fun i =>
    (lineZ _).Gev ∩ bits0 ⁻¹' E i with hC
  have hCm : ∀ i, MeasurableSet (C i) := fun i =>
    (AllMeasurable_holds (net := lineZ (s (i.1 + 1) - s i))).2.1.inter
      (measurable_bits0 _ (MeasurableSet.of_discrete))
  have hincl : (lineZ N).Gev ∩ bits0 ⁻¹' A ⊆ ⋂ i ∈ Finset.univ, sub (hle i) ⁻¹' C i := by
    rintro e ⟨hG, hbits⟩
    refine Set.mem_iInter₂.2 fun i _ => ⟨sub_mem_Gev (hle i) hG, ?_⟩
    have e1 : bits0 (sub (hle i) e) = block (s i) (s (i.1 + 1) - s i) (bits0 e) := by
      funext k
      have hk : s i + k.1 < N := by
        have := hle i
        have := k.2
        omega
      rw [block, dite_eq_left hk]
      rfl
    change bits0 (sub (hle i) e) ∈ E i
    rw [e1]
    exact hbits i.1 i.2
  have hprod : (full M N).real (⋂ i ∈ Finset.univ, sub (hle i) ⁻¹' C i)
      = ∏ i : Fin h, (full M (s (i.1 + 1) - s i)).real (C i) := by
    rw [measureReal_def, hind.measure_inter_preimage_eq_mul Finset.univ (fun i _ => hCm i),
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [measureReal_def, ← map_sub M (hle i),
      Measure.map_apply (measurable_sub (hle i)) (hCm i)]
  have hmain : ((lineZ N).stat (M.all (Fin N))).real A * cst N
      ≤ ∏ i ∈ Finset.range h,
        (((lineZ (s (i + 1) - s i)).stat (M.all _)).real (E i) * cst (s (i + 1) - s i)) := by
    rw [← key M N (hst M (Fin N)) A, ← Fin.prod_univ_eq_prod_range
      (fun i => ((lineZ (s (i + 1) - s i)).stat (M.all _)).real (E i) * cst (s (i + 1) - s i)) h]
    refine (measureReal_mono hincl).trans_eq (hprod.trans ?_)
    exact Finset.prod_congr rfl fun i _ => key M _ (hst M (Fin _)) _
  have hcst : ∏ i ∈ Finset.range h,
      (((lineZ (s (i + 1) - s i)).stat (M.all _)).real (E i) * cst (s (i + 1) - s i))
        = (∏ i ∈ Finset.range h, (((s (i + 1) - s i : ℕ) : ℝ) + 1))
          * (∏ i ∈ Finset.range h, ((lineZ (s (i + 1) - s i)).stat (M.all _)).real (E i))
          * (1 / 2) ^ N := by
    unfold cst
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      hsum h le_rfl]
    ring
  rw [hcst] at hmain
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hN1]
  refine le_of_mul_le_mul_right ?_ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) N)
  rw [mul_assoc]
  exact hmain

end ArwPaired
