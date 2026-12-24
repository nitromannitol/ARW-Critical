/-
Lines 399-405 and 747-749 of the text: the least solutions exist, almost surely under `P^L`,
for every integer source at once. Used by L1a, L2a and `P1_SolAE`.

The premise gives least solutions under the fair arrows. Pinning the arrows at index zero gives a
law which is absolutely continuous with respect to the fair one, so they exist under `P^L` too.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal Matrix

namespace ArwHyper

namespace LeastAE

/-! ### The walk on an interval leaves it -/

/-- `(x + 1) (m - x)` -/
def lyap (m : ℕ) (x : ℝ) : ℝ := (x + 1) * (m - x)

lemma coin_half (b : Bool) : ((coin (1 / 2)) b).toReal = 1 / 2 := by
  have h : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h1 : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
    rw [h]; exact min_eq_left (ENNReal.inv_le_one.2 one_le_two)
  cases b <;> simp [coin, ENNReal.one_sub_inv_two]

lemma lineZ_P (m : ℕ) (i j : Fin m) :
    (lineZ m).P i j = (if j.1 = i.1 + 1 then 1 / 2 else 0)
      + (if j.1 + 1 = i.1 then 1 / 2 else 0) := by
  have ht : ((lineZ m).head i true = some j) ↔ j.1 = i.1 + 1 := by
    simp only [lineZ, Bool.cond_true]
    split
    · rw [Option.some_inj, Fin.ext_iff]; exact eq_comm
    · have := j.2
      simp only [reduceCtorEq, false_iff]; omega
  have hf : ((lineZ m).head i false = some j) ↔ j.1 + 1 = i.1 := by
    simp only [lineZ, Bool.cond_false]
    split
    · simp only [reduceCtorEq, false_iff]; omega
    · rw [Option.some_inj, Fin.ext_iff]; simp only []; omega
  have hp : ∀ a, (((lineZ m).p i a).toReal) = 1 / 2 := coin_half
  simp only [Net.P, Matrix.of_apply, Fintype.sum_bool, ht, hf, hp]

lemma sum_ite_val {m : ℕ} (g : ℕ → ℝ) (n : ℕ) :
    (∑ j : Fin m, if j.1 = n then g j.1 else 0) = if n < m then g n else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k = n then g k else 0) m]
  simp [Finset.sum_ite_eq', Finset.mem_range]

lemma lineZ_mulVec_lyap (m : ℕ) (i : Fin m) :
    ((lineZ m).P *ᵥ fun j : Fin m => lyap m j.1) i = lyap m i.1 - 1 := by
  have hi := i.2
  have h1 : (∑ j : Fin m, (if j.1 = i.1 + 1 then (1 / 2 : ℝ) else 0) * lyap m j.1)
      = lyap m (i.1 + 1) / 2 := by
    have := sum_ite_val (m := m) (fun k => lyap m k / 2) (i.1 + 1)
    simp only [ite_mul, zero_mul, one_div_mul_eq_div]
    rw [this]
    split
    · push_cast; ring
    · have hm : i.1 + 1 = m := by omega
      have : (i.1 : ℝ) + 1 = m := by exact_mod_cast hm
      simp [lyap, this]
  have h2 : (∑ j : Fin m, (if j.1 + 1 = i.1 then (1 / 2 : ℝ) else 0) * lyap m j.1)
      = lyap m ((i.1 : ℝ) - 1) / 2 := by
    by_cases h0 : i.1 = 0
    · simp [h0, lyap]
    · have h : ∀ j : Fin m, (j.1 + 1 = i.1) = (j.1 = i.1 - 1) := fun j => propext (by omega)
      simp only [h, ite_mul, zero_mul, one_div_mul_eq_div]
      rw [sum_ite_val (m := m) (fun k => lyap m k / 2) (i.1 - 1), ite_eq_left (by omega),
        Nat.cast_sub (by omega), Nat.cast_one]
  simp only [Matrix.mulVec, dotProduct, lineZ_P, add_mul, Finset.sum_add_distrib]
  rw [h1, h2]
  unfold lyap
  ring

lemma transient_lineZ (m : ℕ) : (lineZ m).Transient := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (by
    have := i.2; omega) : 1 ≤ m)
  set P := (lineZ m).P with hP
  set f : Fin m → ℝ := fun j => lyap m j.1 with hf
  set M : ℝ := (m : ℝ) ^ 2 with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hf1 : ∀ k : Fin m, 1 ≤ f k ∧ f k ≤ M := by
    intro k
    have h1 : (k.1 : ℝ) + 1 ≤ m := by exact_mod_cast k.2
    have h2 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
    simp only [hf, lyap, hM]
    constructor <;> nlinarith
  have hP0 : ∀ a b, 0 ≤ P a b := by
    intro a b
    rw [hP, lineZ_P]
    split_ifs <;> norm_num
  have hPn : ∀ (n : ℕ) a b, 0 ≤ (P ^ n) a b := by
    intro n
    induction n with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih a k) (hP0 k b)
  set r : ℝ := 1 - 1 / M with hr
  have hr0 : 0 ≤ r := by
    rw [hr, sub_nonneg, div_le_one (by linarith)]; exact hM1
  have hr1 : r < 1 := by
    have : (0 : ℝ) < 1 / M := by positivity
    linarith
  have hstep : ∀ k, (P *ᵥ f) k ≤ r * f k := by
    intro k
    rw [hP, lineZ_mulVec_lyap]
    have h : f k / M ≤ 1 := by
      rw [div_le_one (by linarith)]; exact (hf1 k).2
    have : r * f k = f k - f k / M := by rw [hr]; ring
    rw [this]
    simp only [hf] at h ⊢
    linarith
  have hpow : ∀ (n : ℕ) k, ((P ^ n) *ᵥ f) k ≤ r ^ n * f k := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      have h1 : ((P ^ n) *ᵥ (P *ᵥ f)) k ≤ ((P ^ n) *ᵥ (r • f)) k :=
        by
          change ∑ l, (P ^ n) k l * (P *ᵥ f) l ≤ ∑ l, (P ^ n) k l * (r * f l)
          exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hstep l) (hPn n k l)
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
      refine h1.trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih k) hr0
  have hle : ∀ n : ℕ, (P ^ n) i j ≤ r ^ n * M := by
    intro n
    have h1 : (P ^ n) i j * f j ≤ ((P ^ n) *ᵥ f) i :=
      Finset.single_le_sum (f := fun l => (P ^ n) i l * f l)
        (fun l _ => mul_nonneg (hPn n i l) (by linarith [(hf1 l).1])) (Finset.mem_univ j)
    calc (P ^ n) i j ≤ (P ^ n) i j * f j := le_mul_of_one_le_right (hPn n i j) (hf1 j).1
      _ ≤ r ^ n * f i := h1.trans (hpow n i)
      _ ≤ r ^ n * M := mul_le_mul_of_nonneg_left (hf1 i).2 (pow_nonneg hr0 n)
  have h0 : Tendsto (fun n : ℕ => r ^ n * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => hPn n i j) hle

/-! ### From the fair arrows to the pinned ones -/

lemma stationary_iidBits {V : Type*} (p : V → ℝ) : Stationary (iidBits p) where
  prob := by unfold iidBits; infer_instance
  shift := fun n => by
    have h : ∀ (i : V), (Measure.infinitePi fun _ : ℤ => (coin (p i)).toMeasure).map
        (fun s k => s (n i + k)) = Measure.infinitePi fun _ : ℤ => (coin (p i)).toMeasure :=
      fun i => Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : ℤ => (coin (p i)).toMeasure) (f := fun k => n i + k) (add_right_injective _)
    refine ⟨?_, ?_⟩
    · exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
        (measurable_pi_apply (n i + k)).comp (measurable_pi_apply i)
    · unfold iidBits shiftBits
      rw [Measure.infinitePi_map_pi (f := fun (i : V) (s : ℤ → Bool) k => s (n i + k)) _
        fun i => measurable_pi_iff.2 fun k => measurable_pi_apply _]
      exact congrArg _ (funext h)

/-- Independent sites with the bits of a model are stationary. -/
lemma stationary_modelAll (lam : Model) (V : Type) : Stationary (lam.all V) where
  prob := by infer_instance
  shift := fun n => by
    refine ⟨?_, ?_⟩
    · exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
        (measurable_pi_apply (n i + k)).comp (measurable_pi_apply i)
    · unfold Model.all shiftBits
      rw [Measure.infinitePi_map_pi (f := fun (i : V) (s : ℤ → Bool) k => s (n i + k)) _
        fun i => measurable_pi_iff.2 fun k => measurable_pi_apply _]
      exact congrArg _ (funext fun i => (lam.shift (n i)).map_eq)

/-- Fair arrows at one site. -/
noncomputable def fairSite : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ => (coin (1 / 2)).toMeasure

/-- The arrows of `P^L` at one site. -/
noncomputable def pinSite : Measure (ℤ → Bool) :=
  Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure

instance : IsProbabilityMeasure fairSite := by unfold fairSite; infer_instance
instance : IsProbabilityMeasure pinSite := by unfold pinSite; infer_instance

/-- The arrow at index zero points left. -/
def leftAtZero : Set (ℤ → Bool) := {s | s 0 = false}

lemma pinSite_eq : pinSite = (2 : ℝ≥0∞) • fairSite.restrict leftAtZero := by
  refine (Measure.eq_infinitePi _ fun s t ht => ?_).symm
  have hE : MeasurableSet leftAtZero :=
    measurable_pi_apply (X := fun _ : ℤ => Bool) 0 (measurableSet_singleton false)
  set t' : ℤ → Set Bool := fun k =>
    if k = 0 then (if (0 : ℤ) ∈ s then t 0 else Set.univ) ∩ {false} else t k with ht'
  have hbox : (s : Set ℤ).pi t ∩ leftAtZero = ((insert 0 s : Finset ℤ) : Set ℤ).pi t' := by
    ext w
    simp only [leftAtZero, Set.mem_inter_iff, Set.mem_pi, Finset.coe_insert, Set.mem_insert_iff,
      Finset.mem_coe, Set.mem_ofPred_eq, ht']
    constructor
    · rintro ⟨h1, h0⟩ k hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left rfl]
        refine ⟨?_, h0⟩
        split_ifs with h
        · exact h1 0 h
        · exact Set.mem_univ _
      · rw [ite_eq_right hk0]; exact h1 k (hk.resolve_left hk0)
    · intro h
      have h0 := h 0 (Or.inl rfl)
      rw [ite_eq_left rfl] at h0
      refine ⟨fun k hk => ?_, h0.2⟩
      by_cases hk0 : k = 0
      · subst hk0
        have := h0.1
        rwa [ite_eq_left hk] at this
      · have := h k (Or.inr hk)
        rwa [ite_eq_right hk0] at this
  have hm : ∀ k ∈ insert 0 s, MeasurableSet (t' k) := fun _ _ => (Set.toFinite _).measurableSet
  rw [Measure.smul_apply, Measure.restrict_apply' hE, hbox, fairSite,
    Measure.infinitePi_pi _ hm, smul_eq_mul]
  have h2 : (2 : ℝ≥0∞) * (coin (1 / 2)).toMeasure (t' 0)
      = (arrowPMF 0).toMeasure (if (0 : ℤ) ∈ s then t 0 else Set.univ) := by
    set T : Set Bool := if (0 : ℤ) ∈ s then t 0 else Set.univ with hT
    have e : t' 0 = T ∩ {false} := by simp [ht', hT]
    have h12 : (coin (1 / 2)) false = 2⁻¹ := by
      have h : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      have h1 : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
        rw [h]; exact min_eq_left (ENNReal.inv_le_one.2 one_le_two)
      simp [coin, ENNReal.one_sub_inv_two]
    rw [e, arrowPMF, ite_eq_left rfl, PMF.toMeasure_pure]
    by_cases h : false ∈ T
    · have : T ∩ {false} = {false} := Set.inter_eq_right.2 (by simpa using h)
      rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), h12,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
        Measure.dirac_apply_of_mem h]
    · have : T ∩ {false} = ∅ := by
        ext b; cases b <;> simp [h]
      rw [this, measure_empty, mul_zero, Measure.dirac_apply, Set.indicator_of_notMem h]
  have hr : ∀ k ∈ s.erase 0,
      (coin (1 / 2)).toMeasure (t' k) = (arrowPMF k).toMeasure (t k) := by
    intro k hk
    have hk0 := (Finset.mem_erase.1 hk).1
    simp only [ht', ite_eq_right hk0, arrowPMF]
  have hi : insert 0 s = insert 0 (s.erase 0) := by simp
  rw [hi, Finset.prod_insert (Finset.notMem_erase 0 s), ← mul_assoc, h2,
    Finset.prod_congr rfl hr]
  by_cases h : (0 : ℤ) ∈ s
  · rw [ite_eq_left h, Finset.mul_prod_erase s (fun k => (arrowPMF k).toMeasure (t k)) h]
  · rw [ite_eq_right h, measure_univ, one_mul]
    exact Finset.prod_congr (Finset.erase_eq_of_notMem h) fun _ _ => rfl

lemma pin_absolutelyContinuous (m : ℕ) :
    (Measure.infinitePi fun _ : Fin m => pinSite) ≪ (lineZ m).dirLaw := by
  have hfair : (lineZ m).dirLaw = Measure.pi fun _ : Fin m => fairSite := by
    rw [← Measure.infinitePi_eq_pi]; rfl
  have h : (Measure.pi fun _ : Fin m => pinSite)
      = (2 : ℝ≥0∞) ^ m • (Measure.pi fun _ : Fin m => fairSite).restrict
        (Set.univ.pi fun _ => leftAtZero) := by
    refine Measure.pi_eq fun s hs => ?_
    have hE : MeasurableSet (Set.univ.pi fun _ : Fin m => leftAtZero) :=
      .univ_pi fun _ => measurable_pi_apply (X := fun _ : ℤ => Bool) 0
        (measurableSet_singleton false)
    rw [Measure.smul_apply, Measure.restrict_apply' hE, ← Set.pi_inter_distrib, Measure.pi_pi,
      smul_eq_mul]
    have h1 : ∀ i, pinSite (s i) = 2 * fairSite (s i ∩ leftAtZero) := by
      intro i
      have hE0 : MeasurableSet leftAtZero :=
        measurable_pi_apply (X := fun _ : ℤ => Bool) 0 (measurableSet_singleton false)
      rw [pinSite_eq, Measure.smul_apply, Measure.restrict_apply' hE0, smul_eq_mul]
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Measure.infinitePi_eq_pi, h, hfair]
  exact (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous

lemma map_restr (lam : Model) (u : ℤ) (m : ℕ) :
    (lawLeft lam).map (restr u m)
      = (Measure.infinitePi fun _ : Fin m => pinSite).prod
        (lam.all _) := by
  have hinj : Function.Injective fun i : Fin m => u + 1 + (i.1 : ℤ) :=
    fun a b h => Fin.ext (by simpa using h)
  have hR : Measurable fun (w : ℤ → ℤ → Bool) (i : Fin m) => w (u + 1 + i.1) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have h : (restr u m : LineEnv → _) = Prod.map
      (fun (w : ℤ → ℤ → Bool) (i : Fin m) => w (u + 1 + i.1))
      (fun (w : ℤ → ℤ → Bool) (i : Fin m) => w (u + 1 + i.1)) := rfl
  unfold lawLeft
  rw [h, ← Measure.map_prod_map _ _ hR hR]
  congr 1
  · exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ => Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure)
      (f := fun i : Fin m => u + 1 + (i.1 : ℤ)) hinj
  · exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ => lam.bits)
      (f := fun i : Fin m => u + 1 + (i.1 : ℤ)) hinj

lemma measurable_restr (u : ℤ) (m : ℕ) : Measurable (restr u m) := by
  have h : ∀ i : Fin m, Measurable fun w : ℤ → ℤ → Bool => w (u + 1 + i.1) :=
    fun i => measurable_pi_apply _
  have hR : Measurable fun (w : ℤ → ℤ → Bool) (i : Fin m) => w (u + 1 + i.1) :=
    measurable_pi_iff.2 h
  exact (hR.comp measurable_fst).prodMk (hR.comp measurable_snd)

/-- Least solutions exist for every source, almost surely under `P^L`. -/
lemma ae_least (𝓜 : Set Model) (hL : LeastOnLine 𝓜) {lam : Model} (hlam : lam ∈ 𝓜) (u : ℤ) (m : ℕ) :
    ∀ᵐ ω ∂lawLeft lam, ∀ t : Fin m → ℤ,
      ∃ z, IsLeast {z | (lineZ m).Super (restr u m ω) t z} z := by
  have h := (hL lam hlam m).1 (stationary_modelAll lam _) (transient_lineZ m)
  have hac : (lawLeft lam).map (restr u m)
      ≪ (lineZ m).law (lam.all _) := by
    have := (stationary_modelAll lam (Fin m)).prob
    rw [map_restr]
    exact (pin_absolutelyContinuous m).prod .rfl
  refine ae_of_ae_map (p := fun ω' => ∀ t : Fin m → ℤ,
    ∃ z, IsLeast {z | (lineZ m).Super ω' t z} z) (measurable_restr u m).aemeasurable ?_
  exact hac.ae_le (h.mono fun ω' hω' t => (hω' t).1)

end LeastAE

/-- The least solution of the sites `u+1, ..., u+m` is least for every source, almost surely
under `P^L`. -/
lemma ae_zsol (𝓜 : Set Model) (hL : LeastOnLine 𝓜) {lam : Model} (hlam : lam ∈ 𝓜) :
    ∀ᵐ ω ∂lawLeft lam, ∀ (u : ℤ) (m : ℕ) (t : Fin m → ℤ),
      IsLeast {z | (lineZ m).Super (restr u m ω) t z} ((lineZ m).zsol (restr u m ω) t) := by
  refine ae_all_iff.2 fun u => ae_all_iff.2 fun m => ?_
  filter_upwards [LeastAE.ae_least 𝓜 hL hlam u m] with ω hω t
  unfold Net.zsol ArwStacks.least
  rw [dite_eq_left (hω t)]
  exact (hω t).choose_spec

end ArwHyper
