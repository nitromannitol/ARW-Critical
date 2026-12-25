import StoredChipsThreshold.Claims
import StoredChipsThreshold.JumpCountFacts
import StoredChipsThreshold.StageMeasurability

/-!
The probabilistic step of `SmallCubeAverages`. The stabilization in `Q ⊆ W` reads the directions at
the sites of `Q`, and the input of `W` comes from the directions at the exterior boundary of `W`. So
an event of the stabilization in `Q` has at most the largest probability that it has for a fixed
input. And almost surely the jump counts in `W` are finite for all inputs at once.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights)

namespace HeightStacks.Threshold.SmallCubes

variable {d : ℕ}

/-! ### What a stabilization reads -/

lemma deliver_congr {V : Finset (Site d)} {e e' : DirSt d} (h : ∀ y ∈ V, e y = e' y)
    (u : Site d → ℕ) : deliver V e u = deliver V e' u := by
  funext x
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [sentTo, h y hy]

lemma jumps_congr {B : ℕ} {V : Finset (Site d)} {t t' : Site d → ℕ} {e e' : DirSt d}
    (ht : ∀ y ∈ V, t y = t' y) (h : ∀ y ∈ V, e y = e' y) (b : Site d → ℕ → Fin (B + 1)) :
    jumps V t e b = jumps V t' e' b := by
  have hr : required V t e b = required V t' e' b := by
    funext u x
    unfold required
    split_ifs with hx
    · rw [ht x hx]
      congr 2
      refine Finset.sum_congr rfl fun y hy => ?_
      have : sentTo e y x = sentTo e' y x := by
        funext n
        simp only [sentTo, h y hy]
      rw [this]
    · rfl
  unfold jumps
  rw [hr]

lemma madeJumps_congr {B : ℕ} {V : Finset (Site d)} {e e' : DirSt d} (h : ∀ y ∈ V, e y = e' y)
    (t : Site d → ℕ) (b : Site d → ℕ → Fin (B + 1)) :
    madeJumps V t (e, b) = madeJumps V t (e', b) := by
  funext x
  simp only [madeJumps, jumps_congr (fun _ _ => rfl) h]

lemma terminal_congr {B : ℕ} {V : Finset (Site d)} {e e' : DirSt d} (h : ∀ y ∈ V, e y = e' y)
    (t : Site d → ℕ) (b : Site d → ℕ → Fin (B + 1)) :
    terminal V t (e, b) = terminal V t (e', b) := by
  funext x
  simp only [terminal, arrived, madeJumps_congr h, deliver_congr h]

/-! ### Measurability -/

lemma measurable_madeJumps {B : ℕ} (V : Finset (Site d)) :
    Measurable fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      madeJumps V ω.1 ω.2 := by
  refine Measurable.of_eval fun x => ?_
  have h := (measurable_of_countable ENat.toNat).comp (measurable_jumps (B := B) V x)
  exact h

lemma measurable_terminal {B : ℕ} (V : Finset (Site d)) (x : Site d) :
    Measurable fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      terminal V ω.1 ω.2 x := by
  have h1 : Measurable fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      arrived V ω.1 ω.2 x := by
    unfold arrived
    split_ifs
    · have he : Measurable fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
          ω.2.1 := measurable_snd.fst
      have ht : Measurable fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
          ω.1 x := (measurable_pi_apply x).comp measurable_fst
      have h := ht.add (LargeJumps.measurable_deliver_rand he (measurable_madeJumps V) V x)
      exact h
    · exact measurable_const
  have h2 : Measurable fun q : (ℕ → Fin (B + 1)) × ℕ => q.1 q.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  have hb : Measurable fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      ω.2.2 x := (measurable_pi_apply x).comp measurable_snd.snd
  have h := h2.comp (hb.prodMk h1)
  exact h

/-! ### Finite for all inputs at once -/

/-- Almost surely the jump counts in `W` are finite for every input. -/
lemma ae_jumps_ne_top (h1 : JumpCountEquation) (R : Rule) [NeZero d] (W : Finset (Site d)) :
    ∀ᵐ ω ∂stackLaw R d (fun _ => 0), ∀ (t : Site d → ℕ) (y : Site d),
      jumps W t ω.1 ω.2 y ≠ ⊤ := by
  obtain ⟨-, -, hmono, hfin, -⟩ := h1 R d
  filter_upwards [ae_all_iff.2 fun n : ℕ => (hfin W (fun _ => n) fun _ => 0).2.1] with ω hω t y
  have h : jumps W t ω.1 ω.2 = jumps W (fun x => if x ∈ W then t x else 0) ω.1 ω.2 :=
    jumps_congr (fun x hx => (ite_eq_left hx).symm) (fun _ _ => rfl) _
  rw [h]
  refine ne_top_of_le_ne_top (hω (W.sup t) y)
    (hmono W W _ (fun _ => W.sup t) ω.1 ω.2 subset_rfl (fun x => ?_) y)
  dsimp only
  split_ifs with hx
  · exact Finset.le_sup hx
  · exact Nat.zero_le _

/-! ### The directions in `Q` and outside `Q` -/

/-- The directions `e` at the sites of `Q` and `e'` elsewhere. -/
def mix (Q : Finset (Site d)) (p : DirSt d × DirSt d) : DirSt d :=
  fun y => if y ∈ Q then p.2 y else p.1 y

lemma measurePreserving_mix [NeZero d] (Q : Finset (Site d)) :
    MeasurePreserving (mix Q) ((dirLaw d).prod (dirLaw d)) (dirLaw d) := by
  have hm : Measurable (mix (d := d) Q) := Measurable.of_eval fun y => by
    unfold mix
    split_ifs
    · exact (measurable_pi_apply y).comp measurable_snd
    · exact (measurable_pi_apply y).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hpre : mix Q ⁻¹' (Set.pi s t)
      = (Set.pi (s \ Q : Finset (Site d)) t) ×ˢ (Set.pi (s ∩ Q : Finset (Site d)) t) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, mix, Finset.coe_sdiff, Finset.coe_inter,
      Set.mem_sdiff, Set.mem_inter_iff, Finset.mem_coe]
    refine ⟨fun h => ⟨fun y hy => ?_, fun y hy => ?_⟩, fun h y hy => ?_⟩
    · simpa only [ite_eq_right hy.2] using h y hy.1
    · simpa only [ite_eq_left hy.2] using h y hy.1
    · by_cases hyQ : y ∈ Q
      · rw [ite_eq_left hyQ]
        exact h.2 y ⟨hy, hyQ⟩
      · rw [ite_eq_right hyQ]
        exact h.1 y ⟨hy, hyQ⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun y _ => ht y), hpre,
    Measure.prod_prod]
  unfold dirLaw
  rw [Measure.infinitePi_pi _ fun y _ => ht y, Measure.infinitePi_pi _ fun y _ => ht y, mul_comm,
    Finset.prod_inter_mul_prod_sdiff]

lemma lintegral_le_of_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → ℝ≥0∞} {M : ℝ≥0∞} (h : ∀ a, f a ≤ M) : ∫⁻ a, f a ∂ν ≤ M := by
  refine (lintegral_mono (g := fun _ => M) h).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- An event of the stabilization in `Q ⊆ W` with the input of `W` and an additional input has at
most the largest probability that it has for a fixed input. -/
lemma freeze_input {R : Rule} [NeZero d] (μ : Measure (Site d → ℕ)) [IsProbabilityMeasure μ]
    (bd : Site d → ℕ) {W Q : Finset (Site d)} (hQ : Q ⊆ W) (s : Site d → ℕ)
    (E : Set (Heights R Q)) (k : ℝ) (M : ℝ≥0∞)
    (hM : ∀ h : Site d → ℕ, stackLaw R d (fun _ => 0)
      {ω | (∀ x ∈ Q, k ≤ (madeJumps Q h ω x : ℝ)) ∧ (fun i : Q => terminal Q h ω i) ∈ E} ≤ M) :
    (μ.prod (stackLaw R d fun _ => 0))
      {ω | (∀ x ∈ Q, k ≤ (madeJumps Q (testInput W ω.1 bd ω.2.1 + s) ω.2 x : ℝ)) ∧
        (fun i : Q => terminal Q (testInput W ω.1 bd ω.2.1 + s) ω.2 i) ∈ E} ≤ M := by
  have hh : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
    have : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by unfold chainLaw; infer_instance
    unfold heightLaw
    infer_instance
  have hdl : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hst : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by unfold stackLaw; infer_instance
  -- the event in the input, the directions and the heights
  set S : Set ((Site d → ℕ) × DirSt d × HtSt R d) :=
    {ω | (∀ x ∈ Q, k ≤ (madeJumps Q ω.1 ω.2 x : ℝ)) ∧ (fun i : Q => terminal Q ω.1 ω.2 i) ∈ E}
    with hS
  have hSm : MeasurableSet S := by
    have h1 : Measurable fun ω : (Site d → ℕ) × DirSt d × HtSt R d =>
        fun i : Q => terminal Q ω.1 ω.2 i := Measurable.of_eval fun i => measurable_terminal Q i
    have h2 : ∀ x, Measurable fun ω : (Site d → ℕ) × DirSt d × HtSt R d =>
        (madeJumps Q ω.1 ω.2 x : ℝ) := fun x => by
      have h := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        ((measurable_pi_apply x).comp (measurable_madeJumps (B := R.B) Q))
      exact h
    have h3 : S = (⋂ x ∈ Q, {ω | k ≤ (madeJumps Q ω.1 ω.2 x : ℝ)}) ∩
        (fun ω : (Site d → ℕ) × DirSt d × HtSt R d => fun i : Q => terminal Q ω.1 ω.2 i) ⁻¹' E := by
      ext ω
      simp only [hS, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    rw [h3]
    exact (Finset.measurableSet_biInter Q fun x _ => measurableSet_le measurable_const (h2 x)).inter
      (h1 E.toFinite.measurableSet)
  have hin : Measurable fun ω : (Site d → ℕ) × DirSt d × HtSt R d =>
      (testInput W ω.1 bd ω.2.1 + s, ω.2) := by
    refine Measurable.prodMk (Measurable.of_eval fun x => ?_) measurable_snd
    have he : Measurable fun ω : (Site d → ℕ) × DirSt d × HtSt R d => ω.2.1 :=
      measurable_snd.fst
    have ht : Measurable fun ω : (Site d → ℕ) × DirSt d × HtSt R d => ω.1 x :=
      (measurable_pi_apply x).comp measurable_fst
    have hd := LargeJumps.measurable_deliver_rand he (measurable_const (a := bd)) (outerBd W) x
    have h := (ht.add hd).add (measurable_const (a := s x))
    exact h
  change (μ.prod (stackLaw R d fun _ => 0))
    ((fun ω : (Site d → ℕ) × DirSt d × HtSt R d => (testInput W ω.1 bd ω.2.1 + s, ω.2)) ⁻¹' S) ≤ M
  rw [Measure.prod_apply (hin hSm)]
  refine lintegral_le_of_le fun h => ?_
  -- the directions outside `Q` are drawn apart
  have hΦ : MeasurePreserving (fun q : DirSt d × DirSt d × HtSt R d => (mix Q (q.1, q.2.1), q.2.2))
      ((dirLaw d).prod (stackLaw R d fun _ => 0)) (stackLaw R d fun _ => 0) :=
    ((measurePreserving_mix Q).prod (MeasurePreserving.id (heightLaw R d fun _ => 0))).comp
      ((measurePreserving_prodAssoc (dirLaw d) (dirLaw d) (heightLaw R d fun _ => 0)).symm _)
  have hAm := measurable_prodMk_left (x := h) (hin hSm)
  rw [← hΦ.measure_preimage hAm.nullMeasurableSet, Measure.prod_apply (hΦ.measurable hAm)]
  refine lintegral_le_of_le fun e' => le_trans (measure_mono ?_) (hM (testInput W h bd e' + s))
  rintro ⟨e, b⟩ hω
  have hout : ∀ y ∈ outerBd W, mix Q (e', e) y = e' y := fun y hy =>
    ite_eq_right fun hyQ => (Finset.mem_sdiff.1 hy).2 (hQ hyQ)
  have hin' : testInput W h bd (mix Q (e', e)) = testInput W h bd e' := by
    funext x
    simp only [testInput, deliver_congr hout]
  have hmix : ∀ y ∈ Q, mix Q (e', e) y = e y := fun y hy => ite_eq_left hy
  change (testInput W h bd (mix Q (e', e)) + s, mix Q (e', e), b) ∈ S at hω
  rw [hin'] at hω
  obtain ⟨h1, h2⟩ := hω
  dsimp only at h1 h2
  rw [madeJumps_congr hmix] at h1
  rw [terminal_congr hmix] at h2
  exact ⟨h1, h2⟩

end HeightStacks.Threshold.SmallCubes
