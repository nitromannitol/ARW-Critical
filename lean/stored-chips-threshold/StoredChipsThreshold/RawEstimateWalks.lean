import StoredChipsThreshold.CharacterMean

/-!
Facts used for the estimate (raw): the jump counts depend on the input only through its
values on the set, the walks read the directions only on the set, the jumps of a rule that starts
from the height `0` are at most the visits of the walks, and events of the directions at disjoint
finite sets of sites are independent. Then the bound for the walks that carry the terminal particles
on (`RawWalks.second_bad`): the directions left by the stabilization are fresh.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

namespace RawWalks

variable {d : ℕ}

/-! ### Dependence on the input and on the directions -/

lemma jumps_congr {B : ℕ} (V : Finset (Site d)) {t t' : Site d → ℕ} (h : ∀ x ∈ V, t x = t' x)
    (e : DirSt d) (b : Site d → ℕ → Fin (B + 1)) : jumps V t e b = jumps V t' e b := by
  have hr : required V t e b = required V t' e b := by
    funext u x
    unfold required
    split_ifs with hx
    · rw [h x hx]
    · rfl
  unfold jumps
  rw [hr]

lemma walk_congr_dirs (V : Finset (Site d)) (s : Site d → ℕ) {e e' : DirSt d}
    (h : ∀ y ∈ V, e y = e' y) : walkVisits V s e = walkVisits V s e' := by
  have hr : required V s e (fun _ => store 0) = required V s e' (fun _ => store 0) := by
    funext u x
    unfold required
    have hs : ∑ y ∈ V, upto (sentTo e y x) (u y) = ∑ y ∈ V, upto (sentTo e' y x) (u y) :=
      Finset.sum_congr rfl fun y hy => by
        have : sentTo e y x = sentTo e' y x := funext fun n => by
          unfold sentTo
          rw [h y hy]
        rw [this]
    rw [hs]
  unfold walkVisits jumps
  rw [hr]

/-! ### The jumps of a rule and the walks -/

lemma needed_add {B : ℕ} (s : ℕ → Fin (B + 1)) (h0 : s 0 = 0)
    (h : ∀ n, (s (n + 1) : ℕ) ≤ (s n : ℕ) + 1) (n : ℕ) : needed s n + (s n : ℕ) = n := by
  induction n with
  | zero => simp [needed, h0]
  | succ n ih =>
    have hn := h n
    unfold needed at ih ⊢
    rw [Finset.sum_range_succ]
    omega

/-- Every solution for the walks is one for a rule that starts from the height `0`. -/
lemma jumps_le_walk (h1 : JumpCountEquation) [NeZero d] {B : ℕ} (V : Finset (Site d))
    (t : Site d → ℕ)
    (e : DirSt d) (b : Site d → ℕ → Fin (B + 1)) (hb : FromZero b) :
    jumps V t e b ≤ walkVisits V t e := by
  have hfix := ((h1 Characters.rule d).1 V t e Characters.zb).1
  rw [Characters.walk_eq]
  refine sInf_le ?_
  show required V t e b (jumps V t e Characters.zb) ≤ jumps V t e Characters.zb
  refine le_trans (fun x => ?_) hfix.le
  unfold required
  split_ifs with hx
  · refine Characters.upto_le fun n hn => ?_
    refine le_trans ?_ (Characters.le_upto hn)
    have h1' := needed_add (b x) (hb x).1 (hb x).2 n
    rw [Characters.needed_zero (Characters.zb (d := d) x) (fun _ => rfl)]
    exact_mod_cast (show needed (b x) n ≤ n by omega)
  · exact le_rfl

/-! ### Independence of the directions at disjoint sets of sites -/

lemma measurable_extend {α : Type} [MeasurableSpace α] (S : Finset (Site d)) (a : α) :
    Measurable fun v : S → α => extend v a := by
  refine Measurable.of_eval fun y => ?_
  unfold extend
  by_cases hy : y ∈ S
  · simp only [dite_eq_left hy]
    exact measurable_pi_apply _
  · simp only [dite_eq_right hy]
    exact measurable_const

lemma extend_of_mem {α : Type} {S : Finset (Site d)} (v : S → α) (a : α) {y : Site d}
    (hy : y ∈ S) : extend v a y = v ⟨y, hy⟩ := dite_eq_left hy

lemma indep_dirs [NeZero d] (S T : Finset (Site d)) (hST : Disjoint S T) (A C : Set (DirSt d))
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hAS : ∀ e e' : DirSt d, (∀ y ∈ S, e y = e' y) → (e ∈ A ↔ e' ∈ A))
    (hCT : ∀ e e' : DirSt d, (∀ y ∈ T, e y = e' y) → (e ∈ C ↔ e' ∈ C)) :
    dirLaw d (A ∩ C) = dirLaw d A * dirLaw d C := by
  set a : ℕ → Fin d × Bool := fun _ => ((0 : Fin d), true) with ha
  have hind : iIndepFun (fun (y : Site d) (e : DirSt d) => e y) (dirLaw d) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have h := hind.indepFun_finset S T hST fun y => measurable_pi_apply y
  have hpre : ∀ (U : Finset (Site d)) (D : Set (DirSt d)),
      (∀ e e' : DirSt d, (∀ y ∈ U, e y = e' y) → (e ∈ D ↔ e' ∈ D)) →
      (fun (e : DirSt d) (i : U) => e i) ⁻¹' ((fun v : U → ℕ → Fin d × Bool => extend v a) ⁻¹' D)
        = D := by
    intro U D hD
    ext e
    exact hD _ _ fun y hy => extend_of_mem _ a hy
  have h' := h.measure_inter_preimage_eq_mul _ _ (measurable_extend S a hA)
    (measurable_extend T a hC)
  rwa [hpre S A hAS, hpre T C hCT] at h'

/-! ### The walks of the terminal particles -/

lemma measurable_deliver (V : Finset (Site d)) (u : Site d → ℕ) (x : Site d) :
    Measurable fun e : DirSt d => deliver V e u x := by
  refine Finset.measurable_sum _ fun y _ => ?_
  have h : (fun e : DirSt d => sentTo e y x (u y))
      = fun e => ∑ k ∈ Finset.range (u y), if nbr y (e y k) = x then 1 else 0 := by
    funext e
    exact Finset.card_filter _ _
  rw [h]
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_of_countable fun a : Fin d × Bool => if nbr y a = x then 1 else 0).comp
      ((measurable_pi_apply k).comp (measurable_pi_apply y))

lemma disjoint_outerBd (Q : Finset (Site d)) : Disjoint (outerBd Q) Q := Finset.sdiff_disjoint

lemma testInput_congr (Q : Finset (Site d)) (h bd : Site d → ℕ) {e e' : DirSt d}
    (he : ∀ w ∈ outerBd Q, e w = e' w) (x : Site d) :
    testInput Q h bd e x = testInput Q h bd e' x := by
  unfold testInput deliver
  refine congrArg _ (Finset.sum_congr rfl fun w hw => ?_)
  unfold sentTo
  rw [he w hw]

/-- The walks from the terminal heights of the test use directions that the stabilization has not
read, so a bound that holds for every vector of starts holds for them. -/
lemma second_bad (h1 : JumpCountEquation) (hb : FreshAfterStabilization) (R : Rule) [NeZero d]
    (Q : Finset (Site d))
    (h bd : Site d → ℕ) (z : Site d) (s : ℝ) (β : ℝ≥0∞)
    (hβ : ∀ κ : Q → Fin (R.B + 1), dirLaw d {e | ¬ ∃ r : ℕ,
      walkVisits Q (fun y => (extend κ 0 y).val) e z = r ∧
        |(r : ℝ) - gpot Q (fun y => ((extend κ 0 y).val : ℝ)) z| ≤ s} ≤ β) :
    stackLaw R d (fun _ => 0) {ω | ¬ ∃ r : ℕ,
      walkVisits Q (fun y => (terminal Q (testInput Q h bd ω.1) ω y : ℕ))
          (after ω.1 (madeJumps Q (testInput Q h bd ω.1) ω)) z = r ∧
        |(r : ℝ) - gpot Q (fun y => ((terminal Q (testInput Q h bd ω.1) ω y : ℕ) : ℝ)) z| ≤ s}
      ≤ β := by
  have hdir : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hch : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw; infer_instance
  have hht : ∀ x0 : Site d → Fin (R.B + 1), IsProbabilityMeasure (heightLaw R d x0) := fun x0 => by
    unfold heightLaw; infer_instance
  have hst : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by unfold stackLaw; infer_instance
  -- the events: the input, the terminal heights, the fresh directions
  set Bτ : (Q → ℕ) → Set (DirSt d) := fun τ =>
    {e | ∀ y : Q, testInput Q h bd e y = τ y} with hBτ
  set Cκ : (Q → Fin (R.B + 1)) → Set (DirSt d) := fun κ => {e | ¬ ∃ r : ℕ,
    walkVisits Q (fun y => (extend κ 0 y).val) e z = r ∧
      |(r : ℝ) - gpot Q (fun y => ((extend κ 0 y).val : ℝ)) z| ≤ s} with hCκ
  set S : (Q → Fin (R.B + 1)) →
      Set ((Site d → ℕ) × (Site d → ℕ) × DirSt d × HtSt R d) := fun κ =>
    {r | ∀ y : Q, r.2.2.2 y (r.2.1 y) = κ y} with hS
  set F : (Q → ℕ) → (Q → Fin (R.B + 1)) → Set (DirSt d × HtSt R d) := fun τ κ =>
    {ω | readPart Q (extend τ 0) ω ∈ S κ} with hF
  have hBm : ∀ τ, MeasurableSet (Bτ τ) := fun τ => by
    have : Bτ τ = ⋂ y : Q, (fun e : DirSt d => testInput Q h bd e y) ⁻¹' {τ y} := by
      ext e; simp [hBτ]
    rw [this]
    refine MeasurableSet.iInter fun y => ?_
    have hm : Measurable fun e : DirSt d => testInput Q h bd e y :=
      measurable_const.add (measurable_deliver (outerBd Q) bd y)
    exact hm (measurableSet_singleton _)
  have hCm : ∀ κ, MeasurableSet (Cκ κ) := fun κ =>
    (Characters.measurable_walk h1 Q (fun y => (extend κ 0 y).val) z)
      (MeasurableSet.of_discrete (s := {v : ℕ∞ | ¬ ∃ r : ℕ, v = r ∧
        |(r : ℝ) - gpot Q (fun y => ((extend κ 0 y).val : ℝ)) z| ≤ s}))
  have hSm : ∀ κ, MeasurableSet (S κ) := fun κ => by
    have : S κ = ⋂ y : Q, ⋃ n : ℕ,
        {r : (Site d → ℕ) × (Site d → ℕ) × DirSt d × HtSt R d | r.2.1 y = n} ∩
          {r | r.2.2.2 y n = κ y} := by
      ext r
      simp only [hS, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
      exact forall_congr' fun y => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
    rw [this]
    refine MeasurableSet.iInter fun y => MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
    · have hm : Measurable fun r : (Site d → ℕ) × (Site d → ℕ) × DirSt d × HtSt R d =>
          r.2.1 y := (measurable_pi_apply (y : Site d)).comp (measurable_fst.comp measurable_snd)
      exact hm (measurableSet_singleton n)
    · have hm : Measurable fun r : (Site d → ℕ) × (Site d → ℕ) × DirSt d × HtSt R d =>
          r.2.2.2 y n := (measurable_pi_apply n).comp
        ((measurable_pi_apply (y : Site d)).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      exact hm (measurableSet_singleton (κ y))
  have hFmem : ∀ τ κ ω, ω ∈ F τ κ ↔ ∀ y : Q, terminal Q (extend τ 0) ω y = κ y := by
    intro τ κ ω
    simp only [hF, hS, Set.mem_ofPred_eq, readPart, min_self, terminal]
  have hFm : ∀ τ κ, MeasurableSet (F τ κ) := fun τ κ => by
    have hj : ∀ x, Measurable fun ω : DirSt d × HtSt R d => jumps Q (extend τ 0) ω.1 ω.2 x :=
      ((h1 R d).2.2.2.1 Q (extend τ 0) (fun _ => 0)).1
    have hmj : Measurable fun ω : DirSt d × HtSt R d => madeJumps Q (extend τ 0) ω :=
      Measurable.of_eval fun x => (measurable_of_countable ENat.toNat).comp (hj x)
    have harr : ∀ x, Measurable fun ω : DirSt d × HtSt R d => arrived Q (extend τ 0) ω x := by
      intro x
      unfold arrived
      split_ifs
      · refine measurable_const.add (Finset.measurable_sum _ fun y _ => ?_)
        have : (fun ω : DirSt d × HtSt R d => sentTo ω.1 y x (madeJumps Q (extend τ 0) ω y))
            = fun ω => ∑ k ∈ Finset.range (madeJumps Q (extend τ 0) ω y),
                if nbr y (ω.1 y k) = x then 1 else 0 := by
          funext ω
          exact Finset.card_filter _ _
        rw [this]
        have hsum : ∀ n : ℕ, Measurable fun ω : DirSt d × HtSt R d =>
            ∑ k ∈ Finset.range n, if nbr y (ω.1 y k) = x then (1 : ℕ) else 0 := fun n =>
          Finset.measurable_sum _ fun k _ =>
            (measurable_of_countable fun a : Fin d × Bool => if nbr y a = x then 1 else 0).comp
              ((measurable_pi_apply k).comp ((measurable_pi_apply y).comp measurable_fst))
        refine measurable_to_countable' fun a => ?_
        have hpre : (fun ω : DirSt d × HtSt R d => ∑ k ∈ Finset.range
              (madeJumps Q (extend τ 0) ω y), if nbr y (ω.1 y k) = x then (1 : ℕ) else 0) ⁻¹' {a}
            = ⋃ n : ℕ, (fun ω => madeJumps Q (extend τ 0) ω y) ⁻¹' {n} ∩
                (fun ω : DirSt d × HtSt R d =>
                  ∑ k ∈ Finset.range n, if nbr y (ω.1 y k) = x then (1 : ℕ) else 0) ⁻¹' {a} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
          exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
        rw [hpre]
        exact MeasurableSet.iUnion fun n =>
          (((measurable_pi_apply y).comp hmj) (measurableSet_singleton n)).inter
            (hsum n (measurableSet_singleton a))
      · exact measurable_const
    have : F τ κ = ⋂ y : Q, ⋃ n : ℕ,
        (fun ω => arrived Q (extend τ 0) ω y) ⁻¹' {n} ∩
          (fun ω : DirSt d × HtSt R d => ω.2 y n) ⁻¹' {κ y} := by
      ext ω
      rw [hFmem]
      simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, terminal]
      exact forall_congr' fun y => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
    rw [this]
    refine MeasurableSet.iInter fun y => MeasurableSet.iUnion fun n =>
      (harr y (measurableSet_singleton n)).inter ?_
    have hm : Measurable fun ω : DirSt d × HtSt R d => ω.2 y n :=
      (measurable_pi_apply n).comp ((measurable_pi_apply (y : Site d)).comp measurable_snd)
    exact hm (measurableSet_singleton (κ y))
  -- the event is covered by the values of the input and of the terminal heights
  have hcover : {ω : DirSt d × HtSt R d | ¬ ∃ r : ℕ,
      walkVisits Q (fun y => (terminal Q (testInput Q h bd ω.1) ω y : ℕ))
          (after ω.1 (madeJumps Q (testInput Q h bd ω.1) ω)) z = r ∧
        |(r : ℝ) - gpot Q (fun y => ((terminal Q (testInput Q h bd ω.1) ω y : ℕ) : ℝ)) z| ≤ s}
      ⊆ ⋃ τ : Q → ℕ, ⋃ κ : Q → Fin (R.B + 1),
        {ω | readPart Q (extend τ 0) ω ∈ S κ ∧
          after ω.1 (madeJumps Q (extend τ 0) ω) ∈ Bτ τ ∩ Cκ κ ∧
          after ω.2 (arrived Q (extend τ 0) ω) ∈ (Set.univ : Set (HtSt R d))} := by
    intro ω hω
    set t := testInput Q h bd ω.1 with ht
    set τ : Q → ℕ := fun y => t y with hτ
    have htτ : ∀ x ∈ Q, t x = extend τ 0 x := fun x hx => (extend_of_mem τ 0 hx).symm
    have hj : jumps Q t ω.1 ω.2 = jumps Q (extend τ 0) ω.1 ω.2 := jumps_congr Q htτ _ _
    have hmj : madeJumps Q t ω = madeJumps Q (extend τ 0) ω := by
      unfold madeJumps
      rw [hj]
    have har : arrived Q t ω = arrived Q (extend τ 0) ω := by
      funext x
      unfold arrived
      rw [hmj]
      split_ifs with hx
      · rw [htτ x hx]
      · rfl
    have htm : terminal Q t ω = terminal Q (extend τ 0) ω := by
      unfold terminal
      rw [har]
    set κ : Q → Fin (R.B + 1) := fun y => terminal Q t ω y with hκ
    refine Set.mem_iUnion.2 ⟨τ, Set.mem_iUnion.2 ⟨κ, ?_, ⟨?_, ?_⟩, Set.mem_univ _⟩⟩
    · exact (hFmem τ κ ω).2 fun y => by rw [← htm]
    · intro y
      have hout : ∀ w ∈ outerBd Q, after ω.1 (madeJumps Q t ω) w = ω.1 w := by
        intro w hw
        have hwQ : w ∉ Q := (Finset.mem_sdiff.1 hw).2
        have h0 : madeJumps Q t ω w = 0 := by
          have := ((h1 R d).1 Q t ω.1 ω.2).2 w hwQ
          simp [madeJumps, this]
        funext k
        simp [after, h0]
      rw [← hmj]
      exact testInput_congr Q h bd hout y
    · have hstart : ∀ x ∈ Q, (terminal Q t ω x : ℕ) = (extend κ 0 x).val := fun x hx => by
        rw [extend_of_mem κ 0 hx]
      have hg : gpot Q (fun y => ((terminal Q t ω y : ℕ) : ℝ)) z
          = gpot Q (fun y => ((extend κ 0 y).val : ℝ)) z := by
        unfold gpot
        have : (fun i : Q => ((terminal Q t ω i : ℕ) : ℝ))
            = fun i : Q => ((extend κ 0 (i : Site d)).val : ℝ) :=
          funext fun i => by rw [hstart i i.2]
        rw [this]
      rw [← hmj]
      show ¬ ∃ r : ℕ, walkVisits Q (fun y => (extend κ 0 y).val)
        (after ω.1 (madeJumps Q t ω)) z = r ∧ _
      rw [← Characters.walk_congr Q _ _ _ hstart, ← hg]
      exact hω
  have hdisjB : Pairwise (Function.onFun Disjoint Bτ) := fun τ τ' hne =>
    Set.disjoint_left.2 fun e he he' => hne (funext fun y => (he y).symm.trans (he' y))
  have hdisjF : ∀ τ, Pairwise (Function.onFun Disjoint (F τ)) := fun τ κ κ' hne =>
    Set.disjoint_left.2 fun ω hω hω' => hne (funext fun y =>
      ((hFmem τ κ ω).1 hω y).symm.trans ((hFmem τ κ' ω).1 hω' y))
  have hsumF : ∀ τ, ∑' κ, stackLaw R d (fun _ => 0) (F τ κ) ≤ 1 := fun τ => by
    rw [← measure_iUnion (hdisjF τ) (hFm τ)]
    exact prob_le_one
  have hterm : ∀ τ κ, stackLaw R d (fun _ => 0)
      {ω | readPart Q (extend τ 0) ω ∈ S κ ∧
          after ω.1 (madeJumps Q (extend τ 0) ω) ∈ Bτ τ ∩ Cκ κ ∧
          after ω.2 (arrived Q (extend τ 0) ω) ∈ (Set.univ : Set (HtSt R d))}
      ≤ dirLaw d (Bτ τ) * β * stackLaw R d (fun _ => 0) (F τ κ) := by
    intro τ κ
    rw [hb R d Q (extend τ 0) (fun _ => 0) (S κ) (Bτ τ ∩ Cκ κ) Set.univ (hSm κ)
      ((hBm τ).inter (hCm κ)) MeasurableSet.univ]
    simp only [measure_univ, mul_one]
    rw [setLIntegral_const]
    refine mul_le_mul' ?_ le_rfl
    rw [indep_dirs (outerBd Q) Q (disjoint_outerBd Q) (Bτ τ) (Cκ κ) (hBm τ) (hCm κ)]
    · exact mul_le_mul' le_rfl (hβ κ)
    · intro e e' hee
      simp only [hBτ, Set.mem_ofPred_eq, testInput_congr Q h bd hee]
    · intro e e' hee
      simp only [hCκ, Set.mem_ofPred_eq, walk_congr_dirs Q _ hee]
  refine le_trans (measure_mono hcover) (le_trans (measure_iUnion_le _) ?_)
  refine le_trans (ENNReal.tsum_le_tsum fun τ => (measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum fun κ => hterm τ κ)) ?_
  refine le_trans (ENNReal.tsum_le_tsum (g := fun τ => dirLaw d (Bτ τ) * β) fun τ => ?_) ?_
  · rw [ENNReal.tsum_mul_left]
    exact le_trans (mul_le_mul' le_rfl (hsumF τ)) (mul_one _).le
  · rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisjB hBm]
    exact le_trans (mul_le_mul' prob_le_one le_rfl) (one_mul _).le

end RawWalks

end HeightStacks.Threshold
