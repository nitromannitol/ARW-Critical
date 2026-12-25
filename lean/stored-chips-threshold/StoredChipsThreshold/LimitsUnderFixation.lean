import StoredChipsThreshold.AddedInputLaw
import StoredChipsThreshold.InputLaw
import StoredChipsThreshold.RestrictionAndTranslation

/-!
`LimitsUnderFixation` for every law of the input with full support. If the model fixates, then
almost surely the limit of the jump counts along the cubes is finite at every site, also after every
finite addition to the input. The lower test on a cube holds against the limit.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights Concentration centred)

namespace HeightStacks.Threshold

private theorem mem_centred {d : ℕ} {x y : Site d} {n : ℕ} :
    y ∈ centred x n ↔ ∀ i, |y i - x i| < n := by
  simp only [centred, Fintype.mem_piFinset, Finset.mem_Ioo, abs_lt]
  exact forall_congr' fun i => by omega

/-- A finite set of sites lies in all large cubes around `z`. -/
private theorem subset_centred {d : ℕ} (z : Site d) (S : Finset (Site d)) :
    ∃ m, ∀ n, m ≤ n → S ⊆ centred z n := by
  refine ⟨S.sup (fun y => Finset.univ.sup fun i => (y i - z i).natAbs) + 1, fun n hn y hy =>
    mem_centred.2 fun i => ?_⟩
  have h1 : (y i - z i).natAbs ≤ Finset.univ.sup fun i => (y i - z i).natAbs :=
    Finset.le_sup (f := fun i => (y i - z i).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun i => (y i - z i).natAbs)
      ≤ S.sup fun y => Finset.univ.sup fun i => (y i - z i).natAbs :=
    Finset.le_sup (f := fun y : Site d => Finset.univ.sup fun i => (y i - z i).natAbs) hy
  have h3 : (y i - z i).natAbs < n := lt_of_lt_of_le (Nat.lt_succ_of_le (h1.trans h2)) hn
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3

private theorem image_centred {d : ℕ} (x : Site d) (n : ℕ) :
    ((centred x n).image fun w => w - x) = centred 0 n := by
  ext y
  simp only [Finset.mem_image, mem_centred]
  constructor
  · rintro ⟨w, hw, rfl⟩ i
    simpa using hw i
  · intro h
    exact ⟨y + x, fun i => by simpa using h i, add_sub_cancel_right _ _⟩

/-- A cube makes at most the jumps of a set that holds it and its exterior boundary: the lower test
with nothing sent from outside. -/
private theorem jumps_cube_le (h9 : LowerTest) {R : Rule} {d : ℕ} [NeZero d] {x : Site d} {L : ℕ}
    {W : Finset (Site d)} {t t' : Site d → ℕ} {e : DirSt d} {b : HtSt R d}
    (hW : centred x L ∪ outerBd (centred x L) ⊆ W) (ht : ∀ y ∈ centred x L, t y ≤ t' y)
    (y : Site d) : jumps (centred x L) t e b y ≤ jumps W t' e b y := by
  by_cases hy : y ∈ centred x L
  · have h := h9 R d x L W t t' 0 e b hW ht (fun _ _ => by simp) y hy
    have he : testInput (centred x L) t 0 e = t := by
      funext z
      simp [testInput, deliver, sentTo]
    unfold testJumps at h
    rwa [he] at h
  · rw [jumps_of_notMem _ _ _ _ hy]
    exact zero_le

/-- The limit along the cubes around `0` is at most the supremum along the cubes around `x`. -/
private theorem limJumps_le (h9 : LowerTest) {R : Rule} {d : ℕ} [NeZero d] (x : Site d)
    (t : Site d → ℕ)
    (ω : DirSt d × HtSt R d) (y : Site d) :
    limJumps t ω y ≤ ⨆ n : ℕ, jumps (centred x n) t ω.1 ω.2 y := by
  refine iSup_le fun n => ?_
  obtain ⟨m, hm⟩ := subset_centred x (centred 0 n ∪ outerBd (centred 0 n))
  exact (jumps_cube_le h9 (hm m le_rfl) (fun _ _ => le_rfl) y).trans
    (le_iSup (fun n : ℕ => jumps (centred x n) t ω.1 ω.2 y) m)

/-- Translations keep the law of input, directions and heights. -/
private theorem shift_law (h1 : RestrictionAndTranslation) (R : Rule) (d : ℕ) [NeZero d]
    (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (z : Site d) :
    MeasurePreserving (fun ω : (Site d → ℕ) × DirSt d × HtSt R d =>
      ((fun w => ω.1 (w + z)), (fun w => ω.2.1 (w + z)), fun w => ω.2.2 (w + z)))
      (iidLaw R d ν) (iidLaw R d ν) := by
  have hdir : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hch : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw; infer_instance
  have hht : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
    unfold heightLaw; infer_instance
  have hP : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by
    unfold stackLaw
    infer_instance
  have hQ : IsProbabilityMeasure (iidInput d ν) := by
    unfold iidInput
    infer_instance
  have hin : MeasurePreserving (fun (t : Site d → ℕ) w => t (w + z)) (iidInput d ν)
      (iidInput d ν) := measurePreserving_shift (fun _ : Site d => ν) z
  have hst := (h1 R d).2.2 z fun _ => 0
  exact hin.prod hst

/-- Under fixation the limit is finite at every site. -/
private theorem limit_finite (h8 : Iid.ArrivalsAsStacks) (h1 : RestrictionAndTranslation)
    (h9 : LowerTest) {R : Rule} {d : ℕ} [NeZero d]
    {ν : Measure ℕ} [IsProbabilityMeasure ν] (hf : FixatesFor R d ν) :
    ∀ᵐ ω ∂iidLaw R d ν, ∀ x, limJumps ω.1 ω.2 x ≠ ⊤ := by
  have h0 := ((h8 R d).2.2.2 ν).1 hf
  rw [ae_all_iff]
  intro x
  filter_upwards [(shift_law h1 R d ν x).quasiMeasurePreserving.ae h0] with ω hω
  obtain ⟨M, hM⟩ := hω
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top M)
    ((limJumps_le h9 x ω.1 ω.2 x).trans (iSup_le fun n => ?_))
  have hs := (h1 R d).2.1 x (centred x n) ω.1 ω.2.1 ω.2.2 0
  rw [image_centred, zero_add] at hs
  rw [← hs]
  exact hM n

/-- The same after every finite addition: there are countably many, each keeps the null sets. -/
private theorem limit_finite_add {R : Rule} {d : ℕ} [NeZero d] {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : ∀ n, ν {n} ≠ 0)
    (h : ∀ᵐ ω ∂iidLaw R d ν, ∀ x, limJumps ω.1 ω.2 x ≠ ⊤) :
    ∀ᵐ ω ∂iidLaw R d ν, ∀ s : Site d → ℕ, (Function.support s).Finite →
      ∀ x, limJumps (ω.1 + s) ω.2 x ≠ ⊤ := by
  have hc : Countable {s : Site d → ℕ // (Function.support s).Finite} := by
    refine Function.Injective.countable (β := Site d →₀ ℕ)
      (f := fun s => Finsupp.ofSupportFinite s.1 s.2) fun a b hab => Subtype.ext ?_
    exact congrArg (fun f : Site d →₀ ℕ => (f : Site d → ℕ)) hab
  have hdir : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hch : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by
    unfold chainLaw; infer_instance
  have hht : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
    unfold heightLaw; infer_instance
  have hP : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by
    unfold stackLaw
    infer_instance
  have hQ : IsProbabilityMeasure (iidInput d ν) := by
    unfold iidInput
    infer_instance
  have hall : ∀ᵐ ω ∂iidLaw R d ν, ∀ s : {s : Site d → ℕ // (Function.support s).Finite},
      ∀ x, limJumps (ω.1 + s.1) ω.2 x ≠ ⊤ := by
    rw [ae_all_iff]
    intro s
    have hm : Measurable fun t : Site d → ℕ => t + s.1 := Measurable.of_eval fun x =>
      (measurable_of_countable fun n : ℕ => n + s.1 x).comp (measurable_pi_apply x)
    have hac : (iidLaw R d ν).map (Prod.map (fun t => t + s.1) id) ≪ iidLaw R d ν := by
      unfold iidLaw
      rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
      exact (iidInput_add_ac d ν hν s.1 s.2).prod Measure.AbsolutelyContinuous.rfl
    exact ae_of_ae_map (hm.prodMap measurable_id).aemeasurable (hac.ae_le h)
  filter_upwards [hall] with ω hω s hs x
  exact hω ⟨s, hs⟩ x

/-- A finite number of jumps in the limit is reached in all large cubes. -/
private theorem reached (h9 : LowerTest) {R : Rule} {d : ℕ} [NeZero d] {t : Site d → ℕ}
    {ω : DirSt d × HtSt R d} {y : Site d} {k : ℕ} (h : (k : ℕ∞) ≤ limJumps t ω y) :
    ∃ m : ℕ, ∀ n, m ≤ n → (k : ℕ∞) ≤ jumps (centred 0 n) t ω.1 ω.2 y := by
  obtain ⟨n0, hn0⟩ : ∃ n : ℕ, (k : ℕ∞) ≤ jumps (centred 0 n) t ω.1 ω.2 y := by
    by_contra hn
    have hn' : ∀ n : ℕ, jumps (centred 0 n) t ω.1 ω.2 y < (k : ℕ∞) := fun n =>
      not_le.1 (not_exists.1 hn n)
    cases k with
    | zero => exact absurd (hn' 0) (by simp)
    | succ j =>
      have hle : limJumps t ω y ≤ (j : ℕ∞) := iSup_le fun n => by
        have h1 := hn' n
        rw [Nat.cast_add, Nat.cast_one] at h1
        exact Order.le_of_lt_add_one h1
      exact absurd (Nat.cast_le.1 (h.trans hle)) (Nat.not_succ_le_self j)
  obtain ⟨m, hm⟩ := subset_centred 0 (centred 0 n0 ∪ outerBd (centred 0 n0))
  exact ⟨m, fun n hn => hn0.trans (jumps_cube_le h9 (hm n hn) (fun _ _ => le_rfl) y)⟩

/-- The lower test against the limit: one cube serves all sites of the exterior boundary. -/
private theorem lower_test (h9 : LowerTest) {R : Rule} {d : ℕ} [NeZero d] (x : Site d) (L : ℕ)
    (t t' bd : Site d → ℕ) (ω : DirSt d × HtSt R d) (ht : ∀ y ∈ centred x L, t y ≤ t' y)
    (hbd : ∀ y ∈ outerBd (centred x L), (bd y : ℕ∞) ≤ limJumps t' ω y) :
    ∀ y ∈ centred x L, testJumps (centred x L) t bd ω.1 ω.2 y ≤ limJumps t' ω y := by
  have hr : ∀ z, ∃ m : ℕ, z ∈ outerBd (centred x L) → ∀ n, m ≤ n →
      (bd z : ℕ∞) ≤ jumps (centred 0 n) t' ω.1 ω.2 z := by
    intro z
    by_cases hz : z ∈ outerBd (centred x L)
    · obtain ⟨m, hm⟩ := reached h9 (hbd z hz)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose m hm using hr
  obtain ⟨m0, h0⟩ := subset_centred 0 (centred x L ∪ outerBd (centred x L))
  intro y hy
  have h := h9 R d x L (centred 0 (max m0 ((outerBd (centred x L)).sup m))) t t' bd ω.1 ω.2
    (h0 _ (le_max_left _ _)) ht
    (fun z hz => hm z hz _ ((Finset.le_sup hz).trans (le_max_right _ _))) y hy
  exact h.trans (le_iSup (fun n : ℕ => jumps (centred 0 n) t' ω.1 ω.2 y) _)

theorem limitsUnderFixation_holds : Iid.ArrivalsAsStacks → RestrictionAndTranslation → LowerTest →
    Iid.LimitsUnderFixation := fun h8 h1 h9 _ _ _ =>
  ⟨fun _ _ hν hf => limit_finite_add hν (limit_finite h8 h1 h9 hf), lower_test h9⟩

end HeightStacks.Threshold
