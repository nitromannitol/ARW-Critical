/- If fixation does not hold almost surely, it fails almost surely. An unbounded number of
jumps at one site forces it at every neighbour, and boundedness at every site is a translation
invariant event, so it has probability `0` or `1`. -/
import StoredChipsThreshold.ZeroOneLaw
import StoredChipsThreshold.LegalListSupremum
import StoredChipsThreshold.ArrivalsAsStacks
import StoredChipsThreshold.JumpCountEquation
import StoredChipsThreshold.RestrictionAndTranslation
import ArwDensity.NbrGen

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ArwMonotonicity
open StoredChips (Rule centred)

namespace HeightStacks.Threshold

variable {d B : ℕ}

/-- The numbers of jumps from `x` along the centred cubes are bounded. -/
private def BddAt (t : Site d → ℕ) (e : DirSt d) (b : Site d → ℕ → Fin (B + 1)) (x : Site d) :
    Prop :=
  ∃ M : ℕ, ∀ n : ℕ, jumps (centred 0 n) t e b x ≤ M

/-- Every neighbour is named infinitely often by the directions at every site. -/
private def Often (e : DirSt d) : Prop :=
  ∀ (x : Site d) (a : Fin d × Bool) (M : ℕ), ∃ n, M ≤ sentTo e x (nbr x a) n

private lemma often_of_frequently {e : DirSt d}
    (h : ∀ (x : Site d) (a : Fin d × Bool) (N : ℕ), ∃ k, N ≤ k ∧ e x k = a) : Often e := by
  intro x a M
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨k, hk, hka⟩ := h x a n
    refine ⟨k + 1, ?_⟩
    have h1 : sentTo e x (nbr x a) n ≤ sentTo e x (nbr x a) k := sentTo_mono e x _ hk
    have h2 : sentTo e x (nbr x a) (k + 1) = sentTo e x (nbr x a) k + 1 := by
      unfold sentTo
      rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left (by rw [hka]),
        Finset.card_insert_of_notMem]
      simp
    omega

private lemma ae_frequently_one [NeZero d] (x : Site d) (a : Fin d × Bool) (N : ℕ) :
    ∀ᵐ e ∂dirLaw d, ∃ k, N ≤ k ∧ e x k = a := by
  set p : Measure (Fin d × Bool) := (PMF.uniformOfFintype (Fin d × Bool)).toMeasure with hp
  have hpp : IsProbabilityMeasure p := by
    rw [hp]
    infer_instance
  have hmp : MeasurePreserving (fun e : DirSt d => e x) (dirLaw d)
      (Measure.infinitePi fun _ : ℕ => p) :=
    measurePreserving_eval_infinitePi
      (fun _ : Site d => Measure.infinitePi fun _ : ℕ => p) x
  have h : ∀ᵐ s ∂Measure.infinitePi fun _ : ℕ => p, ∃ k, N ≤ k ∧ s k = a := by
    have hlt : p {a}ᶜ < 1 := by
      have ha : p {a} ≠ 0 := by
        rw [hp, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton a)]
        simp
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ENNReal.ofNat_ne_top
      rw [prob_compl_eq_one_sub (MeasurableSet.singleton a)]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ha
    have hle : ∀ m : ℕ, (Measure.infinitePi fun _ : ℕ => p)
        {s | ¬ ∃ k, N ≤ k ∧ s k = a} ≤ p {a}ᶜ ^ m := by
      intro m
      have hsub : {s : ℕ → Fin d × Bool | ¬ ∃ k, N ≤ k ∧ s k = a} ⊆
          Set.pi (Finset.Ico N (N + m) : Set ℕ) fun _ => {a}ᶜ := by
        intro s hs k hk hka
        exact hs ⟨k, (Finset.mem_Ico.1 hk).1, hka⟩
      refine (measure_mono hsub).trans ?_
      rw [Measure.infinitePi_pi _ (fun _ _ => (MeasurableSet.singleton a).compl)]
      simp
    rw [ae_iff]
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)
      zero_le
  exact hmp.quasiMeasurePreserving.ae h

/-- Almost surely the directions at every site give every neighbour infinitely often. -/
private lemma ae_often (d : ℕ) [NeZero d] : ∀ᵐ e ∂dirLaw d, Often e := by
  have h : ∀ᵐ e ∂dirLaw d, ∀ (x : Site d) (a : Fin d × Bool) (N : ℕ),
      ∃ k, N ≤ k ∧ e x k = a :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun a => ae_all_iff.2 fun N => ae_frequently_one x a N
  filter_upwards [h] with e he
  exact often_of_frequently he

private lemma centred_mono {m n : ℕ} (h : m ≤ n) (z : Site d) : centred z m ⊆ centred z n := by
  intro w hw
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ?_
  have := Finset.mem_Ioo.1 (Fintype.mem_piFinset.1 hw i)
  omega

private lemma centred_subset (z : Site d) :
    ∃ k : ℕ, ∀ n, centred z n ⊆ centred 0 (n + k) := by
  refine ⟨Finset.univ.sup fun i => (z i).natAbs, fun n w hw => ?_⟩
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ?_
  have h1 := Finset.mem_Ioo.1 (Fintype.mem_piFinset.1 hw i)
  have h2 : (z i).natAbs ≤ Finset.univ.sup fun i => (z i).natAbs :=
    Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
  simp only [Pi.zero_apply]
  omega

/-- The centre of the cubes does not matter. -/
private lemma bddAt_centre {t : Site d → ℕ} {e : DirSt d} {b : Site d → ℕ → Fin (B + 1)}
    {x : Site d} (z : Site d) (h : BddAt t e b x) :
    ∃ M : ℕ, ∀ n : ℕ, jumps (centred z n) t e b x ≤ M := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨k, hk⟩ := centred_subset z
  exact ⟨M, fun n => (jumps_mono_set e b (hk n) le_rfl x).trans (hM (n + k))⟩

/-- Bounded at a neighbour that is named infinitely often implies bounded at the site. -/
private lemma bddAt_of_nbr {t : Site d → ℕ} {e : DirSt d} {b : Site d → ℕ → Fin (B + 1)}
    (hb : FromZero b) (he : Often e) {x : Site d} {a : Fin d × Bool}
    (h : BddAt t e b (nbr x a)) : BddAt t e b x := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨N, hN⟩ := he x a (M + B + 1)
  set y := nbr x a with hy
  refine ⟨N, fun n => ?_⟩
  obtain ⟨n', hn, hx', hy'⟩ : ∃ n', n ≤ n' ∧ x ∈ centred 0 n' ∧ y ∈ centred 0 n' := by
    refine ⟨n + (Finset.univ.sup fun i => (x i).natAbs) +
      (Finset.univ.sup fun i => (y i).natAbs) + 1, by omega, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ?_
      have : (x i).natAbs ≤ Finset.univ.sup fun i => (x i).natAbs :=
        Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      omega
    · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ?_
      have : (y i).natAbs ≤ Finset.univ.sup fun i => (y i).natAbs :=
        Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      omega
  refine (jumps_mono_set e b (centred_mono hn 0) le_rfl x).trans ?_
  by_contra hlt
  have hNx : (N : ℕ∞) ≤ jumps (centred 0 n') t e b x := (not_le.1 hlt).le
  have hsum : ((M + B + 1 : ℕ) : ℕ∞) ≤ (t y : ℕ∞) +
      ∑ z ∈ centred 0 n', upto (sentTo e z y) (jumps (centred 0 n') t e b z) := by
    have h1 : ((M + B + 1 : ℕ) : ℕ∞) ≤ upto (sentTo e x y) (jumps (centred 0 n') t e b x) :=
      (Nat.cast_le.2 hN).trans (le_upto hNx)
    refine h1.trans (le_trans ?_ le_add_self)
    exact Finset.single_le_sum
      (f := fun z => upto (sentTo e z y) (jumps (centred 0 n') t e b z))
      (fun _ _ => zero_le) hx'
  have hreq : jumps (centred 0 n') t e b y = upto (needed (b y)) ((t y : ℕ∞) +
      ∑ z ∈ centred 0 n', upto (sentTo e z y) (jumps (centred 0 n') t e b z)) := by
    conv_lhs => rw [← required_jumps (centred 0 n') t e b]
    exact ite_eq_left hy'
  have h2 : (needed (b y) (M + B + 1) : ℕ∞) ≤ (M : ℕ∞) :=
    (le_upto hsum).trans (hreq ▸ hM n')
  have h3 : needed (b y) (M + B + 1) ≤ M := Nat.cast_le.1 h2
  have h4 := needed_add_eq (b y) (hb y).2 (M + B + 1)
  have h5 : (b y (M + B + 1) : ℕ) ≤ B := Fin.is_le _
  have h6 : (b y 0 : ℕ) = 0 := by rw [(hb y).1, Fin.val_zero]
  omega

/-- One site decides for all. -/
private lemma bddAt_all {t : Site d → ℕ} {e : DirSt d} {b : Site d → ℕ → Fin (B + 1)}
    (hb : FromZero b) (he : Often e) (h : BddAt t e b 0) : ∀ x, BddAt t e b x := by
  by_contra hne
  obtain ⟨x, hx⟩ := not_forall.1 hne
  have huniv := ArwDensity.nbrGen_holds d {x | ¬ BddAt t e b x} ⟨x, hx⟩
    fun y hy a hn => hy (bddAt_of_nbr hb he hn)
  have h0 : (0 : Site d) ∈ {x | ¬ BddAt t e b x} := huniv ▸ Set.mem_univ _
  exact h0 h

private lemma image_centred (z : Site d) (n : ℕ) :
    (centred z n).image (fun w => w - z) = centred 0 n := by
  ext w
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ?_
    have := Finset.mem_Ioo.1 (Fintype.mem_piFinset.1 hu i)
    simp only [Pi.zero_apply, Pi.sub_apply]
    omega
  · intro hw
    refine ⟨w + z, Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ?_, add_sub_cancel_right w z⟩
    have := Finset.mem_Ioo.1 (Fintype.mem_piFinset.1 hw i)
    simp only [Pi.zero_apply] at this
    simp only [Pi.add_apply]
    omega

/-- Boundedness at every site is kept by a translation. -/
private lemma all_shift (z : Site d) {t : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} (h : ∀ x, BddAt t e b x) :
    ∀ x, BddAt (fun w => t (w + z)) (fun w => e (w + z)) (fun w => b (w + z)) x := by
  intro x
  obtain ⟨M, hM⟩ := bddAt_centre z (h (x + z))
  refine ⟨M, fun n => ?_⟩
  have hs := jumps_shift z (centred z n) t e b x
  rw [image_centred] at hs
  exact hs.le.trans (hM n)

private lemma measurableSet_all : MeasurableSet
    {ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) |
      ∀ x, BddAt ω.1 ω.2.1 ω.2.2 x} := by
  unfold BddAt
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  exact MeasurableSet.iInter fun x => MeasurableSet.iUnion fun M => MeasurableSet.iInter fun n =>
    measurable_jumps (centred 0 n) x (MeasurableSet.of_discrete (s := Set.Iic (M : ℕ∞)))

/-- The statement for directions and heights. -/
private lemma fixes_or_fails (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (h : ¬ ∀ᵐ ω ∂iidLaw R d ν, BddAt ω.1 ω.2.1 ω.2.2 0) :
    ∀ᵐ ω ∂iidLaw R d ν, ¬ BddAt ω.1 ω.2.1 ω.2.2 0 := by
  have hin : IsProbabilityMeasure (iidInput d ν) := by
    unfold iidInput
    infer_instance
  have hdir : IsProbabilityMeasure (dirLaw d) := by
    unfold dirLaw
    infer_instance
  have hch : IsProbabilityMeasure (chainLaw R 0) := by
    unfold chainLaw
    infer_instance
  have hht : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by
    unfold heightLaw
    infer_instance
  have hst : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by
    unfold stackLaw
    infer_instance
  have hlaw : IsProbabilityMeasure (iidLaw R d ν) := by
    unfold iidLaw
    infer_instance
  have hoften : ∀ᵐ ω ∂iidLaw R d ν, Often ω.2.1 := by
    have h1 : ∀ᵐ ω ∂stackLaw R d fun _ => 0, Often ω.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_often d)
    exact Measure.quasiMeasurePreserving_snd.ae h1
  have hzero : ∀ᵐ ω ∂iidLaw R d ν, FromZero ω.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (LargeJumps.ae_fromZero : ∀ᵐ ω ∂stackLaw R d fun _ => 0, FromZero ω.2)
  set A : Set ((Site d → ℕ) × DirSt d × HtSt R d) :=
    {ω | ∀ x, BddAt ω.1 ω.2.1 ω.2.2 x} with hAdef
  have hA : MeasurableSet A := measurableSet_all
  have hinv : ∀ z : Site d, (fun ω : (Site d → ℕ) × DirSt d × HtSt R d =>
      ((fun w => ω.1 (w + z)), (fun w => ω.2.1 (w + z)), fun w => ω.2.2 (w + z))) ⁻¹' A = A := by
    intro z
    ext ω
    refine ⟨fun hω => ?_, fun hω => all_shift z hω⟩
    have h1 := all_shift (-z) hω
    simp only [neg_add_cancel_right] at h1
    exact h1
  rcases zero_or_one_of_translationInvariant R d ν hA hinv with h0 | h1
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hoften, hzero] with ω hω ho hz hb
    exact hω (bddAt_all hz ho hb)
  · refine absurd ?_ h
    have h2 : ∀ᵐ ω ∂iidLaw R d ν, ω ∈ A := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff hA).2 h1
    filter_upwards [h2] with ω hω
    exact hω 0

/-- Fixation holds almost surely or fails almost surely. -/
theorem fixatesOrFails_holds : FixatesOrFails := by
  intro R d _ ν _ hnot
  have h8 := arrivalsAsStacks_holds legalListSupremum_holds R d
  obtain ⟨hmp, hfz, heq, _⟩ := h8
  have hiff := fixates_iff_of_law legalListSupremum_holds R d ν
  have h1 : ¬ ∀ᵐ ω ∂iidLaw R d ν, BddAt ω.1 ω.2.1 ω.2.2 0 := fun h => hnot (hiff.2 h)
  have h2 := fixes_or_fails R d ν h1
  have hin : IsProbabilityMeasure (iidInput d ν) := by
    unfold iidInput
    infer_instance
  have hq : IsProbabilityMeasure (StoredChips.stacksLaw R d) := by
    unfold StoredChips.stacksLaw
    infer_instance
  have hr : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by
    rw [← hmp.map_eq]
    infer_instance
  have hp := (MeasurePreserving.id (iidInput d ν)).prod hmp
  have h3 := hp.quasiMeasurePreserving.ae h2
  have h4 : ∀ᵐ ω ∂(iidInput d ν).prod (StoredChips.stacksLaw R d),
      FromZero (StoredChips.heightAfter ω.2) :=
    Measure.quasiMeasurePreserving_snd.ae (hmp.quasiMeasurePreserving.ae hfz)
  filter_upwards [h3, h4] with ω hω hz
  rintro ⟨M, hM⟩
  refine hω ⟨M, fun n => ?_⟩
  have h5 := hM n
  rw [heq ω.2 hz] at h5
  exact h5

end HeightStacks.Threshold
