import StoredChipsThreshold.BaseClaims

/-!
The facts about the jump count that several claims of the threshold theorem start from: the value of
a function at a possibly infinite argument, the jump counts as a least fixed point and as
the supremum of the iterates from `0`, with their measurability. The statements are in
`BaseClaims.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

/-! ### The value at a possibly infinite argument -/

theorem le_upto {f : ℕ → ℕ} {n : ℕ} {m : ℕ∞} (h : (n : ℕ∞) ≤ m) : (f n : ℕ∞) ≤ upto f m :=
  le_iSup₂ (f := fun (k : ℕ) (_ : (k : ℕ∞) ≤ m) => (f k : ℕ∞)) n h

theorem upto_le {f : ℕ → ℕ} {m a : ℕ∞} (h : ∀ n : ℕ, (n : ℕ∞) ≤ m → (f n : ℕ∞) ≤ a) :
    upto f m ≤ a :=
  iSup₂_le h

theorem upto_mono (f : ℕ → ℕ) : Monotone (upto f) := fun _ _ h =>
  upto_le fun _ hn => le_upto (hn.trans h)

theorem upto_natCast {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) : upto f n = f n :=
  le_antisymm (upto_le fun _ hk => by exact_mod_cast hf (by exact_mod_cast hk)) (le_upto le_rfl)

theorem upto_iSup (f : ℕ → ℕ) (m : ℕ → ℕ∞) : upto f (⨆ k, m k) = ⨆ k, upto f (m k) := by
  refine le_antisymm (upto_le fun n hn => ?_) (iSup_le fun k => upto_mono f (le_iSup m k))
  have h : ∃ k, (n : ℕ∞) ≤ m k := by
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ j =>
      have hj : (j : ℕ∞) < ⨆ k, m k :=
        lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hn
      obtain ⟨k, hk⟩ := lt_iSup_iff.1 hj
      refine ⟨k, ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hk
  obtain ⟨k, hk⟩ := h
  exact le_iSup_of_le k (le_upto hk)

theorem needed_mono {B : ℕ} (s : ℕ → Fin (B + 1)) : Monotone (needed s) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem sentTo_mono {d : ℕ} (e : DirSt d) (y x : Site d) : Monotone (sentTo e y x) := fun _ _ h =>
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem monotoneJumpValues_holds : MonotoneJumpValues :=
  ⟨upto_mono, fun _ hf n => upto_natCast hf n, upto_iSup, fun _ s => needed_mono s,
    fun _ e y x => sentTo_mono e y x⟩

/-! ### The jump counts are the least fixed point -/

section Jumps

variable {d B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
  (b : Site d → ℕ → Fin (B + 1))

theorem required_mono : Monotone (required V t e b) := by
  intro u v h x
  unfold required
  split_ifs
  · exact upto_mono _ (add_le_add le_rfl (Finset.sum_le_sum fun y _ => upto_mono _ (h y)))
  · exact le_rfl

/-- `required` as a monotone map, so that `jumps` is its `OrderHom.lfp`. -/
noncomputable def requiredHom : (Site d → ℕ∞) →o (Site d → ℕ∞) :=
  ⟨required V t e b, required_mono V t e b⟩

theorem jumps_eq_lfp : jumps V t e b = (requiredHom V t e b).lfp := rfl

theorem required_jumps : required V t e b (jumps V t e b) = jumps V t e b :=
  (requiredHom V t e b).map_lfp

theorem jumps_le {u : Site d → ℕ∞} (h : required V t e b u ≤ u) : jumps V t e b ≤ u :=
  (requiredHom V t e b).lfp_le h

theorem jumps_of_notMem {x : Site d} (hx : x ∉ V) : jumps V t e b x = 0 := by
  rw [← required_jumps V t e b]
  exact ite_eq_right hx

theorem jumpCountFixedPoint_holds : JumpCountFixedPoint := fun _ _ V t e b =>
  ⟨required_mono V t e b, required_jumps V t e b, fun _ h => jumps_le V t e b h,
    fun _ hx => jumps_of_notMem V t e b hx⟩

/-! ### The jump counts are the supremum of the iterates -/

theorem iterate_required_mono : Monotone fun n => (required V t e b)^[n] ⊥ :=
  (required_mono V t e b).monotone_iterate_of_le_map bot_le

theorem jumps_eq_iSup : jumps V t e b = ⨆ n : ℕ, (required V t e b)^[n] ⊥ := by
  have hI := iterate_required_mono V t e b
  refine le_antisymm (jumps_le V t e b fun x => ?_) (iSup_le fun n => ?_)
  · rw [iSup_apply]
    change (if x ∈ V then upto (needed (b x))
      ((t x : ℕ∞) + ∑ y ∈ V, upto (sentTo e y x) ((⨆ n, (required V t e b)^[n] ⊥) y)) else 0)
        ≤ ⨆ n, (required V t e b)^[n] ⊥ x
    split_ifs with hx
    · have hg : ∀ y, Monotone fun n => upto (sentTo e y x) ((required V t e b)^[n] ⊥ y) :=
        fun y _ _ h => upto_mono _ (hI h y)
      have hsum : (t x : ℕ∞) + ∑ y ∈ V, upto (sentTo e y x) ((⨆ n, (required V t e b)^[n] ⊥) y)
          = ⨆ n, ((t x : ℕ∞) + ∑ y ∈ V, upto (sentTo e y x) ((required V t e b)^[n] ⊥ y)) := by
        simp only [iSup_apply, upto_iSup]
        rw [ENat.sum_iSup_of_monotone hg, ENat.add_iSup]
      rw [hsum, upto_iSup]
      refine iSup_le fun n => le_iSup_of_le (n + 1) ?_
      rw [Function.iterate_succ_apply']
      exact (ite_eq_left hx).ge
    · exact bot_le
  · induction n with
    | zero => exact bot_le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (required_mono V t e b ih).trans (required_jumps V t e b).le

end Jumps

/-- A supremum of a sequence of measurable functions with values in `ℕ∞` is measurable. -/
theorem measurable_iSup_enat {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℕ∞}
    (hf : ∀ n, Measurable (f n)) : Measurable fun a => ⨆ n, f n a := by
  have h : ∀ c : ℕ∞, MeasurableSet {a | ⨆ n, f n a ≤ c} := fun c => by
    simp only [iSup_le_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => hf n (MeasurableSet.of_discrete (s := Set.Iic c))
  refine measurable_to_countable' fun c => ?_
  have e : (fun a => ⨆ n, f n a) ⁻¹' {c}
      = {a | ⨆ n, f n a ≤ c} ∩ ⋂ (k : ℕ∞) (_ : k < c), {a | ⨆ n, f n a ≤ k}ᶜ := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_compl_iff]
    refine ⟨fun ha => ⟨ha.le, fun k hk hle => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
    · exact absurd (ha ▸ hle) (not_le.2 hk)
    · exact le_antisymm h1 (not_lt.1 fun hlt => h2 _ hlt le_rfl)
  rw [e]
  exact (h c).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (h k).compl)

theorem measurable_jumps {d B : ℕ} (V : Finset (Site d)) (x : Site d) :
    Measurable fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      jumps V ω.1 ω.2.1 ω.2.2 x := by
  have hb : ∀ (y : Site d) (k : ℕ), Measurable
      fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) => ω.2.2 y k := fun y k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply y).comp measurable_snd.snd)
  have he : ∀ (y : Site d) (k : ℕ), Measurable
      fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) => ω.2.1 y k := fun y k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply y).comp measurable_snd.fst)
  have : MeasurableAdd₂ ℕ∞ := ⟨measurable_of_countable _⟩
  have hn : ∀ (y : Site d) (n : ℕ), Measurable
      fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) => needed (ω.2.2 y) n := by
    intro y n
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (measurable_of_countable fun p : Fin (B + 1) × Fin (B + 1) =>
      (p.1 : ℕ) + 1 - (p.2 : ℕ)).comp ((hb y k).prodMk (hb y (k + 1)))
  have hs : ∀ (y z : Site d) (n : ℕ), Measurable
      fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) => sentTo ω.2.1 y z n := by
    intro y z n
    simp only [sentTo, Finset.card_filter]
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (measurable_of_countable fun a : Fin d × Bool =>
      if nbr y a = z then (1 : ℕ) else 0).comp (he y k)
  have hu : ∀ f : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) → ℕ → ℕ,
      (∀ n, Measurable fun ω => f ω n) →
      ∀ m : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) → ℕ∞, Measurable m →
        Measurable fun ω => upto (f ω) (m ω) := by
    intro f hf m hm
    unfold upto
    refine measurable_iSup_enat fun n => ?_
    simp only [iSup_eq_if]
    exact Measurable.ite (hm (MeasurableSet.of_discrete (s := {k : ℕ∞ | (n : ℕ∞) ≤ k})))
      ((measurable_of_countable fun k : ℕ => (k : ℕ∞)).comp (hf n)) measurable_const
  have hit : ∀ (n : ℕ) (y : Site d), Measurable
      fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
        (required V ω.1 ω.2.1 ω.2.2)^[n] ⊥ y := by
    intro n
    induction n with
    | zero => exact fun _ => measurable_const
    | succ n ih =>
      intro y
      simp only [Function.iterate_succ_apply', required]
      split_ifs
      · refine hu _ (fun k => hn y k) _ ?_
        have h1 : Measurable fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
            (ω.1 y : ℕ∞) :=
          (measurable_of_countable fun k : ℕ => (k : ℕ∞)).comp
            ((measurable_pi_apply y).comp measurable_fst)
        have h2 : Measurable fun ω : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) =>
            ∑ z ∈ V, upto (sentTo ω.2.1 z y) ((required V ω.1 ω.2.1 ω.2.2)^[n] ⊥ z) :=
          Finset.measurable_sum _ fun z _ => hu _ (fun k => hs z y k) _ (ih z)
        exact (measurable_of_countable fun p : ℕ∞ × ℕ∞ => p.1 + p.2).comp (h1.prodMk h2)
      · exact measurable_const
  simp only [jumps_eq_iSup, iSup_apply]
  exact measurable_iSup_enat fun n => hit n x

theorem jumpCountMeasurable_holds : JumpCountMeasurable := fun _ _ V =>
  ⟨fun t e b => jumps_eq_iSup V t e b, fun x => measurable_jumps V x⟩

end HeightStacks.Threshold
