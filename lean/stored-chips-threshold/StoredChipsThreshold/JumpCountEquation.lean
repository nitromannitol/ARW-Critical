import StoredChipsThreshold.JumpCountBounds
import StoredChips.StackReadingLaw

/-!
`JumpCountEquation`: the jump counts on a finite set solve their equation, are the counts of a legal
list that ends stable, grow with the input and the set, have finite means, and no particle is lost
except by leaving the set.

The finite mean comes from ordinary walks. Under the law of the chains the heights rise by at most
`1`, so `n` arrivals require at most `n + B` jumps. Hence the jump counts are at most those of the
walks with `B` more particles at every site (`jumps_le_walk`), and these have a finite mean
(`lintegral_walkOdo_lt_top`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-! ### The heights under the law of the chains -/

/-- A chain of the rule rises by at most `1` at every step. -/
theorem ae_chain_rise (R : Rule) (h : Fin (R.B + 1)) :
    ∀ᵐ b ∂chainLaw R h, ∀ n, (b (n + 1) : ℕ) ≤ (b n : ℕ) + 1 := by
  refine ae_all_iff.2 fun n => ?_
  rw [ae_iff]
  let ext : (Fin (n + 2) → Fin (R.B + 1)) → ℕ → Fin (R.B + 1) :=
    fun v j => v ⟨min j (n + 1), by omega⟩
  have hsub : {b : ℕ → Fin (R.B + 1) | ¬(b (n + 1) : ℕ) ≤ (b n : ℕ) + 1}
      ⊆ ⋃ v ∈ {v | ¬(ext v (n + 1) : ℕ) ≤ (ext v n : ℕ) + 1}, initialCylinder (n + 1) (ext v) := by
    intro b hb
    have hv : ∀ j ≤ n + 1, ext (fun i => b i) j = b j := fun j hj =>
      congrArg b (min_eq_left hj)
    refine Set.mem_biUnion (x := fun i : Fin (n + 2) => b i) ?_ fun j hj => (hv j hj).symm
    change ¬(ext (fun i => b i) (n + 1) : ℕ) ≤ (ext (fun i => b i) n : ℕ) + 1
    rw [hv _ le_rfl, hv _ (Nat.le_succ n)]
    exact hb
  refine measure_mono_null hsub ((measure_biUnion_null_iff (Set.to_countable _)).2 fun v hv => ?_)
  have h0 : R.K (ext v n) (ext v (n + 1)) = 0 := by
    by_contra hK
    exact hv (R.jump _ _ hK)
  rw [chainLaw_initialCylinder, Finset.prod_eq_zero (Finset.self_mem_range_succ n) h0, mul_zero]

theorem ae_heights (R : Rule) (x0 : Site d → Fin (R.B + 1)) :
    ∀ᵐ b ∂heightLaw R d x0, ∀ x, b x 0 = x0 x ∧ ∀ n, (b x (n + 1) : ℕ) ≤ (b x n : ℕ) + 1 := by
  have hprob : ∀ g, IsProbabilityMeasure (chainLaw R g) := fun g => by
    unfold chainLaw; infer_instance
  refine ae_all_iff.2 fun x => Filter.Eventually.and (ae_start R x0 x) ?_
  exact (measurePreserving_eval_infinitePi (fun l => chainLaw R (x0 l)) x).quasiMeasurePreserving.ae
    (ae_chain_rise R (x0 x))

theorem needed_add_eq {B : ℕ} (s : ℕ → Fin (B + 1))
    (hs : ∀ n, (s (n + 1) : ℕ) ≤ (s n : ℕ) + 1) (n : ℕ) :
    needed s n + (s n : ℕ) = n + (s 0 : ℕ) := by
  induction n with
  | zero => simp [needed]
  | succ n ih =>
    have h : needed s (n + 1) = needed s n + ((s n : ℕ) + 1 - (s (n + 1) : ℕ)) :=
      Finset.sum_range_succ _ n
    have := hs n
    omega

/-! ### The balance of the particles -/

theorem sum_sentTo_add (V : Finset (Site d)) (e : DirSt d) (y : Site d) (n : ℕ) :
    ∑ x ∈ V, sentTo e y x n + ((Finset.range n).filter fun k => nbr y (e y k) ∉ V).card = n := by
  have h : ((Finset.range n).filter fun k => nbr y (e y k) ∈ V).card
      = ∑ x ∈ V, sentTo e y x n := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := (Finset.range n).filter fun k => nbr y (e y k) ∈ V)
      (f := fun k => nbr y (e y k)) (t := V) fun k hk => (Finset.mem_filter.1 hk).2]
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold sentTo
    rw [Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
  rw [← h, Finset.card_filter_add_card_filter_not, Finset.card_range]

theorem balance {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (hb : ∀ x k, (b x (k + 1) : ℕ) ≤ (b x k : ℕ) + 1)
    (hfin : ∀ x, jumps V t e b x ≠ ⊤) :
    (∀ x ∈ V, madeJumps V t (e, b) x + (terminal V t (e, b) x : ℕ)
        = arrived V t (e, b) x + (b x 0 : ℕ)) ∧
    ∑ x ∈ V, (t x + (b x 0 : ℕ))
      = ∑ x ∈ V, (terminal V t (e, b) x : ℕ)
        + ∑ y ∈ V, ((Finset.range (madeJumps V t (e, b) y)).filter
            fun k => nbr y (e y k) ∉ V).card := by
  have hU : (fun x => (madeJumps V t (e, b) x : ℕ∞)) = jumps V t e b :=
    funext fun x => ENat.natCast_toNat (hfin x)
  have hsite : ∀ x ∈ V, madeJumps V t (e, b) x + (terminal V t (e, b) x : ℕ)
      = arrived V t (e, b) x + (b x 0 : ℕ) := by
    intro x hx
    have hA : arrived V t (e, b) x = t x + deliver V e (madeJumps V t (e, b)) x :=
      ite_eq_left hx
    have hM : madeJumps V t (e, b) x = needed (b x) (arrived V t (e, b) x) := by
      have h := congrFun (required_jumps V t e b) x
      rw [← hU, required_natCast _ hx, ← hA] at h
      have h' : (madeJumps V t (e, b) x : ℕ∞) = (needed (b x) (arrived V t (e, b) x) : ℕ∞) :=
        h.symm
      exact_mod_cast h'
    rw [hM]
    exact needed_add_eq (b x) (hb x) _
  refine ⟨hsite, ?_⟩
  have h1 : ∑ x ∈ V, madeJumps V t (e, b) x + ∑ x ∈ V, (terminal V t (e, b) x : ℕ)
      = ∑ x ∈ V, (t x + (b x 0 : ℕ))
        + ∑ x ∈ V, ∑ y ∈ V, sentTo e y x (madeJumps V t (e, b) y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hA : arrived V t (e, b) x = t x + ∑ y ∈ V, sentTo e y x (madeJumps V t (e, b) y) :=
      ite_eq_left hx
    rw [hsite x hx, hA]
    omega
  have h2 : ∑ x ∈ V, ∑ y ∈ V, sentTo e y x (madeJumps V t (e, b) y)
      + ∑ y ∈ V, ((Finset.range (madeJumps V t (e, b) y)).filter
          fun k => nbr y (e y k) ∉ V).card = ∑ y ∈ V, madeJumps V t (e, b) y := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => sum_sentTo_add V e y _
  omega

/-! ### Measurability and the mean -/

-- `jumps` is an infimum: matching the composed function must not unfold it.
attribute [local irreducible] jumps in
theorem measurable_jumps_comp {α : Type*} [MeasurableSpace α] {B : ℕ} (V : Finset (Site d))
    (t : Site d → ℕ) (x : Site d) {e : α → DirSt d} {b : α → Site d → ℕ → Fin (B + 1)}
    (he : Measurable e) (hb : Measurable b) : Measurable fun a => jumps V t (e a) (b a) x := by
  have hf : Measurable fun a => (t, e a, b a) := measurable_const.prodMk (he.prodMk hb)
  have h := (measurable_jumps (B := B) V x).comp hf
  simp only [Function.comp_def] at h
  exact h

theorem jumps_measurable_stack (R : Rule) [NeZero d] (V : Finset (Site d)) (t : Site d → ℕ)
    (x : Site d) : Measurable fun ω : DirSt d × HtSt R d => jumps V t ω.1 ω.2 x :=
  measurable_jumps_comp V t x (e := Prod.fst) (b := Prod.snd) measurable_fst measurable_snd

theorem jumps_le_walk_ae (R : Rule) [NeZero d] (V : Finset (Site d)) (t : Site d → ℕ)
    (x0 : Site d → Fin (R.B + 1)) :
    ∀ᵐ ω ∂stackLaw R d x0,
      ∀ x, jumps V t ω.1 ω.2 x ≤ jumps V (fun y => t y + R.B) ω.1 (fun _ => store 0) x := by
  have hHprob : IsProbabilityMeasure (heightLaw R d x0) := by
    have hprob : ∀ g, IsProbabilityMeasure (chainLaw R g) := fun g => by
      unfold chainLaw; infer_instance
    unfold heightLaw; infer_instance
  have h : ∀ᵐ ω ∂stackLaw R d x0,
      ∀ x, ω.2 x 0 = x0 x ∧ ∀ n, (ω.2 x (n + 1) : ℕ) ≤ (ω.2 x n : ℕ) + 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_heights R x0)
  filter_upwards [h] with ω hω
  refine jumps_le_walk V t ω.1 ω.2 fun x n => ?_
  have h1 := needed_add_eq (ω.2 x) (hω x).2 n
  have h2 := (ω.2 x 0).is_le
  omega

theorem lintegral_jumps_lt_top (R : Rule) [NeZero d] (V : Finset (Site d)) (t : Site d → ℕ)
    (x0 : Site d → Fin (R.B + 1)) :
    ∫⁻ ω, ∑ x ∈ V, ENat.toENNReal (jumps V t ω.1 ω.2 x) ∂stackLaw R d x0 < ⊤ := by
  have hHprob : IsProbabilityMeasure (heightLaw R d x0) := by
    have hprob : ∀ g, IsProbabilityMeasure (chainLaw R g) := fun g => by
      unfold chainLaw; infer_instance
    unfold heightLaw; infer_instance
  have hgm : ∀ x, Measurable fun e : DirSt d =>
      ENat.toENNReal (jumps V (fun y => t y + R.B) e (fun _ => store 0) x) := fun x =>
    (measurable_of_countable ENat.toENNReal).comp
      (measurable_jumps_comp V (fun y => t y + R.B) x (e := fun e => e)
        (b := fun _ _ => store 0) measurable_id measurable_const)
  have hmap : (stackLaw R d x0).map Prod.fst = dirLaw d := by
    unfold stackLaw
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  calc ∫⁻ ω, ∑ x ∈ V, ENat.toENNReal (jumps V t ω.1 ω.2 x) ∂stackLaw R d x0
      ≤ ∫⁻ ω, ∑ x ∈ V, ENat.toENNReal
          (jumps V (fun y => t y + R.B) ω.1 (fun _ => store 0) x) ∂stackLaw R d x0 := by
        refine lintegral_mono_ae ?_
        filter_upwards [jumps_le_walk_ae R V t x0] with ω hω
        exact Finset.sum_le_sum fun x _ => ENat.toENNReal_le.2 (hω x)
    _ = ∫⁻ e, ∑ x ∈ V, ENat.toENNReal
          (jumps V (fun y => t y + R.B) e (fun _ => store 0) x) ∂dirLaw d := by
        rw [← hmap, lintegral_map (Finset.measurable_sum _ fun x _ => hgm x) measurable_fst]
    _ = ∑ x ∈ V, ∫⁻ e, ENat.toENNReal
          (jumps V (fun y => t y + R.B) e (fun _ => store 0) x) ∂dirLaw d :=
        lintegral_finsetSum _ fun x _ => hgm x
    _ < ⊤ := by
        refine ENNReal.sum_lt_top.2 fun x hx => ?_
        refine lt_of_le_of_lt (lintegral_mono fun e => ?_)
          (lintegral_walkOdo_lt_top V (fun y => t y + R.B) ⟨x, hx⟩)
        exact ENat.toENNReal_le.2 (jumps_walk_le_odo V _ e x)

theorem ae_jumps_ne_top (R : Rule) [NeZero d] (V : Finset (Site d)) (t : Site d → ℕ)
    (x0 : Site d → Fin (R.B + 1)) :
    ∀ᵐ ω ∂stackLaw R d x0, ∀ x, jumps V t ω.1 ω.2 x ≠ ⊤ := by
  have hsm : Measurable fun ω : DirSt d × HtSt R d =>
      ∑ x ∈ V, ENat.toENNReal (jumps V t ω.1 ω.2 x) :=
    Finset.measurable_sum _ fun x _ =>
      (measurable_of_countable ENat.toENNReal).comp (jumps_measurable_stack R V t x)
  filter_upwards [ae_lt_top hsm (lintegral_jumps_lt_top R V t x0).ne] with ω hω x
  by_cases hx : x ∈ V
  · have h := ENNReal.sum_lt_top.1 hω x hx
    exact fun htop => by
      rw [htop] at h
      exact lt_irrefl _ h
  · rw [jumps_of_notMem V t _ _ hx]
    exact ENat.zero_ne_top

theorem jumps_eq_count {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (l : List (Site d)) (hl : LegalList V t e b l)
    (hs : StableAt V t e b fun y => l.count y) (x : Site d) :
    jumps V t e b x = (l.count x : ℕ∞) := by
  refine le_antisymm (jumps_le V t e b (u := fun y => (l.count y : ℕ∞)) (fun y => ?_) x)
    (legal_count_le (required_jumps V t e b).le l hl x)
  by_cases hy : y ∈ V
  · rw [required_natCast (fun z => l.count z) hy]
    exact Nat.cast_le.2 (hs y hy)
  · unfold required
    rw [ite_eq_right hy]
    exact zero_le

/-! ### The claim -/

/-- **`JumpCountEquation`.** -/
theorem jumpCountEquation_holds : JumpCountEquation := by
  intro R d _
  exact ⟨fun V t e b => ⟨required_jumps V t e b, fun x hx => jumps_of_notMem V t e b hx⟩,
    fun V t e b l hl hs x => jumps_eq_count V t e b l hl hs x,
    fun V W t t' e b hVW ht => jumps_mono_set e b hVW ht,
    fun V t x0 => ⟨fun x => jumps_measurable_stack R V t x, ae_jumps_ne_top R V t x0,
      lintegral_jumps_lt_top R V t x0⟩,
    fun V t e b hb hfin => balance V t e b hb hfin⟩

end HeightStacks.Threshold
