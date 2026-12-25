import StoredChipsShape.Claims
import StoredChipsThreshold.JumpCountFacts
import ArwPoint.Toppling
import ArwStacks.S1c1

/-!
Lemmas for `FrozenMeanInequality` (S l.403-407). Whether `y` makes more than `j` jumps in the frozen
process does not depend on its direction number `j`, because the jump counts are a least solution.
Exchanging two directions at this place keeps the law. Last, the particles that the neighbours send.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d B : ℕ}

/-! ### A count above `j` does not depend on direction number `j` -/

private theorem upto_congr {f g : ℕ → ℕ} {m : ℕ∞} (h : ∀ n : ℕ, (n : ℕ∞) ≤ m → f n = g n) :
    upto f m = upto g m :=
  le_antisymm (upto_le fun n hn => by rw [h n hn]; exact le_upto hn)
    (upto_le fun n hn => by rw [← h n hn]; exact le_upto hn)

/-- If the count at `y` is at most `j`, it stays so when direction number `j` at `y` is changed. -/
theorem frozenJumps_le_of_agree {k : ℕ} {V : Finset (Site d)} {t : Site d → ℕ}
    {e e' : DirSt d} {b : Site d → ℕ → Fin (B + 1)} {y : Site d} {j : ℕ}
    (hfix : frozenReq k V t e b (frozenJumps k V t e b) = frozenJumps k V t e b)
    (he : ∀ x i, ¬ (x = y ∧ i = j) → e' x i = e x i) (hj : frozenJumps k V t e b y ≤ j) :
    frozenJumps k V t e' b y ≤ j := by
  have hsent : ∀ (w x : Site d) (n : ℕ), (n : ℕ∞) ≤ frozenJumps k V t e b w →
      sentTo e' w x n = sentTo e w x n := by
    intro w x n hn
    unfold sentTo
    refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
    rw [he w i]
    rintro ⟨rfl, rfl⟩
    have h1 : (n : ℕ∞) ≤ (i : ℕ∞) := hn.trans hj
    have h2 : n ≤ i := by exact_mod_cast h1
    exact absurd (Finset.mem_range.1 hi) (not_lt.2 h2)
  have hreq : frozenReq k V t e' b (frozenJumps k V t e b)
      = frozenReq k V t e b (frozenJumps k V t e b) := by
    funext x
    unfold frozenReq required
    have hs : ∑ w ∈ V, upto (sentTo e' w x) (frozenJumps k V t e b w)
        = ∑ w ∈ V, upto (sentTo e w x) (frozenJumps k V t e b w) :=
      Finset.sum_congr rfl fun w _ => upto_congr fun n hn => hsent w x n hn
    rw [hs]
  have hle : frozenJumps k V t e' b ≤ frozenJumps k V t e b :=
    sInf_le (show frozenReq k V t e' b (frozenJumps k V t e b) ≤ frozenJumps k V t e b from
      (hreq.trans hfix).le)
  exact (hle y).trans hj

/-! ### Exchanging directions at one place -/

/-- The directions with the permutation `σ` applied to entry number `j` at `y`. -/
noncomputable def turn (y : Site d) (j : ℕ) (σ : Equiv.Perm (Fin d × Bool)) (e : DirSt d) :
    DirSt d :=
  fun x i => if x = y ∧ i = j then σ (e x i) else e x i

private theorem uniform_map [NeZero d] (σ : Equiv.Perm (Fin d × Bool)) :
    (PMF.uniformOfFintype (Fin d × Bool)).toMeasure.map σ
      = (PMF.uniformOfFintype (Fin d × Bool)).toMeasure := by
  rw [PMF.toMeasure_map (σ : Fin d × Bool → Fin d × Bool) _ Measurable.of_discrete]
  refine congrArg (fun p : PMF (Fin d × Bool) => p.toMeasure) ?_
  ext a
  rw [PMF.map_apply, tsum_eq_single (σ.symm a)]
  · simp
  · intro c hc
    refine ite_eq_right fun h => hc ?_
    rw [h, Equiv.symm_apply_apply]

/-- Permuting the values at one place keeps the law of the directions. -/
theorem measurePreserving_turn [NeZero d] (y : Site d) (j : ℕ)
    (σ : Equiv.Perm (Fin d × Bool)) : MeasurePreserving (turn y j σ) (dirLaw d) (dirLaw d) := by
  set ν := (PMF.uniformOfFintype (Fin d × Bool)).toMeasure with hν
  let f : Site d → ℕ → Fin d × Bool → Fin d × Bool :=
    fun x i a => if x = y ∧ i = j then σ a else a
  have hf : ∀ x i, Measurable (f x i) := fun _ _ => Measurable.of_discrete
  have hfν : ∀ x i, ν.map (f x i) = ν := by
    intro x i
    by_cases h : x = y ∧ i = j
    · have e : f x i = σ := funext fun a => ite_eq_left h
      rw [e]
      exact uniform_map σ
    · have e : f x i = id := funext fun a => ite_eq_right h
      rw [e, Measure.map_id]
  have hrow : ∀ x, Measurable fun (s : ℕ → Fin d × Bool) i => f x i (s i) := fun x =>
    Measurable.of_eval fun i => (hf x i).comp (measurable_pi_apply i)
  have hrowν : ∀ x, (Measure.infinitePi fun _ : ℕ => ν).map (fun s i => f x i (s i))
      = Measure.infinitePi fun _ : ℕ => ν := by
    intro x
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν) (f := f x) (hf x)]
    exact congrArg (fun m : ℕ → Measure (Fin d × Bool) => Measure.infinitePi m)
      (funext fun i => hfν x i)
  refine ⟨Measurable.of_eval fun x => (hrow x).comp (measurable_pi_apply x), ?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : Site d => Measure.infinitePi fun _ : ℕ => ν)
    (f := fun x (s : ℕ → Fin d × Bool) i => f x i (s i)) hrow
  refine h.trans ?_
  exact congrArg (fun m : Site d → Measure (ℕ → Fin d × Bool) => Measure.infinitePi m)
    (funext fun x => hrowν x)

/-! ### Particles sent to a neighbour -/

/-- The particles sent in the direction `p`, as a sum over the first `k` jumps. -/
theorem sentTo_nbr (e : DirSt d) (y : Site d) (p : Fin d × Bool) {n k : ℕ} (h : n ≤ k) :
    (sentTo e y (nbr y p) n : ℝ)
      = ∑ i ∈ Finset.range k, if i < n ∧ e y i = p then (1 : ℝ) else 0 := by
  have hs : sentTo e y (nbr y p) n
      = ((Finset.range k).filter fun i => i < n ∧ e y i = p).card := by
    unfold sentTo
    refine congrArg Finset.card (Finset.ext fun i => ?_)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.trans_le h, h1, Trap.nbr_inj y h2⟩,
      fun ⟨_, h1, h2⟩ => ⟨h1, by rw [h2]⟩⟩
  rw [hs, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- Every jump goes in one of the directions. -/
theorem sum_sentTo (e : DirSt d) (y : Site d) (n : ℕ) :
    ∑ p : Fin d × Bool, (sentTo e y (nbr y p) n : ℝ) = n := by
  rw [Finset.sum_congr rfl fun p _ => sentTo_nbr e y p (le_refl n), Finset.sum_comm]
  have h : ∀ i ∈ Finset.range n,
      ∑ p : Fin d × Bool, (if i < n ∧ e y i = p then (1 : ℝ) else 0) = 1 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    simp [hi']
  rw [Finset.sum_congr rfl h]
  simp

/-- The deliveries at `j` come from the neighbours of `j`. -/
theorem deliver_eq (V : Finset (Site d)) (e : DirSt d) {u : Site d → ℕ}
    (hu : ∀ y ∉ V, u y = 0) (j : Site d) :
    deliver V e u j = ∑ q : Fin d × Bool, sentTo e (nbr j q) j (u (nbr j q)) := by
  have h0 : ∀ y ∉ Finset.univ.image (nbr j), sentTo e y j (u y) = 0 := by
    intro y hy
    unfold sentTo
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    refine hy (Finset.mem_image.2 ⟨((e y i).1, !(e y i).2), Finset.mem_univ _, ?_⟩)
    rw [← h]
    exact ArwPoint.nbr_back y (e y i)
  have h1 : ∀ y ∉ V, sentTo e y j (u y) = 0 := fun y hy => by simp [hu y hy, sentTo]
  have h2 : ∑ y ∈ Finset.univ.image (nbr j), sentTo e y j (u y)
      = ∑ q : Fin d × Bool, sentTo e (nbr j q) j (u (nbr j q)) :=
    Finset.sum_image fun a _ c _ h => Trap.nbr_inj j h
  have h3 : ∑ y ∈ V, sentTo e y j (u y)
      = ∑ y ∈ V ∪ Finset.univ.image (nbr j), sentTo e y j (u y) :=
    Finset.sum_subset Finset.subset_union_left fun y _ hy => h1 y hy
  have h4 : ∑ y ∈ Finset.univ.image (nbr j), sentTo e y j (u y)
      = ∑ y ∈ V ∪ Finset.univ.image (nbr j), sentTo e y j (u y) :=
    Finset.sum_subset Finset.subset_union_right fun y _ hy => h0 y hy
  exact h3.trans (h4.symm.trans h2)

end HeightStacks.Shape
