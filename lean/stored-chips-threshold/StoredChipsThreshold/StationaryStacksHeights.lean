import ArwStacks.ZeroBitTest
import StoredChips.StackReadingLeastAction
import StoredChips.LeastSolutions
import StoredChipsThreshold.StationaryHeightsLaw
import StoredChipsThreshold.RestrictionAndTranslation

/-!
`StationaryStacksHeights`. Given that the directions at the index zero have no cycle, the positive
directions are fresh, the heights at the index `B` are independent with the invariant law, and the
later ones are chains of the rule. For the source `B` the least solution is at least `B`, and what
it adds to `B` are the arrivals in the run from `B` particles at every site of which the heights at
the index `B` are kept.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold.Sampler

variable {R : Rule} {d : ℕ} {V : Finset (Site d)}

/-! ### The least solution for the source `B` is at least `B` -/

theorem le_least [NeZero d] {ω : Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool} {z : V → ℤ}
    (hF : ω ∈ (gridNet d V).Fev)
    (hz : IsLeast {z | (gridNet d V).Super ω (fun _ => (R.B : ℤ)) z} z) (i : V) :
    (R.B : ℤ) ≤ z i := by
  have harr0 : ∀ j, (gridNet d V).arr ω.1 0 j = 0 := fun j => by
    simp [ArwStacks.Net.arr, ArwStacks.count]
  have h0 : IsLeast {q | (gridNet d V).Super0 ω.1 0 q} 0 :=
    (ArwStacks.ZeroBitTest_holds (gridNet d V) ω.1 0 0 fun j => by simp [harr0]).2 hF
  have hq : (fun j => min (z j - R.B) 0) ∈ {q | (gridNet d V).Super0 ω.1 0 q} := by
    intro j
    have h1 : (gridNet d V).arr ω.1 (fun j => min (z j - R.B) 0) j
        ≤ (gridNet d V).arr ω.1 (dep ω.2 z) j := by
      refine ArwStacks.Least.arr_mono (gridNet d V) ω.1 (fun i => ?_) j
      have h := (ω.2 i (z i)).is_le
      change min (z i - (R.B : ℤ)) 0 ≤ z i - ((ω.2 i (z i) : ℕ) : ℤ)
      omega
    have h2 : (gridNet d V).arr ω.1 (fun j => min (z j - R.B) 0) j
        ≤ (gridNet d V).arr ω.1 0 j :=
      ArwStacks.Least.arr_mono (gridNet d V) ω.1 (fun i => min_le_right _ _) j
    have h3 : (R.B : ℤ) + (gridNet d V).arr ω.1 (dep ω.2 z) j = z j :=
      (LeastSolves_holds (gridNet d V) ω _ z).1 hz j
    rw [harr0] at h2
    change (0 : ℤ) + (gridNet d V).arr ω.1 (fun j => min (z j - R.B) 0) j ≤ min (z j - R.B) 0
    omega
  have h : (0 : ℤ) ≤ min (z i - R.B) 0 := h0.2 hq i
  omega

/-! ### The run from `B` particles at every site -/

theorem extend_coe {α : Type} (f : V → α) (a : α) (i : V) : extend f a i = f i := by
  unfold extend
  rw [dite_eq_left i.2]

/-- If the heights rise by at most `1`, the required jumps are the arrivals and the initial height
less the present one. -/
theorem needed_add {B : ℕ} (s : ℕ → Fin (B + 1)) (hs : ∀ n, (s (n + 1) : ℕ) ≤ s n + 1) (n : ℕ) :
    needed s n + (s n : ℕ) = n + (s 0 : ℕ) := by
  induction n with
  | zero => simp [needed]
  | succ n ih =>
    have h : needed s (n + 1) = needed s n + ((s n : ℕ) + 1 - (s (n + 1) : ℕ)) :=
      Finset.sum_range_succ _ n
    have := hs n
    omega

/-- The deliveries of `v` jumps and then `u` jumps on the directions that follow. -/
theorem deliver_add (e : DirSt d) (v u : Site d → ℕ) (x : Site d) :
    deliver V e (fun y => v y + u y) x = deliver V e v x + deliver V (after e v) u x := by
  unfold deliver
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : ∀ (f : DirSt d) (n : ℕ),
      sentTo f y x n = ∑ k ∈ Finset.range n, if nbr y (f y k) = x then 1 else 0 :=
    fun f n => Finset.card_filter _ _
  rw [h, h, h]
  exact Finset.sum_range_add _ _ _

theorem arrN_eq_deliver {f : V → ℕ → Fin d × Bool} {e : DirSt d} (he : ∀ (i : V) n, e i n = f i n)
    (u : Site d → ℕ) (j : V) : arrN f (fun i => u i) j = deliver V e u j := by
  unfold arrN deliver sentTo
  rw [← Finset.sum_coe_sort V]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he]
  congr

variable [NeZero d] {ω : Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool} {e : DirSt d}
  {b : HtSt R d}

/-- After `B + c` arrivals the jumps are those of the excess and those required by `c`. -/
theorem arr_dep (he : ∀ (i : V) (n : ℕ), e i n = ω.1 i ((n : ℤ) + 1))
    (hb : ∀ (i : V) (n : ℕ), b i n = ω.2 i ((R.B : ℤ) + n)) (c : Site d → ℕ) (j : V) :
    (gridNet d V).arr ω.1 (dep ω.2 fun i => (R.B : ℤ) + c i) j
      = ((deliver V e (excess V b) j
          + deliver V (after e (excess V b)) (fun x => needed (b x) (c x)) j : ℕ) : ℤ) := by
  have h1 : (dep ω.2 fun i => (R.B : ℤ) + c i)
      = fun i : V => ((excess V b i + needed (b i) (c i) : ℕ) : ℤ) := by
    funext i
    have hrise : ∀ n, (b i (n + 1) : ℕ) ≤ b i n + 1 := by
      intro n
      have h := (ω.2 i).rise ((R.B : ℤ) + n)
      rw [hb, hb, Nat.cast_add_one, ← add_assoc]
      exact h
    have h := needed_add (b i) hrise (c i)
    have h0 := (b i 0).is_le
    have h2 : dep ω.2 (fun i => (R.B : ℤ) + c i) i = (R.B : ℤ) + c i - ((b i (c i) : ℕ) : ℤ) := by
      rw [hb]
      rfl
    have h3 : excess V b i = R.B - (b i 0 : ℕ) := ite_eq_left i.2
    rw [h2, h3]
    omega
  rw [h1, arr_eq_arrN, ← deliver_add]
  exact congrArg Nat.cast (arrN_eq_deliver he (fun x => excess V b x + needed (b x) (c x)) j)

/-- If the least solution for the source `B` is at least `B`, its heights are those at the end of
the run from `B` particles at every site. -/
theorem eta_eq_restart {z : V → ℤ}
    (hz : IsLeast {z | (gridNet d V).Super ω (fun _ => (R.B : ℤ)) z} z)
    (hB : ∀ i, (R.B : ℤ) ≤ z i) (he : ∀ (i : V) (n : ℕ), e i n = ω.1 i ((n : ℤ) + 1))
    (hb : ∀ (i : V) (n : ℕ), b i n = ω.2 i ((R.B : ℤ) + n)) (i : V) :
    ω.2 i (z i) = restartHeights V (e, b) i := by
  have key := arr_dep he hb
  set t := deliver V e (excess V b) with ht
  set e' := after e (excess V b) with he'
  -- the arrivals beyond `B` and the jumps `r` that they require
  obtain ⟨c, hc⟩ : ∃ c : Site d → ℕ, ∀ i : V, z i = (R.B : ℤ) + c i :=
    ⟨extend (fun i => (z i - R.B).toNat) 0, fun i => by
      have := hB i
      rw [extend_coe]
      omega⟩
  obtain rfl : z = fun i : V => (R.B : ℤ) + c i := funext hc
  obtain ⟨r, hr⟩ : ∃ r : Site d → ℕ, r = fun x => needed (b x) (c x) := ⟨_, rfl⟩
  have hsol : ∀ j : V, c j = t j + deliver V e' r j := by
    intro j
    have h : (R.B : ℤ) + (gridNet d V).arr ω.1 (dep ω.2 fun i => (R.B : ℤ) + c i) j
        = (R.B : ℤ) + c j := (LeastSolves_holds (gridNet d V) ω _ _).1 hz j
    rw [key, ← hr] at h
    omega
  -- the run makes at most `r` jumps
  have hle : jumps V t e' b ≤ fun y => (r y : ℕ∞) := jumps_le V t e' b fun x => by
    by_cases hx : x ∈ V
    · refine (required_natCast r hx).le.trans (Nat.cast_le.2 (le_of_eq ?_))
      have h : c x = t x + deliver V e' r x := hsol ⟨x, hx⟩
      rw [← h, hr]
    · unfold required
      rw [ite_eq_right hx]
      exact zero_le
  obtain ⟨u, hu⟩ : ∃ u, u = madeJumps V t (e', b) := ⟨_, rfl⟩
  have hu' : ∀ y, (u y : ℕ∞) = jumps V t e' b y := fun y => by
    rw [hu]
    exact ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hle y))
  have hur : ∀ y, u y ≤ r y := fun y =>
    Nat.cast_le.1 (show (u y : ℕ∞) ≤ (r y : ℕ∞) from (hu' y).le.trans (hle y))
  -- its arrivals `c'` give a supersolution
  obtain ⟨c', hc'⟩ : ∃ c' : Site d → ℕ, ∀ x, c' x = t x + deliver V e' u x := ⟨_, fun _ => rfl⟩
  have hdel : ∀ j, deliver V e' (fun x => needed (b x) (c' x)) j = deliver V e' u j := fun j =>
    Finset.sum_congr rfl fun y hy => by
      change sentTo e' y j (needed (b y) (c' y)) = sentTo e' y j (u y)
      rw [hc' y, needed_of_jumps hu' hy]
  have hs : (gridNet d V).Super ω (fun _ => (R.B : ℤ)) fun i => (R.B : ℤ) + c' i := by
    intro j
    change (R.B : ℤ) + (gridNet d V).arr ω.1 (dep ω.2 fun i => (R.B : ℤ) + c' i) j ≤ R.B + c' j
    rw [key, hdel, ← hc']
  have h1 : (R.B : ℤ) + c i ≤ (R.B : ℤ) + c' i := hz.2 hs i
  have h2 : c' i ≤ c i := by
    rw [hc', hsol i]
    exact Nat.add_le_add_left (deliver_mono hur i) _
  have h3 : arrived V t (e', b) i = c i := by
    have h4 : arrived V t (e', b) i = t i + deliver V e' (madeJumps V t (e', b)) i :=
      ite_eq_left i.2
    rw [h4, ← hu, ← hc']
    omega
  change ω.2 i ((R.B : ℤ) + c i) = b i (arrived V t (e', b) i)
  rw [h3, hb]

end HeightStacks.Threshold.Sampler

namespace HeightStacks.Threshold

open Sampler

theorem stationaryStacksHeights_holds : StationaryStacksHeights := by
  intro R mu hmu d _ V
  have hst : Stationary (nuK R V) := P3a1_holds.2 (Fin (R.B + 1)) (siteLaw R) (P3a1_holds.1 R).2 V
  refine ⟨fun x D H hD hH => ?_, ?_⟩
  · have hset : {ω : Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool |
          (∀ i, laterHeights ω i 0 = x i) ∧ posDirs ω ∈ D ∧ laterHeights ω ∈ H}
        = {ω | posDirs ω ∈ D ∧ ω.2 ∈ {b : Bits (Fin (R.B + 1)) V |
            (∀ i, b i ((R.B : ℤ) + (0 : ℕ)) = x i) ∧
              (fun i (n : ℕ) => b i ((R.B : ℤ) + n)) ∈ H}} :=
      Set.ext fun ω => and_left_comm
    rw [hset, lawF_inter R V hD (measurableSet_heights R V _ _ x hH), heights_law hmu V x hH,
      mul_left_comm]
  · have hF := (AllMeasurable_holds (Ht := Fin (R.B + 1)) (gridNet d V)).1
    have hac : (gridNet d V).lawF (nuK R V) ≪ (gridNet d V).law (nuK R V) :=
      cond_absolutelyContinuous
    have hex := hac.ae_le
      (LeastExists_holds (gridNet d V) (nuK R V) hst (ArwStacks.GridTransient_holds d V))
    have hin : ∀ᵐ ω ∂(gridNet d V).lawF (nuK R V), ω ∈ (gridNet d V).Fev := ae_cond_mem hF
    filter_upwards [hex, hin] with ω h1 h2 i
    have h := (h1 fun _ => (R.B : ℤ)).1
    have hz : IsLeast {z | (gridNet d V).Super ω (fun _ => (R.B : ℤ)) z}
        ((gridNet d V).zsol ω fun _ => (R.B : ℤ)) := by
      unfold Net.zsol ArwStacks.least
      rw [dite_eq_left h]
      exact h.choose_spec
    exact eta_eq_restart hz (le_least h2 hz) (fun i n => by rw [extend_coe]; rfl)
      (fun i n => by rw [extend_coe]; rfl) i

end HeightStacks.Threshold
