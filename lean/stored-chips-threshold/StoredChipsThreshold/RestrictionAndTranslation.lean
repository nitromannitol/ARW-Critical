import ArwStacks.GridTranslate
import StoredChipsThreshold.LegalListSupremum

/-!
`RestrictionAndTranslation`: restriction and translation of the jump counts. The jumps of a finite
stabilization in `V` are, on a subset `A`, those of the stabilization in `A` whose input also has
what the jumps in `V \ A` deliver; and the jump counts and the law of the directions and heights are
carried along by translations.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

/-! ### Restriction to a subset -/

/-- Finite jump counts are the numbers of jumps that they require. -/
theorem needed_of_jumps {d B : ℕ} {V : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} {u : Site d → ℕ} (hu : ∀ y, (u y : ℕ∞) = jumps V t e b y)
    {x : Site d} (hx : x ∈ V) : needed (b x) (t x + deliver V e u x) = u x := by
  have hf : jumps V t e b = fun y => (u y : ℕ∞) := funext fun y => (hu y).symm
  have h := congrFun (required_jumps V t e b) x
  rw [hf, required_natCast u hx] at h
  exact Nat.cast_injective (R := ℕ∞) h

theorem jumps_restrict {d B : ℕ} {V A : Finset (Site d)} {t t' : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} (hA : A ⊆ V) {u : Site d → ℕ}
    (hu : ∀ y, (u y : ℕ∞) = jumps V t e b y) (ht' : ∀ y, t' y = t y + deliver (V \ A) e u y) :
    ∀ x ∈ A, jumps A t' e b x = jumps V t e b x := by
  have hsplit : ∀ (v : Site d → ℕ) (x : Site d),
      deliver (V \ A) e v x + deliver A e v x = deliver V e v x := fun v x => Finset.sum_sdiff hA
  have hle : jumps A t' e b ≤ fun y => (u y : ℕ∞) := jumps_le A t' e b fun x => by
    by_cases hx : x ∈ A
    · rw [required_natCast u hx]
      refine Nat.cast_le.2 (le_of_eq ?_)
      rw [ht', add_assoc, hsplit]
      exact needed_of_jumps hu (hA hx)
    · unfold required
      rw [ite_eq_right hx]
      exact zero_le
  obtain ⟨w, hw⟩ : ∃ w : Site d → ℕ, ∀ y, (w y : ℕ∞) = jumps A t' e b y :=
    ⟨fun y => (jumps A t' e b y).toNat, fun y =>
      ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hle y))⟩
  have hwu : ∀ y, w y ≤ u y := fun y => by
    have h := hle y
    rw [← hw y] at h
    exact Nat.cast_le.1 (show (w y : ℕ∞) ≤ (u y : ℕ∞) from h)
  obtain ⟨v, hvA, hvD⟩ : ∃ v : Site d → ℕ, (∀ y ∈ A, v y = w y) ∧ ∀ y ∉ A, v y = u y :=
    ⟨fun y => if y ∈ A then w y else u y, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
  have hvu : ∀ y, v y ≤ u y := fun y => by
    by_cases hy : y ∈ A
    · exact (hvA y hy).trans_le (hwu y)
    · exact (hvD y hy).le
  have hdA : ∀ x, deliver A e v x = deliver A e w x := fun x =>
    Finset.sum_congr rfl fun y hy => by rw [hvA y hy]
  have hdD : ∀ x, deliver (V \ A) e v x = deliver (V \ A) e u x := fun x =>
    Finset.sum_congr rfl fun y hy => by rw [hvD y (Finset.mem_sdiff.1 hy).2]
  have hge : jumps V t e b ≤ fun y => (v y : ℕ∞) := jumps_le V t e b fun x => by
    by_cases hx : x ∈ V
    · rw [required_natCast v hx]
      refine Nat.cast_le.2 ?_
      by_cases hxA : x ∈ A
      · have h : t x + deliver V e v x = t' x + deliver A e w x := by
          rw [← hsplit v x, hdA, hdD, ht', add_assoc]
        rw [h, hvA x hxA]
        exact (needed_of_jumps hw hxA).le
      · rw [hvD x hxA]
        exact (needed_mono _ (Nat.add_le_add_left (deliver_mono hvu x) _)).trans
          (needed_of_jumps hu hx).le
    · unfold required
      rw [ite_eq_right hx]
      exact zero_le
  intro x hx
  refine le_antisymm ((hle x).trans (hu x).le) ((hge x).trans ?_)
  exact ((congrArg (Nat.cast : ℕ → ℕ∞) (hvA x hx)).trans (hw x)).le

/-! ### Translation -/

theorem sentTo_shift {d : ℕ} (z : Site d) (e : DirSt d) (w y : Site d) :
    sentTo (fun v => e (v + z)) (w - z) y = sentTo e w (y + z) := by
  funext n
  unfold sentTo
  congr 1
  refine Finset.filter_congr fun k _ => ?_
  have h : nbr w (e w k) = nbr (w - z) (e w k) + z := by rw [← nbr_add, sub_add_cancel]
  change nbr (w - z) (e (w - z + z) k) = y ↔ _
  rw [sub_add_cancel, h]
  exact (add_left_inj z).symm

theorem required_shift {d B : ℕ} (z : Site d) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (u : Site d → ℕ∞) (y : Site d) :
    required (V.image fun w => w - z) (fun w => t (w + z)) (fun w => e (w + z))
      (fun w => b (w + z)) (fun w => u (w + z)) y = required V t e b u (y + z) := by
  unfold required
  by_cases hy : y + z ∈ V
  · have hy' : y ∈ V.image fun w => w - z :=
      Finset.mem_image.2 ⟨y + z, hy, add_sub_cancel_right y z⟩
    rw [ite_eq_left hy, ite_eq_left hy', Finset.sum_image fun a _ c _ h => sub_left_injective h]
    simp only [sentTo_shift, sub_add_cancel]
  · have hy' : y ∉ V.image fun w => w - z := fun h => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
      exact hy (by rwa [sub_add_cancel])
    rw [ite_eq_right hy, ite_eq_right hy']

theorem jumps_shift {d B : ℕ} (z : Site d) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (y : Site d) :
    jumps (V.image fun w => w - z) (fun w => t (w + z)) (fun w => e (w + z))
      (fun w => b (w + z)) y = jumps V t e b (y + z) := by
  refine le_antisymm ?_ ?_
  · exact jumps_le _ _ _ _ (u := fun y => jumps V t e b (y + z)) (fun y =>
      ((required_shift z V t e b (jumps V t e b) y).trans
        (congrFun (required_jumps V t e b) (y + z))).le) y
  · obtain ⟨w, hw⟩ : ∃ w, w = jumps (V.image fun w => w - z) (fun w => t (w + z))
      (fun w => e (w + z)) (fun w => b (w + z)) := ⟨_, rfl⟩
    have hfix := required_jumps (V.image fun w => w - z) (fun w => t (w + z))
      (fun w => e (w + z)) (fun w => b (w + z))
    rw [← hw] at hfix ⊢
    have h : jumps V t e b ≤ fun x => w (x - z) := jumps_le V t e b fun x => by
      have h1 := required_shift z V t e b (fun x => w (x - z)) (x - z)
      simp only [add_sub_cancel_right, sub_add_cancel] at h1
      exact (h1.symm.trans (congrFun hfix (x - z))).le
    have h2 := h (y + z)
    simpa only [add_sub_cancel_right] using h2

/-- A product over the sites is carried by a translation to the product of the moved factors. -/
theorem measurePreserving_shift {d : ℕ} {α : Type} [MeasurableSpace α] (P : Site d → Measure α)
    [∀ x, IsProbabilityMeasure (P x)] (z : Site d) :
    MeasurePreserving (fun (f : Site d → α) w => f (w + z)) (Measure.infinitePi P)
      (Measure.infinitePi fun w => P (w + z)) := by
  have hm : Measurable fun (f : Site d → α) (w : Site d) => f (w + z) :=
    Measurable.of_eval fun w => measurable_pi_apply (w + z)
  refine ⟨hm, Measure.eq_infinitePi _ fun s u hu => ?_⟩
  have hpre : (fun (f : Site d → α) (w : Site d) => f (w + z)) ⁻¹' Set.pi (s : Set (Site d)) u
      = Set.pi ((s.map (Equiv.addRight z).toEmbedding : Finset (Site d)) : Set (Site d))
        fun w => u (w - z) := by
    ext f
    constructor
    · intro h w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hw)
      have h1 : f (a + z) ∈ u a := h a ha
      change f (a + z) ∈ u (a + z - z)
      rwa [add_sub_cancel_right]
    · intro h a ha
      have h1 : f (a + z) ∈ u (a + z - z) :=
        h (a + z) (Finset.mem_coe.2 (Finset.mem_map.2 ⟨a, ha, rfl⟩))
      rwa [add_sub_cancel_right] at h1
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => hu i), hpre,
    Measure.infinitePi_pi _ (fun i _ => hu _), Finset.prod_map]
  refine Finset.prod_congr rfl fun a _ => ?_
  change P (a + z) (u (a + z - z)) = P (a + z) (u a)
  rw [add_sub_cancel_right]

/-- **`RestrictionAndTranslation`.** -/
theorem restrictionAndTranslation_holds : RestrictionAndTranslation := by
  intro R d _
  refine ⟨fun V A t e b hA hfin => ?_, fun z V t e b y => jumps_shift z V t e b y, fun z x0 => ?_⟩
  · exact jumps_restrict hA (u := madeJumps V t (e, b)) (fun y => ENat.natCast_toNat (hfin y))
      fun _ => rfl
  · have : ∀ x, IsProbabilityMeasure (chainLaw R (x0 x)) := fun x => by
      unfold chainLaw
      infer_instance
    unfold stackLaw dirLaw heightLaw
    exact (measurePreserving_shift (fun _ : Site d => Measure.infinitePi fun _ : ℕ =>
      (PMF.uniformOfFintype (Fin d × Bool)).toMeasure) z).prod
      (measurePreserving_shift (fun x => chainLaw R (x0 x)) z)

end HeightStacks.Threshold
