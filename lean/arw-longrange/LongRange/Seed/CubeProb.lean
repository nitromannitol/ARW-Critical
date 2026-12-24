/-
The nested cubes (lines 169-175): translation invariance, independence of disjoint cubes, a bound
for disjoint unions, and the two halves given by fair coins.
-/
import LongRange.Seed.CubeTools

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Cube

variable {d : ℕ}

/-! ## Translation -/

lemma measurePreserving_reindex {ι X : Type*} [Nonempty ι] [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (e : ι → ι) (he : Function.Injective e) :
    MeasurePreserving (fun f : ι → X => fun i => f (e i))
      (Measure.infinitePi fun _ => ν) (Measure.infinitePi fun _ => ν) := by
  classical
  have hm : Measurable fun f : ι → X => fun i => f (e i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have hpre : (fun f : ι → X => fun i => f (e i)) ⁻¹' Set.pi s t
      = Set.pi (s.image e) (fun j => t (Function.invFun e j)) := by
    ext f
    simp [Set.mem_pi, Function.leftInverse_invFun he _]
  rw [hpre, Measure.infinitePi_pi _ (fun j _ => ht _), Finset.prod_image he.injOn]
  simp [Function.leftInverse_invFun he _]

def shift (z : Site d) (x : Om d) : Om d :=
  ((fun v => x.1.1 (v + z), fun v => x.1.2 (v + z)), fun l v => x.2 l (v + z))

section Law

variable {α a : ℝ} [IsProbabilityMeasure (coin a)] [IsProbabilityMeasure (stepLaw d α)]
  [IsProbabilityMeasure (coin (1 / 2))]

lemma measurePreserving_shift (z : Site d) :
    MeasurePreserving (shift z) (law d α a) (law d α a) := by
  have he : Function.Injective fun v : Site d => v + z := add_left_injective z
  have h1 := measurePreserving_reindex (coin a) _ he
  have h2 := measurePreserving_reindex (Measure.infinitePi fun _ : ℕ => stepLaw d α) _ he
  have h3 : MeasurePreserving (fun (b : ℕ → Site d → Bool) (l : ℕ) (v : Site d) => b l (v + z))
      (coinsLaw d) (coinsLaw d) := by
    have h := fun _ : ℕ => measurePreserving_reindex (coin (1 / 2)) _ he
    refine ⟨measurable_pi_iff.2 fun l => (h l).measurable.comp (measurable_pi_apply l), ?_⟩
    unfold coinsLaw
    rw [Measure.infinitePi_map_pi _ fun l => (h l).measurable]
    exact congrArg _ (funext fun l => (h l).map_eq)
  exact (h1.prod h2).prod h3

end Law

/-- The translate of the two sets by `-z`. -/
def move (z : Site d) (o : Data2 d) : Data2 d :=
  o.map (Prod.map (Finset.map (Equiv.subRight z).toEmbedding)
    (Finset.map (Equiv.subRight z).toEmbedding))

lemma cube_move (w z : Site d) (s : ℕ) :
    cube w s = (cube (w + z) s).map (Equiv.subRight z).toEmbedding := by
  ext v
  rw [Finset.mem_map_equiv, show (Equiv.subRight z).symm v = v + z from rfl]
  simp only [mem_cube, Pi.add_apply]
  exact forall_congr' fun i => by omega

lemma corner_add (m n : ℕ) (w z : Site d) (κ : Fin d → Fin 8) :
    corner m n w κ + z = corner m n (w + z) κ := by
  simp only [corner]
  abel

lemma cubeData_shift (m T : ℕ) (A : ℝ) (z : Site d) (x : Om d) (n : ℕ) : ∀ w : Site d,
    cubeData m T A (shift z x).1 (shift z x).2 n w
      = move z (cubeData m T A x.1 x.2 n (w + z)) := by
  classical
  have hv : ∀ u : Site d, (Equiv.subRight z).toEmbedding u + z = u := fun u =>
    sub_add_cancel u z
  have hf : ∀ (p q : Site d → Prop) [DecidablePred p] [DecidablePred q] (W : Finset (Site d)),
      (∀ u, q ((Equiv.subRight z).toEmbedding u) ↔ p u) →
      (W.map (Equiv.subRight z).toEmbedding).filter q
        = (W.filter p).map (Equiv.subRight z).toEmbedding := by
    intro p q _ _ W h
    rw [Finset.filter_map]
    exact congrArg _ (Finset.filter_congr fun u _ => h u)
  have hstep : ∀ (u w : Site d) (j : ℕ),
      (Equiv.subRight z).toEmbedding u + (shift z x).1.2 ((Equiv.subRight z).toEmbedding u) j
          = (Equiv.subRight z).toEmbedding w
        ↔ u + x.1.2 u j = w := by
    intro u w j
    change (u - z) + x.1.2 (u - z + z) j = w - z ↔ _
    rw [sub_add_cancel, sub_add_eq_add_sub, sub_left_inj]
  induction n with
  | zero =>
    intro w
    have hO : (cube w m).filter (fun v => (shift z x).1.1 v = true)
        = ((cube (w + z) m).filter fun v => x.1.1 v = true).map
          (Equiv.subRight z).toEmbedding := by
      rw [cube_move w z]
      exact hf _ _ _ fun u => by
        change x.1.1 ((Equiv.subRight z).toEmbedding u + z) = true ↔ _
        rw [hv]
    simp only [cubeData, hO, move]
    rw [apply_ite (Option.map _)]
    refine if_congr (and_congr (by rw [Finset.card_map]) ?_) rfl rfl
    simp only [Finset.forall_mem_map, ne_eq, EmbeddingLike.apply_eq_iff_eq, hstep]
  | succ n ih =>
    intro w
    set child := fun κ => cubeData m T A x.1 x.2 n (corner m n (w + z) κ) with hchild
    have hc : ∀ κ, cubeData m T A (shift z x).1 (shift z x).2 n (corner m n w κ)
        = move z (child κ) := fun κ => by rw [ih, corner_add]
    have hc' : ∀ κ, cubeData m T A x.1 x.2 n (corner m n (w + z) κ) = child κ := fun _ => rfl
    have hgood : good (fun κ => move z (child κ)) = good child :=
      Finset.filter_congr fun κ _ => by simp [move]
    have hsel : ∀ κ, selOf (move z (child κ))
        = (selOf (child κ)).map (Equiv.subRight z).toEmbedding := fun κ => by
      cases h : child κ <;> simp [selOf, move]
    have hav : ∀ κ, avOf (move z (child κ))
        = (avOf (child κ)).map (Equiv.subRight z).toEmbedding := fun κ => by
      cases h : child κ <;> simp [avOf, move]
    have hhalf : ∀ W c, half ((shift z x).2 n) (W.map (Equiv.subRight z).toEmbedding) c
        = (half (x.2 n) W c).map (Equiv.subRight z).toEmbedding := fun W c =>
      hf _ _ _ fun u => by
        change x.2 n ((Equiv.subRight z).toEmbedding u + z) = c ↔ _
        rw [hv]
    have hedge : ∀ F S : Finset (Site d), Edge T (shift z x).1
        (F.map (Equiv.subRight z).toEmbedding) (S.map (Equiv.subRight z).toEmbedding)
          ↔ Edge T x.1 F S := by
      intro F S
      simp only [Edge, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, j, h1, h2, s, hs, e⟩
        exact ⟨u, hu, j, h1, h2, (hstep u s j).1 e.symm ▸ hs⟩
      · rintro ⟨u, hu, j, h1, h2, hs⟩
        exact ⟨_, ⟨u, hu, rfl⟩, j, h1, h2, _, hs, ((hstep u _ j).2 rfl).symm⟩
    rw [cubeData_succ, cubeData_succ]
    simp only [hc, hc', move]
    rw [apply_ite (Option.map _)]
    refine if_congr ?_ ?_ rfl
    · change Cond T (shift z x).1 ((shift z x).2 n) (fun κ => move z (child κ)) ↔ _
      simp only [Cond, hgood, hsel, hav, hhalf, hedge, Finset.card_map]
    · change some ((good fun κ => move z (child κ)).biUnion fun κ => selOf (move z (child κ)),
          (good fun κ => move z (child κ)).biUnion fun κ =>
            half ((shift z x).2 n) (avOf (move z (child κ))) false) = _
      simp only [hgood, hsel, hav, hhalf, Option.map_some, Prod.map_apply]
      simp only [Finset.map_eq_image, Finset.biUnion_image]

end Cube
end StageB
end ArwLongrange
