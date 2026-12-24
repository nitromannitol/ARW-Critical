/-
Source `1 + δ_i` in two stages. After the source `1`, further arrivals are those of forward
toppling of the pattern with one more particle at `i`, with the instructions not yet used.
-/
import Thermodynamic.Sandpile.Chain
import ArwStacks.LeastExists
import ArwStacks.LeastMonotone
import ArwStacks.LeastSolves
import ArwStacks.ShiftBijection
import ArwStacks.CountCocycle
import ArwStacks.BitLawsStationary
import ArwStacks.BNet

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology ENNReal Classical

namespace ArwThermodynamic.Sandpile

variable {d : ℕ} [NeZero d] {V : Finset (Site d)}

/-- The instructions not used by the source `1`. -/
noncomputable def unused (ω : Env (fun _ : V => Fin d × Bool)) : V → ℕ → Fin d × Bool :=
  fun i n => ω.1 i ((gridNet d V).ysol ω 1 i + (n + 1))

/-- The bits of a sandpile alternate. -/
lemma ae_alternate :
    ∀ᵐ ω ∂(gridNet d V).law parityBits, ∀ i k, ω.2 i k = xor (ω.2 i 0) (decide (Odd k)) := by
  have hm : MeasurableSet {b : Bits V | ∀ i k, b i k = xor (b i 0) (decide (Odd k))} := by
    have : {b : Bits V | ∀ i k, b i k = xor (b i 0) (decide (Odd k))}
        = ⋂ i, ⋂ k : ℤ, (fun b : Bits V => (b i k, b i 0)) ⁻¹'
          {p | p.1 = xor p.2 (decide (Odd k))} := by
      ext b
      simp
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_
    exact (((measurable_pi_apply k).comp (measurable_pi_apply i)).prodMk
      ((measurable_pi_apply 0).comp (measurable_pi_apply i))) (Set.toFinite _).measurableSet
  have hb : ∀ᵐ b ∂(parityBits (V := V)), ∀ i k, b i k = xor (b i 0) (decide (Odd k)) := by
    unfold parityBits
    have hf : Measurable fun (h : V → Bool) i (k : ℤ) => xor (h i) (decide (Odd k)) :=
      Measurable.of_eval fun i => Measurable.of_eval fun k =>
        (measurable_of_finite fun c => xor c (decide (Odd k))).comp (measurable_pi_apply i)
    rw [ae_map_iff hf.aemeasurable hm]
    refine Filter.Eventually.of_forall fun h i k => ?_
    simp
  have : IsProbabilityMeasure (parityBits (V := V)) := (BitLawsStationary_holds V).2.prob
  have : IsProbabilityMeasure (gridNet d V).dirLaw := by unfold Net.dirLaw; infer_instance
  exact Measure.quasiMeasurePreserving_snd.ae hb

omit [NeZero d] in
private lemma count_eq_sum (w : ℤ → Fin d × Bool) (S : Set (Fin d × Bool)) (n : ℕ) :
    count w S (n : ℤ) = ∑ k ∈ Finset.range n, if w ((k : ℤ) + 1) ∈ S then (1 : ℤ) else 0 := by
  induction n with
  | zero => simp [ArwStacks.count]
  | succ n ih =>
    rw [Nat.cast_succ, Compare.count_succ, ih, Finset.sum_range_succ]

private lemma arr_eq_arrN (e : V → ℤ → Fin d × Bool) (c : V → ℕ) (j : V) :
    (gridNet d V).arr e (fun i => (c i : ℤ)) j
      = (arrN (fun i n => e i ((n : ℤ) + 1)) c j : ℤ) := by
  unfold Net.arr arrN
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [count_eq_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have key : (gridNet d V).head i (e i ((n : ℤ) + 1)) = some j
      ↔ (j : Site d) = nbr (i : Site d) (e i ((n : ℤ) + 1)) := by
    simp only [gridNet]
    by_cases h : nbr (i : Site d) (e i ((n : ℤ) + 1)) ∈ V
    · rw [dite_eq_left h, Option.some_inj, Subtype.ext_iff, eq_comm]
    · rw [dite_eq_right h]
      exact iff_of_false (Option.some_ne_none j).symm fun hj => h (hj ▸ j.2)
  by_cases h : (j : Site d) = nbr (i : Site d) (e i ((n : ℤ) + 1))
  · rw [ite_eq_left h]
    exact ite_eq_left (key.2 h)
  · rw [ite_eq_right h]
    exact ite_eq_right fun h' => h (key.1 h')

omit [NeZero d] in
private lemma bit_mod_two (b : Bits V) (hb : ∀ i k, b i k = xor (b i 0) (decide (Odd k)))
    (z : V → ℤ) (j : V) :
    bit b z j % 2 = (bit b 0 j + z j) % 2 ∧ (bit b z j = 0 ∨ bit b z j = 1) := by
  unfold bit
  rw [hb j (z j), Pi.zero_apply]
  refine ⟨?_, by split_ifs <;> simp⟩
  rcases Int.even_or_odd (z j) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : ¬Odd (z j) := Int.not_odd_iff_even.2 ⟨r, hr⟩
    cases b j 0 <;> simp [this] <;> omega
  · have : Odd (z j) := ⟨r, hr⟩
    cases b j 0 <;> simp [this] <;> omega

omit [NeZero d] in
/-- Further arrivals `w` on a state with the pattern of `z` make `c` departures and leave `t`,
where `t + c = w + bit`. -/
private lemma dep_add (b : Bits V) (hb : ∀ i k, b i k = xor (b i 0) (decide (Odd k)))
    (z w : V → ℤ) (c t : V → ℕ) (ht : ∀ j, t j ≤ 1) (hc : ∀ j, Even (c j))
    (h : ∀ j, (t j : ℤ) + c j = w j + bit b z j) :
    dep b (z + w) = dep b z + (fun j => (c j : ℤ)) ∧ ∀ j, bit b (z + w) j = t j := by
  have key : ∀ j, bit b (z + w) j = t j := by
    intro j
    have h1 := bit_mod_two b hb z j
    have h2 := bit_mod_two b hb (z + w) j
    have h3 := h j
    have h4 := ht j
    obtain ⟨r, hr⟩ := hc j
    rw [Pi.add_apply] at h2
    omega
  refine ⟨funext fun j => ?_, key⟩
  have h1 := h j
  have h2 := key j
  simp only [dep, Pi.sub_apply, Pi.add_apply] at *
  omega

lemma conf_eta (ω : Env (fun _ : V => Fin d × Bool)) (t : V → ℤ) (j : V) :
    (conf ((gridNet d V).eta ω t) j : ℤ) = bit ω.2 ((gridNet d V).zsol ω t) j := by
  unfold conf bit Net.eta
  split_ifs <;> simp

private lemma isLeast_zsol {ω : Env (fun _ : V => Fin d × Bool)} {t : V → ℤ}
    (h : ∃ z, IsLeast {z | (gridNet d V).Super ω t z} z) :
    IsLeast {z | (gridNet d V).Super ω t z} ((gridNet d V).zsol ω t) := by
  unfold Net.zsol ArwStacks.least
  rw [dite_eq_left h]
  exact h.choose_spec

/-- After the source `1`, forward toppling of the pattern with one more particle at `i` reaches
the pattern of the source `1 + δ_i`. -/
lemma ae_forward : ∀ᵐ ω ∂(gridNet d V).law parityBits, ∀ i : V,
    ∃ k, fwd k (conf ((gridNet d V).eta ω 1) + Pi.single i 1) (unused ω)
      = conf ((gridNet d V).eta ω (1 + Pi.single i 1)) := by
  filter_upwards [ae_alternate (d := d) (V := V),
    LeastExists_holds (gridNet d V) parityBits (BitLawsStationary_holds V).2
      (GridTransient_holds d V)] with ω hb hex i
  set net := gridNet d V with hnet
  set t2 : V → ℤ := 1 + Pi.single i 1 with ht2
  have hz := isLeast_zsol (hex 1).1
  have hz2 := isLeast_zsol (hex t2).1
  rw [← hnet] at hz hz2
  set z := net.zsol ω 1 with hzdef
  set z2 := net.zsol ω t2 with hz2def
  set u := unused ω with hu
  set η := conf (net.eta ω 1) with hη
  set s := conf (net.eta ω t2) with hs
  have hηz : ∀ j, (η j : ℤ) = bit ω.2 z j := fun j => conf_eta ω 1 j
  have hsz : ∀ j, (s j : ℤ) = bit ω.2 z2 j := fun j => conf_eta ω t2 j
  have ht12 : (1 : V → ℤ) ≤ t2 := by
    refine le_add_of_nonneg_right fun j => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  have hmono := (LeastMonotone_holds net ω 1 t2 z z2 ht12).1 hz hz2
  have hsol := (LeastSolves_holds net ω 1 z).1 hz
  have hsol2 := (LeastSolves_holds net ω t2 z2).1 hz2
  set b : V → ℕ := fun j => (dep ω.2 z2 j - dep ω.2 z j).toNat with hbdef
  have hbz : ∀ j, (b j : ℤ) = dep ω.2 z2 j - dep ω.2 z j := fun j =>
    Int.toNat_of_nonneg (sub_nonneg.2 (hmono.2 j))
  have hdep : dep ω.2 z2 = dep ω.2 z + fun j => (b j : ℤ) := by
    funext j
    rw [Pi.add_apply, hbz]
    ring
  -- the arrivals of further departures go through the unused instructions
  have harr : ∀ (c : V → ℕ) (j : V), net.arr ω.1 (dep ω.2 z + fun l => (c l : ℤ)) j
      = net.arr ω.1 (dep ω.2 z) j + (arrN u c j : ℤ) := by
    intro c j
    rw [ArwStacks.Bij.arr_add net CountCocycle_holds, Pi.add_apply, hnet, arr_eq_arrN]
    rfl
  set δ : V → ℕ := Pi.single i 1 with hδ
  have ht2j : ∀ j, t2 j = 1 + (δ j : ℤ) := by
    intro j
    rw [ht2, hδ, Pi.add_apply, Pi.one_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have hw : ∀ j, z2 j - z j = δ j + arrN u b j := by
    intro j
    have h1 := hsol j
    have h2 := hsol2 j
    rw [hdep, harr, ht2j] at h2
    rw [Pi.one_apply] at h1
    omega
  have hbe : ∀ j, Even (b j) := by
    intro j
    have h1 := bit_mod_two ω.2 hb z j
    have h2 := bit_mod_two ω.2 hb z2 j
    have h3 := hbz j
    simp only [dep, Pi.sub_apply] at h3
    exact Nat.even_iff.2 (by omega)
  have hfin : ∀ j, s j + b j = (η + δ) j + arrN u b j := by
    intro j
    have h1 := hbz j
    have h2 := hw j
    have h3 := hηz j
    have h4 := hsz j
    simp only [dep, Pi.sub_apply] at h1
    rw [Pi.add_apply]
    omega
  obtain ⟨k, c, hcb, hce, hstate, hstab⟩ :=
    fwd_stops s (fun j => conf_le_one _ j) (η + δ) u b hbe hfin
  refine ⟨k, ?_⟩
  set t := fwd k (η + δ) u with ht
  set w' : V → ℤ := fun j => δ j + arrN u c j with hw'
  have hadd := dep_add ω.2 hb z w' c t hstab hce fun j => by
    have h1 := hstate j
    have h2 := hηz j
    rw [Pi.add_apply] at h1
    simp only [hw']
    omega
  have hsuper : net.Super ω t2 (z + w') := by
    intro j
    have h1 := hsol j
    rw [Pi.one_apply] at h1
    rw [hadd.1, harr, ht2j, Pi.add_apply]
    simp only [hw']
    omega
  have hle : z2 ≤ z + w' := hz2.2 hsuper
  have heq : z2 = z + w' := by
    funext j
    have h1 := hle j
    have h2 := hw j
    have h3 : arrN u c j ≤ arrN u b j := arrN_mono u hcb j
    rw [Pi.add_apply] at h1 ⊢
    simp only [hw'] at h1 ⊢
    omega
  funext j
  have h1 := hadd.2 j
  rw [← heq, ← hsz j] at h1
  exact_mod_cast h1.symm

end ArwThermodynamic.Sandpile
