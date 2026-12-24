import PairedD1.Avalanche.AvalancheBasics
import ArwStacks.LeastSolves

/-!
Lines 1871-1876: the arrival probability of the avalanche of the line network,
on the environment conditioned on `Gev`, is the same probability on fresh direction lists.
The departures of the avalanche and the law of the present state with the unused directions are
those of `AvalancheBasics`.
-/

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwPaired

open Av AvBasics

namespace ArriveAux

variable {n : ℕ}

/-- The departures matter only at the sites `1, ..., n`, and so do the lists. -/
lemma inflow_eq {l l' : Lists} {u u' : ℤ → ℕ}
    (hl : ∀ y : ℤ, 1 ≤ y → y ≤ (n : ℤ) → l y = l' y)
    (hu : ∀ y : ℤ, 1 ≤ y → y ≤ (n : ℤ) → u y = u' y) (x : ℤ) :
    inflow n l u x = inflow n l' u' x := by
  unfold inflow rights lefts
  congr 1
  · split_ifs with h
    · rw [hl _ h.1 h.2, hu _ h.1 h.2]
    · rfl
  · split_ifs with h
    · rw [hl _ h.1 h.2, hu _ h.1 h.2]
    · rfl

lemma ext_restr (l : Lists) : ∀ y : ℤ, 1 ≤ y → y ≤ (n : ℤ) → ext (restr n l) y = l y := by
  intro y h1 h2
  funext k
  unfold ext restr
  rw [dite_eq_left ⟨h1, h2⟩]
  congr 1
  simp only
  omega

lemma Arr_restr (η : Fin n → Bool) (l : Lists) (x : ℤ) :
    Arr n η l x ↔ Arr n η (ext (restr n l)) x := by
  unfold Arr
  rw [av_ext, inflow_eq (n := n) (ext_restr l) (fun _ _ _ => rfl)]

/-- The arrival at a site, read from the least solution of the network. -/
lemma arrive_iff (ω : Env fun _ : Fin n => Bool)
    (hb : ∀ i k, ω.2 i k = xor (ω.2 i 0) (decide (Odd k)))
    (hex : ∃ z, IsLeast {z | src n 1 ≤ (ArwHyper.lineZ n).H ω z} z)
    (hG : ω ∈ (ArwHyper.lineZ n).Gev) (j : Fin n) :
    Arr n (now ω) (ext (future ω)) ((j.1 : ℤ) + 1)
      ↔ 1 ≤ (ArwHyper.lineZ n).zL ω (src n 1) j := by
  set t : Fin n → ℤ := src n 1 with ht
  set z := (ArwHyper.lineZ n).zL ω t with hz
  have hzl : IsLeast {z | t ≤ (ArwHyper.lineZ n).H ω z} z := by
    have e : z = hex.choose := by
      rw [hz]
      exact dite_eq_left hex
    rw [e]
    exact hex.choose_spec
  have hav : ∀ i : Fin n, (av n (now ω) (ext (future ω)) ((i.1 : ℤ) + 1) : ℤ) = dL ω.2 z i :=
    fun i => av_eq_dL ω hb hex hG i
  have h0 : ∀ i, 0 ≤ dL ω.2 z i := fun i => hav i ▸ Int.natCast_nonneg _
  have hin : inflow n (ext (future ω)) (av n (now ω) (ext (future ω))) ((j.1 : ℤ) + 1)
      = inflow n (ext (future ω)) (onZ (dL ω.2 z)) ((j.1 : ℤ) + 1) := by
    refine inflow_eq (n := n) (fun _ _ _ => rfl) (fun y h1 h2 => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, y = (i.1 : ℤ) + 1 :=
      ⟨⟨(y - 1).toNat, by omega⟩, by simp only; omega⟩
    rw [onZ_apply]
    have := hav i
    omega
  have harr := arr_eq ω.1 (future ω) (fun _ _ => rfl) _ h0 j
  have hH := (LeastSolves_holds (ArwHyper.lineZ n) ω t z).2.2 hzl
  have hj := congrFun hH j
  simp only [Net.H, Pi.sub_apply] at hj
  rw [harr] at hj
  have hsrc : ((if (j.1 : ℤ) + 1 = 1 then 1 else 0 : ℕ) : ℤ) = t j := by
    simp only [ht, src]
    by_cases h : j.1 = 0
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      rfl
  unfold Arr
  rw [hin]
  omega

/-! ### Measurability -/

variable {α : Type*} [MeasurableSpace α]

lemma meas_count {f : α → Fin n → ℕ → Bool} (hf : Measurable f) (y : ℤ) (b : Bool) (m : ℕ) :
    Measurable fun a => ((Finset.range m).filter fun k => ext (f a) y k = b).card := by
  have he : ∀ k, Measurable fun a => ext (f a) y k := by
    intro k
    unfold ext
    split
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply _).comp hf)
    · exact measurable_const
  simp only [Finset.card_filter]
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite (he k (measurableSet_singleton b)) measurable_const measurable_const

lemma meas_inflow {f : α → Fin n → ℕ → Bool} (hf : Measurable f) {u : α → ℤ → ℕ}
    (hu : ∀ y, Measurable fun a => u a y) (x : ℤ) :
    Measurable fun a => inflow n (ext (f a)) (u a) x := by
  have key : ∀ (y : ℤ) (b : Bool), Measurable fun a =>
      ((Finset.range (u a y)).filter fun k => ext (f a) y k = b).card := by
    intro y b
    have h : Measurable fun p : ℕ × α =>
        ((Finset.range p.1).filter fun k => ext (f p.2) y k = b).card :=
      measurable_from_prod_countable_right fun m => meas_count hf y b m
    exact h.comp ((hu y).prodMk measurable_id)
  unfold inflow rights lefts
  refine Measurable.add ?_ ?_
  · split
    · exact key _ _
    · exact measurable_const
  · split
    · exact key _ _
    · exact measurable_const

lemma meas_Arr (x : ℤ) :
    MeasurableSet {p : (Fin n → Bool) × (Fin n → ℕ → Bool) | Arr n p.1 (ext p.2) x} := by
  have h : Measurable fun p : (Fin n → Bool) × (Fin n → ℕ → Bool) =>
      inflow n (ext p.2) (av n p.1 (ext p.2)) x :=
    meas_inflow measurable_snd (fun y => measurable_av_ext y) x
  exact (measurable_of_countable fun m : ℕ => (if x = 1 then 1 else 0) + m).comp h
    measurableSet_Ici

/-! ### The law of the lists on the sites `1, ..., n` -/

lemma measurable_restr (n : ℕ) : Measurable (restr n) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun k =>
    (measurable_pi_apply k).comp (measurable_pi_apply _)

lemma map_restr (n : ℕ) : fair.map (restr n) = Measure.pi fun _ : Fin n => coins := by
  rw [← Measure.infinitePi_eq_pi, fair_eq]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_restr n) (.pi s.countable_toSet fun k _ => ht k)]
  set e : Fin n → ℤ := fun i => (i.1 : ℤ) + 1 with he
  have hinj : Function.Injective e := fun a b h => Fin.ext (by simpa [he] using h)
  set t' : ℤ → Set (ℕ → Bool) := Function.extend e t fun _ => Set.univ with ht'
  have h' : ∀ k, t' (e k) = t k := fun k => hinj.extend_apply _ _ k
  have hpre : restr n ⁻¹' (Set.pi s t) = Set.pi (s.map ⟨e, hinj⟩ : Finset ℤ) t' := by
    ext l
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.forall_mem_image, h']
    rfl
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun k _ => by rw [Function.Embedding.coeFn_mk, h']
  · intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.1 hi
    rw [Function.Embedding.coeFn_mk, h']
    exact ht k

end ArriveAux

open ArriveAux in
theorem ArriveFresh_holds : ArriveFresh := by
  intro n x hx hxn
  set net := ArwHyper.lineZ n with hnet
  have hstat := stat_bits n
  have htr := LineAux.transient_lineZ n
  have : IsProbabilityMeasure (parityBits (V := Fin n)) := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law parityBits) := by unfold Net.law; infer_instance
  have := pile_prob n
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j.1 + 1 = x := ⟨⟨x - 1, by omega⟩, by simp only; omega⟩
  have hxj : (x : ℤ) = (j.1 : ℤ) + 1 := by omega
  have hac : net.lawG parityBits ≪ net.law parityBits := by
    unfold Net.lawG
    exact cond_absolutelyContinuous
  have h1 : ∀ᵐ ω ∂net.law parityBits, ∀ i k, ω.2 i k = xor (ω.2 i 0) (decide (Odd k)) := by
    unfold Net.law
    exact Measure.quasiMeasurePreserving_snd.ae (ae_bits n)
  have h2 := (LeastExists_holds (net := net) (ν := parityBits)) hstat htr
  have h3 : ∀ᵐ ω ∂net.lawG parityBits, ω ∈ net.Gev := by
    unfold Net.lawG
    exact ae_cond_mem (AllMeasurable_holds net).2.1
  have hae : ∀ᵐ ω ∂net.lawG parityBits,
      ((∃ i : Fin n, i.1 + 1 = x ∧ 1 ≤ net.zL ω (src n 1) i)
        ↔ Arr n (now ω) (ext (future ω)) (x : ℤ)) := by
    filter_upwards [hac.ae_le h1, hac.ae_le h2, h3] with ω hb hex hG
    rw [hxj, arrive_iff ω hb (hex (src n 1)).2.2 hG j]
    constructor
    · rintro ⟨i, hi, h⟩
      rwa [show j = i from Fin.ext (by omega)]
    · exact fun h => ⟨j, hj, h⟩
  set S : Set ((Fin n → Bool) × (Fin n → ℕ → Bool)) := {p | Arr n p.1 (ext p.2) (x : ℤ)} with hS
  have hSm : MeasurableSet S := meas_Arr _
  have hq : {p : (Fin n → Bool) × Lists | Arr n p.1 p.2 (x : ℤ)}
      = Prod.map id (restr n) ⁻¹' S := by
    ext p
    exact Arr_restr p.1 p.2 _
  have hfair : IsProbabilityMeasure fair := inferInstance
  have hpair : Measurable (Prod.map (id : (Fin n → Bool) → _) (restr n)) :=
    measurable_id.prodMap (measurable_restr n)
  have hmap1 : ((pile n).prod fair).map (Prod.map id (restr n))
      = (pile n).prod (Measure.pi fun _ : Fin n => coins) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_restr n), Measure.map_id, map_restr]
  have hJm : Measurable fun ω : Env (fun _ : Fin n => Bool) => (now ω, future ω) :=
    (measurable_now n).prodMk (measurable_future n)
  show (net.lawG parityBits).real _ = ((pile n).prod fair).real {p | Arr n p.1 p.2 (x : ℤ)}
  rw [hq, ← map_measureReal_apply hpair hSm, hmap1, ← law_now_future n, ← hnet,
    map_measureReal_apply hJm hSm]
  exact measureReal_congr (hae.mono fun ω h => propext h)

end ArwPaired

#print axioms ArwPaired.ArriveFresh_holds
