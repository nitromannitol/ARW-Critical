import StoredChips.Network

/-!
Relabelling, restriction and independence.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- Carrying a network and its law of the heights to another one carries the terminal law. -/
def StatRelabel (Ht : Type) [Alphabet Ht] [MeasurableSpace Ht] : Prop :=
  ∀ (V V' : Type) [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (A : V → Type) (A' : V' → Type)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    [∀ i, Fintype (A' i)] [∀ i, MeasurableSpace (A' i)] [∀ i, MeasurableSingletonClass (A' i)]
    (net : Net V A) (net' : Net V' A') (e : V ≃ V') (f : ∀ i, A i ≃ A' (e i)),
    Relabels net net' e f → net.Transient → ∀ ν : Measure (Bits Ht V), Stationary ν →
      net'.stat (Measure.map (relabel e) ν) = Measure.map (relabel e) (net.stat ν)

/-- If no letter leads from `S` to its complement or back, the terminal law is the product of the
terminal laws of the two restrictions. -/
def StatProduct {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] (κ : Measure (Seq Ht)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → Type)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A), net.Transient → ∀ S : Finset V,
    (∀ i a j, net.head i a = some j → (i ∈ S ↔ j ∈ S)) →
      Measure.map (fun x : V → Ht => (fun i : S => x i.1, fun i : ↥(Sᶜ) => x i.1))
          (net.stat (prodLaw κ V))
        = ((net.restrict S).stat (prodLaw κ S)).prod ((net.restrict Sᶜ).stat (prodLaw κ ↥(Sᶜ)))

/-- The data on disjoint sets of sites are independent. -/
def RestrictIndep {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] (κ : Measure (Seq Ht)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → Type)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (n : ℕ) (S : Fin n → Finset V), Pairwise (fun k l => Disjoint (S k) (S l)) →
      iIndepFun (fun k => (restrictEnv (S k) : Env Ht A → _)) (net.law (prodLaw κ V))

/-- The walk on `V` restricted to the sites of `A ⊆ V` is the walk on `A`. -/
def GridRestrict {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] (κ : Measure (Seq Ht)) : Prop :=
  ∀ (d : ℕ) [NeZero d] (V A : Finset (Site d)), A ⊆ V →
    let S : Finset V := Finset.univ.filter fun x : V => (x : Site d) ∈ A
    ∃ e : S ≃ A, (∀ i, (e i : Site d) = ((i : V) : Site d)) ∧
      Relabels ((gridNet d V).restrict S) (gridNet d A) e (fun _ => Equiv.refl _) ∧
      Measure.map (relabel e) (restrictBits S (prodLaw κ V)) = prodLaw κ A

/-- The walk on `V + z` is the walk on `V` moved by `z`. -/
def GridTranslate {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] (κ : Measure (Seq Ht)) : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (z : Site d),
    ∃ e : V ≃ ArwDensity.shift d z V, (∀ i, (e i : Site d) = (i : Site d) + z) ∧
      Relabels (gridNet d V) (gridNet d (ArwDensity.shift d z V)) e (fun _ => Equiv.refl _) ∧
      Measure.map (relabel e) (prodLaw κ V) = prodLaw κ _

/-- The law `prodLaw κ` restricts to the law `prodLaw κ`, and the environment to that of the restricted network. -/
def RestrictNu {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] (κ : Measure (Seq Ht)) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset V), restrictBits S (prodLaw κ V) = prodLaw κ S

/-- The terminal law on a translate; from `StatRelabel` and `GridTranslate`. -/
def Moved {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] (κ : Measure (Seq Ht)) : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (z : Site d),
    ∃ e : V ≃ ArwDensity.shift d z V, (∀ i, (e i : Site d) = (i : Site d) + z) ∧
      (gridNet d (ArwDensity.shift d z V)).stat (prodLaw κ _)
        = Measure.map (relabel e) ((gridNet d V).stat (prodLaw κ V))

/-- Relabelling, restriction and independence for independent copies of one law. -/
def SC4 : Prop :=
  ∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
    [MeasurableSingletonClass Ht],
    (StatRelabel Ht ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → Type)
      [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
      (net : Net V A), RestrictLaw Ht net) ∧
    ∀ κ : Measure (Seq Ht), SiteStationary κ → StatProduct κ ∧ RestrictIndep κ ∧ GridRestrict κ ∧
      GridTranslate κ ∧ RestrictNu κ ∧ Moved κ

end HeightStacks
