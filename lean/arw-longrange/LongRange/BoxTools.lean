/-
Shared tools for the steps on boxes: functions of the marks with measurable fibres, the site of a
box which has prescribed offsets, and measurability of the exploration of a box.
-/
import LongRange.ShortPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace BoxTools

section Fibres
variable {Ω β γ : Type*} [MeasurableSpace Ω]

/-- All fibres are measurable. -/
def Fib (f : Ω → β) : Prop := ∀ t, MeasurableSet {x | f x = t}

theorem Fib.comp [Countable β] {f : Ω → β} (hf : Fib f) (g : β → γ) : Fib fun x => g (f x) := by
  intro t
  have : {x | g (f x) = t} = ⋃ b ∈ {b | g b = t}, {x | f x = b} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => hf b

theorem Fib.pair {f : Ω → β} {g : Ω → γ} (hf : Fib f) (hg : Fib g) :
    Fib fun x => (f x, g x) := by
  rintro ⟨b, c⟩
  simp only [Prod.mk.injEq]
  exact (hf b).inter (hg c)

theorem Fib.listMap {α : Type*} (f : α → Ω → β) (l : List α) (hf : ∀ a ∈ l, Fib (f a)) :
    Fib fun x => l.map fun a => f a x := by
  induction l with
  | nil => intro t; exact MeasurableSet.const (([] : List β) = t)
  | cons a l ih =>
    intro t
    cases t with
    | nil => simp
    | cons b t =>
      simp only [List.map_cons, List.cons.injEq]
      exact (hf a (by simp) b).inter (ih (fun a ha => hf a (by simp [ha])) t)

theorem Fib.of_measurable [MeasurableSpace β] [MeasurableSingletonClass β] {f : Ω → β}
    (hf : Measurable f) : Fib f := fun t => hf (measurableSet_singleton t)

theorem Fib.const (b : β) : Fib fun _ : Ω => b := fun _ => MeasurableSet.const _

theorem Fib.bind {γ : Type*} [Countable β] {f : Ω → β} {g : β → Ω → γ} (hf : Fib f)
    (hg : ∀ b, Fib (g b)) : Fib fun x => g (f x) x := by
  intro t
  have : {x | g (f x) x = t} = ⋃ b, {x | f x = b} ∩ {x | g b x = t} := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iUnion fun b => (hf b).inter (hg b t)

end Fibres

variable {d : ℕ} (sc : Scale)

/-- The site with box index `y` at level `n` and offsets `z`. -/
noncomputable def ent (z : ℕ → Site d) : ℕ → Site d → Site d
  | 0, y => y
  | i + 1, y => ent z i ((side d sc (i + 1) : ℤ) • y + z (i + 1))

theorem entrance_eq (ξ : Marks d) (q : Site d × ℕ) (m : ℕ) (y : Site d) :
    entrance d sc ξ q m y = ent sc (fun i => zz ξ i q) m y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih => exact ih _

theorem ent_congr (z z' : ℕ → Site d) (m : ℕ) (y : Site d)
    (h : ∀ i, 1 ≤ i → i ≤ m → z i = z' i) : ent sc z m y = ent sc z' m y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    simp only [ent]
    rw [h (m + 1) (by omega) le_rfl]
    exact ih _ fun i h1 h2 => h i h1 (by omega)

/-- A central offset does not change the index of the box. -/
theorem boxAt_succ_of {k : ℕ} {x B z : Site d}
    (h : boxAt d sc k x = (side d sc (k + 1) : ℤ) • B + z) (hz : z ∈ zBox d sc (k + 1)) :
    boxAt d sc (k + 1) x = B := by
  funext j
  show (boxAt d sc k x j + (side d sc (k + 1) : ℤ) / 2) / (side d sc (k + 1) : ℤ) = B j
  have hodd : 1 ≤ side d sc (k + 1) := by
    unfold side
    omega
  have h8 : 8 * |z j| ≤ (side d sc (k + 1) : ℤ) := hz j
  have ha := le_abs_self (z j)
  have hb := neg_abs_le (z j)
  have hr : boxAt d sc k x j + (side d sc (k + 1) : ℤ) / 2 =
      (side d sc (k + 1) : ℤ) * B j + (z j + (side d sc (k + 1) : ℤ) / 2) := by
    rw [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
  rw [hr, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
    add_zero]

theorem ent_spec (z : ℕ → Site d) (m : ℕ) (y : Site d)
    (hz : ∀ i, 1 ≤ i → i ≤ m → z i ∈ zBox d sc i) :
    boxAt d sc m (ent sc z m y) = y ∧
      ∀ i, 1 ≤ i → i ≤ m → offset d sc i (ent sc z m y) = z i := by
  induction m generalizing y with
  | zero => exact ⟨rfl, fun i h1 h2 => by omega⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih ((side d sc (m + 1) : ℤ) • y + z (m + 1))
      fun i a b => hz i a (by omega)
    have hbox : boxAt d sc (m + 1) (ent sc z (m + 1) y) = y :=
      boxAt_succ_of sc h1 (hz (m + 1) (by omega) le_rfl)
    refine ⟨hbox, fun i a b => ?_⟩
    rcases Nat.lt_or_ge i (m + 1) with hi | hi
    · exact h2 i a (by omega)
    · obtain rfl : i = m + 1 := by omega
      unfold offset
      rw [hbox]
      show boxAt d sc m (ent sc z m _) - _ = _
      rw [h1]
      abel

theorem fib_zz (i : ℕ) (q : Site d × ℕ) : Fib fun x : Marks d => zz x i q := by
  have : Measurable fun x : Marks d => x.2 q.1 q.2 :=
    (measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp measurable_snd)
  apply Fib.of_measurable
  unfold zz
  fun_prop

theorem fib_cat_vv (i : ℕ) (q : Site d × ℕ) : Fib fun x : Marks d => (cat x i q, vv x i q) := by
  have : Measurable fun x : Marks d => x.2 q.1 q.2 :=
    (measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp measurable_snd)
  refine Fib.pair (Fib.of_measurable ?_) (Fib.of_measurable ?_)
  · unfold cat; fun_prop
  · unfold vv; fun_prop

/-! ## The exploration of a box -/

instance : Countable (StateUp d) :=
  Function.Injective.countable (f := fun s : StateUp d => (s.tried, s.queue, s.done))
    (by
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)

theorem fib_entrance (q : Site d × ℕ) (i : ℕ) (y : Site d) :
    Fib fun ξ : Marks d => entrance d sc ξ q i y := by
  induction i generalizing y with
  | zero => exact Fib.const y
  | succ i ih =>
    exact Fib.bind (fib_zz (i + 1) q)
      (g := fun z ξ => entrance d sc ξ q i ((side d sc (i + 1) : ℤ) • y + z)) fun _ => ih _

variable {n : ℕ} {child : Marks d → Site d → Option (List (Site d × ℕ))}

theorem fib_use (hch : ∀ y, Fib fun ξ => child ξ y)
    (t : List (Site d) × List (List (Site d × ℕ))) (q : Site d × ℕ) :
    Fib fun ξ => useJump sc ξ n (child ξ) t q := by
  have hcat : Fib fun ξ : Marks d => cat ξ (n + 1) q := (fib_cat_vv (n + 1) q).comp Prod.fst
  have hvv : Fib fun ξ : Marks d => vv ξ (n + 1) q := (fib_cat_vv (n + 1) q).comp Prod.snd
  refine Fib.bind hcat (g := fun c ξ => if c = 0 then
    (if boxAt d sc n q.1 + vv ξ (n + 1) q ∈ t.1 then t else
      ((boxAt d sc n q.1 + vv ξ (n + 1) q) :: t.1, t.2 ++ (child ξ (entrance d sc ξ q n
        (boxAt d sc n q.1 + vv ξ (n + 1) q))).toList)) else t) fun c => ?_
  by_cases hc : c = 0
  swap
  · simp only [ite_eq_right hc]
    exact Fib.const t
  simp only [ite_eq_left hc]
  refine Fib.bind hvv (g := fun v ξ => if boxAt d sc n q.1 + v ∈ t.1 then t else
    ((boxAt d sc n q.1 + v) :: t.1,
      t.2 ++ (child ξ (entrance d sc ξ q n (boxAt d sc n q.1 + v))).toList)) fun v => ?_
  by_cases hv : boxAt d sc n q.1 + v ∈ t.1
  · simp only [ite_eq_left hv]
    exact Fib.const t
  simp only [ite_eq_right hv]
  refine Fib.bind (fib_entrance sc q n _)
    (g := fun y ξ => ((boxAt d sc n q.1 + v) :: t.1, t.2 ++ (child ξ y).toList)) fun y => ?_
  exact (hch y).comp fun o => ((boxAt d sc n q.1 + v) :: t.1, t.2 ++ o.toList)

theorem fib_fold (hch : ∀ y, Fib fun ξ => child ξ y) (qs : List (Site d × ℕ)) :
    ∀ t, Fib fun ξ => qs.foldl (useJump sc ξ n (child ξ)) t := by
  induction qs with
  | nil => exact fun t => Fib.const t
  | cons q qs ih =>
    exact fun t => Fib.bind (fib_use sc hch t q)
      (g := fun u ξ => qs.foldl (useJump sc ξ n (child ξ)) u) ih

theorem fib_step (hch : ∀ y, Fib fun ξ => child ξ y) (s : StateUp d) :
    Fib fun ξ => stepUp sc ξ n (child ξ) s := by
  unfold stepUp
  by_cases hK : s.done.length < kn sc (n + 1)
  swap
  · simp only [ite_eq_right hK]
    exact Fib.const s
  simp only [ite_eq_left hK]
  cases s.queue with
  | nil => exact Fib.const s
  | cons L rest =>
    exact (fib_fold sc hch (L.take sc.k) (s.tried, rest)).comp
      fun u => (⟨u.1, u.2, s.done ++ [L]⟩ : StateUp d)

theorem fib_runUp (hch : ∀ y, Fib fun ξ => child ξ y) (e : Site d) (L₀ : List (Site d × ℕ)) :
    Fib fun ξ => runUp sc ξ n (child ξ) e L₀ := by
  have hiter : ∀ (k : ℕ) (s : StateUp d), Fib fun ξ => (stepUp sc ξ n (child ξ))^[k] s := by
    intro k
    induction k with
    | zero => exact fun s => Fib.const s
    | succ k ih =>
      intro s
      simp only [Function.iterate_succ_apply']
      exact Fib.bind (ih s) (g := fun u ξ => stepUp sc ξ n (child ξ) u) (fib_step sc hch)
  exact Fib.bind (fib_fold sc hch (L₀.take (rootUse d sc n)) ([boxAt d sc n e], []))
    (g := fun u ξ => (stepUp sc ξ n (child ξ))^[kn sc (n + 1)] ⟨u.1, u.2, [L₀]⟩)
    fun _ => hiter _ _

/-- A processed site of level one stays processed. -/
theorem step1_done_subset {d : ℕ} (sc : Scale) (ξ : Marks d) (s : State1 d) :
    s.done ⊆ (step1 sc ξ s).done := by
  unfold step1
  split_ifs
  · split
    · exact List.Subset.refl _
    · dsimp only
      split_ifs
      · exact List.Subset.refl _
      · exact List.subset_cons_self _ _
  · exact List.Subset.refl _

theorem step1_iterate_done_subset {d : ℕ} (sc : Scale) (ξ : Marks d) (s : State1 d) {a b : ℕ}
    (h : a ≤ b) : ((step1 sc ξ)^[a] s).done ⊆ ((step1 sc ξ)^[b] s).done := by
  induction b, h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ b _ ih =>
    rw [Function.iterate_succ_apply']
    exact List.Subset.trans ih (step1_done_subset sc ξ _)

end BoxTools
end Short
end ArwLongrange
