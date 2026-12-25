import StoredChipsShape.FrozenProcess

/-!
`RankedOrder` (S l.397-401): jumps in the order of a rank. The list that follows the rank ends
stable, the first occasion of the pair is unique, and the event that it comes after `w` at `a` reads
only the directions that `w` has used and the heights up to the present arrivals.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d B : ℕ} {k : ℕ} {V : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
  {b : Site d → ℕ → Fin (B + 1)} {rk : Site d → ℕ} {i j : Site d}

/-! ### The order by rank -/

theorem exists_isNext_frozen {l : List (Site d)} {a : Site d} (h : Elig k V t e b l a) :
    ∃ z, IsNext k V t e b rk l z := by
  obtain ⟨z, hz, hmin⟩ := (V.filter (Elig k V t e b l)).exists_min_image rk
    ⟨a, Finset.mem_filter.2 ⟨h.1, h⟩⟩
  exact ⟨z, (Finset.mem_filter.1 hz).2,
    fun a' ha' => hmin a' (Finset.mem_filter.2 ⟨ha'.1, ha'⟩)⟩

theorem isNext_unique_frozen (hrk : Set.InjOn rk V) {l : List (Site d)} {a a' : Site d}
    (h : IsNext k V t e b rk l a) (h' : IsNext k V t e b rk l a') : a = a' :=
  hrk h.1.1 h'.1.1 (le_antisymm (h.2 _ h'.1) (h'.2 _ h.1))

theorem follows_snoc_frozen {l : List (Site d)} {a : Site d} (hl : Follows k V t e b rk l)
    (ha : IsNext k V t e b rk l a) : Follows k V t e b rk (l ++ [a]) := by
  intro n hn
  rcases Nat.lt_or_ge n l.length with hnl | hnl
  · simp only [List.getElem_append_left hnl, List.take_append_of_le_length hnl.le]
    exact hl n hnl
  · obtain rfl : n = l.length := by
      rw [List.length_append, List.length_singleton] at hn
      omega
    simpa using ha

theorem frozenLegal_of_follows {w : List (Site d)} (hw : Follows k V t e b rk w) :
    FrozenLegal k V t e b w := fun n h => (hw n h).1

theorem exists_follows_stable (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (rk : Site d → ℕ) :
    ∃ w, Follows k V t e b rk w ∧ FrozenStable k V t e b w := by
  by_contra hc
  have h : ∀ n, ∃ w, Follows k V t e b rk w ∧ w.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], fun _ hn => absurd hn (Nat.not_lt_zero _), rfl⟩
    | succ n ih =>
      obtain ⟨w, hw, hn⟩ := ih
      have hs : ¬ FrozenStable k V t e b w := fun hs => hc ⟨w, hw, hs⟩
      obtain ⟨a, ha⟩ := not_forall.1 hs
      obtain ⟨z, hz⟩ := exists_isNext_frozen (rk := rk) (not_not.1 ha)
      exact ⟨w ++ [z], follows_snoc_frozen hw hz, by simp [hn]⟩
  obtain ⟨w, hw, hn⟩ := h (V.card * k + 1)
  have := frozenLegal_length_le (frozenLegal_of_follows hw)
  omega

/-- The rule determines the list up to its length. -/
theorem follows_eq_take (hrk : Set.InjOn rk V) {w w' : List (Site d)}
    (hw : Follows k V t e b rk w) (hw' : Follows k V t e b rk w') (hle : w.length ≤ w'.length) :
    w = w'.take w.length := by
  have key : ∀ n ≤ w.length, w.take n = w'.take n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : n < w.length := by omega
      have h2 : n < w'.length := by omega
      have he := ih (by omega)
      have h3 := hw' n h2
      rw [← he] at h3
      rw [List.take_succ_eq_append_getElem h1, List.take_succ_eq_append_getElem h2, he,
        isNext_unique_frozen hrk (hw n h1) h3]
  have := key w.length le_rfl
  rwa [List.take_length] at this

theorem firstAt_unique (hrk : Set.InjOn rk V) {w w' : List (Site d)} {a a' : Site d}
    (hf : FirstAt k V t e b rk i j w a) (hf' : FirstAt k V t e b rk i j w' a') :
    w = w' ∧ a = a' := by
  have key : ∀ {w w' : List (Site d)} {a a' : Site d}, FirstAt k V t e b rk i j w a →
      FirstAt k V t e b rk i j w' a' → w.length ≤ w'.length → w = w' ∧ a = a' := by
    intro w w' a a' hf hf' hle
    have he := follows_eq_take hrk hf.1 hf'.1 hle
    have hlen : ¬ w.length < w'.length := fun hlt => by
      refine hf'.2.2 w.length hlt a ?_
      rw [← he]
      exact hf.2.1
    have hww : w = w' := he.trans (List.take_of_length_le (not_lt.1 hlen))
    subst hww
    exact ⟨rfl, isNext_unique_frozen hrk hf.2.1.2.1 hf'.2.1.2.1⟩
  rcases le_total w.length w'.length with hle | hle
  · exact key hf hf' hle
  · obtain ⟨h1, h2⟩ := key hf' hf hle
    exact ⟨h1.symm, h2.symm⟩

/-! ### Dependence on the used entries only -/

theorem arrAfter_congr {e' : DirSt d} {w v : List (Site d)}
    (he : ∀ x ∈ V, ∀ n < w.count x, e' x n = e x n) (hv : ∀ x, v.count x ≤ w.count x)
    (x : Site d) : arrAfter V t e' v x = arrAfter V t e v x := by
  unfold arrAfter HeightStacks.Threshold.deliver sentTo
  congr 1
  refine Finset.sum_congr rfl fun y hy => congrArg Finset.card (Finset.filter_congr fun n hn => ?_)
  rw [he y hy n ((Finset.mem_range.1 hn).trans_le (hv y))]

theorem elig_congr_frozen {e' : DirSt d} {b' : Site d → ℕ → Fin (B + 1)} {w v : List (Site d)}
    (he : ∀ x ∈ V, ∀ n < w.count x, e' x n = e x n)
    (hb : ∀ x ∈ V, ∀ n ≤ arrAfter V t e w x, b' x n = b x n)
    (hv : ∀ x, v.count x ≤ w.count x) (a : Site d) :
    Elig k V t e' b' v a ↔ Elig k V t e b v a := by
  unfold Elig
  refine and_congr_right fun ha => ?_
  rw [arrAfter_congr he hv]
  have hle : arrAfter V t e v a ≤ arrAfter V t e w a :=
    Nat.add_le_add_left (deliver_mono hv a) _
  have hn : needed (b' a) (arrAfter V t e v a) = needed (b a) (arrAfter V t e v a) :=
    Finset.sum_congr rfl fun n hn => by
      have := Finset.mem_range.1 hn
      rw [hb a ha n (by omega), hb a ha (n + 1) (by omega)]
  rw [hn]

theorem firstAt_congr {e' : DirSt d} {b' : Site d → ℕ → Fin (B + 1)} {w : List (Site d)}
    {a : Site d} (he : ∀ x ∈ V, ∀ n < w.count x, e' x n = e x n)
    (hb : ∀ x ∈ V, ∀ n ≤ arrAfter V t e w x, b' x n = b x n) :
    FirstAt k V t e b rk i j w a ↔ FirstAt k V t e' b' rk i j w a := by
  have hv : ∀ n x, (w.take n).count x ≤ w.count x := fun n x => (List.take_sublist n w).count_le x
  have hN : ∀ n a, IsNext k V t e' b' rk (w.take n) a ↔ IsNext k V t e b rk (w.take n) a := by
    intro n a
    unfold IsNext
    simp only [elig_congr_frozen he hb (hv n)]
  have hO : ∀ n a, Occasion k V t e' b' rk i j (w.take n) a
      ↔ Occasion k V t e b rk i j (w.take n) a := by
    intro n a
    unfold Occasion presentAfter
    simp only [hN, arrAfter_congr he (hv n)]
  have hOw : Occasion k V t e' b' rk i j w a ↔ Occasion k V t e b rk i j w a := by
    simpa using hO w.length a
  refine Iff.symm (and_congr ?_ (and_congr hOw ?_))
  · exact forall_congr' fun n => forall_congr' fun _ => hN n _
  · exact forall_congr' fun n => forall_congr' fun _ => forall_congr' fun a' =>
      not_congr (hO n a')

/-! ### Measurability -/

theorem measurable_arrAfter (V : Finset (Site d)) (t : Site d → ℕ) (l : List (Site d))
    (x : Site d) :
    Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => arrAfter V t ω.1 l x := by
  simp only [arrAfter, HeightStacks.Threshold.deliver]
  refine measurable_const.add (Finset.measurable_sum _ fun y _ => ?_)
  exact measurable_sentTo_comp y x
    (f := fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) => ω.1) (g := fun _ => l.count y)
    measurable_fst measurable_const

theorem measurableSet_isNext (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (rk : Site d → ℕ)
    (l : List (Site d)) (a : Site d) :
    MeasurableSet {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) | IsNext k V t ω.1 ω.2 rk l a} := by
  refine MeasurableSet.inter (measurableSet_elig k V t l a) ?_
  have e : {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) |
        ∀ a', Elig k V t ω.1 ω.2 l a' → rk a ≤ rk a'}
      = ⋂ a', {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) |
        Elig k V t ω.1 ω.2 l a' → rk a ≤ rk a'} := by
    ext ω
    simp
  refine (congrArg MeasurableSet e).mpr (MeasurableSet.iInter fun a' => ?_)
  by_cases h : rk a ≤ rk a'
  · convert MeasurableSet.univ using 1
    exact Set.eq_univ_of_forall fun _ _ => h
  · convert (measurableSet_elig k V t l a').compl using 1
    ext ω
    exact ⟨fun hi he => h (hi he), fun hn he => absurd he hn⟩

theorem measurableSet_occasion (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (rk : Site d → ℕ)
    (i j : Site d) (l : List (Site d)) (a : Site d) :
    MeasurableSet
      {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) | Occasion k V t ω.1 ω.2 rk i j l a} := by
  have hp : ∀ x, Measurable fun ω : DirSt d × (Site d → ℕ → Fin (B + 1)) =>
      presentAfter V t ω.1 l x := fun x =>
    ((measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (measurable_arrAfter V t l x)).sub
      measurable_const
  exact (MeasurableSet.const _).inter ((measurableSet_isNext k V t rk l a).inter
    (((hp i).add (hp j)) (measurableSet_singleton 1)))

theorem measurableSet_firstAt_frozen (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ)
    (rk : Site d → ℕ) (i j : Site d) (w : List (Site d)) (a : Site d) :
    MeasurableSet
      {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) | FirstAt k V t ω.1 ω.2 rk i j w a} := by
  refine MeasurableSet.inter ?_ ((measurableSet_occasion k V t rk i j w a).inter ?_)
  · have e : {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) |
          ∀ (n : ℕ) (h : n < w.length), IsNext k V t ω.1 ω.2 rk (w.take n) (w[n]'h)}
        = ⋂ (n : ℕ) (h : n < w.length), {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) |
          IsNext k V t ω.1 ω.2 rk (w.take n) (w[n]'h)} := by
      ext ω
      simp
    exact (congrArg MeasurableSet e).mpr
      (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_isNext k V t rk _ _)
  · have e : {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) |
          ∀ n < w.length, ∀ a', ¬ Occasion k V t ω.1 ω.2 rk i j (w.take n) a'}
        = ⋂ (n : ℕ) (_ : n < w.length) (a' : Site d),
          {ω : DirSt d × (Site d → ℕ → Fin (B + 1)) |
            Occasion k V t ω.1 ω.2 rk i j (w.take n) a'}ᶜ := by
      ext ω
      simp
    exact (congrArg MeasurableSet e).mpr
      (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun a' => (measurableSet_occasion k V t rk i j _ a').compl)

/-! ### The proof -/

theorem rankedOrder_holds : RankedOrder := by
  intro R d _ k V t i _ j _ rk _ hrk hlast
  refine ⟨fun w a => measurableSet_firstAt_frozen k V t rk i j w a, fun e b => ?_⟩
  refine ⟨exists_follows_stable k V t e b rk, fun w hw => ⟨frozenLegal_of_follows hw, ?_⟩,
    fun w w' a a' hf hf' => firstAt_unique hrk hf hf', fun w a e' b' he hb => firstAt_congr he hb⟩
  intro n h hp a hai haj ha
  have h1 := (hw n h).2 a ha
  have h2 := hlast a ha.1 hai haj
  rcases hp with hp | hp <;> rw [hp] at h1 <;> omega

end HeightStacks.Shape
