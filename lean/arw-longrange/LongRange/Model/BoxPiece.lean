/-
A finite set with killing outside is stabilized when every site of it has infinitely many moves
which leave it: a toppling never raises the number of particles of the set, and each such move
lowers it.
The count of the particles follows `Threshold/BoxStable.lean` of the library activation-threshold.
-/
import LongRange.ModelPieces

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace Box

variable {V : Type} [DecidableEq V] (W : Finset V)

/-- The move takes a particle out of `W`: a jump to the sink or to a site outside. -/
def Exit (m : Move V) : Prop := m ≠ none ∧ ∀ y ∈ W, m ≠ some (some y)

instance : DecidablePred (Exit W) := fun _ => by unfold Exit; infer_instance

/-- The particles in `W` after one move at a site of `W` with an active particle. -/
lemma sum_move {a : V} (ha : a ∈ W) (m : Move V) (η : Conf V) (h : 0 < actives (η a)) :
    ∑ x ∈ W, ArwMonotonicity.count (move a m η x) + (if Exit W m then 1 else 0)
      ≤ ∑ x ∈ W, ArwMonotonicity.count (η x) := by
  have hleave : ∑ x ∈ W, ArwMonotonicity.count (leave η a x) + 1
      = ∑ x ∈ W, ArwMonotonicity.count (η x) := by
    have key : ∀ x, ArwMonotonicity.count (leave η a x) + (if x = a then 1 else 0)
        = ArwMonotonicity.count (η x) := by
      intro x
      by_cases hx : x = a
      · subst hx
        cases hη : η x with
        | none => rw [hη] at h; simp [actives] at h
        | some k =>
          rw [hη] at h
          simp only [actives, Option.getD_some] at h
          simp [leave, hη, ArwMonotonicity.count, actives]
          omega
      · simp [leave, hx]
    have := Finset.sum_congr (s₁ := W) rfl fun x _ => key x
    rwa [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left ha] at this
  rcases m with _ | _ | z
  · have hn : ¬ Exit W (none : Move V) := fun H => H.1 rfl
    rw [ite_eq_right hn, add_zero]
    refine (Finset.sum_congr rfl fun x _ => ?_).le
    show ArwMonotonicity.count (attempt η a x) = _
    by_cases hx : x = a
    · subst hx; simp [attempt, count_sleepTry]
    · simp [attempt, hx]
  · have he : Exit W (some none : Move V) := ⟨by simp, fun y _ => by simp⟩
    rw [ite_eq_left he]
    exact hleave.le
  · have key : ∀ x, ArwMonotonicity.count (jump η a z x)
        = ArwMonotonicity.count (leave η a x) + (if x = z then 1 else 0) := by
      intro x
      by_cases hx : x = z
      · subst hx; simp [jump, count_arrive']
      · simp [jump, hx]
    have hz : Exit W (some (some z)) ↔ z ∉ W := by
      refine ⟨fun H hz => H.2 z hz rfl, fun H => ⟨by simp, fun y hy e => H ?_⟩⟩
      obtain rfl : z = y := by simpa using e
      exact hy
    show ∑ x ∈ W, ArwMonotonicity.count (jump η a z x) + _ ≤ _
    rw [Finset.sum_congr rfl fun x _ => key x, Finset.sum_add_distrib, Finset.sum_ite_eq']
    by_cases hzW : z ∈ W
    · rw [ite_eq_left hzW, ite_eq_right (fun H => hz.1 H hzW), add_zero]
      exact hleave.le
    · rw [ite_eq_right hzW, ite_eq_left (hz.2 hzW), add_zero]
      exact hleave.le

end Box

open Box in
theorem BoxPiece_holds : BoxPiece := by
  intro hR hC hL V _ θ W s η hθ hinf
  set Θ := inside (↑W) θ with hΘdef
  have hΘ : ∀ x, 1 ≤ Θ x := fun x => by
    rw [hΘdef, inside]
    split
    · exact hθ x
    · exact le_top
  have mem : ∀ (l : List V) (a : V), TLegal Θ s η (l ++ [a]) →
      TLegal Θ s η l ∧ a ∈ W ∧ 0 < actives ((mrun s η l).1 a) := by
    intro l a h
    obtain ⟨h1, h2⟩ := ((hR V s η).2.2.1 Θ l a).1 h
    refine ⟨h1, ?_, ?_⟩
    · by_contra ha
      rw [hΘdef, inside, ite_eq_right (by simpa using ha)] at h2
      exact (ENat.natCast_lt_top _).not_ge h2
    · have := (hΘ a).trans h2
      exact_mod_cast this
  have inW : ∀ l, TLegal Θ s η l → ∀ a ∈ l, a ∈ W := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l b ih =>
      intro h a ha
      obtain ⟨h1, h2, -⟩ := mem l b h
      rcases List.mem_append.1 ha with ha | ha
      · exact ih h1 a ha
      · rwa [List.mem_singleton.1 ha]
  -- the particles of `W` and the moves of `x` which have left it
  have bound : ∀ x l, TLegal Θ s η l →
      ∑ y ∈ W, ArwMonotonicity.count ((mrun s η l).1 y)
        + ((Finset.range (l.count x)).filter fun j => Exit W (s x j)).card
        ≤ ∑ y ∈ W, ArwMonotonicity.count (η y) := by
    intro x l
    induction l using List.reverseRecOn with
    | nil => intro _; simp [mrun]
    | append_singleton l a ih =>
      intro h
      obtain ⟨h1, h2, h3⟩ := mem l a h
      have h4 := sum_move W h2 (s a (l.count a)) (mrun s η l).1 h3
      rw [← (hR V s η).2.1 l a] at h4
      refine le_trans ?_ (ih h1)
      by_cases hax : a = x
      · subst hax
        rw [List.count_append, List.count_singleton_self, Finset.range_add_one,
          Finset.filter_insert]
        split
        · rename_i he
          rw [ite_eq_left he] at h4
          rw [Finset.card_insert_of_notMem (by simp)]
          omega
        · omega
      · rw [List.count_append, List.count_singleton, ite_eq_right (by simpa using hax), add_zero]
        omega
  have hstab : ∃ l, TLegal Θ s η l ∧ TStable Θ s η l Set.univ := by
    by_contra hcon
    have step : ∀ l, TLegal Θ s η l → ∃ a, TLegal Θ s η (l ++ [a]) := by
      intro l hl
      have h : ¬ TStable Θ s η l Set.univ := fun h => hcon ⟨l, hl, h⟩
      simp only [TStable, not_forall, not_lt] at h
      obtain ⟨a, -, ha⟩ := h
      exact ⟨a, ((hR V s η).2.2.1 Θ l a).2 ⟨hl, ha⟩⟩
    have long : ∀ n, ∃ l, TLegal Θ s η l ∧ l.length = n := by
      intro n
      induction n with
      | zero => exact ⟨[], fun k hk => by simp at hk, rfl⟩
      | succ n ih =>
        obtain ⟨l, hl, rfl⟩ := ih
        obtain ⟨a, ha⟩ := step l hl
        exact ⟨l ++ [a], ha, by simp⟩
    set B := ∑ y ∈ W, ArwMonotonicity.count (η y) with hB
    have many : ∀ x ∈ W, ∃ n, B < ((Finset.range n).filter fun j => Exit W (s x j)).card := by
      intro x hx
      obtain ⟨t, ht, htc⟩ := (hinf x hx).exists_subset_card_eq (B + 1)
      refine ⟨t.sup id + 1, ?_⟩
      have : t ⊆ (Finset.range (t.sup id + 1)).filter fun j => Exit W (s x j) := fun j hj =>
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)),
          ht hj⟩
      have := Finset.card_le_card this
      omega
    choose! n hn using many
    obtain ⟨l, hl, hlen⟩ := long (∑ x ∈ W, n x + 1)
    have hsum : ∑ x ∈ W, l.count x = l.length := by
      rw [← List.sum_toFinset_count_eq_length l]
      refine (Finset.sum_subset (fun a ha => inW l hl a (List.mem_toFinset.1 ha))
        fun a _ ha => ?_).symm
      exact List.count_eq_zero.2 fun h => ha (List.mem_toFinset.2 h)
    obtain ⟨x, hx, hxn⟩ : ∃ x ∈ W, n x < l.count x := by
      refine Finset.exists_lt_of_sum_lt ?_
      omega
    have h1 := bound x l hl
    have h2 := hn x hx
    have h3 := Finset.card_le_card (Finset.filter_subset_filter (fun j => Exit W (s x j))
      (Finset.range_mono hxn.le))
    omega
  obtain ⟨l, hl, hst⟩ := hstab
  refine ⟨l, hl, hst, fun x => le_antisymm ?_ ?_⟩
  · refine iSup₂_le fun l' hl' => ?_
    exact_mod_cast hL hR hC V Θ Θ s s η η l' l hΘ (fun _ => le_rfl) (fun _ _ => Or.inl rfl)
      (fun _ => le_rfl) hl' (fun y _ => hst y trivial) x
  · exact le_iSup₂ (f := fun (l : List V) (_ : TLegal Θ s η l) => (l.count x : ℕ∞)) l hl

end ArwLongrange

