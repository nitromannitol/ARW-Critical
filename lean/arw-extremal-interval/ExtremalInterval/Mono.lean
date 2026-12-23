/-
More particles on a larger set visit more sites: a legal list stays legal.
-/
import ExtremalInterval.Pieces

namespace ArwExtremal

open ArwDensity ArwMonotonicity

/-- The place of a state in the order empty, asleep, one, two, ... -/
private def rank : Option ℕ → ℕ
  | none => 1
  | some 0 => 0
  | some (k + 1) => k + 2

private lemma actives_le {a b : Option ℕ} (h : rank a ≤ rank b) : actives a ≤ actives b := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp_all [rank, actives]

private lemma rank_arrive {a b : Option ℕ} (h : rank a ≤ rank b) :
    rank (arrive a) ≤ rank (arrive b) := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp_all [rank, arrive]

private lemma rank_sleepTry {a b : Option ℕ} (h : rank a ≤ rank b) (ha : 0 < actives a) :
    rank (sleepTry a) ≤ rank (sleepTry b) := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
    simp_all [rank, sleepTry, actives]

private lemma rank_leave {a b : Option ℕ} (h : rank a ≤ rank b) :
    rank (some (actives a - 1)) ≤ rank (some (actives b - 1)) := by
  have hle := actives_le h
  have hmono : ∀ i j : ℕ, i ≤ j → rank (some i) ≤ rank (some j) := fun i j hij => by
    rcases i with _ | i <;> rcases j with _ | j <;> simp [rank] <;> omega
  exact hmono _ _ (by omega)

private lemma rank_update {f g : Site 1 → Option ℕ} (h : ∀ y, rank (f y) ≤ rank (g y))
    (x : Site 1) {a b : Option ℕ} (hab : rank a ≤ rank b) (y : Site 1) :
    rank (Function.update f x a y) ≤ rank (Function.update g x b y) := by
  by_cases hy : y = x
  · subst hy
    simpa using hab
  · simpa [Function.update_of_ne hy] using h y

/-- One instruction at an active site keeps the order. -/
private lemma rank_useInstr {f g : Site 1 → Option ℕ} (h : ∀ y, rank (f y) ≤ rank (g y))
    (x : Site 1) (hx : 0 < actives (f x)) (ins : Instr 1) (y : Site 1) :
    rank (useInstr 1 x ins f y) ≤ rank (useInstr 1 x ins g y) := by
  cases ins with
  | none => exact rank_update h x (rank_sleepTry (h x) hx) y
  | some p =>
    have hu := rank_update h x (rank_leave (h x))
    exact rank_update hu _ (rank_arrive (hu _)) y

/-- More particles and a larger domain visit more. -/
theorem pMono_holds : pMono := by
  intro V W I z z' hVW hz x ⟨l, hl, ha⟩
  have hsn : ∀ (ω : Stacks 1) (l' : List (Site 1)) (b : Site 1),
      runList 1 ω (l' ++ [b]) = toppleAt 1 ω (runList 1 ω l') b := fun ω l' b => by
    simp [runList, List.foldl_append]
  have key : ∀ k ≤ l.length,
      (∀ y, rank ((runList 1 (z, I) (l.take k)).1 y) ≤ rank ((runList 1 (z', I) (l.take k)).1 y)) ∧
      (runList 1 (z, I) (l.take k)).2 = (runList 1 (z', I) (l.take k)).2 := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨fun y => ?_, rfl⟩
      have := hz y
      rcases hzy : z y with _ | a <;> rcases hzy' : z' y with _ | b <;>
        simp [runList, rank, hzy, hzy'] <;> omega
    | succ k ih =>
      intro hk
      have hk' : k < l.length := hk
      obtain ⟨h1, h2⟩ := ih hk'.le
      rw [List.take_succ_eq_append_getElem hk', hsn, hsn]
      refine ⟨fun y => ?_, ?_⟩
      · simp only [toppleAt, ← h2]
        exact rank_useInstr h1 _ (hl k hk').2 _ y
      · simp only [toppleAt, h2]
  refine ⟨l, fun k hk => ⟨hVW (hl k hk).1, ?_⟩, ?_⟩
  · exact lt_of_lt_of_le (hl k hk).2 (actives_le ((key k hk.le).1 _))
  · have := (key l.length le_rfl).1 x
    rw [List.take_length] at this
    exact lt_of_lt_of_le ha (actives_le this)

end ArwExtremal
