/-
Extra arrivals on `ℤ^d` as the walk with killing in which every jump is retained.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Proofs.MeasW

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

variable {d : ℕ}

/-- The environment with every jump retained. -/
def keepAll (ω : Env d) : KEnv d := (ω, fun _ _ => true)

lemma measurable_keepAll : Measurable (keepAll : Env d → KEnv d) :=
  measurable_id.prodMk measurable_const

private lemma count_and_run (α : Site d →₀ ℕ) (κ : KEnv d) (l : List (Site d))
    (h : ∀ y : Site d, ∀ j < l.count y, κ.2 y j = true) :
    runListK nbr α κ l = runListA α κ.1 l ∧ (runListA α κ.1 l).2 = fun x => l.count x := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton l y ih =>
    obtain ⟨h1, h2⟩ := ih fun z j hj => h z j (by rw [List.count_append]; omega)
    have hK : runListK nbr α κ (l ++ [y]) = toppleK nbr κ (runListK nbr α κ l) y := by
      simp [runListK, List.foldl_append]
    have hA : runListA α κ.1 (l ++ [y]) = toppleAt d (stk κ.1) (runListA α κ.1 l) y := by
      simp [runListA, List.foldl_append]
    have hkeep : κ.2 y (l.count y) = true := h y _ (by simp [List.count_append])
    have hcnt : (runListA α κ.1 l).2 y = l.count y := congrFun h2 y
    have huse : ∀ (ins : Instr d) (η : Site d → Option ℕ),
        useK nbr y ins true η = useInstr d y ins η := fun ins η => by
      cases ins <;> rfl
    constructor
    · rw [hK, hA, h1]
      simp only [toppleK, toppleAt, hcnt, hkeep, huse]
      rfl
    · rw [hA]
      funext x
      simp only [toppleAt, hcnt]
      rcases eq_or_ne x y with rfl | hx
      · simp [List.count_append]
      · simp [Function.update_of_ne hx, h2, List.count_append, Ne.symm hx]

/-- The two walks agree on a list which uses retained instructions only. -/
lemma runListK_eq_runListA (α : Site d →₀ ℕ) (κ : KEnv d) (l : List (Site d))
    (h : ∀ y : Site d, ∀ j < l.count y, κ.2 y j = true) :
    runListK nbr α κ l = runListA α κ.1 l :=
  (count_and_run α κ l h).1

/-- Legality with killing outside `D` is legality on `ℤ^d` together with staying in `D`. -/
lemma legalW_iff_legalA (α : Site d →₀ ℕ) (κ : KEnv d) (D : Set (Site d)) (l : List (Site d))
    (h : ∀ y : Site d, ∀ j < l.count y, κ.2 y j = true) :
    LegalW nbr D ∅ α κ l ↔ LegalA α κ.1 l ∧ ∀ y ∈ l, y ∈ D := by
  have hrun : ∀ k, runListK nbr α κ (l.take k) = runListA α κ.1 (l.take k) := fun k =>
    runListK_eq_runListA α κ _ fun y j hj =>
      h y j (lt_of_lt_of_le hj ((List.take_sublist k l).count_le y))
  have h0 : ∀ y : Site d, keepsW (∅ : Set (Site d)) y = 0 := fun y => by simp [keepsW]
  constructor
  · intro hl
    refine ⟨fun k hk => ?_, fun y hy => ?_⟩
    · have := (hl k hk).2
      rwa [h0, hrun] at this
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
      exact (hl k hk).1
  · rintro ⟨h1, h2⟩ k hk
    refine ⟨h2 _ (List.getElem_mem hk), ?_⟩
    rw [h0, hrun]
    exact h1 k hk

lemma visitedA_eq (α : Site d →₀ ℕ) (ω : Env d) :
    VisitedA α ω = VisitedW nbr Set.univ ∅ α (keepAll ω) := by
  have hk : ∀ l : List (Site d), ∀ y : Site d, ∀ j < l.count y, (keepAll ω).2 y j = true :=
    fun _ _ _ _ => rfl
  ext x
  constructor
  · rintro ⟨l, hl, hx⟩
    refine ⟨Set.mem_univ x, l, (legalW_iff_legalA α (keepAll ω) _ l (hk l)).2
      ⟨hl, fun y _ => Set.mem_univ y⟩, ?_⟩
    rwa [runListK_eq_runListA α (keepAll ω) l (hk l)]
  · rintro ⟨-, l, hl, hx⟩
    refine ⟨l, ((legalW_iff_legalA α (keepAll ω) _ l (hk l)).1 hl).1, ?_⟩
    rwa [runListK_eq_runListA α (keepAll ω) l (hk l)] at hx

lemma measurableSet_visitedA (α : Site d →₀ ℕ) (x : Site d) :
    MeasurableSet {ω : Env d | x ∈ VisitedA α ω} := by
  have h := ((MeasWStmt_holds (Site d) d nbr Set.univ ∅ α).2 x).1
  have e : {ω : Env d | x ∈ VisitedA α ω} =
      keepAll ⁻¹' {κ : KEnv d | x ∈ VisitedW nbr Set.univ ∅ α κ} := by
    ext ω
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, visitedA_eq]
  rw [e]
  exact measurable_keepAll h

end ArwHighDim.Seeded.Lower
