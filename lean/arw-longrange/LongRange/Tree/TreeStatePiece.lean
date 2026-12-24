/-
`TreeStatePiece` (line 105): the expected number of vertices of the tree at depth `m` is read off
the state of the root when `m < h`, and is `ν M ^ j W` when `m = h + j`.
-/
import LongRange.Tree.Visits

namespace ArwLongrange.TreeVisits

open ArwLongrange
set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] {𝕜 : Type} [RCLike 𝕜] {h : ℕ}
  {L : (ℕ → TCell G) → ℕ → G → Option Bool} {P : G → ℝ} {s : ℝ} {r p : 𝕜}

/-- The tree at the start: the root alone. -/
def rootTree (b : Bool) (k : Fin 3) : ℕ → TCell G :=
  Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩

lemma rootTree_of_ne (b : Bool) (k : Fin 3) {i : ℕ} (hi : i ≠ 1) :
    (rootTree b k : ℕ → TCell G) i = blank :=
  Function.update_of_ne hi _ _

/-- Visits deeper than the cells on which `g` depends drop out. -/
lemma visitsW_drop (hP : HasSum P 1) {n n' : ℕ} (hn : 1 ≤ n) (hnn : n ≤ n')
    {g : (ℕ → TCell G) → 𝕜} (hg : ∀ T T' : ℕ → TCell G, (∀ u < 2 ^ n, T u = T' u) → g T = g T') :
    visitsW L P s r p (List.range' 2 (2 ^ n' - 2)) g
      = visitsW L P s r p (List.range' 2 (2 ^ n - 2)) g := by
  have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) hn
  have hle : 2 ^ n ≤ 2 ^ n' := Nat.pow_le_pow_right (by omega) hnn
  rw [show 2 ^ n' - 2 = (2 ^ n - 2) + (2 ^ n' - 2 ^ n) by omega, ← List.range'_append_1,
    show 2 + (2 ^ n - 2) = 2 ^ n by omega, visitsW_append]
  congr 1
  funext t
  refine visitsW_of_const hP _ t (g t) fun T e => hg _ _ fun u hu => e u ?_
  rw [List.mem_range'_1]
  omega

/-- Above depth `h` the lookback reads everything. -/
lemma visitsW_back_eq (l : List ℕ) (hl : ∀ m ∈ l, m < 2 ^ h) (g : (ℕ → TCell G) → 𝕜) :
    visitsW (lastBitBack h) P s r p l g = visitsW lastBit P s r p l g := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    have hm := hl m (by simp)
    have e : ∀ (t : ℕ → TCell G) (x : G), lastBitBack h t m x = lastBit t m x := by
      intro t x
      unfold lastBitBack lastBit
      rw [Nat.div_eq_of_lt hm]
      congr 2
      funext j
      refine decide_eq_decide.2 ⟨fun a => ⟨a.1, a.2.1⟩, fun a => ⟨a.1, a.2, ?_⟩⟩
      exact (under_iff le_rfl).2 ⟨j, a.1.1, by simp [sub]⟩
    simp only [visitsW, ih fun a ha => hl a (List.mem_cons_of_mem _ ha)]
    funext t
    simp only [visitW, e]

/-- **The commutation of the visits**: `ν M ^ j f` is the average over the whole tree of the sum of
`f` over the states at depth `j`. -/
theorem nu_iterate (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) (h1 : 1 ≤ h) (j : ℕ)
    (f : TState G h → 𝕜) (hf : IsBdd f) :
    nu P s r p ((meanOp P s r p)^[j] f) = oldSum r none fun a _ => emitSum s p a fun b k =>
      visitsW (lastBitBack h) P s r p (List.range' 2 (2 ^ (h + j) - 2)) (depthSum h j f)
        (rootTree b k) := by
  have h2 : 2 ≤ 2 ^ h := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) h1
  induction j generalizing f with
  | zero =>
    unfold nu rootMean
    congr 1
    funext a _
    congr 1
    funext b k
    have hl : ∀ m ∈ List.range' 2 (2 ^ h - 2), m < 2 ^ h := by
      intro m hm
      rw [List.mem_range'_1] at hm
      omega
    rw [Function.iterate_zero_apply, visits_eq, add_zero, ← visitsW_back_eq _ hl]
    refine visitsW_congr _ _ fun T e => ?_
    have hT : ∀ i < 2, T i = rootTree b k i := fun i hi =>
      e i (by rw [List.mem_range'_1]; omega)
    have hstate : stateAt h 1 T = fun i : Fin (2 ^ h) => T i := by
      funext i
      unfold stateAt
      by_cases h0 : (i : ℕ) = 0
      · rw [h0, hT 0 (by omega), rootTree_of_ne _ _ (by omega)]
        rfl
      by_cases h11 : (i : ℕ) = 1
      · rw [h11, subtree_root, hT 1 (by omega)]
        rfl
      · rw [subtree_two _ _ (by omega), sub]
        simp
    rw [depthSum, show Finset.Ico (2 ^ 0) (2 ^ (0 + 1)) = {1} from rfl, Finset.sum_singleton,
      ite_eq_left (present_one T), hstate]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih _ (isBdd_meanOp hP0 hP hf)]
    congr 1
    funext a _
    congr 1
    funext b k
    have h3 : 2 ≤ 2 ^ (h + j) := h2.trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [show 2 ^ (h + (j + 1)) - 2 = (2 ^ (h + j) - 2) + 2 ^ (h + j) by
        rw [← add_assoc, pow_succ]; omega, ← List.range'_append_1,
      show 2 + (2 ^ (h + j) - 2) = 2 ^ (h + j) by omega, visitsW_append]
    refine visitsW_congr _ _ fun T e => ?_
    rw [add_comm h j] at e h3 ⊢
    refine (step_level hP0 hP h1 hf j T fun i hi => ?_).symm
    rw [e i (by rw [List.mem_range'_1]; omega), rootTree_of_ne _ _ (by omega)]

/-! ## The vertices at depth `h + j` -/

lemma sum_blocks {M : Type*} [AddCommMonoid M] (n j : ℕ) (F : ℕ → M) :
    ∑ u ∈ Finset.Ico (2 ^ (n + j)) (2 ^ (n + j + 1)), F u
      = ∑ v ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          ∑ i ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), F (sub v i) := by
  induction n generalizing F with
  | zero =>
    rw [zero_add]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv1 : 1 ≤ v := Nat.one_le_two_pow.trans (Finset.mem_Ico.1 hv).1
    rw [show Finset.Ico (2 ^ 0) (2 ^ (0 + 1)) = {1} from rfl, Finset.sum_singleton, sub_one hv1]
  | succ n ih =>
    rw [add_right_comm n 1 j, sum_depth_succ (n + j), ih]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_depth_succ n]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun c _ => ?_
    rw [sub_child (Nat.one_le_two_pow.trans (Finset.mem_Ico.1 hi).1) c.isLt]

/-- The pending visits of a state are the vertices of relative depth `h`. -/
lemma frontier_stateAt (h1 : 1 ≤ h) (v : ℕ) (T : ℕ → TCell G) :
    frontier (stateAt h v T)
      = ∑ u ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)), if Present (subtree v T) u then 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  rw [sum_depth_succ n, frontier, add_tsub_cancel_right]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_Ico.1 hi
  have hi1 : 1 ≤ i := Nat.one_le_two_pow.trans hi'.1
  have htree : ∀ u < 2 ^ (n + 1), (stateAt (n + 1) v T).tree u = subtree v T u :=
    fun u hu => dite_eq_left hu
  have hp : Present (stateAt (n + 1) v T).tree i ↔ Present (subtree v T) i :=
    present_congr fun u hu => htree u (by omega)
  simp only [hp, htree i hi'.2, Fin.sum_univ_two, present_child _ hi1 (Fin.isLt _)]
  by_cases hpi : Present (subtree v T) i
  · simp only [hpi, ite_true, true_and, Fin.val_zero, Fin.val_one]
    have := (subtree v T i).kids.isLt
    split_ifs <;> omega
  · simp [hpi]

/-- The number of vertices of depth `m`. -/
def depthCount (m : ℕ) (T : ℕ → TCell G) : ℕ :=
  ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Present T)).card

lemma depthCount_congr {m : ℕ} {T T' : ℕ → TCell G} (e : ∀ u < 2 ^ m, T u = T' u) :
    depthCount m T = depthCount m T' := by
  unfold depthCount
  refine congrArg Finset.card (Finset.filter_congr fun i hi => present_congr fun u hu => e u ?_)
  have := (Finset.mem_Ico.1 hi).2
  rw [pow_succ] at this
  omega

lemma depthSum_Wfun (h1 : 1 ≤ h) (j : ℕ) (T : ℕ → TCell G) :
    depthSum h j Wfun T = (depthCount (h + j) T : 𝕜) := by
  have e : depthCount (h + j) T = ∑ v ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      if Present T v then frontier (stateAt h v T) else 0 := by
    rw [depthCount, Finset.card_filter, sum_blocks]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv1 : 1 ≤ v := Nat.one_le_two_pow.trans (Finset.mem_Ico.1 hv).1
    have hsub : ∀ i ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)),
        (Present T (sub v i) ↔ Present T v ∧ Present (subtree v T) i) := fun i hi =>
      present_sub T hv1 i (Nat.one_le_two_pow.trans (Finset.mem_Ico.1 hi).1)
    rw [Finset.sum_congr rfl fun i hi => if_congr (hsub i hi) rfl rfl]
    by_cases hpv : Present T v
    · simp only [hpv, true_and, ite_true, frontier_stateAt h1]
    · simp [hpv]
  rw [e, depthSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rfl
  · rw [Nat.cast_zero]

lemma isBdd_Wfun : IsBdd (Wfun : TState G h → 𝕜) := by
  refine ⟨((∑ _i ∈ Finset.Ico (2 ^ (h - 1)) (2 ^ h), 2 : ℕ) : ℝ), fun t => ?_⟩
  rw [Wfun, RCLike.norm_natCast, Nat.cast_le]
  refine Finset.sum_le_sum fun i _ => ?_
  have := (t.tree i).kids.isLt
  split_ifs <;> omega

end ArwLongrange.TreeVisits

namespace ArwLongrange

open TreeVisits

/-- **Line 105**: the expected numbers of vertices of the tree, read off the process on states. -/
theorem TreeStatePiece_holds : TreeStatePiece := by
  intro G _ _ P δ hP 𝕜 _ s r p h h1
  have h2 : 2 ≤ 2 ^ h := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) h1
  have hc : ∀ m : ℕ, ∀ T T' : ℕ → TCell G, (∀ u < 2 ^ m, T u = T' u) →
      (depthCount m T : 𝕜) = depthCount m T' := fun m T T' e => by rw [depthCount_congr e]
  refine ⟨fun m hm => ?_, fun j => ?_⟩
  · have hmh : 2 ^ (m + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hm
    have hc' : ∀ T T' : ℕ → TCell G, (∀ u < 2 ^ (m + 1), T u = T' u) →
        (depthCount m T : 𝕜) = depthCount m T' := fun T T' e =>
      hc m T T' fun u hu => e u (hu.trans (Nat.pow_lt_pow_right (by omega) (by omega)))
    have hres : (fun T : ℕ → TCell G =>
          (depthCount m (TState.tree fun i : Fin (2 ^ h) => T i) : 𝕜))
        = fun T => (depthCount m T : 𝕜) := by
      funext T
      refine hc' _ _ fun u hu => ?_
      exact dite_eq_left (hu.trans_le hmh)
    have hl : ∀ a ∈ List.range' 2 (2 ^ (m + 1) - 2), a < 2 ^ h := by
      intro a ha
      rw [List.mem_range'_1] at ha
      omega
    unfold nu rootMean depthMean
    congr 1
    funext a _
    congr 1
    funext b k
    change visits P s r p (List.range' 2 (2 ^ h - 2))
        (fun T => (depthCount m (TState.tree fun i : Fin (2 ^ h) => T i) : 𝕜)) (rootTree b k)
      = visitsBack P s r p h (List.range' 2 (2 ^ (m + 1) - 2))
          (fun T => (depthCount m T : 𝕜)) (rootTree b k)
    rw [visits_eq, visitsBack_eq, hres, visitsW_back_eq _ hl,
      visitsW_drop hP.2.1 (Nat.le_add_left 1 m) hm hc']
  · rw [nu_iterate hP.1 hP.2.1 h1 j _ isBdd_Wfun]
    unfold depthMean
    congr 1
    funext a _
    congr 1
    funext b k
    change _ = visitsBack P s r p h (List.range' 2 (2 ^ (h + j + 1) - 2))
      (fun T => (depthCount (h + j) T : 𝕜)) (rootTree b k)
    rw [visitsBack_eq, visitsW_drop hP.2.1 (n := h + j) (by omega) (Nat.le_succ _) (hc _)]
    congr 1
    funext T
    exact depthSum_Wfun h1 j T

end ArwLongrange
