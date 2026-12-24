/-
`TreeSecondPiece`, the recursion: the closed forms solve the recursion of the states with
lookback `2` up to an error of small mean.
-/
import LongRange.Ident.TreeSecondLast
import LongRange.Tree.OrderPiece
import LongRange.Tree.TreeNewPiece

namespace ArwLongrange.TreeSecond

open ArwLongrange ArwLongrange.TreeVisits ArwLongrange.StageB ArwLongrange.StageB.OrderAux

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] (Q : Par G)

lemma law : IsStepLaw Q.P Q.δ := ⟨Q.hP0, Q.hP, Q.hδ⟩

lemma s_mem : Q.s ∈ Set.Icc (0 : ℝ) 1 := ⟨Q.hs0, Q.hs1⟩

lemma p_mem : Q.p ∈ Set.Icc (0 : ℝ) 1 := ⟨Q.hp0, Q.hp1.trans (by norm_num)⟩

/-! ## Runs of visits -/

/-- The average over the visits of `l`. -/
noncomputable abbrev Par.run (l : List ℕ) (g : (ℕ → TCell G) → ℝ) : (ℕ → TCell G) → ℝ :=
  visits Q.P Q.s Q.s Q.p l g

lemma bdd_run {g : (ℕ → TCell G) → ℝ} (hg : IsBdd g) (l : List ℕ) : IsBdd (Q.run l g) := by
  rw [Par.run, visits_eq]
  exact isBdd_visitsW Q.hP0 Q.hP hg l

lemma run_const (l : List ℕ) (c : ℝ) (t : ℕ → TCell G) : Q.run l (fun _ => c) t = c := by
  rw [Par.run, visits_eq, visitsW_const Q.hP]

lemma run_eq_const {l : List ℕ} {g : (ℕ → TCell G) → ℝ} {t : ℕ → TCell G} {c : ℝ}
    (h : ∀ T, (∀ u ∉ l, T u = t u) → g T = c) : Q.run l g t = c := by
  refine Eq.trans ?_ (run_const Q l c t)
  rw [Par.run, Par.run, visits_eq, visits_eq]
  exact visitsW_congr _ _ h

lemma run_add {g g' : (ℕ → TCell G) → ℝ} (hg : IsBdd g) (hg' : IsBdd g') (l : List ℕ) :
    Q.run l (fun T => g T + g' T) = fun T => Q.run l g T + Q.run l g' T := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext T
    show Q.vis m (Q.run l fun T => g T + g' T) T = _
    rw [ih]
    exact vis_add Q (bdd_run Q hg l) (bdd_run Q hg' l) T m

lemma av_smul (o : Option Bool) (c : ℝ) (F : Bool → Bool → Fin 3 → ℝ) :
    Q.av o (fun b n k => c * F b n k) = c * Q.av o F := by
  have e : ∀ (a : Bool) (H : Bool → Fin 3 → ℝ),
      emitSum Q.s Q.p a (fun b k => c * H b k) = c * emitSum Q.s Q.p a H := fun a H => by
    simp only [emitSum, Finset.mul_sum, mul_left_comm]
  simp only [av_eq]
  cases o <;> simp only [e]
  ring

lemma run_smul (c : ℝ) (g : (ℕ → TCell G) → ℝ) (l : List ℕ) :
    Q.run l (fun T => c * g T) = fun T => c * Q.run l g T := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext T
    show Q.vis m (Q.run l fun T => c * g T) T = c * Q.vis m (Q.run l g) T
    rw [ih]
    by_cases hm : Present T m
    · simp only [vis_present Q hm, av_smul, mul_left_comm (Q.P _), tsum_mul_left]
    · simp only [vis_absent Q hm]

lemma run_mono {g g' : (ℕ → TCell G) → ℝ} (hg : IsBdd g) (hg' : IsBdd g') {l : List ℕ}
    {t : ℕ → TCell G} (h : ∀ T, (∀ u ∉ l, T u = t u) → g T ≤ g' T) : Q.run l g t ≤ Q.run l g' t := by
  obtain ⟨B, hB⟩ := hg
  obtain ⟨B', hB'⟩ := hg'
  have e : Q.run l g t = Q.run l (fun T => min (g T) (g' T)) t := by
    rw [Par.run, Par.run, visits_eq, visits_eq]
    exact visitsW_congr _ _ fun T hT => (min_eq_left (h T hT)).symm
  rw [e]
  exact visits_mono (law Q) (s_mem Q) (s_mem Q) (p_mem Q) l (B := max B B')
    (fun T => abs_min_le_max_abs_abs.trans (max_le_max (hB T) (hB' T)))
    (fun T => (hB' T).trans (le_max_right _ _)) (fun T => min_le_right _ _) t

/-! ## The operator and the law of the root -/

noncomputable abbrev Par.M : (TState G 2 → ℝ) → TState G 2 → ℝ := meanOp Q.P Q.s Q.s Q.p

/-- `ν M ^ n`. -/
noncomputable def Par.L (n : ℕ) (f : TState G 2 → ℝ) : ℝ := nu Q.P Q.s Q.s Q.p (Q.M^[n] f)

lemma bdd_M {f : TState G 2 → ℝ} (hf : IsBdd f) : IsBdd (Q.M f) := isBdd_meanOp Q.hP0 Q.hP hf

lemma M_eq (f : TState G 2 → ℝ) (t : TState G 2) :
    Q.M f t = Q.run [4, 5, 6, 7] (childSum 2 f) t.tree := rfl

lemma nu_eq (f : TState G 2 → ℝ) : nu Q.P Q.s Q.s Q.p f
    = Q.av none fun b _ k => Q.run [2, 3] (fun T => f fun i => T i) (rootTree b k) := rfl

/-! ## The bits which the visits read -/

lemma lastBit_succ (t : ℕ → TCell G) (m : ℕ) (x : G) :
    lastBit t (m + 1) x = if Present t m ∧ posOf t m = x then some (t m).bit else lastBit t m x := by
  unfold lastBit
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.find?_cons]
  by_cases h : Present t m ∧ posOf t m = x <;> simp [h]

lemma lastBit_one (t : ℕ → TCell G) (x : G) : lastBit t 1 x = none := by
  rw [lastBit_succ t 0, ite_eq_right fun h => absurd h.1.1 (by omega)]
  rfl

lemma lastBit_update (t : ℕ → TCell G) {m : ℕ} (c : TCell G) (x : G) :
    ∀ n ≤ m, lastBit (Function.update t m c) n x = lastBit t n x := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro hn
    have e : Function.update t m c n = t n := Function.update_of_ne (by omega) _ _
    by_cases h0 : n = 0
    · rw [h0, lastBit_one, lastBit_one]
    rw [lastBit_succ, lastBit_succ, ih (by omega), e]
    simp only [present_update t c (show n < 2 * m by omega), posOf_update t c (show n < m by omega)]

/-! ## The error of the closed forms -/

noncomputable def Par.V (t : TState G 2) : ℝ := Q.kidSum 1 t.tree

noncomputable def Par.env (t : TState G 2) : ℝ := Q.envKid 1 t.tree

lemma child_tree (T : ℕ → TCell G) (j : Fin 2) :
    (childState 2 T j).tree 1 = { T (2 + j) with step := 0 }
      ∧ (childState 2 T j).tree 2 = T (2 * (2 + j))
      ∧ (childState 2 T j).tree 3 = T (2 * (2 + j) + 1) := by
  revert j
  exact Fin.forall_fin_two.2 ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

lemma run_kids {f : TState G 2 → ℝ} (hf : IsBdd f) (t : ℕ → TCell G) :
    Q.run [4, 5, 6, 7] (childSum 2 f) t = ∑ j : Fin 2,
      if (j : ℕ) < ((t 1).kids : ℕ) then
        Q.run [4, 5, 6, 7] (fun T => f (childState 2 T j)) t else 0 := by
  obtain ⟨B, hB⟩ := hf
  have hb : ∀ j : Fin 2, IsBdd fun T => if (j : ℕ) < ((t 1).kids : ℕ) then
      f (childState 2 T j) else 0 := fun _ => isBdd_ite ⟨B, fun _ => hB _⟩ isBdd_zero
  have e : Q.run [4, 5, 6, 7] (childSum 2 f) t = Q.run [4, 5, 6, 7] (fun T => ∑ j : Fin 2,
      if (j : ℕ) < ((t 1).kids : ℕ) then f (childState 2 T j) else 0) t := by
    rw [Par.run, Par.run, visits_eq, visits_eq]
    refine visitsW_congr _ _ fun T hT => ?_
    unfold childSum
    rw [hT 1 (by decide)]
  rw [e, Par.run, visits_eq, visitsW_sum Q.hP0 Q.hP _ fun j _ => hb j]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Par.run, visits_eq]
  · rw [visitsW_const Q.hP]

lemma res_first (t : ℕ → TCell G) (hk : 0 < ((t 1).kids : ℕ)) :
    |Q.run [4, 5, 6, 7] (Q.kidSum 2) t
        - Q.Z (t 2).step (t 1).bit (t 2).bit ((t 2).kids : ℕ)|
      ≤ 40 * Q.P (if Present t 3 then (t 3).step - (t 2).step else 0)
        + 7 * Q.δ * Q.P (t 2).step + 3 * Q.pi * Q.δ := by
  have h2 : Present t 2 := (present_child t le_rfl (c := 0) (by norm_num)).2 ⟨present_one t, hk⟩
  have p2 : posOf t 2 = (t 2).step := by
    rw [posOf_child t le_rfl (c := 0) (by norm_num), posOf_one, zero_add]
  have p3 : posOf t 3 = (t 3).step := by
    rw [posOf_child t le_rfl (c := 1) (by norm_num), posOf_one, zero_add]
  have hkeep : ∀ m, m = 6 ∨ m = 7 → Q.vis m (Q.kidSum 2) = Q.kidSum 2 := fun m hm => by
    funext T
    refine vis_keep Q fun c => ?_
    simp only [Par.kidSum]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have e : Q.run [4, 5, 6, 7] (Q.kidSum 2) t = Q.vis 4 (Q.vis 5 (Q.kidSum 2)) t := by
    show Q.vis 4 (Q.vis 5 (Q.vis 6 (Q.vis 7 (Q.kidSum 2)))) t = _
    rw [hkeep 7 (Or.inr rfl), hkeep 6 (Or.inl rfl)]
  set z := if Present t 3 then (t 3).step - (t 2).step else 0 with hz
  have H0 : ∀ x, x ≠ z → x ≠ 0 →
      lastBit t 4 (posOf t 2 + x) = if x = -(posOf t 2) then some (t 1).bit else none := by
    intro x h1 h0
    have c3 : ¬(Present t 3 ∧ posOf t 3 = posOf t 2 + x) := fun ⟨hp, he⟩ => h1 <| by
      rw [hz, ite_eq_left hp, ← p3, ← p2]
      exact eq_sub_of_add_eq' he.symm
    have c2 : ¬(Present t 2 ∧ posOf t 2 = posOf t 2 + x) := fun ⟨_, he⟩ => h0 (left_eq_add.1 he)
    have c1 : (Present t 1 ∧ posOf t 1 = posOf t 2 + x) ↔ x = -(posOf t 2) := by
      rw [posOf_one, eq_comm, add_eq_zero_iff_eq_neg']
      exact and_iff_right (present_one t)
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, lastBit_succ, lastBit_succ, lastBit_succ,
      lastBit_one, ite_eq_right c3, ite_eq_right c2]
    simp only [c1]
  have H := pair_bound Q t (v := 2) (by norm_num) h2 (t 1).bit z 0 0
    (fun _ x h1 _ _ h0 => H0 x h1 h0) fun hk2 c x h1 _ _ h0 => by
      have q2 : posOf (Function.update t 4 c) 2 = posOf t 2 := posOf_update t c (by norm_num)
      have h4 : Present (Function.update t 4 c) 4 := by
        rw [present_update t c (by norm_num), present_child t (v := 2) (c := 0) (by norm_num)
          (by norm_num)]
        exact ⟨h2, by omega⟩
      have q4 : posOf (Function.update t 4 c) 4 = posOf t 2 + c.step := by
        rw [posOf_child _ (v := 2) (c := 0) (by norm_num) (by norm_num), q2]
        simp
      show lastBit (Function.update t 4 c) (4 + 1) (posOf (Function.update t 4 c) 2 + x) = _
      rw [lastBit_succ, q2, q4, lastBit_update t c _ 4 le_rfl, H0 x h1 h0, Function.update_self]
      simp only [h4, true_and, add_right_inj, eq_comm (a := c.step)]
  rw [e]
  simp only [Q.hz, add_zero, p2] at H
  exact H

lemma vis_q {t T : ℕ → TCell G} {m : ℕ} (h : Present T m ↔ Present t m) (u : G) :
    Q.vis m (fun S => if Present t m then Q.P ((S m).step + u) else 0) T
      = if Present t m then Q.q u else 0 := by
  by_cases hp : Present t m
  · simp only [ite_eq_left hp]
    rw [vis_step Q (h.2 hp) (f := fun x => Q.P (x + u)) fun x b n k => by simp]
    rfl
  · simp only [ite_eq_right hp]
    exact vis_const Q m 0 T

lemma res_second (t : ℕ → TCell G) (hk : 1 < ((t 1).kids : ℕ)) :
    |Q.run [4, 5, 6, 7] (Q.kidSum 3) t
        - Q.Z (t 3).step (t 1).bit (t 3).bit ((t 3).kids : ℕ)|
      ≤ 40 * Q.P ((t 2).step - (t 3).step) + 80 * Q.q ((t 2).step - (t 3).step)
        + 7 * Q.δ * Q.P (t 3).step + 3 * Q.pi * Q.δ := by
  have h3 : Present t 3 := (present_child t le_rfl (c := 1) (by norm_num)).2 ⟨present_one t, hk⟩
  have p2 : posOf t 2 = (t 2).step := by
    rw [posOf_child t le_rfl (c := 0) (by norm_num), posOf_one, zero_add]
  have p3 : posOf t 3 = (t 3).step := by
    rw [posOf_child t le_rfl (c := 1) (by norm_num), posOf_one, zero_add]
  set u := (t 2).step - (t 3).step with hu
  set X := Q.vis 6 (Q.vis 7 (Q.kidSum 3)) with hX
  set Z := Q.Z (t 3).step (t 1).bit (t 3).bit ((t 3).kids : ℕ) with hZ
  set c0 := 40 * Q.P u + 7 * Q.δ * Q.P (t 3).step + 3 * Q.pi * Q.δ with hc0
  set h4 : (ℕ → TCell G) → ℝ := fun S => if Present t 4 then Q.P ((S 4).step + u) else 0 with e4
  set h5 : (ℕ → TCell G) → ℝ := fun S => if Present t 5 then Q.P ((S 5).step + u) else 0 with e5
  have bP : ∀ m, IsBdd fun S : ℕ → TCell G => if Present t m then Q.P ((S m).step + u) else 0 :=
    fun m => by
      refine ⟨1, fun S => ?_⟩
      rw [Real.norm_eq_abs]
      split_ifs
      · exact abs_P Q _
      · simp
  have b4 : IsBdd h4 := bP 4
  have b5 : IsBdd h5 := bP 5
  have bX : IsBdd X := bdd_vis Q (bdd_vis Q (bdd_kidSum Q 3) 7) 6
  have bc : ∀ c : ℝ, IsBdd fun _ : ℕ → TCell G => c := fun c => ⟨‖c‖, fun _ => le_rfl⟩
  have badd : ∀ {g g' : (ℕ → TCell G) → ℝ}, IsBdd g → IsBdd g' → IsBdd fun S => g S + g' S :=
    fun ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨B + B', fun S => (norm_add_le _ _).trans (add_le_add (hB S) (hB' S))⟩
  have bsm : ∀ {g : (ℕ → TCell G) → ℝ} (c : ℝ), IsBdd g → IsBdd fun S => c * g S :=
    fun c ⟨B, hB⟩ => ⟨‖c‖ * B, fun S => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hB S) (norm_nonneg _))⟩
  set B : (ℕ → TCell G) → ℝ := fun S => c0 + (40 * h4 S + 40 * h5 S) with eB
  have bB : IsBdd B := badd (bc c0) (badd (bsm 40 b4) (bsm 40 b5))
  have hXB : ∀ T : ℕ → TCell G, (∀ i ∉ [4, 5], T i = t i) → |X T - Z| ≤ B T := by
    intro T hT
    have c1 : T 1 = t 1 := hT 1 (by decide)
    have c2 : T 2 = t 2 := hT 2 (by decide)
    have c3 : T 3 = t 3 := hT 3 (by decide)
    have low : ∀ i ≤ 3, T i = t i := fun i hi => hT i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
    have P3 : Present T 3 := (present_congr fun i hi => low i (by omega)).2 h3
    have P4 : Present T 4 ↔ Present t 4 := present_congr fun i hi => low i (by omega)
    have P5 : Present T 5 ↔ Present t 5 := present_congr fun i hi => low i (by omega)
    have q2 : posOf T 2 = (t 2).step := by
      rw [posOf_child T le_rfl (c := 0) (by norm_num), posOf_one, zero_add]
      exact congrArg _ c2
    have q3 : posOf T 3 = (t 3).step := by
      rw [posOf_child T le_rfl (c := 1) (by norm_num), posOf_one, zero_add]
      exact congrArg _ c3
    have q4 : posOf T 4 = (t 2).step + (T 4).step := by
      rw [posOf_child T (v := 2) (c := 0) (by norm_num) (by norm_num), q2]
    have q5 : posOf T 5 = (t 2).step + (T 5).step := by
      rw [posOf_child T (v := 2) (c := 1) (by norm_num) (by norm_num), q2]
    set z2 := if Present T 4 then (t 2).step + (T 4).step - (t 3).step else 0 with hz2
    set z3 := if Present T 5 then (t 2).step + (T 5).step - (t 3).step else 0 with hz3
    have H0 : ∀ x, x ≠ u → x ≠ z2 → x ≠ z3 → x ≠ 0 →
        lastBit T 6 (posOf T 3 + x) = if x = -(posOf T 3) then some (t 1).bit else none := by
      intro x h1 h2' h3' h0
      have d5 : ¬(Present T 5 ∧ posOf T 5 = posOf T 3 + x) := fun ⟨hp, he⟩ => h3' <| by
        rw [hz3, ite_eq_left hp, ← q5, ← q3]
        exact eq_sub_of_add_eq' he.symm
      have d4 : ¬(Present T 4 ∧ posOf T 4 = posOf T 3 + x) := fun ⟨hp, he⟩ => h2' <| by
        rw [hz2, ite_eq_left hp, ← q4, ← q3]
        exact eq_sub_of_add_eq' he.symm
      have d3 : ¬(Present T 3 ∧ posOf T 3 = posOf T 3 + x) := fun ⟨_, he⟩ => h0 (left_eq_add.1 he)
      have d2 : ¬(Present T 2 ∧ posOf T 2 = posOf T 3 + x) := fun ⟨_, he⟩ => h1 <| by
        rw [hu, ← q2, ← q3]
        exact eq_sub_of_add_eq' he.symm
      have d1 : (Present T 1 ∧ posOf T 1 = posOf T 3 + x) ↔ x = -(posOf T 3) := by
        rw [posOf_one, eq_comm, add_eq_zero_iff_eq_neg']
        exact and_iff_right (present_one T)
      rw [show (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 from rfl, lastBit_succ, lastBit_succ, lastBit_succ,
        lastBit_succ, lastBit_succ, lastBit_one, ite_eq_right d5, ite_eq_right d4,
        ite_eq_right d3, ite_eq_right d2]
      simp only [d1, c1]
    have H := pair_bound Q T (v := 3) (by norm_num) P3 (t 1).bit u z2 z3
      (fun _ x h1 h2' h3' h0 => H0 x h1 h2' h3' h0) fun hk2 c x h1 h2' h3' h0 => by
        have r3 : posOf (Function.update T 6 c) 3 = posOf T 3 := posOf_update T c (by norm_num)
        have h6 : Present (Function.update T 6 c) 6 := by
          rw [present_update T c (by norm_num), present_child T (v := 3) (c := 0) (by norm_num)
            (by norm_num)]
          exact ⟨P3, by omega⟩
        have r6 : posOf (Function.update T 6 c) 6 = posOf T 3 + c.step := by
          rw [posOf_child _ (v := 3) (c := 0) (by norm_num) (by norm_num), r3]
          simp
        show lastBit (Function.update T 6 c) (6 + 1) (posOf (Function.update T 6 c) 3 + x) = _
        rw [lastBit_succ, r3, r6, lastBit_update T c _ 6 le_rfl, H0 x h1 h2' h3' h0,
          Function.update_self]
        simp only [h6, true_and, add_right_inj, eq_comm (a := c.step)]
    have f4 : Q.P z2 = h4 T := by
      simp only [hz2, e4, P4, apply_ite Q.P, Q.hz, hu]
      congr 2
      abel
    have f5 : Q.P z3 = h5 T := by
      simp only [hz3, e5, P5, apply_ite Q.P, Q.hz, hu]
      congr 2
      abel
    rw [q3, c3] at H
    refine H.trans_eq ?_
    rw [f4, f5]
    simp only [eB, hc0]
    ring
  have hB : Q.run [4, 5] B t ≤ c0 + 80 * Q.q u := by
    have m4 : Q.run [4, 5] h4 t ≤ Q.q u := by
      have k5 : Q.vis 5 h4 = h4 := funext fun T => vis_keep Q fun c => by
        simp only [e4, Function.update_of_ne (show (4 : ℕ) ≠ 5 by norm_num)]
      show Q.vis 4 (Q.vis 5 h4) t ≤ _
      rw [k5, e4, vis_q Q Iff.rfl]
      split_ifs; exacts [le_rfl, q_nonneg Q _]
    have m5 : Q.run [4, 5] h5 t ≤ Q.q u := by
      have k5 : ∀ c, Q.vis 5 h5 (Function.update t 4 c) = if Present t 5 then Q.q u else 0 :=
        fun c => vis_q Q (present_update t c (by norm_num)) u
      have k0 : Q.vis 5 h5 t = if Present t 5 then Q.q u else 0 := vis_q Q Iff.rfl u
      show Q.vis 4 (Q.vis 5 h5) t ≤ _
      rw [vis_keep Q fun c => (k5 c).trans k0.symm, k0]
      split_ifs; exacts [le_rfl, q_nonneg Q _]
    rw [eB, run_add Q (bc c0) (badd (bsm 40 b4) (bsm 40 b5)), run_add Q (bsm 40 b4) (bsm 40 b5),
      run_smul, run_smul]
    simp only [run_const]
    linarith
  have up : Q.run [4, 5] X t ≤ Q.run [4, 5] (fun T => Z + B T) t :=
    run_mono Q bX (badd (bc Z) bB) fun T hT => by linarith [(abs_le.1 (hXB T hT)).2]
  have lo : Q.run [4, 5] (fun _ => Z) t ≤ Q.run [4, 5] (fun T => X T + B T) t :=
    run_mono Q (bc Z) (badd bX bB) fun T hT => by linarith [(abs_le.1 (hXB T hT)).1]
  rw [run_add Q (bc Z) bB] at up
  rw [run_add Q bX bB] at lo
  simp only [run_const] at up lo
  show |Q.run [4, 5] X t - Z| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-! ## The recursion on states -/

lemma bdd_V : IsBdd (Q.V) := by
  obtain ⟨B, hB⟩ := bdd_kidSum Q 1
  exact ⟨B, fun _ => hB _⟩

lemma bdd_env : IsBdd (Q.env) := by
  obtain ⟨B, hB⟩ := bdd_envKid Q 1
  exact ⟨B, fun _ => hB _⟩

lemma bdd_G : IsBdd fun t => Ffun t + Q.V t := by
  obtain ⟨B, hB⟩ := bdd_V Q
  obtain ⟨B', hB'⟩ := (isBdd_Ffun : IsBdd (Ffun : TState G 2 → ℝ))
  exact ⟨B' + B, fun t => (norm_add_le _ _).trans (add_le_add (hB' t) (hB t))⟩

lemma q_neg (u : G) : Q.q (-u) = Q.q u := by
  unfold Par.q
  rw [← (Equiv.addRight u).tsum_eq]
  exact tsum_congr fun x => by simp [mul_comm]

lemma res_le (t : TState G 2) : |Q.M (fun u => Ffun u + Q.V u) t - Q.V t| ≤ Q.env t := by
  set τ := t.tree with hτ
  have E : ∀ j : Fin 2, Q.run [4, 5, 6, 7]
        (fun T => Ffun (childState 2 T j) + Q.V (childState 2 T j)) τ
      = (if (τ (2 + j)).new then 1 else 0) + Q.run [4, 5, 6, 7] (Q.kidSum (2 + j)) τ := by
    intro j
    have e : (fun T => Ffun (childState 2 T j) + Q.V (childState 2 T j))
        = fun T : ℕ → TCell G => (if (T (2 + j)).new then 1 else 0) + Q.kidSum (2 + j) T := by
      funext T
      obtain ⟨e1, e2, e3⟩ := child_tree T j
      simp only [Ffun, Par.V, Par.kidSum, e1, e2, e3, mul_one]
    have bn : IsBdd fun T : ℕ → TCell G => if (T (2 + j)).new then (1 : ℝ) else 0 :=
      ⟨1, fun T => by dsimp only; split_ifs <;> simp⟩
    rw [e, run_add Q bn (bdd_kidSum Q _)]
    refine congrArg (· + _) (run_eq_const Q fun T hT => ?_)
    rw [hT (2 + j) (by
      have := j.isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)]
  have hsum : Q.M (fun u => Ffun u + Q.V u) t - Q.V t
      = (if 0 < ((τ 1).kids : ℕ) then Q.run [4, 5, 6, 7] (Q.kidSum 2) τ
            - Q.Z (τ 2).step (τ 1).bit (τ 2).bit ((τ 2).kids : ℕ) else 0)
        + (if 1 < ((τ 1).kids : ℕ) then Q.run [4, 5, 6, 7] (Q.kidSum 3) τ
            - Q.Z (τ 3).step (τ 1).bit (τ 3).bit ((τ 3).kids : ℕ) else 0) := by
    have eV : Q.V t = (if 0 < ((τ 1).kids : ℕ) then Q.W (τ 1).bit (τ 2) else 0)
        + (if 1 < ((τ 1).kids : ℕ) then Q.W (τ 1).bit (τ 3) else 0) := rfl
    have eW : ∀ c : TCell G, Q.W (τ 1).bit c
        = (if c.new then 1 else 0) + Q.Z c.step (τ 1).bit c.bit (c.kids : ℕ) := fun c => by
      simp only [Par.W, Par.Z]
      ring
    rw [M_eq, ← hτ, run_kids Q (bdd_G Q), Fin.sum_univ_two, E 0, E 1, eV, eW, eW]
    simp only [Fin.val_zero, Fin.val_one, add_zero, show 2 + 1 = 3 from rfl]
    split_ifs <;> ring
  have henv : Q.env t = Q.envKid 1 τ := rfl
  have hpd : 0 ≤ Q.pi * Q.δ := mul_nonneg (pi_nonneg Q) (delta_nonneg Q)
  have hdP : ∀ x, 0 ≤ Q.δ * Q.P x := fun x => mul_nonneg (delta_nonneg Q) (Q.hP0 x)
  rw [hsum, henv, Par.envKid]
  refine (abs_add_le _ _).trans ?_
  have hk3 := (τ 1).kids.isLt
  obtain hk | hk | hk : ((τ 1).kids : ℕ) = 0 ∨ ((τ 1).kids : ℕ) = 1 ∨ ((τ 1).kids : ℕ) = 2 := by
    omega
  · simp [hk]
  · have h := res_first Q τ (by omega)
    have h3 : ¬Present τ 3 := by
      rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, present_child τ le_rfl (by norm_num)]
      omega
    rw [ite_eq_right h3, Q.hz] at h
    simp only [hk, show 2 * 1 = 2 from rfl, Nat.not_lt.2 le_rfl, show (0 : ℕ) < 1 by norm_num,
      show ¬2 ≤ 1 by norm_num, le_rfl, ite_true, ite_false, abs_zero, add_zero]
    linarith
  · have h := res_first Q τ (by omega)
    have h' := res_second Q τ (by omega)
    have h3 : Present τ 3 :=
      (present_child τ le_rfl (c := 1) (by norm_num)).2 ⟨present_one τ, by omega⟩
    rw [ite_eq_left h3, show (τ 3).step - (τ 2).step = -((τ 2).step - (τ 3).step) by abel,
      Q.hsym] at h
    rw [show (τ (2 * 1 + 1)).step - (τ (2 * 1)).step = -((τ 2).step - (τ 3).step) by
      rw [neg_sub], q_neg]
    simp only [hk, show 2 * 1 = 2 from rfl, show 2 + 1 = 3 from rfl, show (0 : ℕ) < 2 by norm_num,
      show (1 : ℕ) < 2 by norm_num, show 1 ≤ 2 by norm_num, le_rfl, ite_true]
    linarith

/-! ## The value at the root and the mean of the error -/

lemma root_V : |nu Q.P Q.s Q.s Q.p (fun t : TState G 2 => Ffun t + Q.V t) - (Q.d + Q.pi * Q.cst)|
    ≤ 3 * Q.pi * Q.δ := by
  have e0 : Q.av none (fun b _ k => Q.W true ⟨0, b, true, k⟩) = Q.d + Q.pi * Q.cst := by
    have h := av_none Q true (0 : G)
    rw [Q.hz, mul_zero, zero_mul, add_zero] at h
    exact h
  rw [nu_eq, ← e0]
  refine av_abs_sub Q _ fun b _ k => ?_
  set τ : ℕ → TCell G := rootTree b k with hτ
  have τ1 : τ 1 = ⟨0, b, true, k⟩ := Function.update_self _ _ _
  have e : (fun T : ℕ → TCell G => (Ffun (fun i : Fin (2 ^ 2) => T i) : ℝ) + Q.V fun i => T i)
      = fun T => (if (T 1).new then 1 else 0) + Q.kidSum 1 T := rfl
  have bn : IsBdd fun T : ℕ → TCell G => if (T 1).new then (1 : ℝ) else 0 :=
    ⟨1, fun T => by dsimp only; split_ifs <;> simp⟩
  have e1 : Q.run [2, 3] (fun T => if (T 1).new then (1 : ℝ) else 0) τ = 1 :=
    run_eq_const Q fun T hT => by rw [hT 1 (by decide), τ1]; rfl
  have H0 : ∀ x : G, x ≠ 0 → lastBit τ 2 (posOf τ 1 + x) = if x = -(posOf τ 1) then some b else none :=
    fun x h0 => by
      rw [posOf_one, zero_add, neg_zero, ite_eq_right h0, show (2 : ℕ) = 1 + 1 from rfl,
        lastBit_succ, lastBit_one, posOf_one, ite_eq_right fun h => h0 h.2.symm]
  have H := pair_bound Q τ (v := 1) le_rfl (present_one τ) b 0 0 0
    (fun _ x _ _ _ h0 => H0 x h0) fun hk2 c x _ _ _ h0 => by
      have h2 : Present (Function.update τ 2 c) 2 := by
        rw [present_update τ c (by norm_num), show (2 : ℕ) = 2 * 1 + 0 from rfl,
          present_child τ le_rfl (by norm_num)]
        exact ⟨present_one τ, by omega⟩
      have q1 : posOf (Function.update τ 2 c) 1 = 0 := posOf_one _
      have q2 : posOf (Function.update τ 2 c) 2 = c.step := by
        rw [show (2 : ℕ) = 2 * 1 + 0 from rfl, posOf_child _ le_rfl (by norm_num), posOf_one,
          zero_add, Function.update_self]
      show lastBit (Function.update τ 2 c) (2 + 1) (posOf (Function.update τ 2 c) 1 + x) = _
      rw [lastBit_succ, q1, q2, zero_add, lastBit_update τ c _ 2 le_rfl, posOf_one, neg_zero,
        ite_eq_right h0, Function.update_self]
      have H0' := H0 x h0
      rw [posOf_one, zero_add, neg_zero, ite_eq_right h0] at H0'
      simp only [h2, true_and, H0', eq_comm (a := c.step)]
  have eZ : Q.W true ⟨0, b, true, k⟩ = 1 + Q.Z (posOf τ 1) b (τ 1).bit ((τ 1).kids : ℕ) := by
    rw [posOf_one, τ1]
    simp only [Par.W, Par.Z, Q.hz, zero_mul, add_zero, ite_true]
    ring
  rw [e, run_add Q bn (bdd_kidSum Q 1), eZ]
  simp only [e1, add_sub_add_left_eq_sub]
  simp only [Q.hz, posOf_one, add_zero, mul_zero] at H
  rw [posOf_one]
  exact H.trans_eq (zero_add _)

lemma conv_three (a : G) : convPow Q.P 3 a = ∑' x, Q.P x * Q.q (x - a) :=
  tsum_congr fun x => by rw [← q_conv, neg_sub]

lemma M_env {κ : ℝ} (h3 : ∀ a, convPow Q.P 3 a ≤ κ) (t : TState G 2) :
    Q.M Q.env t ≤ (20 * Q.pi * Q.δ + 160 * κ) * Q.M (fun _ => 1) t := by
  set K := 20 * Q.pi * Q.δ + 160 * κ with hK
  have hq1 : ∀ a : G, (∑' x, Q.P x * Q.q (x - a)) ≤ κ := fun a => conv_three Q a ▸ h3 a
  have hq0 : (∑' x, Q.P x * Q.q x) ≤ κ := by simpa using hq1 0
  have b1 : IsBdd fun _ : TState G 2 => (1 : ℝ) := ⟨1, fun _ => norm_one.le⟩
  rw [M_eq, M_eq, run_kids Q (bdd_env Q), run_kids Q b1, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  swap
  · rw [mul_zero]
  rw [run_const, mul_one]
  set τ := t.tree with hτ
  have e : (fun T => Q.env (childState 2 T j)) = Q.envKid (2 + j) := by
    funext T
    obtain ⟨e1, e2, e3⟩ := child_tree T j
    simp only [Par.env, Par.envKid, e1, e2, e3, mul_one]
  rw [e]
  have hv : Present τ (2 + j) := (present_child τ le_rfl j.isLt).2 ⟨present_one τ, hj⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have hkeep : ∀ m, m = 6 ∨ m = 7 → Q.vis m (Q.envKid 2) = Q.envKid 2 := fun m hm => by
      funext T
      refine vis_keep Q fun c => ?_
      simp only [Par.envKid]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    show Q.vis 4 (Q.vis 5 (Q.vis 6 (Q.vis 7 (Q.envKid 2)))) τ ≤ K
    rw [hkeep 7 (Or.inr rfl), hkeep 6 (Or.inl rfl)]
    exact envKid_mean Q hq0 hq1 (v := 2) (by norm_num) hv
  · show Q.run [4, 5] (Q.vis 6 (Q.vis 7 (Q.envKid 3))) τ ≤ K
    refine (run_mono Q (g' := fun _ => K) (bdd_vis Q (bdd_vis Q (bdd_envKid Q 3) 7) 6)
      ⟨‖K‖, fun _ => le_rfl⟩ fun T hT => ?_).trans_eq (run_const Q _ _ _)
    have P3 : Present T 3 := (present_congr fun i hi => hT i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)).2 hv
    exact envKid_mean Q hq0 hq1 (v := 3) (by norm_num) P3

end ArwLongrange.TreeSecond
