/-
For `MomentPiece`, first part: the tree at retention `1` as a sum over the steps of its vertices.
For fixed steps, the visits depend only on which vertices are at the same position, and they are
polynomials in `r`.
-/
import LongRange.StageBTree
import LongRange.Tree.Visits

namespace ArwLongrange.StageB

open ArwLongrange TreeVisits

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {s : ℝ} {r : ℂ} {P : G → ℝ}

/-! ## Visits with given steps -/

/-- The visit to vertex `q.1` when its step is `q.2`, at retention `1`. -/
noncomputable def visitD (h : ℕ) (s : ℝ) (r : ℂ) (q : ℕ × G) (g : (ℕ → TCell G) → ℂ)
    (t : ℕ → TCell G) : ℂ :=
  if Present t q.1 then
    oldSum r (lastBitBack h t q.1 (posOf t (q.1 / 2) + q.2)) fun a n =>
      emitSum s 1 a fun b k => g (Function.update t q.1 ⟨q.2, b, n, k⟩)
  else g t

/-- The visits of a list, with the steps given. -/
noncomputable def visitsD (h : ℕ) (s : ℝ) (r : ℂ) :
    List (ℕ × G) → ((ℕ → TCell G) → ℂ) → (ℕ → TCell G) → ℂ
  | [], g => g
  | q :: l, g => visitD h s r q (visitsD h s r l g)

/-- The probability of the steps `x`. -/
noncomputable def stepWt {n : ℕ} (P : G → ℝ) (x : Fin n → G) : ℂ := ∏ i, (P (x i) : ℂ)

lemma hasSum_prod_steps (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) :
    ∀ n : ℕ, HasSum (fun x : Fin n → G => ∏ i, P (x i)) 1 := by
  intro n
  induction n with
  | zero =>
    have h0 := hasSum_fintype fun x : Fin 0 → G => ∏ i, P (x i)
    simp at h0 ⊢
  | succ n ih =>
    refine (Equiv.hasSum_iff (Fin.consEquiv fun _ : Fin (n + 1) => G)).1 ?_
    have hq0 : (0 : (Fin n → G) → ℝ) ≤ fun x => ∏ i, P (x i) :=
      fun x => Finset.prod_nonneg fun i _ => hP0 _
    have hs := Summable.mul_of_nonneg (f := P) (g := fun x : Fin n → G => ∏ i, P (x i))
      hP.summable ih.summable (show (0 : G → ℝ) ≤ P from hP0) hq0
    have e : (fun x : Fin (n + 1) → G => ∏ i, P (x i)) ∘ (Fin.consEquiv fun _ : Fin (n + 1) => G)
        = fun z : G × (Fin n → G) => P z.1 * ∏ i, P (z.2 i) := by
      funext z
      change ∏ i, P ((Fin.cons z.1 z.2 : Fin (n + 1) → G) i) = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [e]
    simpa using hP.mul ih hs

lemma summable_norm_stepWt (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) (n : ℕ) :
    Summable fun x : Fin n → G => ‖stepWt P x‖ := by
  refine (hasSum_prod_steps hP0 hP n).summable.congr fun x => ?_
  rw [stepWt, norm_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hP0 _)]

lemma norm_visitsD_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : List (ℕ × G)) (g : (ℕ → TCell G) → ℂ) (B : ℝ),
    (∀ t, ‖g t‖ ≤ B) → ∀ t, ‖visitsD h s r l g t‖ ≤ C ^ l.length * B := by
  obtain ⟨C, _, hC⟩ := norm_step_le (𝕜 := ℂ) s r 1
  refine ⟨max C 1, le_max_right _ _, fun l g B hg => ?_⟩
  induction l with
  | nil => simpa [visitsD] using hg
  | cons q l ih =>
    intro t
    have hB : 0 ≤ max C 1 ^ l.length * B := (norm_nonneg _).trans (ih t)
    have h1 : max C 1 ^ (q :: l).length * B = max C 1 * (max C 1 ^ l.length * B) := by
      rw [List.length_cons, pow_succ']; ring
    rw [h1, visitsD, visitD]
    split_ifs
    · refine (hC _ (fun _ n b k => visitsD h s r l g (Function.update t q.1 ⟨q.2, b, n, k⟩))
        _ fun _ _ _ _ => ih _).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB
    · exact (ih t).trans (le_mul_of_one_le_left hB (le_max_right _ _))

/-! ## The steps come out of the visits -/

lemma hasSum_emitSum {ι : Type*} {w : ι → ℂ} (a : Bool) (F : ι → Bool → Fin 3 → ℂ)
    (hF : ∀ b k, Summable fun i => w i * F i b k) :
    HasSum (fun i => w i * emitSum s 1 a (F i))
      (emitSum s 1 a fun b k => ∑' i, w i * F i b k) := by
  simp only [emitSum, Finset.mul_sum]
  refine hasSum_sum fun b _ => hasSum_sum fun k _ => ?_
  have := (hF b k).hasSum.mul_left
    (bern (RCLike.ofReal s : ℂ) b * binw (1 : ℂ) (1 + a.toNat - b.toNat) k)
  refine this.congr_fun fun i => ?_
  ring

lemma visitD_tsum {ι : Type*} {w : ι → ℂ} (hw : Summable fun i => ‖w i‖)
    (F : ι → (ℕ → TCell G) → ℂ) (B : ℝ) (hF : ∀ i T, ‖F i T‖ ≤ B) (q : ℕ × G)
    (t : ℕ → TCell G) :
    visitD h s r q (fun T => ∑' i, w i * F i T) t = ∑' i, w i * visitD h s r q (F i) t := by
  have hs : ∀ T, Summable fun i => w i * F i T := fun T =>
    Summable.of_norm_bounded (hw.mul_right B) fun i => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hF i T) (norm_nonneg _)
  unfold visitD
  split_ifs
  · have he : ∀ a n, HasSum
        (fun i => w i * emitSum s 1 a fun b k => F i (Function.update t q.1 ⟨q.2, b, n, k⟩))
        (emitSum s 1 a fun b k => ∑' i, w i * F i (Function.update t q.1 ⟨q.2, b, n, k⟩)) :=
      fun a n => hasSum_emitSum a _ fun b k => hs _
    generalize lastBitBack h t q.1 (posOf t (q.1 / 2) + q.2) = o
    cases o with
    | some a => exact (he a false).tsum_eq.symm
    | none =>
      refine (HasSum.tsum_eq ?_).symm
      refine (((he true true).mul_left r).add ((he false true).mul_left (1 - r))).congr_fun
        fun i => ?_
      simp only [oldSum]
      ring
  · rfl

/-- **The visits of consecutive vertices are a sum over the steps.** -/
theorem visitsW_eq_tsum (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) {g : (ℕ → TCell G) → ℂ}
    (hg : IsBdd g) : ∀ (n N : ℕ) (t : ℕ → TCell G),
    visitsW (lastBitBack h) P s r 1 (List.range' N n) g t
      = ∑' x : Fin n → G, stepWt P x * visitsD h s r (List.ofFn fun i => (N + i, x i)) g t := by
  obtain ⟨B, hB⟩ := hg
  obtain ⟨C, _, hC⟩ := norm_visitsD_le (G := G) (h := h) (s := s) (r := r)
  intro n
  induction n with
  | zero =>
    intro N t
    simp [visitsW, visitsD, stepWt]
  | succ n ih =>
    intro N t
    set F : (Fin n → G) → (ℕ → TCell G) → ℂ :=
      fun x T => visitsD h s r (List.ofFn fun i => (N + 1 + i, x i)) g T with hFdef
    have hF : ∀ x T, ‖F x T‖ ≤ C ^ n * B := fun x T => by
      simpa using hC (List.ofFn fun i => (N + 1 + i, x i)) g B hB T
    have hstep : ∀ g' : (ℕ → TCell G) → ℂ, visitW (lastBitBack h) P s r 1 N g' t
        = ∑' y : G, (P y : ℂ) * visitD h s r (N, y) g' t := by
      intro g'
      unfold visitW visitD
      split_ifs
      · rfl
      · rw [tsum_mul_right, ← Complex.ofReal_tsum, hP.tsum_eq, Complex.ofReal_one, one_mul]
    have hrec : visitsW (lastBitBack h) P s r 1 (List.range' (N + 1) n) g
        = fun T => ∑' x, stepWt P x * F x T := funext (ih (N + 1))
    have hcons : ∀ (y : G) (x : Fin n → G),
        visitsD h s r (List.ofFn fun i : Fin (n + 1) => (N + i, (Fin.cons y x : _ → G) i)) g t
          = visitD h s r (N, y) (F x) t := by
      intro y x
      have e : (List.ofFn fun i : Fin (n + 1) => (N + (i : ℕ), (Fin.cons y x : _ → G) i))
          = (N, y) :: List.ofFn fun i : Fin n => (N + 1 + (i : ℕ), x i) := by
        rw [List.ofFn_succ]
        simp [Nat.add_comm, Nat.add_left_comm]
      rw [e, visitsD]
    have hwt : ∀ (y : G) (x : Fin n → G), stepWt P (Fin.cons y x) = (P y : ℂ) * stepWt P x := by
      intro y x
      simp [stepWt, Fin.prod_univ_succ]
    have hsum : Summable fun z : G × (Fin n → G) =>
        (P z.1 : ℂ) * (stepWt P z.2 * visitD h s r (N, z.1) (F z.2) t) := by
      obtain ⟨C', _, hC'⟩ := norm_step_le (𝕜 := ℂ) s r 1
      have hb : ∀ (y : G) (x : Fin n → G), ‖visitD h s r (N, y) (F x) t‖
          ≤ max C' 1 * (C ^ n * B) := by
        intro y x
        have h0 : 0 ≤ C ^ n * B := (norm_nonneg _).trans (hF x t)
        unfold visitD
        split_ifs
        · exact (hC' _ (fun _ m b k => F x (Function.update t N ⟨y, b, m, k⟩)) _
            fun _ _ _ _ => hF _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
        · exact (hF x t).trans (le_mul_of_one_le_left h0 (le_max_right _ _))
      refine Summable.of_norm_bounded ((Summable.mul_of_nonneg hP.summable
        (summable_norm_stepWt hP0 hP n) hP0 fun _ => norm_nonneg _).mul_right
          (max C' 1 * (C ^ n * B))) fun z => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP0 _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb _ _) (mul_nonneg (hP0 _) (norm_nonneg _))
    have hsplit : ∀ f : (Fin (n + 1) → G) → ℂ,
        ∑' x, f x = ∑' z : G × (Fin n → G), f (Fin.cons z.1 z.2) := fun f =>
      ((Fin.consEquiv fun _ : Fin (n + 1) => G).tsum_eq f).symm
    rw [List.range'_succ, visitsW, hstep, hrec, hsplit]
    simp only [hcons, hwt, mul_assoc]
    rw [hsum.tsum_prod]
    refine tsum_congr fun y => ?_
    dsimp only
    rw [visitD_tsum (summable_norm_stepWt hP0 hP n) F _ hF, tsum_mul_left]

/-! ## Only the pattern of equal positions matters -/

/-- The step of vertex `j` when the steps of the vertices `2, …, n + 1` are `x`. -/
def stepAt {n : ℕ} (x : Fin n → G) (j : ℕ) : G :=
  if H : 2 ≤ j ∧ j - 2 < n then x ⟨j - 2, H.2⟩ else 0

/-- The position of vertex `j` under the steps `x`. -/
def posX {n : ℕ} (x : Fin n → G) (j : ℕ) : G :=
  posOf (fun i => (⟨stepAt x i, false, false, 0⟩ : TCell G)) j

lemma posX_child {n : ℕ} (x : Fin n → G) {v c : ℕ} (hv : 1 ≤ v) (hc : c < 2) :
    posX x (2 * v + c) = posX x v + stepAt x (2 * v + c) :=
  posOf_child _ hv hc

lemma posX_zero {n : ℕ} (x : Fin n → G) : posX x 0 = 0 := by
  have h0 : Nat.log2 0 = 0 := by decide
  simp [posX, posOf, h0]

lemma posX_one {n : ℕ} (x : Fin n → G) : posX x 1 = 0 := posOf_one _

/-- A record without its step. -/
def erase (c : TCell G) : TCell PUnit := ⟨PUnit.unit, c.bit, c.new, c.kids⟩

lemma present_erase (t : ℕ → TCell G) (j : ℕ) : Present (fun i => erase (t i)) j ↔ Present t j :=
  Iff.rfl

/-- The bit read at `m` when `R j m` says whether `j` and `m` are at the same position. -/
def readK (h : ℕ) (R : ℕ → ℕ → Bool) (u : ℕ → TCell PUnit) (m : ℕ) : Option Bool :=
  ((List.range m).reverse.find? fun j =>
    decide (Present u j ∧ R j m = true ∧ Under (max 1 (m / 2 ^ h)) j)).map fun j => (u j).bit

/-- The visits when only the pattern `R` of equal positions is known. -/
noncomputable def visitsK (h : ℕ) (s : ℝ) (r : ℂ) (R : ℕ → ℕ → Bool) :
    List ℕ → ((ℕ → TCell PUnit) → ℂ) → (ℕ → TCell PUnit) → ℂ
  | [], g => g
  | m :: l, g => fun u =>
    if Present u m then
      oldSum r (readK h R u m) fun a n =>
        emitSum s 1 a fun b k => visitsK h s r R l g (Function.update u m ⟨PUnit.unit, b, n, k⟩)
    else visitsK h s r R l g u

lemma erase_update (t : ℕ → TCell G) (m : ℕ) (c : TCell G) :
    (fun i => erase (Function.update t m c i))
      = Function.update (fun i => erase (t i)) m (erase c) :=
  funext fun i => Function.apply_update (fun _ => erase) t m c i

theorem visitsD_eq_visitsK {n : ℕ} (x : Fin n → G) (R : ℕ → ℕ → Bool)
    (hR : ∀ j m, j < n + 2 → m < n + 2 → (R j m = true ↔ posX x j = posX x m))
    (g : (ℕ → TCell PUnit) → ℂ) : ∀ (k N : ℕ), 2 ≤ N → N + k ≤ n + 2 → ∀ t : ℕ → TCell G,
    (∀ j < N, Present t j → posOf t j = posX x j) →
      visitsD h s r (List.ofFn fun i : Fin k => (N + i, stepAt x (N + i)))
          (fun T => g fun i => erase (T i)) t
        = visitsK h s r R (List.range' N k) g fun i => erase (t i) := by
  intro k
  induction k with
  | zero =>
    intro N _ _ t _
    simp [visitsD, visitsK]
  | succ k ih =>
    intro N hN hk t ht
    have e : (List.ofFn fun i : Fin (k + 1) => (N + (i : ℕ), stepAt x (N + i)))
        = (N, stepAt x N) ::
            List.ofFn fun i : Fin k => (N + 1 + (i : ℕ), stepAt x (N + 1 + i)) := by
      rw [List.ofFn_succ]
      simp [Nat.add_comm, Nat.add_left_comm]
    rw [e, List.range'_succ, visitsD, visitD, visitsK]
    change (if Present t N then _ else _) = if Present t N then _ else _
    split_ifs with hp
    · have hN2 : 2 * (N / 2) + N % 2 = N := Nat.div_add_mod N 2
      have hpar : Present t (N / 2) :=
        ((present_child t (v := N / 2) (c := N % 2) (by omega) (by omega)).1 (by rwa [hN2])).1
      have hpos : posOf t (N / 2) + stepAt x N = posX x N := by
        rw [ht _ (by omega) hpar]
        have := posX_child x (v := N / 2) (c := N % 2) (by omega) (by omega)
        rwa [hN2, eq_comm] at this
      have hread : lastBitBack h t N (posOf t (N / 2) + stepAt x N)
          = readK h R (fun i => erase (t i)) N := by
        unfold lastBitBack readK
        rw [hpos]
        refine congrArg (Option.map fun j => (t j).bit) (List.find?_congr fun j hj => ?_)
        have hj' : j < N := by simpa using hj
        refine decide_eq_decide.2 (and_congr_right fun hpj => and_congr_left fun _ => ?_)
        rw [ht j hj' hpj, hR j N (by omega) (by omega)]
      rw [hread]
      refine congrArg _ (funext fun a => funext fun n' => congrArg _ (funext fun b =>
        funext fun c => ?_))
      rw [ih (N + 1) (by omega) (by omega), erase_update]
      · rfl
      intro j hj hpj
      have hpj' : Present t j := (present_update t _ (by omega)).1 hpj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · rw [posOf_update t _ hj', ht j hj' hpj']
      · have := posOf_child (Function.update t j ⟨stepAt x j, b, n', c⟩) (v := j / 2)
          (c := j % 2) (by omega) (by omega)
        rw [hN2, posOf_update t _ (by omega : j / 2 < j), Function.update_self] at this
        rw [this, ← hpos]
    · refine ih (N + 1) (by omega) (by omega) t fun j hj hpj => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · exact ht j hj' hpj
      · exact absurd hpj hp

/-! ## The visits with a pattern are polynomials in `r` -/

lemma visitsK_poly (h : ℕ) (s : ℝ) (R : ℕ → ℕ → Bool) (g : (ℕ → TCell PUnit) → ℂ) :
    ∀ (l : List ℕ) (u : ℕ → TCell PUnit),
      ∃ Q : Polynomial ℂ, ∀ r, Q.eval r = visitsK h s r R l g u := by
  intro l
  induction l with
  | nil => exact fun u => ⟨.C (g u), fun r => by simp [visitsK]⟩
  | cons m l ih =>
    intro u
    choose Q hQ using ih
    by_cases hp : Present u m
    swap
    · exact ⟨Q u, fun r => by rw [visitsK]; simp only [hp, ite_false, hQ]⟩
    let E (a n : Bool) : Polynomial ℂ := ∑ b : Bool, ∑ k : Fin 3,
      .C (bern (RCLike.ofReal s : ℂ) b * binw (1 : ℂ) (1 + a.toNat - b.toNat) k)
        * Q (Function.update u m ⟨PUnit.unit, b, n, k⟩)
    have hE : ∀ r a n, (E a n).eval r = emitSum s 1 a fun b k =>
        visitsK h s r R l g (Function.update u m ⟨PUnit.unit, b, n, k⟩) := by
      intro r a n
      simp only [E, emitSum, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hQ]
    cases ho : readK h R u m with
    | some a =>
      refine ⟨E a false, fun r => ?_⟩
      rw [visitsK]
      simp only [hp, ite_true, ho, oldSum, hE]
    | none =>
      refine ⟨.X * E true true + (1 - .X) * E false true, fun r => ?_⟩
      rw [visitsK]
      simp only [hp, ite_true, ho, oldSum, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, hE]

/-! ## The sum over the steps -/

/-- The pairs of vertices which are at the same position. -/
def patX {n : ℕ} (x : Fin n → G) : Finset (Fin (n + 2) × Fin (n + 2)) :=
  Finset.univ.filter fun e => posX x (e.1 : ℕ) = posX x (e.2 : ℕ)

/-- A finite pattern as a relation on vertex numbers. -/
def relOf {n : ℕ} (K : Finset (Fin (n + 2) × Fin (n + 2))) (j m : ℕ) : Bool :=
  if H : j < n + 2 ∧ m < n + 2 then decide ((⟨j, H.1⟩, ⟨m, H.2⟩) ∈ K) else false

lemma relOf_patX {n : ℕ} (x : Fin n → G) (j m : ℕ) (hj : j < n + 2) (hm : m < n + 2) :
    relOf (patX x) j m = true ↔ posX x j = posX x m := by
  simp [relOf, patX, hj, hm]

/-- **The tree as a sum over the steps.** The final function `g` does not see the steps. -/
theorem visitsBack_eq_tsum_pattern (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1)
    {g : (ℕ → TCell PUnit) → ℂ} (hg : IsBdd g) (b : Bool) (k : Fin 3) (n : ℕ) :
    visitsBack P s r 1 h (List.range' 2 n) (fun T : ℕ → TCell G => g fun i => erase (T i))
        (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)
      = ∑' x : Fin n → G, stepWt P x * visitsK h s r (relOf (patX x)) (List.range' 2 n) g
          (Function.update (fun _ => blank) 1 ⟨PUnit.unit, b, true, k⟩) := by
  have hg' : IsBdd fun T : ℕ → TCell G => g fun i => erase (T i) := by
    obtain ⟨B, hB⟩ := hg
    exact ⟨B, fun _ => hB _⟩
  rw [visitsBack_eq, visitsW_eq_tsum hP0 hP hg']
  refine tsum_congr fun x => congrArg _ ?_
  have e : (List.ofFn fun i : Fin n => (2 + (i : ℕ), x i))
      = List.ofFn fun i : Fin n => (2 + (i : ℕ), stepAt x (2 + i)) := by
    refine congrArg List.ofFn (funext fun i => ?_)
    have hi : 2 ≤ 2 + (i : ℕ) ∧ 2 + (i : ℕ) - 2 < n := ⟨by omega, by omega⟩
    rw [stepAt, dite_eq_left hi]
    exact congrArg _ (congrArg x (Fin.ext (by simp)))
  rw [e, visitsD_eq_visitsK x (relOf (patX x)) (relOf_patX x) g n 2 le_rfl (by omega)]
  · rw [erase_update]
    rfl
  · intro j hj hp
    have : j = 1 := by have := hp.1; omega
    rw [this, posOf_one, posX_one]

end ArwLongrange.StageB
