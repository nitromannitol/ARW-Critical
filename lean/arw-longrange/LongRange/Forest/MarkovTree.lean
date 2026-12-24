/-
The mean over one tree when the targets of the jumps are drawn at the visit of the parent, as the
process does, instead of at the number of the child, as `treeMean` does: the two agree. Also a bound
for the value of an unfinished tree.
-/
import LongRange.StageBProcess
import LongRange.Forest.ForestBasicPiece

set_option autoImplicit false

namespace ArwLongrange
namespace Forest

open StageB TreeVisits

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## Averages over lists of targets -/

/-- The mean of `f` over `n` independent targets `c + y`. -/
noncomputable def listAvg (P : G → ℝ) (c : G) : ℕ → (List G → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => ∑ y, P y * listAvg P c n fun l => f ((c + y) :: l)

/-- The number `m` when the targets of the parent are the list: `cont` is what comes after `m`. -/
noncomputable def tries (P : G → ℝ) (s r p : ℝ) (H : ℕ) (E : Finset G)
    (pay : ℕ → (ℕ → TCell G) → G → ℝ) (root : G) (m : ℕ)
    (cont : (ℕ → TCell G) → (ℕ → List G) → ℝ) :
    List G → (ℕ → TCell G) → (ℕ → List G) → ℝ
  | [], T, td => cont T td
  | z :: rest, T, td =>
    open Classical in
    if Present T m then
      if Blocked H E T m (z - root) then
        pay m T (z - root - posOf T (m / 2))
          + tries P s r p H E pay root m cont rest (dropKid T m) (Function.update td (m / 2) rest)
      else
        oldSum r (lastBitBack H T m (z - root)) fun a new => emitSum s p a fun b k =>
          listAvg P z k fun l =>
            cont (Function.update T m ⟨z - root - posOf T (m / 2), b, new, k⟩)
              (Function.update (Function.update td (m / 2) rest) m l)
    else cont T td

/-- The mean of `g` at the end, plus the payments, when the numbers of `l` are still to come and
the targets `td` are known. -/
noncomputable def vfut (P : G → ℝ) (s r p : ℝ) (H : ℕ) (E : Finset G)
    (pay : ℕ → (ℕ → TCell G) → G → ℝ) (root : G) (g : (ℕ → TCell G) → ℝ) :
    List ℕ → (ℕ → TCell G) → (ℕ → List G) → ℝ
  | [], T, _ => g T
  | m :: l, T, td => tries P s r p H E pay root m (vfut P s r p H E pay root g l) (td (m / 2)) T td

/-! ## The average over all stored targets -/

/-- The targets which vertex `i < N` has not used: the last `n i` of two. -/
def todoOf {N : ℕ} (n : ℕ → ℕ) (c : ℕ → G) (y : Fin N × Fin 2 → G) (i : ℕ) : List G :=
  if h : i < N then [c i + y (⟨i, h⟩, 0), c i + y (⟨i, h⟩, 1)].drop (2 - n i) else []

/-- The average over two independent targets for every vertex below `N`. -/
noncomputable def avg {ι : Type} [Fintype ι] [DecidableEq ι] (P : G → ℝ) (F : (ι → G) → ℝ) : ℝ :=
  ∑ y : ι → G, (∏ a, P (y a)) * F y

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : G → ℝ}

omit [AddCommGroup G] [DecidableEq G] in
lemma avg_const (h1 : ∑ x, P x = 1) (C : ℝ) : avg (ι := ι) P (fun _ => C) = C := by
  have h : ∑ y : ι → G, ∏ a, P (y a) = 1 := by
    rw [← Fintype.prod_sum fun (_ : ι) x => P x]
    simp [h1]
  unfold avg
  rw [← Finset.sum_mul, h, one_mul]

omit [AddCommGroup G] [DecidableEq G] in
/-- One target can be drawn first. -/
lemma avg_resample (h1 : ∑ x, P x = 1) (a : ι) (F : (ι → G) → ℝ) :
    avg P F = ∑ x, P x * avg P fun y => F (Function.update y a x) := by
  set w : (ι → G) → ℝ := fun y => ∏ b, P (y b) with hw
  have key : ∀ (y : ι → G) x, w y * P x = w (Function.update y a x) * P (y a) := by
    intro y x
    have h : ∀ z : ι → G, w z = P (z a) * ∏ b ∈ Finset.univ.erase a, P (z b) := fun z =>
      (Finset.mul_prod_erase Finset.univ (fun b => P (z b)) (Finset.mem_univ a)).symm
    have h2 : ∏ b ∈ Finset.univ.erase a, P (Function.update y a x b)
        = ∏ b ∈ Finset.univ.erase a, P (y b) :=
      Finset.prod_congr rfl fun b hb => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
    rw [h y, h (Function.update y a x), h2, Function.update_self]
    ring
  let σ : (ι → G) × G → (ι → G) × G := fun q => (Function.update q.1 a q.2, q.1 a)
  have hσ : Function.Involutive σ := by
    intro q
    simp [σ]
  have e : ∑ q : (ι → G) × G, w q.1 * P q.2 * F q.1
      = ∑ q : (ι → G) × G, w q.1 * P q.2 * F (Function.update q.1 a q.2) := by
    refine Fintype.sum_bijective σ hσ.bijective _ _ fun q => ?_
    simp only [σ, Function.update_idem, Function.update_eq_self]
    rw [key q.1 q.2]
  have hl : avg P F = ∑ q : (ι → G) × G, w q.1 * P q.2 * F q.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    rfl
  rw [hl, e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [hw]
  ring

omit [AddCommGroup G] [DecidableEq G] in
lemma avg_add (F F' : (ι → G) → ℝ) : avg P (fun y => F y + F' y) = avg P F + avg P F' := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

omit [AddCommGroup G] [DecidableEq G] in
lemma avg_mul (C : ℝ) (F : (ι → G) → ℝ) : avg P (fun y => C * F y) = C * avg P F := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

omit [AddCommGroup G] [DecidableEq G] in
lemma avg_sum {κ : Type*} (t : Finset κ) (F : κ → (ι → G) → ℝ) :
    avg P (fun y => ∑ k ∈ t, F k y) = ∑ k ∈ t, avg P (F k) := by
  unfold avg
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]

omit [AddCommGroup G] [DecidableEq G] in
lemma avg_emitSum (s p : ℝ) (a : Bool) (F : Bool → Fin 3 → (ι → G) → ℝ) :
    avg P (fun y => emitSum s p a fun b k => F b k y)
      = emitSum s p a fun b k => avg P (F b k) := by
  unfold emitSum
  rw [avg_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [avg_sum]
  exact Finset.sum_congr rfl fun k _ => avg_mul _ _

omit [AddCommGroup G] [DecidableEq G] in
lemma avg_oldSum (r : ℝ) (o : Option Bool) (F : Bool → Bool → (ι → G) → ℝ) :
    avg P (fun y => oldSum r o fun a new => F a new y)
      = oldSum r o fun a new => avg P (F a new) := by
  cases o with
  | some a => rfl
  | none =>
    simp only [oldSum]
    rw [avg_add, avg_mul, avg_mul]

/-! ## The stored targets -/

variable {N : ℕ}

omit [DecidableEq G] [Fintype G] in
lemma todoOf_congr {n : ℕ → ℕ} {c c' : ℕ → G} (h : ∀ i, n i ≠ 0 → c i = c' i)
    (y : Fin N × Fin 2 → G) : todoOf n c y = todoOf n c' y := by
  funext i
  unfold todoOf
  split_ifs with hi
  · rcases Nat.eq_zero_or_pos (n i) with h0 | h0
    · simp [h0]
    · rw [h i h0.ne']
  · rfl

omit [DecidableEq G] [Fintype G] in
lemma todoOf_cons {n : ℕ → ℕ} (c : ℕ → G) {j : ℕ} (hj : j < N) (h0 : 0 < n j) (h2 : n j ≤ 2) :
    ∃ t : Fin 2, ∀ y : Fin N × Fin 2 → G,
      todoOf n c y j = (c j + y (⟨j, hj⟩, t)) :: todoOf (Function.update n j (n j - 1)) c y j ∧
      ∀ x, todoOf (Function.update n j (n j - 1)) c (Function.update y (⟨j, hj⟩, t) x)
        = todoOf (Function.update n j (n j - 1)) c y := by
  have h : n j = 1 ∨ n j = 2 := by omega
  refine ⟨if n j = 1 then 1 else 0, fun y => ⟨?_, fun x => funext fun i => ?_⟩⟩
  · rcases h with h | h <;> simp [todoOf, hj, h]
  · unfold todoOf
    split_ifs with hi h1
    · rcases eq_or_ne i j with rfl | hij
      · simp [h1]
      · simp [hij, Fin.ext_iff]
    · rcases eq_or_ne i j with rfl | hij
      · have h2' : n i = 2 := by omega
        simp [h2']
      · simp [hij, Fin.ext_iff]
    · rfl

omit [DecidableEq G] [Fintype G] in
lemma update_todoOf (n : ℕ → ℕ) (c : ℕ → G) (y : Fin N × Fin 2 → G) (j v : ℕ) :
    Function.update (todoOf n c y) j (todoOf (Function.update n j v) c y j)
      = todoOf (Function.update n j v) c y := by
  funext i
  rcases eq_or_ne i j with rfl | hij
  · rw [Function.update_self]
  · rw [Function.update_of_ne hij]
    unfold todoOf
    rw [Function.update_of_ne hij]

omit [DecidableEq G] in
/-- The targets of a new vertex, drawn at its visit, are its two entries of the average. -/
lemma avg_newVertex (h1 : ∑ x, P x = 1) {n : ℕ → ℕ} (c : ℕ → G) {m k : ℕ} (hm : m < N)
    (hk : k ≤ 2) (hn : n m = 0) (Φ : (ℕ → List G) → ℝ) :
    avg P (fun y : Fin N × Fin 2 → G => listAvg P (c m) k fun l =>
        Φ (Function.update (todoOf n c y) m l))
      = avg P fun y : Fin N × Fin 2 → G => Φ (todoOf (Function.update n m k) c y) := by
  have hne : ((⟨m, hm⟩, (0 : Fin 2)) : Fin N × Fin 2) ≠ (⟨m, hm⟩, 1) := by simp
  have key : ∀ (v : ℕ) (y : Fin N × Fin 2 → G),
      todoOf (Function.update n m v) c y = Function.update (todoOf n c y) m
        ([c m + y (⟨m, hm⟩, 0), c m + y (⟨m, hm⟩, 1)].drop (2 - v)) := by
    intro v y
    funext i
    rcases eq_or_ne i m with rfl | him
    · simp [todoOf, hm]
    · rw [Function.update_of_ne him]
      unfold todoOf
      rw [Function.update_of_ne him]
  have hu : ∀ (y : Fin N × Fin 2 → G) (t : Fin 2) (x : G),
      todoOf n c (Function.update y (⟨m, hm⟩, t) x) = todoOf n c y := by
    intro y t x
    funext i
    unfold todoOf
    split_ifs with hi
    · rcases eq_or_ne i m with rfl | him
      · simp [hn]
      · simp [him, Fin.ext_iff]
    · rfl
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · simp only [listAvg, key, Nat.sub_zero, List.drop_succ_cons, List.drop_zero]
  · simp only [listAvg]
    rw [avg_sum, avg_resample h1 (⟨m, hm⟩, 1)
      (fun y => Φ (todoOf (Function.update n m 1) c y))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [avg_mul]
    simp [key, hu]
  · simp only [listAvg]
    rw [avg_sum, avg_resample h1 (⟨m, hm⟩, 0)
      (fun y => Φ (todoOf (Function.update n m 2) c y))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [avg_mul, avg_sum, avg_resample h1 (⟨m, hm⟩, 1)
      (fun y => Φ (todoOf (Function.update n m 2) c (Function.update y (⟨m, hm⟩, 0) x)))]
    refine congrArg _ (Finset.sum_congr rfl fun x' _ => ?_)
    rw [avg_mul]
    simp [key, hu]

/-! ## The two orders of drawing -/

/-- Before number `m` every vertex has a stored target for each child still to come. -/
def Enough (n : ℕ → ℕ) (m : ℕ) (T : ℕ → TCell G) : Prop :=
  (∀ i, n i ≤ 2) ∧ (∀ i, m ≤ i → n i = 0) ∧
    ∀ i < m, Present T i → ((T i).kids : ℕ) ≤ n i + (m - 2 * i)

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma Enough.skip {n : ℕ → ℕ} {m : ℕ} {T : ℕ → TCell G} (h : Enough n m T) (hm : 1 ≤ m)
    (hP : ¬ Present T m) : Enough n (m + 1) T := by
  refine ⟨h.1, fun i hi => h.2.1 i (by omega), fun i hi hi' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · have := h.2.2 i hi hi'
    omega
  · exact absurd hi' hP

theorem avg_vfut (h1 : ∑ x, P x = 1) (s r p : ℝ) (H : ℕ) (E : Finset G)
    (pay : ℕ → (ℕ → TCell G) → G → ℝ) (root : G) (g : (ℕ → TCell G) → ℝ) (len m : ℕ)
    (hm : 2 ≤ m) (hN : m + len = N) (n : ℕ → ℕ) (T : ℕ → TCell G) (hI : Enough n m T) :
    avg P (fun y : Fin N × Fin 2 → G => vfut P s r p H E pay root g (List.range' m len) T
        (todoOf n (fun i => root + posOf T i) y))
      = forest P s r p H E pay (List.range' m len) g T := by
  induction len generalizing m n T with
  | zero => simp only [List.range'_zero, vfut, forest, avg_const h1]
  | succ len ih =>
    have hmN : m < N := by omega
    have hjN : m / 2 < N := by omega
    have hjm : m / 2 < m := by omega
    have hm2 : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
    simp only [List.range'_succ, vfut, forest]
    have skip : ∀ (n : ℕ → ℕ) (T : ℕ → TCell G), Enough n m T → ¬ Present T m →
        ∀ (f : ℕ), deliver P s r p H E (pay m)
            m (forest P s r p H E pay (List.range' (m + 1) len) g) f T
          = avg P fun y : Fin N × Fin 2 → G =>
            tries P s r p H E pay root m
              (vfut P s r p H E pay root g (List.range' (m + 1) len))
              (todoOf n (fun i => root + posOf T i) y (m / 2)) T
              (todoOf n (fun i => root + posOf T i) y) := by
      intro n T hI hP f
      have e : ∀ (l : List G) (td : ℕ → List G),
          tries P s r p H E pay root m
            (vfut P s r p H E pay root g (List.range' (m + 1) len)) l T td
          = vfut P s r p H E pay root g (List.range' (m + 1) len) T td := by
        intro l td
        cases l with
        | nil => rfl
        | cons z rest => simp only [tries, ite_eq_right hP]
      simp only [e]
      rw [ih (m + 1) (by omega) (by omega) n T (hI.skip (by omega) hP)]
      cases f with
      | zero => rfl
      | succ f => simp only [deliver, ite_eq_right hP]
    have inner : ∀ (f : ℕ) (n : ℕ → ℕ) (T : ℕ → TCell G), Enough n m T →
        (Present T m → ((T (m / 2)).kids : ℕ) - m % 2 ≤ f) →
        deliver P s r p H E (pay m)
            m (forest P s r p H E pay (List.range' (m + 1) len) g) f T
          = avg P fun y : Fin N × Fin 2 → G =>
            tries P s r p H E pay root m
              (vfut P s r p H E pay root g (List.range' (m + 1) len))
              (todoOf n (fun i => root + posOf T i) y (m / 2)) T
              (todoOf n (fun i => root + posOf T i) y) := by
      intro f
      induction f with
      | zero =>
        intro n T hI hf
        by_cases hP : Present T m
        · have h := (present_child T (v := m / 2) (c := m % 2) (by omega)
            (Nat.mod_lt _ two_pos)).1 (by rwa [hm2])
          have := hf hP
          omega
        · exact skip n T hI hP 0
      | succ f ihf =>
        intro n T hI hf
        by_cases hP : Present T m
        swap
        · exact skip n T hI hP _
        have hpar := (present_child T (v := m / 2) (c := m % 2) (by omega)
          (Nat.mod_lt _ two_pos)).1 (by rwa [hm2])
        have hnj : 0 < n (m / 2) := by
          have := hI.2.2 _ hjm hpar.1
          have := hpar.2
          omega
        set c : ℕ → G := fun i => root + posOf T i with hc
        set n' := Function.update n (m / 2) (n (m / 2) - 1) with hn'
        obtain ⟨t, ht⟩ := todoOf_cons (N := N) c hjN hnj (hI.1 _)
        rw [← hn'] at ht
        set Φ : G → (ℕ → List G) → ℝ := fun z td =>
          open Classical in
          if Blocked H E T m (z - root) then
            pay m T (z - root - posOf T (m / 2))
              + tries P s r p H E pay root m
                (vfut P s r p H E pay root g (List.range' (m + 1) len))
                (td (m / 2)) (dropKid T m) td
          else
            oldSum r (lastBitBack H T m (z - root)) fun a new => emitSum s p a fun b k =>
              listAvg P z k fun l =>
                vfut P s r p H E pay root g (List.range' (m + 1) len)
                  (Function.update T m ⟨z - root - posOf T (m / 2), b, new, k⟩)
                  (Function.update td m l) with hΦ
        have e1 : (fun y : Fin N × Fin 2 → G => tries P s r p H E pay root m
              (vfut P s r p H E pay root g (List.range' (m + 1) len))
              (todoOf n c y (m / 2)) T (todoOf n c y))
            = fun y => Φ (c (m / 2) + y (⟨m / 2, hjN⟩, t)) (todoOf n' c y) := by
          funext y
          have h2 : Function.update (todoOf n c y) (m / 2) (todoOf n' c y (m / 2))
              = todoOf n' c y := by rw [hn', update_todoOf]
          have h3 : Function.update n' (m / 2) (n (m / 2) - 1) = n' := by
            rw [hn', Function.update_idem]
          rw [(ht y).1]
          simp only [tries, ite_eq_left hP, hΦ, h2]
        rw [e1, avg_resample h1 (⟨m / 2, hjN⟩, t)]
        have e2 : ∀ x : G, (fun y : Fin N × Fin 2 → G =>
              Φ (c (m / 2) + Function.update y (⟨m / 2, hjN⟩, t) x (⟨m / 2, hjN⟩, t))
                (todoOf n' c (Function.update y (⟨m / 2, hjN⟩, t) x)))
            = fun y => Φ (c (m / 2) + x) (todoOf n' c y) := by
          intro x
          funext y
          rw [Function.update_self, (ht y).2]
        simp only [e2, deliver, ite_eq_left hP]
        refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
        have hx : c (m / 2) + x - root = posOf T (m / 2) + x := by
          rw [hc]
          dsimp only
          abel
        have hx' : posOf T (m / 2) + x - posOf T (m / 2) = x := by abel
        have hn'2 : ∀ i, n' i ≤ 2 := by
          intro i
          rcases eq_or_ne i (m / 2) with rfl | hi
          · have := hI.1 (m / 2)
            rw [hn', Function.update_self]
            omega
          · rw [hn', Function.update_of_ne hi]
            exact hI.1 i
        have hn'0 : ∀ i, m ≤ i → n' i = 0 := by
          intro i hi
          rw [hn', Function.update_of_ne (by omega)]
          exact hI.2.1 i hi
        simp only [hΦ, hx, hx']
        by_cases hB : Blocked H E T m (posOf T (m / 2) + x)
        swap
        · have hB' : ¬Blocked H E T m (c (m / 2) + x - root) := by rwa [hx]
          simp only [ite_eq_right hB, ite_eq_right hB', hx]
          unfold acc
          rw [avg_oldSum]
          refine congrArg _ (funext₂ fun a new => ?_)
          rw [avg_emitSum]
          refine congrArg _ (funext₂ fun b k => ?_)
          set T' := Function.update T m ⟨x, b, new, k⟩ with hT'
          set c' : ℕ → G := fun i => root + posOf T' i with hc'
          have hcc : ∀ i, i < m → c i = c' i := by
            intro i hi
            simp only [hc, hc', hT', posOf_update T _ hi]
          have hcm : c' m = c (m / 2) + x := by
            have h := posOf_child T' (v := m / 2) (c := m % 2) (by omega) (Nat.mod_lt _ two_pos)
            rw [hm2] at h
            have h' : posOf T' (m / 2) = posOf T (m / 2) := posOf_update T _ hjm
            simp only [hc, hc']
            rw [h, h', hT', Function.update_self, add_assoc]
          have hcong : ∀ y : Fin N × Fin 2 → G, todoOf n' c y = todoOf n' c' y := fun y =>
            todoOf_congr (fun i hi => hcc i (not_le.1 fun h => hi (hn'0 i h))) y
          have hk : (k : ℕ) ≤ 2 := by
            have := k.isLt
            omega
          simp only [hcong, ← hcm]
          rw [avg_newVertex h1 c' hmN hk (hn'0 m le_rfl)
            (fun td => vfut P s r p H E pay root g (List.range' (m + 1) len) T' td)]
          refine (ih (m + 1) (by omega) (by omega) _ T' ⟨fun i => ?_, fun i hi => ?_,
            fun i hi hi' => ?_⟩).symm
          · rcases eq_or_ne i m with rfl | him
            · rw [Function.update_self]
              exact hk
            · rw [Function.update_of_ne him]
              exact hn'2 i
          · rw [Function.update_of_ne (by omega)]
            exact hn'0 i (by omega)
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
            swap
            · rw [Function.update_self, hT', Function.update_self]
              exact Nat.le_add_right _ _
            rw [hT', present_update T _ (by omega)] at hi'
            have h := hI.2.2 i hi hi'
            rw [hT', Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            rcases eq_or_ne i (m / 2) with rfl | hij
            · rw [hn', Function.update_self]
              omega
            · rw [hn', Function.update_of_ne hij]
              omega
        · have hB' : Blocked H E T m (c (m / 2) + x - root) := by rwa [hx]
          simp only [ite_eq_left hB, ite_eq_left hB', hx]
          rw [avg_add, avg_const h1]
          congr 1
          have hcd : (fun i => root + posOf (dropKid T m) i) = c := by
            funext i
            rw [posOf_dropKid]
          have hkd := kids_dropKid hm hP
          have hI' : Enough n' m (dropKid T m) := by
            refine ⟨hn'2, hn'0, fun i hi hi' => ?_⟩
            rw [present_dropKid hm hP hi] at hi'
            have h := hI.2.2 i hi hi'
            rcases eq_or_ne i (m / 2) with rfl | hij
            · rw [hkd, hn', Function.update_self]
              omega
            · rw [dropKid, Function.update_of_ne hij, hn', Function.update_of_ne hij]
              exact h
          have h := ihf n' (dropKid T m) hI' fun _ => by
            have := hf hP
            rw [hkd]
            omega
          rw [hcd] at h
          exact h
    refine (inner 2 n T hI fun _ => ?_).symm
    have := (T (m / 2)).kids.isLt
    omega

end Forest
end ArwLongrange
