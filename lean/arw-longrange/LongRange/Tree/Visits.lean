/-
The visits of the breadth-first tree as averaging operators, and the commutation of the visits
under different vertices of one depth: the average over the whole tree of a sum over the states at
depth `j` is `ν M ^ j` (line 105).
-/
import LongRange.Tree.Heap

namespace ArwLongrange.TreeVisits

open ArwLongrange

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] {𝕜 : Type} [RCLike 𝕜] {h : ℕ}

/-! ## One visit, with any rule `L` for the bit which is read -/

/-- A visit which reads the bit `L t m x`; `visit` and `visitBack` are two cases. -/
noncomputable def visitW (L : (ℕ → TCell G) → ℕ → G → Option Bool) (P : G → ℝ) (s : ℝ) (r p : 𝕜)
    (m : ℕ) (g : (ℕ → TCell G) → 𝕜) (t : ℕ → TCell G) : 𝕜 :=
  if Present t m then
    ∑' x : G, (P x : 𝕜) * oldSum r (L t m (posOf t (m / 2) + x)) fun a n =>
      emitSum s p a fun b k => g (Function.update t m ⟨x, b, n, k⟩)
  else g t

/-- The visits of a list in this order. -/
noncomputable def visitsW (L : (ℕ → TCell G) → ℕ → G → Option Bool) (P : G → ℝ) (s : ℝ)
    (r p : 𝕜) : List ℕ → ((ℕ → TCell G) → 𝕜) → (ℕ → TCell G) → 𝕜
  | [], g => g
  | m :: l, g => visitW L P s r p m (visitsW L P s r p l g)

variable {L : (ℕ → TCell G) → ℕ → G → Option Bool} {P : G → ℝ} {s : ℝ} {r p : 𝕜}

lemma visits_eq (l : List ℕ) (g : (ℕ → TCell G) → 𝕜) :
    visits P s r p l g = visitsW lastBit P s r p l g := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [visits, visitsW, ih]; rfl

lemma visitsBack_eq (l : List ℕ) (g : (ℕ → TCell G) → 𝕜) :
    visitsBack P s r p h l g = visitsW (lastBitBack h) P s r p l g := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [visitsBack, visitsW, ih]; rfl

lemma visitsW_append (l₁ l₂ : List ℕ) (g : (ℕ → TCell G) → 𝕜) :
    visitsW L P s r p (l₁ ++ l₂) g = visitsW L P s r p l₁ (visitsW L P s r p l₂ g) := by
  induction l₁ with
  | nil => rfl
  | cons m l ih => simp only [List.cons_append, visitsW, ih]

/-! ## The weights of one visit sum to one -/

lemma emitSum_const (s : ℝ) (p : 𝕜) (a : Bool) (c : 𝕜) : emitSum s p a (fun _ _ => c) = c := by
  have hk : ∀ b : Bool, ∑ k : Fin 3, binw p (1 + a.toNat - b.toNat) k = 1 := by
    intro b
    cases a <;> cases b <;> (simp [binw, Fin.sum_univ_three, Nat.choose]; try ring)
  have h1 : ∀ b : Bool, ∑ k : Fin 3, bern (s : 𝕜) b * binw p (1 + a.toNat - b.toNat) k * c
      = bern (s : 𝕜) b * c := by
    intro b
    rw [← Finset.sum_mul, ← Finset.mul_sum, hk b, mul_one]
  rw [emitSum, Finset.sum_congr rfl fun b _ => h1 b, Fintype.sum_bool]
  simp only [bern, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma oldSum_const (r : 𝕜) (o : Option Bool) (c : 𝕜) : oldSum r o (fun _ _ => c) = c := by
  cases o with
  | none => simp only [oldSum]; ring
  | some a => rfl

lemma visitW_const (hP : HasSum P 1) (m : ℕ) (c : 𝕜) :
    visitW L P s r p m (fun _ => c) = fun _ => c := by
  funext t
  simp only [visitW, emitSum_const, oldSum_const, tsum_mul_right]
  rw [← RCLike.ofReal_tsum, hP.tsum_eq, RCLike.ofReal_one, one_mul, ite_self]

lemma visitsW_const (hP : HasSum P 1) (l : List ℕ) (c : 𝕜) :
    visitsW L P s r p l (fun _ => c) = fun _ => c := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [visitsW, ih, visitW_const hP]

lemma visitW_congr (m : ℕ) {g₁ g₂ : (ℕ → TCell G) → 𝕜} (t : ℕ → TCell G)
    (hu : ∀ c, g₁ (Function.update t m c) = g₂ (Function.update t m c)) (ht : g₁ t = g₂ t) :
    visitW L P s r p m g₁ t = visitW L P s r p m g₂ t := by
  simp only [visitW, hu, ht]

/-- The average depends only on `g` on the trees which agree with `t` outside the visited list. -/
lemma visitsW_congr (l : List ℕ) {g₁ g₂ : (ℕ → TCell G) → 𝕜} (t : ℕ → TCell G)
    (hg : ∀ t', (∀ i ∉ l, t' i = t i) → g₁ t' = g₂ t') :
    visitsW L P s r p l g₁ t = visitsW L P s r p l g₂ t := by
  induction l generalizing t with
  | nil => exact hg t fun _ _ => rfl
  | cons m l ih =>
    refine visitW_congr m t (fun c => ?_) ?_
    · refine ih _ fun t' ht' => hg t' fun i hi => ?_
      rw [List.mem_cons, not_or] at hi
      rw [ht' i hi.2, Function.update_of_ne hi.1]
    · refine ih _ fun t' ht' => hg t' fun i hi => ?_
      rw [List.mem_cons, not_or] at hi
      exact ht' i hi.2

/-- A function which is constant on the trees which can be reached is not changed. -/
lemma visitsW_of_const (hP : HasSum P 1) (l : List ℕ) {g : (ℕ → TCell G) → 𝕜}
    (t : ℕ → TCell G) (c : 𝕜) (hg : ∀ t', (∀ i ∉ l, t' i = t i) → g t' = c) :
    visitsW L P s r p l g t = c := by
  rw [visitsW_congr l t (g₂ := fun _ => c) hg, visitsW_const hP]

/-! ## Bounded functions and linearity -/

/-- A bounded function. -/
def IsBdd {α : Type*} (g : α → 𝕜) : Prop := ∃ B, ∀ x, ‖g x‖ ≤ B

lemma isBdd_sum {α ι : Type*} (S : Finset ι) {g : ι → α → 𝕜} (hg : ∀ v ∈ S, IsBdd (g v)) :
    IsBdd fun x => ∑ v ∈ S, g v x := by
  choose! B hB using hg
  exact ⟨∑ v ∈ S, B v, fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => hB v hv x)⟩

lemma isBdd_ite {α : Type*} {c : α → Prop} [DecidablePred c] {g₁ g₂ : α → 𝕜} (h₁ : IsBdd g₁)
    (h₂ : IsBdd g₂) : IsBdd fun x => if c x then g₁ x else g₂ x := by
  obtain ⟨B₁, h₁⟩ := h₁
  obtain ⟨B₂, h₂⟩ := h₂
  refine ⟨max B₁ B₂, fun x => ?_⟩
  by_cases hx : c x <;> simp only [hx, ite_true, ite_false]
  · exact (h₁ x).trans (le_max_left _ _)
  · exact (h₂ x).trans (le_max_right _ _)

lemma isBdd_zero {α : Type*} : IsBdd (fun _ : α => (0 : 𝕜)) := ⟨0, fun _ => by simp⟩

/-- The term of one step `x` in a visit is bounded, uniformly in the tree. -/
lemma norm_step_le (s : ℝ) (r p : 𝕜) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (o : Option Bool)
    (F : Bool → Bool → Bool → Fin 3 → 𝕜) (B : ℝ), (∀ a n b k, ‖F a n b k‖ ≤ B) →
      ‖oldSum r o fun a n => emitSum s p a (F a n)‖ ≤ C * B := by
  set w : Bool → Bool → Fin 3 → ℝ :=
    fun a b k => ‖bern (s : 𝕜) b * binw p (1 + a.toNat - b.toNat) k‖ with hw
  set Ce : ℝ := ∑ a, ∑ b, ∑ k, w a b k with hCe
  have hw0 : ∀ a b k, 0 ≤ w a b k := fun _ _ _ => norm_nonneg _
  have hCe0 : 0 ≤ Ce := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun k _ => hw0 a b k
  refine ⟨(1 + ‖r‖ + ‖1 - r‖) * Ce, by positivity, fun o F B hF => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hF false false false 0)
  have he : ∀ a n, ‖emitSum s p a (F a n)‖ ≤ Ce * B := by
    intro a n
    have h1 : ‖emitSum s p a (F a n)‖ ≤ (∑ b, ∑ k, w a b k) * B := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hF a n b k) (norm_nonneg _)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hB)
    exact Finset.single_le_sum (f := fun a => ∑ b, ∑ k, w a b k)
      (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun k _ => hw0 a b k)
      (Finset.mem_univ a)
  have hCB : 0 ≤ Ce * B := mul_nonneg hCe0 hB
  rw [mul_assoc]
  cases o with
  | some a =>
    refine (he a false).trans (le_mul_of_one_le_left hCB ?_)
    linarith [norm_nonneg r, norm_nonneg (1 - r)]
  | none =>
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul_of_nonneg_left (he true true) (norm_nonneg r)
    have h2 := mul_le_mul_of_nonneg_left (he false true) (norm_nonneg (1 - r))
    nlinarith

lemma norm_law_le (hP0 : ∀ x, 0 ≤ P x) {x : G} {z : 𝕜} {C : ℝ} (hz : ‖z‖ ≤ C) :
    ‖(P x : 𝕜) * z‖ ≤ P x * C := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hP0 x)]
  exact mul_le_mul_of_nonneg_left hz (hP0 x)

lemma summable_visit (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) {g : (ℕ → TCell G) → 𝕜}
    (hg : IsBdd g) (m : ℕ) (t : ℕ → TCell G) (o : G → Option Bool) :
    Summable fun x : G => (P x : 𝕜) * oldSum r (o x) fun a n =>
      emitSum s p a fun b k => g (Function.update t m ⟨x, b, n, k⟩) := by
  obtain ⟨B, hB⟩ := hg
  obtain ⟨C, _, hC⟩ := norm_step_le s r p
  refine Summable.of_norm_bounded (hP.summable.mul_right (C * B)) fun x => ?_
  exact norm_law_le hP0 (hC _ (fun _ n b k => g (Function.update t m ⟨x, b, n, k⟩)) B
    fun _ _ _ _ => hB _)

lemma isBdd_visitW (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) {g : (ℕ → TCell G) → 𝕜}
    (hg : IsBdd g) (m : ℕ) : IsBdd (visitW L P s r p m g) := by
  obtain ⟨B, hB⟩ := hg
  obtain ⟨C, hC0, hC⟩ := norm_step_le s r p
  refine isBdd_ite ⟨C * B, fun t => ?_⟩ ⟨B, hB⟩
  refine (tsum_of_norm_bounded (hP.mul_right (C * B)) fun x => ?_).trans_eq (one_mul _)
  exact norm_law_le hP0 (hC _ (fun _ n b k => g (Function.update t m ⟨x, b, n, k⟩)) B
    fun _ _ _ _ => hB _)

lemma isBdd_visitsW (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) {g : (ℕ → TCell G) → 𝕜}
    (hg : IsBdd g) (l : List ℕ) : IsBdd (visitsW L P s r p l g) := by
  induction l with
  | nil => exact hg
  | cons m l ih => exact isBdd_visitW hP0 hP ih m

lemma visitW_sum (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) {ι : Type*} (S : Finset ι)
    {g : ι → (ℕ → TCell G) → 𝕜} (hg : ∀ v ∈ S, IsBdd (g v)) (m : ℕ) :
    visitW L P s r p m (fun t => ∑ v ∈ S, g v t)
      = fun t => ∑ v ∈ S, visitW L P s r p m (g v) t := by
  funext t
  unfold visitW
  split_ifs
  · rw [← Summable.tsum_finsetSum fun v hv => summable_visit hP0 hP (hg v hv) m t _]
    refine tsum_congr fun x => ?_
    rw [← Finset.mul_sum]
    congr 1
    have he : ∀ a n, (emitSum s p a fun b k => ∑ v ∈ S, g v (Function.update t m ⟨x, b, n, k⟩))
        = ∑ v ∈ S, emitSum s p a fun b k => g v (Function.update t m ⟨x, b, n, k⟩) := by
      intro a n
      simp only [emitSum, Finset.mul_sum]
      rw [Finset.sum_comm (s := S)]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    simp only [he]
    generalize L t m (posOf t (m / 2) + x) = o
    cases o with
    | some a => rfl
    | none => simp only [oldSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  · rfl

lemma visitsW_sum (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) {ι : Type*} (S : Finset ι)
    {g : ι → (ℕ → TCell G) → 𝕜} (hg : ∀ v ∈ S, IsBdd (g v)) (l : List ℕ) :
    visitsW L P s r p l (fun t => ∑ v ∈ S, g v t)
      = fun t => ∑ v ∈ S, visitsW L P s r p l (g v) t := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [visitsW, ih]
    exact visitW_sum hP0 hP S (fun v hv => isBdd_visitsW hP0 hP (hg v hv) l) m

/-! ## The heap numbers of a subtree -/

/-- The number in the whole tree of the vertex `i` of the subtree at `v`. -/
def sub (v i : ℕ) : ℕ := i + (v - 1) * 2 ^ Nat.log2 i

lemma sub_one {v : ℕ} (hv : 1 ≤ v) : sub v 1 = v := by
  have : Nat.log2 1 = 0 := by decide
  simp only [sub, this, pow_zero, mul_one]
  omega

lemma sub_child {v i c : ℕ} (hi : 1 ≤ i) (hc : c < 2) : sub v (2 * i + c) = 2 * sub v i + c := by
  simp only [sub, log2_child hi hc, pow_succ]
  ring

lemma sub_strictMono (v : ℕ) {i j : ℕ} (_hi : 1 ≤ i) (hij : i < j) : sub v i < sub v j := by
  have hl : Nat.log2 i ≤ Nat.log2 j := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hij.le
  have := Nat.mul_le_mul_left (v - 1) (Nat.pow_le_pow_right (n := 2) (by omega) hl)
  unfold sub
  omega

lemma sub_lt_sub_iff (v : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : sub v i < sub v j ↔ i < j := by
  refine ⟨fun hlt => ?_, sub_strictMono v hi⟩
  by_contra hle
  rcases (Nat.le_of_not_lt hle).eq_or_lt with rfl | hji
  · exact lt_irrefl _ hlt
  · exact lt_asymm hlt (sub_strictMono v hj hji)

lemma sub_inj (v : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (e : sub v i = sub v j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd e (sub_strictMono v hi h1).ne
  · exact h1
  · exact absurd e (sub_strictMono v hj h1).ne'

lemma le_sub (v i : ℕ) : i ≤ sub v i := Nat.le_add_right _ _

lemma mul_le_sub {v i : ℕ} (hv : 1 ≤ v) (hi : 1 ≤ i) : v * 2 ^ Nat.log2 i ≤ sub v i := by
  have h1 : 2 ^ Nat.log2 i ≤ i := Nat.log2_self_le (by omega)
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  simp only [sub, add_tsub_cancel_right, add_mul, one_mul]
  omega

lemma sub_lt_mul {v i : ℕ} (hv : 1 ≤ v) : sub v i < (v + 1) * 2 ^ Nat.log2 i := by
  have h1 : i < 2 ^ (Nat.log2 i + 1) := Nat.lt_log2_self
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  rw [pow_succ] at h1
  simp only [sub, add_tsub_cancel_right, add_mul, one_mul]
  omega

lemma log2_of_mem {k i : ℕ} (h1 : 2 ^ k ≤ i) (h2 : i < 2 ^ (k + 1)) : Nat.log2 i = k := by
  have : 0 < 2 ^ k := by positivity
  exact (Nat.log2_eq_iff (by omega)).2 ⟨h1, h2⟩

/-- The block of depth `k` of the subtree at `v`. -/
lemma sub_block {v k m : ℕ} (h1 : 2 ^ k ≤ m) (h2 : m < 2 ^ (k + 1)) :
    sub v m = (v - 1) * 2 ^ k + m := by
  rw [sub, log2_of_mem h1 h2, add_comm]

lemma sub_block_div {v k m : ℕ} (hv : 1 ≤ v) (h1 : 2 ^ k ≤ m) (h2 : m < 2 ^ (k + 1)) :
    sub v m / 2 ^ k = v := by
  have hk : 0 < 2 ^ k := by positivity
  have h3 : m / 2 ^ k = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by rw [show (1 + 1) * 2 ^ k = 2 ^ (k + 1) by ring]; omega)
  rw [sub_block h1 h2, add_comm, Nat.add_mul_div_right _ _ hk, h3]
  omega

lemma map_sub_range' {v : ℕ} (hv : 1 ≤ v) (k : ℕ) :
    (List.range' (2 ^ k) (2 ^ k)).map (sub v) = List.range' (v * 2 ^ k) (2 ^ k) := by
  have e : (List.range' (2 ^ k) (2 ^ k)).map (sub v)
      = (List.range' (2 ^ k) (2 ^ k)).map ((v - 1) * 2 ^ k + ·) := by
    refine List.map_congr_left fun m hm => ?_
    rw [List.mem_range'_1] at hm
    exact sub_block hm.1 (by rw [pow_succ]; omega)
  rw [e, List.map_add_range']
  congr 1
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  rw [add_tsub_cancel_right, add_mul, one_mul]

lemma under_iff {v j : ℕ} (hv : 1 ≤ v) : Under v j ↔ ∃ i, 1 ≤ i ∧ sub v i = j := by
  constructor
  · intro hu
    unfold Under at hu
    set k := Nat.log2 j - Nat.log2 v with hk
    have hpk : 0 < 2 ^ k := by positivity
    have hd := Nat.div_add_mod j (2 ^ k)
    have hm := Nat.mod_lt j hpk
    rw [hu] at hd
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have h1 : 2 ^ k ≤ j - w * 2 ^ k := by
      rw [mul_add, mul_one, mul_comm] at hd
      omega
    have h2 : j - w * 2 ^ k < 2 ^ (k + 1) := by
      rw [mul_add, mul_one, mul_comm] at hd
      rw [pow_succ]
      omega
    have hp1 : 1 ≤ 2 ^ k := hpk
    refine ⟨j - w * 2 ^ k, hp1.trans h1, ?_⟩
    rw [sub_block h1 h2, add_tsub_cancel_right]
    omega
  · rintro ⟨i, hi, rfl⟩
    have h1 := mul_le_sub hv hi
    have h2 := sub_lt_mul (i := i) hv
    have h3 : 2 ^ Nat.log2 v ≤ v := Nat.log2_self_le (by omega)
    have h4 : v < 2 ^ (Nat.log2 v + 1) := Nat.lt_log2_self
    have hlog : Nat.log2 (sub v i) = Nat.log2 v + Nat.log2 i := by
      refine log2_of_mem ?_ ?_
      · rw [pow_add]
        exact (Nat.mul_le_mul_right _ h3).trans h1
      · rw [add_right_comm, pow_add]
        exact h2.trans_le (Nat.mul_le_mul_right _ h4)
    unfold Under
    rw [hlog, add_tsub_cancel_left]
    have hpk : 0 < 2 ^ Nat.log2 i := by positivity
    exact Nat.div_eq_of_lt_le h1 h2

/-! ## The subtree at `v` -/

/-- The subtree at `v` as a tree, with the step to its root erased. -/
def subtree (v : ℕ) (t : ℕ → TCell G) : ℕ → TCell G := fun i =>
  if i = 0 then blank else if i = 1 then { t v with step := 0 } else t (sub v i)

/-- The state at `v`. -/
def stateAt (h v : ℕ) (t : ℕ → TCell G) : TState G h := fun i => subtree v t i

lemma subtree_root (v : ℕ) (t : ℕ → TCell G) : subtree v t 1 = { t v with step := 0 } := rfl

lemma subtree_two (v : ℕ) (t : ℕ → TCell G) {i : ℕ} (hi : 2 ≤ i) :
    subtree v t i = t (sub v i) := by
  rw [subtree, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma subtree_kids (t : ℕ → TCell G) {v i : ℕ} (hv : 1 ≤ v) (hi : 1 ≤ i) :
    (subtree v t i).kids = (t (sub v i)).kids ∧ (subtree v t i).bit = (t (sub v i)).bit := by
  unfold subtree
  rw [ite_eq_right (by omega)]
  split_ifs with h1
  · subst h1
    rw [sub_one hv]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

lemma present_sub (t : ℕ → TCell G) {v : ℕ} (hv : 1 ≤ v) :
    ∀ i, 1 ≤ i → (Present t (sub v i) ↔ Present t v ∧ Present (subtree v t) i) := by
  refine heapInd ?_ fun i c hi hc ih => ?_
  · simp [sub_one hv, present_one]
  · have hs : 1 ≤ sub v i := hi.trans (le_sub v i)
    rw [sub_child hi hc, present_child t hs hc, present_child _ hi hc, ih,
      (subtree_kids t hv hi).1, and_assoc]

lemma posOf_sub (t : ℕ → TCell G) {v : ℕ} (hv : 1 ≤ v) :
    ∀ i, 1 ≤ i → posOf t (sub v i) = posOf t v + posOf (subtree v t) i := by
  refine heapInd ?_ fun i c hi hc ih => ?_
  · have : Nat.log2 1 = 0 := by decide
    have h1 : posOf (subtree v t) 1 = 0 := by simp [posOf, this]
    rw [sub_one hv, h1, add_zero]
  · have hs : 1 ≤ sub v i := hi.trans (le_sub v i)
    have h2 : subtree v t (2 * i + c) = t (sub v (2 * i + c)) := by
      rw [subtree, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [sub_child hi hc, posOf_child t hs hc, posOf_child _ hi hc, ih, h2, sub_child hi hc,
      add_assoc]

lemma subtree_congr {t t' : ℕ → TCell G} {v : ℕ} (hv : 1 ≤ v)
    (e : ∀ i, 1 ≤ i → t (sub v i) = t' (sub v i)) : subtree v t = subtree v t' := by
  funext i
  unfold subtree
  split_ifs with h0 h1
  · rfl
  · rw [← sub_one hv, e 1 le_rfl]
  · exact e i (by omega)

lemma subtree_update (t : ℕ → TCell G) {v m : ℕ} (hv : 1 ≤ v) (hm : 2 ≤ m) (c : TCell G) :
    subtree v (Function.update t (sub v m) c) = Function.update (subtree v t) m c := by
  have hne : v ≠ sub v m := by
    have := sub_strictMono v (i := 1) (j := m) le_rfl (by omega)
    rw [sub_one hv] at this
    omega
  funext i
  by_cases hi : i = m
  · subst hi
    rw [Function.update_self, subtree_two _ _ (by omega), Function.update_self]
  rw [Function.update_of_ne hi]
  unfold subtree
  split_ifs with h0 h1
  · rfl
  · rw [Function.update_of_ne hne]
  · rw [Function.update_of_ne]
    exact fun e => hi (sub_inj v (by omega) (by omega) e)

/-! ## The visits under `v` are the visits of the state at `v` -/

lemma filter_range_sub {v : ℕ} (_hv : 1 ≤ v) (m : ℕ) (hm : 1 ≤ m) (Q Q' : ℕ → Bool)
    (h0 : Q' 0 = false)
    (h1 : ∀ j, Q j = true → ∃ i, 1 ≤ i ∧ sub v i = j) (h2 : ∀ i, 1 ≤ i → Q (sub v i) = Q' i) :
    (List.range (sub v m)).filter Q = ((List.range m).filter Q').map (sub v) := by
  have hpos : ∀ i, Q' i = true → 1 ≤ i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp [h0] at hi
    · exact h
  have p1 : ((List.range (sub v m)).filter Q).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have p2 : (((List.range m).filter Q').map (sub v)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp_of_mem fun ha _ hab => ?_
    exact sub_strictMono v (hpos _ (List.mem_filter.1 ha).2) hab
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ hab hba => (lt_asymm hab hba).elim)
    p1 p2 ((List.perm_ext_iff_of_nodup p1.nodup p2.nodup).2 fun j => ?_)
  simp only [List.mem_filter, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨hj, hQ⟩
    obtain ⟨i, hi, rfl⟩ := h1 j hQ
    exact ⟨i, ⟨(sub_lt_sub_iff v hi hm).1 hj, h2 i hi ▸ hQ⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hQ⟩, rfl⟩
    have h1i := hpos i hQ
    exact ⟨sub_strictMono v h1i hi, (h2 i h1i).trans hQ⟩

lemma lastBitBack_sub (t : ℕ → TCell G) {v m : ℕ} (hv : 1 ≤ v) (hpv : Present t v)
    (h1 : 2 ^ h ≤ m) (h2 : m < 2 ^ (h + 1)) (y : G) :
    lastBitBack h t (sub v m) (posOf t v + y) = lastBit (subtree v t) m y := by
  have hm : 1 ≤ m := Nat.one_le_two_pow.trans h1
  unfold lastBitBack lastBit
  rw [sub_block_div hv h1 h2, max_eq_right hv, ← List.getLast?_filter, ← List.getLast?_filter,
    filter_range_sub hv m hm _ (fun i => decide (Present (subtree v t) i ∧
      posOf (subtree v t) i = y)), List.getLast?_map, Option.map_map]
  · cases e : (List.filter _ (List.range m)).getLast? with
    | none => rfl
    | some i =>
      have hi := (List.mem_filter.1 (List.mem_of_getLast? e)).2
      have h1i : 1 ≤ i := (of_decide_eq_true hi).1.1
      simp only [Option.map_some, Function.comp, (subtree_kids t hv h1i).2]
  · simp [Present]
  · intro j hj
    exact (under_iff hv).1 (of_decide_eq_true hj).2.2
  · intro i hi
    refine decide_eq_decide.2 ?_
    rw [present_sub t hv i hi, posOf_sub t hv i hi, add_right_inj]
    have hu : Under v (sub v i) := (under_iff hv).2 ⟨i, hi, rfl⟩
    exact ⟨fun hh => ⟨hh.1.2, hh.2.1⟩, fun hh => ⟨⟨hpv, hh.1⟩, hh.2, hu⟩⟩

lemma visitsW_sub {v : ℕ} (hv : 1 ≤ v) (φ : (ℕ → TCell G) → 𝕜) (l : List ℕ)
    (hl : ∀ m ∈ l, 2 ^ h ≤ m ∧ m < 2 ^ (h + 1)) (h1 : 1 ≤ h) (t : ℕ → TCell G)
    (hpv : Present t v) :
    visitsW (lastBitBack h) P s r p (l.map (sub v)) (fun T => φ (subtree v T)) t
      = visitsW lastBit P s r p l φ (subtree v t) := by
  induction l generalizing t with
  | nil => rfl
  | cons m l ih =>
    have hm := hl m (by simp)
    have h2 : 2 ≤ m := le_trans (by simpa using Nat.pow_le_pow_right (n := 2) (by omega) h1) hm.1
    have hl' : ∀ m ∈ l, 2 ^ h ≤ m ∧ m < 2 ^ (h + 1) := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    have hpres : Present t (sub v m) ↔ Present (subtree v t) m := by
      rw [present_sub t hv m (by omega), and_iff_right hpv]
    have hup : ∀ c : TCell G, Present (Function.update t (sub v m) c) v := by
      intro c
      refine (present_congr fun u hu => ?_).1 hpv
      have := sub_strictMono v (i := 1) (j := m) le_rfl (by omega)
      rw [sub_one hv] at this
      rw [Function.update_of_ne (by omega)]
    have hhalf : sub v m / 2 = sub v (m / 2) := by
      have e : sub v m = 2 * sub v (m / 2) + m % 2 := by
        rw [← sub_child (by omega) (by omega), Nat.div_add_mod]
      omega
    simp only [List.map_cons, visitsW, visitW, hpres]
    split_ifs
    · refine tsum_congr fun x => ?_
      rw [hhalf, posOf_sub t hv _ (by omega), add_assoc,
        lastBitBack_sub t hv hpv hm.1 hm.2]
      simp only [ih hl' _ (hup _), subtree_update t hv h2]
    · exact ih hl' t hpv

/-! ## The induction on the depth -/

/-- The sum of `f` over the states of the vertices of depth `j`. -/
def depthSum (h j : ℕ) (f : TState G h → 𝕜) (t : ℕ → TCell G) : 𝕜 :=
  ∑ v ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), if Present t v then f (stateAt h v t) else 0

lemma sum_depth_succ {M : Type*} [AddCommMonoid M] (j : ℕ) (F : ℕ → M) :
    ∑ u ∈ Finset.Ico (2 ^ (j + 1)) (2 ^ (j + 2)), F u
      = ∑ v ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ∑ c : Fin 2, F (2 * v + c) := by
  have key : ∀ a b : ℕ, a ≤ b →
      ∑ u ∈ Finset.Ico (2 * a) (2 * b), F u = ∑ v ∈ Finset.Ico a b, ∑ c : Fin 2, F (2 * v + c) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [Finset.sum_Ico_succ_top hab, ← ih, show 2 * (b + 1) = 2 * b + 1 + 1 by ring,
        Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), Fin.sum_univ_two,
        add_assoc]
      rfl
  rw [show 2 ^ (j + 2) = 2 * 2 ^ (j + 1) by ring]
  conv_lhs => rw [show 2 ^ (j + 1) = 2 * 2 ^ j by ring]
  rw [show 2 * (2 * 2 ^ j) = 2 * 2 ^ (j + 1) by ring]
  conv_lhs => arg 1; rw [show 2 * 2 ^ j = 2 * 2 ^ j from rfl]
  exact key _ _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))

/-- The function of `meanOp`: `f` summed over the states of the children of the root. -/
def childSum (h : ℕ) (f : TState G h → 𝕜) (T : ℕ → TCell G) : 𝕜 :=
  ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0

lemma childSum_congr (h1 : 1 ≤ h) (f : TState G h → 𝕜) {R R' : ℕ → TCell G}
    (e : ∀ m < 2 ^ (h + 1), R m = R' m) : childSum h f R = childSum h f R' := by
  have h4 : 4 ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (n := 2) (i := 2) (by omega) (by omega)
  have hc : ∀ c : Fin 2, childState h R c = childState h R' c := by
    intro c
    funext i
    unfold childState
    dsimp only
    rw [e]
    have hc2 := c.isLt
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · have h00 : Nat.log2 0 = 0 := by decide
      rw [h0, h00]
      omega
    have hl : Nat.log2 i < h := (Nat.log2_lt h0.ne').2 i.isLt
    have h2 : (i : ℕ) < 2 ^ (Nat.log2 i + 1) := Nat.lt_log2_self
    have h3 : 2 ^ (Nat.log2 i + 2) ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : (1 + (c : ℕ)) * 2 ^ Nat.log2 i ≤ 2 * 2 ^ Nat.log2 i :=
      Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ] at h2
    rw [pow_succ, pow_succ] at h3
    omega
  unfold childSum
  rw [e 1 (by omega)]
  simp only [hc]

lemma meanOp_eq (f : TState G h → 𝕜) (t : TState G h) :
    meanOp P s r p f t
      = visitsW lastBit P s r p (List.range' (2 ^ h) (2 ^ h)) (childSum h f) t.tree := by
  rw [meanOp, visits_eq]
  rfl

lemma childState_subtree {v : ℕ} (hv : 1 ≤ v) (t : ℕ → TCell G) (c : Fin 2) :
    childState h (subtree v t) c = stateAt h (2 * v + c) t := by
  funext i
  have hw : 2 ≤ 2 + (c : ℕ) := by omega
  have hsw : sub v (2 + (c : ℕ)) = 2 * v + c := by
    have := sub_child (v := v) (i := 1) (c := c) le_rfl c.isLt
    rwa [sub_one hv] at this
  have key : ∀ R : ℕ → TCell G, childState h R c i = subtree (2 + (c : ℕ)) R i := by
    intro R
    have h1 : Nat.log2 1 = 0 := by decide
    have e : ∀ a : ℕ, a + (1 + (c : ℕ)) * 2 ^ Nat.log2 a = sub (2 + c) a := by
      intro a
      rw [sub, show 2 + (c : ℕ) - 1 = 1 + c by omega]
    unfold childState subtree
    dsimp only
    split_ifs with h0 h2
    · rfl
    · rw [h2, h1, pow_zero, mul_one, show 1 + (1 + (c : ℕ)) = 2 + c by omega]
    · rw [e]
  rw [key]
  show _ = subtree (2 * v + c) t i
  by_cases h0 : (i : ℕ) = 0
  · rw [h0]
    rfl
  by_cases h2 : (i : ℕ) = 1
  · rw [h2, subtree_root, subtree_root, subtree_two _ _ hw, hsw]
  · have hi : 2 ≤ (i : ℕ) := by omega
    have h3 : 2 ≤ sub (2 + c) i := hi.trans (le_sub _ _)
    rw [subtree_two _ _ hi, subtree_two _ _ hi, subtree_two _ _ h3]
    congr 1
    have hl : Nat.log2 (sub (2 + c) i) = 1 + Nat.log2 i := by
      have hlw : Nat.log2 (2 + (c : ℕ)) = 1 := log2_of_mem (by omega) (by omega)
      have a1 := mul_le_sub (v := 2 + c) (i := i) (by omega) (by omega)
      have a2 := sub_lt_mul (v := 2 + c) (i := i) (by omega)
      have a3 : 2 ^ 1 ≤ 2 + (c : ℕ) := by omega
      have a4 : 2 + (c : ℕ) < 2 ^ (1 + 1) := by omega
      refine log2_of_mem ?_ ?_
      · rw [pow_add]
        exact (Nat.mul_le_mul_right _ a3).trans a1
      · rw [add_right_comm, pow_add]
        exact a2.trans_le (Nat.mul_le_mul_right _ a4)
    unfold sub at hl ⊢
    rw [hl, pow_add]
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    rw [show 2 + (c : ℕ) - 1 = 1 + c by omega, show (w + 1 - 1) = w by omega,
      show 2 * (w + 1) + (c : ℕ) - 1 = 1 + c + 2 * w by omega]
    ring

variable (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1)
include hP0 hP

lemma isBdd_meanOp {f : TState G h → 𝕜} (hf : IsBdd f) : IsBdd (meanOp P s r p f) := by
  have hc : IsBdd (childSum h f) := by
    refine isBdd_sum _ fun j _ => isBdd_ite ?_ isBdd_zero
    obtain ⟨B, hB⟩ := hf
    exact ⟨B, fun _ => hB _⟩
  obtain ⟨B, hB⟩ := isBdd_visitsW (L := lastBit) (s := s) (r := r) (p := p) hP0 hP hc
    (List.range' (2 ^ h) (2 ^ h))
  exact ⟨B, fun t => by rw [meanOp_eq]; exact hB _⟩

/-- One level: visiting the vertices of depth `j + h` turns the sum at depth `j + 1` into the sum of
`meanOp f` at depth `j`. -/
lemma step_level (h1 : 1 ≤ h) {f : TState G h → 𝕜} (hf : IsBdd f) (j : ℕ) (t : ℕ → TCell G)
    (hb : ∀ i, 2 ^ (j + h) ≤ i → t i = blank) :
    visitsW (lastBitBack h) P s r p (List.range' (2 ^ (j + h)) (2 ^ (j + h)))
        (depthSum h (j + 1) f) t
      = depthSum h j (meanOp P s r p f) t := by
  set g : ℕ → (ℕ → TCell G) → 𝕜 :=
    fun v T => if Present T v then childSum h f (subtree v T) else 0 with hg
  have hdec : depthSum h (j + 1) f
      = fun T => ∑ v ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g v T := by
    funext T
    unfold depthSum
    rw [sum_depth_succ]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv1 : 1 ≤ v := Nat.one_le_two_pow.trans (Finset.mem_Ico.1 hv).1
    by_cases hpv : Present T v
    · rw [hg]
      simp only [hpv, ite_true, childSum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hk : (subtree v T 1).kids = (T v).kids := by
        rw [(subtree_kids T hv1 le_rfl).1, sub_one hv1]
      simp only [present_child T hv1 c.isLt, hpv, true_and, hk, childState_subtree hv1]
    · rw [hg]
      simp only [hpv, ite_false]
      refine Finset.sum_eq_zero fun c _ => ite_eq_right fun hc => hpv ?_
      exact ((present_child T hv1 c.isLt).1 hc).1
  have hbdd : ∀ v, IsBdd (g v) := by
    intro v
    have hc : IsBdd (childSum (G := G) h f) := by
      refine isBdd_sum _ fun j _ => isBdd_ite ?_ isBdd_zero
      obtain ⟨B, hB⟩ := hf
      exact ⟨B, fun _ => hB _⟩
    obtain ⟨B, hB⟩ := hc
    exact isBdd_ite ⟨B, fun _ => hB _⟩ isBdd_zero
  rw [hdec, visitsW_sum hP0 hP _ fun v _ => hbdd v]
  unfold depthSum
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hv0, hv2⟩ := Finset.mem_Ico.1 hv
  have hv1 : 1 ≤ v := Nat.one_le_two_pow.trans hv0
  have hph : 0 < 2 ^ h := by positivity
  have hlo : 2 ^ (j + h) ≤ v * 2 ^ h := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hv0
  have hhi : (v + 1) * 2 ^ h ≤ 2 ^ (j + h) + 2 ^ (j + h) := by
    refine (Nat.mul_le_mul_right _ hv2).trans_eq ?_
    rw [pow_add, pow_succ]
    ring
  have hvlt : v < 2 ^ (j + h) := by
    refine hv2.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hsplit : List.range' (2 ^ (j + h)) (2 ^ (j + h))
      = List.range' (2 ^ (j + h)) (v * 2 ^ h - 2 ^ (j + h))
        ++ (List.range' (v * 2 ^ h) (2 ^ h)
          ++ List.range' ((v + 1) * 2 ^ h) (2 ^ (j + h) + 2 ^ (j + h) - (v + 1) * 2 ^ h)) := by
    have e1 : (v + 1) * 2 ^ h = v * 2 ^ h + 2 ^ h := by ring
    obtain ⟨d, hd⟩ : ∃ d, v * 2 ^ h = 2 ^ (j + h) + d := ⟨v * 2 ^ h - 2 ^ (j + h), by omega⟩
    rw [e1, List.range'_append_1, hd, show 2 ^ (j + h) + d - 2 ^ (j + h) = d by omega,
      List.range'_append_1]
    congr 1
    omega
  -- the value of the block of `v` on the trees which the earlier visits reach
  have hG : ∀ T : ℕ → TCell G, (∀ u, u < 2 ^ (j + h) ∨ v * 2 ^ h ≤ u → T u = t u) →
      visitsW (lastBitBack h) P s r p (List.range' (v * 2 ^ h) (2 ^ h)) (g v) T
        = if Present t v then meanOp P s r p f (stateAt h v t) else 0 := by
    intro T hT
    have hpres : Present T v ↔ Present t v :=
      present_congr fun u hu => hT u (Or.inl (by omega))
    have hsubT : ∀ T' : ℕ → TCell G, (∀ i ∉ List.range' (v * 2 ^ h) (2 ^ h), T' i = T i) →
        (Present T' v ↔ Present t v) := by
      intro T' e
      refine (present_congr fun u hu => e u ?_).trans hpres
      rw [List.mem_range'_1]
      omega
    split_ifs with hpv
    · have hcongr : visitsW (lastBitBack h) P s r p (List.range' (v * 2 ^ h) (2 ^ h)) (g v) T
          = visitsW (lastBitBack h) P s r p (List.range' (v * 2 ^ h) (2 ^ h))
              (fun T' => childSum h f (subtree v T')) T := by
        refine visitsW_congr _ _ fun T' e => ?_
        simp only [hg, (hsubT T' e).2 hpv, ite_true]
      have htree : subtree v T = (stateAt h v t).tree := by
        funext i
        unfold TState.tree stateAt
        by_cases hi : i < 2 ^ h
        · rw [dite_eq_left hi]
          unfold subtree
          split_ifs with h0 h2
          · rfl
          · rw [hT v (Or.inl hvlt)]
          · have hk : Nat.log2 i ≤ h - 1 := by
              have := (Nat.log2_lt h0).2 hi
              omega
            refine hT _ (Or.inl ((sub_lt_mul (i := i) hv1).trans_le ?_))
            refine (Nat.mul_le_mul hv2 (Nat.pow_le_pow_right (by omega) hk)).trans_eq ?_
            rw [← pow_add]
            congr 1
            omega
        · rw [dite_eq_right hi]
          have h0 : i ≠ 0 := by omega
          have hk : h ≤ Nat.log2 i := (Nat.le_log2 h0).2 (Nat.le_of_not_lt hi)
          have b : v * 2 ^ h ≤ sub v i :=
            (Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by omega) hk)).trans
              (mul_le_sub hv1 (by omega))
          have h21 : 1 < 2 ^ h := Nat.one_lt_two_pow (by omega)
          rw [subtree_two _ _ (by omega), hT _ (Or.inr b), hb _ (hlo.trans b)]
      have hl : ∀ m ∈ List.range' (2 ^ h) (2 ^ h), 2 ^ h ≤ m ∧ m < 2 ^ (h + 1) := by
        intro m hm
        rw [List.mem_range'_1] at hm
        rw [pow_succ]
        omega
      rw [hcongr, ← map_sub_range' hv1, visitsW_sub hv1 _ _ hl h1 T (hpres.2 hpv), meanOp_eq, htree]
    · refine visitsW_of_const hP _ _ _ fun T' e => ?_
      simp only [hg, (hsubT T' e).not.2 hpv, ite_false]
  rw [hsplit, visitsW_append, visitsW_append]
  have hsuf : visitsW (lastBitBack h) P s r p
      (List.range' ((v + 1) * 2 ^ h) (2 ^ (j + h) + 2 ^ (j + h) - (v + 1) * 2 ^ h)) (g v)
        = g v := by
    funext T
    refine visitsW_of_const hP _ _ _ fun T' e => ?_
    have e' : ∀ u, u < (v + 1) * 2 ^ h → T' u = T u := by
      intro u hu
      refine e u ?_
      rw [List.mem_range'_1]
      omega
    have hvv : v < (v + 1) * 2 ^ h :=
      lt_of_lt_of_le (Nat.lt_succ_self v) (Nat.le_mul_of_pos_right _ hph)
    have hpres : Present T' v ↔ Present T v := present_congr fun u hu => e' u (by omega)
    have hsum : childSum h f (subtree v T') = childSum h f (subtree v T) := by
      refine childSum_congr h1 f fun m hm => ?_
      unfold subtree
      split_ifs with h0 h2
      · rfl
      · rw [e' v hvv]
      · have hk : Nat.log2 m ≤ h := Nat.le_of_lt_succ ((Nat.log2_lt h0).2 hm)
        refine e' _ ((sub_lt_mul (i := m) hv1).trans_le ?_)
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
    simp only [hg, hpres, hsum]
  rw [hsuf]
  refine (visitsW_of_const hP _ _ _ fun T e => hG T fun u hu => e u ?_).trans rfl
  rw [List.mem_range'_1]
  omega

end ArwLongrange.TreeVisits
