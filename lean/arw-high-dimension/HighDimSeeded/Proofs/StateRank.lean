/-
The five identities at `tau = 0`.  Every new vertex then takes a step along an unused axis, so its
position is new, its old bit is the proposed one and its visit is a first one.  The tree of states
is then a branching process with four independent bits at each vertex: a vertex has
`p (u + r)` children in the mean, and `h` generations after a state the vertices alive were all
born during these generations, one independent tree of depth `h` at each pending jump.
-/
import HighDimSeeded.Shared
import HighDimSeeded.Proofs.Shared.Index

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

open Index (gen_lt_iff gen_child gen_subIx subIx_zero subIx_child subIx_lt_iff)

/-! ### The bits of a new vertex -/

/-- Old bit, fresh bit, first visit and the two children: the second component of a node. -/
private abbrev Bits := Bool × Bool × Bool × Bool × Bool

/-- Fresh bit, proposed old bit and the two retentions. -/
private abbrev Coins := Bool × Bool × Bool × Bool

private def born (c : Coins) : Bits :=
  (c.2.1, c.1, true, c.2.2.1 && !(c.1 && !c.2.1), c.2.2.2 && (c.2.1 && !c.1))

private def bern (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

private noncomputable def bw (lam r p : ℝ) (c : Coins) : ℝ :=
  bern (sOf lam) c.1 * bern r c.2.1 * bern p c.2.2.1 * bern p c.2.2.2

private noncomputable def av (lam r p : ℝ) (f : Coins → ℝ) : ℝ := ∑ c, bw lam r p c * f c

private def ind (b : Bool) : ℝ := if b then 1 else 0

variable (lam r p : ℝ)

private lemma av_const (x : ℝ) : av lam r p (fun _ => x) = x := by
  simp [av, bw, bern, Fintype.sum_prod_type]
  ring

private lemma av_add (f g : Coins → ℝ) :
    av lam r p (fun c => f c + g c) = av lam r p f + av lam r p g := by
  simp only [av, mul_add, Finset.sum_add_distrib]

private lemma av_mul (x : ℝ) (f : Coins → ℝ) :
    av lam r p (fun c => x * f c) = x * av lam r p f := by
  simp only [av, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

private lemma av_sum {ι : Type*} (s : Finset ι) (f : ι → Coins → ℝ) :
    av lam r p (fun c => ∑ i ∈ s, f i c) = ∑ i ∈ s, av lam r p (f i) := by
  simp only [av, Finset.mul_sum]
  exact Finset.sum_comm

private lemma av_kids :
    av lam r p (fun c => ind (born c).2.2.2.1 + ind (born c).2.2.2.2) = p * (uOf lam + r) := by
  simp [av, bw, bern, born, ind, uOf, Fintype.sum_prod_type]
  ring

private lemma av_kids_seed :
    av lam r p (fun c => ind (born (c.1, false, c.2.2)).2.2.2.1 +
      ind (born (c.1, false, c.2.2)).2.2.2.2) = p * uOf lam := by
  simp [av, bw, bern, born, ind, uOf, Fintype.sum_prod_type]
  ring

/-! ### The branching process on unlabelled binary trees -/

private inductive Tr where
  | nil : Tr
  | node (n : Bits) (a b : Tr) : Tr

/-- Add one generation, at relative depth `d`.  `flag` says whether the vertex at depth `0`
exists; it is read only when `d = 0`. -/
private noncomputable def grow : ℕ → Bool → Tr → (Tr → ℝ) → ℝ
  | 0, flag, _, φ => if flag then av lam r p (fun c => φ (.node (born c) .nil .nil)) else φ .nil
  | _ + 1, _, .nil, φ => φ .nil
  | d + 1, _, .node n a b, φ =>
    grow d n.2.2.2.1 a fun a' => grow d n.2.2.2.2 b fun b' => φ (.node n a' b')

/-- The number of pending vertices at depth `d`. -/
private def cnt : ℕ → Bool → Tr → ℝ
  | 0, flag, _ => ind flag
  | _ + 1, _, .nil => 0
  | d + 1, _, .node n a b => cnt d n.2.2.2.1 a + cnt d n.2.2.2.2 b

/-- The sum of `f` over the subtrees of the vertices at depth `k`. -/
private def atDepth : ℕ → Tr → (Tr → ℝ) → ℝ
  | _, .nil, _ => 0
  | 0, .node n a b, f => f (.node n a b)
  | k + 1, .node _ a b, f => atDepth k a f + atDepth k b f

private lemma grow_const (d : ℕ) (flag : Bool) (τ : Tr) (x : ℝ) :
    grow lam r p d flag τ (fun _ => x) = x := by
  induction d generalizing flag τ with
  | zero => cases flag <;> simp [grow, av_const]
  | succ d ih => cases τ <;> simp [grow, ih]

private lemma grow_add (d : ℕ) (flag : Bool) (τ : Tr) (f g : Tr → ℝ) :
    grow lam r p d flag τ (fun a => f a + g a) =
      grow lam r p d flag τ f + grow lam r p d flag τ g := by
  induction d generalizing flag τ f g with
  | zero => cases flag <;> simp [grow, av_add]
  | succ d ih => cases τ <;> simp [grow, ih]

private lemma grow_mul (d : ℕ) (flag : Bool) (τ : Tr) (x : ℝ) (f : Tr → ℝ) :
    grow lam r p d flag τ (fun a => x * f a) = x * grow lam r p d flag τ f := by
  induction d generalizing flag τ f with
  | zero => cases flag <;> simp [grow, av_mul]
  | succ d ih => cases τ <;> simp [grow, ih]

private lemma grow_flag (d : ℕ) (f g : Bool) (τ : Tr) (φ : Tr → ℝ) :
    grow lam r p (d + 1) f τ φ = grow lam r p (d + 1) g τ φ := by
  cases τ <;> rfl

private lemma cnt_flag (d : ℕ) (f g : Bool) (τ : Tr) : cnt (d + 1) f τ = cnt (d + 1) g τ := by
  cases τ <;> rfl

private lemma grow_cnt (d : ℕ) (flag : Bool) (τ : Tr) :
    grow lam r p d flag τ (cnt (d + 1) true) = p * (uOf lam + r) * cnt d flag τ := by
  induction d generalizing flag τ with
  | zero =>
    cases flag
    · simp [grow, cnt, ind]
    · simpa [grow, cnt, ind] using av_kids lam r p
  | succ d ih =>
    cases τ with
    | nil => simp [grow, cnt]
    | node n a b =>
      have e : ∀ a' b', cnt (d + 2) true (.node n a' b') =
          cnt (d + 1) true a' + cnt (d + 1) true b' := fun a' b' => by
        rw [cnt, cnt_flag d n.2.2.2.1 true, cnt_flag d n.2.2.2.2 true]
      simp only [grow, e, grow_add, grow_const, ih]
      rw [cnt]
      ring

private lemma grow_atDepth_lt (k d : ℕ) (hk : k < d) (flag : Bool) (τ : Tr) (f : Tr → ℝ) :
    grow lam r p d flag τ (fun a => atDepth k a f) =
      atDepth k τ (fun v => grow lam r p (d - k) true v f) := by
  induction k generalizing d flag τ with
  | zero =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    cases τ with
    | nil => simp [grow, atDepth]
    | node n a b => simp [grow, atDepth]
  | succ k ih =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    cases τ with
    | nil => simp [grow, atDepth]
    | node n a b =>
      simp only [grow, atDepth, grow_add, grow_const, Nat.succ_sub_succ]
      rw [ih e (by omega), ih e (by omega)]

private lemma grow_atDepth (d : ℕ) (flag : Bool) (τ : Tr) (f : Tr → ℝ) :
    grow lam r p d flag τ (fun a => atDepth d a f) =
      cnt d flag τ * av lam r p (fun c => f (.node (born c) .nil .nil)) := by
  induction d generalizing flag τ with
  | zero => cases flag <;> simp [grow, atDepth, cnt, ind]
  | succ d ih =>
    cases τ with
    | nil => simp [grow, atDepth, cnt]
    | node n a b =>
      simp only [grow, atDepth, grow_add, grow_const, ih, cnt]
      ring

/-- One application of the matrix, for a function of the shape of a state of depth `m + 1`. -/
private noncomputable def next (m : ℕ) (φ : Tr → ℝ) : Tr → ℝ
  | .nil => 0
  | .node n a b =>
    grow lam r p m n.2.2.2.1 a (fun u => atDepth 0 u φ) +
      grow lam r p m n.2.2.2.2 b (fun u => atDepth 0 u φ)

private noncomputable def phi (m : ℕ) (φ : Tr → ℝ) : ℕ → Tr → ℝ
  | 0 => φ
  | k + 1 => fun v => grow lam r p (m - k) true v (phi m φ k)

private lemma next_iter_lt (m : ℕ) (φ : Tr → ℝ) (k : ℕ) (hk : k ≤ m) (u : Tr) :
    atDepth 0 u ((next lam r p m)^[k] φ) = atDepth k u (phi lam r p m φ k) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    cases u with
    | nil => simp [atDepth]
    | node n a b =>
      have e : (fun u => atDepth 0 u ((next lam r p m)^[k] φ)) =
          fun u => atDepth k u (phi lam r p m φ k) := funext (ih (by omega))
      rw [atDepth, Function.iterate_succ_apply', next, e,
        grow_atDepth_lt lam r p k m (by omega), grow_atDepth_lt lam r p k m (by omega), atDepth]
      rfl

/-- The tree of depth `d + 1` below a root with the bits `n`. -/
private noncomputable def fromRoot (n : Bits) : ℕ → (Tr → ℝ) → ℝ
  | 0, φ => φ (.node n .nil .nil)
  | d + 1, φ => fromRoot n d (fun v => grow lam r p (d + 1) true v φ)

private lemma fromRoot_phi (n : Bits) (m : ℕ) (φ : Tr → ℝ) (k : ℕ) (hk : k ≤ m) :
    fromRoot lam r p n (m - k) (phi lam r p m φ k) = fromRoot lam r p n m φ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih (by omega)]
    obtain ⟨e, he⟩ : ∃ e, m - k = e + 1 := ⟨m - k - 1, by omega⟩
    rw [show m - (k + 1) = e by omega, he, fromRoot, phi, he]

private lemma next_iter (m : ℕ) (φ : Tr → ℝ) (τ : Tr) :
    (next lam r p m)^[m + 1] φ τ =
      cnt (m + 1) true τ * av lam r p (fun c => fromRoot lam r p (born c) m φ) := by
  rw [Function.iterate_succ_apply']
  cases τ with
  | nil => simp [next, cnt]
  | node n a b =>
    have e : (fun u => atDepth 0 u ((next lam r p m)^[m] φ)) =
        fun u => atDepth m u (phi lam r p m φ m) := funext (next_iter_lt lam r p m φ m le_rfl)
    have e' : (fun c => phi lam r p m φ m (.node (born c) .nil .nil)) =
        fun c => fromRoot lam r p (born c) m φ := by
      funext c
      rw [← fromRoot_phi lam r p (born c) m φ m le_rfl, Nat.sub_self, fromRoot]
    rw [next, e, grow_atDepth, grow_atDepth, e', cnt]
    ring

private lemma fromRoot_mul (n : Bits) (d : ℕ) (x : ℝ) (f : Tr → ℝ) :
    fromRoot lam r p n d (fun a => x * f a) = x * fromRoot lam r p n d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [fromRoot, fromRoot, ← ih]
    simp only [grow_mul]

private lemma fromRoot_cnt (n : Bits) (d : ℕ) :
    fromRoot lam r p n d (cnt (d + 1) true) =
      (p * (uOf lam + r)) ^ d * (ind n.2.2.2.1 + ind n.2.2.2.2) := by
  induction d with
  | zero => simp [fromRoot, cnt]
  | succ d ih =>
    rw [fromRoot]
    simp only [grow_cnt]
    rw [fromRoot_mul, ih, pow_succ]
    ring

private lemma fromRoot_root (n : Bits) (d : ℕ) (φ : Tr → ℝ) (x : ℝ)
    (h : ∀ a b, φ (.node n a b) = x) : fromRoot lam r p n d φ = x := by
  induction d generalizing φ with
  | zero => exact h _ _
  | succ d ih =>
    refine ih _ fun a b => ?_
    simp only [grow, h, grow_const]

/-! ### Heap indices -/

private lemma subIx_lt (w i h : ℕ) (hw : w < 2) (hi : i < 2 ^ h - 1) :
    subIx w i < 2 ^ (h + 1) - 1 :=
  (subIx_lt_iff w i h hw).2 hi

private lemma subIx_ge (w i m : ℕ) (hw : w < 2) (hi : 2 ^ m - 1 ≤ i) :
    2 ^ (m + 1) - 1 ≤ subIx w i := by
  have h1 := (gen_lt_iff i m).not.1 (by omega)
  have h2 := (gen_lt_iff (subIx w i) (m + 1)).not.2 (by rw [gen_subIx w i hw]; omega)
  omega

private lemma child_cases (j : ℕ) (hj : j ≠ 0) : ∃ i c, c < 2 ∧ j = 2 * i + 1 + c :=
  ⟨(j - 1) / 2, (j - 1) % 2, Nat.mod_lt _ two_pos, by omega⟩

/-! ### Forests and their trees -/

private def treeOf {h : ℕ} (F : Forest h) : ℕ → ℕ → Tr
  | 0, _ => .nil
  | d + 1, k =>
    match F k with
    | none => .nil
    | some n => .node n.2 (treeOf F d (2 * k + 1)) (treeOf F d (2 * k + 2))

/-- The `d`-th generation below `k`. -/
private def gl (k d : ℕ) : List ℕ := List.range' ((k + 1) * 2 ^ d - 1) (2 ^ d)

private lemma gl_start (k d : ℕ) : (2 * k + 1 + 1) * 2 ^ d - 1 = (k + 1) * 2 ^ (d + 1) - 1 := by
  rw [pow_succ]
  ring_nf

private lemma gl_next (k d : ℕ) :
    (k + 1) * 2 ^ (d + 1) - 1 + 2 ^ d = (2 * k + 2 + 1) * 2 ^ d - 1 := by
  have h0 : 0 < 2 ^ d := by positivity
  have e : (2 * k + 2 + 1) * 2 ^ d = (k + 1) * 2 ^ (d + 1) + 2 ^ d := by rw [pow_succ]; ring
  have h1 : 0 < (k + 1) * 2 ^ (d + 1) := by positivity
  omega

private lemma gl_succ (k d : ℕ) : gl k (d + 1) = gl (2 * k + 1) d ++ gl (2 * k + 2) d := by
  unfold gl
  rw [← gl_next k d, gl_start, List.range'_append_1, pow_succ, Nat.mul_two]

private lemma treeOf_congr {h : ℕ} (F G : Forest h) (d k : ℕ)
    (e : ∀ j < (k + 2) * 2 ^ d - 1, G j = F j) : treeOf G (d + 1) k = treeOf F (d + 1) k := by
  induction d generalizing k with
  | zero =>
    have : G k = F k := e k (by simp)
    simp only [treeOf, this]
  | succ d ih =>
    have h0 : 0 < 2 ^ d := by positivity
    have h1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    have hk : G k = F k := by
      refine e k ?_
      have : (k + 2) * 2 ≤ (k + 2) * 2 ^ (d + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hc : ∀ c, c = 2 * k + 1 ∨ c = 2 * k + 2 → treeOf G (d + 1) c = treeOf F (d + 1) c := by
      intro c hc
      refine ih c fun j hj => e j ?_
      have h2 : (c + 2) * 2 ^ d ≤ (2 * (k + 2)) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      have h3 : (2 * (k + 2)) * 2 ^ d = (k + 2) * 2 ^ (d + 1) := by rw [h1]; ring
      omega
    rw [treeOf, treeOf.eq_2 F, hk, hc _ (Or.inl rfl), hc _ (Or.inr rfl)]

/-! ### The exploration at `tau = 0` -/

private noncomputable def add {h : ℕ} (F : Forest h) (k : ℕ) (c : Coins) : Forest h :=
  if hl : axesBefore F k < 2 ^ (h + 1) then
    Function.update F k (some ((⟨axesBefore F k, hl⟩, true), born c))
  else F

private noncomputable def run {h : ℕ} (Φ : Forest h → ℝ) : List ℕ → Forest h → ℝ
  | [], F => Φ F
  | k :: ks, F =>
    if pending F k then av lam r p (fun c => run Φ ks (add F k c)) else run Φ ks F

private structure Inv {h : ℕ} (F : Forest h) (a : ℕ) : Prop where
  none : ∀ j, a ≤ j → F j = none
  axis : ∀ j n, F j = some n → n.1.1.val ≤ a
  cons : ∀ j, 0 < j → j < a → (F j).isSome = pending F j

private def Dist {h : ℕ} (F : Forest h) : Prop :=
  ∀ i j n m, i ≠ 0 → j ≠ 0 → F i = some n → F j = some m → n.1.1 = m.1.1 → i = j

private lemma axesBefore_le {h : ℕ} {F : Forest h} {a : ℕ} (hF : Inv F a) :
    axesBefore F a ≤ a + 1 := by
  refine Finset.sup_le fun j _ => ?_
  split
  · omega
  · cases hj : F j with
    | none => simp
    | some n => simpa [Node.step] using hF.axis j n hj

private lemma axis_lt_axesBefore {h : ℕ} {F : Forest h} {k j : ℕ} {n : Node h} (hjk : j < k)
    (hj0 : j ≠ 0) (hj : F j = some n) : n.1.1.val < axesBefore F k := by
  have := Finset.le_sup (f := fun j => if j = 0 then 0 else
    (F j).elim 0 (fun n => n.step.1.val + 1)) (Finset.mem_range.2 hjk)
  simp only [hj0, ite_false, hj, Option.elim_some, Node.step] at this
  exact this

private lemma pending_congr {h : ℕ} {F G : Forest h} {j : ℕ} (e : G (parent j) = F (parent j)) :
    pending G j = pending F j := by
  unfold pending
  rw [e]

private lemma add_eq {h : ℕ} {F : Forest h} {a : ℕ} (hF : Inv F a) (ha : a + 1 < 2 ^ (h + 1))
    (c : Coins) : ∃ hl : axesBefore F a < 2 ^ (h + 1),
      add F a c = Function.update F a (some ((⟨axesBefore F a, hl⟩, true), born c)) := by
  have hl : axesBefore F a < 2 ^ (h + 1) := lt_of_le_of_lt (axesBefore_le hF) ha
  exact ⟨hl, by rw [add, dite_eq_left hl]⟩

private lemma add_ne {h : ℕ} (F : Forest h) (a : ℕ) (c : Coins) (j : ℕ) (hj : j ≠ a) :
    add F a c j = F j := by
  unfold add
  split
  · exact Function.update_of_ne hj _ _
  · rfl

private lemma inv_add {h : ℕ} {F : Forest h} {a : ℕ} (hF : Inv F a) (h1 : 1 ≤ a)
    (ha : a + 1 < 2 ^ (h + 1)) (hp : pending F a = true) (c : Coins) : Inv (add F a c) (a + 1) := by
  obtain ⟨hl, e⟩ := add_eq hF ha c
  refine ⟨fun j hj => ?_, fun j n hj => ?_, fun j hj0 hj => ?_⟩
  · rw [add_ne _ _ _ _ (by omega)]
    exact hF.none j (by omega)
  · rw [e] at hj
    rcases eq_or_ne j a with rfl | hja
    · rw [Function.update_self, Option.some.injEq] at hj
      subst hj
      exact axesBefore_le hF
    · rw [Function.update_of_ne hja] at hj
      exact (hF.axis j n hj).trans (by omega)
  · have hpj : parent j < a := by unfold parent; omega
    rw [pending_congr (add_ne _ _ _ _ (ne_of_lt hpj))]
    rcases eq_or_ne j a with rfl | hja
    · rw [e, Function.update_self, hp]
      rfl
    · rw [add_ne _ _ _ _ hja]
      exact hF.cons j hj0 (by omega)

private lemma inv_skip {h : ℕ} {F : Forest h} {a : ℕ} (hF : Inv F a) (hp : pending F a = false) :
    Inv F (a + 1) := by
  refine ⟨fun j hj => hF.none j (by omega), fun j n hj => (hF.axis j n hj).trans (by omega),
    fun j hj0 hj => ?_⟩
  rcases eq_or_ne j a with rfl | hja
  · rw [hF.none j le_rfl, hp]
    rfl
  · exact hF.cons j hj0 (by omega)

private lemma dist_add {h : ℕ} {F : Forest h} {a : ℕ} (hF : Inv F a) (hD : Dist F)
    (ha : a + 1 < 2 ^ (h + 1)) (c : Coins) : Dist (add F a c) := by
  obtain ⟨hl, e⟩ := add_eq hF ha c
  have key : ∀ j n, j ≠ a → j ≠ 0 → F j = some n → n.1.1.val ≠ axesBefore F a := by
    intro j n _ hj0 hj
    have hja : j < a := by
      by_contra hc
      rw [hF.none j (by omega)] at hj
      cases hj
    exact ne_of_lt (axis_lt_axesBefore hja hj0 hj)
  intro i j n m hi hj hin hjm hnm
  rw [e] at hin hjm
  rcases eq_or_ne i a with hia | hia <;> rcases eq_or_ne j a with hja | hja
  · rw [hia, hja]
  · rw [hia, Function.update_self, Option.some.injEq] at hin
    rw [Function.update_of_ne hja] at hjm
    subst hin
    exact absurd (congrArg Fin.val hnm).symm (key j m hja hj hjm)
  · rw [hja, Function.update_self, Option.some.injEq] at hjm
    rw [Function.update_of_ne hia] at hin
    subst hjm
    exact absurd (congrArg Fin.val hnm) (key i n hia hi hin)
  · rw [Function.update_of_ne hia] at hin
    rw [Function.update_of_ne hja] at hjm
    exact hD i j n m hi hj hin hjm hnm

private lemma run_append {h : ℕ} (Φ : Forest h → ℝ) (ks ls : List ℕ) (F : Forest h) :
    run lam r p Φ (ks ++ ls) F = run lam r p (fun G => run lam r p Φ ls G) ks F := by
  induction ks generalizing F with
  | nil => rfl
  | cons k ks ih => simp only [List.cons_append, run, ih]

private lemma run_const {h : ℕ} (x : ℝ) (ks : List ℕ) (F : Forest h) :
    run lam r p (fun _ => x) ks F = x := by
  induction ks generalizing F with
  | nil => rfl
  | cons k ks ih => simp [run, ih, av_const]

private lemma run_add {h : ℕ} (f g : Forest h → ℝ) (ks : List ℕ) (F : Forest h) :
    run lam r p (fun G => f G + g G) ks F = run lam r p f ks F + run lam r p g ks F := by
  induction ks generalizing F with
  | nil => rfl
  | cons k ks ih =>
    simp only [run, ih]
    split
    · rw [av_add]
    · rfl

private lemma run_mul {h : ℕ} (x : ℝ) (f : Forest h → ℝ) (ks : List ℕ) (F : Forest h) :
    run lam r p (fun G => x * f G) ks F = x * run lam r p f ks F := by
  induction ks generalizing F with
  | nil => rfl
  | cons k ks ih =>
    simp only [run, ih]
    split
    · rw [av_mul]
    · rfl

private lemma run_sum {h : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Forest h → ℝ) (ks : List ℕ)
    (F : Forest h) :
    run lam r p (fun G => ∑ i ∈ s, f i G) ks F = ∑ i ∈ s, run lam r p (f i) ks F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [run_const]
  | insert i s hi ih => simp only [Finset.sum_insert hi, run_add, ih]

/-- Two explorations with the same coins give the same value if a relation which is preserved by
each step implies that the final values agree. -/
private lemma run_pair {h : ℕ} (R : ℕ → Forest h → Forest h → Prop)
    (hp : ∀ a F G, R a F G → pending G a = pending F a)
    (hs : ∀ a F G, R a F G → a + 1 < 2 ^ (h + 1) → pending F a = true →
      ∀ c, R (a + 1) (add F a c) (add G a c))
    (hn : ∀ a F G, R a F G → pending F a = false → R (a + 1) F G)
    (Φ Ψ : Forest h → ℝ) (n a : ℕ) (hb : a + n < 2 ^ (h + 1)) (F G : Forest h) (hR : R a F G)
    (he : ∀ F' G', R (a + n) F' G' → Φ F' = Ψ G') :
    run lam r p Φ (List.range' a n) F = run lam r p Ψ (List.range' a n) G := by
  induction n generalizing a F G with
  | zero => exact he _ _ hR
  | succ n ih =>
    have hend : a + 1 + n = a + (n + 1) := by omega
    rw [List.range'_succ]
    simp only [run, hp a F G hR]
    cases hpa : pending F a
    · simp only [Bool.false_eq_true, ite_false]
      exact ih (a + 1) (by omega) F G (hn a F G hR hpa) (hend ▸ he)
    · simp only [ite_true]
      refine congrArg _ (funext fun c => ?_)
      exact ih (a + 1) (by omega) _ _ (hs a F G hR (by omega) hpa c) (hend ▸ he)

private lemma run_congr {h : ℕ} (Φ Ψ : Forest h → ℝ) (n a : ℕ) (hb : a + n < 2 ^ (h + 1))
    (h1 : 1 ≤ a) (F : Forest h) (hF : Inv F a)
    (he : ∀ G, Inv G (a + n) → (∀ j < a, G j = F j) → Φ G = Ψ G) :
    run lam r p Φ (List.range' a n) F = run lam r p Ψ (List.range' a n) F := by
  refine run_pair lam r p
    (fun b G G' => G = G' ∧ a ≤ b ∧ Inv G b ∧ ∀ j < a, G j = F j)
    (fun b G G' hR => by rw [hR.1]) ?_ ?_ Φ Ψ n a hb F F ⟨rfl, le_rfl, hF, fun _ _ => rfl⟩ ?_
  · rintro b G G' ⟨rfl, hab, hG, hGF⟩ hb' hpb c
    refine ⟨rfl, by omega, inv_add hG (by omega) hb' hpb c, fun j hj => ?_⟩
    rw [add_ne _ _ _ _ (by omega)]
    exact hGF j hj
  · rintro b G G' ⟨rfl, hab, hG, hGF⟩ hpb
    exact ⟨rfl, by omega, inv_skip hG hpb, hGF⟩
  · rintro G G' ⟨rfl, _, hG, hGF⟩
    exact he G hG hGF

/-- Exploring one generation below `k` adds one generation to the tree of `k`. -/
private lemma run_gen {h : ℕ} (d k : ℕ) (F : Forest h) (Φ : Forest h → ℝ) (φ : Tr → ℝ)
    (hb : (k + 1) * 2 ^ d - 1 + 2 ^ d < 2 ^ (h + 1)) (h1 : 1 ≤ (k + 1) * 2 ^ d - 1)
    (hF : Inv F ((k + 1) * 2 ^ d - 1))
    (he : ∀ G, Inv G ((k + 1) * 2 ^ d - 1 + 2 ^ d) → (∀ j < (k + 1) * 2 ^ d - 1, G j = F j) →
      Φ G = φ (treeOf G (d + 1) k)) :
    run lam r p Φ (gl k d) F = grow lam r p d (pending F k) (treeOf F d k) φ := by
  induction d generalizing k F Φ φ with
  | zero =>
    have e0 : gl k 0 = [k] := by simp [gl]
    have e1 : (k + 1) * 2 ^ 0 - 1 = k := by simp
    rw [e1] at h1 hF
    rw [e1, pow_zero] at hb he
    rw [e0]
    simp only [run, grow]
    split
    · rename_i hp
      refine congrArg _ (funext fun c => ?_)
      rw [he _ (inv_add hF h1 hb hp c) (fun j hj => add_ne _ _ _ _ (ne_of_lt hj))]
      obtain ⟨hl, e⟩ := add_eq hF hb c
      simp only [treeOf, e, Function.update_self]
    · rename_i hp
      rw [he F (inv_skip hF (by simpa using hp)) (fun _ _ => rfl)]
      simp only [treeOf, hF.none k le_rfl]
  | succ d ih =>
    have h2 : 0 < 2 ^ d := by positivity
    have h3 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    have hend : (k + 1) * 2 ^ (d + 1) - 1 + 2 ^ (d + 1) =
        (2 * k + 2 + 1) * 2 ^ d - 1 + 2 ^ d := by rw [← gl_next]; omega
    have hk : k < (k + 1) * 2 ^ (d + 1) - 1 := by
      have : (k + 1) * 2 ≤ (k + 1) * 2 ^ (d + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    cases hFk : F k with
    | none =>
      have hnil : ∀ G : Forest h, G k = F k → treeOf G (d + 1 + 1) k = .nil := fun G hG => by
        simp only [treeOf, hG, hFk]
      have e : run lam r p Φ (gl k (d + 1)) F = φ .nil := by
        rw [← run_const lam r p (φ .nil) (gl k (d + 1)) F]
        refine run_congr lam r p _ _ _ _ hb h1 F hF fun G hG hGF => ?_
        rw [he G hG hGF, hnil G (hGF k hk)]
      rw [e]
      simp only [treeOf, hFk, grow]
    | some n =>
      have s1 := gl_start k d
      have s2 := gl_next k d
      have htree : treeOf F (d + 1) k =
          .node n.2 (treeOf F d (2 * k + 1)) (treeOf F d (2 * k + 2)) := by
        simp only [treeOf, hFk]
      have hp1 : pending F (2 * k + 1) = n.2.2.2.2.1 := by
        have a := Index.parent_child (k := k) (c := 0) two_pos
        have b := Index.childNo_child (k := k) (c := 0) two_pos
        rw [Nat.add_zero] at a b
        simp only [pending, a, b, hFk, Option.elim_some, Node.kid, ite_true]
      have hp2 : pending F (2 * k + 2) = n.2.2.2.2.2 := by
        have a : parent (2 * k + 2) = k := Index.parent_child (k := k) (c := 1) one_lt_two
        have b : childNo (2 * k + 2) = 1 := Index.childNo_child (k := k) (c := 1) one_lt_two
        simp only [pending, a, b, hFk, Option.elim_some, Node.kid, one_ne_zero, ite_false]
      rw [htree, grow, gl_succ, run_append, ← hp1, ← hp2]
      refine ih (2 * k + 1) F _ (fun a => grow lam r p d (pending F (2 * k + 2))
        (treeOf F d (2 * k + 2)) (fun b => φ (.node n.2 a b))) (by omega) (by omega)
        (s1.symm ▸ hF) fun G hG hGF => ?_
      rw [s1] at hGF hG
      rw [s2] at hG
      have hGk : G k = F k := hGF k hk
      have hpG : pending G (2 * k + 2) = pending F (2 * k + 2) := by
        refine pending_congr ?_
        rw [show parent (2 * k + 2) = k from Index.parent_child (k := k) (c := 1) one_lt_two]
        exact hGk
      have htG : treeOf G d (2 * k + 2) = treeOf F d (2 * k + 2) := by
        cases d with
        | zero => rfl
        | succ e =>
          refine treeOf_congr F G e _ fun j hj => hGF j (lt_of_lt_of_le hj ?_)
          have : (2 * k + 2 + 2) * 2 ^ e ≤ (k + 1) * 2 ^ (e + 1 + 1) := by
            rw [show (k + 1) * 2 ^ (e + 1 + 1) = (4 * k + 4) * 2 ^ e by
              rw [pow_succ, pow_succ]; ring]
            exact Nat.mul_le_mul_right _ (by omega)
          omega
      rw [← hpG, ← htG]
      refine ih (2 * k + 2) G _ (fun b => φ (.node n.2 (treeOf G (d + 1) (2 * k + 1)) b))
        (by omega) (by omega) hG fun H hH hHG => ?_
      have hHk : H k = some n := by rw [hHG k (by omega), hGk, hFk]
      have htH : treeOf H (d + 1) (2 * k + 1) = treeOf G (d + 1) (2 * k + 1) := by
        refine treeOf_congr G H d _ fun j hj => hHG j ?_
        rw [show 2 * k + 1 + 2 = 2 * k + 2 + 1 from rfl] at hj
        exact hj
      rw [he H (by rw [hend]; exact hH) (fun j hj => by rw [hHG j (by omega), hGF j hj])]
      have hroot : treeOf H (d + 1 + 1) k =
          .node n.2 (treeOf H (d + 1) (2 * k + 1)) (treeOf H (d + 1) (2 * k + 2)) := by
        rw [treeOf.eq_2 H k (d + 1), hHk]
      rw [hroot, htH]

/-! ### Renumbering of the axes -/

private lemma canon_snd {h : ℕ} (F : Forest h) (ix : ℕ → ℕ) (j : Fin (2 ^ h - 1)) :
    (canon F ix j).map Prod.snd = (F (ix j.val)).map Prod.snd := by
  unfold canon
  cases F (ix j.val) with
  | none => rfl
  | some n =>
    simp only [Option.map_some]
    split <;> rfl

private lemma elim_kid {h : ℕ} {o o' : Option (Node h)} (e : o.map Prod.snd = o'.map Prod.snd)
    (c : ℕ) : o.elim false (fun n => n.kid c) = o'.elim false (fun n => n.kid c) := by
  cases o <;> cases o' <;> simp only [Option.map_some, Option.map_none] at e
  · rfl
  · cases e
  · cases e
  · simp only [Option.elim_some, Node.kid, Option.some.inj e]

private lemma isSome_of_snd {h : ℕ} {o o' : Option (Node h)}
    (e : o.map Prod.snd = o'.map Prod.snd) : o.isSome = o'.isSome := by
  simpa using congrArg Option.isSome e

/-- `z` is the first vertex after the root whose step uses the axis `x`. -/
private def IsFirst {h : ℕ} (F : Forest h) (ix : ℕ → ℕ) (x : Fin (2 ^ (h + 1))) (z : ℕ) : Prop :=
  z ≠ 0 ∧ (∃ n, F (ix z) = some n ∧ n.1.1 = x) ∧
    ∀ i, i ≠ 0 → i < z → ∀ n, F (ix i) = some n → n.1.1 ≠ x

private def used {h : ℕ} (F : Forest h) (ix : ℕ → ℕ) (z : ℕ) : Finset (Fin (2 ^ (h + 1))) :=
  ((Finset.range z).filter fun i => i ≠ 0).biUnion fun i =>
    (F (ix i)).elim ∅ (fun m => {m.step.1})

private lemma mem_used {h : ℕ} {F : Forest h} {ix : ℕ → ℕ} {z : ℕ} {x : Fin (2 ^ (h + 1))} :
    x ∈ used F ix z ↔ ∃ i, i < z ∧ i ≠ 0 ∧ ∃ n, F (ix i) = some n ∧ n.1.1 = x := by
  simp only [used, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, and_assoc]
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases F (ix i) with
  | none => simp
  | some n => simp [Node.step, eq_comm]

private lemma used_le {h : ℕ} (F : Forest h) (ix : ℕ → ℕ) (z : ℕ) : (used F ix z).card ≤ z := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
  · cases F (ix i) <;> simp
  · simpa using Finset.card_filter_le (Finset.range z) (fun i => i ≠ 0)

private lemma isFirst_unique {h : ℕ} {F : Forest h} {ix : ℕ → ℕ} {x : Fin (2 ^ (h + 1))} {z w : ℕ}
    (hz : IsFirst F ix x z) (hw : IsFirst F ix x w) : z = w := by
  rcases lt_trichotomy z w with hl | he | hl
  · obtain ⟨n, hn, hx⟩ := hz.2.1
    exact absurd hx (hw.2.2 z hz.1 hl n hn)
  · exact he
  · obtain ⟨n, hn, hx⟩ := hw.2.1
    exact absurd hx (hz.2.2 w hw.1 hl n hn)

private lemma canon_root {h : ℕ} (F : Forest h) (ix : ℕ → ℕ) (j : Fin (2 ^ h - 1))
    (hj : j.val = 0) : canon F ix j = (F (ix j.val)).map fun n => ((0, true), n.2) := by
  unfold canon
  cases F (ix j.val) with
  | none => rfl
  | some n => simp only [Option.map_some, ite_eq_left hj]

private lemma canon_some {h : ℕ} (F : Forest h) (ix : ℕ → ℕ) (j : Fin (2 ^ h - 1))
    (hj : j.val ≠ 0) (m : Node h) (hm : F (ix j.val) = some m) :
    ∃ z ≤ j.val, IsFirst F ix m.1.1 z ∧ canon F ix j =
      some ((Fin.ofNat (2 ^ (h + 1)) (used F ix z).card,
        decide ((F (ix z)).elim true (fun n => n.step.2) = m.step.2)), m.2) := by
  let s := (Finset.range (j.val + 1)).filter fun i =>
    i ≠ 0 ∧ (F (ix i)).elim false (fun n => decide (n.step.1 = m.step.1)) = true
  have hjs : j.val ∈ s := by simp [s, hj, hm]
  have hs : s.Nonempty := ⟨_, hjs⟩
  have hmem := s.min'_mem hs
  have hle : s.min' hs ≤ j.val := s.min'_le _ hjs
  refine ⟨s.min' hs, hle, ?_, ?_⟩
  · simp only [s, Finset.mem_filter] at hmem
    refine ⟨hmem.2.1, ?_, fun i hi0 hi n hn hx => ?_⟩
    · have h2 := hmem.2.2
      change (F (ix (s.min' hs))).elim false
        (fun n => decide (n.step.1 = m.step.1)) = true at h2
      cases hz : F (ix (s.min' hs)) with
      | none => rw [hz] at h2; cases h2
      | some n =>
        rw [hz] at h2
        exact ⟨n, rfl, of_decide_eq_true h2⟩
    · have : i ∈ s := by
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi0, ?_⟩
        rw [hn]
        exact decide_eq_true hx
      exact absurd (s.min'_le _ this) (not_le.2 hi)
  · unfold canon
    simp only [hm, Option.map_some, ite_eq_right hj]
    rw [dite_eq_left (show s.Nonempty from hs)]
    rfl

private lemma used_lt {h : ℕ} {F : Forest h} {ix : ℕ → ℕ} {x : Fin (2 ^ (h + 1))} {z w : ℕ}
    (hz : IsFirst F ix x z) (hzw : z < w) : (used F ix z).card < (used F ix w).card := by
  refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
  · obtain ⟨i, hi, h0, hn⟩ := mem_used.1 ha
    exact mem_used.2 ⟨i, by omega, h0, hn⟩
  · have : x ∈ used F ix w := mem_used.2 ⟨z, hzw, hz.1, hz.2.1⟩
    obtain ⟨i, hi, h0, n, hn, hx⟩ := mem_used.1 (hsub this)
    exact hz.2.2 i h0 hi n hn hx

/-- Two pairs of steps have the same pattern. -/
private def SameP {h : ℕ} (x y x' y' : Step h) : Prop :=
  (x.1 = y.1 ↔ x'.1 = y'.1) ∧ (x.1 = y.1 → (x.2 = y.2 ↔ x'.2 = y'.2))

private lemma SameP.symm {h : ℕ} {x y x' y' : Step h} (a : SameP x y x' y') : SameP x' y' x y :=
  ⟨a.1.symm, fun e => (a.2 (a.1.2 e)).symm⟩

private lemma SameP.trans {h : ℕ} {x y x' y' x'' y'' : Step h} (a : SameP x y x' y')
    (b : SameP x' y' x'' y'') : SameP x y x'' y'' :=
  ⟨a.1.trans b.1, fun e => (a.2 e).trans (b.2 (a.1.1 e))⟩

private lemma val_ofNat_used {h : ℕ} (F : Forest h) (ix : ℕ → ℕ) (z : ℕ) (hz : z < 2 ^ h - 1) :
    (Fin.ofNat (2 ^ (h + 1)) (used F ix z).card).val = (used F ix z).card := by
  have h1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have h2 := used_le F ix z
  exact Nat.mod_eq_of_lt (by omega)

private lemma canon_pat {h : ℕ} (F : Forest h) (ix : ℕ → ℕ) (i j : Fin (2 ^ h - 1))
    (hi : i.val ≠ 0) (hj : j.val ≠ 0) (n m a b : Node h) (hn : F (ix i.val) = some n)
    (hm : F (ix j.val) = some m) (ha : canon F ix i = some a) (hb : canon F ix j = some b) :
    SameP a.1 b.1 n.1 m.1 := by
  obtain ⟨z, hz, fz, ez⟩ := canon_some F ix i hi n hn
  obtain ⟨w, hw, fw, ew⟩ := canon_some F ix j hj m hm
  rw [ez] at ha
  rw [ew] at hb
  cases ha
  cases hb
  have hzb : z < 2 ^ h - 1 := lt_of_le_of_lt hz i.isLt
  have hwb : w < 2 ^ h - 1 := lt_of_le_of_lt hw j.isLt
  by_cases hx : n.1.1 = m.1.1
  · have hzw : z = w := isFirst_unique fz (hx ▸ fw)
    subst hzw
    refine ⟨iff_of_true rfl hx, fun _ => ?_⟩
    simp only [Node.step]
    have key : ∀ a b c : Bool, decide (a = b) = decide (a = c) ↔ b = c := by decide
    exact key _ _ _
  · have hne : (used F ix z).card ≠ (used F ix w).card := by
      rcases lt_trichotomy z w with hl | he | hl
      · exact ne_of_lt (used_lt fz hl)
      · obtain ⟨k, hk, hk'⟩ := fz.2.1
        obtain ⟨k', hl, hl'⟩ := fw.2.1
        rw [he] at hk
        rw [hk] at hl
        cases hl
        exact absurd (hk'.symm.trans hl') hx
      · exact ne_of_gt (used_lt fw hl)
    have hne' : Fin.ofNat (2 ^ (h + 1)) (used F ix z).card ≠
        Fin.ofNat (2 ^ (h + 1)) (used F ix w).card := fun e => by
      have := congrArg Fin.val e
      rw [val_ofNat_used F ix z hzb, val_ofNat_used F ix w hwb] at this
      exact hne this
    exact ⟨iff_of_false hne' hx, fun e => absurd e hne'⟩

private lemma card_image_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (e : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  classical
  have h1 : (s.image fun x => (f x, g x)).image Prod.fst = s.image f := by
    rw [Finset.image_image]
    rfl
  have h2 : (s.image fun x => (f x, g x)).image Prod.snd = s.image g := by
    rw [Finset.image_image]
    rfl
  rw [← h1, ← h2, Finset.card_image_of_injOn (f := Prod.fst),
    Finset.card_image_of_injOn (f := Prod.snd)]
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    exact Prod.ext ((e x hx y hy).2 hab) hab
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    exact Prod.ext hab ((e x hx y hy).1 hab)

private lemma used_eq_image {h : ℕ} (F : Forest h) (ix : ℕ → ℕ) (z : ℕ) :
    used F ix z = ((Finset.range z).filter fun i => i ≠ 0 ∧ (F (ix i)).isSome = true).image
      fun i => (F (ix i)).elim 0 (fun n => n.1.1) := by
  ext x
  rw [mem_used, Finset.mem_image]
  refine exists_congr fun i => ?_
  rw [Finset.mem_filter, Finset.mem_range]
  cases F (ix i) with
  | none => simp
  | some n => simp [and_assoc]

/-- Two forests with the same shape and the same pattern have the same renumbering. -/
private lemma canon_congr {h : ℕ} (F G : Forest h) (ix : ℕ → ℕ)
    (es : ∀ i, (F i).map Prod.snd = (G i).map Prod.snd)
    (ep : ∀ i j, i ≠ 0 → j ≠ 0 → ∀ n m n' m', F (ix i) = some n → F (ix j) = some m →
      G (ix i) = some n' → G (ix j) = some m' → SameP n.1 m.1 n'.1 m'.1) :
    canon F ix = canon G ix := by
  funext j
  have some_of : ∀ i n, F i = some n → ∃ n', G i = some n' ∧ n'.2 = n.2 := by
    intro i n hn
    have := es i
    rw [hn] at this
    obtain ⟨n', h1, h2⟩ := Option.map_eq_some_iff.1 this.symm
    exact ⟨n', h1, h2⟩
  have some_of' : ∀ i n', G i = some n' → ∃ n, F i = some n := by
    intro i n' hn
    have := es i
    rw [hn] at this
    obtain ⟨n, h1, _⟩ := Option.map_eq_some_iff.1 this
    exact ⟨n, h1⟩
  cases hm : F (ix j.val) with
  | none =>
    have hm' : G (ix j.val) = none := by
      have := es (ix j.val)
      rw [hm] at this
      exact Option.map_eq_none_iff.1 this.symm
    simp only [canon, hm, hm', Option.map_none]
  | some m =>
    obtain ⟨m', hm', hmm⟩ := some_of _ _ hm
    by_cases hj : j.val = 0
    · rw [canon_root F ix j hj, canon_root G ix j hj, hm, hm', Option.map_some, Option.map_some,
        hmm]
    obtain ⟨z, hz, fz, ez⟩ := canon_some F ix j hj m hm
    obtain ⟨w, _, fw, ew⟩ := canon_some G ix j hj m' hm'
    have fz' : IsFirst G ix m'.1.1 z := by
      obtain ⟨nz, hnz, hx⟩ := fz.2.1
      obtain ⟨nz', hnz', _⟩ := some_of _ _ hnz
      refine ⟨fz.1, ⟨nz', hnz', (ep z j.val fz.1 hj _ _ _ _ hnz hm hnz' hm').1.1 hx⟩,
        fun i hi0 hi n' hn' hx' => ?_⟩
      obtain ⟨n, hn⟩ := some_of' _ _ hn'
      exact fz.2.2 i hi0 hi n hn ((ep i j.val hi0 hj _ _ _ _ hn hm hn' hm').1.2 hx')
    have hzw : z = w := isFirst_unique fz' fw
    subst hzw
    obtain ⟨nz, hnz, hx⟩ := fz.2.1
    obtain ⟨nz', hnz', _⟩ := some_of _ _ hnz
    have hsign := (ep z j.val fz.1 hj _ _ _ _ hnz hm hnz' hm').2 hx
    have hcard : (used F ix z).card = (used G ix z).card := by
      have hfil : ((Finset.range z).filter fun i => i ≠ 0 ∧ (G (ix i)).isSome = true) =
          (Finset.range z).filter fun i => i ≠ 0 ∧ (F (ix i)).isSome = true :=
        Finset.filter_congr fun i _ => by rw [isSome_of_snd (es (ix i))]
      rw [used_eq_image, used_eq_image, hfil]
      refine card_image_iff _ _ _ fun x hx y hy => ?_
      rw [Finset.mem_filter] at hx hy
      obtain ⟨nx, hnx⟩ := Option.isSome_iff_exists.1 hx.2.2
      obtain ⟨ny, hny⟩ := Option.isSome_iff_exists.1 hy.2.2
      obtain ⟨nx', hnx', _⟩ := some_of _ _ hnx
      obtain ⟨ny', hny', _⟩ := some_of _ _ hny
      rw [hnx, hny, hnx', hny']
      exact (ep x y hx.2.1 hy.2.1 _ _ _ _ hnx hny hnx' hny').1
    rw [ez, ew, hcard, hmm]
    simp only [hnz, hnz', Option.elim_some, Node.step, decide_eq_decide.2 hsign]

/-! ### Dressed states: every step uses its own axis, numbered in order -/

private def rank {h : ℕ} (u : RawState h) (j : ℕ) : ℕ :=
  ((Finset.range j).filter fun i => i ≠ 0 ∧ (ofState u i).isSome = true).card

private def dstep {h : ℕ} (u : RawState h) (j : ℕ) : Step h :=
  if j = 0 then (0, true) else (Fin.ofNat (2 ^ (h + 1)) (rank u j), true)

private def dress {h : ℕ} (u : RawState h) : RawState h := fun j =>
  (u j).map fun n => (dstep u j.val, n.2)

private lemma ofState_val {h : ℕ} (u : RawState h) (j : Fin (2 ^ h - 1)) :
    ofState u j.val = u j := by
  simp [ofState, j.isLt]

private lemma ofState_snd {h : ℕ} {u v : RawState h} (e : ∀ j, (u j).map Prod.snd =
    (v j).map Prod.snd) (k : ℕ) : (ofState u k).map Prod.snd = (ofState v k).map Prod.snd := by
  unfold ofState
  split
  · exact e _
  · rfl

private lemma rank_congr {h : ℕ} {u v : RawState h}
    (e : ∀ j, (u j).map Prod.snd = (v j).map Prod.snd) (j : ℕ) : rank u j = rank v j := by
  unfold rank
  congr 1
  exact Finset.filter_congr fun i _ => by rw [isSome_of_snd (ofState_snd e i)]

private lemma dress_snd {h : ℕ} (u : RawState h) (j : Fin (2 ^ h - 1)) :
    (dress u j).map Prod.snd = (u j).map Prod.snd := by
  unfold dress
  cases u j <;> rfl

private lemma dress_eq {h : ℕ} {u v : RawState h}
    (e : ∀ j, (u j).map Prod.snd = (v j).map Prod.snd) : dress u = dress v := by
  funext j
  have hd : dstep u j.val = dstep v j.val := by
    unfold dstep
    rw [rank_congr e]
  have := congrArg (Option.map fun b => (dstep v j.val, b)) (e j)
  simp only [Option.map_map] at this
  unfold dress
  rw [hd]
  exact this

private lemma canon_dress {h : ℕ} (F : Forest h) (ix : ℕ → ℕ)
    (hD : ∀ i j : ℕ, i ≠ 0 → j ≠ 0 → ∀ n m, F (ix i) = some n → F (ix j) = some m →
      n.1.1 = m.1.1 → i = j) : dress (canon F ix) = canon F ix := by
  funext j
  unfold dress
  cases hm : F (ix j.val) with
  | none =>
    have : canon F ix j = none := by simp only [canon, hm, Option.map_none]
    rw [this]
    rfl
  | some m =>
    by_cases hj : j.val = 0
    · rw [canon_root F ix j hj, hm]
      simp only [Option.map_some, dstep, ite_eq_left hj]
    obtain ⟨z, hz, fz, ez⟩ := canon_some F ix j hj m hm
    obtain ⟨nz, hnz, hx⟩ := fz.2.1
    have hzj : z = j.val := hD z j.val fz.1 hj nz m hnz hm hx
    have hcard : (used F ix z).card = rank (canon F ix) j.val := by
      rw [used_eq_image, hzj, Finset.card_image_of_injOn]
      · refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
        have hib : i < 2 ^ h - 1 := (Finset.mem_range.1 hi).trans j.isLt
        have e : ofState (canon F ix) i = canon F ix ⟨i, hib⟩ := by simp [ofState, hib]
        rw [e, isSome_of_snd (canon_snd F ix ⟨i, hib⟩)]
      · intro a ha b hb hab
        rw [Finset.coe_filter] at ha hb
        obtain ⟨na, hna⟩ := Option.isSome_iff_exists.1 ha.2.2
        obtain ⟨nb, hnb⟩ := Option.isSome_iff_exists.1 hb.2.2
        simp only [hna, hnb, Option.elim_some] at hab
        exact hD a b ha.2.1 hb.2.1 na nb hna hnb hab
    have hs : decide ((F (ix z)).elim true (fun n => n.step.2) = m.step.2) = true := by
      rw [hzj, hm]
      exact decide_eq_true rfl
    rw [ez, hs, hcard]
    simp only [Option.map_some, dstep, ite_eq_right hj]

/-! ### States -/

lemma isState_canon {h : ℕ} (G : Forest h) (ix : ℕ → ℕ) (h0 : (G (ix 0)).isSome = true)
    (hc : ∀ j, j ≠ 0 → j < 2 ^ h - 1 → (G (ix j)).isSome =
      (G (ix (parent j))).elim false (fun n => n.kid (childNo j))) : IsState (canon G ix) := by
  constructor
  · intro k
    rw [isSome_of_snd (canon_snd G ix k)]
    split
    · rename_i hk
      rw [hk]
      exact h0
    · rename_i hk
      rw [hc k.val hk k.isLt]
      exact (elim_kid (canon_snd G ix ⟨parent k.val, _⟩) _).symm
  · intro k n hn
    have hpow : 0 < 2 ^ h := by positivity
    by_cases hk : k.val = 0
    · rw [canon_root G ix k hk] at hn
      obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.1 hn
      exact hpow
    cases hm : G (ix k.val) with
    | none =>
      have : canon G ix k = none := by simp only [canon, hm, Option.map_none]
      rw [this] at hn
      cases hn
    | some m =>
      obtain ⟨z, hz, _, ez⟩ := canon_some G ix k hk m hm
      rw [ez] at hn
      cases hn
      have hzb : z < 2 ^ h - 1 := lt_of_le_of_lt hz k.isLt
      change (Fin.ofNat (2 ^ (h + 1)) (used G ix z).card).val < 2 ^ h
      rw [val_ofNat_used G ix z hzb]
      have := used_le G ix z
      omega

private lemma isState_child {h : ℕ} {G : Forest h} (hG : Inv G (2 ^ (h + 1) - 1)) (w : ℕ)
    (hw : w < 2) (h0 : (G (w + 1)).isSome = true) : IsState (canon G (subIx w)) := by
  refine isState_canon G (subIx w) (by rwa [subIx_zero]) fun j hj hjb => ?_
  obtain ⟨i, c, hc, rfl⟩ := child_cases j hj
  rw [Index.parent_child (k := i) (c := c) hc, Index.childNo_child (k := i) (c := c) hc]
  have hb := subIx_lt w (2 * i + 1 + c) h hw hjb
  rw [subIx_child w i c hc] at hb ⊢
  rw [hG.cons _ (by omega) hb, pending, Index.parent_child (k := _) (c := c) hc, Index.childNo_child (k := _) (c := c) hc]

/-- The tree of a state. -/
private def shp {h : ℕ} (u : RawState h) : Tr := treeOf (ofState u) h 0

private lemma treeOf_snd {h : ℕ} {F G : Forest h} (e : ∀ k, (F k).map Prod.snd =
    (G k).map Prod.snd) (d k : ℕ) : treeOf F d k = treeOf G d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    have := e k
    cases hF : F k <;> cases hG : G k <;> rw [hF, hG] at this <;>
      simp only [Option.map_some, Option.map_none] at this
    · simp only [treeOf, hF, hG]
    · cases this
    · cases this
    · simp only [treeOf, hF, hG, Option.some.inj this, ih]

private lemma treeOf_canon {h : ℕ} (F : Forest h) (ix : ℕ → ℕ)
    (hix : ∀ i c, c < 2 → ix (2 * i + 1 + c) = 2 * ix i + 1 + c) (d k : ℕ)
    (hk : (k + 2) * 2 ^ d ≤ 2 ^ (h + 1)) :
    treeOf (ofState (canon F ix)) d k = treeOf F d (ix k) := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    have h1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
    have h3 : 0 < 2 ^ d := by positivity
    have hkb : k < 2 ^ h - 1 := by
      have : (k + 2) * 2 ≤ (k + 2) * 2 ^ (d + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have c1 : treeOf (ofState (canon F ix)) d (2 * k + 1) = treeOf F d (2 * ix k + 1) := by
      rw [← hix k 0 two_pos]
      refine ih _ (le_trans ?_ hk)
      rw [show (k + 2) * 2 ^ (d + 1) = (2 * k + 4) * 2 ^ d by rw [h1]; ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have c2 : treeOf (ofState (canon F ix)) d (2 * k + 2) = treeOf F d (2 * ix k + 2) := by
      have e : ix (2 * k + 2) = 2 * ix k + 2 := hix k 1 one_lt_two
      rw [← e]
      refine ih _ (le_trans ?_ hk)
      rw [show (k + 2) * 2 ^ (d + 1) = (2 * k + 4) * 2 ^ d by rw [h1]; ring]
    have e : ofState (canon F ix) k = canon F ix ⟨k, hkb⟩ := by simp [ofState, hkb]
    have hs := canon_snd F ix ⟨k, hkb⟩
    change (canon F ix ⟨k, hkb⟩).map Prod.snd = (F (ix k)).map Prod.snd at hs
    rw [← e] at hs
    cases hu : ofState (canon F ix) k <;> cases hF : F (ix k) <;> rw [hu, hF] at hs <;>
      simp only [Option.map_some, Option.map_none] at hs
    · simp only [treeOf, hu, hF]
    · cases hs
    · cases hs
    · rw [treeOf.eq_2 (ofState (canon F ix)), treeOf.eq_2 F, hu, hF]
      simp only [c1, c2, Option.some.inj hs]

private lemma closed_none {h : ℕ} (u : State h) (q c : ℕ) (hc : c < 2)
    (hq : ofState u.1 q = none) : ofState u.1 (2 * q + 1 + c) = none := by
  by_cases hb : 2 * q + 1 + c < 2 ^ h - 1
  · have hqb : q < 2 ^ h - 1 := by omega
    have := u.2.1 ⟨2 * q + 1 + c, hb⟩
    simp only [Index.parent_child (k := q) (c := c) hc] at this
    have e : u.1 ⟨q, hqb⟩ = none := by simpa [ofState, hqb] using hq
    rw [e, ite_eq_right (by omega), Option.elim_none] at this
    simpa [ofState, hb] using this
  · simp [ofState, hb]

private lemma dress_state {h : ℕ} (t : State h) : IsState (dress t.1) := by
  constructor
  · intro k
    rw [isSome_of_snd (dress_snd t.1 k), t.2.1 k]
    split
    · rfl
    · exact (elim_kid (dress_snd t.1 ⟨parent k.val, _⟩) _).symm
  · intro k n hn
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.1 hn
    have hpow : 0 < 2 ^ h := by positivity
    change (dstep t.1 k.val).1.val < 2 ^ h
    unfold dstep
    split
    · exact hpow
    · have h1 : (rank t.1 k.val) ≤ k.val :=
        (Finset.card_filter_le _ _).trans (by simp)
      have h2 : rank t.1 k.val % 2 ^ (h + 1) ≤ rank t.1 k.val := Nat.mod_le _ _
      change rank t.1 k.val % 2 ^ (h + 1) < 2 ^ h
      have := k.isLt
      omega

/-- A dressed state is determined by its tree. -/
private lemma dressed_eq {h : ℕ} (_hh : 1 ≤ h) (u v : State h) (hu : dress u.1 = u.1)
    (hv : dress v.1 = v.1) (e : shp u.1 = shp v.1) : u = v := by
  have key : ∀ j, j < 2 ^ h - 1 →
      treeOf (ofState u.1) (h - gen j) j = treeOf (ofState v.1) (h - gen j) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hjb
      rcases eq_or_ne j 0 with rfl | hj0
      · have : gen 0 = 0 := by simp [gen, Nat.log2_def]
        rw [this]
        exact e
      obtain ⟨q, c, hc, rfl⟩ := child_cases j hj0
      have hg := gen_child q c hc
      have hgj := (gen_lt_iff _ _).1 hjb
      have hq := ih q (by omega) (by omega)
      rw [show h - gen q = h - gen (2 * q + 1 + c) + 1 by omega] at hq
      cases hqu : ofState u.1 q <;> cases hqv : ofState v.1 q <;>
        rw [treeOf.eq_2 (ofState u.1), treeOf.eq_2 (ofState v.1), hqu, hqv] at hq
      · have a := closed_none u q c hc hqu
        have b := closed_none v q c hc hqv
        cases hd : h - gen (2 * q + 1 + c) with
        | zero => rfl
        | succ d => simp only [treeOf, a, b]
      · cases hq
      · cases hq
      · injection hq with _ h1 h2
        interval_cases c
        · exact h1
        · exact h2
  have hs : ∀ j, (u.1 j).map Prod.snd = (v.1 j).map Prod.snd := by
    intro j
    have hg := (gen_lt_iff _ _).1 j.isLt
    have hk := key j.val j.isLt
    obtain ⟨d, hd⟩ : ∃ d, h - gen j.val = d + 1 := ⟨h - gen j.val - 1, by omega⟩
    rw [hd, treeOf.eq_2 (ofState u.1), treeOf.eq_2 (ofState v.1), ofState_val, ofState_val] at hk
    cases hju : u.1 j <;> cases hjv : v.1 j <;> rw [hju, hjv] at hk
    · cases hk
    · cases hk
    · injection hk with h0 _ _
      simp only [Option.map_some, h0]
  exact Subtype.ext (by rw [← hu, ← hv, dress_eq hs])

/-! ### The matrix -/

private noncomputable def val {h : ℕ} (g : State h → ℝ) (u : RawState h) : ℝ := by
  classical exact if hs : IsState u then g ⟨u, hs⟩ else 0

private lemma val_of {h : ℕ} (g : State h → ℝ) {u : RawState h} (hs : IsState u) :
    val g u = g ⟨u, hs⟩ := by
  unfold val
  exact dite_eq_left hs

private lemma sum_val {h : ℕ} (g : State h → ℝ) [DecidableEq (RawState h)] [Fintype (State h)]
    (u : RawState h) : ∑ t : State h, g t * (if u = t.1 then 1 else 0) = val g u := by
  classical
  by_cases hs : IsState u
  · rw [val_of g hs, Finset.sum_eq_single ⟨u, hs⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun e => hb (Subtype.ext e.symm)), mul_zero]
    · simp
  · rw [val, dite_eq_right hs]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right (fun e : u = t.1 => hs (e ▸ t.2)), mul_zero]

private noncomputable def child {h : ℕ} (g : State h → ℝ) (w : ℕ) (G : Forest h) : ℝ :=
  if (G (w + 1)).isSome = true then val g (canon G (subIx w)) else 0

private lemma ev_step {h : ℕ} (l : ℕ) (e : Step h) :
    ev (stepWeight l e) r p 0 = if e.1.val = l ∧ e.2 = true then 1 else 0 := by
  unfold stepWeight
  by_cases h1 : e.1.val < l
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
    simp [ev]
  · rw [ite_eq_right h1]
    split <;> simp [ev]

private lemma ev_bit (x : MvPolynomial (Fin 3) ℝ) (b : Bool) :
    ev (bitWeight x b) r p 0 = bern (ev x r p 0) b := by
  cases b <;> simp [ev, bitWeight, bern]

private lemma ev_draw {h : ℕ} (l : ℕ) (e : Step h) (c : Coins) :
    ev (drawWeight lam l (e, c)) r p 0 =
      (if e.1.val = l ∧ e.2 = true then 1 else 0) * bw lam r p c := by
  have e1 : ev (drawWeight lam l (e, c)) r p 0 =
      ev (stepWeight l e) r p 0 * ev (bitWeight (MvPolynomial.C (sOf lam)) c.1) r p 0 *
        ev (bitWeight (MvPolynomial.X 0) c.2.1) r p 0 *
        ev (bitWeight (MvPolynomial.X 1) c.2.2.1) r p 0 *
        ev (bitWeight (MvPolynomial.X 1) c.2.2.2) r p 0 := by
    simp only [drawWeight, ev, map_mul]
  have e2 : ev (MvPolynomial.C (sOf lam)) r p 0 = sOf lam := by simp [ev]
  have e3 : ev (MvPolynomial.X 0) r p 0 = r := by simp [ev]
  have e4 : ev (MvPolynomial.X 1) r p 0 = p := by simp [ev]
  rw [e1, ev_step, ev_bit, ev_bit, ev_bit, ev_bit, e2, e3, e4, bw]
  ring

private lemma fpos_zero {h : ℕ} {F : Forest h} {a : ℕ} (i : Fin (2 ^ (h + 1)))
    (hi : i.val = axesBefore F a) (j : ℕ) (hj : j < a) : fpos F j i = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [fpos]
    | succ m =>
      have hp : parent (m + 1) < m + 1 := by unfold parent; omega
      rw [fpos, Pi.add_apply, ih _ hp (hp.trans hj), zero_add]
      cases hm : F (m + 1) with
      | none => rfl
      | some n =>
        have := axis_lt_axesBefore hj (by omega) hm
        have hne : i ≠ n.step.1 := fun e => by
          rw [e] at hi
          simp only [Node.step] at hi
          omega
        simp only [Option.elim_some, unit, Pi.single_eq_of_ne hne]

private lemma addNode_eq {h : ℕ} {F : Forest h} {a : ℕ} (h1 : 1 ≤ a)
    (hl : axesBefore F a < 2 ^ (h + 1)) (c : Coins) :
    addNode F a ((⟨axesBefore F a, hl⟩, true), c) = add F a c := by
  have hprior : ((Finset.range a).filter fun j => (F j).isSome = true ∧
      fpos F j = fpos F (parent a) + unit (h := h) (⟨axesBefore F a, hl⟩, true)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro j hj ⟨_, e⟩
    have hpa : parent a < a := by unfold parent; omega
    have := congrFun e ⟨axesBefore F a, hl⟩
    rw [Pi.add_apply, fpos_zero _ rfl j (Finset.mem_range.1 hj), fpos_zero _ rfl _ hpa] at this
    simp [unit] at this
  unfold addNode add
  rw [dite_eq_left hl]
  simp only [hprior, Finset.not_nonempty_empty, dite_false, decide_false, Bool.not_false, born]

private lemma ev_explore {h : ℕ} (Φ : Forest h → MvPolynomial (Fin 3) ℝ) (n a : ℕ) (F : Forest h)
    (hF : Inv F a) (h1 : 1 ≤ a) (hb : a + n < 2 ^ (h + 1)) :
    ev (explore lam Φ (List.range' a n) F) r p 0 =
      run lam r p (fun G => ev (Φ G) r p 0) (List.range' a n) F := by
  induction n generalizing a F with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ]
    simp only [explore, run]
    cases hpa : pending F a
    · simp only [Bool.false_eq_true, ite_false]
      exact ih (a + 1) F (inv_skip hF hpa) (by omega) (by omega)
    · simp only [ite_true]
      have hl : axesBefore F a < 2 ^ (h + 1) :=
        lt_of_le_of_lt (axesBefore_le hF) (by omega)
      have hsum : ev (∑ c : Draw h, drawWeight lam (axesBefore F a) c *
            explore lam Φ (List.range' (a + 1) n) (addNode F a c)) r p 0 =
          ∑ e : Step h, ∑ c : Coins, ev (drawWeight lam (axesBefore F a) (e, c)) r p 0 *
            ev (explore lam Φ (List.range' (a + 1) n) (addNode F a (e, c))) r p 0 := by
        simp only [ev, map_sum, map_mul]
        exact Fintype.sum_prod_type _
      rw [hsum, Finset.sum_eq_single ((⟨axesBefore F a, hl⟩, true) : Step h)]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [ev_draw, ite_eq_left ⟨rfl, rfl⟩, one_mul, addNode_eq h1 hl,
          ih (a + 1) _ (inv_add hF h1 (by omega) hpa c) (by omega) (by omega)]
      · intro e _ he
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [ev_draw, ite_eq_right, zero_mul, zero_mul]
        rintro ⟨x, y⟩
        exact he (Prod.ext (Fin.ext x) y)
      · simp

private lemma inv_state {h : ℕ} (_hh : 1 ≤ h) (t : State h) : Inv (ofState t.1) (2 ^ h - 1) := by
  refine ⟨fun j hj => ?_, fun j n hj => ?_, fun j hj0 hj => ?_⟩
  · simp [ofState, not_lt.2 hj]
  · by_cases hb : j < 2 ^ h - 1
    · have e : t.1 ⟨j, hb⟩ = some n := by simpa [ofState, hb] using hj
      have := t.2.2 ⟨j, hb⟩ n e
      simp only [Node.step] at this
      omega
    · simp [ofState, hb] at hj
  · have hp : parent j < 2 ^ h - 1 := by unfold parent; omega
    have := t.2.1 ⟨j, hj⟩
    rw [ite_eq_right (show j ≠ 0 by omega)] at this
    simp only [ofState, pending, dite_eq_left hj, dite_eq_left hp]
    exact this

private lemma matAt_mulVec {h : ℕ} (hh : 1 ≤ h) (g : State h → ℝ) (t : State h) :
    (matAt lam h r p 0).mulVec g t =
      run lam r p (fun G => ∑ w : Fin 2, child g w.val G)
        (List.range' (2 ^ h - 1) (2 ^ h)) (ofState t.1) := by
  classical
  have h2 : 2 ≤ 2 ^ h := le_self_pow one_le_two (by omega)
  have h3 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have key : ∀ t' : State h, matAt lam h r p 0 t t' * g t' =
      run lam r p (fun G => g t' * ∑ w : Fin 2,
        (if (G (w.val + 1)).isSome = true ∧ canon G (subIx w.val) = t'.1 then (1 : ℝ) else 0))
        (List.range' (2 ^ h - 1) (2 ^ h)) (ofState t.1) := by
    intro t'
    rw [run_mul, mul_comm, matAt, Matrix.map_apply, stateMat,
      ev_explore lam r p _ _ _ _ (inv_state hh t) (by omega) (by omega)]
    congr 2
    funext G
    simp only [ev, map_sum, apply_ite (MvPolynomial.eval ![r, p, 0]), map_one, map_zero]
  rw [Matrix.mulVec, dotProduct]
  simp only [key]
  rw [← run_sum]
  congr 1
  funext G
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold child
  split
  · rename_i hs
    simp only [hs, true_and]
    exact sum_val g _
  · rename_i hs
    simp [hs]

/-- On functions of the tree one application of the matrix is `next`. -/
private lemma mstep {m : ℕ} (φ : Tr → ℝ) (t : State (m + 1)) :
    (matAt lam (m + 1) r p 0).mulVec (fun t' => φ (shp t'.1)) t =
      next lam r p m φ (shp t.1) := by
  have h0 : 0 < 2 ^ m := by positivity
  have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have h2 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by rw [pow_succ, h1]; ring
  set F0 := ofState t.1 with hF0
  have hinv : Inv F0 (2 ^ (m + 1) - 1) := inv_state (by omega) t
  rw [matAt_mulVec lam r p (by omega), ← hF0]
  have hA : run lam r p (fun G => ∑ w : Fin 2, child (fun t' => φ (shp t'.1)) w.val G)
        (List.range' (2 ^ (m + 1) - 1) (2 ^ (m + 1))) F0 =
      run lam r p (fun G => atDepth 0 (treeOf G (m + 1) 1) φ + atDepth 0 (treeOf G (m + 1) 2) φ)
        (List.range' (2 ^ (m + 1) - 1) (2 ^ (m + 1))) F0 := by
    refine run_congr lam r p _ _ _ _ (by omega) (by omega) F0 hinv fun G hG _ => ?_
    have hG' : Inv G (2 ^ (m + 1 + 1) - 1) := by
      rw [show 2 ^ (m + 1 + 1) - 1 = 2 ^ (m + 1) - 1 + 2 ^ (m + 1) by omega]
      exact hG
    have e : ∀ w, w < 2 → child (fun t' : State (m + 1) => φ (shp t'.1)) w G =
        atDepth 0 (treeOf G (m + 1) (w + 1)) φ := by
      intro w hw
      unfold child
      cases hw1 : G (w + 1) with
      | none => simp [treeOf, hw1, atDepth]
      | some n =>
        have hs := isState_child hG' w hw (by rw [hw1]; rfl)
        have ht : shp (canon G (subIx w)) = treeOf G (m + 1) (w + 1) := by
          rw [shp, treeOf_canon G (subIx w) (fun i c hc => subIx_child w i c hc) (m + 1) 0
            (le_of_eq (by rw [pow_succ 2 (m + 1)]; ring)), subIx_zero]
        simp only [Option.isSome_some, ite_true, val_of _ hs, ht]
        simp only [treeOf, hw1, atDepth]
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (e 0 two_pos) (e 1 one_lt_two)
  have e0 : List.range' (2 ^ (m + 1) - 1) (2 ^ (m + 1)) = gl 1 m ++ gl 2 m := by
    have : gl 0 (m + 1) = gl 1 m ++ gl 2 m := gl_succ 0 m
    simpa [gl] using this
  have s1 : (1 + 1) * 2 ^ m - 1 = 2 ^ (m + 1) - 1 := by omega
  have s2 : (2 + 1) * 2 ^ m - 1 = (1 + 1) * 2 ^ m - 1 + 2 ^ m := by omega
  have hroot : ∃ n, F0 0 = some n := by
    have hb : 0 < 2 ^ (m + 1) - 1 := by omega
    have := t.2.1 ⟨0, hb⟩
    rw [ite_eq_left rfl] at this
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 this
    exact ⟨n, by simpa [hF0, ofState, hb] using hn⟩
  obtain ⟨n, hn⟩ := hroot
  have p1 : pending F0 1 = n.2.2.2.2.1 := by
    have a : parent 1 = 0 := rfl
    have b : childNo 1 = 0 := rfl
    simp only [pending, a, b, hn, Option.elim_some, Node.kid, ite_true]
  have p2 : pending F0 2 = n.2.2.2.2.2 := by
    have a : parent 2 = 0 := rfl
    have b : childNo 2 = 1 := rfl
    simp only [pending, a, b, hn, Option.elim_some, Node.kid, one_ne_zero, ite_false]
  have htree : shp t.1 = .node n.2 (treeOf F0 m 1) (treeOf F0 m 2) := by
    simp only [shp, ← hF0, treeOf, hn]
  have first : run lam r p (fun G => atDepth 0 (treeOf G (m + 1) 1) φ) (gl 1 m ++ gl 2 m) F0 =
      grow lam r p m (pending F0 1) (treeOf F0 m 1) (fun a => atDepth 0 a φ) := by
    rw [run_append]
    refine run_gen lam r p m 1 F0 _ _ (by omega) (by omega) (s1.symm ▸ hinv) fun G hG _ => ?_
    have hG' : Inv G ((2 + 1) * 2 ^ m - 1) := s2.symm ▸ hG
    have : run lam r p (fun H => atDepth 0 (treeOf H (m + 1) 1) φ) (gl 2 m) G =
        run lam r p (fun _ => atDepth 0 (treeOf G (m + 1) 1) φ) (gl 2 m) G := by
      refine run_congr lam r p _ _ _ _ (by omega) (by omega) G hG' fun H _ hHG => ?_
      rw [treeOf_congr G H m 1 hHG]
    rw [this, run_const]
  have second : run lam r p (fun G => atDepth 0 (treeOf G (m + 1) 2) φ) (gl 1 m ++ gl 2 m) F0 =
      grow lam r p m (pending F0 2) (treeOf F0 m 2) (fun a => atDepth 0 a φ) := by
    rw [run_append]
    have : run lam r p (fun G => run lam r p (fun H => atDepth 0 (treeOf H (m + 1) 2) φ)
          (gl 2 m) G) (gl 1 m) F0 =
        run lam r p (fun _ => grow lam r p m (pending F0 2) (treeOf F0 m 2)
          (fun a => atDepth 0 a φ)) (gl 1 m) F0 := by
      refine run_congr lam r p _ _ _ _ (by omega) (by omega) F0 (s1.symm ▸ hinv)
        fun G hG hGF => ?_
      have hG' : Inv G ((2 + 1) * 2 ^ m - 1) := s2.symm ▸ hG
      rw [run_gen lam r p m 2 G _ (fun a => atDepth 0 a φ) (by omega) (by omega) hG'
        (fun _ _ _ => rfl)]
      have hp : pending G 2 = pending F0 2 :=
        pending_congr (hGF (parent 2) (by rw [show parent 2 = 0 from rfl]; omega))
      have ht : treeOf G m 2 = treeOf F0 m 2 := by
        cases m with
        | zero => rfl
        | succ e =>
          refine treeOf_congr F0 G e 2 fun j hj => hGF j (lt_of_lt_of_le hj ?_)
          have : (2 + 2) * 2 ^ e = (1 + 1) * 2 ^ (e + 1) := by rw [pow_succ]; ring
          omega
      rw [hp, ht]
    rw [this, run_const]
  rw [hA, e0, run_add, first, second, htree, next, p1, p2]

/-! ### Powers of the matrix -/

private def Pt {h : ℕ} (B : ℕ) (F G : Forest h) : Prop :=
  (∀ j, (F j).map Prod.snd = (G j).map Prod.snd) ∧
    ∀ i j, B ≤ i → B ≤ j → ∀ n m n' m', F i = some n → F j = some m → G i = some n' →
      G j = some m' → SameP n.1 m.1 n'.1 m'.1

private lemma pt_add {h : ℕ} {F G : Forest h} {a B : ℕ} (hF : Inv F a) (hG : Inv G a)
    (hB : 1 ≤ B) (ha : a + 1 < 2 ^ (h + 1)) (c : Coins) (hP : Pt B F G) :
    Pt B (add F a c) (add G a c) := by
  obtain ⟨hl, e⟩ := add_eq hF ha c
  obtain ⟨hl', e'⟩ := add_eq hG ha c
  have old : ∀ (H : Forest h), Inv H a → ∀ j m, B ≤ j → H j = some m →
      m.1.1.val < axesBefore H a := by
    intro H hH j m hj hm
    have hja : j < a := by
      by_contra hc
      rw [hH.none j (by omega)] at hm
      cases hm
    exact axis_lt_axesBefore hja (by omega) hm
  refine ⟨fun j => ?_, fun i j hi hj n m n' m' hn hm hn' hm' => ?_⟩
  · rcases eq_or_ne j a with rfl | hja
    · rw [e, e', Function.update_self, Function.update_self]
      rfl
    · rw [add_ne _ _ _ _ hja, add_ne _ _ _ _ hja]
      exact hP.1 j
  rw [e] at hn hm
  rw [e'] at hn' hm'
  rcases eq_or_ne i a with hia | hia <;> rcases eq_or_ne j a with hja | hja
  · rw [hia, Function.update_self, Option.some.injEq] at hn hn'
    rw [hja, Function.update_self, Option.some.injEq] at hm hm'
    subst hn hm hn' hm'
    exact ⟨iff_of_true rfl rfl, fun _ => iff_of_true rfl rfl⟩
  · rw [hia, Function.update_self, Option.some.injEq] at hn hn'
    rw [Function.update_of_ne hja] at hm hm'
    subst hn hn'
    have x := old F hF j m hj hm
    have y := old G hG j m' hj hm'
    have u : (⟨axesBefore F a, hl⟩ : Fin (2 ^ (h + 1))) ≠ m.1.1 := fun z => by
      rw [← z] at x
      exact lt_irrefl _ x
    have v : (⟨axesBefore G a, hl'⟩ : Fin (2 ^ (h + 1))) ≠ m'.1.1 := fun z => by
      rw [← z] at y
      exact lt_irrefl _ y
    exact ⟨iff_of_false u v, fun z => absurd z u⟩
  · rw [hja, Function.update_self, Option.some.injEq] at hm hm'
    rw [Function.update_of_ne hia] at hn hn'
    subst hm hm'
    have x := old F hF i n hi hn
    have y := old G hG i n' hi hn'
    have u : n.1.1 ≠ (⟨axesBefore F a, hl⟩ : Fin (2 ^ (h + 1))) := fun z => by
      rw [z] at x
      exact lt_irrefl _ x
    have v : n'.1.1 ≠ (⟨axesBefore G a, hl'⟩ : Fin (2 ^ (h + 1))) := fun z => by
      rw [z] at y
      exact lt_irrefl _ y
    exact ⟨iff_of_false u v, fun z => absurd z u⟩
  · rw [Function.update_of_ne hia] at hn hn'
    rw [Function.update_of_ne hja] at hm hm'
    exact hP.2 i j hi hj n m n' m' hn hm hn' hm'

private lemma matAt_congr {h : ℕ} (hh : 1 ≤ h) (f : State h → ℝ) (t t' : State h) (B : ℕ)
    (hB : 1 ≤ B) (hP : Pt B (ofState t.1) (ofState t'.1))
    (hf : ∀ (G G' : Forest h) (w : ℕ), w < 2 → Pt B G G' → Inv G (2 ^ (h + 1) - 1) →
      Inv G' (2 ^ (h + 1) - 1) → child f w G = child f w G') :
    (matAt lam h r p 0).mulVec f t = (matAt lam h r p 0).mulVec f t' := by
  have h2 : 2 ≤ 2 ^ h := le_self_pow one_le_two (by omega)
  have h3 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have hsum : 2 ^ h - 1 + 2 ^ h = 2 ^ (h + 1) - 1 := by omega
  have hpend : ∀ (a : ℕ) (F G : Forest h), Pt B F G → pending G a = pending F a :=
    fun a F G hP => (elim_kid (hP.1 (parent a)) _).symm
  rw [matAt_mulVec lam r p hh, matAt_mulVec lam r p hh]
  refine run_pair lam r p (fun a F G => 1 ≤ a ∧ Inv F a ∧ Inv G a ∧ Pt B F G)
    (fun a F G hR => hpend a F G hR.2.2.2) ?_ ?_ _ _ _ _ (by omega) _ _
    ⟨by omega, inv_state hh t, inv_state hh t', hP⟩ ?_
  · rintro a F G ⟨h1, hF, hG, hPt⟩ hb hp c
    exact ⟨by omega, inv_add hF h1 hb hp c,
      inv_add hG h1 hb (by rw [hpend a F G hPt]; exact hp) c, pt_add hF hG hB hb c hPt⟩
  · rintro a F G ⟨h1, hF, hG, hPt⟩ hp
    exact ⟨by omega, inv_skip hF hp, inv_skip hG (by rw [hpend a F G hPt]; exact hp), hPt⟩
  · rintro F G ⟨_, hF, hG, hPt⟩
    rw [hsum] at hF hG
    exact Finset.sum_congr rfl fun w _ => hf F G w.val w.isLt hPt hF hG

private lemma pow_dep {h : ℕ} (hh : 1 ≤ h) (g : State h → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (t t' : State h) (hP : Pt (2 ^ k - 1) (ofState t.1) (ofState t'.1)) :
    (matAt lam h r p 0 ^ k).mulVec g t = (matAt lam h r p 0 ^ k).mulVec g t' := by
  induction k, hk using Nat.le_induction generalizing t t' with
  | base =>
    rw [pow_one]
    refine matAt_congr lam r p hh g t t' _ (by simp) hP fun G G' w _ hPt _ _ => ?_
    have e : canon G (subIx w) = canon G' (subIx w) := by
      refine canon_congr G G' _ hPt.1 fun i j _ _ n m n' m' a b c d => ?_
      have pos : ∀ i, 2 ^ 1 - 1 ≤ subIx w i := fun i => by
        have : 0 < (w + 1) * 2 ^ gen i := by positivity
        unfold subIx
        omega
      exact hPt.2 _ _ (pos i) (pos j) n m n' m' a b c d
    unfold child
    rw [isSome_of_snd (hPt.1 (w + 1)), e]
  | succ k hk ih =>
    have hB : 1 ≤ 2 ^ (k + 1) - 1 := by
      have : 2 ≤ 2 ^ (k + 1) := le_self_pow one_le_two (by omega)
      omega
    have h1k : 1 ≤ 2 ^ k - 1 := by
      have : 2 ≤ 2 ^ k := le_self_pow one_le_two (by omega)
      omega
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    refine matAt_congr lam r p hh _ t t' _ hB hP fun G G' w hw hPt hG hG' => ?_
    unfold child
    have hsome := isSome_of_snd (hPt.1 (w + 1))
    rw [← hsome]
    split
    · rename_i h0
      have hs := isState_child hG w hw h0
      have hs' := isState_child hG' w hw (hsome ▸ h0)
      rw [val_of _ hs, val_of _ hs']
      refine ih ⟨_, hs⟩ ⟨_, hs'⟩ ⟨?_, fun i j hi hj a b a' b' ha hb ha' hb' => ?_⟩
      · refine ofState_snd fun j => ?_
        rw [canon_snd, canon_snd]
        exact hPt.1 _
      have get : ∀ (H : Forest h) (i : ℕ) (a : Node h), ofState (canon H (subIx w)) i = some a →
          ∃ hib : i < 2 ^ h - 1, canon H (subIx w) ⟨i, hib⟩ = some a := by
        intro H i a ha
        by_cases hib : i < 2 ^ h - 1
        · exact ⟨hib, by simpa [ofState, hib] using ha⟩
        · simp [ofState, hib] at ha
      obtain ⟨hib, ea⟩ := get G i a ha
      obtain ⟨hjb, eb⟩ := get G j b hb
      obtain ⟨_, ea'⟩ := get G' i a' ha'
      obtain ⟨_, eb'⟩ := get G' j b' hb'
      have src : ∀ (H : Forest h) (i : ℕ) (hib : i < 2 ^ h - 1) (a : Node h),
          canon H (subIx w) ⟨i, hib⟩ = some a → ∃ n, H (subIx w i) = some n := by
        intro H i hib a ha
        have := isSome_of_snd (canon_snd H (subIx w) ⟨i, hib⟩)
        rw [ha] at this
        exact Option.isSome_iff_exists.1 this.symm
      obtain ⟨n, hn⟩ := src G i hib a ea
      obtain ⟨m, hm⟩ := src G j hjb b eb
      obtain ⟨n', hn'⟩ := src G' i hib a' ea'
      obtain ⟨m', hm'⟩ := src G' j hjb b' eb'
      have x := canon_pat G (subIx w) ⟨i, hib⟩ ⟨j, hjb⟩ (by change i ≠ 0; omega)
        (by change j ≠ 0; omega) n m a b hn hm ea eb
      have y := canon_pat G' (subIx w) ⟨i, hib⟩ ⟨j, hjb⟩ (by change i ≠ 0; omega)
        (by change j ≠ 0; omega) n' m' a' b' hn' hm' ea' eb'
      have z := hPt.2 _ _ (subIx_ge w i k hw hi) (subIx_ge w j k hw hj) n m n' m' hn hm hn' hm'
      exact x.trans (z.trans y.symm)
    · rfl

private lemma dressed_dist {h : ℕ} (u : State h) (hu : dress u.1 = u.1) : Dist (ofState u.1) := by
  intro i j n m hi hj hin hjm e
  have get : ∀ (i : ℕ) (n : Node h), i ≠ 0 → ofState u.1 i = some n →
      i < 2 ^ h - 1 ∧ n.1.1.val = rank u.1 i := by
    intro i n hi hin
    by_cases hib : i < 2 ^ h - 1
    · refine ⟨hib, ?_⟩
      have e1 : u.1 ⟨i, hib⟩ = some n := by simpa [ofState, hib] using hin
      rw [← hu] at e1
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.1 e1
      change (dstep u.1 i).1.val = rank u.1 i
      rw [dstep, ite_eq_right hi]
      have h1 : rank u.1 i ≤ i := (Finset.card_filter_le _ _).trans (by simp)
      have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
      exact Nat.mod_eq_of_lt (by omega)
    · simp [ofState, hib] at hin
  have mono : ∀ i j : ℕ, i < j → i ≠ 0 → (ofState u.1 i).isSome = true →
      rank u.1 i < rank u.1 j := by
    intro i j hij hi0 hs
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨by omega, hx.2⟩
    · have : i ∈ (Finset.range j).filter fun i => i ≠ 0 ∧ (ofState u.1 i).isSome = true :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hij, hi0, hs⟩
      exact absurd (Finset.mem_range.1 (Finset.mem_filter.1 (hsub this)).1) (lt_irrefl i)
  have a := (get i n hi hin).2
  have b := (get j m hj hjm).2
  have hr : rank u.1 i = rank u.1 j := by rw [← a, ← b, e]
  rcases lt_trichotomy i j with hl | he | hl
  · exact absurd hr (ne_of_lt (mono i j hl hi (by rw [hin]; rfl)))
  · exact he
  · exact absurd hr (ne_of_gt (mono j i hl hj (by rw [hjm]; rfl)))

private lemma dist_child {h : ℕ} {G : Forest h} (hD : Dist G) (w : ℕ) (hw : w < 2) :
    dress (canon G (subIx w)) = canon G (subIx w) := by
  refine canon_dress G (subIx w) fun i j _ _ n m hn hm e => Index.subIx_inj w hw ?_
  have pos : ∀ i, subIx w i ≠ 0 := fun i => by
    have : 0 < (w + 1) * 2 ^ gen i := by positivity
    unfold subIx
    omega
  exact hD _ _ n m (pos i) (pos j) hn hm e

private lemma matAt_dressed {m : ℕ} (f : State (m + 1) → ℝ) (φ : Tr → ℝ)
    (hf : ∀ u : State (m + 1), dress u.1 = u.1 → f u = φ (shp u.1)) (u : State (m + 1))
    (hu : dress u.1 = u.1) :
    (matAt lam (m + 1) r p 0).mulVec f u = next lam r p m φ (shp u.1) := by
  have h2 : 2 ≤ 2 ^ (m + 1) := le_self_pow one_le_two (by omega)
  have h3 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
  rw [← mstep, matAt_mulVec lam r p (by omega), matAt_mulVec lam r p (by omega)]
  refine run_pair lam r p (fun a F G => F = G ∧ 1 ≤ a ∧ Inv F a ∧ Dist F)
    (fun a F G hR => by rw [hR.1]) ?_ ?_ _ _ _ _ (by omega) _ _
    ⟨rfl, by omega, inv_state (by omega) u, dressed_dist u hu⟩ ?_
  · rintro a F G ⟨rfl, h1, hF, hD⟩ hb hp c
    exact ⟨rfl, by omega, inv_add hF h1 hb hp c, dist_add hF hD hb c⟩
  · rintro a F G ⟨rfl, h1, hF, hD⟩ hp
    exact ⟨rfl, by omega, inv_skip hF hp, hD⟩
  · rintro F G ⟨rfl, _, hF, hD⟩
    rw [show 2 ^ (m + 1) - 1 + 2 ^ (m + 1) = 2 ^ (m + 1 + 1) - 1 by omega] at hF
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold child
    split
    · rename_i h0
      have hs := isState_child hF w.val w.isLt h0
      rw [val_of _ hs, val_of _ hs]
      exact hf _ (dist_child hD w.val w.isLt)
    · rfl

/-- The value of `g` on the dressed state with a given tree. -/
private noncomputable def onTree {h : ℕ} (g : State h → ℝ) (τ : Tr) : ℝ := by
  classical exact if hx : ∃ u : State h, dress u.1 = u.1 ∧ shp u.1 = τ then g hx.choose else 0

private lemma onTree_spec {h : ℕ} (hh : 1 ≤ h) (g : State h → ℝ) (u : State h)
    (hu : dress u.1 = u.1) : g u = onTree g (shp u.1) := by
  classical
  have hx : ∃ v : State h, dress v.1 = v.1 ∧ shp v.1 = shp u.1 := ⟨u, hu, rfl⟩
  unfold onTree
  rw [dite_eq_left hx, dressed_eq hh _ u hx.choose_spec.1 hu hx.choose_spec.2]

private lemma pow_apply {m : ℕ} (g : State (m + 1) → ℝ) (t : State (m + 1)) :
    (matAt lam (m + 1) r p 0 ^ (m + 1)).mulVec g t =
      cnt (m + 1) true (shp t.1) *
        av lam r p (fun c => fromRoot lam r p (born c) m (onTree g)) := by
  have dressed : ∀ k (u : State (m + 1)), dress u.1 = u.1 →
      (matAt lam (m + 1) r p 0 ^ k).mulVec g u =
        (next lam r p m)^[k] (onTree g) (shp u.1) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      rw [pow_zero, Matrix.one_mulVec]
      exact onTree_spec (by omega) g u hu
    | succ k ih =>
      intro u hu
      rw [pow_succ', ← Matrix.mulVec_mulVec, Function.iterate_succ_apply']
      exact matAt_dressed lam r p _ _ ih u hu
  have hd := dress_state t
  have hdd : dress (dress t.1) = dress t.1 := dress_eq (dress_snd t.1)
  have hsh : shp (dress t.1) = shp t.1 :=
    treeOf_snd (ofState_snd (dress_snd t.1)) _ _
  have hdep : (matAt lam (m + 1) r p 0 ^ (m + 1)).mulVec g t =
      (matAt lam (m + 1) r p 0 ^ (m + 1)).mulVec g ⟨_, hd⟩ := by
    refine pow_dep lam r p (by omega) g (m + 1) (by omega) t ⟨_, hd⟩
      ⟨ofState_snd fun j => (dress_snd t.1 j).symm, fun i j hi _ n _ _ _ hn _ _ _ => ?_⟩
    simp [ofState, not_lt.2 hi] at hn
  rw [hdep, dressed (m + 1) ⟨_, hd⟩ hdd, hsh, next_iter]

/-! ### The law of the root -/

private def root {h : ℕ} (n : Bits) : Forest h := fun k =>
  if k = 0 then some ((0, true), n) else none

private lemma inv_root {h : ℕ} (n : Bits) : Inv (root (h := h) n) 1 := by
  refine ⟨fun j hj => ?_, fun j m hj => ?_, fun j hj0 hj => by omega⟩
  · rw [root, ite_eq_right (by omega)]
  · unfold root at hj
    split at hj
    · cases hj
      exact Nat.zero_le _
    · cases hj

private lemma dist_root {h : ℕ} (n : Bits) : Dist (root (h := h) n) := by
  intro i j x y hi _ hx
  rw [root, ite_eq_right hi] at hx
  cases hx

private lemma run_root {m : ℕ} (n : Bits) (d : ℕ) (hd : d ≤ m) (φ : Tr → ℝ) :
    run lam r p (fun G : Forest (m + 1) => φ (treeOf G (d + 1) 0))
      (List.range' 1 (2 ^ (d + 1) - 2)) (root n) = fromRoot lam r p n d φ := by
  induction d generalizing φ with
  | zero =>
    have e : (root (h := m + 1) n) 0 = some ((0, true), n) := rfl
    simp [run, fromRoot, treeOf, e]
  | succ d ih =>
    have h0 : 2 ≤ 2 ^ (d + 1) := le_self_pow one_le_two (by omega)
    have h1 : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by rw [pow_succ]; ring
    have h2 : 2 ^ (d + 1 + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
    have esplit : List.range' 1 (2 ^ (d + 1 + 1) - 2) =
        List.range' 1 (2 ^ (d + 1) - 2) ++ gl 0 (d + 1) := by
      have e1 : gl 0 (d + 1) = List.range' (1 + (2 ^ (d + 1) - 2)) (2 ^ (d + 1)) := by
        rw [gl, zero_add, one_mul]
        congr 1
        omega
      rw [e1, List.range'_append_1]
      congr 1
      omega
    rw [esplit, run_append, fromRoot, ← ih (by omega)]
    refine run_congr lam r p _ _ _ _ (by omega) le_rfl _ (inv_root n) fun G hG _ => ?_
    have s : (0 + 1) * 2 ^ (d + 1) - 1 = 1 + (2 ^ (d + 1) - 2) := by omega
    rw [run_gen lam r p (d + 1) 0 G _ φ (by omega) (by omega) (s.symm ▸ hG)
      (fun _ _ _ => rfl)]
    exact grow_flag lam r p d _ true _ _

/-- The bits of the root: with `seed = true` the proposed old bit is `0`. -/
private def sd (seed : Bool) (c : Coins) : Coins := (c.1, !seed && c.2.1, c.2.2)

private lemma init_eq {m : ℕ} (seed : Bool) (g : State (m + 1) → ℝ) (φ : Tr → ℝ)
    (hg : ∀ u : State (m + 1), dress u.1 = u.1 → g u = φ (shp u.1)) :
    initAt lam (m + 1) seed r p 0 ⬝ᵥ g =
      av lam r p (fun c => fromRoot lam r p (born (sd seed c)) m φ) := by
  classical
  have h0 : 2 ≤ 2 ^ (m + 1) := le_self_pow one_le_two (by omega)
  have h1 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
  have hroot : ∀ c : Coins, (fun k => if k = 0 then
        some (rootNode (h := m + 1) seed c.1 c.2.1 c.2.2.1 c.2.2.2) else none) =
      root (born (sd seed c)) := fun c => rfl
  have key : ∀ t : State (m + 1), initAt lam (m + 1) seed r p 0 t = av lam r p (fun c =>
      run lam r p (fun G => if canon G id = t.1 then 1 else 0)
        (List.range' 1 (2 ^ (m + 1) - 2)) (root (born (sd seed c)))) := by
    intro t
    have e1 : initAt lam (m + 1) seed r p 0 t = ∑ c : Coins,
        ev (bitWeight (MvPolynomial.C (sOf lam)) c.1) r p 0 *
          ev (bitWeight (MvPolynomial.X 0) c.2.1) r p 0 *
          ev (bitWeight (MvPolynomial.X 1) c.2.2.1) r p 0 *
          ev (bitWeight (MvPolynomial.X 1) c.2.2.2) r p 0 *
          ev (explore lam (fun F => if canon F id = t.1 then 1 else 0)
            (List.range' 1 (2 ^ (m + 1) - 2)) (root (born (sd seed c)))) r p 0 := by
      simp only [initAt, stateInit, ev, map_sum, map_mul, hroot]
    have e2 : ev (MvPolynomial.C (sOf lam)) r p 0 = sOf lam := by simp [ev]
    have e3 : ev (MvPolynomial.X 0) r p 0 = r := by simp [ev]
    have e4 : ev (MvPolynomial.X 1) r p 0 = p := by simp [ev]
    rw [e1, av]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ev_bit, ev_bit, ev_bit, ev_bit, e2, e3, e4,
      ev_explore lam r p _ _ _ _ (inv_root _) le_rfl (by omega), bw]
    congr 2
    funext G
    simp only [ev, apply_ite (MvPolynomial.eval ![r, p, 0]), map_one, map_zero]
  have swap : initAt lam (m + 1) seed r p 0 ⬝ᵥ g = av lam r p (fun c =>
      run lam r p (fun G => val g (canon G id))
        (List.range' 1 (2 ^ (m + 1) - 2)) (root (born (sd seed c)))) := by
    rw [dotProduct]
    have : ∀ t : State (m + 1), initAt lam (m + 1) seed r p 0 t * g t = av lam r p (fun c =>
        run lam r p (fun G => g t * (if canon G id = t.1 then 1 else 0))
          (List.range' 1 (2 ^ (m + 1) - 2)) (root (born (sd seed c)))) := by
      intro t
      rw [key, mul_comm, ← av_mul]
      congr 1
      funext c
      rw [run_mul]
    simp only [this]
    rw [← av_sum]
    congr 1
    funext c
    rw [← run_sum]
    congr 1
    funext G
    exact sum_val g _
  rw [swap]
  congr 1
  funext c
  rw [← run_root lam r p (born (sd seed c)) m le_rfl φ]
  refine run_pair lam r p (fun a F G => F = G ∧ 1 ≤ a ∧ Inv F a ∧ Dist F ∧ (F 0).isSome = true)
    (fun a F G hR => by rw [hR.1]) ?_ ?_ _ _ _ _ (by omega) _ _
    ⟨rfl, le_rfl, inv_root _, dist_root _, rfl⟩ ?_
  · rintro a F G ⟨rfl, ha, hF, hD, h00⟩ hb hp d
    refine ⟨rfl, by omega, inv_add hF ha hb hp d, dist_add hF hD hb d, ?_⟩
    rw [add_ne _ _ _ _ (by omega)]
    exact h00
  · rintro a F G ⟨rfl, ha, hF, hD, h00⟩ hp
    exact ⟨rfl, by omega, inv_skip hF hp, hD, h00⟩
  · rintro F G ⟨rfl, _, hF, hD, h00⟩
    have hs : IsState (canon F id) := by
      refine isState_canon F id h00 fun j hj hjb => ?_
      exact hF.cons j (by omega) (by omega)
    have hdr : dress (canon F id) = canon F id :=
      canon_dress F id fun i j hi hj n m hn hm e => hD i j n m hi hj hn hm e
    have ht : shp (canon F id) = treeOf F (m + 1) 0 :=
      treeOf_canon F id (fun _ _ _ => rfl) (m + 1) 0 (le_of_eq (by
        rw [pow_succ 2 (m + 1)]
        ring))
    rw [val_of g hs, hg ⟨_, hs⟩ hdr, ← ht]

/-! ### The five identities -/

private lemma width_cnt {h : ℕ} (F : Forest h)
    (hcl : ∀ q c, c < 2 → F q = none → F (2 * q + 1 + c) = none) (d k : ℕ) (f : Bool) :
    cnt (d + 1) f (treeOf F (d + 1) k) =
      ∑ i ∈ Finset.range (2 ^ d), (F ((k + 1) * 2 ^ d - 1 + i)).elim 0
        (fun n => ind (n.kid 0) + ind (n.kid 1)) := by
  induction d generalizing k f with
  | zero =>
    simp only [pow_zero, Finset.sum_range_one, mul_one, Nat.add_sub_cancel, Nat.add_zero]
    cases hk : F k with
    | none => simp [treeOf, hk, cnt]
    | some n => simp [treeOf, hk, cnt, Node.kid]
  | succ d ih =>
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have split : ∑ i ∈ Finset.range (2 ^ (d + 1)), (F ((k + 1) * 2 ^ (d + 1) - 1 + i)).elim 0
          (fun n => ind (n.kid 0) + ind (n.kid 1)) =
        cnt (d + 1) true (treeOf F (d + 1) (2 * k + 1)) +
          cnt (d + 1) true (treeOf F (d + 1) (2 * k + 2)) := by
      rw [ih (2 * k + 1), ih (2 * k + 2), h2, Finset.sum_range_add, ← h2]
      congr 1
      · rw [gl_start]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Nat.add_assoc, gl_next]
    rw [split]
    cases hk : F k with
    | none =>
      have a : F (2 * k + 1) = none := hcl k 0 two_pos hk
      have b : F (2 * k + 2) = none := hcl k 1 one_lt_two hk
      rw [treeOf.eq_2 F k (d + 1), hk, treeOf.eq_2 F (2 * k + 1) d, a,
        treeOf.eq_2 F (2 * k + 2) d, b]
      simp [cnt]
    | some n =>
      rw [treeOf.eq_2 F k (d + 1), hk]
      simp only [cnt]
      rw [cnt_flag d n.2.2.2.2.1 true, cnt_flag d n.2.2.2.2.2 true]

private lemma width_eq {m : ℕ} (t : State (m + 1)) : stateWidth t = cnt (m + 1) true (shp t.1) := by
  have h0 : 0 < 2 ^ m := by positivity
  have h1 : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + 2 ^ m := by rw [pow_succ]; omega
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have e : stateWidth t = ∑ k ∈ Finset.range (2 ^ (m + 1) - 1), if gen k = m then
      (ofState t.1 k).elim 0 (fun n => ind (n.kid 0) + ind (n.kid 1)) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ∀ b : Bool, (b.toNat : ℝ) = ind b := fun b => by cases b <;> simp [ind]
    simp only [ofState_val, Nat.add_sub_cancel, hc]
  rw [e, shp, width_cnt _ (closed_none t), h1, Finset.sum_range_add,
    Finset.sum_eq_zero (fun k hk => ?_), zero_add]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have a : ¬ gen (2 ^ m - 1 + i) < m := fun c => by
      rw [← gen_lt_iff] at c
      omega
    have b : gen (2 ^ m - 1 + i) < m + 1 := (gen_lt_iff _ _).1 (by omega)
    rw [ite_eq_left (by omega), zero_add, one_mul]
  · rw [Finset.mem_range, gen_lt_iff] at hk
    rw [ite_eq_right (by omega)]

private lemma next_cnt (m : ℕ) (τ : Tr) :
    next lam r p m (cnt (m + 1) true) τ = p * (uOf lam + r) * cnt (m + 1) true τ := by
  have e : (fun u => atDepth 0 u (cnt (m + 1) true)) = cnt (m + 1) true := by
    funext u
    cases u <;> rfl
  cases τ with
  | nil => simp [next, cnt]
  | node n a b =>
    rw [next, e, grow_cnt, grow_cnt, cnt]
    ring

/-- At `tau = 0` the power `M ^ h` has rank one, with eigenvalue `(p (u + r)) ^ h`. -/
theorem StateRankStmt_holds : StateRankStmt := by
  intro lam _ h hh r p
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have hW : (stateWidth : State (m + 1) → ℝ) = fun t => cnt (m + 1) true (shp t.1) :=
    funext width_eq
  have hpow : ∀ (g : State (m + 1) → ℝ) t, (matAt lam (m + 1) r p 0 ^ (m + 1)).mulVec g t =
      stateWidth t * (initAt lam (m + 1) false r p 0 ⬝ᵥ g) := by
    intro g t
    rw [pow_apply, width_eq, init_eq lam r p false g (onTree g)
      (fun u hu => onTree_spec (by omega) g u hu)]
    rfl
  have hroot : initAt lam (m + 1) false r p 0 ⬝ᵥ stateWidth = (p * (uOf lam + r)) ^ (m + 1) := by
    rw [init_eq lam r p false stateWidth (cnt (m + 1) true) (fun u _ => width_eq u)]
    simp only [fromRoot_cnt, av_mul]
    have : av lam r p (fun c => ind (born (sd false c)).2.2.2.1 + ind (born (sd false c)).2.2.2.2) =
        p * (uOf lam + r) := av_kids lam r p
    rw [this, pow_succ]
  refine ⟨?_, ?_, hroot, ?_, ?_⟩
  · ext t t'
    have := hpow (Pi.single t' 1) t
    rw [Matrix.mulVec_single_one, dotProduct_single_one] at this
    simpa [Matrix.vecMulVec_apply] using this
  · funext t
    rw [hW, mstep lam r p (cnt (m + 1) true) t, next_cnt]
    rfl
  · rw [init_eq lam r p true stateWidth (cnt (m + 1) true) (fun u _ => width_eq u)]
    simp only [fromRoot_cnt, av_mul]
    have : av lam r p (fun c => ind (born (sd true c)).2.2.2.1 + ind (born (sd true c)).2.2.2.2) =
        p * uOf lam := av_kids_seed lam r p
    rw [this, Nat.add_sub_cancel]
    ring
  · let φ : Tr → ℝ := fun τ => match τ with
      | .nil => 0
      | .node n _ _ => ind n.2.2.1
    have hφ : ∀ u : State (m + 1), stateFirst u = φ (shp u.1) := by
      intro u
      have hb : 0 < 2 ^ (m + 1) - 1 := by
        have : 2 ≤ 2 ^ (m + 1) := le_self_pow one_le_two (by omega)
        omega
      have := u.2.1 ⟨0, hb⟩
      rw [ite_eq_left rfl] at this
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 this
      have e : ofState u.1 0 = some n := by simpa [ofState, hb] using hn
      simp only [stateFirst, stateRoot, shp, treeOf, e, φ, Option.elim_some]
      rfl
    rw [init_eq lam r p false stateFirst φ (fun u _ => hφ u)]
    have : ∀ c, fromRoot lam r p (born (sd false c)) m φ = 1 := fun c =>
      fromRoot_root lam r p _ _ _ _ fun _ _ => rfl
    simp only [this, av_const]

end ArwHighDim.Seeded
