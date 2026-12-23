/-
Symmetry in final rotors, the disk lemma: the integer stream of `A` and the bound of its
range on the closed disk.

`streamRange_of` uses the facts `disk_inside`, `disk_crossed` and `disk_boundary` on the disk.
`hasDirIn_of_forall_exists` is for general use: a finite set in which every point has a step along `F` that
stays in the set contains a directed circuit of `F`.
-/
import FinalRotors.Interfaces

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

namespace J2a

lemma flowZ_rev (F : Fin 2 → Z2 → ℤ) (x : Z2) (d : Fin 4) : flowZ F (x + step d) (d + 2) = -flowZ F x d := by
  have h0 : step 0 = unitStep 0 := by decide
  have h1 : step 1 = unitStep 1 := by decide
  have h2 : step 2 = -unitStep 0 := by decide
  have h3 : step 3 = -unitStep 1 := by decide
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
  rcases hd with rfl | rfl | rfl | rfl
  · show -F 0 (x + step 0 - unitStep 0) = -F 0 x
    rw [h0, add_sub_cancel_right]
  · show -F 1 (x + step 1 - unitStep 1) = -F 1 x
    rw [h1, add_sub_cancel_right]
  · show F 0 (x + step 2) = - -F 0 (x - unitStep 0)
    rw [h2, neg_neg, ← sub_eq_add_neg]
  · show F 1 (x + step 3) = - -F 1 (x - unitStep 1)
    rw [h3, neg_neg, ← sub_eq_add_neg]

lemma flowZ_neg (F : Fin 2 → Z2 → ℤ) (x : Z2) (d : Fin 4) : flowZ (fun i y => -F i y) x d = -flowZ F x d := by
  unfold flowZ
  split_ifs <;> ring

/-- The circuit with the sites `w 0, …, w (n - 1)`. -/
def loopOf (n : ℕ) (hn : 3 ≤ n) (w : ℕ → Z2) (e : ℕ → Fin 4) (per : ∀ i, w (i % n) = w i)
    (next : ∀ i, w (i + 1) = w i + step (e i)) (inj : Set.InjOn w (Set.Iio n))
    (low : ∀ i, w 0 1 ≤ w i 1) (left : ∀ i, w i 1 = w 0 1 → w 0 0 ≤ w i 0) (east : e 0 = 0) : Loop n :=
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (1 < n) := ⟨by omega⟩
  { three := hn
    x := fun k => w k.val
    d := fun k => e k.val
    inj := fun a b h => ZMod.val_injective n (inj (ZMod.val_lt a) (ZMod.val_lt b) h)
    next := fun k => by
      show w (k + 1).val = w k.val + step (e k.val)
      rw [ZMod.val_add, ZMod.val_one, per, next]
    low := fun k => by
      show w (0 : ZMod n).val 1 ≤ w k.val 1
      rw [ZMod.val_zero]; exact low _
    left := fun k => by
      show w k.val 1 = w (0 : ZMod n).val 1 → w (0 : ZMod n).val 0 ≤ w k.val 0
      rw [ZMod.val_zero]; exact left _
    east := by
      show e (0 : ZMod n).val = 0
      rw [ZMod.val_zero]; exact east }

lemma loopOf_spec (S : Set Z2) (F : Fin 2 → Z2 → ℤ) (n : ℕ) (hn : 3 ≤ n) (w : ℕ → Z2) (e : ℕ → Fin 4)
    (per : ∀ i, w (i % n) = w i) (next : ∀ i, w (i + 1) = w i + step (e i)) (inj : Set.InjOn w (Set.Iio n))
    (low : ∀ i, w 0 1 ≤ w i 1) (left : ∀ i, w i 1 = w 0 1 → w 0 0 ≤ w i 0) (east : e 0 = 0)
    (mem : ∀ i, w i ∈ S)
    (sign : (∀ i < n, 0 < flowZ F (w i) (e i)) ∨ (∀ i < n, flowZ F (w i) (e i) < 0)) : HasDirIn S F := by
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨n, loopOf n hn w e per next inj low left east, fun i => mem _, ?_⟩
  rcases sign with h | h
  · exact Or.inl fun i => h _ (ZMod.val_lt i)
  · exact Or.inr fun i => h _ (ZMod.val_lt i)

end J2a

open J2a in
/-- A finite nonempty set in which every point has a step along `F` that stays in the set contains a directed
circuit of `F`. -/
theorem hasDirIn_of_forall_exists (S : Set Z2) (F : Fin 2 → Z2 → ℤ) (V : Set Z2) (hfin : V.Finite)
    (hne : V.Nonempty) (hS : V ⊆ S) (h : ∀ v ∈ V, ∃ d : Fin 4, v + step d ∈ V ∧ 0 < flowZ F v d) :
    HasDirIn S F := by
  classical
  choose! δ hδ using h
  set g : Z2 → Z2 := fun v => v + step (δ v) with hg
  have gmem : ∀ v ∈ V, ∀ i, g^[i] v ∈ V := by
    intro v hv i
    induction i with
    | zero => exact hv
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (hδ _ ih).1
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨u, hu, hper⟩ : ∃ u ∈ V, u ∈ Function.periodicPts g := by
    have : Finite V := hfin.to_subtype
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i => (⟨g^[i] v0, gmem v0 hv0 i⟩ : V)
    have e' := congrArg Subtype.val e
    simp only at e'
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm e.symm e'.symm (by omega)
    refine ⟨g^[i] v0, gmem v0 hv0 i, j - i, by omega, ?_⟩
    show g^[j - i] (g^[i] v0) = g^[i] v0
    rw [← Function.iterate_add_apply, show j - i + i = j by omega, ← e']
  set n := Function.minimalPeriod g u with hn
  have npos : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts hper
  set w0 : ℕ → Z2 := fun i => g^[i] u with hw0
  have w0per : ∀ i, w0 (i % n) = w0 i := fun i => Function.iterate_mod_minimalPeriod_eq
  have w0inj : Set.InjOn w0 (Set.Iio n) := Function.iterate_injOn_Iio_minimalPeriod
  have w0next : ∀ i, w0 (i + 1) = w0 i + step (δ (w0 i)) := fun i => Function.iterate_succ_apply' _ _ _
  have w0mem : ∀ i, w0 i ∈ V := gmem u hu
  have n3 : 3 ≤ n := by
    have s0 : ∀ a : Fin 4, step a ≠ 0 := by decide
    have s2 : ∀ a b : Fin 4, step a + step b = 0 → b = a + 2 := by decide
    have hz : w0 n = u := Function.iterate_minimalPeriod
    by_contra h3
    rcases (show n = 1 ∨ n = 2 by omega) with h | h
    · rw [h, w0next] at hz
      exact s0 _ (add_eq_left.1 hz)
    · have hz2 : u + step (δ u) + step (δ (u + step (δ u))) = u := by
        rw [h] at hz; exact hz
      rw [add_assoc] at hz2
      have hb : δ (u + step (δ u)) = δ u + 2 := s2 _ _ (add_eq_left.1 hz2)
      have a := (hδ u hu).2
      have b := (hδ (u + step (δ u)) (hδ u hu).1).2
      rw [hb, flowZ_rev] at b
      omega
  obtain ⟨k0, -, hmin⟩ := Finset.exists_min_image (Finset.range n) (fun i => toLex (w0 i 1, w0 i 0))
    ⟨0, Finset.mem_range.2 npos⟩
  set w : ℕ → Z2 := fun i => w0 (k0 + i) with hw
  set e : ℕ → Fin 4 := fun i => δ (w i) with he
  have per : ∀ i, w (i % n) = w i := by
    intro i
    show w0 (k0 + i % n) = w0 (k0 + i)
    rw [← w0per (k0 + i % n), ← w0per (k0 + i), Nat.add_mod_mod]
  have next : ∀ i, w (i + 1) = w i + step (e i) := fun i => w0next (k0 + i)
  have inj : Set.InjOn w (Set.Iio n) := by
    intro a ha b hb hab
    rw [Set.mem_Iio] at ha hb
    have h1 : w0 ((k0 + a) % n) = w0 ((k0 + b) % n) := by
      rw [w0per, w0per]; exact hab
    have h2 : (k0 + a) % n = (k0 + b) % n := w0inj (Nat.mod_lt _ npos) (Nat.mod_lt _ npos) h1
    have h3 : a % n = b % n := Nat.ModEq.add_left_cancel' k0 h2
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  have mem : ∀ i, w i ∈ S := fun i => hS (w0mem _)
  have pos : ∀ i, 0 < flowZ F (w i) (e i) := fun i => (hδ _ (w0mem _)).2
  have low : ∀ i, w 0 1 < w i 1 ∨ (w 0 1 = w i 1 ∧ w 0 0 ≤ w i 0) := by
    intro i
    have h1 := hmin ((k0 + i) % n) (Finset.mem_range.2 (Nat.mod_lt _ npos))
    rw [w0per] at h1
    exact Prod.Lex.toLex_le_toLex.1 h1
  have low1 : ∀ i, w 0 1 ≤ w i 1 := fun i => by rcases low i with h | ⟨h, -⟩ <;> omega
  have low0 : ∀ i, w i 1 = w 0 1 → w 0 0 ≤ w i 0 := fun i hi => by rcases low i with h | ⟨-, h⟩ <;> omega
  have wn : w n = w 0 := by rw [← per n, Nat.mod_self]
  have h01 : e 0 = 0 ∨ e 0 = 1 := by
    have h1 := low 1
    rw [show w 1 = w 0 + step (e 0) from next 0] at h1
    have : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases this (e 0) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    all_goals rw [h] at h1; simp [step] at h1
  rcases h01 with h0 | h0
  · exact loopOf_spec S F n n3 w e per next inj low1 low0 h0 mem (Or.inl fun i _ => pos i)
  have last : e (n - 1) = 2 := by
    have hz : w n = w (n - 1) + step (e (n - 1)) := by
      rw [← next, show n - 1 + 1 = n by omega]
    rw [wn] at hz
    have h1 := low (n - 1)
    rw [hz] at h1
    have : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases this (e (n - 1)) with h | h | h | h
    · rw [h] at h1; simp [step] at h1
    · rw [h] at h1; simp [step] at h1
    · exact h
    · exfalso
      have h13 : w (n - 1) = w 1 := by
        have s13 : ∀ x : Z2, x = x + step 3 + step 1 := by
          intro x
          have : step 3 + step 1 = 0 := by decide
          rw [add_assoc, this, add_zero]
        rw [h] at hz
        rw [show w 1 = w 0 + step (e 0) from next 0, h0, hz]
        exact s13 _
      have := inj (show n - 1 ∈ Set.Iio n by rw [Set.mem_Iio]; omega)
        (show 1 ∈ Set.Iio n by rw [Set.mem_Iio]; omega) h13
      omega
  set w' : ℕ → Z2 := fun i => w (n - i % n) with hw'
  set e' : ℕ → Fin 4 := fun i => e (n - 1 - i % n) + 2 with he'
  have w'0 : w' 0 = w 0 := by
    show w (n - 0 % n) = w 0
    rw [Nat.zero_mod, Nat.sub_zero, wn]
  have per' : ∀ i, w' (i % n) = w' i := fun i => by
    show w (n - i % n % n) = w (n - i % n)
    rw [Nat.mod_mod]
  have next' : ∀ i, w' (i + 1) = w' i + step (e' i) := by
    intro i
    have s2 : ∀ a : Fin 4, step a + step (a + 2) = 0 := by decide
    have hr : i % n < n := Nat.mod_lt _ npos
    have key : w (n - i % n) = w (n - 1 - i % n) + step (e (n - 1 - i % n)) := by
      rw [← next, show n - 1 - i % n + 1 = n - i % n by omega]
    have goal : w (n - (i + 1) % n) = w (n - 1 - i % n) := by
      have h1 : (i + 1) % n = (i % n + 1) % n := (Nat.mod_add_mod _ _ _).symm
      rcases (show i % n + 1 < n ∨ i % n + 1 = n by omega) with h | h
      · rw [h1, Nat.mod_eq_of_lt h, show n - (i % n + 1) = n - 1 - i % n by omega]
      · rw [h1, h, Nat.mod_self, Nat.sub_zero, wn, show n - 1 - i % n = 0 by omega]
    show w (n - (i + 1) % n) = w (n - i % n) + step (e (n - 1 - i % n) + 2)
    rw [goal, key, add_assoc, s2, add_zero]
  have inj' : Set.InjOn w' (Set.Iio n) := by
    intro a ha b hb hab
    rw [Set.mem_Iio] at ha hb
    have h1 : w ((n - a) % n) = w ((n - b) % n) := by
      rw [per, per]
      have := hab
      simp only [hw', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact this
    have h2 : (n - a) % n = (n - b) % n := inj (Nat.mod_lt _ npos) (Nat.mod_lt _ npos) h1
    have val : ∀ c < n, (n - c) % n = if c = 0 then 0 else n - c := by
      intro c hc
      split_ifs with h
      · rw [h, Nat.sub_zero, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [val a ha, val b hb] at h2
    split_ifs at h2 <;> omega
  refine loopOf_spec S F n n3 w' e' per' next' inj' (fun i => ?_) (fun i hi => ?_) ?_ (fun i => mem _)
    (Or.inr fun i hi => ?_)
  · rw [w'0]; exact low1 _
  · rw [w'0] at hi ⊢; exact low0 _ hi
  · show e (n - 1 - 0 % n) + 2 = 0
    rw [Nat.zero_mod, Nat.sub_zero, last]
    decide
  · have key : w (n - i % n) = w (n - 1 - i % n) + step (e (n - 1 - i % n)) := by
      have hr : i % n < n := Nat.mod_lt _ npos
      rw [← next, show n - 1 - i % n + 1 = n - i % n by omega]
    show flowZ F (w (n - i % n)) (e (n - 1 - i % n) + 2) < 0
    rw [key, flowZ_rev]
    have := pos (n - 1 - i % n)
    omega

namespace J2a

/-! ### The stream -/

/-- The sum of `F` out of `p`: up the column of `f`, along the row of `p`. -/
noncomputable def stream (A : Fin 2 → Z2 → ℤ) (p f : Z2) : ℤ :=
  ∑ y ∈ Finset.Ioc (p 1) (f 1), A 0 ![f 0, y] - ∑ x ∈ Finset.Ioc (p 0) (f 0), A 1 ![x, p 1]

lemma sum_Ioc_last (g : ℤ → ℤ) {a b : ℤ} (h : a < b) :
    ∑ t ∈ Finset.Ioc a b, g t = ∑ t ∈ Finset.Ioc a (b - 1), g t + g b := by
  have e : Finset.Ioc a b = insert b (Finset.Ioc a (b - 1)) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [e, Finset.sum_insert (by simp), add_comm]

lemma sum_Ioc_tele (g : ℤ → ℤ) {a b : ℤ} (h : a ≤ b) : ∑ t ∈ Finset.Ioc a b, (g (t - 1) - g t) = g a - g b := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_last _ (show a < b + 1 by omega), add_sub_cancel_right, ih]
    ring

lemma vec_eta (y : Z2) : (![y 0, y 1] : Z2) = y := by
  funext i
  fin_cases i <;> rfl

lemma stream_vertical (A : Fin 2 → Z2 → ℤ) (p y : Z2) (h : p 1 < y 1) :
    A 0 y = stream A p y - stream A p (y - unitStep 1) := by
  have e0 : (y - unitStep 1) 0 = y 0 := by simp [unitStep]
  have e1 : (y - unitStep 1) 1 = y 1 - 1 := by simp [unitStep]
  unfold stream
  rw [e0, e1, sum_Ioc_last _ h, vec_eta]
  ring

lemma stream_horizontal (A : Fin 2 → Z2 → ℤ) (p q y : Z2)
    (sol : ∀ v ∈ Set.Icc p q, ∑ k : Fin 4, flowZ A v k = 0)
    (h0 : p 0 < y 0) (h0' : y 0 ≤ q 0) (h1 : p 1 ≤ y 1) (h1' : y 1 ≤ q 1) :
    A 1 y = stream A p (y - unitStep 0) - stream A p y := by
  have e0 : (y - unitStep 0) 0 = y 0 - 1 := by simp [unitStep]
  have e1 : (y - unitStep 0) 1 = y 1 := by simp [unitStep]
  have row : ∑ x ∈ Finset.Ioc (p 0) (y 0), A 1 ![x, p 1]
      = ∑ x ∈ Finset.Ioc (p 0) (y 0 - 1), A 1 ![x, p 1] + A 1 ![y 0, p 1] :=
    sum_Ioc_last _ h0
  have col : ∑ t ∈ Finset.Ioc (p 1) (y 1), A 0 ![y 0, t]
      - ∑ t ∈ Finset.Ioc (p 1) (y 1), A 0 ![y 0 - 1, t] = A 1 ![y 0, p 1] - A 1 y := by
    rw [← Finset.sum_sub_distrib]
    have each : ∀ t ∈ Finset.Ioc (p 1) (y 1),
        A 0 ![y 0, t] - A 0 ![y 0 - 1, t] = A 1 ![y 0, t - 1] - A 1 ![y 0, t] := by
      intro t ht
      rw [Finset.mem_Ioc] at ht
      have hv : (![y 0, t] : Z2) ∈ Set.Icc p q := by
        refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> omega
      have s := sol _ hv
      rw [Fin.sum_univ_four] at s
      have a : (![y 0, t] : Z2) - unitStep 0 = ![y 0 - 1, t] := by
        funext i; fin_cases i <;> simp [unitStep]
      have b : (![y 0, t] : Z2) - unitStep 1 = ![y 0, t - 1] := by
        funext i; fin_cases i <;> simp [unitStep]
      change A 0 ![y 0, t] + A 1 ![y 0, t] + -A 0 (![y 0, t] - unitStep 0) + -A 1 (![y 0, t] - unitStep 1) = 0 at s
      rw [a, b] at s
      omega
    rw [Finset.sum_congr rfl each, sum_Ioc_tele (fun t => A 1 ![y 0, t]) h1, vec_eta]
  unfold stream
  rw [e0, e1, row]
  omega

/-! ### Faces and the disk -/

lemma face_back (x : Z2) (d : Fin 4) : Loop.face (x + step d) (d + 2) = Loop.face x (d - 1) := by
  have h : ∀ d : Fin 4, step d - (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d + 2)
      = -(![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d - 1) := by decide
  unfold Loop.face
  rw [add_sub_assoc, h, ← sub_eq_add_neg]

lemma flowZ_faces (X : DiskData) (A : Fin 2 → Z2 → ℤ) (H : Z2 → ℤ)
    (hA : ∀ e, X.meets e → A e.2 e.1 = H (leftFace e) - H (rightFace e)) (x : Z2) (d : Fin 4)
    (hm : X.meets (edgeOf x d)) : flowZ A x d = H (Loop.face x d) - H (Loop.face x (d - 1)) := by
  have s0 : step 0 = unitStep 0 := by decide
  have s1 : step 1 = unitStep 1 := by decide
  have f0 : Loop.face x 0 = x := Loop.face_zero x
  have f1 : Loop.face x 1 = x - unitStep 0 := by rw [Loop.face_one, s0]
  have f2 : Loop.face x 2 = x - unitStep 0 - unitStep 1 := by rw [Loop.face_two, s0, s1]
  have f3 : Loop.face x 3 = x - unitStep 1 := by rw [Loop.face_three, s1]
  have fin4 : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  rcases fin4 d with rfl | rfl | rfl | rfl
  · rw [show (0 : Fin 4) - 1 = 3 by decide, f0, f3]
    exact hA _ hm
  · rw [show (1 : Fin 4) - 1 = 0 by decide, f1, f0]
    exact hA _ hm
  · rw [show (2 : Fin 4) - 1 = 1 by decide, f2, f1]
    show -A 0 (x - unitStep 0) = _
    have h : A 0 (x - unitStep 0) = H (x - unitStep 0) - H (x - unitStep 0 - unitStep 1) := hA _ hm
    rw [h, neg_sub]
  · rw [show (3 : Fin 4) - 1 = 2 by decide, f3, f2]
    show -A 1 (x - unitStep 1) = _
    have h : A 1 (x - unitStep 1) = H (x - unitStep 1 - unitStep 0) - H (x - unitStep 1) := hA _ hm
    rw [h, neg_sub, sub_right_comm x (unitStep 1)]

/-- A face of the closed disk that the boundary does not visit has all its corners inside. -/
lemma corner_inside (h_cr : disk_crossed) (h_bd : disk_boundary) (X : DiskData) {g : Z2}
    (hg : g ∈ X.closedFaces) (hΓ : ∀ k, X.Γ.x k ≠ g) (v : Z2) (q : Fin 4) (hv : Loop.face v q = g) :
    v ∈ X.inside := by
  have side : ∀ e : Z2 × Fin 2, leftFace e = g ∨ rightFace e = g →
      (e.1 ∈ X.inside ↔ e.1 + unitStep e.2 ∈ X.inside) := by
    intro e he
    by_contra hc
    have hcr := (h_cr X e).2 hc
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hcr
    rcases (h_bd X k).2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he with he | he
    · exact hΓ k (a.symm.trans he)
    · exact hΓ (k + 1) (b.symm.trans he)
    · exact hΓ (k + 1) (b.symm.trans he)
    · exact hΓ k (a.symm.trans he)
  have c1 : g ∈ X.inside ↔ g + unitStep 0 ∈ X.inside := side (g, 0) (Or.inl rfl)
  have c2 : g ∈ X.inside ↔ g + unitStep 1 ∈ X.inside := side (g, 1) (Or.inr rfl)
  have c3 : g + unitStep 1 ∈ X.inside ↔ g + unitStep 1 + unitStep 0 ∈ X.inside :=
    side (g + unitStep 1, 0) (Or.inr (show g + unitStep 1 - unitStep 1 = g from add_sub_cancel_right _ _))
  have corners : ∀ (w : Z2) (k : Fin 4), Loop.face w k = g →
      w = g ∨ w = g + unitStep 0 ∨ w = g + unitStep 1 + unitStep 0 ∨ w = g + unitStep 1 := by
    intro w k hw
    have s0 : step 0 = unitStep 0 := by decide
    have s1 : step 1 = unitStep 1 := by decide
    have fin4 : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases fin4 k with rfl | rfl | rfl | rfl
    · rw [Loop.face_zero] at hw
      exact Or.inl hw
    · rw [Loop.face_one, s0] at hw
      exact Or.inr (Or.inl (by rw [← hw, sub_add_cancel]))
    · rw [Loop.face_two, s0, s1] at hw
      exact Or.inr (Or.inr (Or.inl (by rw [← hw, sub_add_cancel, sub_add_cancel])))
    · rw [Loop.face_three, s1] at hw
      exact Or.inr (Or.inr (Or.inr (by rw [← hw, sub_add_cancel])))
  have all : g ∈ X.inside := by
    obtain ⟨w, hw, k, hk⟩ := hg
    rcases corners w k hk.symm with rfl | rfl | rfl | rfl
    · exact hw
    · exact c1.2 hw
    · exact c2.2 (c3.2 hw)
    · exact c2.2 hw
  rcases corners v q hv with rfl | rfl | rfl | rfl
  · exact all
  · exact c1.1 all
  · exact c3.1 (c2.1 all)
  · exact c2.1 all

/-- A function on the faces that gives `A` and is at most `M` on the boundary is at most `M` on the closed
disk, if `A` has no circuit. -/
lemma le_of_boundary (h_in : disk_inside) (h_cr : disk_crossed) (h_bd : disk_boundary) (X : DiskData)
    (hX : X.Good) (A : Fin 2 → Z2 → ℤ) (H : Z2 → ℤ)
    (hA : ∀ e, X.meets e → A e.2 e.1 = H (leftFace e) - H (rightFace e)) (M : ℤ) (hM : ∀ k, H (X.Γ.x k) ≤ M)
    (hno : ¬ HasDirIn (Set.Icc X.p X.q) A) : ∀ f ∈ X.closedFaces, H f ≤ M := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨f, hf, hfM⟩ := hc
  apply hno
  set U : Z2 → Prop := fun g => g ∈ X.closedFaces ∧ M < H g with hU
  have box : X.inside ⊆ Set.Icc X.p X.q := by
    intro v hv
    have h := h_in X hX hv
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := h.1 i
      fin_cases i <;> simp [unitStep] at this ⊢ <;> omega
    · have := h.2 i
      fin_cases i <;> simp [unitStep] at this ⊢ <;> omega
  have fin : X.inside.Finite := (Set.finite_Icc X.p X.q).subset box
  have Ucorner : ∀ v q, U (Loop.face v q) → v ∈ X.inside := by
    intro v q h
    refine corner_inside h_cr h_bd X h.1 (fun k hk => ?_) v q rfl
    have h1 := h.2
    rw [← hk] at h1
    exact absurd (hM k) (not_le.2 h1)
  set V : Set Z2 := {v | (∃ q, U (Loop.face v q)) ∧ ∃ q, ¬ U (Loop.face v q)} with hV
  have Vin : V ⊆ X.inside := by
    rintro v ⟨⟨q, hq⟩, -⟩
    exact Ucorner v q hq
  refine hasDirIn_of_forall_exists _ _ V (fin.subset Vin) ?_ (Vin.trans box) ?_
  · have Ufin : {g | U g}.Finite := by
      refine ((fin.prod (Set.finite_univ : (Set.univ : Set (Fin 4)).Finite)).image
        fun a => Loop.face a.1 a.2).subset ?_
      rintro g ⟨⟨v, hv, k, rfl⟩, -⟩
      exact ⟨(v, k), ⟨hv, Set.mem_univ _⟩, rfl⟩
    obtain ⟨g, hg, hmax⟩ := Set.exists_max_image {g | U g} (fun g => g 0) Ufin ⟨f, hf, hfM⟩
    have s0 : step 0 = unitStep 0 := by decide
    have s1 : step 1 = unitStep 1 := by decide
    refine ⟨g + unitStep 1 + unitStep 0, ⟨2, ?_⟩, 3, ?_⟩
    · rw [Loop.face_two, s0, s1, add_sub_cancel_right, add_sub_cancel_right]
      exact hg
    · rw [Loop.face_three, s1, add_right_comm, add_sub_cancel_right]
      intro h
      have := hmax _ h
      simp [unitStep] at this
  · rintro v ⟨⟨q, hq⟩, q', hq'⟩
    have turn : ∀ a : Fin 4 → Bool, (∃ q, a q = true) → (∃ q, a q = false) →
        ∃ d, a d = true ∧ a (d - 1) = false := by decide
    obtain ⟨d, hd, hd'⟩ := turn (fun k => decide (U (Loop.face v k))) ⟨q, decide_eq_true hq⟩
      ⟨q', decide_eq_false hq'⟩
    have high : U (Loop.face v d) := of_decide_eq_true hd
    have low : ¬ U (Loop.face v (d - 1)) := of_decide_eq_false hd'
    have vin : v ∈ X.inside := Ucorner v d high
    have m : X.meets (edgeOf v d) := by
      have s0 : step 0 = unitStep 0 := by decide
      have s1 : step 1 = unitStep 1 := by decide
      have s2 : step 2 = -unitStep 0 := by decide
      have s3 : step 3 = -unitStep 1 := by decide
      have hd4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by clear hd hd' high low; revert d; decide
      have win : v + step d ∈ X.inside := Ucorner _ (d + 1) (by rw [Loop.face_step]; exact high)
      rcases hd4 with rfl | rfl | rfl | rfl
      · exact Or.inl vin
      · exact Or.inl vin
      · refine Or.inl ?_
        show v - unitStep 0 ∈ X.inside
        rwa [s2, ← sub_eq_add_neg] at win
      · refine Or.inl ?_
        show v - unitStep 1 ∈ X.inside
        rwa [s3, ← sub_eq_add_neg] at win
    refine ⟨d, ⟨⟨d + 1, ?_⟩, d + 2, ?_⟩, ?_⟩
    · rw [Loop.face_step]; exact high
    · rw [face_back]; exact low
    · rw [flowZ_faces X A H hA v d m]
      have h1 : H (Loop.face v (d - 1)) ≤ M := by
        by_contra h2
        exact low ⟨⟨v, vin, _, rfl⟩, not_le.1 h2⟩
      have h3 := high.2
      omega

/-! ### The boundary -/

lemma crossedBy_eq {f f' : Z2} {d d' : Fin 4} (h : crossedBy f d = crossedBy f' d') :
    (f = f' ∧ d = d') ∨ (f' = f + step d ∧ d' = d + 2) := by
  have s0 : step 0 = unitStep 0 := by decide
  have s1 : step 1 = unitStep 1 := by decide
  have s2 : step 2 = -unitStep 0 := by decide
  have s3 : step 3 = -unitStep 1 := by decide
  have hd : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  have e0 : ∀ z, crossedBy z 0 = (z + unitStep 0, 1) := fun _ => rfl
  have e1 : ∀ z, crossedBy z 1 = (z + unitStep 1, 0) := fun _ => rfl
  have e2 : ∀ z, crossedBy z 2 = (z, 1) := fun _ => rfl
  have e3 : ∀ z, crossedBy z 3 = (z, 0) := fun _ => rfl
  have a02 : (2 : Fin 4) = 0 + 2 := by decide
  have a13 : (3 : Fin 4) = 1 + 2 := by decide
  have a20 : (0 : Fin 4) = 2 + 2 := by decide
  have a31 : (1 : Fin 4) = 3 + 2 := by decide
  have n01 : (0 : Fin 2) ≠ 1 := by decide
  rcases hd d with rfl | rfl | rfl | rfl <;> rcases hd d' with rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3, Prod.mk.injEq, n01, n01.symm, and_false, and_true] at h
  · exact Or.inl ⟨add_right_cancel h, rfl⟩
  · refine Or.inr ⟨?_, a02⟩
    rw [s0, h]
  · exact Or.inl ⟨add_right_cancel h, rfl⟩
  · refine Or.inr ⟨?_, a13⟩
    rw [s1, h]
  · refine Or.inr ⟨?_, a20⟩
    rw [s2, h, add_neg_cancel_right]
  · exact Or.inl ⟨h, rfl⟩
  · refine Or.inr ⟨?_, a31⟩
    rw [s3, h, add_neg_cancel_right]
  · exact Or.inl ⟨h, rfl⟩

/-- Two values on the boundary differ by at most the first sum of the disk inequality. -/
lemma boundary_osc (h_cr : disk_crossed) (h_bd : disk_boundary) (X : DiskData) (H : Z2 → ℤ)
    (hH : IsStreamZ X H) (i j : ZMod X.m) : H (X.Γ.x j) - H (X.Γ.x i) ≤ X.B := by
  set g : ZMod X.m → ℤ := fun k => H (X.Γ.x k) with hg
  set cb : ZMod X.m → Z2 × Fin 2 := fun k => crossedBy (X.Γ.x k) (X.Γ.d k) with hcb
  have cbinj : Function.Injective cb := by
    intro a b h
    rcases crossedBy_eq h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact X.Γ.inj h1
    · have hb : X.Γ.x b = X.Γ.x (a + 1) := by rw [h1, X.Γ.next]
      have := X.Γ.inj hb
      exact absurd (show X.Γ.d b = X.Γ.d (b - 1) + 2 by rw [h2, this, add_sub_cancel_right]) (X.Γ.no_reversal b)
  have jump : ∀ k, |g (k + 1) - g k| = |X.A (cb k).2 (cb k).1| := by
    intro k
    have mem : cb k ∈ X.crossed := Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩
    have m : X.meets (cb k) := by
      have h := (h_cr X _).1 mem
      by_contra hc
      exact h ⟨fun a => absurd (Or.inl a) hc, fun a => absurd (Or.inr a) hc⟩
    rw [hH _ m]
    show |H (X.Γ.x (k + 1)) - H (X.Γ.x k)| = |H (leftFace (cb k)) - H (rightFace (cb k))|
    rcases (h_bd X k).2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b, abs_sub_comm]
    · rw [a, b]
  have total : ∑ k, |g (k + 1) - g k| = X.B := by
    unfold DiskData.B
    rw [Finset.sum_congr rfl fun k _ => jump k]
    unfold DiskData.crossed
    rw [Finset.sum_image fun a _ b _ h => cbinj h]
  have shift : ∑ k, |g (i + k + 1) - g (i + k)| = X.B := by
    rw [← total]
    exact Equiv.sum_comp (Equiv.addLeft i) fun k => |g (k + 1) - g k|
  set t := (j - i).val with ht
  have tlt : t < X.m := ZMod.val_lt _
  have tele : ∑ s ∈ Finset.range t, (g (i + (s : ZMod X.m) + 1) - g (i + (s : ZMod X.m))) = g j - g i := by
    have h := Finset.sum_range_sub (fun s : ℕ => g (i + (s : ZMod X.m))) t
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at h
    rw [h, ht, ZMod.natCast_zmod_val, add_sub_cancel]
  show g j - g i ≤ X.B
  rw [← tele, ← shift, sum_zmod X.m fun k => |g (i + k + 1) - g (i + k)|]
  refine (Finset.sum_le_sum fun s _ => le_abs_self _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 tlt.le) fun _ _ _ => abs_nonneg _

end J2a

open J2a

/-- `A` has an integer stream on the disk, and its range on the closed disk is at most the
first sum of the disk inequality. -/
theorem streamRange_of (h_in : disk_inside) (h_cr : disk_crossed) (h_bd : disk_boundary) : streamRange := by
  intro X hX
  set H := stream X.A X.p with hHdef
  have hH : IsStreamZ X H := by
    rintro ⟨y, i⟩ hm
    have bnd : ∀ v ∈ X.inside, ∀ k : Fin 2, X.p k + 1 ≤ v k ∧ v k ≤ X.q k - 1 := by
      intro v hv k
      have h := h_in X hX hv
      have a := h.1 k
      have b := h.2 k
      fin_cases k <;> simp [unitStep] at a b ⊢ <;> omega
    have fin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases fin2 i with rfl | rfl
    · have key : X.p 0 ≤ y 0 ∧ X.p 1 < y 1 := by
        rcases hm with h | h
        · have a := bnd _ h 0
          have b := bnd _ h 1
          dsimp only at a b
          omega
        · have a := bnd _ h 0
          have b := bnd _ h 1
          simp [unitStep] at a b
          omega
      exact stream_vertical _ _ _ key.2
    · have key : X.p 0 < y 0 ∧ y 0 ≤ X.q 0 ∧ X.p 1 ≤ y 1 ∧ y 1 ≤ X.q 1 := by
        rcases hm with h | h
        · have a := bnd _ h 0
          have b := bnd _ h 1
          dsimp only at a b
          omega
        · have a := bnd _ h 0
          have b := bnd _ h 1
          simp [unitStep] at a b
          omega
      exact stream_horizontal _ _ X.q _ hX.sol key.1 key.2.1 key.2.2.1 key.2.2.2
  refine ⟨H, hH, fun f hf g hg => ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k => H (X.Γ.x k)) ⟨0, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun k => H (X.Γ.x k)) ⟨0, Finset.mem_univ _⟩
  have up := le_of_boundary h_in h_cr h_bd X hX X.A H hH (H (X.Γ.x j)) (fun k => hj k (Finset.mem_univ _))
    hX.noA f hf
  have down := le_of_boundary h_in h_cr h_bd X hX (fun a y => -X.A a y) (fun y => -H y)
    (fun e he => by rw [hH e he]; ring) (-H (X.Γ.x i)) (fun k => neg_le_neg (hi k (Finset.mem_univ _)))
    (fun ⟨k, l, hl, hs⟩ => hX.noA ⟨k, l, hl, by
      rcases hs with h | h
      · refine Or.inr fun a => ?_
        have := h a
        rw [flowZ_neg] at this
        omega
      · refine Or.inl fun a => ?_
        have := h a
        rw [flowZ_neg] at this
        omega⟩) g hg
  have osc := boundary_osc h_cr h_bd X H hH i j
  omega

#print axioms hasDirIn_of_forall_exists
#print axioms streamRange_of

end FinalRotors
