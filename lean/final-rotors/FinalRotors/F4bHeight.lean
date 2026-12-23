/-
Symmetry in final rotors, the potential. A closed medial walk on the torus splits at a
repeated midpoint into two shorter ones, so every closed walk has cost in `ℕ`. The height is minus the least cost
of a walk to the base midpoint.
-/
import FinalRotors.F
import FinalRotors.X24a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex X24a

namespace F4h

/-- A path of medial arcs: the arc `(x, d)` leads from `mpos x d` to `mpos x (d - 1)`. -/
private inductive Path : MidPos → List (Z2 × Fin 4) → MidPos → Prop
  | nil (a : MidPos) : Path a [] a
  | cons (x : Z2) (d : Fin 4) {l : List (Z2 × Fin 4)} {b : MidPos} :
      Path (mpos x (d - 1)) l b → Path (mpos x d) ((x, d) :: l) b

private lemma path_append {a b c : MidPos} {l l' : List (Z2 × Fin 4)} (h : Path a l b) (h' : Path b l' c) :
    Path a (l ++ l') c := by
  induction h with
  | nil => exact h'
  | cons x d _ ih => exact Path.cons x d (ih h')

private lemma path_split {c : MidPos} {l' : List (Z2 × Fin 4)} :
    ∀ (l : List (Z2 × Fin 4)) (a : MidPos), Path a (l ++ l') c → ∃ b, Path a l b ∧ Path b l' c := by
  intro l
  induction l with
  | nil => exact fun a h => ⟨a, Path.nil a, h⟩
  | cons p t ih =>
    intro a h
    cases h with
    | cons x d h' =>
      obtain ⟨b, h1, h2⟩ := ih _ h'
      exact ⟨b, Path.cons x d h1, h2⟩

private lemma path_head {a b : MidPos} {p : Z2 × Fin 4} {t : List (Z2 × Fin 4)} (h : Path a (p :: t) b) :
    a = mpos p.1 p.2 := by
  cases h with
  | cons x d _ => rfl

private lemma path_tail {a b : MidPos} {p : Z2 × Fin 4} {t : List (Z2 × Fin 4)} (h : Path a (p :: t) b) :
    Path (mpos p.1 (p.2 - 1)) t b := by
  cases h with
  | cons x d h' => exact h'

private lemma shift_zero (q : Z2) (a : MidPos) : shiftM q 0 a = a := by
  apply Subtype.ext
  show a.1 + 2 • mulG q 0 = a.1
  rw [mulG_zero, smul_zero, add_zero]

private lemma shift_shift (q z w : Z2) (a : MidPos) : shiftM q z (shiftM q w a) = shiftM q (w + z) a := by
  apply Subtype.ext
  show a.1 + 2 • mulG q w + 2 • mulG q z = a.1 + 2 • mulG q (w + z)
  rw [mulG_add, smul_add, add_assoc]

private lemma shift_mpos (q z x : Z2) (d : Fin 4) : mpos (x + mulG q z) d = shiftM q z (mpos x d) := by
  apply Subtype.ext
  show 2 • (x + mulG q z) + step d = 2 • x + step d + 2 • mulG q z
  rw [smul_add]; abel

/-- The arcs of `l` moved by the period `z`. -/
private def mv (q z : Z2) (l : List (Z2 × Fin 4)) : List (Z2 × Fin 4) := l.map fun p => (p.1 + mulG q z, p.2)

private lemma arcs_shift (q z : Z2) {a b : MidPos} {l : List (Z2 × Fin 4)} (h : Path a l b) :
    Path (shiftM q z a) (mv q z l) (shiftM q z b) := by
  induction h with
  | nil => exact Path.nil _
  | cons x d _ ih =>
    rw [← shift_mpos] at ih ⊢
    exact Path.cons _ _ ih

private noncomputable def cst {q m : Z2} (T : TorusFields q m) (k ℓ : Z2) (l : List (Z2 × Fin 4)) : ℝ :=
  (l.map fun p => acost T k ℓ p.1 p.2).sum

private lemma cst_append {q m : Z2} (T : TorusFields q m) (k ℓ : Z2) (l l' : List (Z2 × Fin 4)) :
    cst T k ℓ (l ++ l') = cst T k ℓ l + cst T k ℓ l' := by
  simp [cst]

private lemma cst_cons {q m : Z2} (T : TorusFields q m) (k ℓ x : Z2) (d : Fin 4) (l : List (Z2 × Fin 4)) :
    cst T k ℓ ((x, d) :: l) = acost T k ℓ x d + cst T k ℓ l := by
  simp [cst]

private lemma acost_per {q m : Z2} (T : TorusFields q m) (k ℓ x z : Z2) (d : Fin 4) :
    acost T k ℓ (x + mulG q z) d = acost T k ℓ x d := by
  have hFp : ∀ i j, T.E0 k i (x + mulG q z - unitStep j) = T.E0 k i (x - unitStep j) := by
    intro i j; rw [add_sub_right_comm]; exact T.E0_per _ _ _ _
  have h1 : ∀ e, stepVal (T.E0 k) (x + mulG q z) e = stepVal (T.E0 k) x e := by
    intro e
    unfold stepVal
    rw [T.E0_per, T.E0_per, hFp, hFp]
  unfold acost mB
  rw [h1, h1]

private lemma cst_shift {q m : Z2} (T : TorusFields q m) (k ℓ z : Z2) (l : List (Z2 × Fin 4)) :
    cst T k ℓ (mv q z l) = cst T k ℓ l := by
  unfold cst mv
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => acost_per T k ℓ _ _ _

private lemma sum_getElem {α : Type*} (f : α → ℝ) (d : α) :
    ∀ l : List α, ∑ n ∈ Finset.range l.length, f (l.getD n d) = (l.map f).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm, ← ih]
    simp

/-- Every closed path on the torus has its cost in `ℕ`. -/
private lemma closed {q m : Z2} (T : TorusFields q m) (k ℓ : Z2)
    (hs : ∀ h (w : MWalk q h), MSimple w → ∃ n : ℕ, w.cost T k ℓ = n) :
    ∀ (N : ℕ) (l : List (Z2 × Fin 4)) (h : Z2) (a : MidPos), l.length = N → Path a l (shiftM q h a) →
      ∃ n : ℕ, cst T k ℓ l = n := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro l h a hN hp
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, List.length_eq_zero_iff] at hN
      exact ⟨0, by simp [hN, cst]⟩
    subst hN
    set L := l.length with hL
    set e : Z2 × Fin 4 := (0, 0) with he
    set g : ℕ → Z2 × Fin 4 := fun i => l.getD i e with hg
    have gsplit : ∀ i, i < L → l.drop i = g i :: l.drop (i + 1) := by
      intro i hi
      have h1 : g i = l[i] := by simp only [hg]; exact List.getD_eq_getElem _ _ hi
      rw [h1]; exact List.drop_eq_getElem_cons hi
    have at_ : ∀ i, i < L → ∃ b, Path a (l.take i) b ∧ Path b (g i :: l.drop (i + 1)) (shiftM q h a) := by
      intro i hi
      have h1 := hp
      rw [← List.take_append_drop i l] at h1
      obtain ⟨b, h2, h3⟩ := path_split _ _ h1
      rw [gsplit i hi] at h3
      exact ⟨b, h2, h3⟩
    have start : mpos (g 0).1 (g 0).2 = a := by
      obtain ⟨b, h1, h2⟩ := at_ 0 hpos
      rw [List.take_zero] at h1
      cases h1
      exact (path_head h2).symm
    have next : ∀ i, i + 1 < L → mpos (g (i + 1)).1 (g (i + 1)).2 = mpos (g i).1 ((g i).2 - 1) := by
      intro i hi
      obtain ⟨b, -, h2⟩ := at_ i (by omega)
      rw [gsplit (i + 1) hi] at h2
      exact (path_head (path_tail h2)).symm
    have last : ∀ i, i + 1 = L → mpos (g i).1 ((g i).2 - 1) = shiftM q h a := by
      intro i hi
      obtain ⟨b, -, h2⟩ := at_ i (by omega)
      have h4 : l.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [h4] at h2
      have h3 := path_tail h2
      generalize mpos (g i).1 ((g i).2 - 1) = u at h3 ⊢
      cases h3
      rfl
    set X : ℕ → Z2 := fun n => (g (n % L)).1 + mulG q (((n / L : ℕ) : ℤ) • h) with hX
    set D : ℕ → Fin 4 := fun n => (g (n % L)).2 with hD
    have mid : ∀ n, mpos (X n) (D n) = shiftM q (((n / L : ℕ) : ℤ) • h) (mpos (g (n % L)).1 (g (n % L)).2) :=
      fun n => shift_mpos _ _ _ _
    let w : MWalk q h :=
      { len := L
        pos := hpos
        x := X
        d := D
        next := by
          intro n
          have r := Nat.mod_lt n hpos
          have dm := Nat.div_add_mod n L
          have rhs : mpos (X n) (D n - 1)
              = shiftM q (((n / L : ℕ) : ℤ) • h) (mpos (g (n % L)).1 ((g (n % L)).2 - 1)) := shift_mpos _ _ _ _
          rw [mid, rhs]
          rcases Nat.lt_or_ge (n % L + 1) L with hc | hc
          · have e1 : n + 1 = n % L + 1 + L * (n / L) := by omega
            have m1 : (n + 1) % L = n % L + 1 := by
              rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
            have d1 : (n + 1) / L = n / L := by
              rw [e1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hc, zero_add]
            rw [m1, d1, next _ hc]
          · have hc' : n % L + 1 = L := by omega
            have e1 : n + 1 = L * (n / L + 1) := by rw [Nat.mul_add, mul_one]; omega
            have m1 : (n + 1) % L = 0 := by rw [e1, Nat.mul_mod_right]
            have d1 : (n + 1) / L = n / L + 1 := by rw [e1, Nat.mul_div_cancel_left _ hpos]
            rw [m1, d1, start, last _ hc', shift_shift]
            congr 1
            push_cast
            rw [add_smul, one_smul, add_comm]
        dper := by
          intro n
          simp only [hD, Nat.add_mod_right]
        winding := by
          intro n
          have d1 : (n + L) / L = n / L + 1 := Nat.add_div_right _ hpos
          simp only [hX, Nat.add_mod_right, d1]
          push_cast
          rw [add_smul, one_smul, mulG_add, add_assoc] }
    have low : ∀ n, n < L → X n = (g n).1 ∧ D n = (g n).2 := by
      intro n hn
      refine ⟨?_, by simp only [hD, Nat.mod_eq_of_lt hn]⟩
      simp only [hX, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
      simp [mulG_zero]
    by_cases hsim : MSimple w
    · obtain ⟨n, hn⟩ := hs h w hsim
      refine ⟨n, ?_⟩
      rw [← hn]
      show cst T k ℓ l = ∑ n ∈ Finset.range L, acost T k ℓ (X n) (D n)
      rw [cst, ← sum_getElem (fun p : Z2 × Fin 4 => acost T k ℓ p.1 p.2) e l]
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨h1, h2⟩ := low n (Finset.mem_range.1 hn)
      rw [h1, h2]
    have rep : ∃ i j z, i < j ∧ j < L ∧ mpos (g i).1 (g i).2 = shiftM q z (mpos (g j).1 (g j).2) := by
      unfold MSimple at hsim
      push Not at hsim
      obtain ⟨i, j, hi, hj, ⟨z, hz⟩, hne⟩ := hsim
      change i < L at hi
      change j < L at hj
      change (mpos (X i) (D i)).1 = (mpos (X j) (D j)).1 + 2 • mulG q z at hz
      rw [(low i hi).1, (low i hi).2, (low j hj).1, (low j hj).2] at hz
      have h1 : mpos (g i).1 (g i).2 = shiftM q z (mpos (g j).1 (g j).2) := Subtype.ext hz
      rcases Nat.lt_or_ge i j with hij | hij
      · exact ⟨i, j, z, hij, hj, h1⟩
      · refine ⟨j, i, -z, by omega, hi, ?_⟩
        rw [h1, shift_shift, add_neg_cancel, shift_zero]
    obtain ⟨i, j, z, hij, hj, hz⟩ := rep
    set l1 := l.take i with hl1
    set l2 := (l.drop i).take (j - i) with hl2
    set l3 := l.drop j with hl3
    have dec : l = l1 ++ (l2 ++ l3) := by
      have h1 : (l.drop i).drop (j - i) = l3 := by
        rw [hl3, List.drop_drop]; congr 1; omega
      rw [hl1, hl2, ← h1, List.take_append_drop, List.take_append_drop]
    have h2 := hp
    rw [dec] at h2
    obtain ⟨b, p1, h3⟩ := path_split _ _ h2
    obtain ⟨b', p2, p3⟩ := path_split _ _ h3
    have hb : b = mpos (g i).1 (g i).2 := by
      have h4 : l2 = g i :: (l.drop (i + 1)).take (j - i - 1) := by
        rw [hl2, gsplit i (by omega), show j - i = (j - i - 1) + 1 by omega, List.take_succ_cons]
        simp
      rw [h4] at p2
      exact path_head p2
    have hb' : b' = mpos (g j).1 (g j).2 := by
      rw [hl3, gsplit j hj] at p3
      exact path_head p3
    have bb : b' = shiftM q (-z) b := by
      rw [hb, hb', hz, shift_shift, add_neg_cancel, shift_zero]
    have bb' : shiftM q z b' = b := by rw [bb, shift_shift, neg_add_cancel, shift_zero]
    have len2 : l2.length = j - i := by
      rw [hl2, List.length_take, List.length_drop]; omega
    have c2 : Path b l2 (shiftM q (-z) b) := bb ▸ p2
    have c1 : Path a (l1 ++ mv q z l3) (shiftM q (h + z) a) := by
      have h4 := arcs_shift q z p3
      rw [bb', shift_shift] at h4
      exact path_append p1 h4
    have len1 : (l1 ++ mv q z l3).length = i + (L - j) := by
      rw [List.length_append, mv, List.length_map, hl1, hl3, List.length_take, List.length_drop]; omega
    obtain ⟨n2, hn2⟩ := IH (j - i) (by omega) l2 (-z) b len2 c2
    obtain ⟨n1, hn1⟩ := IH (i + (L - j)) (by omega) _ (h + z) a len1 c1
    refine ⟨n1 + n2, ?_⟩
    rw [cst_append, cst_shift] at hn1
    have h5 : cst T k ℓ l = cst T k ℓ l1 + (cst T k ℓ l2 + cst T k ℓ l3) := by
      conv_lhs => rw [dec]
      rw [cst_append, cst_append]
    rw [h5, Nat.cast_add, ← hn1, ← hn2]; ring

private def Conn (a b : MidPos) : Prop := ∃ l, Path a l b

private lemma conn_trans {a b c : MidPos} (h : Conn a b) (h' : Conn b c) : Conn a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨_, path_append hl hl'⟩

private lemma conn_around (x : Z2) (d e : Fin 4) : Conn (mpos x d) (mpos x e) := by
  have one : ∀ d, Conn (mpos x d) (mpos x (d - 1)) := fun d => ⟨_, Path.cons x d (Path.nil _)⟩
  have h : ∀ d e : Fin 4, e = d ∨ e = d - 1 ∨ e = d - 1 - 1 ∨ e = d - 1 - 1 - 1 := by decide
  rcases h d e with rfl | rfl | rfl | rfl
  · exact ⟨[], Path.nil _⟩
  · exact one _
  · exact conn_trans (one _) (one _)
  · exact conn_trans (one _) (conn_trans (one _) (one _))

private lemma mpos_back (x : Z2) (d : Fin 4) : mpos (x + step d) (d + 2) = mpos x d := by
  have s : step (d + 2) = -step d := by
    revert d; decide
  apply Subtype.ext
  show 2 • (x + step d) + step (d + 2) = 2 • x + step d
  rw [s, smul_add, two_smul ℕ (step d)]; abel

private lemma all_of_step {p : Z2 → Prop} (h0 : p 0) (hs : ∀ a δ, p a ↔ p (a + step δ)) (x : Z2) : p x := by
  have line : ∀ (a : Z2) (δ : Fin 4), p a → ∀ n : ℤ, p (a + n • step δ) := by
    intro a δ ha n
    induction n using Int.induction_on with
    | zero => simpa using ha
    | succ m ih =>
      have := (hs _ δ).1 ih
      rwa [add_assoc, ← add_one_zsmul] at this
    | pred m ih =>
      refine (hs _ δ).2 ?_
      rwa [add_assoc, ← add_one_zsmul, sub_add_cancel]
  have h1 := line _ 1 (line 0 0 h0 (x 0)) (x 1)
  have e : (0 : Z2) + x 0 • step 0 + x 1 • step 1 = x := by
    ext i; fin_cases i <;> simp [step]
  rwa [e] at h1

private lemma conn_all (x y : Z2) (d e : Fin 4) : Conn (mpos x d) (mpos y e) := by
  have edge : ∀ (a : Z2) (δ : Fin 4), Conn (mpos a 0) (mpos (a + step δ) 0) ∧
      Conn (mpos (a + step δ) 0) (mpos a 0) := by
    intro a δ
    constructor
    · refine conn_trans (conn_around a 0 δ) ?_
      rw [← mpos_back a δ]
      exact conn_around _ _ _
    · refine conn_trans (conn_around _ 0 (δ + 2)) ?_
      rw [mpos_back a δ]
      exact conn_around _ _ _
  have all : ∀ y : Z2, Conn (mpos 0 0) (mpos y 0) ∧ Conn (mpos y 0) (mpos 0 0) := by
    refine all_of_step ⟨⟨[], Path.nil _⟩, ⟨[], Path.nil _⟩⟩ fun a δ => ⟨fun h => ?_, fun h => ?_⟩
    · exact ⟨conn_trans h.1 (edge a δ).1, conn_trans (edge a δ).2 h.2⟩
    · exact ⟨conn_trans h.1 (edge a δ).2, conn_trans (edge a δ).1 h.2⟩
  exact conn_trans (conn_around x d 0) (conn_trans (all x).2 (conn_trans (all y).1 (conn_around y 0 e)))

end F4h

open F4h in
/-- The potential. -/
theorem heightExists_holds : heightExists := by
  intro q m _ T k ℓ _ hs x0 d0
  classical
  set m0 := mpos x0 d0 with hm0
  set C : MidPos → Set ℝ := fun a => {c | ∃ z l, Path a l (shiftM q z m0) ∧ cst T k ℓ l = c} with hC
  have back : ∀ x d, ∃ cr : ℝ, ∀ c ∈ C (mpos x d), ∃ n : ℕ, c + cr = n := by
    intro x d
    obtain ⟨r, hr⟩ := conn_all x0 x d0 d
    refine ⟨cst T k ℓ r, ?_⟩
    rintro c ⟨z, l, hl, rfl⟩
    have h1 := arcs_shift q z hr
    have h2 := path_append hl h1
    obtain ⟨n, hn⟩ := closed T k ℓ hs _ _ z _ rfl h2
    rw [cst_append, cst_shift] at hn
    exact ⟨n, hn⟩
  set D : MidPos → ℝ := fun a => sInf (C a) with hD
  have least : ∀ x d, IsLeast (C (mpos x d)) (D (mpos x d)) := by
    intro x d
    obtain ⟨cr, hcr⟩ := back x d
    have ne : ∃ n : ℕ, ∃ c ∈ C (mpos x d), c + cr = n := by
      obtain ⟨l, hl⟩ := conn_all x x0 d d0
      have h1 : cst T k ℓ l ∈ C (mpos x d) := ⟨0, l, by rw [shift_zero]; exact hl, rfl⟩
      obtain ⟨n, hn⟩ := hcr _ h1
      exact ⟨n, _, h1, hn⟩
    obtain ⟨c0, h0, hn0⟩ := Nat.find_spec ne
    have low : IsLeast (C (mpos x d)) c0 := by
      refine ⟨h0, fun c hc => ?_⟩
      obtain ⟨n, hn⟩ := hcr c hc
      have h1 : Nat.find ne ≤ n := Nat.find_min' ne ⟨c, hc, hn⟩
      have h2 : ((Nat.find ne : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
      linarith
    have : D (mpos x d) = c0 := low.csInf_eq
    rw [this]; exact low
  have inv : ∀ z a, D (shiftM q z a) = D a := by
    intro z a
    have sub : ∀ w b, C b ⊆ C (shiftM q w b) := by
      rintro w b c ⟨z', l, hl, rfl⟩
      have h1 := arcs_shift q w hl
      rw [shift_shift] at h1
      exact ⟨_, _, h1, cst_shift T k ℓ w l⟩
    have e : C (shiftM q z a) = C a := by
      refine Set.Subset.antisymm ?_ (sub z a)
      have h1 := sub (-z) (shiftM q z a)
      rwa [shift_shift, add_neg_cancel, shift_zero] at h1
    simp only [hD, e]
  have pre : ∀ x d, acost T k ℓ x d + D (mpos x (d - 1)) ∈ C (mpos x d) := by
    intro x d
    obtain ⟨z, l, hl, hc⟩ := (least x (d - 1)).1
    exact ⟨z, _, Path.cons x d hl, by rw [cst_cons, hc]⟩
  refine ⟨fun x d => -D (mpos x d), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x d
    show -D (mpos x d) = -D (mpos (x + step d) (d + 2))
    rw [mpos_back]
  · intro x z d
    show -D (mpos (x + mulG q z) d) = -D (mpos x d)
    rw [shift_mpos, inv]
  · intro x d
    obtain ⟨cr, hcr⟩ := back x d
    obtain ⟨n1, h1⟩ := hcr _ (pre x d)
    obtain ⟨n2, h2⟩ := hcr _ (least x d).1
    have h3 := (least x d).2 (pre x d)
    have h4 : n2 ≤ n1 := by
      have : (n2 : ℝ) ≤ n1 := by linarith
      exact_mod_cast this
    refine ⟨n1 - n2, ?_⟩
    rw [Nat.cast_sub h4]; linarith
  · intro x d
    obtain ⟨z, l, hl, hc⟩ := (least x d).1
    refine ⟨z, ?_⟩
    have walk : ∀ (a b : MidPos) (l : List (Z2 × Fin 4)), Path a l b → (∃ z, b = shiftM q z m0) →
        cst T k ℓ l = D a →
        Relation.ReflTransGen (ZeroArc T k ℓ fun x d => -D (mpos x d)) a b := by
      intro a b l h
      induction h with
      | nil => exact fun _ _ => Relation.ReflTransGen.refl
      | @cons y e l b h ih =>
        intro hb hc
        obtain ⟨z', hz'⟩ := hb
        rw [cst_cons] at hc
        have h1 : D (mpos y (e - 1)) ≤ cst T k ℓ l := (least y (e - 1)).2 ⟨z', l, hz' ▸ h, rfl⟩
        have h2 := (least y e).2 (pre y e)
        refine Relation.ReflTransGen.head ?_ (ih ⟨z', hz'⟩ (by linarith))
        refine ⟨y, e, ?_, rfl, rfl⟩
        show acost T k ℓ y e = -D (mpos y (e - 1)) - -D (mpos y e)
        linarith
    exact walk _ _ l hl ⟨z, rfl⟩ hc

#print axioms heightExists_holds

end FinalRotors
