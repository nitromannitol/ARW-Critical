/-
Every chord of the disk lemma has a step along which the first state is positive: otherwise the chord and the
piece of the arc between its ends form a counterclockwise circuit inside the disk.
-/
import FinalRotors.J2Walk

namespace FinalRotors.J2d

open AlignedRotor AlignedRotor.Circuit FinalRotors.J2W

/-- A function on faces that is constant across the edges between two faces of winding number zero, and
vanishes far away, vanishes on every face of winding number zero. -/
lemma ext_zero {m : ℕ} [NeZero m] (Γ : Loop m) (G : Z2 → ℤ) (p q : Z2)
    (hG : ∀ f s, Γ.wind f = 0 → Γ.wind (f + step s) = 0 → G (f + step s) = G f)
    (hbox : ∀ f, f ∉ Set.Icc p q → Γ.wind f = 0 ∧ G f = 0) (f : Z2) (hf : Γ.wind f = 0) : G f = 0 := by
  have far : ∀ (g : Z2) (s : Fin 4) (i : Fin 2), step s i = -1 → ∃ n : ℕ, g + n • step s ∉ Set.Icc p q := by
    intro g s i hs
    refine ⟨(g i - p i + 1).toNat, fun h => ?_⟩
    have := h.1 i
    rw [Pi.add_apply, Pi.smul_apply, hs] at this
    simp only [nsmul_eq_mul] at this
    omega
  have succ : ∀ (g : Z2) (s : Fin 4) (n : ℕ), g + (n + 1) • step s = g + n • step s + step s := by
    intro g s n; rw [succ_nsmul, add_assoc]
  set r : ZMod m → Z2 := fun j => Loop.face (Γ.x j) (Γ.d j - 1) with hr
  have r0 : ∀ j, Γ.wind (r j) = 0 := fun j => Γ.wind_right j
  have around : ∀ (j : ZMod m) (n : ℕ) (s : Fin 4), (Γ.d j - 1 - s).val = n →
      Γ.wind (Loop.face (Γ.x j) s) = 0 → G (Loop.face (Γ.x j) s) = G (r j) := by
    intro j n
    induction n with
    | zero =>
      intro s hs _
      have : ∀ o s : Fin 4, (o - 1 - s).val = 0 → s = o - 1 := by decide
      rw [this _ _ hs]
    | succ n ih =>
      intro s hs h0
      have h1 : Γ.wind (Loop.face (Γ.x j) (s + 1)) = 0 := by
        have h := Γ.wind_face j s
        have h' := Γ.wind_face j (s + 1)
        rw [show Γ.wind (Loop.face (Γ.x j) (Γ.d j - 1)) = 0 from r0 j, zero_add] at h h'
        rw [h0] at h
        have key : ∀ o rr s : Fin 4, o ≠ rr → ¬ (s - o).val < (rr - o).val → s ≠ o - 1 →
            ¬ (s + 1 - o).val < (rr - o).val := by decide
        have c : ¬ (s - Γ.d j).val < (Γ.rin j - Γ.d j).val := by
          intro c
          rw [if_pos c] at h
          exact zero_ne_one h
        have ne : s ≠ Γ.d j - 1 := by
          intro e
          rw [e, sub_self] at hs
          exact Nat.succ_ne_zero n hs.symm
        rw [h', if_neg (key _ _ _ (Γ.out_ne_rin j) c ne)]
      have off : ∀ s : Fin 4, Loop.face (Γ.x j) (s + 1) = Loop.face (Γ.x j) s + step (s + 2) := by
        intro s
        have e : ∀ s : Fin 4, -((![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (s + 1))
            = -((![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) s) + step (s + 2) := by decide
        unfold Loop.face
        rw [sub_eq_add_neg, e s, ← add_assoc, ← sub_eq_add_neg]
      have hs' : (Γ.d j - 1 - (s + 1)).val = n := by
        have : ∀ (x s : Fin 4) (n : Fin 4), x - s = n → x - (s + 1) = n - 1 := by
          intro x s n h; rw [← h]; abel
        rw [this _ _ _ rfl]
        have key : ∀ y : Fin 4, y.val = n + 1 → (y - 1).val = n := by
          intro y hy
          have h1 : (1 : Fin 4) ≤ y := by rw [Fin.le_def]; simp [hy]
          rw [Fin.sub_val_of_le h1]; simp [hy]
        exact key _ hs
      have := hG (Loop.face (Γ.x j) s) (s + 2) h0 (off s ▸ h1)
      rw [← off s] at this
      rw [← this]
      exact ih (s + 1) hs' h1
  have next : ∀ j, G (r (j + 1)) = G (r j) := by
    intro j
    have e : Loop.face (Γ.x (j + 1)) (Γ.d j + 2) = r j := by
      have c : ∀ o : Fin 4, step o - (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (o + 2)
          = -((![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (o - 1)) := by decide
      simp only [hr]
      unfold Loop.face
      rw [Γ.next, add_sub_assoc, c, ← sub_eq_add_neg]
    have h := around (j + 1) _ (Γ.d j + 2) rfl (e ▸ r0 j)
    rw [e] at h
    exact h.symm
  have all : ∀ j : ZMod m, G (r j) = G (r 0) := by
    intro j
    have : ∀ n : ℕ, G (r n) = G (r 0) := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero]
      | succ n ih => rw [Nat.cast_succ, next, ih]
    rw [← ZMod.natCast_zmod_val j]
    exact this _
  have base : G (r 0) = 0 := by
    have r3 : r 0 = Γ.x 0 + step 3 := by
      have c : (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) 3 = -step 3 := by decide
      simp only [hr]
      rw [Γ.east, show (0 : Fin 4) - 1 = 3 by decide]
      unfold Loop.face
      rw [c, sub_neg_eq_add]
    have low : ∀ n : ℕ, Γ.wind (r 0 + n • step 3) = 0 := by
      intro n
      by_contra h
      classical
      have bx : ∀ k, Γ.x k ∈ Set.Icc (fun i => if i = 1 then Γ.x 0 1 else
          Finset.univ.inf' Finset.univ_nonempty (fun k => Γ.x k i))
          (Finset.univ.sup' Finset.univ_nonempty Γ.x) := by
        intro k
        refine ⟨fun i => ?_, Finset.le_sup' Γ.x (Finset.mem_univ k)⟩
        dsimp only
        split_ifs with c
        · rw [c]; exact Γ.low k
        · exact Finset.inf'_le (fun k => Γ.x k i) (Finset.mem_univ k)
      have := (Γ.wind_box bx h).1 1
      dsimp only at this
      rw [if_pos rfl, r3, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
        show step 3 1 = -1 by decide] at this
      simp only [nsmul_eq_mul] at this
      omega
    have con : ∀ n : ℕ, G (r 0 + n • step 3) = G (r 0) := by
      intro n
      induction n with
      | zero => rw [zero_nsmul, add_zero]
      | succ n ih =>
        rw [succ, hG _ 3 (low n) (by rw [← succ]; exact low _), ih]
    obtain ⟨n, hn⟩ := far (r 0) 3 1 (by decide)
    rw [← con n]
    exact (hbox _ hn).2
  obtain ⟨n, hn⟩ := far f 2 0 (by decide)
  have run : ∀ k : ℕ, (∀ i ≤ k, Γ.wind (f + i • step 2) = 0) → G (f + k • step 2) = G f := by
    intro k
    induction k with
    | zero => intro _; rw [zero_nsmul, add_zero]
    | succ k ih =>
      intro h
      have a := h k (Nat.le_succ k)
      have b := h (k + 1) le_rfl
      rw [succ] at b ⊢
      rw [hG _ 2 a b]
      exact ih fun i hi => h i (Nat.le_succ_of_le hi)
  by_cases hall : ∀ i : ℕ, Γ.wind (f + i • step 2) = 0
  · rw [← run n fun i _ => hall i]
    exact (hbox _ hn).2
  · classical
    push Not at hall
    have h0 := Nat.find_spec hall
    have hmin : ∀ i < Nat.find hall, Γ.wind (f + i • step 2) = 0 := fun i hi => by
      have := Nat.find_min hall hi
      exact not_not.1 this
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hall = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun e => h0 ?_
      rw [e, zero_nsmul, add_zero]; exact hf
    rw [hk] at h0 hmin
    have gk := run k fun i hi => hmin i (Nat.lt_succ_of_le hi)
    have wk := hmin k (Nat.lt_succ_self k)
    set v := f + k • step 2 with hv
    have f0 : Loop.face v 0 = v := by
      unfold Loop.face
      rw [show (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) 0 = 0 by decide, sub_zero]
    have f1 : Loop.face v 1 = f + (k + 1) • step 2 := by
      have c : (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) 1 = -step 2 := by decide
      unfold Loop.face
      rw [c, sub_neg_eq_add, succ]
    have on : ∃ j, Γ.x j = v := by
      by_contra h
      push Not at h
      apply h0
      rw [← f1, Γ.wind_off v h 1, ← Γ.wind_off v h 0, f0]
      exact wk
    obtain ⟨j, hj⟩ := on
    have := around j _ 0 rfl (by rw [hj, f0]; exact wk)
    rw [hj, f0] at this
    rw [← gk, this, all, base]

/-- The circuit made of a piece of the arc and a path back beside it, turned counterclockwise: the path is
followed as given when it lies on the left of the arc and backwards when it lies on the right. -/
lemma chord_circuit (hw : disk_wind) {X : DiskData} (G : X.Good) (s : Bool) {ja jb L : ℕ}
    (ha : 0 < ja) (hb : jb ≤ X.n - 1) (hab : ja ≤ jb) (hL : 0 < L) (R : ℕ → Z2) (e : ℕ → Fin 4)
    (h0 : R 0 = X.c jb) (h1 : R L = X.c ja) (hst : ∀ i < L, R (i + 1) = R i + step (e i))
    (hinj : Set.InjOn R (Set.Iic L)) (hin : ∀ i < L, R i ∈ X.inside)
    (hoff : ∀ i, 0 < i → i < L → ∀ j ≤ X.n, R i ≠ X.c j)
    (hoffe : ∀ i < L, ∀ j < X.n, edgeOf (X.c j) (X.d j) ≠ edgeOf (R i) (e i))
    (hsec : e 0 ∈ sectorDirs s (X.d (jb - 1)) (X.d jb)) :
    ∃ (m : ℕ) (l : Loop m), (∀ i, l.x i ∈ X.inside) ∧ ∀ i,
      (s = true ∧ ((∃ j < X.n, l.x i = X.c j ∧ l.d i = X.d j) ∨ ∃ k < L, l.x i = R k ∧ l.d i = e k)) ∨
      (s = false ∧ ((∃ j < X.n, l.x i = X.c j + step (X.d j) ∧ l.d i = X.d j + 2) ∨
        ∃ k < L, l.x i = R k + step (e k) ∧ l.d i = e k + 2)) := by
  have hn := G.two
  have hjb : jb < X.n := by omega
  have hlt : ja < jb := by
    refine hab.lt_of_ne fun h => ?_
    have : R 0 = R L := by rw [h0, h1, h]
    have := hinj (Set.mem_Iic.2 (Nat.zero_le _)) (Set.mem_Iic.2 le_rfl) this
    omega
  set p := jb - ja with hp
  have hp0 : 0 < p := by omega
  have three : 3 ≤ p + L := by
    by_contra h
    have p1 : p = 1 := by omega
    have L1 : L = 1 := by omega
    have jj : jb = ja + 1 := by omega
    have a := hst 0 hL
    rw [zero_add, show (1 : ℕ) = L by omega, h1, h0, jj, G.next ja (by omega), add_assoc] at a
    have z : step (X.d ja) + step (e 0) = 0 := by
      have := congrArg (fun y => -X.c ja + y) a
      simpa using this.symm
    have d2 : ∀ a b : Fin 4, step a + step b = 0 → b = a + 2 := by decide
    have := hoffe 0 hL ja (by omega)
    rw [h0, jj, G.next ja (by omega), d2 _ _ z, edgeOf_rev] at this
    exact this rfl
  have : NeZero (p + L) := ⟨by omega⟩
  have arc : ∀ i < p, X.c (ja + (i + 1)) = X.c (ja + i) + step (X.d (ja + i)) := fun i hi => by
    rw [← add_assoc]; exact G.next _ (by omega)
  obtain ⟨x, d, xinj, xnext, xmem, -, ⟨xp, dp, dpm⟩⟩ :=
    closed_glue p L hp0 hL (fun i => X.c (ja + i)) R (fun i => X.d (ja + i)) e arc hst
      (by rw [h0, show ja + p = jb by omega]) (by rw [h1, add_zero])
      (fun i hi k hk h => by
        have := arc_ne G (by rw [Set.mem_Iio] at hi; omega) (by rw [Set.mem_Iio] at hk; omega) h
        omega)
      (hinj.mono Set.Iio_subset_Iic_self)
      (fun i hi k hk h => by
        rcases Nat.eq_zero_or_pos k with k0 | k0
        · rw [k0, h0] at h
          have := arc_ne G (by omega) (by omega) h
          omega
        · exact hoff k k0 hk _ (by omega) h.symm)
  have xin : ∀ k, x k ∈ X.inside := by
    intro k
    rcases xmem k with ⟨i, hi, a, -⟩ | ⟨i, hi, a, -⟩
    · rw [a]; exact arc_inside G (by omega) (by omega)
    · rw [a]; exact hin i hi
  have xoff : ∀ j, jb < j → j ≤ X.n → ∀ k, x k ≠ X.c j := by
    intro j j1 j2 k h
    rcases xmem k with ⟨i, hi, a, -⟩ | ⟨i, hi, a, -⟩
    · have := arc_ne G (by omega) j2 (a.symm.trans h)
      omega
    · rcases Nat.eq_zero_or_pos i with i0 | i0
      · rw [i0, h0] at a
        have := arc_ne G (by omega) j2 (a.symm.trans h)
        omega
      · exact hoff i i0 hi j j2 (a.symm.trans h)
  have dv : d ((p : ZMod (p + L))) = e 0 := dp
  have xv : x (p : ZMod (p + L)) = X.c jb := xp.trans h0
  have din : d ((p : ZMod (p + L)) - 1) = X.d (jb - 1) := by
    rw [dpm, show ja + (p - 1) = jb - 1 by omega]
  have nr : X.d jb ≠ X.d (jb - 1) + 2 := arc_no_reversal G (by omega) hjb
  -- the faces of the next edge of the arc lie outside every such circuit
  have outer : ∀ {m : ℕ} [NeZero m] (l : Loop m), (∀ i, l.x i ∈ X.inside) →
      (∀ j, jb < j → j ≤ X.n → ∀ i, l.x i ≠ X.c j) → l.wind (Loop.face (X.c jb) (X.d jb)) = 0 := by
    intro m _ l lin loff
    classical
    have f2 : ∀ u : Z2, Loop.face u 2 = u - unitStep 0 - unitStep 1 := by
      intro u
      have c : (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) 2 = unitStep 0 + unitStep 1 := by decide
      unfold Loop.face
      rw [c, sub_add_eq_sub_sub]
    have zero : ∀ f, X.Γ.wind f = 0 → Loop.face (f + (unitStep 0 + unitStep 1)) 2 = f ∧
        f + (unitStep 0 + unitStep 1) ∉ X.inside := by
      intro f hf
      have a : Loop.face (f + (unitStep 0 + unitStep 1)) 2 = f := by rw [f2]; abel
      refine ⟨a, fun h => ?_⟩
      have h' : X.Γ.wind (f + (unitStep 0 + unitStep 1) - unitStep 0 - unitStep 1) = 1 := h
      rw [← f2, a, hf] at h'
      exact zero_ne_one h'
    have offl : ∀ u, u ∉ X.inside → ∀ i, l.x i ≠ u := fun u hu i h => hu (h ▸ lin i)
    let y : ZMod X.m ⊕ ZMod m → Z2 := Sum.elim X.Γ.x l.x
    have ne : (Finset.univ : Finset (ZMod X.m ⊕ ZMod m)).Nonempty := ⟨Sum.inl 0, Finset.mem_univ _⟩
    set pp := Finset.univ.inf' ne y
    set qq := Finset.univ.sup' ne y
    have bx : ∀ k, y k ∈ Set.Icc pp qq := fun k =>
      ⟨Finset.inf'_le y (Finset.mem_univ k), Finset.le_sup' y (Finset.mem_univ k)⟩
    have key : ∀ f, X.Γ.wind f = 0 → l.wind f = 0 := by
      refine ext_zero X.Γ l.wind pp qq (fun f s hf hg => ?_) (fun f hf => ⟨?_, ?_⟩)
      · obtain ⟨a, ha⟩ := zero f hf
        obtain ⟨b, hb⟩ := zero _ hg
        set u := f + (unitStep 0 + unitStep 1) with hu
        have eu : f + step s + (unitStep 0 + unitStep 1) = u + step s := by rw [hu]; abel
        rw [eu] at b hb
        have w1 : l.wind f = l.wind u := by
          have h := l.wind_off u (offl u ha) 2
          rwa [a] at h
        have w2 : l.wind (f + step s) = l.wind (u + step s) := by
          have h := l.wind_off (u + step s) (offl _ hb) 2
          rwa [b] at h
        have w3 : l.wind (u + step s) = l.wind u := by
          have h := l.wind_off (u + step s) (offl _ hb) (s + 1)
          rw [Loop.face_step, l.wind_off u (offl u ha)] at h
          exact h.symm
        rw [w2, w3, w1]
      · by_contra h
        exact hf (X.Γ.wind_box (fun k => bx (Sum.inl k)) h)
      · by_contra h
        exact hf (l.wind_box (fun k => bx (Sum.inr k)) h)
    have cn : X.c X.n ∉ X.inside := G.ends.2.1
    have wn : l.wind (X.c X.n) = 0 := by
      have g0 : X.Γ.wind (Loop.face (X.c X.n) 2) = 0 := by
        rcases hw X.m X.Γ (Loop.face (X.c X.n) 2) with h | h
        · exact h
        · rw [f2] at h
          exact absurd h cn
      have h := l.wind_off (X.c X.n) (offl _ cn) 2
      rw [← h]
      exact key _ g0
    have along : ∀ k j, j + k = X.n → jb < j → l.wind (X.c j) = 0 := by
      intro k
      induction k with
      | zero =>
        intro j hj _
        rw [show j = X.n by omega]; exact wn
      | succ k ih =>
        intro j hj hjb'
        have nx := G.next j (by omega)
        have a := l.wind_off (X.c j) (loff j hjb' (by omega)) (X.d j)
        have b := l.wind_off (X.c (j + 1)) (loff (j + 1) (by omega) (by omega)) (X.d j + 1)
        rw [nx, Loop.face_step, a, ← nx] at b
        rw [b]
        exact ih (j + 1) (by omega) (by omega)
    have w1 := along (X.n - (jb + 1)) (jb + 1) (by omega) (by omega)
    have b := l.wind_off (X.c (jb + 1)) (loff (jb + 1) (by omega) (by omega)) (X.d jb + 1)
    rw [G.next jb hjb, Loop.face_step, ← G.next jb hjb, w1] at b
    exact b
  have pos : ∀ {m : ℕ} [NeZero m] (l : Loop m) (i : ZMod m), l.x i = X.c jb → ∀ q : Fin 4,
      l.wind (Loop.face (X.c jb) q) = if (q - l.d i).val < (l.d (i - 1) + 2 - l.d i).val then 1 else 0 := by
    intro m _ l i hi q
    have h := l.wind_face i q
    rw [l.wind_right i, zero_add, hi] at h
    exact h
  have secL : ∀ din o k : Fin 4, k ∈ sectorDirs true din o → o ≠ din + 2 →
      (o - (din + 2)).val < (k - (din + 2)).val := by decide
  have secR : ∀ din o k : Fin 4, k ∈ sectorDirs false din o → o ≠ din + 2 →
      (o - k).val < (din + 2 - k).val := by decide
  obtain ⟨k0, ⟨l, lx, ld⟩ | ⟨l, lx, ld⟩⟩ := loop_of_closed three x d xinj xnext
  · have lin : ∀ i, l.x i ∈ X.inside := fun i => by rw [lx]; exact xin _
    have W := outer l lin (fun j j1 j2 i h => xoff j j1 j2 _ ((lx i).symm.trans h))
    cases s with
    | false =>
      exfalso
      have i0 : l.x ((p : ZMod (p + L)) - k0) = X.c jb := by rw [lx, sub_add_cancel]; exact xv
      have h := pos l _ i0 (X.d jb)
      rw [W, ld, ld, sub_add_cancel,
        show (p : ZMod (p + L)) - k0 - 1 + k0 = (p : ZMod (p + L)) - 1 by ring, dv, din,
        if_pos (secR _ _ _ hsec nr)] at h
      exact zero_ne_one h
    | true =>
      refine ⟨p + L, l, lin, fun i => Or.inl ⟨rfl, ?_⟩⟩
      rcases xmem (i + k0) with ⟨j, hj, a, b⟩ | ⟨j, hj, a, b⟩
      · exact Or.inl ⟨ja + j, by omega, (lx i).trans a, (ld i).trans b⟩
      · exact Or.inr ⟨j, hj, (lx i).trans a, (ld i).trans b⟩
  · have lin : ∀ i, l.x i ∈ X.inside := fun i => by rw [lx]; exact xin _
    have W := outer l lin (fun j j1 j2 i h => xoff j j1 j2 _ ((lx i).symm.trans h))
    cases s with
    | true =>
      exfalso
      have i0 : l.x (k0 - (p : ZMod (p + L))) = X.c jb := by rw [lx, sub_sub_cancel]; exact xv
      have h := pos l _ i0 (X.d jb)
      have c : ∀ a : Fin 4, a + 2 + 2 = a := by decide
      rw [W, ld, ld,
        show k0 - (k0 - (p : ZMod (p + L))) - 1 = (p : ZMod (p + L)) - 1 by ring,
        show k0 - (k0 - (p : ZMod (p + L)) - 1) - 1 = (p : ZMod (p + L)) by ring, dv, din, c,
        if_pos (secL _ _ _ hsec nr)] at h
      exact zero_ne_one h
    | false =>
      refine ⟨p + L, l, lin, fun i => Or.inr ⟨rfl, ?_⟩⟩
      have nx := xnext (k0 - i - 1)
      rw [sub_add_cancel] at nx
      rcases xmem (k0 - i - 1) with ⟨j, hj, a, b⟩ | ⟨j, hj, a, b⟩
      · refine Or.inl ⟨ja + j, by omega, ?_, by rw [ld, b]⟩
        rw [lx, nx, a, b]
      · refine Or.inr ⟨j, hj, ?_, by rw [ld, b]⟩
        rw [lx, nx, a, b]

lemma stepVal_rev (F : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal F (x + step d) (d + 2) = -stepVal F x d := by
  rw [stepVal_eq, stepVal_eq, edgeOf_rev, sg_add_two]
  push_cast; ring

end FinalRotors.J2d

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit FinalRotors.J2W FinalRotors.J2d

theorem chordStep_of (hw : disk_wind) : chordStep := by
  intro X G H _ t P s a b hab hlt ha hb k
  by_contra hneg
  push Not at hneg
  have hn := G.two
  have lens := P.range s a b hab
  obtain ⟨ja0, -, -⟩ := switches_mem lens.1
  obtain ⟨-, jbn, sec⟩ := switches_mem lens.2
  have mono := sw_mono (X := X) (H := H) (t := t) (s := s) hlt.le lens.2
  set ja := (sw X H t s a).1 with hja
  set jb := (sw X H t s b).1 with hjb
  have opp := P.opposite s a b hab
  -- values along the arc
  have arcmeet : ∀ j < X.n, X.meets (edgeOf (X.c j) (X.d j)) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with j0 | j0
    · have : X.c (j + 1) ∈ X.inside := arc_inside G (by omega) (by omega)
      rw [← edgeOf_rev, ← G.next j hj]
      exact meets_of_inside X this _
    · exact meets_of_inside X (arc_inside G j0 hj) _
  have hval : ∀ (η : Fin 2 → Z2 → ℝ), (∀ e, X.meets e → η e.2 e.1 = 1 / 2 ∨ η e.2 e.1 = -(1 / 2)) →
      ∀ x d, X.meets (edgeOf x d) → stepVal η x d = 1 / 2 ∨ stepVal η x d = -(1 / 2) := by
    intro η h x d m
    rw [stepVal_eq]
    rcases sg_abs d with c | c <;> rcases h _ m with v | v <;> rw [c, v] <;> norm_num
  have diff : ∀ x d, X.meets (edgeOf x d) → stepVal X.η1 x d
      = stepVal X.η0 x d + (sg d : ℝ) * (X.C (edgeOf x d).2 (edgeOf x d).1 : ℝ) := by
    intro x d m
    rw [stepVal_eq, stepVal_eq, G.diff _ m]
    ring
  have arcval : ∀ j < X.n, stepVal X.η0 (X.c j) (X.d j) = -(1 / 2) ∧ stepVal X.η1 (X.c j) (X.d j) = 1 / 2 := by
    intro j hj
    have m := arcmeet j hj
    have e := diff _ _ m
    rw [C_arc G hj, ← Int.cast_mul, sg_mul_self, Int.cast_one] at e
    rcases hval _ G.half _ _ m with u | u <;> rcases hval _ G.half1 _ _ m with v | v <;>
      rw [u, v] at e <;> norm_num at e
    exact ⟨u, v⟩
  -- the departing end and its chord
  have chordval : ∀ γ : Walk, ChordFacts X γ → (∀ i < γ.len, stepVal X.η0 (γ.w i) (γ.e i) ≤ 0) →
      ∀ i < γ.len, stepVal X.η0 (γ.w i) (γ.e i) = -(1 / 2) ∧ stepVal X.η1 (γ.w i) (γ.e i) = -(1 / 2) := by
    intro γ F hle i hi
    have m : X.meets (edgeOf (γ.w i) (γ.e i)) := meets_of_inside X (F.inside i hi) _
    have u : stepVal X.η0 (γ.w i) (γ.e i) = -(1 / 2) := by
      rcases hval _ G.half _ _ m with u | u
      · have := hle i hi
        rw [u] at this
        norm_num at this
      · exact u
    refine ⟨u, ?_⟩
    rw [diff _ _ m, C_off (F.off i hi), u]
    simp
  cases s with
  | true =>
    have da : departs X H t true a = true := by simpa [isUp] using ha
    have kk : k = a := if_pos da
    rw [kk] at hneg
    have hc := P.chord true a b hab da
    set γ := P.path true a
    have F := chord_facts G hc lens.1
    set L := γ.len with hL
    have back : ∀ i < L, γ.w (L - i) = γ.w (L - 1 - i) + step (γ.e (L - 1 - i)) := by
      intro i hi
      have := (hc.step (L - 1 - i) (by omega)).1
      rwa [show L - 1 - i + 1 = L - i by omega] at this
    have c2 : ∀ a : Fin 4, a + 2 + 2 = a := by decide
    obtain ⟨m, l, lin, lst⟩ := chord_circuit hw G true ja0 jbn mono hc.pos (fun i => γ.w (L - i))
      (fun i => γ.e (L - 1 - i) + 2)
      (by rw [Nat.sub_zero]; exact hc.stop.1)
      (by rw [Nat.sub_self]; exact hc.start.1)
      (fun i hi => by
        have := back i hi
        rw [show L - (i + 1) = L - 1 - i by omega, this, step_step_add_two])
      (fun i hi j hj h => by
        rw [Set.mem_Iic] at hi hj
        have := hc.simple (Set.mem_Iic.2 (show L - i ≤ γ.len by omega))
          (Set.mem_Iic.2 (show L - j ≤ γ.len by omega)) h
        omega)
      (fun i hi => by
        rcases Nat.eq_zero_or_pos i with i0 | i0
        · rw [i0, Nat.sub_zero, hL, hc.stop.1]
          exact arc_inside G (by omega) (by omega)
        · exact F.inside _ (by omega))
      (fun i i0 hi j hj => (hc.off (L - i) (by omega) (by omega)).2 j hj)
      (fun i hi j hj => by
        rw [back i hi, edgeOf_rev]
        exact F.off _ (by omega) j hj)
      (by
        rw [Nat.sub_zero, show γ.e (L - 1) = (sw X H t true b).2 + 2 from hc.stop.2, c2]
        exact sec)
    refine G.ccw1 ⟨m, l, lin, fun i => ?_⟩
    rcases lst i with ⟨-, ⟨j, hj, a1, a2⟩ | ⟨j, hj, a1, a2⟩⟩ | ⟨h, -⟩
    · rw [a1, a2, (arcval j hj).2]; norm_num
    · rw [a1, a2, back j hj, stepVal_rev, (chordval γ F hneg _ (by omega)).2]
      norm_num
    · exact absurd h (by simp)
  | false =>
    have da : departs X H t false a = false := by simpa [isUp] using ha
    have db : departs X H t false b = true := by simpa [isUp] using hb
    have kk : k = b := by simp [k, da]
    rw [kk] at hneg
    have hc := P.chord false b a (P.symm false a b hab) db
    set γ := P.path false b
    have F := chord_facts G hc lens.2
    obtain ⟨m, l, lin, lst⟩ := chord_circuit hw G false ja0 jbn mono hc.pos γ.w γ.e hc.start.1 hc.stop.1
      (fun i hi => (hc.step i hi).1) hc.simple F.inside (fun i i0 hi j hj => (hc.off i i0 hi).2 j hj)
      F.off (by rw [hc.start.2]; exact sec)
    refine G.ccw0 ⟨m, l, lin, fun i => ?_⟩
    rcases lst i with ⟨h, -⟩ | ⟨-, ⟨j, hj, a1, a2⟩ | ⟨j, hj, a1, a2⟩⟩
    · exact absurd h (by simp)
    · rw [a1, a2, stepVal_rev, (arcval j hj).1]; norm_num
    · rw [a1, a2, stepVal_rev, (chordval γ F hneg j hj).1]; norm_num

end FinalRotors

#print axioms FinalRotors.chordStep_of
