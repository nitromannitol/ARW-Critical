/-
The disk lemma, for `pair_side` and `pair_noncross`: a simple path from one interior site of the arc to a
later one, off the arc in between, and the piece of the arc between its ends form a simple circuit inside the
disk.  Its winding number is zero on the faces of the boundary of the disk, hence at the two ends of the arc and
at every arc site outside the piece.  It changes only across the edges of the circuit.
-/
import FinalRotors.J2b

namespace FinalRotors.J2Side

open FinalRotors AlignedRotor AlignedRotor.Circuit

/-! ### Directions -/

private lemma next_to : ∀ o r f : Fin 4, o ≠ r → f ≠ o → f ≠ r →
    ((f - o).val < (r - o).val ↔ (f - 1 - o).val < (r - o).val) := by
  decide

private lemma turned : ∀ o r q : Fin 4, o ≠ r → ((q - r).val < (o - r).val ↔ ¬ (q - o).val < (r - o).val) := by
  decide

private lemma step_inj : ∀ a b : Fin 4, step a = step b → a = b := by decide

/-! ### Faces next to an edge -/

private lemma exists_dir (e : Z2 × Fin 2) (u : Z2) (hu : u = e.1 ∨ u = e.1 + unitStep e.2) :
    ∃ f : Fin 4, e = edgeOf u f := by
  obtain ⟨y, i⟩ := e
  have hi : i = 0 ∨ i = 1 := by omega
  have s0 : step 0 = unitStep 0 := by decide
  have s1 : step 1 = unitStep 1 := by decide
  have a0 : edgeOf y 0 = (y, 0) := rfl
  have a1 : edgeOf y 1 = (y, 1) := rfl
  rcases hu with rfl | rfl <;> rcases hi with rfl | rfl
  · exact ⟨0, a0.symm⟩
  · exact ⟨1, a1.symm⟩
  · refine ⟨0 + 2, ?_⟩
    show (y, (0 : Fin 2)) = edgeOf (y + unitStep 0) (0 + 2)
    rw [← s0, edgeOf_rev, a0]
  · refine ⟨1 + 2, ?_⟩
    show (y, (1 : Fin 2)) = edgeOf (y + unitStep 1) (1 + 2)
    rw [← s1, edgeOf_rev, a1]

/-! ### The circuit made of a path and the arc between its ends -/

/-- A simple path from one interior site of the arc to a later one, off the arc in between. -/
structure Cross (X : DiskData) (π : Walk) (j1 j2 : ℕ) : Prop where
  hj1 : 0 < j1
  hj12 : j1 < j2
  hj2 : j2 < X.n
  pos : 0 < π.len
  start : π.w 0 = X.c j1
  stop : π.w π.len = X.c j2
  step : ∀ i < π.len, π.w (i + 1) = π.w i + AlignedRotor.step (π.e i)
  simple : Set.InjOn π.w (Set.Iic π.len)
  off : ∀ i, 0 < i → i < π.len → π.w i ∈ X.inside ∧ ∀ j ≤ X.n, π.w i ≠ X.c j
  first : π.e 0 ≠ X.d j1

/-- The winding numbers of the circuit, `W u q` on the face in quadrant `q` of `u`; `L` and `R` are its values
on the two sides. -/
structure Faces (X : DiskData) (π : Walk) (j1 j2 : ℕ) (W : Z2 → Fin 4 → ℤ) (L R : ℤ) : Prop where
  sides : (L = 1 ∧ R = 0) ∨ (L = 0 ∧ R = 1)
  turn : ∀ u f, W (u + AlignedRotor.step f) (f + 1) = W u f
  back : ∀ u f, W (u + AlignedRotor.step f) (f + 2) = W u (f - 1)
  edge : ∀ u f, (∀ i < π.len, edgeOf u f ≠ edgeOf (π.w i) (π.e i)) → ¬ OnArc X u f → W u f = W u (f - 1)
  outer : ∀ m ≤ X.n, m < j1 ∨ j2 < m → ∀ q, W (X.c m) q = 0
  start : ∀ q, W (X.c j1) q = if (q - π.e 0).val < (X.d j1 - π.e 0).val then L else R
  stop : ∀ q, W (X.c j2) q = if (q - (X.d (j2 - 1) + 2)).val
    < (π.e (π.len - 1) + 2 - (X.d (j2 - 1) + 2)).val then L else R
  mid : ∀ m, j1 < m → m < j2 → ∀ q, W (X.c m) q = if (q - (X.d (m - 1) + 2)).val
    < (X.d m - (X.d (m - 1) + 2)).val then L else R

lemma faces (h_cr : disk_crossed) (h_bd : disk_boundary) {X : DiskData} (hX : X.Good) {π : Walk}
    {j1 j2 : ℕ} (h : Cross X π j1 j2) : ∃ W L R, Faces X π j1 j2 W L R := by
  have hj1 := h.hj1
  have hj12 := h.hj12
  have hj2 := h.hj2
  have hpos := h.pos
  obtain ⟨N, hNdef⟩ : ∃ N, N = π.len + (j2 - j1) := ⟨_, rfl⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Z2, V = fun i => if i < π.len then π.w i else X.c (j2 - (i - π.len)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Fin 4, D = fun i =>
      if i < π.len then π.e i else X.d (j2 - (i - π.len) - 1) + 2 := ⟨_, rfl⟩
  have Vp : ∀ i < π.len, V i = π.w i := fun i hi => by rw [hV]; exact if_pos hi
  have Va : ∀ i, π.len ≤ i → V i = X.c (j2 - (i - π.len)) := fun i hi => by
    rw [hV]; exact if_neg (by omega)
  have Dp : ∀ i < π.len, D i = π.e i := fun i hi => by rw [hD]; exact if_pos hi
  have Da : ∀ i, π.len ≤ i → D i = X.d (j2 - (i - π.len) - 1) + 2 := fun i hi => by
    rw [hD]; exact if_neg (by omega)
  have arcStep : ∀ m < X.n, X.c (m + 1) + AlignedRotor.step (X.d m + 2) = X.c m := fun m hm => by
    rw [hX.next m hm, step_step_add_two]
  -- the closed walk
  have Vnext : ∀ i < N, V ((i + 1) % N) = V i + AlignedRotor.step (D i) := by
    intro i hi
    by_cases hip : i < π.len
    · rw [Nat.mod_eq_of_lt (by omega : i + 1 < N), Vp i hip, Dp i hip, ← h.step i hip]
      by_cases hip' : i + 1 < π.len
      · exact Vp _ hip'
      · have e : i + 1 = π.len := by omega
        rw [e, Va _ le_rfl, Nat.sub_self, Nat.sub_zero, h.stop]
    · have hm : j2 - (i - π.len) - 1 < X.n := by omega
      have e1 : j2 - (i - π.len) - 1 + 1 = j2 - (i - π.len) := by omega
      have key : V ((i + 1) % N) = X.c (j2 - (i - π.len) - 1) := by
        by_cases hN : i + 1 < N
        · rw [Nat.mod_eq_of_lt hN, Va _ (by omega)]
          congr 1; omega
        · have e : i + 1 = N := by omega
          rw [e, Nat.mod_self, Vp 0 hpos, h.start]
          congr 1; omega
      have a := arcStep _ hm
      rw [e1] at a
      rw [key, Va i (by omega), Da i (by omega), a]
  have Vinj : ∀ i < N, ∀ i' < N, V i = V i' → i = i' := by
    have mixed : ∀ i < π.len, ∀ i', π.len ≤ i' → i' < N → V i ≠ V i' := by
      intro i hi i' hi' hi'N he
      rw [Vp i hi, Va i' hi'] at he
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [h.start] at he
        have := hX.inj (Set.mem_Iic.2 (by omega : j1 ≤ X.n))
          (Set.mem_Iic.2 (by omega : j2 - (i' - π.len) ≤ X.n)) he
        omega
      · exact (h.off i h0 hi).2 _ (by omega) he
    intro i hi i' hi' he
    by_cases a : i < π.len <;> by_cases b : i' < π.len
    · rw [Vp i a, Vp i' b] at he
      exact h.simple (Set.mem_Iic.2 a.le) (Set.mem_Iic.2 b.le) he
    · exact absurd he (mixed i a i' (by omega) hi')
    · exact absurd he.symm (mixed i' b i (by omega) hi)
    · rw [Va i (by omega), Va i' (by omega)] at he
      have := hX.inj (Set.mem_Iic.2 (by omega : j2 - (i - π.len) ≤ X.n))
        (Set.mem_Iic.2 (by omega : j2 - (i' - π.len) ≤ X.n)) he
      omega
  have Vin : ∀ i < N, V i ∈ X.inside := by
    intro i hi
    by_cases a : i < π.len
    · rw [Vp i a]
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [h.start]; exact hX.ends.2.2 j1 hj1 (by omega)
      · exact (h.off i h0 a).1
    · rw [Va i (by omega)]
      exact hX.ends.2.2 _ (by omega) (by omega)
  have h3 : 3 ≤ N := by
    by_contra hc
    have a : π.len = 1 := by omega
    have b : j2 = j1 + 1 := by omega
    have s1 := h.step 0 hpos
    have s2 := hX.next j1 (by omega)
    have e1 : π.w (0 + 1) = X.c (j1 + 1) := by
      rw [show 0 + 1 = π.len by omega, h.stop, b]
    rw [e1, h.start, s2] at s1
    exact h.first (step_inj _ _ (add_left_cancel s1)).symm
  obtain ⟨v, hv⟩ : ∃ v : ZMod N → Z2, v = fun k => V k.val := ⟨_, rfl⟩
  obtain ⟨dd, hdd⟩ : ∃ dd : ZMod N → Fin 4, dd = fun k => D k.val := ⟨_, rfl⟩
  have vinj : Function.Injective v := fun a b hab => by
    rw [hv] at hab
    exact ZMod.val_injective N (Vinj _ a.val_lt _ b.val_lt hab)
  have vnext : ∀ k, v (k + 1) = v k + AlignedRotor.step (dd k) := fun k => by
    have e : (k + 1).val = (k.val + 1) % N := by
      have : Fact (1 < N) := ⟨by omega⟩
      rw [ZMod.val_add, ZMod.val_one]
    rw [hv, hdd]
    show V (k + 1).val = V k.val + _
    rw [e]
    exact Vnext _ k.val_lt
  obtain ⟨l, hl⟩ := loop_of_cycle h3 v dd vinj vnext
  -- the values round a vertex
  have vprev : ∀ k, v (k - 1) + AlignedRotor.step (dd (k - 1)) = v k := fun k => by
    rw [← vnext, sub_add_cancel]
  have round : (∀ i, ∃ j, l.x i = v j) ∧ ∃ L R : ℤ, ((L = 1 ∧ R = 0) ∨ (L = 0 ∧ R = 1)) ∧
      ∀ k, dd k ≠ dd (k - 1) + 2 ∧
        ∀ q, l.wind (Loop.face (v k) q) = if (q - dd k).val < (dd (k - 1) + 2 - dd k).val then L else R := by
    rcases hl with hl | hl
    · choose f hfx hfd using hl
      have finj : Function.Injective f := fun a b hab => l.inj (by rw [hfx, hfx, hab])
      have fsurj := Finite.surjective_of_injective finj
      refine ⟨fun i => ⟨f i, hfx i⟩, 1, 0, Or.inl ⟨rfl, rfl⟩, fun k => ?_⟩
      obtain ⟨i, hi⟩ := fsurj k
      have hx : l.x i = v k := by rw [hfx, hi]
      have ho : l.d i = dd k := by rw [hfd, hi]
      have hprev : f (i - 1) = k - 1 := by
        have a := l.prev i
        rw [hx, hfx (i - 1), hfd (i - 1), ← vnext] at a
        exact eq_sub_of_add_eq (vinj a).symm
      have hr : l.rin i = dd (k - 1) + 2 := by rw [Loop.rin, hfd, hprev]
      refine ⟨?_, fun q => ?_⟩
      · rw [← ho, ← hr]; exact l.out_ne_rin i
      · rw [← hx, l.wind_face i q, l.wind_right, zero_add, ho, hr]
    · choose f hfx hfd using hl
      have hx' : ∀ i, l.x i = v (f i + 1) := fun i => by rw [hfx, vnext]
      have finj : Function.Injective (fun i => f i + 1) := fun a b hab =>
        l.inj (by rw [hx', hx']; exact congrArg v hab)
      have fsurj := Finite.surjective_of_injective finj
      refine ⟨fun i => ⟨_, hx' i⟩, 0, 1, Or.inr ⟨rfl, rfl⟩, fun k => ?_⟩
      obtain ⟨i, hi⟩ := fsurj k
      have hi' : f i = k - 1 := eq_sub_of_add_eq hi
      have hx : l.x i = v k := by rw [hx', show f i + 1 = k from hi]
      have ho : l.d i = dd (k - 1) + 2 := by rw [hfd, hi']
      have hprev : f (i - 1) = k := by
        have a := l.prev i
        rw [hx, hfx (i - 1), hfd (i - 1), step_step_add_two] at a
        exact (vinj a).symm
      have hr : l.rin i = dd k := by rw [Loop.rin, hfd, hprev, fin4_add_two_two]
      have hne : dd k ≠ dd (k - 1) + 2 := by rw [← ho, ← hr]; exact (l.out_ne_rin i).symm
      refine ⟨hne, fun q => ?_⟩
      rw [← hx, l.wind_face i q, l.wind_right, zero_add, ho, hr]
      have t := turned (dd k) (dd (k - 1) + 2) q hne
      by_cases c : (q - dd k).val < (dd (k - 1) + 2 - dd k).val
      · rw [if_pos c, if_neg (fun c' => t.1 c' c)]
      · rw [if_neg c, if_pos (t.2 c)]
  obtain ⟨lx, L, R, hLR, hround⟩ := round
  -- sites off the circuit
  have off : ∀ u, (∀ k, v k ≠ u) → ∀ q, l.wind (Loop.face u q) = l.wind u := by
    intro u hu q
    refine l.wind_off u (fun i e => ?_) q
    obtain ⟨j, hj⟩ := lx i
    exact hu j (hj.symm.trans e)
  have offIn : ∀ u, u ∉ X.inside → ∀ q, l.wind (Loop.face u q) = l.wind u := by
    intro u hu q
    refine off u (fun k e => hu ?_) q
    rw [← e, hv]
    exact Vin _ k.val_lt
  -- the boundary of the disk
  have bdStep : ∀ κ : ZMod X.m, l.wind (X.Γ.x κ) = l.wind (X.Γ.x (κ + 1)) := by
    intro κ
    have hc : crossedBy (X.Γ.x κ) (X.Γ.d κ) ∈ X.crossed :=
      Finset.mem_image.2 ⟨κ, Finset.mem_univ _, rfl⟩
    rw [h_cr X] at hc
    obtain ⟨u, hu, hue⟩ : ∃ u, u ∉ X.inside ∧ (u = (crossedBy (X.Γ.x κ) (X.Γ.d κ)).1 ∨
        u = (crossedBy (X.Γ.x κ) (X.Γ.d κ)).1 + unitStep (crossedBy (X.Γ.x κ) (X.Γ.d κ)).2) := by
      by_cases a : (crossedBy (X.Γ.x κ) (X.Γ.d κ)).1 ∈ X.inside
      · exact ⟨_, fun b => hc (iff_of_true a b), Or.inr rfl⟩
      · exact ⟨_, a, Or.inl rfl⟩
    obtain ⟨f, hf⟩ := exists_dir _ u hue
    have same : l.wind (leftFace (crossedBy (X.Γ.x κ) (X.Γ.d κ)))
        = l.wind (rightFace (crossedBy (X.Γ.x κ) (X.Γ.d κ))) := by
      rw [hf]
      rcases faces_edgeOf u f with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, offIn u hu, offIn u hu]
    rcases (h_bd X κ).2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b] at same; exact same
    · rw [a, b] at same; exact same.symm
  have bd0 : l.wind (X.Γ.x 0) = 0 := by
    obtain ⟨a0, -, ha0⟩ := Finset.exists_min_image Finset.univ (fun k => X.Γ.x k 0) Finset.univ_nonempty
    obtain ⟨b0, -, hb0⟩ := Finset.exists_max_image Finset.univ (fun k => X.Γ.x k 0) Finset.univ_nonempty
    obtain ⟨b1, -, hb1⟩ := Finset.exists_max_image Finset.univ (fun k => X.Γ.x k 1) Finset.univ_nonempty
    have high : ∀ u ∈ X.inside, X.Γ.x 0 1 + 1 ≤ u 1 := by
      intro u hu
      have box : u - unitStep 0 - unitStep 1 ∈ Set.Icc ![X.Γ.x a0 0, X.Γ.x 0 1] ![X.Γ.x b0 0, X.Γ.x b1 1] := by
        refine X.Γ.wind_box (fun k => ⟨?_, ?_⟩) (by rw [show X.Γ.wind _ = 1 from hu]; decide)
        · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
          · exact ha0 k (Finset.mem_univ _)
          · exact X.Γ.low k
        · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
          · exact hb0 k (Finset.mem_univ _)
          · exact hb1 k (Finset.mem_univ _)
      have a := box.1 1
      have e : (u - unitStep 0 - unitStep 1) 1 = u 1 - 1 := by simp [unitStep]
      rw [e] at a
      simp at a
      omega
    by_contra hne
    obtain ⟨c0, -, hc0⟩ := Finset.exists_min_image Finset.univ (fun k => l.x k 0) Finset.univ_nonempty
    obtain ⟨d0, -, hd0⟩ := Finset.exists_max_image Finset.univ (fun k => l.x k 0) Finset.univ_nonempty
    obtain ⟨d1, -, hd1⟩ := Finset.exists_max_image Finset.univ (fun k => l.x k 1) Finset.univ_nonempty
    have low : ∀ k, X.Γ.x 0 1 + 1 ≤ l.x k 1 := fun k => by
      obtain ⟨j, hj⟩ := lx k
      refine high _ ?_
      rw [hj, hv]
      exact Vin _ j.val_lt
    have box : X.Γ.x 0 ∈ Set.Icc ![l.x c0 0, X.Γ.x 0 1 + 1] ![l.x d0 0, l.x d1 1] := by
      refine l.wind_box (fun k => ⟨?_, ?_⟩) hne
      · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · exact hc0 k (Finset.mem_univ _)
        · exact low k
      · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · exact hd0 k (Finset.mem_univ _)
        · exact hd1 k (Finset.mem_univ _)
    have a := box.1 1
    simp at a
  have bdAll : ∀ κ : ZMod X.m, l.wind (X.Γ.x κ) = 0 := by
    have nat : ∀ n : ℕ, l.wind (X.Γ.x (n : ZMod X.m)) = 0 := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero]; exact bd0
      | succ n ih => rw [Nat.cast_succ, ← bdStep]; exact ih
    intro κ
    rw [← ZMod.natCast_zmod_val κ]
    exact nat _
  have atEnd : ∀ u f, u ∉ X.inside → edgeOf u f ∈ X.crossed → l.wind u = 0 := by
    intro u f hu hc
    obtain ⟨κ, -, hκ⟩ := Finset.mem_image.1 hc
    have q : ∃ q, X.Γ.x κ = Loop.face u q := by
      rcases (h_bd X κ).2 with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [hκ] at a <;>
        rcases faces_edgeOf u f with ⟨b, c⟩ | ⟨b, c⟩
      · exact ⟨_, a.symm.trans b⟩
      · exact ⟨_, a.symm.trans b⟩
      · exact ⟨_, a.symm.trans c⟩
      · exact ⟨_, a.symm.trans c⟩
    obtain ⟨q, hq⟩ := q
    rw [← offIn u hu q, ← hq]
    exact bdAll κ
  -- the arc outside the piece
  have notOn : ∀ m ≤ X.n, m < j1 ∨ j2 < m → ∀ k, v k ≠ X.c m := by
    intro m hm hmj k e
    rw [hv] at e
    change V k.val = X.c m at e
    have hk := k.val_lt
    by_cases a : k.val < π.len
    · rw [Vp _ a] at e
      rcases Nat.eq_zero_or_pos k.val with h0 | h0
      · rw [h0, h.start] at e
        have := hX.inj (Set.mem_Iic.2 (by omega : j1 ≤ X.n)) (Set.mem_Iic.2 hm) e
        omega
      · exact (h.off _ h0 a).2 m hm e
    · rw [Va _ (by omega)] at e
      have := hX.inj (Set.mem_Iic.2 (by omega : j2 - (k.val - π.len) ≤ X.n)) (Set.mem_Iic.2 hm) e
      omega
  have along : ∀ m < X.n, (∀ k, v k ≠ X.c m) → (∀ k, v k ≠ X.c (m + 1)) → l.wind (X.c m) = l.wind (X.c (m + 1)) := by
    intro m hm a b
    have e : Loop.face (X.c (m + 1)) (X.d m + 1) = Loop.face (X.c m) (X.d m) := by
      rw [hX.next m hm, Loop.face_step]
    rw [← off _ a (X.d m), ← off _ b (X.d m + 1), e]
  have zero0 : l.wind (X.c 0) = 0 := atEnd _ (X.d 0) hX.ends.1 hX.cut.1
  have zeron : l.wind (X.c X.n) = 0 := by
    have e : X.c (X.n - 1) = X.c X.n + AlignedRotor.step (X.d (X.n - 1) + 2) := by
      have := arcStep (X.n - 1) (by omega)
      rw [show X.n - 1 + 1 = X.n by omega] at this
      exact this.symm
    refine atEnd _ (X.d (X.n - 1) + 2) hX.ends.2.1 ?_
    have c := hX.cut.2
    have r := edgeOf_rev (X.c X.n) (X.d (X.n - 1) + 2)
    rw [fin4_add_two_two] at r
    rwa [e, r] at c
  have before : ∀ m, m < j1 → l.wind (X.c m) = 0 := by
    intro m
    induction m with
    | zero => exact fun _ => zero0
    | succ m ih =>
      intro hm
      rw [← along m (by omega) (notOn m (by omega) (Or.inl (by omega))) (notOn _ (by omega) (Or.inl hm))]
      exact ih (by omega)
  have after : ∀ t m, m + t = X.n → j2 < m → l.wind (X.c m) = 0 := by
    intro t
    induction t with
    | zero =>
      intro m hm _
      rw [show m = X.n by omega]
      exact zeron
    | succ t ih =>
      intro m hm hj
      rw [along m (by omega) (notOn m (by omega) (Or.inr hj)) (notOn _ (by omega) (Or.inr (by omega)))]
      exact ih _ (by omega) (by omega)
  have outer : ∀ m ≤ X.n, m < j1 ∨ j2 < m → ∀ q, l.wind (Loop.face (X.c m) q) = 0 := by
    intro m hm hmj q
    rw [off _ (notOn m hm hmj)]
    rcases hmj with a | a
    · exact before m a
    · exact after (X.n - m) m (by omega) a
  -- the edges of the circuit
  have used : ∀ k : ZMod N, ∀ u f, edgeOf u f = edgeOf (v k) (dd k) →
      (∃ i < π.len, edgeOf u f = edgeOf (π.w i) (π.e i)) ∨ OnArc X u f := by
    intro k u f e
    have hk := k.val_lt
    rw [hv, hdd] at e
    change edgeOf u f = edgeOf (V k.val) (D k.val) at e
    by_cases a : k.val < π.len
    · rw [Vp _ a, Dp _ a] at e
      exact Or.inl ⟨_, a, e⟩
    · rw [Va _ (by omega), Da _ (by omega)] at e
      have hm : j2 - (k.val - π.len) - 1 < X.n := by omega
      have b := arcStep _ hm
      rw [show j2 - (k.val - π.len) - 1 + 1 = j2 - (k.val - π.len) by omega] at b
      refine Or.inr ⟨_, hm, ?_⟩
      rw [e, ← b, show X.c (j2 - (k.val - π.len)) = X.c (j2 - (k.val - π.len)) from rfl]
      rw [← edgeOf_rev (X.c (j2 - (k.val - π.len))) (X.d (j2 - (k.val - π.len) - 1) + 2), fin4_add_two_two]
  have edge : ∀ u f, (∀ i < π.len, edgeOf u f ≠ edgeOf (π.w i) (π.e i)) → ¬ OnArc X u f →
      l.wind (Loop.face u f) = l.wind (Loop.face u (f - 1)) := by
    intro u f hπ harc
    by_cases hu : ∃ k, v k = u
    · obtain ⟨k, rfl⟩ := hu
      have no : ∀ k', edgeOf (v k) f ≠ edgeOf (v k') (dd k') := fun k' e => by
        rcases used k' _ _ e with ⟨i, hi, c⟩ | c
        · exact hπ i hi c
        · exact harc c
      have fo : f ≠ dd k := fun c => no k (by rw [c])
      have fr : f ≠ dd (k - 1) + 2 := fun c => no (k - 1) (by rw [c, ← vprev k, edgeOf_rev])
      obtain ⟨hne, hq⟩ := hround k
      rw [hq, hq]
      exact if_congr (next_to _ _ f hne fo fr) rfl rfl
    · have hu' : ∀ k, v k ≠ u := fun k e => hu ⟨k, e⟩
      rw [off u hu', off u hu']
  -- the three kinds of site of the piece
  have at_ : ∀ n < N, ((n : ZMod N)).val = n := fun n hn => ZMod.val_natCast_of_lt hn
  have vat : ∀ n < N, v (n : ZMod N) = V n := fun n hn => by rw [hv]; show V _ = _; rw [at_ n hn]
  have dat : ∀ n < N, dd (n : ZMod N) = D n := fun n hn => by rw [hdd]; show D _ = _; rw [at_ n hn]
  have pred : ∀ n : ℕ, 0 < n → ((n : ZMod N)) - 1 = ((n - 1 : ℕ) : ZMod N) := fun n hn => by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have pred0 : ((0 : ℕ) : ZMod N) - 1 = ((N - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), ZMod.natCast_self, Nat.cast_zero, Nat.cast_one]
  refine ⟨fun u q => l.wind (Loop.face u q), L, R, hLR, ?_, ?_, edge, outer, ?_, ?_, ?_⟩
  · intro u f
    show l.wind (Loop.face (u + AlignedRotor.step f) (f + 1)) = _
    rw [Loop.face_step]
  · intro u f
    show l.wind (Loop.face (u + AlignedRotor.step f) (f + 2)) = _
    rw [face_rev]
  · intro q
    have h0 : (0 : ℕ) < N := by omega
    have hk := (hround ((0 : ℕ) : ZMod N)).2 q
    rw [pred0, vat 0 h0, dat 0 h0, dat (N - 1) (by omega), Vp 0 hpos, Dp 0 hpos, h.start,
      Da (N - 1) (by omega), show j2 - (N - 1 - π.len) - 1 = j1 by omega, fin4_add_two_two] at hk
    exact hk
  · intro q
    have hlN : π.len < N := by omega
    have hk := (hround ((π.len : ℕ) : ZMod N)).2 q
    rw [pred _ hpos, vat _ hlN, dat _ hlN, dat (π.len - 1) (by omega), Va _ le_rfl, Da _ le_rfl,
      Dp (π.len - 1) (by omega), Nat.sub_self, Nat.sub_zero] at hk
    exact hk
  · intro m hm1 hm2 q
    obtain ⟨n, hn⟩ : ∃ n, n = π.len + (j2 - m) := ⟨_, rfl⟩
    have hnN : n < N := by omega
    have hk := (hround ((n : ℕ) : ZMod N)).2 q
    rw [pred n (by omega), vat n hnN, dat n hnN, dat (n - 1) (by omega), Va n (by omega), Da n (by omega),
      Da (n - 1) (by omega), show j2 - (n - π.len) = m by omega,
      show j2 - (n - 1 - π.len) - 1 = m by omega, fin4_add_two_two] at hk
    exact hk

end FinalRotors.J2Side
