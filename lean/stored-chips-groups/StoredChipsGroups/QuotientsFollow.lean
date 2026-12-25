import StoredChipsGroups.Claims

/-!
Along the same lists the quotients of the groups follow the cyclic rule, and the remainders stay.

Both runs are described by a least vector. For the groups this is `LeastAction`. For the cyclic rule
one direction is `HeightStacks.fwd_least`; the other one, that a run which ends has reached the
least solution, is `fwd_iff_least` below. After division by `q` the two descriptions agree
(`least_iff_least`): if `c` counts the chips taken in and `N` the topplings, then `N = (h + c) / a`
and `c = w + (arrivals produced by N topplings)`.
-/

open StoredChips (Rule State Heights receive neighbour)
open HeightStacks
open scoped Classical

namespace StoredChips.Groups

/-! ### The cyclic rule: a run that ends has reached the least solution -/

section Run

variable {R : Rule} {d : ℕ} {W : Finset (Site d)}

private lemma dSeq_mono (b : W → ℕ → Fin (R.B + 1)) (hb : ∀ j n, (b j (n + 1) : ℕ) ≤ b j n + 1)
    {c c' : W → ℕ} (h : c ≤ c') : (fun l => dSeq b l (c l)) ≤ fun l => dSeq b l (c' l) := by
  intro j
  have := height_le b hb j (h j)
  have := height_le b hb j (Nat.zero_le (c j))
  simp only [dSeq]
  omega

/-- One step of the reading, if a particle waits. The step is the one in the proof of
`HeightStacks.fwd_least`. -/
private lemma fwd_conf (e : W → ℕ → Fin d × Bool) (b : W → ℕ → Fin (R.B + 1)) (δ c : W → ℕ)
    (hb : ∀ j n, (b j (n + 1) : ℕ) ≤ b j n + 1)
    (hfront : ∀ j, c j ≤ δ j + arrN e (fun l => dSeq b l (c l)) j)
    (h : ∃ j, 1 ≤ (conf e b δ c).2 j) :
    ∃ c1 : W → ℕ, (∀ j, c1 j ≤ δ j + arrN e (fun l => dSeq b l (c1 l)) j) ∧
      (∀ C : W → ℕ, (∀ j, δ j + arrN e (fun l => dSeq b l (C l)) j ≤ C j) → c ≤ C → c1 ≤ C) ∧
      ∀ n, fwd (n + 1) (conf e b δ c) (eAt e b c) (bAt b c)
        = fwd n (conf e b δ c1) (eAt e b c1) (bAt b c1) := by
  obtain ⟨i, hi0⟩ : ∃ i, i = h.choose := ⟨_, rfl⟩
  have hi : c i < δ i + arrN e (fun l => dSeq b l (c l)) i := by
    have := h.choose_spec
    rw [← hi0] at this
    simp only [conf] at this
    omega
  set c1 := Function.update c i (c i + 1) with hc1def
  have hc1i : c1 i = c i + 1 := Function.update_self ..
  have hc1j : ∀ j, j ≠ i → c1 j = c j := fun j hj => Function.update_of_ne hj ..
  have hle : c ≤ c1 := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · exact (Nat.le_succ _).trans_eq hc1i.symm
    · exact (hc1j j hj).ge
  set N := (b i (c i) : ℕ) + 1 - b i (c i + 1) with hN
  have hdi : dSeq b i (c i + 1) = dSeq b i (c i) + N := by
    have := hb i (c i)
    have := height_le b hb i (Nat.zero_le (c i))
    simp only [dSeq, hN]
    omega
  have hd1 : (fun l => dSeq b l (c1 l)) = (fun l => dSeq b l (c l)) + Pi.single i N := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.add_apply, Pi.single_eq_same, hc1i, hdi]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hj, hc1j j hj, add_zero]
  have harr : ∀ x, arrN e (fun l => dSeq b l (c1 l)) x
      = arrN e (fun l => dSeq b l (c l)) x
        + (Finset.univ.filter fun t : Fin N =>
          neighbour (i : Site d) (e i (dSeq b i (c i) + t)) = (x : Site d)).card := by
    intro x
    rw [hd1, arrN_add_single]
  have hstate : receive (conf e b δ c) i (b i (c i + 1))
      (fun m : Fin N => e i (dSeq b i (c i) + m)) = conf e b δ c1 := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · rcases eq_or_ne x i with rfl | hx
      · simp [receive, conf, hc1i]
      · simp [receive, conf, hc1j x hx, hx]
    · have := harr x
      have := hfront x
      simp only [receive, conf]
      rcases eq_or_ne x i with rfl | hx
      · rw [Function.update_self, hc1i]
        omega
      · rw [Function.update_of_ne hx, hc1j x hx]
        omega
  have he : dropAt i N (eAt e b c) = eAt e b c1 := by
    funext j m
    rcases eq_or_ne j i with rfl | hj
    · simp only [dropAt, eAt, Function.update_self, hc1i, hdi]
      exact congrArg _ (by omega)
    · simp only [dropAt, eAt, Function.update_of_ne hj, hc1j j hj]
  have hbb : dropAt i 1 (bAt b c) = bAt b c1 := by
    funext j m
    rcases eq_or_ne j i with rfl | hj
    · simp only [dropAt, bAt, Function.update_self, hc1i]
      exact congrArg _ (by omega)
    · simp only [dropAt, bAt, Function.update_of_ne hj, hc1j j hj]
  refine ⟨c1, fun j => ?_, fun C hC hc j => ?_, fun n => ?_⟩
  · have := arrN_mono e (dSeq_mono b hb hle) j
    have := hfront j
    rcases eq_or_ne j i with rfl | hj
    · omega
    · rw [hc1j j hj]
      omega
  · change c1 j ≤ C j
    rcases eq_or_ne j i with rfl | hj
    · have := arrN_mono e (dSeq_mono b hb hc) j
      have := hC j
      omega
    · rw [hc1j j hj]
      exact hc j
  · refine (fwd_succ n _ _ _ h).trans ?_
    rw [← hi0, ← hstate, ← he, ← hbb]
    rfl

/-- After `n` steps the number of particles taken in is below every solution. -/
private lemma fwd_below (e : W → ℕ → Fin d × Bool) (b : W → ℕ → Fin (R.B + 1)) (δ : W → ℕ)
    (hb : ∀ j n, (b j (n + 1) : ℕ) ≤ b j n + 1) (n : ℕ) :
    ∀ c : W → ℕ, (∀ j, c j ≤ δ j + arrN e (fun l => dSeq b l (c l)) j) →
      ∃ c' : W → ℕ, (∀ j, c' j ≤ δ j + arrN e (fun l => dSeq b l (c' l)) j) ∧
        (∀ C : W → ℕ, (∀ j, δ j + arrN e (fun l => dSeq b l (C l)) j ≤ C j) → c ≤ C → c' ≤ C) ∧
        fwd n (conf e b δ c) (eAt e b c) (bAt b c) = conf e b δ c' := by
  induction n with
  | zero => exact fun c hc => ⟨c, hc, fun _ _ h => h, rfl⟩
  | succ n ih =>
    intro c hc
    by_cases h : ∃ j, 1 ≤ (conf e b δ c).2 j
    · obtain ⟨c1, h1, h2, h3⟩ := fwd_conf e b δ c hb hc h
      obtain ⟨c', h4, h5, h6⟩ := ih c1 h1
      exact ⟨c', h4, fun C hC hcC => h5 C hC (h2 C hC hcC), (h3 n).trans h6⟩
    · exact ⟨c, hc, fun _ _ h => h, fwd_stuck _ _ _ _ h⟩

/-- The reading ends at the heights `η` with no particle waiting exactly if there is a least
solution `c` and `η` are the heights after `c`. -/
private lemma fwd_iff_least (e : W → ℕ → Fin d × Bool) (b : W → ℕ → Fin (R.B + 1)) (δ : W → ℕ)
    (hb : ∀ j n, (b j (n + 1) : ℕ) ≤ b j n + 1) (η : W → Fin (R.B + 1)) :
    (∃ k, fwd k ((fun j => b j 0, δ) : State R W) e b = (η, 0)) ↔
      ∃ c : W → ℕ, (∀ j, c j = δ j + arrN e (fun l => dSeq b l (c l)) j) ∧
        (∀ C : W → ℕ, (∀ j, δ j + arrN e (fun l => dSeq b l (C l)) j ≤ C j) → c ≤ C) ∧
        ∀ j, η j = b j (c j) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨c, h1, h2, h3⟩ := fwd_below e b δ hb k 0 fun _ => Nat.zero_le _
    have e0 : eAt e b 0 = e := by
      funext j m
      simp [eAt, dSeq]
    have b0 : bAt b 0 = b := by
      funext j m
      simp [bAt]
    have s0 : conf e b δ 0 = ((fun j => b j 0, δ) : State R W) := by
      refine Prod.ext rfl (funext fun j => ?_)
      simp [conf, dSeq, arrN]
    rw [e0, b0, s0, hk] at h3
    refine ⟨c, fun j => ?_, fun C hC => h2 C hC fun _ => Nat.zero_le _,
      fun j => congrFun (congrArg Prod.fst h3) j⟩
    have h4 := h1 j
    have h5 : 0 = δ j + arrN e (fun l => dSeq b l (c l)) j - c j :=
      congrFun (congrArg Prod.snd h3) j
    omega
  · rintro ⟨c, h1, h2, h3⟩
    obtain ⟨k, hk⟩ := fwd_least e b δ c hb h1 h2
    exact ⟨k, hk.trans (Prod.ext (funext fun j => (h3 j).symm) rfl)⟩

end Run

/-! ### Division by `q` -/

private lemma mul_add_lt_iff {q r X Y : ℕ} (hr : r < q) : q * X + r < q * Y ↔ X < Y := by
  constructor
  · intro h
    exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_right _ _).trans_lt h)
  · intro h
    have h1 : X + 1 ≤ Y := h
    have h2 := Nat.mul_le_mul_left q h1
    rw [Nat.mul_add, mul_one] at h2
    omega

private lemma mul_add_inj {q r x X Y : ℕ} (hx : x < q) (hr : r < q)
    (h : q * X + x = q * Y + r) : X = Y ∧ x = r := by
  have h1 : X = Y := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · have := (mul_add_lt_iff hr).2 hlt
      omega
    · have := (mul_add_lt_iff hx).2 hlt
      omega
  subst h1
  exact ⟨rfl, by omega⟩

/-- The two descriptions agree. `F N` are the arrivals produced by `N` topplings; the groups start
with `q (H + w) + r` chips and end with `q y + x`. -/
private lemma least_iff_least {V : Type*} {q a : ℕ} (ha : 0 < a) (F : (V → ℕ) → V → ℕ)
    (hF : ∀ N N' : V → ℕ, N ≤ N' → F N ≤ F N') (H w r y x : V → ℕ)
    (hr : ∀ i, r i < q) (hx : ∀ i, x i < q) (hy : ∀ i, y i < a) :
    (∃ N : V → ℕ,
      IsLeast {N : V → ℕ | ∀ i, q * (H i + w i) + r i + q * F N i < q * a * (N i + 1)} N ∧
        ∀ i, q * y i + x i + q * a * N i = q * (H i + w i) + r i + q * F N i) ↔
      (∀ i, x i = r i) ∧ ∃ c : V → ℕ, (∀ j, c j = w j + F (fun l => (H l + c l) / a) j) ∧
        (∀ C : V → ℕ, (∀ j, w j + F (fun l => (H l + C l) / a) j ≤ C j) → c ≤ C) ∧
        ∀ j, y j = (H j + c j) % a := by
  have hset : ∀ (N : V → ℕ) (i : V), q * (H i + w i) + r i + q * F N i < q * a * (N i + 1) ↔
      H i + (w i + F N i) < a * (N i + 1) := by
    intro N i
    have e1 : q * (H i + w i) + r i + q * F N i = q * (H i + (w i + F N i)) + r i := by ring
    rw [e1, mul_assoc, mul_add_lt_iff (hr i)]
  constructor
  · rintro ⟨N, ⟨_, hmin⟩, hN⟩
    have key : ∀ i, y i + a * N i = H i + (w i + F N i) ∧ x i = r i := by
      intro i
      refine mul_add_inj (hx i) (hr i) ?_
      calc q * (y i + a * N i) + x i = q * y i + x i + q * a * N i := by ring
        _ = q * (H i + w i) + r i + q * F N i := hN i
        _ = q * (H i + (w i + F N i)) + r i := by ring
    have hdiv : (fun l => (H l + (w l + F N l)) / a) = N := by
      funext l
      rw [← (key l).1, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (hy l), zero_add]
    refine ⟨fun i => (key i).2, fun i => w i + F N i, fun j => ?_, fun C hC j => ?_, fun j => ?_⟩
    · exact congrArg (fun z => w j + F z j) hdiv.symm
    · obtain ⟨N', hN'⟩ : ∃ N' : V → ℕ, N' = fun l => (H l + C l) / a := ⟨_, rfl⟩
      rw [← hN'] at hC
      have h0 : ∀ i, q * (H i + w i) + r i + q * F N' i < q * a * (N' i + 1) := by
        intro i
        refine (hset N' i).2 ((Nat.add_le_add_left (hC i) _).trans_lt ?_)
        rw [congrFun hN' i]
        exact Nat.lt_mul_div_succ _ ha
      have h1 : N ≤ N' := hmin h0
      exact (Nat.add_le_add_left (hF _ _ h1 j) _).trans (hC j)
    · change y j = (H j + (w j + F N j)) % a
      rw [← (key j).1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hy j)]
  · rintro ⟨hxr, c, hc, hmin, hyc⟩
    obtain ⟨N, hN⟩ : ∃ N : V → ℕ, N = fun l => (H l + c l) / a := ⟨_, rfl⟩
    have hNl : ∀ l, N l = (H l + c l) / a := fun l => congrFun hN l
    have hcN : ∀ j, w j + F N j = c j := by
      intro j
      rw [hN]
      exact (hc j).symm
    refine ⟨N, ⟨fun i => (hset N i).2 ?_, fun N' hN' => ?_⟩, fun i => ?_⟩
    · rw [hcN i, hNl i]
      exact Nat.lt_mul_div_succ _ ha
    · have h0 : ∀ i, q * (H i + w i) + r i + q * F N' i < q * a * (N' i + 1) := hN'
      have h1 : (fun l => (H l + (w l + F N' l)) / a) ≤ N' := fun l =>
        Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ((hset N' l).1 (h0 l)))
      have h2 : c ≤ fun l => w l + F N' l :=
        hmin _ fun j => Nat.add_le_add_left (hF _ _ h1 j) _
      intro l
      rw [hNl l]
      exact (Nat.div_le_div_right (Nat.add_le_add_left (h2 l) _)).trans (h1 l)
    · have h1 : y i + a * N i = H i + (w i + F N i) := by
        rw [hcN i, hNl i, hyc i]
        exact Nat.mod_add_div _ _
      calc q * y i + x i + q * a * N i = q * (y i + a * N i) + x i := by ring
        _ = q * (H i + (w i + F N i)) + r i := by rw [h1, hxr i]
        _ = q * (H i + w i) + r i + q * F N i := by ring

/-! ### The lists of the cyclic rule -/

private lemma cycSeq_val {d a : ℕ} {V : Finset (Site d)} (ha : 1 ≤ a)
    (h : V → Fin (a - 1 + 1)) (i : V) (n : ℕ) : (cycSeq h i n : ℕ) = ((h i : ℕ) + n) % a := by
  unfold cycSeq
  rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
  exact congrArg (fun z => ((h i : ℕ) + n) % z) (Nat.sub_add_cancel ha)

/-- `QuotientsFollow` for any list `b` of heights whose values are those of the cyclic rule. -/
private lemma bridge (hG : LeastAction) {q a : ℕ} (ha : 2 ≤ a) {d : ℕ} (hq : 1 ≤ q)
    {V : Finset (Site d)} (e : V → ℕ → Fin d × Bool) (s : State (cyc a ha) V) (r : V → Fin q)
    (η : Heights (cyc a ha) V) (ξ : V → Fin q) (b : V → ℕ → Fin ((cyc a ha).B + 1))
    (hbv : ∀ j n, (b j n : ℕ) = ((s.1 j : ℕ) + n) % a) :
    (∃ t, gfwd q a t (fun i => q * ((s.1 i : ℕ) + s.2 i) + (r i : ℕ)) e = val (join ha η ξ)) ↔
      ξ = r ∧ ∃ t, fwd t s e b = (η, 0) := by
  have ha0 : 0 < a := by omega
  have hlt : ∀ k : Fin ((cyc a ha).B + 1), (k : ℕ) < a := fun k =>
    lt_of_lt_of_eq k.isLt (Nat.sub_add_cancel ha0)
  have hv0 : ∀ j, (b j 0 : ℕ) = s.1 j := fun j =>
    (hbv j 0).trans (Nat.mod_eq_of_lt (hlt (s.1 j)))
  have hs : ((fun j => b j 0, s.2) : State (cyc a ha) V) = s :=
    Prod.ext (funext fun j => Fin.ext (hv0 j)) rfl
  have hb : ∀ j n, (b j (n + 1) : ℕ) ≤ b j n + 1 := by
    intro j n
    rw [hbv, hbv, ← add_assoc, Nat.add_mod]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_left (Nat.mod_le _ _) _)
  have hd : ∀ c : V → ℕ, (fun l => dSeq b l (c l)) = fun l => a * (((s.1 l : ℕ) + c l) / a) := by
    intro c
    funext l
    have h1 := Nat.div_add_mod ((s.1 l : ℕ) + c l) a
    unfold dSeq
    rw [hv0, hbv]
    omega
  have h1 := hG q a d hq ha0 V e (fun i => q * ((s.1 i : ℕ) + s.2 i) + (r i : ℕ))
    (val (join ha η ξ)) fun i => (join ha η ξ i).isLt
  have h2 := least_iff_least (q := q) ha0 (fun N => arrN e fun j => a * N j)
    (fun N N' h => arrN_mono e fun j => Nat.mul_le_mul_left a (h j))
    (fun i => (s.1 i : ℕ)) s.2 (fun i => (r i : ℕ)) (fun i => (η i : ℕ)) (fun i => (ξ i : ℕ))
    (fun i => (r i).isLt) (fun i => (ξ i).isLt) fun i => hlt (η i)
  have h3 := fwd_iff_least e b s.2 hb η
  rw [hs] at h3
  refine h1.trans (h2.trans (and_congr ⟨fun h => funext fun i => Fin.ext (h i), fun h i => ?_⟩
    (Iff.trans (exists_congr fun c => and_congr ?_ (and_congr ?_ ?_)) h3.symm)))
  · rw [h]
  · exact forall_congr' fun j =>
      Iff.of_eq (congrArg (fun z => c j = s.2 j + arrN e z j) (hd c).symm)
  · exact forall_congr' fun C => imp_congr (forall_congr' fun j =>
      Iff.of_eq (congrArg (fun z => s.2 j + arrN e z j ≤ C j) (hd C).symm)) Iff.rfl
  · exact forall_congr' fun j => ⟨fun h => Fin.ext (h.trans (hbv j (c j)).symm),
      fun h => (congrArg Fin.val h).trans (hbv j (c j))⟩

theorem quotientsFollow : LeastAction → QuotientsFollow := fun hG _ _ ha _ hq _ e s r η ξ =>
  bridge hG ha hq e s r η ξ (cycSeq s.1) fun j n => cycSeq_val (by omega) s.1 j n

end StoredChips.Groups
