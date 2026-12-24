/-
One box trial: the number of jumps which a vertex emits, and the processed sites stay in the box.

Text: line 167.
-/
import LongRange.Seed.BoxStablePiece
import LongRange.SplitBase

open ArwMonotonicity

namespace ArwLongrange.StageB.BoxLegal

variable {d : ℕ}

/-- The bits of the trial: the sleeper at the entrance is deleted. -/
def trialBit (M : ℕ) (i e : Site d) (a : Site d → Bool) (x : Site d) : Bool :=
  if x = (M : ℤ) • i + e then false else a x

/-- The jumps which the processed vertices have used. -/
noncomputable def used (M : ℕ) (i e : Site d) (a : Site d → Bool) (ins : Site d → ℕ → Step d)
    (done : List (Visit d)) : Finset (Site d × ℕ) :=
  (done.map Visit.pos).toFinset.biUnion fun x =>
    (Finset.range (gapCount (gapBit (ins x)) (trialBit M i e a x)
      ((done.map Visit.pos).count x))).image (Prod.mk x)

/-- The start of the trial of box `i` entered at offset `e`. -/
def start (M : ℕ) (i e : Site d) : Exploration d × List (Site d × Site d) :=
  (([], [([], (M : ℤ) • i + e)]), [])

/-- The entrance of box `i` receives the seed or a jump of `U`. -/
def Delivered (M : ℕ) (ins : Site d → ℕ → Step d) (U : Finset (Site d × ℕ)) (i e : Site d) : Prop :=
  1 ≤ (if (M : ℤ) • i + e = 0 then 1 else 0)
    + (U.filter fun p => dest ins p = (M : ℤ) • i + e).card

lemma gapCount_step (b : ℕ → Bool) (a : Bool) (n : ℕ) :
    gapCount b a (n + 1) = gapCount b a n
      + (1 + (if n = 0 then a else b (n - 1 + a.toNat)).toNat - (b (n + a.toNat)).toNat) := by
  unfold gapCount
  have h1 := Bool.toNat_le (b (n + a.toNat))
  by_cases hn : n = 0
  · subst hn
    simp only [zero_add, Nat.one_ne_zero, ite_false, ite_true]
    rw [show 1 + a.toNat - 1 = a.toNat by omega]
  rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right hn, ite_eq_right hn,
    show n + 1 + a.toNat - 1 = n + a.toNat by omega,
    show n - 1 + a.toNat = n + a.toNat - 1 by omega]
  have h2 := Bool.toNat_le (b (n + a.toNat - 1))
  omega

lemma boxIndex_add {M : ℕ} (hM : Odd M) (i o : Site d) (ho : ∀ q, 2 * |o q| < (M : ℤ)) :
    boxIndex M ((M : ℤ) • i + o) = i := by
  funext q
  obtain ⟨h, hh⟩ := hM
  have hq := ho q
  have h2 : ((M / 2 : ℕ) : ℤ) = h := by
    rw [show M / 2 = h by omega]
  have hM' : (M : ℤ) = 2 * h + 1 := by exact_mod_cast hh
  have h0 : (M : ℤ) ≠ 0 := by omega
  have habs := abs_lt.1 (show |o q| < (h : ℤ) + 1 by omega)
  simp only [boxIndex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2]
  rw [add_assoc, add_comm, Int.add_mul_ediv_left _ _ h0,
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

lemma central_abs {M : ℕ} {e : Site d} (he : e ∈ central d M) (q : Fin d) : 8 * |e q| ≤ (M : ℤ) := by
  have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 he q)
  have h8 : ((M / 8 : ℕ) : ℤ) * 8 ≤ M := by exact_mod_cast Nat.div_mul_le_self M 8
  have := abs_le.2 h
  omega

lemma stepKind_one {d k : ℕ} {α c : ℝ} {o y : Site d} {u : ℝ} (h : (stepKind d k α c o y u).1 = 1) :
    (stepKind d k α c o y u).2.1 ≠ 0 ∧
      (stepKind d k α c o y u).2.2 ∈ central d (boxSide d k α) := by
  classical
  unfold stepKind at h ⊢
  dsimp only at h ⊢
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  · exact ⟨h2.1, h2.2.1⟩
  · exact absurd h (by decide)

lemma stepKind_zero {d k : ℕ} {α c : ℝ} {o y : Site d} {u : ℝ}
    (h : (stepKind d k α c o y u).1 = 0) : y ∈ shortSteps d k α := by
  classical
  unfold stepKind at h
  dsimp only at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The destination of a jump from `x` is the point named by its box index and offset. -/
lemma stepKind_point {d k : ℕ} {α c : ℝ} {i x y : Site d} {u : ℝ} :
    let z := stepKind d k α c (x - (boxSide d k α : ℤ) • i) y u
    (boxSide d k α : ℤ) • (i + z.2.1) + z.2.2 = x + y := by
  simp only [stepKind, smul_add]
  abel

/-- The jumps emitted by the vertex `(w, x)`. -/
noncomputable def emitted (d k : ℕ) (α c : ℝ) (i : Site d) (ζ : Source d) (w : List (Fin 2))
    (x : Site d) (first K : ℕ) : List (List (Fin 2) × Site d × (Fin 3 × Site d × Site d)) :=
  (List.range K).map fun t =>
    let y := gapDir (ζ.1.2 x) (first + t)
    (w ++ [Fin.ofNat 2 t], y,
      stepKind d k α c (x - (boxSide d k α : ℤ) • i) y (ζ.2.1 x (first + t)))

/-- One step of the trial, with the number of earlier visits, the bits and the jumps named. -/
lemma trialStep_cons (d k : ℕ) (α c : ℝ) (i e : Site d) (ζ : Source d) (done : List (Visit d))
    (w : List (Fin 2)) (x : Site d) (rest : List (List (Fin 2) × Site d))
    (l : List (Site d × Site d)) :
    ∃ new : Bool,
      let n := (done.map Visit.pos).count x
      let a := trialBit (boxSide d k α) i e ζ.1.1 x
      let K := gapCount (gapBit (ζ.1.2 x)) a (n + 1) - gapCount (gapBit (ζ.1.2 x)) a n
      let out := emitted d k α c i ζ w x (gapCount (gapBit (ζ.1.2 x)) a n) K
      trialStep d k α c i e ζ ((done, (w, x) :: rest), l)
        = ((⟨w, x, new⟩ :: done,
            rest ++ (out.filter fun p => decide (p.2.2.1 = 0)).map fun p => (p.1, x + p.2.1)),
          l ++ (out.filter fun p => decide (p.2.2.1 = 1)).map fun p => p.2.2.2) := by
  have hn : (done.filter fun v => decide (v.pos = x)).length = (done.map Visit.pos).count x := by
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    rfl
  refine ⟨gapBit (ζ.1.2 x) ((done.map Visit.pos).count x
    + (trialBit (boxSide d k α) i e ζ.1.1 x).toNat), ?_⟩
  intro n a K out
  have hK : K = 1 + (if n = 0 then a else gapBit (ζ.1.2 x) (n - 1 + a.toNat)).toNat
      - (gapBit (ζ.1.2 x) (n + a.toNat)).toNat := by
    have := gapCount_step (gapBit (ζ.1.2 x)) a n
    omega
  simp only [out, emitted, hK, n, a, trialStep, hn, trialBit]

/-- **The trial stays in its box**, and its long jumps name central offsets of other boxes. -/
lemma trial_inv (d k : ℕ) (α c : ℝ) (i e : Site d) (he : e ∈ central d (boxSide d k α))
    (ζ : Source d) (t : ℕ) :
    let s := (trialStep d k α c i e ζ)^[t] (start (boxSide d k α) i e)
    s.1.1.length ≤ t ∧ (∀ jb ∈ s.2, jb.1 ≠ 0 ∧ jb.2 ∈ central d (boxSide d k α)) ∧
      ∀ x ∈ s.1.1.map Visit.pos ++ s.1.2.map Prod.snd, ∀ q,
        |(x q : ℝ) - (boxSide d k α : ℝ) * i q|
          ≤ (boxSide d k α : ℝ) / 8
            + s.1.1.length * ((boxSide d k α : ℝ) / (100 * (seedL d k α : ℝ))) := by
  set M := boxSide d k α with hM
  set δ : ℝ := (M : ℝ) / (100 * (seedL d k α : ℝ)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  induction t with
  | zero =>
    refine ⟨le_rfl, by simp [start], fun x hx q => ?_⟩
    simp only [Function.iterate_zero, id_eq, start, List.map_nil, List.map_cons, List.nil_append,
      List.mem_singleton] at hx ⊢
    subst hx
    have h8 : 8 * |(e q : ℝ)| ≤ (M : ℝ) := by exact_mod_cast central_abs he q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.length_nil, Nat.cast_zero,
      zero_mul, add_zero]
    push_cast
    rw [add_sub_cancel_left]
    linarith
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize (trialStep d k α c i e ζ)^[t] (start M i e) = s at ih ⊢
    obtain ⟨⟨done, queue⟩, l⟩ := s
    obtain ⟨hlen, hl, hpos⟩ := ih
    rcases queue with _ | ⟨⟨w, x⟩, rest⟩
    · exact ⟨Nat.le_succ_of_le hlen, hl, hpos⟩
    obtain ⟨new, hstep⟩ := trialStep_cons d k α c i e ζ done w x rest l
    rw [hstep]
    have hmono : ∀ q (z : Site d), |(z q : ℝ) - (M : ℝ) * i q| ≤ (M : ℝ) / 8 + done.length * δ →
        |(z q : ℝ) - (M : ℝ) * i q| ≤ (M : ℝ) / 8 + (done.length + 1 : ℕ) * δ := by
      intro q z h
      push_cast
      linarith
    refine ⟨Nat.succ_le_succ hlen, fun jb hjb => ?_, fun z hz q => ?_⟩
    · rcases List.mem_append.1 hjb with h | h
      · exact hl jb h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      obtain ⟨hp, hk⟩ := List.mem_filter.1 hp
      obtain ⟨t', -, rfl⟩ := List.mem_map.1 hp
      exact stepKind_one (of_decide_eq_true hk)
    · simp only [List.map_cons, List.map_append, List.cons_append, List.mem_cons,
        List.mem_append, List.length_cons] at hz ⊢
      have hx := hpos x (by simp) q
      rcases hz with rfl | hz | hz | hz
      · exact hmono q _ hx
      · exact hmono q z (hpos z (by simp [hz]) q)
      · exact hmono q z (hpos z (by
          simp only [List.map_cons, List.mem_append, List.mem_cons]
          exact Or.inr (Or.inr hz)) q)
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      obtain ⟨hp, hk⟩ := List.mem_filter.1 hp
      obtain ⟨t', -, rfl⟩ := List.mem_map.1 hp
      have hshort := stepKind_zero (of_decide_eq_true hk)
      have hy := (Short.Split.coord _ q).trans (show euclNorm _ ≤ δ from hshort)
      simp only [Pi.add_apply]
      push_cast
      rw [add_sub_right_comm]
      refine (abs_add_le _ _).trans ?_
      linarith

/-- Within the first `L` vertices every position is inside box `i`. -/
lemma trial_local (d k : ℕ) (α c : ℝ) (i e : Site d) (he : e ∈ central d (boxSide d k α))
    (ζ : Source d) (t : ℕ) (ht : t ≤ seedL d k α) (x : Site d)
    (hx : let s := (trialStep d k α c i e ζ)^[t] (start (boxSide d k α) i e)
      x ∈ s.1.1.map Visit.pos ++ s.1.2.map Prod.snd) :
    boxIndex (boxSide d k α) x = i := by
  obtain ⟨hlen, -, hpos⟩ := trial_inv d k α c i e he ζ t
  set M := boxSide d k α with hM
  have hodd : Odd M := ⟨_, rfl⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hodd.pos
  have hx' : x = (M : ℤ) • i + (x - (M : ℤ) • i) := by abel
  rw [hx']
  refine boxIndex_add hodd i _ fun q => ?_
  have h := hpos x hx q
  have hL : (((trialStep d k α c i e ζ)^[t] (start M i e)).1.1.length : ℝ)
      * ((M : ℝ) / (100 * (seedL d k α : ℝ))) ≤ (M : ℝ) / 100 := by
    rcases Nat.eq_zero_or_pos (seedL d k α) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, div_zero]
      positivity
    have h0' : (0 : ℝ) < seedL d k α := by exact_mod_cast h0
    have hle : (((trialStep d k α c i e ζ)^[t] (start M i e)).1.1.length : ℝ) ≤ seedL d k α := by
      exact_mod_cast hlen.trans ht
    refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
    field_simp
  have key : 2 * |(x q : ℝ) - (M : ℝ) * i q| < M := by linarith
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact_mod_cast key

end ArwLongrange.StageB.BoxLegal
