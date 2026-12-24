/-
Below the first new depth the visits of the two branches at the root of the tree commute
(l.105 and l.146).
-/
import LongRange.Seed.LinkStateBranch

open ArwLongrange.TreeVisits

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {s r p : ℝ}
  {L : (ℕ → TCell G) → ℕ → G → Option Bool}

omit [AddCommGroup G] [DecidableEq G] in
private lemma tsum_weighted {Q : Type} [Fintype Q] (a : ℝ) (w : Q → ℝ) (H : Q → G → ℝ)
    (hH : ∀ q, Summable (H q)) :
    a * ∑ q, w q * ∑' y, H q y = ∑' y, a * ∑ q, w q * H q y := by
  rw [tsum_mul_left, Summable.tsum_finsetSum fun q _ => (hH q).mul_left (w q)]
  simp only [tsum_mul_left]

/-- The cells which the vertices of the branch at `v` read. -/
private def Own (v u : ℕ) : Prop := u < 2 ∨ Under v u

private lemma own_div {v u : ℕ} (hv : Nat.log2 v = 1) (hu : Own v u) (k : ℕ) :
    Own v (u / 2 ^ k) := by
  rcases hu with hu | hu
  · exact Or.inl ((Nat.div_le_self _ _).trans_lt hu)
  by_cases hk : k < Nat.log2 u
  · refine Or.inr ?_
    unfold Under at *
    rw [log2_div_pow, hv, Nat.div_div_eq_div_mul, ← pow_add,
      show k + (Nat.log2 u - k - 1) = Nat.log2 u - 1 by omega, ← hv]
    exact hu
  · refine Or.inl ?_
    have h1 : u < 2 ^ (Nat.log2 u + 1) := Nat.lt_log2_self
    refine (Nat.div_lt_iff_lt_mul (by positivity)).2 (h1.trans_le ?_)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

private lemma reads_own {v m : ℕ} (hv : Nat.log2 v = 1)
    (hm : 2 ^ (h + 1) ≤ m) (hu : Under v m) {t t' : ℕ → TCell G} (e : ∀ u, Own v u → t u = t' u) :
    (Present t m ↔ Present t' m) ∧ posOf t (m / 2) = posOf t' (m / 2)
      ∧ ∀ x, lastBitBack h t m x = lastBitBack h t' m x := by
  have hOm : Own v m := Or.inr hu
  have hpres : ∀ j, Own v j → (Present t j ↔ Present t' j) := by
    intro j hj
    unfold Present
    refine and_congr_right fun _ => forall₂_congr fun k _ => ?_
    rw [e _ (own_div hv hj (k + 1))]
  have hpos : ∀ j, Own v j → posOf t j = posOf t' j := fun j hj => by
    unfold posOf
    exact Finset.sum_congr rfl fun k _ => by rw [e _ (own_div hv hj k)]
  refine ⟨hpres m hOm, hpos _ (by simpa using own_div hv hOm 1), fun x => ?_⟩
  set a := m / 2 ^ h with ha
  have ha2 : 2 ≤ a := by
    rw [ha, Nat.le_div_iff_mul_le (by positivity), ← pow_succ']
    exact hm
  have hau : Under v a := by
    rcases own_div hv hOm h with h2 | h2
    · rw [← ha] at h2
      omega
    · exact h2
  have hla : Nat.log2 v ≤ Nat.log2 a := by
    rw [hv]
    exact (Nat.le_log2 (by omega)).2 (by simpa using ha2)
  have hOj : ∀ j, Under a j → Own v j := fun j hj => Or.inr (under_trans hau hj hla)
  unfold lastBitBack
  rw [← ha, max_eq_right (by omega : 1 ≤ a), ← List.getLast?_filter, ← List.getLast?_filter]
  have hf : (List.range m).filter (fun j => decide (Present t j ∧ posOf t j = x ∧ Under a j))
      = (List.range m).filter (fun j => decide (Present t' j ∧ posOf t' j = x ∧ Under a j)) := by
    refine List.filter_congr fun j _ => decide_eq_decide.2 ?_
    by_cases hj : Under a j
    · rw [hpres j (hOj j hj), hpos j (hOj j hj)]
    · simp [hj]
  rw [hf]
  refine Option.map_congr fun j hj => ?_
  have := (List.mem_filter.1 (List.mem_of_getLast? hj)).2
  rw [e j (hOj j (of_decide_eq_true this).2.2)]

/-- The weight of the old bit, the flag, the new bit and the number of children in one visit. -/
private noncomputable def wt (s r p : ℝ) (o : Option Bool) (q : Bool × Bool × Bool × Fin 3) : ℝ :=
  (match o with
    | some a => if q.1 = a ∧ q.2.1 = false then 1 else 0
    | none => if q.2.1 then bern r q.1 else 0)
    * (bern s q.2.2.1 * binw p (1 + q.1.toNat - q.2.2.1.toNat) q.2.2.2)

private def cell (x : G) (q : Bool × Bool × Bool × Fin 3) : TCell G := ⟨x, q.2.2.1, q.2.1, q.2.2.2⟩

omit [DecidableEq G] in
private lemma visitW_eq (m : ℕ) (g : (ℕ → TCell G) → ℝ) (t : ℕ → TCell G) (hm : Present t m) :
    visitW L P s r p m g t = ∑' x : G, P x * ∑ q, wt s r p (L t m (posOf t (m / 2) + x)) q
      * g (Function.update t m (cell x q)) := by
  rw [visitW, ite_eq_left hm]
  refine tsum_congr fun x => ?_
  simp only [RCLike.ofReal_real_eq_id, id]
  congr 1
  cases L t m (posOf t (m / 2) + x) with
  | none =>
    simp only [oldSum, emitSum, wt, cell, Fintype.sum_prod_type, Fintype.sum_bool, bern,
      Fin.sum_univ_three, RCLike.ofReal_real_eq_id, id, ite_true, Bool.false_eq_true, ite_false]
    ring
  | some a =>
    cases a <;>
      simp only [oldSum, emitSum, wt, cell, Fintype.sum_prod_type, Fintype.sum_bool,
        Fin.sum_univ_three, RCLike.ofReal_real_eq_id, id, ite_true, Bool.false_eq_true,
        Bool.true_eq_false, and_true, and_false, ite_false, one_mul, zero_mul, add_zero, zero_add]

/-- A visit of `m` changes nothing which the visit of `m'` reads. -/
private def Blind (L : (ℕ → TCell G) → ℕ → G → Option Bool) (m m' : ℕ) : Prop :=
  ∀ t c, (Present (Function.update t m c) m' ↔ Present t m')
    ∧ posOf (Function.update t m c) (m' / 2) = posOf t (m' / 2)
    ∧ ∀ x, L (Function.update t m c) m' x = L t m' x

private lemma visitW_comm (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) {m m' : ℕ} (hmm : m ≠ m')
    (h1 : Blind L m m') (h2 : Blind L m' m)
    {g : (ℕ → TCell G) → ℝ} (hg : IsBdd g) :
    visitW L P s r p m (visitW L P s r p m' g) = visitW L P s r p m' (visitW L P s r p m g) := by
  funext t
  by_cases hm : Present t m
  swap
  · have e : visitW L P s r p m (visitW L P s r p m' g) t = visitW L P s r p m' g t := by
      rw [visitW, ite_eq_right hm]
    rw [e]
    refine visitW_congr m' t (fun c => ?_) ?_
    · rw [visitW, ite_eq_right fun hc => hm ((h2 t c).1.1 hc)]
    · rw [visitW, ite_eq_right hm]
  by_cases hm' : Present t m'
  swap
  · have e : visitW L P s r p m' (visitW L P s r p m g) t = visitW L P s r p m g t := by
      rw [visitW, ite_eq_right hm']
    rw [e]
    refine visitW_congr m t (fun c => ?_) ?_
    · rw [visitW, ite_eq_right fun hc => hm' ((h1 t c).1.1 hc)]
    · rw [visitW, ite_eq_right hm']
  obtain ⟨B, hB⟩ := hg
  set o := fun x => L t m (posOf t (m / 2) + x) with ho
  set o' := fun y => L t m' (posOf t (m' / 2) + y) with ho'
  set W : ℝ := ∑ a : Option Bool, ∑ q, |wt s r p a q| with hW
  have hwt : ∀ a q, |wt s r p a q| ≤ W := fun a q =>
    (Finset.single_le_sum (f := fun q => |wt s r p a q|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ q)).trans (Finset.single_le_sum (f := fun a => ∑ q, |wt s r p a q|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  have hW0 : 0 ≤ W := by positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t)
  set c : ℝ := ((Finset.univ : Finset (Bool × Bool × Bool × Fin 3)).card : ℝ)
  have hbd : ∀ (a : Option Bool) (f : Bool × Bool × Bool × Fin 3 → ℝ) (M : ℝ), 0 ≤ M →
      (∀ q, ‖f q‖ ≤ M) → ‖∑ q, wt s r p a q * f q‖ ≤ c * (W * M) := by
    intro a f M _ hf
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => W * M) fun q _ => ?_).trans_eq ?_
    · rw [norm_mul]
      exact mul_le_mul (hwt a q) (hf q) (norm_nonneg _) hW0
    · rw [Finset.sum_const, nsmul_eq_mul]
  have hP1 : ∀ (x : G) (z M : ℝ), ‖z‖ ≤ M → ‖P x * z‖ ≤ P x * M := by
    intro x z M hz
    rw [norm_mul, Real.norm_of_nonneg (hP0 x)]
    exact mul_le_mul_of_nonneg_left hz (hP0 x)
  have hsumP (f : G → ℝ) (M : ℝ) (hf : ∀ x, ‖f x‖ ≤ M) : Summable fun x => P x * f x :=
    Summable.of_norm_bounded (hP.summable.mul_right M) fun x => hP1 x _ _ (hf x)
  set e : G → G → (Bool × Bool × Bool × Fin 3) → (Bool × Bool × Bool × Fin 3) → ℝ :=
    fun x y q q' => g (Function.update (Function.update t m (cell x q)) m' (cell y q')) with he
  set F : G → G → ℝ := fun x y =>
    P x * ∑ q, wt s r p (o x) q * (P y * ∑ q', wt s r p (o' y) q' * e x y q q') with hF
  have hsum : Summable (Function.uncurry F) := by
    have hPP := hP.summable.mul_of_nonneg hP.summable hP0 hP0
    refine Summable.of_norm_bounded (hPP.mul_right (c * (W * (c * (W * B))))) fun z => ?_
    rw [mul_assoc]
    refine hP1 _ _ _ ?_
    have : ∀ q, ‖P z.2 * ∑ q', wt s r p (o' z.2) q' * e z.1 z.2 q q'‖
        ≤ P z.2 * (c * (W * B)) := fun q => hP1 _ _ _ (hbd _ _ B hB0 fun q' => hB _)
    exact (hbd _ _ _ (mul_nonneg (hP0 _) (by positivity)) this).trans_eq (by ring)
  have hL : visitW L P s r p m (visitW L P s r p m' g) t = ∑' x, ∑' y, F x y := by
    rw [visitW_eq m _ t hm]
    refine tsum_congr fun x => ?_
    have hin : ∀ q, visitW L P s r p m' g (Function.update t m (cell x q))
        = ∑' y, P y * ∑ q', wt s r p (o' y) q' * e x y q q' := by
      intro q
      rw [visitW_eq m' g _ ((h1 t (cell x q)).1.2 hm')]
      simp only [(h1 t (cell x q)).2.1, (h1 t (cell x q)).2.2, ho', he]
    simp only [hin]
    exact tsum_weighted (P x) (wt s r p (o x)) _
      fun q => hsumP _ _ fun y => hbd _ _ B hB0 fun q' => hB _
  have hR : visitW L P s r p m' (visitW L P s r p m g) t = ∑' y, ∑' x, F x y := by
    rw [visitW_eq m' _ t hm']
    refine tsum_congr fun y => ?_
    have hin : ∀ q', visitW L P s r p m g (Function.update t m' (cell y q'))
        = ∑' x, P x * ∑ q, wt s r p (o x) q * e x y q q' := by
      intro q'
      rw [visitW_eq m g _ ((h2 t (cell y q')).1.2 hm)]
      simp only [(h2 t (cell y q')).2.1, (h2 t (cell y q')).2.2, ho, he]
      refine tsum_congr fun x => ?_
      simp only [Function.update_comm hmm]
    simp only [hin]
    refine (tsum_weighted (P y) (wt s r p (o' y)) _
      fun q' => hsumP _ _ fun x => hbd _ _ B hB0 fun q => hB _).trans (tsum_congr fun x => ?_)
    simp only [hF, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by ring
  exact hL.trans ((Summable.tsum_comm hsum).symm.trans hR.symm)

/-- The visits of two lists of vertices in the two branches at the root commute. -/
lemma visitsW_comm (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) {v w : ℕ} (hv : Nat.log2 v = 1)
    (hw : Nat.log2 w = 1) (hvw : v ≠ w) (l l' : List ℕ) (hl : ∀ m ∈ l, 2 ^ (h + 1) ≤ m ∧ Under v m)
    (hl' : ∀ m ∈ l', 2 ^ (h + 1) ≤ m ∧ Under w m) {g : (ℕ → TCell G) → ℝ} (hg : IsBdd g) :
    visitsW (lastBitBack h) P s r p l (visitsW (lastBitBack h) P s r p l' g)
      = visitsW (lastBitBack h) P s r p l' (visitsW (lastBitBack h) P s r p l g) := by
  have key : ∀ {v w m m' : ℕ}, Nat.log2 v = 1 → Nat.log2 w = 1 → v ≠ w →
      2 ^ (h + 1) ≤ m → Under v m → 2 ^ (h + 1) ≤ m' → Under w m' →
      m ≠ m' ∧ Blind (G := G) (lastBitBack h) m m' := by
    intro v w m m' hv hw hvw hm hu hm' hu'
    have two : ∀ n, 2 ^ (h + 1) ≤ n → 2 ≤ n := fun n hn => by
      have := Nat.one_le_two_pow (n := h)
      rw [pow_succ] at hn
      omega
    have hnot : ¬ Own w m := by
      rintro (h0 | h0)
      · have := two m hm
        omega
      · unfold Under at h0 hu
        rw [hw] at h0
        rw [hv] at hu
        exact hvw (hu.symm.trans h0)
    refine ⟨fun e => hnot (by rw [e]; exact Or.inr hu'), fun t c => ?_⟩
    exact reads_own hw hm' hu' fun u hu =>
      Function.update_of_ne (fun e => hnot (by rwa [← e])) _ _
  have one : ∀ m, 2 ^ (h + 1) ≤ m → Under v m → ∀ g : (ℕ → TCell G) → ℝ, IsBdd g →
      visitW (lastBitBack h) P s r p m (visitsW (lastBitBack h) P s r p l' g)
        = visitsW (lastBitBack h) P s r p l' (visitW (lastBitBack h) P s r p m g) := by
    intro m hm hu g hg
    clear hl
    induction l' with
    | nil => rfl
    | cons m' l' ih =>
      obtain ⟨hm', hu'⟩ := hl' m' (by simp)
      have a := key hv hw hvw hm hu hm' hu'
      have b := key hw hv hvw.symm hm' hu' hm hu
      simp only [visitsW]
      rw [visitW_comm hP0 hP a.1 a.2 b.2 (isBdd_visitsW hP0 hP hg l'),
        ih fun n hn => hl' n (List.mem_cons_of_mem _ hn)]
  induction l with
  | nil => rfl
  | cons m l ih =>
    obtain ⟨hm, hu⟩ := hl m (by simp)
    rw [visitsW, visitsW, ih fun n hn => hl n (List.mem_cons_of_mem _ hn),
      one m hm hu _ (isBdd_visitsW hP0 hP hg l)]

end StageB
end ArwLongrange
