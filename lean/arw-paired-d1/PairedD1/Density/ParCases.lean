/-
The three cases in the proof of lemma l:parU (l.292-296): on a segment the one-step variances of
`v` add up to at least `c / m`, except when the sign vector is constant.
-/
import PairedD1.Density.Statements

open ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Classical Matrix

namespace ArwPaired

namespace ParLine

/-- The lsite `k` of the line. -/
def lsite (k : ℤ) : Site 1 := fun _ => k

lemma lsite_apply (x : Site 1) : lsite (x 0) = x := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

/-- `v` on `Q`, `b` outside, as a function of the coordinate. -/
noncomputable def ext (Q : Finset (Site 1)) (v : Q → ℝ) (b : ℝ) (k : ℤ) : ℝ :=
  if h : lsite k ∈ Q then v ⟨lsite k, h⟩ else b

lemma ext_self (Q : Finset (Site 1)) (v : Q → ℝ) (b : ℝ) (i : Q) :
    ext Q v b ((i : Site 1) 0) = v i := by
  have h : lsite ((i : Site 1) 0) ∈ Q := by rw [lsite_apply]; exact i.2
  rw [ext, dite_eq_left h]
  congr 1
  exact Subtype.ext (lsite_apply _)

lemma sum_at (Q : Finset (Site 1)) (f : Q → ℝ) (k : ℤ) :
    (∑ j : Q, if (j : Site 1) = lsite k then f j else 0) = ext Q f 0 k := by
  unfold ext
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨lsite k, hk⟩ : Q)]
    · simp
    · intro j _ hj
      rw [ite_eq_right (fun h : (j : Site 1) = lsite k => hj (Subtype.ext h))]
    · simp
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h : (j : Site 1) = lsite k => hk (h ▸ j.2)

lemma walk_mulVec (Q : Finset (Site 1)) (f : Q → ℝ) (i : Q) :
    (walk 1 Q).mulVec f i
      = (ext Q f 0 ((i : Site 1) 0 - 1) + ext Q f 0 ((i : Site 1) 0 + 1)) / 2 := by
  set x := (i : Site 1) 0 with hx
  have adj : ∀ j : Q, Adj (i : Site 1) (j : Site 1)
      ↔ (j : Site 1) = lsite (x - 1) ∨ (j : Site 1) = lsite (x + 1) := by
    intro j
    have e : ∀ k : ℤ, (j : Site 1) = lsite k ↔ (j : Site 1) 0 = k := fun k =>
      ⟨fun h => by rw [h]; rfl, fun h => by rw [← h, lsite_apply]⟩
    have a : Adj (i : Site 1) (j : Site 1) ↔ (x - (j : Site 1) 0).natAbs = 1 := by
      simp [Adj, hx]
    rw [a, e, e]
    omega
  have term : ∀ j : Q, walk 1 Q i j * f j
      = ((if (j : Site 1) = lsite (x - 1) then f j else 0)
        + (if (j : Site 1) = lsite (x + 1) then f j else 0)) / 2 := by
    intro j
    have hne : lsite (x - 1) ≠ lsite (x + 1) := by
      intro h
      have := congrFun h 0
      simp only [lsite] at this
      omega
    simp only [walk, Matrix.of_apply, adj]
    by_cases h1 : (j : Site 1) = lsite (x - 1)
    · have h2 : (j : Site 1) ≠ lsite (x + 1) := fun h => hne (h1.symm.trans h)
      rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2]
      push_cast; ring
    by_cases h2 : (j : Site 1) = lsite (x + 1)
    · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2]
      push_cast; ring
    · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2]
      simp
  change ∑ j, walk 1 Q i j * f j = _
  simp only [term, ← Finset.sum_div, Finset.sum_add_distrib, sum_at]

lemma lstep (Q : Finset (Site 1)) (v : Q → ℝ) (i : Q) :
    (walk 1 Q).mulVec v i + (1 - ∑ j, walk 1 Q i j)
      = (ext Q v 1 ((i : Site 1) 0 - 1) + ext Q v 1 ((i : Site 1) 0 + 1)) / 2 := by
  have h1 : ∑ j, walk 1 Q i j = (walk 1 Q).mulVec (fun _ => 1) i := by
    simp [Matrix.mulVec, dotProduct]
  rw [h1, walk_mulVec, walk_mulVec]
  unfold ext
  split_ifs <;> ring

/-- The discrete Laplacian `W k - (W (k - 1) + W (k + 1)) / 2`. -/
noncomputable def lap (W : ℤ → ℝ) (k : ℤ) : ℝ := W k - (W (k - 1) + W (k + 1)) / 2

/-- A superharmonic function on `{1, ..., m}` with zero boundary values is nonnegative and at most
`2 x` times the total of its Laplacian. -/
lemma line (m : ℕ) (f : ℕ → ℝ) (h0 : f 0 = 0) (h1 : f (m + 1) = 0)
    (ha : ∀ n < m, 0 ≤ f (n + 1) - (f n + f (n + 2)) / 2) (x : ℕ) (hx : x ≤ m + 1) :
    0 ≤ f x ∧ f x ≤ x * (2 * ∑ n ∈ Finset.range m, (f (n + 1) - (f n + f (n + 2)) / 2)) := by
  set a : ℕ → ℝ := fun n => f (n + 1) - (f n + f (n + 2)) / 2 with haa
  set d : ℕ → ℝ := fun n => f (n + 1) - f n with hd
  have hsum : ∀ n, f n = ∑ k ∈ Finset.range n, d k := fun n => by
    rw [hd, Finset.sum_range_sub f n, h0, sub_zero]
  have hdd : ∀ n, d n = d 0 - 2 * ∑ k ∈ Finset.range n, a k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : d (n + 1) = d n - 2 * a n := by
        simp only [hd, haa]; ring
      rw [this, ih, Finset.sum_range_succ]
      ring
  have anti : ∀ j k, j ≤ k → k ≤ m → d k ≤ d j := by
    intro j k hjk hk
    have : ∑ n ∈ Finset.range j, a n ≤ ∑ n ∈ Finset.range k, a n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun n hn _ =>
        ha n (lt_of_lt_of_le (Finset.mem_range.1 hn) hk)
    rw [hdd k, hdd j]
    linarith
  have h00 : d 0 ≤ 2 * ∑ k ∈ Finset.range m, a k := by
    have hm : 0 ≤ f m := by
      by_contra hneg
      rw [not_le] at hneg
      have : d m = -f m := by simp only [hd]; rw [h1]; ring
      have hpos : 0 < d m := by rw [this]; linarith
      have : 0 ≤ f m := by
        rw [hsum m]
        exact Finset.sum_nonneg fun k hk =>
          hpos.le.trans (anti k m (Finset.mem_range.1 hk).le le_rfl)
      linarith
    have h2 := hdd m
    have h3 : d m = -f m := by simp only [hd]; rw [h1]; ring
    linarith
  constructor
  · by_contra hneg
    rw [not_le] at hneg
    obtain ⟨k, hk, hdk⟩ : ∃ k ∈ Finset.range x, d k < 0 := by
      by_contra h
      push Not at h
      have : 0 ≤ f x := by rw [hsum x]; exact Finset.sum_nonneg h
      linarith
    have htail : f (m + 1) = f x + ∑ j ∈ Finset.Ico x (m + 1), d j := by
      rw [hsum (m + 1), hsum x, Finset.sum_range_add_sum_Ico _ hx]
    have : ∑ j ∈ Finset.Ico x (m + 1), d j ≤ 0 := Finset.sum_nonpos fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      exact (anti k j (le_trans (Finset.mem_range.1 hk).le hj1) (by omega)).trans hdk.le
    linarith
  · calc f x = ∑ k ∈ Finset.range x, d k := hsum x
      _ ≤ ∑ _k ∈ Finset.range x, 2 * ∑ n ∈ Finset.range m, a n := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ m := by
          have := Finset.mem_range.1 hk; omega
        exact (anti 0 k (Nat.zero_le _) hk').trans h00
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma mem_seg (m : ℕ) (z x : Site 1) :
    x ∈ ArwDensity.shift 1 z (cube 1 m) ↔ z 0 ≤ x 0 ∧ x 0 < z 0 + m := by
  have h : x ∈ ArwDensity.shift 1 z (cube 1 m) ↔ x - z ∈ cube 1 m := by
    rw [ArwDensity.shift, Finset.mem_map_equiv]
    simp [sub_eq_add_neg]
  rw [h, cube, Fintype.mem_piFinset]
  constructor
  · intro h
    have := Finset.mem_Ico.1 (h 0)
    simp only [Pi.sub_apply] at this
    omega
  · intro h i
    rw [Subsingleton.elim i 0, Finset.mem_Ico]
    simp only [Pi.sub_apply]
    omega

lemma seg (m : ℕ) (Q : Finset (Site 1)) (lo : ℤ)
    (hQ : ∀ x : Site 1, x ∈ Q ↔ lo ≤ x 0 ∧ x 0 < lo + m) (W : ℤ → ℝ)
    (h0 : W (lo - 1) = 0) (h1 : W (lo + m) = 0) (ha : ∀ i : Q, 0 ≤ lap W ((i : Site 1) 0))
    (i : Q) :
    0 ≤ W ((i : Site 1) 0) ∧ W ((i : Site 1) 0) ≤ 2 * m * ∑ j : Q, lap W ((j : Site 1) 0) := by
  have himg : Q = (Finset.range m).image fun n : ℕ => lsite (lo + n) := by
    ext x
    rw [hQ, Finset.mem_image]
    constructor
    · intro h
      refine ⟨(x 0 - lo).toNat, Finset.mem_range.2 (by omega), ?_⟩
      rw [show lo + ((x 0 - lo).toNat : ℤ) = x 0 by omega, lsite_apply]
    · rintro ⟨n, hn, rfl⟩
      have := Finset.mem_range.1 hn
      simp only [lsite]
      omega
  have hsum : ∑ j : Q, lap W ((j : Site 1) 0) = ∑ n ∈ Finset.range m, lap W (lo + n) := by
    rw [Finset.sum_coe_sort Q (fun x => lap W (x 0))]
    conv_lhs => rw [himg]
    rw [Finset.sum_image]
    · rfl
    · intro a _ b _ h
      have := congrFun h 0
      simp only [lsite] at this
      omega
  set f : ℕ → ℝ := fun n => W (lo - 1 + n) with hf
  have hlap : ∀ n : ℕ, f (n + 1) - (f n + f (n + 2)) / 2 = lap W (lo + n) := by
    intro n
    have e1 : lo - 1 + ((n + 1 : ℕ) : ℤ) = lo + n := by push_cast; ring
    have e2 : lo - 1 + (n : ℤ) = lo + n - 1 := by ring
    have e3 : lo - 1 + ((n + 2 : ℕ) : ℤ) = lo + n + 1 := by push_cast; ring
    simp only [hf, lap, e1, e2, e3]
  have hi := (hQ i).1 i.2
  set x : ℕ := ((i : Site 1) 0 - lo + 1).toNat with hx
  have hxm : x ≤ m := by omega
  have hfx : f x = W ((i : Site 1) 0) := by
    simp only [hf]
    congr 1
    omega
  have key := line m f (by simpa [hf] using h0)
    (by simp only [hf]; rw [show lo - 1 + ((m + 1 : ℕ) : ℤ) = lo + m by push_cast; ring]; exact h1)
    (fun n hn => by
      rw [hlap]
      have hmem : lsite (lo + n) ∈ Q := by
        rw [hQ]; simp only [lsite]; omega
      exact ha ⟨_, hmem⟩) x (by omega)
  simp only [hlap, ← hsum, hfx] at key
  refine ⟨key.1, key.2.trans ?_⟩
  have h2 : 0 ≤ ∑ j : Q, lap W ((j : Site 1) 0) := Finset.sum_nonneg fun j _ => ha j
  have h3 : (x : ℝ) ≤ m := by exact_mod_cast hxm
  nlinarith

/-- `parVar` is a quarter of the squared difference of the two neighbours. -/
lemma parVar_eq (Q : Finset (Site 1)) (v : Q → ℝ) (i : Q) :
    parVar Q v i
      = (ext Q v 1 ((i : Site 1) 0 - 1) - ext Q v 1 ((i : Site 1) 0 + 1)) ^ 2 / 4 := by
  have h2 : ∀ k, ext Q (fun j => v j ^ 2) 1 k = ext Q v 1 k ^ 2 := fun k => by
    unfold ext; split_ifs <;> simp
  rw [parVar, lstep, lstep, h2, h2]
  ring

/-- The Laplacian of `1 - v²` is `parVar`. -/
lemma lap_eq (Q : Finset (Site 1)) (σ v : Q → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (heq : ParEq Q σ v) (i : Q) :
    lap (fun k => 1 - ext Q v 1 k ^ 2) ((i : Site 1) 0) = parVar Q v i := by
  have hv : ext Q v 1 ((i : Site 1) 0) ^ 2
      = ((ext Q v 1 ((i : Site 1) 0 - 1) + ext Q v 1 ((i : Site 1) 0 + 1)) / 2) ^ 2 := by
    rw [ext_self, heq i, lstep, mul_pow]
    rcases hσ i with h | h <;> simp [h]
  rw [parVar_eq, lap, hv]
  ring

end ParLine

open ParLine

theorem ParCases_holds : ParCases := by
  refine ⟨1 / 20, by norm_num, fun m hm Q hQ => ?_⟩
  obtain ⟨z, rfl⟩ := hQ
  set Q := ArwDensity.shift 1 z (cube 1 m) with hQdef
  have hQ : ∀ x : Site 1, x ∈ Q ↔ z 0 ≤ x 0 ∧ x 0 < z 0 + m := fun x => mem_seg m z x
  refine ⟨{fun _ => 1, fun _ => -1}, Finset.card_le_two, fun σ v hσ hv heq hT => ?_⟩
  set V : ℤ → ℝ := ext Q v 1 with hV
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsmall : (1 : ℝ) / 20 / m ≤ 1 / 20 := div_le_self (by norm_num) hm1
  have hnn : ∀ i : Q, 0 ≤ parVar Q v i := fun i => by
    rw [parVar_eq]; positivity
  by_cases hA : ∃ i, |v i| ≤ 9 / 10
  · obtain ⟨i, hi⟩ := hA
    have out : ∀ k : ℤ, ¬ (z 0 ≤ k ∧ k < z 0 + m) → 1 - V k ^ 2 = 0 := by
      intro k hk
      have : lsite k ∉ Q := fun h => hk ((hQ _).1 h)
      have e : V k = 1 := dite_eq_right this
      rw [e]; ring
    have h := (seg m Q (z 0) hQ (fun k => 1 - V k ^ 2) (out _ (by omega)) (out _ (by omega))
      (fun j => by rw [lap_eq Q σ v hσ heq]; exact hnn j) i).2
    simp only [hV, lap_eq Q σ v hσ heq, ext_self] at h
    have h1 : v i ^ 2 ≤ (9 / 10) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  push Not at hA
  have hVbig : ∀ k, 9 / 10 < |V k| := by
    intro k
    simp only [hV, ext]
    split_ifs
    · exact hA _
    · norm_num
  by_cases hB : ∃ i : Q, ¬ (0 < V ((i : Site 1) 0 - 1) ↔ 0 < V ((i : Site 1) 0 + 1))
  · obtain ⟨i, hi⟩ := hB
    have h1 := hVbig ((i : Site 1) 0 - 1)
    have h2 := hVbig ((i : Site 1) 0 + 1)
    have h3 : (81 : ℝ) / 100 ≤ parVar Q v i := by
      rw [parVar_eq, ← hV]
      set p := V ((i : Site 1) 0 - 1)
      set q := V ((i : Site 1) 0 + 1)
      rcases lt_abs.1 h1 with hp | hp <;> rcases lt_abs.1 h2 with hq | hq
      · exact absurd (iff_of_true (by linarith) (by linarith)) hi
      · nlinarith
      · nlinarith
      · exact absurd (iff_of_false (by linarith) (by linarith)) hi
    have h4 : parVar Q v i ≤ ∑ j, parVar Q v j :=
      Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    linarith
  push Not at hB
  exfalso
  apply hT
  set S : ℤ → Prop := fun k => (0 < V k ↔ 0 < V (k + 1)) with hS
  have hsig : ∀ i : Q, (σ i = 1 ↔ S ((i : Site 1) 0)) := by
    intro i
    set x := (i : Site 1) 0 with hx
    have hvx : V x = σ i * ((V (x - 1) + V (x + 1)) / 2) := by
      rw [hV, hx, ext_self]
      conv_lhs => rw [heq i]
      rw [lstep]
    have h1 := hVbig (x - 1)
    have h2 := hVbig (x + 1)
    have hsame := hB i
    rw [← hx] at hsame
    have hsign : 0 < V (x + 1) ∧ 0 < (V (x - 1) + V (x + 1)) / 2
        ∨ V (x + 1) < 0 ∧ (V (x - 1) + V (x + 1)) / 2 < 0 := by
      rcases lt_abs.1 h2 with hq | hq
      · have hq0 : 0 < V (x + 1) := by linarith
        have hp0 := hsame.2 hq0
        exact Or.inl ⟨hq0, by linarith⟩
      · have hq0 : V (x + 1) < 0 := by linarith
        have hp0 : ¬ 0 < V (x - 1) := fun h => by
          have := hsame.1 h; linarith
        have : V (x - 1) ≤ 0 := not_lt.1 hp0
        exact Or.inr ⟨hq0, by linarith⟩
    simp only [hS]
    rcases hσ i with h | h <;> rw [h] at hvx ⊢
    · refine iff_of_true rfl ?_
      rw [hvx, one_mul]
      rcases hsign with ⟨a, b⟩ | ⟨a, b⟩
      · exact iff_of_true b a
      · exact iff_of_false (by linarith) (by linarith)
    · refine iff_of_false (by norm_num) ?_
      rw [hvx]
      rcases hsign with ⟨a, b⟩ | ⟨a, b⟩
      · intro hc
        have := hc.2 a
        linarith
      · intro hc
        have := hc.1 (by linarith)
        linarith
  have hconst : ∀ n : ℕ, n < m → (S (z 0 + n) ↔ S (z 0)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hmem : lsite (z 0 + (n + 1 : ℕ)) ∈ Q := by
        rw [hQ]; simp only [lsite]; push_cast; omega
      have h := hB ⟨_, hmem⟩
      change (0 < V (z 0 + (n + 1 : ℕ) - 1) ↔ 0 < V (z 0 + (n + 1 : ℕ) + 1)) at h
      rw [show z 0 + ((n + 1 : ℕ) : ℤ) - 1 = z 0 + n by push_cast; ring] at h
      rw [← ih (by omega)]
      simp only [hS]
      rw [show z 0 + (n : ℤ) + 1 = z 0 + ((n + 1 : ℕ) : ℤ) by push_cast; ring, ← h]
      exact Iff.comm
  have hall : ∀ i : Q, (σ i = 1 ↔ S (z 0)) := by
    intro i
    have hi := (hQ i).1 i.2
    rw [hsig i]
    have := hconst (((i : Site 1) 0 - z 0).toNat) (by omega)
    rwa [show z 0 + ((((i : Site 1) 0 - z 0).toNat : ℕ) : ℤ) = (i : Site 1) 0 by omega] at this
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_cases h0 : S (z 0)
  · exact Or.inl (funext fun i => (hall i).2 h0)
  · exact Or.inr (funext fun i => (hσ i).resolve_left fun h => h0 ((hall i).1 h))

end ArwPaired

#print axioms ArwPaired.ParCases_holds
