/-
`FrequencyPiece` (`le:frequency`, l.1913-1918 and 1930-1934): among
`T` consecutive disjoint windows of length `m`, the mean proportion that shows an event `E` is at
most a constant times `m √p + log (2R) / T`, where `p` is the probability of `E` on an interval of
`m` sites.

A chosen set of `k` windows is cut out by `eq:prod` (`BlockProduct`). The two outer gaps cost a
factor `R + 1`, the inner gaps are bounded by the inequality of the means, and the number of choices
is compensated by the powers of `p`. The constant is `6`.
-/
import PairedD1.Avalanche.Statements
import PairedD1.Chain.ModelsExist

open MeasureTheory ArwStacks ArwHyper

namespace ArwPaired

namespace FreqAux

/-- `π_N`. -/
noncomputable abbrev pl (N : ℕ) : Measure (Fin N → Bool) := (ArwHyper.lineZ N).stat parityBits

instance (N : ℕ) : IsZeroOrProbabilityMeasure (pl N) := by
  unfold pl Net.stat Net.lawF
  infer_instance

lemma cast_le {N N' : ℕ} (e : N = N') (B : Set (Fin N → Bool)) (B' : Set (Fin N' → Bool))
    (h : ∀ x : Fin N' → Bool, x ∈ B' → x ∘ Fin.cast e ∈ B) : (pl N').real B' ≤ (pl N).real B := by
  subst e
  exact measureReal_mono h

/-- `eq:prod` for the sandpile. -/
lemma prod_bound (hBP : BlockProduct) (h : ℕ) (s : ℕ → ℕ) (h0 : s 0 = 0)
    (hmono : ∀ i < h, s i ≤ s (i + 1)) (E : (i : ℕ) → Set (Fin (s (i + 1) - s i) → Bool)) :
    (pl (s h)).real {x | ∀ i < h, block (s i) (s (i + 1) - s i) x ∈ E i}
      ≤ (∏ i ∈ Finset.range h, (((s (i + 1) - s i : ℕ) : ℝ) + 1)) / ((s h : ℝ) + 1)
        * ∏ i ∈ Finset.range h, (pl (s (i + 1) - s i)).real (E i) := by
  obtain ⟨M, hM⟩ := ModelsExist_holds.2.1 0 ⟨le_rfl, zero_le_one⟩
  have hall : ∀ N : ℕ, M.all (Fin N) = parityBits := fun N =>
    (ModelsExist_holds.2.2 (Fin N) M).2 hM.1
  have := hBP M h s h0 hmono E
  simpa only [hall] using this

lemma prodSplit (f : ℕ → ℝ) (k : ℕ) :
    ∏ i ∈ Finset.range (2 * k + 1), f i
      = (∏ a ∈ Finset.range (k + 1), f (2 * a)) * ∏ a ∈ Finset.range k, f (2 * a + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
    have e' : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [e, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ (fun a => f (2 * a)) (k + 1),
      Finset.prod_range_succ (fun a => f (2 * a + 1)) k, e']
    ring

lemma amgm (z : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hz : ∀ i, 0 ≤ z i) :
    ∏ i ∈ Finset.range n, z i ≤ ((∑ i ∈ Finset.range n, z i) / n) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.range n) (fun _ => (n : ℝ)⁻¹) z
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn'])
    (fun i _ => hz i)
  have h2 := pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _) h n
  rw [← Finset.prod_pow] at h2
  simp only [Real.rpow_inv_natCast_pow (hz _) hn.ne'] at h2
  rwa [← Finset.mul_sum, inv_mul_eq_div] at h2

/-- The probability that all the windows of `S` show the event. -/
lemma blocks (hBP : BlockProduct) (n m T a R : ℕ) (haR : a + T * m ≤ R) (hRn : R ≤ n)
    (E : Set (Fin m → Bool)) (S : Finset ℕ) (hS : S ⊆ Finset.range T) (k : ℕ) (hk : S.card = k)
    (hk1 : 1 ≤ k) :
    (pl n).real {x | ∀ j ∈ S, block (a + j * m) m x ∈ E}
      ≤ ((R : ℝ) + 1) * ((((m : ℝ) + 1) * T / k) ^ k * ((m : ℝ) + 1) ^ k)
          * (pl m).real E ^ k := by
  classical
  have hkT : k ≤ T := by
    rw [← hk]
    exact (Finset.card_le_card hS).trans_eq (Finset.card_range T)
  -- the windows in increasing order
  obtain ⟨j, hjS, hstep⟩ : ∃ j : ℕ → ℕ, (∀ i < k, j i ∈ S) ∧
      ∀ i, i + 1 < k → j i + 1 ≤ j (i + 1) := by
    refine ⟨fun i => if h : i < k then S.orderEmbOfFin hk ⟨i, h⟩ else 0, ?_, ?_⟩
    · intro i hi
      simp only [hi, dite_true]
      exact S.orderEmbOfFin_mem hk _
    · intro i hi
      have hi' : i < k := by omega
      simp only [hi, hi', dite_true]
      exact (S.orderEmbOfFin hk).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
  have hjm : ∀ i < k, j i * m + m ≤ T * m := by
    intro i hi
    have h1 : j i < T := Finset.mem_range.1 (hS (hjS i hi))
    have h2 : (j i + 1) * m ≤ T * m := Nat.mul_le_mul_right m h1
    rwa [add_mul, one_mul] at h2
  -- the boundaries
  obtain ⟨s, h0, hodd, heven, hlast⟩ : ∃ s : ℕ → ℕ, s 0 = 0 ∧
      (∀ i < k, s (2 * i + 1) = a + j i * m) ∧
      (∀ i < k, s (2 * i + 1 + 1) = a + j i * m + m) ∧ s (2 * k + 1) = n := by
    refine ⟨fun t => if t = 0 then 0 else if t = 2 * k + 1 then n
      else a + j ((t - 1) / 2) * m + (if t % 2 = 0 then m else 0), by simp, fun i hi => ?_,
      fun i hi => ?_, ?_⟩
    · have h1 : (2 * i + 1 - 1) / 2 = i := by omega
      have h2 : (2 * i + 1) % 2 ≠ 0 := by omega
      have h3 : ¬ (2 * i + 1 = 2 * k + 1) := by omega
      have h4 : ¬ (2 * i + 1 = 0) := by omega
      simp only [ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, h1, add_zero]
    · have h1 : (2 * i + 1 + 1 - 1) / 2 = i := by omega
      have h2 : (2 * i + 1 + 1) % 2 = 0 := by omega
      have h3 : ¬ (2 * i + 1 + 1 = 2 * k + 1) := by omega
      have h4 : ¬ (2 * i + 1 + 1 = 0) := by omega
      simp only [ite_eq_right h4, ite_eq_right h3, ite_eq_left h2, h1]
    · have h4 : ¬ (2 * k + 1 = 0) := by omega
      simp only [ite_eq_right h4, ite_true]
  have hmono : ∀ i < 2 * k + 1, s i ≤ s (i + 1) := by
    intro i hi
    obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' i
    · rcases b with _ | c
      · simp [h0]
      · have hc : c < k := by omega
        have e1 : 2 * (c + 1) = 2 * c + 1 + 1 := by ring
        have e2 : 2 * c + 1 + 1 + 1 = 2 * (c + 1) + 1 := by ring
        rw [e1, heven c hc, e2]
        by_cases h : c + 1 < k
        · rw [hodd _ h]
          have h2 : (j c + 1) * m ≤ j (c + 1) * m := Nat.mul_le_mul_right m (hstep c h)
          rw [add_mul, one_mul] at h2
          omega
        · have e3 : c + 1 = k := by omega
          rw [e3, hlast]
          have := hjm c hc
          omega
    · have hb : b < k := by omega
      rw [hodd b hb, heven b hb]
      omega
  have hlen : ∀ i < k, s (2 * i + 1 + 1) - s (2 * i + 1) = m := by
    intro i hi
    rw [hodd i hi, heven i hi]
    omega
  set Ev : (i : ℕ) → Set (Fin (s (i + 1) - s i) → Bool) := fun i =>
    {y | i % 2 = 1 → (fun t : Fin m => if h : t.1 < s (i + 1) - s i then y ⟨t.1, h⟩ else false) ∈ E}
    with hEv
  have h := prod_bound hBP (2 * k + 1) s h0 hmono Ev
  have hle : (pl n).real {x | ∀ j ∈ S, block (a + j * m) m x ∈ E}
      ≤ (pl (s (2 * k + 1))).real
          {x | ∀ i < 2 * k + 1, block (s i) (s (i + 1) - s i) x ∈ Ev i} := by
    -- every index of `S` is one of the `j i`
    have hSj : ∀ i < k, ∀ x : Fin n → Bool, (∀ t ∈ S, block (a + t * m) m x ∈ E) →
        block (a + j i * m) m x ∈ E := fun i hi x hx => hx _ (hjS i hi)
    refine cast_le hlast _ _ fun x hx i hi => ?_
    change i % 2 = 1 → _ ∈ E
    intro hi1
    obtain ⟨b, rfl⟩ : ∃ b, i = 2 * b + 1 := ⟨i / 2, by omega⟩
    have hb : b < k := by omega
    have e : (fun t : Fin m => if h : t.1 < s (2 * b + 1 + 1) - s (2 * b + 1) then
          block (s (2 * b + 1)) (s (2 * b + 1 + 1) - s (2 * b + 1)) (x ∘ Fin.cast hlast) ⟨t.1, h⟩
        else false) = block (a + j b * m) m x := by
      funext t
      have ht : t.1 < s (2 * b + 1 + 1) - s (2 * b + 1) := by rw [hlen b hb]; exact t.2
      have hlt : a + j b * m + t.1 < n := by
        have h1 := hjm b hb
        have h2 := t.2
        omega
      have hlt' : s (2 * b + 1) + t.1 < s (2 * k + 1) := by rw [hodd b hb, hlast]; exact hlt
      simp only [block, dite_eq_left ht, dite_eq_left hlt, dite_eq_left hlt', Function.comp]
      exact congrArg x (Fin.ext (by simp [hodd b hb]))
    rw [e]
    exact hSj b hb x hx
  have hQ : ∏ i ∈ Finset.range (2 * k + 1), (pl (s (i + 1) - s i)).real (Ev i)
      ≤ (pl m).real E ^ k := by
    rw [prodSplit (fun i => (pl (s (i + 1) - s i)).real (Ev i))]
    have h2 : ∀ b ∈ Finset.range k,
        (pl (s (2 * b + 1 + 1) - s (2 * b + 1))).real (Ev (2 * b + 1)) = (pl m).real E := by
      intro b hb
      have gen : ∀ len : ℕ, len = m → (pl len).real
          {y | (2 * b + 1) % 2 = 1 →
            (fun t : Fin m => if h : t.1 < len then y ⟨t.1, h⟩ else false) ∈ E}
          = (pl m).real E := by
        intro len hl
        subst hl
        congr 1
        ext y
        have e : (fun t : Fin len => if h : t.1 < len then y ⟨t.1, h⟩ else false) = y := by
          funext t
          simp [t.2]
        have h1 : (2 * b + 1) % 2 = 1 := by omega
        change ((2 * b + 1) % 2 = 1 → _ ∈ E) ↔ y ∈ E
        rw [e]
        exact ⟨fun h => h h1, fun h _ => h⟩
      exact gen _ (hlen b (Finset.mem_range.1 hb))
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_range]
    refine mul_le_of_le_one_left (pow_nonneg measureReal_nonneg _) ?_
    exact Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) fun _ _ => measureReal_le_one
  have hP : ∏ i ∈ Finset.range (2 * k + 1), (((s (i + 1) - s i : ℕ) : ℝ) + 1)
      ≤ ((R : ℝ) + 1) * ((((m : ℝ) + 1) * T / k) ^ k * ((m : ℝ) + 1) ^ k) * ((n : ℝ) + 1) := by
    rw [prodSplit (fun i => (((s (i + 1) - s i : ℕ) : ℝ) + 1))]
    have h2 : ∏ b ∈ Finset.range k, (((s (2 * b + 1 + 1) - s (2 * b + 1) : ℕ) : ℝ) + 1)
        = ((m : ℝ) + 1) ^ k := by
      rw [Finset.prod_congr rfl fun b hb => by rw [hlen b (Finset.mem_range.1 hb)],
        Finset.prod_const, Finset.card_range]
    rw [h2]
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    set w : ℕ → ℝ := fun b => ((s (2 * b + 1) - s (2 * b) : ℕ) : ℝ) + 1 with hw
    have hw0 : ∀ b, 0 ≤ w b := fun b => by positivity
    have hfirst : w 0 ≤ (R : ℝ) + 1 := by
      have h1 : s (2 * 0 + 1) - s (2 * 0) ≤ R := by
        rw [hodd 0 (by omega), show 2 * 0 = 0 from rfl, h0]
        have := hjm 0 (by omega)
        omega
      exact add_le_add (Nat.cast_le.2 h1) le_rfl
    have hfin : w k ≤ (n : ℝ) + 1 := by
      have h1 : s (2 * k + 1) - s (2 * k) ≤ n := by rw [hlast]; omega
      exact add_le_add (Nat.cast_le.2 h1) le_rfl
    have htel : ∀ b, b + 1 ≤ k →
        (∑ c ∈ Finset.range b, (s (2 * (c + 1) + 1) - s (2 * (c + 1)))) + s 1
          ≤ s (2 * b + 1) := by
      intro b
      induction b with
      | zero => intro _; simp
      | succ b ih =>
        intro hb
        have h1 := ih (by omega)
        have h2 := hmono (2 * b + 1) (by omega)
        have h3 := hmono (2 * b + 1 + 1) (by omega)
        have e1 : 2 * (b + 1) = 2 * b + 1 + 1 := by ring
        rw [Finset.sum_range_succ, e1]
        omega
    have hinner : ∏ c ∈ Finset.range k', w (c + 1) ≤ (((m : ℝ) + 1) * T / k) ^ k := by
      set z : ℕ → ℝ := fun i => if i = 0 then 1 else w i with hz
      have hz0 : ∀ i, 0 ≤ z i := by
        intro i
        simp only [hz]
        split
        · exact zero_le_one
        · exact hw0 i
      have hzs : ∀ c, z (c + 1) = w (c + 1) := fun c => ite_eq_right (Nat.succ_ne_zero c)
      have hz00 : z 0 = 1 := ite_eq_left rfl
      have h1 := amgm z k (by omega) hz0
      have h2 : ∏ i ∈ Finset.range k, z i = ∏ c ∈ Finset.range k', w (c + 1) := by
        rw [hk', Finset.prod_range_succ', hz00, mul_one]
        exact Finset.prod_congr rfl fun c _ => hzs c
      have h3 : ∑ i ∈ Finset.range k, z i
          = ((∑ c ∈ Finset.range k', (s (2 * (c + 1) + 1) - s (2 * (c + 1))) : ℕ) : ℝ) + k := by
        have h4 : ∑ i ∈ Finset.range k, z i = (∑ c ∈ Finset.range k', w (c + 1)) + 1 := by
          rw [hk', Finset.sum_range_succ', hz00]
          exact congrArg (· + 1) (Finset.sum_congr rfl fun c _ => hzs c)
        rw [h4, hk']
        simp only [hw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one]
        push_cast
        ring
      have h5 : (∑ c ∈ Finset.range k', (s (2 * (c + 1) + 1) - s (2 * (c + 1)))) + k
          ≤ (m + 1) * T := by
        have h6 := htel k' (by omega)
        have hs1 : s 1 = a + j 0 * m := hodd 0 (by omega)
        rw [hodd k' (by omega), hs1] at h6
        have h7 := hjm k' (by omega)
        have h8 : (m + 1) * T = T * m + T := by ring
        rw [h8]
        omega
      have h9 : ∑ i ∈ Finset.range k, z i ≤ ((m : ℝ) + 1) * T := by
        rw [h3]
        exact_mod_cast h5
      rw [h2] at h1
      refine h1.trans (pow_le_pow_left₀ ?_ (div_le_div_of_nonneg_right h9 (by positivity)) k)
      exact div_nonneg (Finset.sum_nonneg fun i _ => hz0 i) (by positivity)
    have h3 : ∏ b ∈ Finset.range (k + 1), w b
        ≤ (((m : ℝ) + 1) * T / k) ^ k * ((R : ℝ) + 1) * ((n : ℝ) + 1) := by
      have e : ∏ b ∈ Finset.range (k + 1), w b
          = (∏ c ∈ Finset.range k', w (c + 1)) * w 0 * w k := by
        rw [Finset.prod_range_succ]
        congr 1
        rw [hk', Finset.prod_range_succ']
      rw [e]
      exact mul_le_mul (mul_le_mul hinner hfirst (hw0 0) (by positivity)) hfin (hw0 k)
        (by positivity)
    calc (∏ b ∈ Finset.range (k + 1), w b) * ((m : ℝ) + 1) ^ k
        ≤ (((m : ℝ) + 1) * T / k) ^ k * ((R : ℝ) + 1) * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ k :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have hPn : (∏ i ∈ Finset.range (2 * k + 1), (((s (i + 1) - s i : ℕ) : ℝ) + 1))
        / ((s (2 * k + 1) : ℝ) + 1)
      ≤ ((R : ℝ) + 1) * ((((m : ℝ) + 1) * T / k) ^ k * ((m : ℝ) + 1) ^ k) := by
    rw [hlast, div_le_iff₀ (by positivity)]
    exact hP
  exact hle.trans (h.trans (mul_le_mul hPn hQ
    (Finset.prod_nonneg fun _ _ => measureReal_nonneg) (by positivity)))

/-- The choice of the windows costs less than the powers of `p` gain. -/
lemma count (m T k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (p : ℝ) (hp : 0 ≤ p)
    (hbig : 6 * m * Real.sqrt p * T ≤ k) :
    (T.choose k : ℝ) * (((((m : ℝ) + 1) * T / k) ^ k * ((m : ℝ) + 1) ^ k) * p ^ k)
      ≤ (1 / 2) ^ k := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hch : (T.choose k : ℝ) ≤ (Real.exp 1 * T / k) ^ k := by
    have h1 : (T.choose k : ℝ) ≤ (T : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k T
    have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
      rw [Real.exp_one_pow]
      exact Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
    have h3 : (T : ℝ) ^ k / k.factorial = ((T : ℝ) / k) ^ k * ((k : ℝ) ^ k / k.factorial) := by
      rw [div_pow]
      field_simp
    rw [h3] at h1
    refine h1.trans ?_
    rw [mul_div_assoc, mul_pow, mul_comm (Real.exp 1 ^ k)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hbase : Real.exp 1 * T / k * (((m : ℝ) + 1) * T / k * ((m : ℝ) + 1) * p) ≤ 1 / 2 := by
    have hsq : (6 * m * Real.sqrt p * T) ^ 2 ≤ (k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbig 2
    have hsq' : 36 * (m : ℝ) ^ 2 * p * (T : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have e : (6 * m * Real.sqrt p * T) ^ 2 = 36 * (m : ℝ) ^ 2 * p * (T : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp]
        ring
      rwa [e] at hsq
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have hmm : ((m : ℝ) + 1) * ((m : ℝ) + 1) ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
    have h1 : Real.exp 1 * (((m : ℝ) + 1) * ((m : ℝ) + 1)) ≤ 18 * (m : ℝ) ^ 2 := by
      have h2 := mul_le_mul he hmm (by positivity) (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith [sq_nonneg (m : ℝ)]
    have e : Real.exp 1 * T / k * (((m : ℝ) + 1) * T / k * ((m : ℝ) + 1) * p)
        = Real.exp 1 * (((m : ℝ) + 1) * ((m : ℝ) + 1)) * (p * (T : ℝ) ^ 2) / (k : ℝ) ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ p * (T : ℝ) ^ 2 by positivity)
    linarith
  calc (T.choose k : ℝ) * (((((m : ℝ) + 1) * T / k) ^ k * ((m : ℝ) + 1) ^ k) * p ^ k)
      ≤ (Real.exp 1 * T / k) ^ k * (((((m : ℝ) + 1) * T / k) ^ k * ((m : ℝ) + 1) ^ k) * p ^ k) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (Real.exp 1 * T / k * (((m : ℝ) + 1) * T / k * ((m : ℝ) + 1) * p)) ^ k := by
        simp only [mul_pow, mul_assoc]
    _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (by positivity) hbase k

lemma geom (K T : ℕ) : ∑ k ∈ Finset.Ioc K T, (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ K := by
  rcases le_total K T with h | h
  · have e : ∀ U, K ≤ U → ∑ k ∈ Finset.Ioc K U, (1 / 2 : ℝ) ^ k = (1 / 2) ^ K - (1 / 2) ^ U := by
      intro U hU
      induction U, hU using Nat.le_induction with
      | base => simp
      | succ U hU ih =>
        rw [Finset.sum_Ioc_succ_top hU, ih, pow_succ]
        ring
    rw [e T h]
    have : (0 : ℝ) ≤ (1 / 2) ^ T := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- The mean number of windows among `T` that show the event. -/
lemma mean (hBP : BlockProduct) (n m T a R : ℕ) (hm : 1 ≤ m) (haR : a + T * m ≤ R) (hRn : R ≤ n)
    (E : Set (Fin m → Bool)) :
    ∑ j ∈ Finset.range T, (pl n).real {x | block (a + j * m) m x ∈ E}
      ≤ 6 * m * Real.sqrt ((pl m).real E) * T + Nat.log 2 R + 3 := by
  classical
  set p := (pl m).real E with hpdef
  have hp : 0 ≤ p := measureReal_nonneg
  set w : (Fin n → Bool) → ℝ := fun x => (pl n).real {x} with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => measureReal_nonneg
  have hw1 : ∑ x, w x ≤ 1 := by
    rw [hw, sum_measureReal_singleton]
    exact measureReal_le_one
  have hpi : ∀ B : Set (Fin n → Bool), (pl n).real B = ∑ x, if x ∈ B then w x else 0 := by
    intro B
    rw [← Finset.sum_filter, hw, sum_measureReal_singleton]
    congr 1
    ext x
    simp
  have hpiS : ∀ (P : (Fin n → Bool) → Prop) [DecidablePred P],
      (pl n).real {x | P x} = ∑ x, if P x then w x else 0 := fun P _ =>
    (hpi _).trans (Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) fun _ => rfl)
  set Y : (Fin n → Bool) → ℕ := fun x =>
    ((Finset.range T).filter fun j => block (a + j * m) m x ∈ E).card with hY
  have hL : ∑ j ∈ Finset.range T, (pl n).real {x | block (a + j * m) m x ∈ E}
      = ∑ x, w x * Y x := by
    simp only [hpiS]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  set K := max ⌈6 * m * Real.sqrt p * T⌉₊ (Nat.log 2 R + 1) with hK
  have htail : ∀ k ∈ Finset.Ioc K T,
      (∑ x, if k ≤ Y x then w x else 0) ≤ ((R : ℝ) + 1) * (1 / 2) ^ k := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk1 : 1 ≤ k := by omega
    have hbig : 6 * m * Real.sqrt p * T ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hk.1.le)
    have hunion : (∑ x, if k ≤ Y x then w x else 0)
        ≤ ∑ S ∈ (Finset.range T).powersetCard k,
            (pl n).real {x | ∀ j ∈ S, block (a + j * m) m x ∈ E} := by
      simp only [hpiS]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      have hnn : ∀ S ∈ (Finset.range T).powersetCard k,
          0 ≤ if ∀ j ∈ S, block (a + j * m) m x ∈ E then w x else 0 := by
        intro S _
        split
        · exact hw0 x
        · exact le_rfl
      split
      · rename_i h
        obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq h
        have hSm : S ∈ (Finset.range T).powersetCard k :=
          Finset.mem_powersetCard.2 ⟨hS.trans (Finset.filter_subset _ _), hcard⟩
        have hall : ∀ j ∈ S, block (a + j * m) m x ∈ E := fun j hj =>
          (Finset.mem_filter.1 (hS hj)).2
        refine le_trans ?_ (Finset.single_le_sum hnn hSm)
        rw [ite_eq_left hall]
      · exact Finset.sum_nonneg hnn
    refine hunion.trans ?_
    have hterm : ∀ S ∈ (Finset.range T).powersetCard k,
        (pl n).real {x | ∀ j ∈ S, block (a + j * m) m x ∈ E}
          ≤ ((R : ℝ) + 1) * ((((m : ℝ) + 1) * T / k) ^ k * ((m : ℝ) + 1) ^ k) * p ^ k := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      exact blocks hBP n m T a R haR hRn E S hS.1 k hS.2 hk1
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (count m T k hm hk1 p hp hbig)
      (show (0 : ℝ) ≤ (R : ℝ) + 1 by positivity)
    refine le_trans (le_of_eq ?_) h1
    ring
  have hpoint : ∀ x, w x * Y x ≤ w x * K + ∑ k ∈ Finset.Ioc K T, if k ≤ Y x then w x else 0 := by
    intro x
    have hYT : Y x ≤ T := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_range]
    have hf : (Finset.Ioc K T).filter (fun k => k ≤ Y x) = Finset.Ioc K (Y x) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    rw [← Finset.sum_filter, hf, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
      mul_comm (((Y x - K : ℕ)) : ℝ), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 x)
    exact_mod_cast (by omega : Y x ≤ K + (Y x - K))
  have htail1 : ∑ k ∈ Finset.Ioc K T, (∑ x, if k ≤ Y x then w x else 0) ≤ 1 := by
    refine (Finset.sum_le_sum htail).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (geom K T) (by positivity)).trans ?_
    have h1 : R + 1 ≤ 2 ^ K := by
      have h2 : R < 2 ^ (Nat.log 2 R + 1) := Nat.lt_pow_succ_log_self one_lt_two R
      exact h2.trans_le (Nat.pow_le_pow_right two_pos (le_max_right _ _))
    have h3 : (R : ℝ) + 1 ≤ 2 ^ K := by exact_mod_cast h1
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
    rw [← mul_pow]
    norm_num
  have hsum : ∑ x, w x * Y x ≤ K + 1 := by
    refine (Finset.sum_le_sum fun x _ => hpoint x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
    refine add_le_add ?_ htail1
    exact mul_le_of_le_one_left (Nat.cast_nonneg K) hw1
  have hKr : (K : ℝ) ≤ 6 * m * Real.sqrt p * T + Nat.log 2 R + 2 := by
    have h1 : (⌈6 * m * Real.sqrt p * T⌉₊ : ℝ) ≤ 6 * m * Real.sqrt p * T + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : K ≤ ⌈6 * m * Real.sqrt p * T⌉₊ + (Nat.log 2 R + 1) :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have h3 : (K : ℝ) ≤ (⌈6 * m * Real.sqrt p * T⌉₊ : ℝ) + ((Nat.log 2 R : ℝ) + 1) := by
      exact_mod_cast h2
    linarith
  rw [hL]
  linarith

end FreqAux

open FreqAux in
theorem FrequencyPiece_holds : FrequencyPiece := by
  intro hBP
  refine ⟨6, by norm_num, fun n m T a R hm hT haR hRn E => ?_⟩
  have hp : pat m 0 m E = (pl m).real E := by
    unfold pat
    congr 1
    ext y
    have e : part 0 m y = y := by
      funext t
      simp [part, t.2]
    change part 0 m y ∈ E ↔ y ∈ E
    rw [e]
  have hw : ∀ j, pat n (a + j * m) m E = (pl n).real {x | block (a + j * m) m x ∈ E} :=
    fun _ => rfl
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hR0 : R ≠ 0 := by
    have : 0 < T * m := Nat.mul_pos hT hm
    omega
  have hlog : (Nat.log 2 R : ℝ) + 3 ≤ 6 * Real.log (2 * R) := by
    have h1 : 2 ^ (Nat.log 2 R + 1) ≤ 2 * R := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hR0)
    have h2 : (2 : ℝ) ^ (Nat.log 2 R + 1) ≤ 2 * R := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    push_cast at h3
    have h4 := Real.log_two_gt_d9
    have h5 : (0 : ℝ) ≤ (Nat.log 2 R : ℝ) := Nat.cast_nonneg _
    nlinarith
  simp only [hw, hp]
  rw [div_le_iff₀ hT0, add_mul, div_mul_cancel₀ _ hT0.ne']
  refine (mean hBP n m T a R hm haR hRn E).trans ?_
  linarith

end ArwPaired

#print axioms ArwPaired.FrequencyPiece_holds
