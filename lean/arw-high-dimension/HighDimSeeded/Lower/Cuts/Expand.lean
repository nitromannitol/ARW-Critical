/-
Cut of the row `ExpandPiece` (o.376-389). The iteration of the rules is proved here.
  `FirstStmt`     the first release has a signed error
  `DomShellStmt`  tree domination and the shell bound: the later errors sum to `O(𝒵)`
  `DomSumStmt`    tree domination: one slot sums to a sum over the torus
  `VisMonoStmt`   a term with a hit is at most the ordinary visit probability
  `FreeStmt`      (in `Rules`)
`expandPiece_of_cut` proves `ExpandPiece`.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Rules

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- o.384-386: the first release, `s/2 𝒵 ≤ error ≤ 𝒵` root by root. -/
def FirstStmt : Prop :=
  R1ExactStmt → Interp1Stmt → SignPiece →
    ∀ lam : ℝ, 0 < lam → ∀ b₀ : ℕ, 2 ≤ b₀ → ∀ p₀ : ℝ, 0 < p₀ → ∃ d₀ : ℕ, Large d₀ fun d n =>
      ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (α : Torus d n →₀ ℕ) (v : Torus d n),
        let r := sOf lam + z * tauOf d
        let err := Lf lam r p α ∅ ∅ {v} -
          ∑ t' : Term d n, K1 lam r p b₀ (∅, ∅, {v}) v t' * Lt lam r p α t'
        sOf lam / 2 * Zj lam r p α b₀ v v ≤ err ∧ err ≤ Zj lam r p α b₀ v v

/-- o.385 with `rel:eq:shell`: two slots, weighted by the late probabilities. -/
def DomShellStmt : Prop :=
  ShellStmt → ∀ lam : ℝ, 0 < lam → ∀ b₀ : ℕ, ∀ p₀ : ℝ, 0 < p₀ → ∀ Ts : List Shape,
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, Large d₀ fun d n => ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 →
      ∀ (α : Torus d n →₀ ℕ) (C : ℝ) (Φ : Torus d n → Term d n → ℝ), 0 ≤ C →
        (∀ v, Dom C Ts v (Φ v)) →
          let r := sOf lam + z * tauOf d
          (∑ v : Torus d n, ∑ t : Term d n, |Φ v t| *
              ∑ j ∈ t.1 ∪ t.2.2, ∑ x ∈ t.1 ∪ t.2.2, Zj lam r p α b₀ j x)
            ≤ K * C * Zbar lam r p α b₀

/-- o.386-387: summing over the root puts a vertex of the tree under counting measure. -/
def DomSumStmt : Prop :=
  ∀ Ts : List Shape, ∃ K : ℝ, 0 ≤ K ∧ ∀ (d n : ℕ), 0 < d → ∀ (C : ℝ)
    (Φ : Torus d n → Term d n → ℝ) (f : Torus d n → ℝ), 0 ≤ C → (∀ x, 0 ≤ f x) →
      (∀ v, Dom C Ts v (Φ v)) →
        (∑ v : Torus d n, ∑ t : Term d n, |Φ v t| * ∑ i ∈ t.1, f i) ≤ K * C * ∑ x, f x

/-- Holding more sites visits fewer. -/
def VisMonoStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Torus d n →₀ ℕ) (t : Term d n), Wf t → t.2.1.Nonempty →
      |Lt lam r p α t| ≤ ∑ i ∈ t.1, Qf lam r p α {i}

/-! ## Assembly -/

private lemma large_and {a b : ℕ} {P Q : ℕ → ℕ → Prop} (hP : Large a P) (hQ : Large b Q) :
    Large (max a b) fun d n => P d n ∧ Q d n := by
  intro d hd
  obtain ⟨m, hm⟩ := hP d ((le_max_left _ _).trans hd)
  obtain ⟨k, hk⟩ := hQ d ((le_max_right _ _).trans hd)
  exact ⟨max m k, fun n hn =>
    ⟨hm n ((le_max_left _ _).trans hn), hk n ((le_max_right _ _).trans hn)⟩⟩

private lemma large_all (s : Finset ℕ) (a : ℕ → ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (h : ∀ i, Large (a i) (P i)) : Large (s.sup a) fun d n => ∀ i ∈ s, P i d n := by
  intro d hd
  have h1 : ∀ i, ∃ m : ℕ, i ∈ s → ∀ n, m ≤ n → P i d n := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨m, hm⟩ := h i d ((Finset.le_sup hi).trans hd)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun hi' => absurd hi' hi⟩
  choose m hm using h1
  exact ⟨s.sup m, fun n hn i hi => hm i hi n ((Finset.le_sup hi).trans hn)⟩

/-- The tree with the root only, in the centred slot. -/
private def rootShape : Shape where
  k := 0
  par := Fin.elim0
  earlier := fun i => i.elim0
  S := ∅
  F := ∅
  C := {0}

private lemma dom_mono {d n : ℕ} {C C' : ℝ} {Ts : List Shape} {v : Torus d n}
    {Φ : Term d n → ℝ} (h : Dom C Ts v Φ) (hC : C ≤ C') : Dom C' Ts v Φ := by
  intro t
  refine (h t).trans (mul_le_mul_of_nonneg_right hC ?_)
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
  positivity

private lemma dom_card {d n : ℕ} {C : ℝ} {Ts : List Shape} {v : Torus d n} {Φ : Term d n → ℝ}
    (h : Dom C Ts v Φ) (t : Term d n) (ht : Φ t ≠ 0) :
    t.1.card ≤ (Ts.map fun T => T.k + 1).sum ∧ t.2.2.card ≤ (Ts.map fun T => T.k + 1).sum := by
  have h1 : (Ts.map fun T =>
      ((Finset.univ.filter fun e : Fin T.k → Fin d × Bool => T.term v e = t).card : ℝ) /
        (2 * d : ℝ) ^ T.k).sum ≠ 0 := by
    intro h0
    have := h t
    rw [h0, mul_zero] at this
    exact ht (abs_nonpos_iff.1 this)
  obtain ⟨x, hx, hx0⟩ := List.exists_mem_ne_zero_of_sum_ne_zero h1
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
  have h2 : (Finset.univ.filter fun e : Fin T.k → Fin d × Bool => T.term v e = t).Nonempty := by
    rw [← Finset.card_ne_zero]
    intro h0
    apply hx0
    rw [h0]
    simp
  obtain ⟨e, he⟩ := h2
  have h3 : T.term v e = t := (Finset.mem_filter.1 he).2
  have h4 : T.k + 1 ≤ (Ts.map fun T => T.k + 1).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hT)
  have h5 : ∀ s : Finset (Fin (T.k + 1)),
      (s.image fun i => T.pos v e i.val).card ≤ (Ts.map fun T => T.k + 1).sum := by
    intro s
    refine Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_)
    rw [Fintype.card_fin]
    exact h4
  subst h3
  exact ⟨h5 _, h5 _⟩

private lemma coefM_zero {d n : ℕ} (lam r p : ℝ)
    (G : Finset (Torus d n) → KEnvV (Torus d n) d → ℝ) (F' C' : Finset (Torus d n))
    (h : ∀ E ⊆ F', ∀ κ, G E κ = 0) : coefM lam r p G F' C' = 0 := by
  unfold coefM
  rw [Finset.sum_eq_zero, zero_div]
  intro E hE
  simp [h E (Finset.mem_powerset.1 hE)]

private lemma K1_hit {d n : ℕ} {lam r p : ℝ} {b₀ : ℕ} {t t' : Term d n} {j : Torus d n}
    (h : K1 lam r p b₀ t j t' ≠ 0) : j ∈ t'.2.1 := by
  by_contra hj
  apply h
  unfold K1
  split
  · refine coefM_zero _ _ _ _ _ _ fun E hE κ => ?_
    unfold G1
    rw [ite_eq_right fun hjE => hj (hE hjE)]
  · rfl

private lemma K2_hit {d n : ℕ} {lam r p : ℝ} {b₀ : ℕ} {t t' : Term d n} {j : Torus d n}
    (h : K2 lam r p b₀ t j t' ≠ 0) : j ∈ t'.2.1 := by
  by_contra hj
  apply h
  unfold K2
  split
  · refine coefM_zero _ _ _ _ _ _ fun E hE κ => ?_
    unfold G2
    rw [ite_eq_right fun hjE => hj (hE hjE)]
  · rfl

/-- After a release step there is a required hit. -/
private lemma Phi_hit {d n : ℕ} (lam r p : ℝ) (b₀ : ℕ) (v : Torus d n) (k : ℕ) (hk : 1 ≤ k)
    (t' : Term d n) (h : Phi lam r p b₀ v k t' ≠ 0) : t'.2.1.Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Phi] at h
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hN : Next lam r p b₀ t t' ≠ 0 := right_ne_zero_of_mul ht
  unfold Next at hN
  split at hN
  · have h2 : (∑ j ∈ t.2.2, K1 lam r p b₀ t j t') ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hN
      exact hN rfl
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    exact ⟨j, K1_hit hj⟩
  · obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
    exact ⟨x.2.2, K2_hit (right_ne_zero_of_mul hx)⟩

/-- One step of the iteration: ordinary visit terms, the next terms, and the error. -/
private lemma step_identity {d n : ℕ} (lam r p : ℝ) (b₀ : ℕ) (α : Torus d n →₀ ℕ)
    (v : Torus d n) (k : ℕ) :
    ∑ t : Term d n, Phi lam r p b₀ v k t * Lt lam r p α t
      = (∑ A : Finset (Torus d n), aC lam r p b₀ v k A * Qf lam r p α A)
        + ∑ t : Term d n, Phi lam r p b₀ v (k + 1) t * Lt lam r p α t
        + ∑ t : Term d n, Phi lam r p b₀ v k t *
            (Lt lam r p α t - (if t.2.2 = ∅ then Qf lam r p α t.2.1 else 0) -
              ∑ t' : Term d n, Next lam r p b₀ t t' * Lt lam r p α t') := by
  have h1 : (∑ A : Finset (Torus d n), aC lam r p b₀ v k A * Qf lam r p α A)
      = ∑ t : Term d n, Phi lam r p b₀ v k t *
          (if t.2.2 = ∅ then Qf lam r p α t.2.1 else 0) := by
    unfold aC
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.2.2 = ∅
    · simp [h, ite_mul]
    · simp [h]
  have h2 : ∑ t : Term d n, Phi lam r p b₀ v (k + 1) t * Lt lam r p α t
      = ∑ t : Term d n, Phi lam r p b₀ v k t *
          ∑ t' : Term d n, Next lam r p b₀ t t' * Lt lam r p α t' := by
    simp only [Phi, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem expandPiece_of_cut (first : FirstStmt) (shell : DomShellStmt) (dsum : DomSumStmt)
    (mono : VisMonoStmt) (free : FreeStmt) : ExpandPiece := by
  intro _ _ rules sign r1ex i1 step _ shl lam hlam q hq p₀ hp₀
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  -- the tree domination after `k` release steps
  have tree : ∀ k : ℕ, ∃ (C : ℝ) (Ts : List Shape) (d₀ : ℕ), Large d₀ fun d n =>
      0 < d ∧ ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ v : Torus d n,
        (∀ t, Phi lam (sOf lam + z * tauOf d) p (2 * q) v k t ≠ 0 → Wf t) ∧
        Dom (C * tauOf d ^ k) Ts v (Phi lam (sOf lam + z * tauOf d) p (2 * q) v k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, [rootShape], 1, fun d hd => ⟨0, fun n _ => ⟨hd, fun z p _ _ v => ?_⟩⟩⟩
      constructor
      · intro t ht
        simp only [Phi] at ht
        split at ht
        · rename_i h
          subst h
          exact ⟨Finset.empty_subset _, Finset.disjoint_empty_right _⟩
        · exact absurd rfl ht
      · intro t
        simp only [Phi, pow_zero, mul_one, one_mul, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        split
        · rename_i h
          have h1 : (Finset.univ.filter fun e : Fin rootShape.k → Fin d × Bool =>
              rootShape.term v e = t) = Finset.univ := by
            refine Finset.filter_true_of_mem fun e _ => ?_
            rw [h]
            have hp : rootShape.pos v e 0 = v := by rw [Shape.pos]
            simp [Shape.term, rootShape] at hp ⊢
            exact hp
          have : IsEmpty (Fin rootShape.k) := inferInstanceAs (IsEmpty (Fin 0))
          rw [h1, Finset.card_univ, Fintype.card_unique]
          simp [rootShape]
        · rw [abs_zero]
          positivity
    | succ k ih =>
      obtain ⟨C, Ts, d₀, h⟩ := ih
      obtain ⟨C', Ts', hs⟩ := step lam hlam (2 * q) C Ts
      obtain ⟨d₁, h'⟩ := hs p₀ hp₀
      refine ⟨C', Ts', max d₀ d₁, fun d hd => ?_⟩
      obtain ⟨m, hm⟩ := large_and h h' d hd
      refine ⟨m, fun n hn => ?_⟩
      obtain ⟨⟨hd1, ha⟩, hb⟩ := hm n hn
      refine ⟨hd1, fun z p hz hp v => ?_⟩
      have hτ : 0 < tauOf d := by
        unfold tauOf
        have : (0 : ℝ) < d := by exact_mod_cast hd1
        positivity
      set r := sOf lam + z * tauOf d with hr
      set τk := tauOf d ^ k with hτk
      have hτk0 : 0 < τk := pow_pos hτ k
      obtain ⟨hwf, hdom⟩ := ha z p hz hp v
      have e1 : ∀ t' : Term d n,
          (∑ t : Term d n, Phi lam r p (2 * q) v k t / τk * Next lam r p (2 * q) t t')
            = Phi lam r p (2 * q) v (k + 1) t' / τk := by
        intro t'
        rw [Phi, Finset.sum_div]
        exact Finset.sum_congr rfl fun t _ => by ring
      have hb' := hb z p hz hp v (fun t => Phi lam r p (2 * q) v k t / τk)
        (fun t ht => hwf t fun h0 => ht (by rw [h0, zero_div])) (fun t => by
          rw [abs_div, abs_of_pos hτk0, div_le_iff₀ hτk0]
          refine (hdom t).trans (le_of_eq ?_)
          ring)
      dsimp only at hb'
      rw [← hr] at hb'
      constructor
      · intro t ht
        refine hb'.1 t ?_
        rw [e1]
        exact div_ne_zero ht hτk0.ne'
      · intro t
        have := hb'.2 t
        dsimp only at this
        rw [e1, abs_div, abs_of_pos hτk0, div_le_iff₀ hτk0] at this
        refine this.trans (le_of_eq ?_)
        rw [pow_succ, ← hτk]
        ring
  choose Ck Tk dk htree using tree
  set M := ∑ k ∈ Finset.range (q + 1), ((Tk k).map fun T => T.k + 1).sum with hM
  obtain ⟨CR, dR, hR⟩ := rules (lam := lam) hlam (2 * q) M (by omega) p₀ hp₀
  obtain ⟨Kf, kf, hf⟩ := free M
  have sh : ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∃ d₀ : ℕ, Large d₀ fun d n => ∀ z p : ℝ, |z| ≤ 2 →
      p ∈ Set.Ico p₀ 1 → ∀ (α : Torus d n →₀ ℕ) (C : ℝ) (Φ : Torus d n → Term d n → ℝ), 0 ≤ C →
        (∀ v, Dom C (Tk k) v (Φ v)) →
          let r := sOf lam + z * tauOf d
          (∑ v : Torus d n, ∑ t : Term d n, |Φ v t| *
              ∑ j ∈ t.1 ∪ t.2.2, ∑ x ∈ t.1 ∪ t.2.2, Zj lam r p α (2 * q) j x)
            ≤ K * C * Zbar lam r p α (2 * q) :=
    fun k => shell shl lam hlam (2 * q) p₀ hp₀ (Tk k)
  choose Ks ks ds hsh using sh
  obtain ⟨Kq, kq, hsum⟩ := dsum (Tk q)
  obtain ⟨dF, hF⟩ := first r1ex i1 sign lam hlam (2 * q) (by omega) p₀ hp₀
  obtain ⟨d₁, h₁⟩ := shift_mem hlam
  set CR' := max CR 0 * (1 + Kf) with hCR'
  have hCR0 : 0 ≤ CR' := mul_nonneg (le_max_right _ _) (by linarith)
  set B := ∑ k ∈ Finset.Ico 1 q, CR' * (Ks k * max (Ck k) 0) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ =>
    mul_nonneg hCR0 (mul_nonneg (ks k) (le_max_right _ _))
  set Cq := Kq * max (Ck q) 0 with hCq
  set dB := ⌈4 * (B + 1) / sOf lam⌉₊ + 1 with hdB
  refine ⟨Cq + 2, sOf lam / 4, by have := mul_nonneg kq (le_max_right (Ck q) 0); linarith,
    by linarith, ?_⟩
  have hall := large_and (large_all (Finset.range (q + 1)) dk _ htree)
    (large_and (large_all (Finset.range (q + 1)) ds _ hsh) (large_and hR hF))
  refine ⟨max (max (max ((Finset.range (q + 1)).sup dk)
    (max ((Finset.range (q + 1)).sup ds) (max dR dF))) d₁) dB, fun d hd => ?_⟩
  have hdB' : dB ≤ d := (le_max_right _ _).trans hd
  have hd' := (le_max_left _ _).trans hd
  obtain ⟨hd1, hr⟩ := h₁ d ((le_max_right _ _).trans hd')
  obtain ⟨m, hm⟩ := hall d ((le_max_left _ _).trans hd')
  refine ⟨m, fun n hn z p hz hp α => ?_⟩
  obtain ⟨htr, hshl, hRn, hFn⟩ := hm n hn
  dsimp only
  set τ := tauOf d with hτdef
  set r := sOf lam + z * τ with hrdef
  have hτ0 : 0 < τ := by
    rw [hτdef]
    unfold tauOf
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    positivity
  have hτ1 : τ ≤ 1 := by
    rw [hτdef]
    unfold tauOf
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    rw [div_le_one (by positivity)]
    linarith
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := hr z hz
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr01.1.le, hr01.2.le⟩
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have hBτ : B * τ ≤ sOf lam / 4 := by
    have h2 : 4 * (B + 1) / sOf lam ≤ (d : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (Nat.le_succ _).trans hdB'
    have h3 : (0 : ℝ) < d := by exact_mod_cast hd1
    have h4 : τ ≤ 1 / d := by
      rw [hτdef]
      unfold tauOf
      exact one_div_le_one_div_of_le h3 (by linarith)
    have h5 : 4 * (B + 1) ≤ (d : ℝ) * sOf lam := (div_le_iff₀ hs0).1 h2
    refine (mul_le_mul_of_nonneg_left h4 hB0).trans ?_
    rw [mul_one_div, div_le_iff₀ h3]
    linarith [mul_comm (d : ℝ) (sOf lam)]
  set err : Term d n → ℝ := fun t =>
    Lt lam r p α t - (if t.2.2 = ∅ then Qf lam r p α t.2.1 else 0) -
      ∑ t' : Term d n, Next lam r p (2 * q) t t' * Lt lam r p α t' with herr
  set V : Torus d n → ℕ → ℝ := fun v k =>
    ∑ t : Term d n, Phi lam r p (2 * q) v k t * Lt lam r p α t with hV
  set R : Torus d n → ℕ → ℝ := fun v k =>
    ∑ t : Term d n, Phi lam r p (2 * q) v k t * err t with hRdef
  set Qk : Torus d n → ℕ → ℝ := fun v k =>
    ∑ A : Finset (Torus d n), aC lam r p (2 * q) v k A * Qf lam r p α A with hQk
  have tel : ∀ v : Torus d n, ∀ m : ℕ,
      V v 0 = (∑ k ∈ Finset.range m, (Qk v k + R v k)) + V v m := by
    intro v m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := step_identity lam r p (2 * q) α v m
      rw [ih, Finset.sum_range_succ]
      have h' : V v m = Qk v m + V v (m + 1) + R v m := h
      rw [h']
      ring
  have hV0 : ∀ v : Torus d n, V v 0 = Lf lam r p α ∅ ∅ {v} := by
    intro v
    simp only [hV, Phi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have hU : Usum lam r p α
      = (∑ v : Torus d n, ∑ k ∈ Finset.range q, Qk v k)
        + (∑ v : Torus d n, ∑ k ∈ Finset.range q, R v k) + ∑ v : Torus d n, V v q := by
    unfold Usum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hV0 v, tel v q, Finset.sum_add_distrib]
  have hcQ : (∑ A : Finset (Torus d n), cT lam r p q A * Qf lam r p α A)
      = ∑ v : Torus d n, ∑ k ∈ Finset.range q, Qk v k := by
    unfold cT
    simp only [Finset.sum_mul, hQk]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
  have hR0 : ∀ v : Torus d n, R v 0 = Lf lam r p α ∅ ∅ {v} -
      ∑ t' : Term d n, K1 lam r p (2 * q) (∅, ∅, {v}) v t' * Lt lam r p α t' := by
    intro v
    simp only [hRdef, Phi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, herr]
    rw [ite_eq_right (Finset.singleton_ne_empty v), sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun t' _ => ?_
    unfold Next
    rw [ite_eq_left (Finset.singleton_nonempty v)]
    simp
  have hZbar0 : 0 ≤ Zbar lam r p α (2 * q) := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hT0 : 0 ≤ Tsum lam r p α := by
    refine Finset.sum_nonneg fun x _ => integral_nonneg fun κ => ?_
    refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (by simp)
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  -- the first release
  have hfirst : sOf lam / 2 * Zbar lam r p α (2 * q) ≤ (∑ v : Torus d n, R v 0) ∧
      (∑ v : Torus d n, R v 0) ≤ Zbar lam r p α (2 * q) := by
    unfold Zbar
    rw [Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun v _ => ?_
      rw [hR0 v]
      exact (hFn z p hz hp α v).1
    · refine Finset.sum_le_sum fun v _ => ?_
      rw [hR0 v]
      exact (hFn z p hz hp α v).2
  -- the later releases
  have htk : ∀ k, k ∈ Finset.range (q + 1) → ∀ v : Torus d n,
      (∀ t, Phi lam r p (2 * q) v k t ≠ 0 → Wf t) ∧
      Dom (max (Ck k) 0 * τ ^ k) (Tk k) v (Phi lam r p (2 * q) v k) := by
    intro k hk v
    obtain ⟨h1, h2⟩ := (htr k hk).2 z p hz hp v
    exact ⟨h1, dom_mono h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have hlater : |∑ v : Torus d n, ∑ k ∈ Finset.Ico 1 q, R v k|
      ≤ B * τ * Zbar lam r p α (2 * q) := by
    rw [Finset.sum_comm, hB, Finset.sum_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    obtain ⟨hk1, hkq⟩ := Finset.mem_Ico.1 hk
    have hkr : k ∈ Finset.range (q + 1) := Finset.mem_range.2 (by omega)
    set W : Term d n → ℝ := fun t =>
      ∑ j ∈ t.1 ∪ t.2.2, ∑ x ∈ t.1 ∪ t.2.2, Zj lam r p α (2 * q) j x with hW
    have hW0 : ∀ t, 0 ≤ W t := fun t =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg
    have herrW : ∀ v : Torus d n, ∀ t, Phi lam r p (2 * q) v k t ≠ 0 → |err t| ≤ CR' * W t := by
      intro v t ht
      obtain ⟨hwf, hdom⟩ := htk k hkr v
      have hW' := hwf t ht
      have hFne := Phi_hit lam r p (2 * q) v k hk1 t ht
      have hcard := dom_card hdom t ht
      have hle : ((Tk k).map fun T => T.k + 1).sum ≤ M :=
        Finset.single_le_sum (f := fun k => ((Tk k).map fun T => T.k + 1).sum)
          (fun _ _ => Nat.zero_le _) hkr
      have hrl := hRn z p hz hp α t hW' (hcard.1.trans hle) (hcard.2.trans hle)
      dsimp only at hrl
      simp only [← hrdef] at hrl
      have hFS : t.2.1 ⊆ t.1 := hW'.1
      by_cases hC : t.2.2 = ∅
      · have h2 := hrl.2 hC hFne
        have h3 : err t = Lt lam r p α t - (Qf lam r p α t.2.1 +
            ∑ t' : Term d n, Next lam r p (2 * q) t t' * Lt lam r p α t') := by
          simp only [herr]
          rw [ite_eq_left hC]
          ring
        rw [h3]
        obtain ⟨hsupp, hsm⟩ := hf d n t.1 t.2.1 hFS (hcard.1.trans hle)
        have h4 : (∑ y : Rel d n, |freeC t.1 t.2.1 y| *
            ∑ x ∈ y.2.1, Zj lam r p α (2 * q) y.2.2 x) ≤ Kf * W t := by
          refine (Finset.sum_le_sum (g := fun y => |freeC t.1 t.2.1 y| * W t)
            fun y _ => ?_).trans ?_
          · by_cases hy : freeC t.1 t.2.1 y = 0
            · rw [hy]
              simp
            obtain ⟨hy1, hy2, hy3, -⟩ := hsupp y hy
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hj : y.2.2 ∈ t.1 ∪ t.2.2 := Finset.mem_union_left _ (hy1 hy3)
            refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg
              (s := t.1 ∪ t.2.2) fun x _ => (measureReal_nonneg :
                0 ≤ Zj lam r p α (2 * q) j x)) hj)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              ((hy2.trans hy1).trans Finset.subset_union_left)
              fun _ _ _ => measureReal_nonneg
          · rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right hsm (hW0 t)
        have h5 : 0 ≤ ∑ y : Rel d n, |freeC t.1 t.2.1 y| *
            ∑ x ∈ y.2.1, Zj lam r p α (2 * q) y.2.2 x :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
        refine h2.trans ((mul_le_mul_of_nonneg_right (le_max_left CR 0) h5).trans
          ((mul_le_mul_of_nonneg_left h4 (le_max_right CR 0)).trans ?_))
        rw [hCR']
        have : 0 ≤ max CR 0 * W t := mul_nonneg (le_max_right _ _) (hW0 t)
        linarith
      · have hC' : t.2.2.Nonempty := Finset.nonempty_iff_ne_empty.2 hC
        have h2 := hrl.1 hC'
        have h3 : err t = Lt lam r p α t -
            ∑ t' : Term d n, Next lam r p (2 * q) t t' * Lt lam r p α t' := by
          simp only [herr]
          rw [ite_eq_right hC, sub_zero]
        rw [h3]
        have hc : (1 : ℝ) ≤ t.2.2.card := by exact_mod_cast hC'.card_pos
        have h5 : 0 ≤ ∑ j ∈ t.2.2, ∑ x ∈ t.2.1 ∪ t.2.2, Zj lam r p α (2 * q) j x :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg
        have h4 : (∑ j ∈ t.2.2, ∑ x ∈ t.2.1 ∪ t.2.2, Zj lam r p α (2 * q) j x) ≤ W t := by
          refine (Finset.sum_le_sum (g := fun j => ∑ x ∈ t.1 ∪ t.2.2, Zj lam r p α (2 * q) j x)
            fun j _ => ?_).trans ?_
          · exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.union_subset_union_left hFS) fun _ _ _ => measureReal_nonneg
          · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
              fun _ _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg
        refine h2.trans ?_
        rw [mul_div_assoc]
        refine (mul_le_mul_of_nonneg_right (le_max_left CR 0)
          (div_nonneg h5 (Nat.cast_nonneg _))).trans
          ((mul_le_mul_of_nonneg_left ((div_le_self h5 hc).trans h4) (le_max_right CR 0)).trans ?_)
        rw [hCR']
        have : 0 ≤ max CR 0 * Kf * W t :=
          mul_nonneg (mul_nonneg (le_max_right _ _) kf) (hW0 t)
        linarith
    have h1 : |∑ v : Torus d n, R v k|
        ≤ CR' * ∑ v : Torus d n, ∑ t : Term d n, |Phi lam r p (2 * q) v k t| * W t := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      by_cases ht : Phi lam r p (2 * q) v k t = 0
      · rw [ht]
        simp
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (herrW v t ht) (abs_nonneg _)).trans (le_of_eq ?_)
      ring
    have h2 := hshl k hkr z p hz hp α (max (Ck k) 0 * τ ^ k)
      (fun v => Phi lam r p (2 * q) v k) (mul_nonneg (le_max_right _ _) (by positivity))
      (fun v => (htk k hkr v).2)
    dsimp only at h2
    simp only [← hrdef] at h2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hCR0).trans ?_)
    have h3 : τ ^ k ≤ τ := by
      calc τ ^ k ≤ τ ^ 1 := pow_le_pow_of_le_one hτ0.le hτ1 hk1
        _ = τ := pow_one τ
    have h4 : 0 ≤ CR' * (Ks k * max (Ck k) 0) * Zbar lam r p α (2 * q) :=
      mul_nonneg (mul_nonneg hCR0 (mul_nonneg (ks k) (le_max_right _ _))) hZbar0
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    linear_combination h5
  -- the discarded terms
  have hlast : |∑ v : Torus d n, V v q| ≤ Cq * τ ^ q * Tsum lam r p α := by
    have hqr : q ∈ Finset.range (q + 1) := Finset.mem_range.2 (by omega)
    have h1 : |∑ v : Torus d n, V v q|
        ≤ ∑ v : Torus d n, ∑ t : Term d n, |Phi lam r p (2 * q) v q t| *
            ∑ i ∈ t.1, Qf lam r p α {i} := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      by_cases ht : Phi lam r p (2 * q) v q t = 0
      · rw [ht]
        simp
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (mono d n lam r p hd1 hlam hrI hp' α t
        ((htk q hqr v).1 t ht) (Phi_hit lam r p (2 * q) v q (by omega) t ht)) (abs_nonneg _)
    have hQ0 : ∀ x : Torus d n, 0 ≤ Qf lam r p α {x} := by
      intro x
      refine integral_nonneg fun κ => mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (by simp)
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h2 := hsum d n hd1 (max (Ck q) 0 * τ ^ q) (fun v => Phi lam r p (2 * q) v q)
      (fun x => Qf lam r p α {x}) (mul_nonneg (le_max_right _ _) (by positivity)) hQ0
      (fun v => (htk q hqr v).2)
    refine h1.trans (h2.trans (le_of_eq ?_))
    unfold Tsum
    rw [hCq]
    ring
  have hE : Usum lam r p α - ∑ A : Finset (Torus d n), cT lam r p q A * Qf lam r p α A
      = (∑ v : Torus d n, R v 0) + (∑ v : Torus d n, ∑ k ∈ Finset.Ico 1 q, R v k)
        + ∑ v : Torus d n, V v q := by
    have h1 : (∑ v : Torus d n, ∑ k ∈ Finset.range q, R v k)
        = (∑ v : Torus d n, R v 0) + ∑ v : Torus d n, ∑ k ∈ Finset.Ico 1 q, R v k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < q)]
    rw [hU, hcQ, h1]
    ring
  rw [hE]
  have hl := abs_le.1 hlater
  have hz' := abs_le.1 hlast
  have h6 := mul_le_mul_of_nonneg_right hBτ hZbar0
  have h7 : 0 ≤ τ ^ q * Tsum lam r p α := mul_nonneg (by positivity) hT0
  have h8 : 0 ≤ sOf lam * Zbar lam r p α (2 * q) := mul_nonneg hs0.le hZbar0
  have h9 : sOf lam * Zbar lam r p α (2 * q) ≤ 1 * Zbar lam r p α (2 * q) :=
    mul_le_mul_of_nonneg_right hs1.le hZbar0
  have hCq0 : 0 ≤ Cq := mul_nonneg kq (le_max_right _ _)
  have h10 : 0 ≤ Cq * Zbar lam r p α (2 * q) := mul_nonneg hCq0 hZbar0
  constructor
  · nlinarith [hfirst.1, hl.1, hz'.1]
  · nlinarith [hfirst.2, hl.2, hz'.2]

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.expandPiece_of_cut
