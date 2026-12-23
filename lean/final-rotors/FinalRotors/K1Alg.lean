/-
Symmetry in final rotors, the half error lemma, three statements of algebra: existence of the streams and of the
potentials on the midpoints, the change of the current at one vertex, and the grouping of the directions
in a ball of indices without marks. No estimate and no constant.
-/
import FinalRotors.K1
import FinalRotors.G1a0
import FinalRotors.X4a

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace K1Alg

/-! ### The streams and the potentials on the midpoints -/

lemma exists_stream {q m : Z2} (T : TorusFields q m) (hq : q ≠ 0) (k : Z2) :
    ∃ H : Z2 → ℝ, IsStream q (T.E0 k) H := by
  obtain ⟨hfin, hcard, -, -, hstream⟩ := torusBasics_holds q hq
  obtain ⟨H, hper, hgrad⟩ := hstream (T.E0 k) (T.E0_per k) (T.E0_div k) (T.E0_mean k)
  have hN : NN q ≠ 0 := by
    intro h
    apply hq
    have h0 : toC q = 0 := Complex.normSq_eq_zero.1 h
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [toC] at h1 h2
    funext i
    fin_cases i
    · exact h1
    · exact h2
  set c : ℝ := (∑ᶠ x ∈ fund q, H x) / NN q with hc
  refine ⟨fun f => H f - c, fun f z => by simp only [hper], fun i f => ?_, ?_⟩
  · have h := congrFun (congrFun hgrad i) f
    simp only [gradF] at h
    rw [← h]
    ring
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hfin, hcard, hc, finsum_mem_eq_finite_toFinset_sum _ hfin]
    field_simp
    ring

/-- The potential on vertices and midpoints: the midpoint `x + e_i/2` is read from `x`. -/
noncomputable def midPot {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (k ℓ : Z2) (p : Z2) : ℝ :=
  if p 0 % 2 = 1 then
    R.V k ℓ ![p 0 / 2, p 1 / 2] + halfStep T (R.Ta k ℓ ![p 0 / 2, p 1 / 2]) k ℓ ![p 0 / 2, p 1 / 2] 0
  else if p 1 % 2 = 1 then
    R.V k ℓ ![p 0 / 2, p 1 / 2] + halfStep T (R.Ta k ℓ ![p 0 / 2, p 1 / 2]) k ℓ ![p 0 / 2, p 1 / 2] 1
  else R.V k ℓ ![p 0 / 2, p 1 / 2]

lemma exists_mid {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (k ℓ : Z2) (h : Compatible k ℓ) :
    ∃ U : MidPos → ℝ, IsMid T R k ℓ U := by
  have half : ∀ (p x : Z2), p 0 / 2 = x 0 → p 1 / 2 = x 1 → (![p 0 / 2, p 1 / 2] : Z2) = x := by
    intro p x h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  -- the two forward directions
  have fwd0 : ∀ x : Z2, midPot T R k ℓ (2 • x + step 0)
      = R.V k ℓ x + halfStep T (R.Ta k ℓ x) k ℓ x 0 := by
    intro x
    have a : (2 • x + step 0 : Z2) 0 = 2 * x 0 + 1 := by simp [step]
    have b : (2 • x + step 0 : Z2) 1 = 2 * x 1 := by simp [step]
    have e := half (2 • x + step 0) x (by omega) (by omega)
    have c : (2 • x + step 0 : Z2) 0 % 2 = 1 := by omega
    unfold midPot
    rw [if_pos c, e]
  have fwd1 : ∀ x : Z2, midPot T R k ℓ (2 • x + step 1)
      = R.V k ℓ x + halfStep T (R.Ta k ℓ x) k ℓ x 1 := by
    intro x
    have a : (2 • x + step 1 : Z2) 0 = 2 * x 0 := by simp [step]
    have b : (2 • x + step 1 : Z2) 1 = 2 * x 1 + 1 := by simp [step]
    have e := half (2 • x + step 1) x (by omega) (by omega)
    have c : ¬ (2 • x + step 1 : Z2) 0 % 2 = 1 := by omega
    have c' : (2 • x + step 1 : Z2) 1 % 2 = 1 := by omega
    unfold midPot
    rw [if_neg c, if_pos c', e]
  refine ⟨fun p => midPot T R k ℓ p.1, fun x => ?_, fun x d => ?_⟩
  · have a : (2 • x : Z2) 0 = 2 * x 0 := by simp
    have b : (2 • x : Z2) 1 = 2 * x 1 := by simp
    have e := half (2 • x) x (by omega) (by omega)
    have c : ¬ (2 • x : Z2) 0 % 2 = 1 := by omega
    have c' : ¬ (2 • x : Z2) 1 % 2 = 1 := by omega
    change midPot T R k ℓ (2 • x) = _
    unfold midPot
    rw [if_neg c, if_neg c', e]
  · change midPot T R k ℓ (2 • x + step d) = _
    have back : ∀ (d0 d1 : Fin 4), d0 + 2 = d1 → d1 + 2 = d0 → step d1 = -step d0 →
        (∀ y : Z2, midPot T R k ℓ (2 • y + step d0) = R.V k ℓ y + halfStep T (R.Ta k ℓ y) k ℓ y d0) →
        midPot T R k ℓ (2 • x + step d1) = R.V k ℓ x + halfStep T (R.Ta k ℓ x) k ℓ x d1 := by
      intro d0 d1 h01 h10 hs hf
      have e : (2 • x + step d1 : Z2) = 2 • (x + step d1) + step d0 := by
        rw [hs]
        module
      rw [e, hf]
      have g := R.grad k ℓ h x d1
      rw [h10] at g
      exact g.symm
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by revert d; decide) with rfl | rfl | rfl | rfl
    · exact fwd0 x
    · exact fwd1 x
    · exact back 0 2 (by decide) (by decide) (by decide) fwd0
    · exact back 1 3 (by decide) (by decide) (by decide) fwd1

/-! ### The change of the current at one vertex -/

/-- A unit flow along one simple cycle leaves a vertex by nothing, or by one edge out and one edge in. -/
lemma flow_turn {q h : Z2} (c : TorusCycle q h) (y : Z2) :
    (fun d => stepVal c.flow y d) = 0 ∨ UnitTurn (fun d => stepVal c.flow y d) := by
  classical
  have inj : ∀ a b : ℕ, a < c.len → b < c.len → (c.x a : X4a.V q) = c.x b → a = b := by
    intro a b ha hb e
    exact c.simple a b ha hb (X4a.mk_eq_iff.1 e)
  have wrap : (c.x c.len : X4a.V q) = c.x 0 := by
    refine X4a.mk_eq_iff.2 ⟨h, ?_⟩
    have := c.winding 0
    rwa [Nat.zero_add] at this
  by_cases hv : ∃ n, n < c.len ∧ (c.x n : X4a.V q) = y
  · obtain ⟨n0, hn0, e0⟩ := hv
    -- the passage that arrives
    obtain ⟨m0, hm0, f0, huniq⟩ : ∃ m0, m0 < c.len ∧ (c.x (m0 + 1) : X4a.V q) = y ∧
        ∀ n, n < c.len → (c.x (n + 1) : X4a.V q) = y → n = m0 := by
      have key : ∀ n, n < c.len → (c.x (n + 1) : X4a.V q) = y →
          (n + 1 < c.len ∧ n + 1 = n0) ∨ (n + 1 = c.len ∧ n0 = 0) := by
        intro n hn e
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn) with hlt | heq
        · exact Or.inl ⟨hlt, inj _ _ hlt hn0 (e.trans e0.symm)⟩
        · refine Or.inr ⟨heq, inj _ _ hn0 c.pos ?_⟩
          rw [e0, ← e, show n + 1 = c.len from heq, wrap]
      by_cases h0 : n0 = 0
      · refine ⟨c.len - 1, by have := c.pos; omega, ?_, fun n hn e => ?_⟩
        · rw [show c.len - 1 + 1 = c.len by have := c.pos; omega, wrap, ← h0]
          exact e0
        · rcases key n hn e with ⟨-, k⟩ | ⟨k, -⟩ <;> omega
      · refine ⟨n0 - 1, by omega, ?_, fun n hn e => ?_⟩
        · rw [show n0 - 1 + 1 = n0 by omega]
          exact e0
        · rcases key n hn e with ⟨-, k⟩ | ⟨-, k⟩ <;> omega
    have val : ∀ d : Fin 4, stepVal c.flow y d
        = (if d = c.d n0 then (1 : ℝ) else 0) - (if d = c.d m0 + 2 then 1 else 0) := by
      intro d
      rw [X4a.stepVal_flow, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single n0]
        · have : ((c.x n0 : X4a.V q) = y ∧ c.d n0 = d) ↔ d = c.d n0 :=
            ⟨fun a => a.2.symm, fun a => ⟨e0, a.symm⟩⟩
          simp only [this]
        · intro n hn hne
          exact if_neg fun a => hne (inj _ _ (Finset.mem_range.1 hn) hn0 (a.1.trans e0.symm))
        · exact fun a => absurd (Finset.mem_range.2 hn0) a
      · rw [Finset.sum_eq_single m0]
        · have two : ∀ a b : Fin 4, a = b + 2 ↔ b = a + 2 := by decide
          have : ((c.x (m0 + 1) : X4a.V q) = y ∧ c.d m0 = d + 2) ↔ d = c.d m0 + 2 :=
            ⟨fun a => (two _ _).1 a.2, fun a => ⟨f0, (two _ _).1 a⟩⟩
          simp only [this]
        · intro n hn hne
          exact if_neg fun a => hne (huniq n (Finset.mem_range.1 hn) a.1)
        · exact fun a => absurd (Finset.mem_range.2 hm0) a
    by_cases hab : c.d n0 = c.d m0 + 2
    · left
      funext d
      rw [val, hab, sub_self]
      rfl
    · right
      refine ⟨c.d n0, c.d m0 + 2, hab, ?_, ?_, fun i h1 h2 => ?_⟩
      · simp only [val, if_true, if_neg hab, sub_zero]
      · simp only [val, if_neg (Ne.symm hab), if_true, zero_sub]
      · simp only [val, if_neg h1, if_neg h2, sub_zero]
  · left
    funext d
    rw [X4a.stepVal_flow]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn' := Finset.mem_range.1 hn
    have h1 : ¬ ((c.x n : X4a.V q) = y ∧ c.d n = d) := fun a => hv ⟨n, hn', a.1⟩
    have h2 : ¬ ((c.x (n + 1) : X4a.V q) = y ∧ c.d n = d + 2) := by
      rintro ⟨a, -⟩
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn') with hlt | heq
      · exact hv ⟨n + 1, hlt, a⟩
      · refine hv ⟨0, c.pos, ?_⟩
        rw [← wrap, ← show n + 1 = c.len from heq]
        exact a
    rw [if_neg h1, if_neg h2, sub_zero]

lemma unitTurn_neg {C : Fin 4 → ℝ} (h : C = 0 ∨ UnitTurn C) : -C = 0 ∨ UnitTurn (-C) := by
  rcases h with rfl | ⟨d, d', hne, h1, h2, h3⟩
  · exact Or.inl neg_zero
  · refine Or.inr ⟨d', d, hne.symm, ?_, ?_, fun i a b => ?_⟩
    · simp [h2]
    · simp [h1]
    · simp [h3 i b a]

lemma vertex_change {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (x k : Z2) (j : Fin 2) :
    let C := fun d => stepVal (T.E ζ (k + unitStep j)) x d - stepVal (T.E ζ k) x d
    C = 0 ∨ UnitTurn C := by
  intro C
  obtain ⟨cyc, hcyc⟩ := T.unit_E k j
  have hE : T.E ζ (k + unitStep j) = fun i y => T.E ζ k i y + cyc.flow i y := by
    funext i y
    have h := hcyc i y
    have hc : toC (k + unitStep j) = toC k + toC (unitStep j) := by
      apply Complex.ext <;> simp [toC]
    have hf : constField ((ζ - toC (k + unitStep j)) / (starRingEnd ℂ) (toC q)) i y
        = constField ((ζ - toC k) / (starRingEnd ℂ) (toC q)) i y
          + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i y := by
      have e : (ζ - toC (k + unitStep j)) / (starRingEnd ℂ) (toC q)
          = (ζ - toC k) / (starRingEnd ℂ) (toC q) + -(toC (unitStep j)) / (starRingEnd ℂ) (toC q) := by
        rw [hc]
        ring
      rw [e]
      unfold constField
      split_ifs <;> simp
    unfold TorusFields.E
    rw [hf]
    linarith
  have hC : C = fun d => stepVal cyc.flow x d := by
    funext d
    change stepVal (T.E ζ (k + unitStep j)) x d - stepVal (T.E ζ k) x d = _
    rw [hE, stepVal_add]
    ring
  rw [hC]
  exact flow_turn cyc x

/-! ### The groups of directions in a ball -/

/-- A property that passes along unit steps inside the ball holds on the whole ball. -/
lemma ball_induction {n : ℕ} {kc : Z2} (P : Z2 → Prop) (h0 : P kc)
    (hs : ∀ k k', InBall n kc k → InBall n kc k' → Nbr k k' → P k → P k') :
    ∀ k, InBall n kc k → P k := by
  have main : ∀ (N : ℕ) (k : Z2), (k 0 - kc 0).natAbs + (k 1 - kc 1).natAbs = N → InBall n kc k → P k := by
    intro N
    induction N with
    | zero =>
      intro k hN _
      have e : k = kc := by
        funext i
        fin_cases i
        · change k 0 = kc 0
          omega
        · change k 1 = kc 1
          omega
      rw [e]
      exact h0
    | succ N ih =>
      intro k hN hk
      have step1 : ∀ (j : Fin 2) (k'' : Z2), (k = k'' + unitStep j ∨ k'' = k + unitStep j) →
          (k'' 0 - kc 0).natAbs + (k'' 1 - kc 1).natAbs = N → P k := by
        intro j k'' hn hd
        have hk'' : InBall n kc k'' := by
          unfold InBall at hk ⊢
          rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hk ⊢
          omega
        refine hs k'' k hk'' hk ⟨j, ?_⟩ (ih k'' hd hk'')
        exact hn
      have u00 : (unitStep 0 : Z2) 0 = 1 := by simp [unitStep]
      have u01 : (unitStep 0 : Z2) 1 = 0 := by simp [unitStep]
      have u10 : (unitStep 1 : Z2) 0 = 0 := by simp [unitStep]
      have u11 : (unitStep 1 : Z2) 1 = 1 := by simp [unitStep]
      rcases lt_trichotomy (k 0) (kc 0) with h | h | h
      · refine step1 0 (k + unitStep 0) (Or.inr rfl) ?_
        rw [Pi.add_apply, Pi.add_apply, u00, u01]
        omega
      swap
      · refine step1 0 (k - unitStep 0) (Or.inl (by abel)) ?_
        rw [Pi.sub_apply, Pi.sub_apply, u00, u01]
        omega
      rcases lt_trichotomy (k 1) (kc 1) with h' | h' | h'
      · refine step1 1 (k + unitStep 1) (Or.inr rfl) ?_
        rw [Pi.add_apply, Pi.add_apply, u10, u11]
        omega
      · omega
      · refine step1 1 (k - unitStep 1) (Or.inl (by abel)) ?_
        rw [Pi.sub_apply, Pi.sub_apply, u10, u11]
        omega
  exact fun k hk => main _ k rfl hk

open Classical in
/-- The directions in which `C` is not zero. -/
noncomputable def supp (C : Fin 4 → ℝ) : Finset (Fin 4) := Finset.univ.filter fun d => C d ≠ 0

lemma mem_supp {C : Fin 4 → ℝ} {d : Fin 4} : d ∈ supp C ↔ C d ≠ 0 := by
  classical
  simp [supp]

lemma turn_facts {C : Fin 4 → ℝ} (h : UnitTurn C) :
    (supp C).card = 2 ∧ (∀ d ∈ supp C, C d = 1 ∨ C d = -1) ∧ ∑ d ∈ supp C, C d = 0 ∧ ∑ d, C d = 0 := by
  obtain ⟨a, b, hab, ha, hb, h0⟩ := h
  have hs : supp C = {a, b} := by
    ext d
    rw [mem_supp, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hd
      by_contra hc
      rw [not_or] at hc
      exact hd (h0 d hc.1 hc.2)
    · rintro (rfl | rfl)
      · rw [ha]
        exact one_ne_zero
      · rw [hb]
        exact neg_ne_zero.2 one_ne_zero
  have hsum : ∑ d ∈ supp C, C d = 0 := by
    rw [hs, Finset.sum_pair hab, ha, hb]
    ring
  refine ⟨by rw [hs, Finset.card_pair hab], ?_, hsum, ?_⟩
  · intro d hd
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr hb
  · rw [← hsum]
    exact (Finset.sum_subset (Finset.subset_univ _) fun d _ hd => not_not.1 fun h => hd (mem_supp.2 h)).symm

/-- Without mark (i), `A` is on the support of `C` either nothing or `C`. -/
lemma two_values {C A : Fin 4 → ℝ} (hC : ∃ d, C d ≠ 0) (h : ¬ Marked C A) :
    (∀ d, C d ≠ 0 → A d = 0) ∨ ∀ d, C d ≠ 0 → A d = C d := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  push Not at h1 h2
  exact h ⟨hC, Or.inl ⟨h1, h2⟩⟩

lemma groups : k1_groups := by
  classical
  intro n kc e a hunit hno
  set G : Finset (Finset (Fin 4)) := Finset.univ.filter fun g => ∃ k0 k1, InBall n kc k0 ∧ InBall n kc k1 ∧
    Nbr k0 k1 ∧ e k1 - e k0 ≠ 0 ∧ g = supp (e k1 - e k0) with hG
  have memG : ∀ g, g ∈ G ↔ ∃ k0 k1, InBall n kc k0 ∧ InBall n kc k1 ∧ Nbr k0 k1 ∧ e k1 - e k0 ≠ 0 ∧
      g = supp (e k1 - e k0) := by
    intro g
    rw [hG, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have turn : ∀ k0 k1, Nbr k0 k1 → e k1 - e k0 ≠ 0 → UnitTurn (e k1 - e k0) :=
    fun k0 k1 h hne => (hunit k0 k1 h).resolve_left hne
  have nz : ∀ C : Fin 4 → ℝ, C ≠ 0 → ∃ d, C d ≠ 0 := fun C h => Function.ne_iff.1 h
  -- every vector of the ball, and `a`, takes on a group one of the two restrictions
  have two : ∀ k0 k1, InBall n kc k0 → InBall n kc k1 → Nbr k0 k1 → e k1 - e k0 ≠ 0 → ∀ b : Fin 4 → ℝ,
      ¬ Marked (e k1 - e k0) (b - e k0) →
      (∀ d ∈ supp (e k1 - e k0), b d = e k0 d) ∨
        ∀ d ∈ supp (e k1 - e k0), b d = e k0 d + (e k1 - e k0) d := by
    intro k0 k1 _ _ _ hne b hb
    rcases two_values (nz _ hne) hb with h | h
    · left
      intro d hd
      have := h d (mem_supp.1 hd)
      rw [Pi.sub_apply] at this
      linarith
    · right
      intro d hd
      have := h d (mem_supp.1 hd)
      rw [Pi.sub_apply] at this
      linarith
  have inball : ∀ k0 k1, InBall n kc k0 → InBall n kc k1 → Nbr k0 k1 → e k1 - e k0 ≠ 0 → ∀ k,
      InBall n kc k → (∀ d ∈ supp (e k1 - e k0), e k d = e k0 d) ∨
        ∀ d ∈ supp (e k1 - e k0), e k d = e k0 d + (e k1 - e k0) d :=
    fun k0 k1 h0 h1 hn hne k hk => two k0 k1 h0 h1 hn hne (e k) ((hno k0 k1 h0 h1 hn).2 k hk)
  -- the total over the four directions is the same on the ball
  have total : ∀ k, InBall n kc k → ∑ d, e k d = ∑ d, e kc d := by
    refine ball_induction (fun k => ∑ d, e k d = ∑ d, e kc d) rfl fun k k' _ _ hn h => ?_
    have h0 : ∑ d, (e k' - e k) d = 0 := by
      rcases hunit k k' hn with z | t
      · rw [z]
        exact Finset.sum_const_zero
      · exact (turn_facts t).2.2.2
    simp only [Pi.sub_apply, Finset.sum_sub_distrib] at h0
    linarith
  refine ⟨G, fun g hg => ?_, fun g hg g' hg' hne => ?_, ?_, fun k k' hk hk' d hd => ?_, fun g hg => ?_⟩
  · obtain ⟨k0, k1, -, -, hn, hne, rfl⟩ := (memG g).1 hg
    exact (turn_facts (turn k0 k1 hn hne)).1
  · obtain ⟨k0, k1, h0, h1, hn, hz, rfl⟩ := (memG g).1 hg
    obtain ⟨k2, k3, h2, h3, hn', hz', rfl⟩ := (memG g').1 hg'
    rw [Finset.disjoint_left]
    intro d hd hd'
    refine hne (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
      (by rw [(turn_facts (turn _ _ hn hz)).1, (turn_facts (turn _ _ hn' hz')).1]))
    have hC' : e k3 d - e k2 d ≠ 0 := mem_supp.1 hd'
    have hCi : e k1 i - e k0 i ≠ 0 := mem_supp.1 hi
    rw [mem_supp, Pi.sub_apply]
    rcases inball k0 k1 h0 h1 hn hz k2 h2 with x | x <;>
      rcases inball k0 k1 h0 h1 hn hz k3 h3 with y | y
    · exact absurd (by rw [x d hd, y d hd, sub_self]) hC'
    · rw [x i hi, y i hi, Pi.sub_apply]
      intro c
      exact hCi (by linarith)
    · rw [x i hi, y i hi, Pi.sub_apply]
      intro c
      exact hCi (by linarith)
    · exact absurd (by rw [x d hd, y d hd, sub_self]) hC'
  · rintro ⟨g02, g13⟩
    obtain ⟨k0, k1, h0, h1, hn, hz, s02⟩ := (memG _).1 g02
    obtain ⟨k2, k3, h2, h3, hn', hz', s13⟩ := (memG _).1 g13
    have C0 : (e k1 - e k0) 0 ≠ 0 := mem_supp.1 (by rw [← s02]; decide)
    have C2 : (e k1 - e k0) 2 ≠ 0 := mem_supp.1 (by rw [← s02]; decide)
    have C'1 : (e k3 - e k2) 1 ≠ 0 := mem_supp.1 (by rw [← s13]; decide)
    have out' : ∀ d : Fin 4, d ∉ supp (e k3 - e k2) → (e k3 - e k2) d = 0 := fun d hd =>
      not_not.1 fun h => hd (mem_supp.2 h)
    have C'0 : (e k3 - e k2) 0 = 0 := out' 0 (by rw [← s13]; decide)
    have C'2 : (e k3 - e k2) 2 = 0 := out' 2 (by rw [← s13]; decide)
    have Csum : (e k1 - e k0) 0 + (e k1 - e k0) 2 = 0 := by
      have := (turn_facts (turn _ _ hn hz)).2.2.1
      rw [← s02, Finset.sum_pair (by decide)] at this
      exact this
    -- the odd part of a vector of the ball against `e k0` has total zero
    have odd : ∀ k, InBall n kc k → (e k - e k0) 1 + (e k - e k0) 3 = 0 := by
      intro k hk
      have t : (e k - e k0) 0 + (e k - e k0) 1 + (e k - e k0) 2 + (e k - e k0) 3 = 0 := by
        have a1 := total k hk
        have a2 := total k0 h0
        rw [Fin.sum_univ_four] at a1 a2
        simp only [Pi.sub_apply]
        linarith
      have even : (e k - e k0) 0 + (e k - e k0) 2 = 0 := by
        simp only [Pi.sub_apply] at Csum ⊢
        rcases inball k0 k1 h0 h1 hn hz k hk with x | x
        · rw [x 0 (by rw [← s02]; decide), x 2 (by rw [← s02]; decide)]
          ring
        · rw [x 0 (by rw [← s02]; decide), x 2 (by rw [← s02]; decide), Pi.sub_apply, Pi.sub_apply]
          linarith
      linarith
    have mark : ∀ k, InBall n kc k → (e k - e k0) 1 = 0 := by
      intro k hk
      by_contra h
      have h3' : (e k - e k0) 3 ≠ 0 := by
        have := odd k hk
        intro c
        exact h (by linarith)
      refine (hno k0 k1 h0 h1 hn).2 k hk ⟨⟨0, C0⟩, Or.inr (Or.inl ⟨0, C0, ?_, ?_, ?_⟩)⟩
      · rw [show (0 : Fin 4) + 2 = 2 by decide]
        exact C2
      · rw [zero_add]
        exact h
      · rw [zero_add]
        exact h3'
    have a := mark k2 h2
    have b := mark k3 h3
    apply C'1
    simp only [Pi.sub_apply] at a b ⊢
    linarith
  · have const : ∀ k, InBall n kc k → e k d = e kc d := by
      refine ball_induction (fun k => e k d = e kc d) rfl fun k1 k2 h1 h2 hn h => ?_
      by_cases hz : e k2 - e k1 = 0
      · rw [sub_eq_zero.1 hz]
        exact h
      · have hg : supp (e k2 - e k1) ∈ G := (memG _).2 ⟨k1, k2, h1, h2, hn, hz, rfl⟩
        have : (e k2 - e k1) d = 0 := not_not.1 fun c => hd _ hg (mem_supp.2 c)
        rw [Pi.sub_apply, sub_eq_zero] at this
        rw [this]
        exact h
    rw [const k hk, const k' hk']
  · obtain ⟨k0, k1, h0, h1, hn, hz, rfl⟩ := (memG g).1 hg
    have t := turn_facts (turn _ _ hn hz)
    refine ⟨e k0, e k1 - e k0, t.2.1, t.2.2.1, inball k0 k1 h0 h1 hn hz,
      two k0 k1 h0 h1 hn hz a (hno k0 k1 h0 h1 hn).1, ⟨k0, h0, fun d _ => rfl⟩, ⟨k1, h1, fun d _ => ?_⟩⟩
    rw [Pi.sub_apply]
    ring

end K1Alg

theorem k1_exist_holds : k1_exist := fun _ _ T hq =>
  ⟨fun k => K1Alg.exists_stream T hq k, fun R k ℓ h => K1Alg.exists_mid T R k ℓ h⟩

theorem k1_vertex_holds : k1_vertex := by
  intro q m T _
  refine ⟨fun ζ x k k' hn => ?_, fun X lam ζ x n hm k0 k1 h0 h1 hn => ⟨fun hM => ?_, fun k2 h2 hM => ?_⟩⟩
  · obtain ⟨j, rfl | rfl⟩ := hn
    · exact K1Alg.vertex_change T ζ x k j
    · intro C
      have h := K1Alg.unitTurn_neg (K1Alg.vertex_change T ζ x k' j)
      have e : C = -fun d => stepVal (T.E ζ (k' + unitStep j)) x d - stepVal (T.E ζ k') x d := by
        funext d
        simp [C]
      rw [e]
      exact h
  · refine hm ⟨k0, k1, h0, h1, hn, Or.inl ?_⟩
    have e : ((fun d => stepVal X.E x d - corr lam q m d) - fun d => stepVal (T.E ζ k0) x d)
        = fun d => stepVal X.E x d - Eref T lam ζ x k0 d := by
      funext d
      simp only [Pi.sub_apply, Eref]
      ring
    beta_reduce at hM
    rw [e] at hM
    exact hM
  · exact hm ⟨k0, k1, h0, h1, hn, Or.inr ⟨k2, h2, hM⟩⟩

theorem k1_groups_holds : k1_groups := K1Alg.groups

end FinalRotors

#print axioms FinalRotors.k1_exist_holds
#print axioms FinalRotors.k1_vertex_holds
#print axioms FinalRotors.k1_groups_holds
