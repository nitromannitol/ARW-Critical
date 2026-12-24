/-
The row `DomShellStmt` (o.385): the later errors, weighted by the late probabilities of two slots,
sum to a constant times `𝒵`. The relative position of two vertices of a labelled tree is a walk,
a point at distance `ℓ` has probability `O((2d)^{-ℓ})`, and the shell bound gives `(2d)^ℓ`.
-/
import HighDimSeeded.Lower.Cuts.Expand
import HighDimSeeded.Lower.Proofs.Shared.Dom

set_option autoImplicit false

open MeasureTheory

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n k : ℕ}

/-- The distance from the origin. -/
private def tn (y : Torus d n) : ℕ := ∑ i, ((y i).valMinAbs).natAbs

private lemma tdist_eq (x y : Torus d n) : tdist x y = tn (x - y) := rfl

private lemma tn_neg (y : Torus d n) : tn (-y) = tn y := by
  unfold tn
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, ZMod.natAbs_valMinAbs_neg]

private lemma tn_add (a b : Torus d n) : tn (a + b) ≤ tn a + tn b := by
  unfold tn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (ZMod.natAbs_valMinAbs_add_le (a i) (b i)).trans (Int.natAbs_add_le _ _)

private lemma tn_zero : tn (0 : Torus d n) = 0 := by
  simp [tn]

private lemma tn_eq_zero (y : Torus d n) (h : tn y = 0) : y = 0 := by
  unfold tn at h
  funext i
  have := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)
  exact (ZMod.valMinAbs_eq_zero _).1 (Int.natAbs_eq_zero.1 this)

private lemma tn_single_one (i : Fin d) : tn (Pi.single i 1 : Torus d n) ≤ 1 := by
  unfold tn
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, ZMod.valMinAbs_natAbs_eq_min]
    have : Fact (1 < 2 * n + 2) := ⟨by omega⟩
    rw [ZMod.val_one]
    exact min_le_left _ _
  · intro j _ hj
    simp [hj]
  · simp

private lemma tvec_single (a : Fin d × Bool) :
    (tvec a : Torus d n) = Pi.single a.1 (if a.2 then 1 else -1) := by
  funext i
  by_cases h : i = a.1
  · subst h
    simp [tvec, tstep]
  · simp [tvec, tstep, h]

/-- A step or its reverse. -/
private def sg (b : Bool) (a : Fin d × Bool) : Torus d n := if b then tvec a else -tvec a

private lemma tn_sg (b : Bool) (a : Fin d × Bool) : tn (sg b a : Torus d n) ≤ 1 := by
  have h : tn (tvec a : Torus d n) ≤ 1 := by
    rw [tvec_single]
    split
    · exact tn_single_one _
    · rw [Pi.single_neg, tn_neg]
      exact tn_single_one _
  unfold sg
  split
  · exact h
  · rwa [tn_neg]

private lemma sg_apply_ne (b : Bool) (a : Fin d × Bool) (i : Fin d) (hi : i ≠ a.1) :
    (sg b a : Torus d n) i = 0 := by
  unfold sg
  rw [tvec_single]
  split <;> simp [hi]

/-- Fewer than `2 ℓ` directions lead closer to the origin from a point at distance `ℓ`. -/
private lemma closer_card (b : Bool) (y : Torus d n) :
    (Finset.univ.filter fun a : Fin d × Bool => tn (y - sg b a) < tn y).card ≤ 2 * tn y := by
  classical
  set D := Finset.univ.filter fun i : Fin d => y i ≠ 0 with hD
  have h1 : (Finset.univ.filter fun a : Fin d × Bool => tn (y - sg b a) < tn y)
      ⊆ D ×ˢ (Finset.univ : Finset Bool) := by
    intro a ha
    rw [Finset.mem_product, hD, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, fun h0 => ?_⟩, Finset.mem_univ _⟩
    refine absurd (Finset.mem_filter.1 ha).2 (not_lt.2 ?_)
    unfold tn
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = a.1
    · subst hi
      simp [h0]
    · rw [Pi.sub_apply, sg_apply_ne b a i hi, sub_zero]
  have h2 : D.card ≤ tn y := by
    unfold tn
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := D) fun i => Nat.zero_le _)
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun i hi => ?_
    refine Nat.one_le_iff_ne_zero.2 fun h0 => (Finset.mem_filter.1 hi).2 ?_
    exact (ZMod.valMinAbs_eq_zero _).1 (Int.natAbs_eq_zero.1 h0)
  refine (Finset.card_le_card h1).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  omega

/-- The sum of the signed steps over the edges of `Q`. -/
private def wsum (σ : Fin k → Bool) (Q : Finset (Fin k)) (e : Fin k → Fin d × Bool) : Torus d n :=
  ∑ i ∈ Q, sg (σ i) (e i)

private lemma tn_wsum (σ : Fin k → Bool) (Q : Finset (Fin k)) (e : Fin k → Fin d × Bool) :
    tn (wsum σ Q e : Torus d n) ≤ Q.card := by
  unfold wsum
  induction Q using Finset.induction_on with
  | empty => simp [tn_zero]
  | insert q Q hq ih =>
    rw [Finset.sum_insert hq, Finset.card_insert_of_notMem hq]
    have := tn_add (sg (σ q) (e q) : Torus d n) (∑ i ∈ Q, sg (σ i) (e i))
    have := tn_sg (n := n) (σ q) (e q)
    omega

private def walkC (m : ℕ) : ℕ := ∏ j ∈ Finset.range m, (2 * j + 3)

private lemma walkC_mono {a b : ℕ} (h : a ≤ b) : walkC a ≤ walkC b :=
  Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono h) fun _ _ _ => by omega

/-- Summing out the step of an edge which is not in `Q`. -/
private lemma split_edge (σ : Fin k → Bool) (Q : Finset (Fin k)) (q : Fin k) (hq : q ∉ Q)
    (y : Torus d n) :
    Fintype.card (Fin d × Bool) *
        (Finset.univ.filter fun e : Fin k → Fin d × Bool => wsum σ (insert q Q) e = y).card
      = ∑ a : Fin d × Bool,
        (Finset.univ.filter fun e : Fin k → Fin d × Bool => wsum σ Q e = y - sg (σ q) a).card := by
  classical
  have hinv : ∀ (e : Fin k → Fin d × Bool) (a : Fin d × Bool),
      (wsum σ Q (Function.update e q a) : Torus d n) = wsum σ Q e := by
    intro e a
    unfold wsum
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (fun h : i = q => hq (h ▸ hi))]
  set B : Torus d n → Finset (Fin k → Fin d × Bool) :=
    fun z => Finset.univ.filter fun e => wsum σ Q e = z with hB
  -- the fibres of `e q` have equal sizes
  have hfib : ∀ (z : Torus d n) (a a' : Fin d × Bool),
      ((B z).filter fun e => e q = a).card = ((B z).filter fun e => e q = a').card := by
    intro z a a'
    have hmem : ∀ (b c : Fin d × Bool), ∀ e ∈ (B z).filter (fun e => e q = b),
        Function.update e q c ∈ (B z).filter fun e => e q = c := by
      intro b c e he
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨by rw [hinv]; exact he.1, Function.update_self _ _ _⟩
    have hback : ∀ (b c : Fin d × Bool), ∀ e ∈ (B z).filter (fun e => e q = b),
        Function.update (Function.update e q c) q b = e := by
      intro b c e he
      rw [Function.update_idem, ← (Finset.mem_filter.1 he).2, Function.update_eq_self]
    exact Finset.card_nbij' (fun e => Function.update e q a') (fun e => Function.update e q a)
      (hmem a a') (hmem a' a) (hback a a') (hback a' a)
  have hA : (Finset.univ.filter fun e : Fin k → Fin d × Bool => wsum σ (insert q Q) e = y).card
      = ∑ a : Fin d × Bool, ((B (y - sg (σ q) a)).filter fun e => e q = a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e q) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun a _ => congrArg Finset.card ?_
    ext e
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_left fun he => ?_
    unfold wsum
    rw [Finset.sum_insert hq, he, eq_sub_iff_add_eq']
  rw [hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = (B (y - sg (σ q) a)).card
  rw [Finset.card_eq_sum_card_fiberwise (s := B (y - sg (σ q) a)) (f := fun e => e q)
    (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun a' _ => hfib (y - sg (σ q) a) a' a, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

/-- A walk of `|Q|` steps is at a point at distance `ℓ` with probability `O((2d)^{-ℓ})`. -/
private lemma walk_count (hd : 0 < d) (σ : Fin k → Bool) (Q : Finset (Fin k)) (y : Torus d n) :
    (Finset.univ.filter fun e : Fin k → Fin d × Bool => wsum σ Q e = y).card * (2 * d) ^ tn y
      ≤ walkC Q.card * (2 * d) ^ k := by
  classical
  have hE : Fintype.card (Fin d × Bool) = 2 * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  induction Q using Finset.induction_on generalizing y with
  | empty =>
    by_cases hy : y = 0
    · subst hy
      rw [tn_zero, pow_zero, mul_one]
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_fun, hE, Fintype.card_fin]
      simp [walkC]
    · rw [Finset.filter_false_of_mem fun e _ h => hy (by rw [← h]; rfl)]
      simp
  | insert q Q hq ih =>
    set A := Finset.univ.filter fun e : Fin k → Fin d × Bool => wsum σ (insert q Q) e = y with hA
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0, zero_mul]
      exact Nat.zero_le _
    have hℓ : tn y ≤ Q.card + 1 := by
      obtain ⟨e, he⟩ := Finset.card_pos.1 h0
      rw [← (Finset.mem_filter.1 he).2, ← Finset.card_insert_of_notMem hq]
      exact tn_wsum _ _ _
    set D := Finset.univ.filter fun a : Fin d × Bool => tn (y - sg (σ q) a) < tn y with hD
    set M := walkC Q.card * (2 * d) ^ k with hM
    have hterm : ∀ a : Fin d × Bool,
        (Finset.univ.filter fun e : Fin k → Fin d × Bool => wsum σ Q e = y - sg (σ q) a).card
            * (2 * d) ^ tn y
          ≤ M + if a ∈ D then M * (2 * d) else 0 := by
      intro a
      have hih := ih (y - sg (σ q) a)
      by_cases ha : a ∈ D
      · rw [ite_eq_left ha]
        have h1 : tn y ≤ tn (y - sg (σ q) a) + 1 := by
          have h2 := tn_add (y - sg (σ q) a) (sg (σ q) a)
          rw [sub_add_cancel] at h2
          have := tn_sg (n := n) (σ q) a
          omega
        refine le_trans ?_ (Nat.le_add_left _ _)
        refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h1)).trans ?_
        rw [pow_succ, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hih
      · rw [ite_eq_right ha, add_zero]
        have h1 : tn y ≤ tn (y - sg (σ q) a) := by
          by_contra hc
          exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hc⟩)
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h1)).trans hih
    have hsum : 2 * d * (A.card * (2 * d) ^ tn y)
        ≤ 2 * d * (walkC (Q.card + 1) * (2 * d) ^ k) := by
      have h1 := split_edge σ Q q hq y
      rw [hE, ← hA] at h1
      rw [← mul_assoc, h1, Finset.sum_mul]
      refine (Finset.sum_le_sum fun a _ => hterm a).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hE, smul_eq_mul,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
      have hDc : D.card ≤ 2 * (Q.card + 1) :=
        (closer_card (σ q) y).trans (Nat.mul_le_mul_left 2 hℓ)
      have hc : walkC (Q.card + 1) = walkC Q.card * (2 * Q.card + 3) := by
        unfold walkC
        rw [Finset.prod_range_succ]
      refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ hDc) _).trans (le_of_eq ?_)
      rw [hc, hM]
      ring
    rw [Finset.card_insert_of_notMem hq]
    exact Nat.le_of_mul_le_mul_left hsum (by omega)

/-- The weighted sum over the endpoint of the relative walk, by shells. -/
private lemma shell_sum (hd : 0 < d) (σ : Fin k → Bool) (Q : Finset (Fin k)) (j : Torus d n)
    (Z : Torus d n → ℝ) (hZ : ∀ x, 0 ≤ Z x) (B : ℕ → ℝ)
    (hB : ∀ ℓ ≤ k, (∑ x ∈ Finset.univ.filter (fun x => tdist j x = ℓ), Z x)
      ≤ B ℓ * (2 * d : ℝ) ^ ℓ * Z j) :
    ∑ e : Fin k → Fin d × Bool, Z (j + wsum σ Q e)
      ≤ walkC k * (2 * d : ℝ) ^ k * (∑ ℓ ∈ Finset.range (k + 1), B ℓ) * Z j := by
  classical
  set N : Torus d n → ℕ := fun x =>
    (Finset.univ.filter fun e : Fin k → Fin d × Bool => wsum σ Q e = x - j).card with hN
  have h1 : ∑ e : Fin k → Fin d × Bool, Z (j + wsum σ Q e) = ∑ x, (N x : ℝ) * Z x := by
    rw [← Finset.sum_fiberwise' Finset.univ
      (fun e : Fin k → Fin d × Bool => j + wsum σ Q e) Z]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hN]
    congr 3
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eq_sub_iff_add_eq']
  have hdist : ∀ x, tn (x - j) = tdist j x := by
    intro x
    rw [tdist_eq, ← tn_neg, neg_sub]
  have hN0 : ∀ x, k < tdist j x → N x = 0 := by
    intro x hx
    rw [hN, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ he
    have h2 := tn_wsum (n := n) σ Q e
    rw [he, hdist] at h2
    have h3 := Finset.card_le_univ Q
    rw [Fintype.card_fin] at h3
    omega
  have hNb : ∀ x, (N x : ℝ) * (2 * d : ℝ) ^ tdist j x ≤ walkC k * (2 * d : ℝ) ^ k := by
    intro x
    have h2 := walk_count hd σ Q (x - j)
    rw [hdist] at h2
    have h3 := Finset.card_le_univ Q
    rw [Fintype.card_fin] at h3
    exact_mod_cast h2.trans (Nat.mul_le_mul_right _ (walkC_mono h3))
  have h2d : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  rw [h1]
  have h4 : ∑ x, (N x : ℝ) * Z x = ∑ ℓ ∈ Finset.range (k + 1),
      ∑ x ∈ Finset.univ.filter (fun x => tdist j x = ℓ), (N x : ℝ) * Z x := by
    rw [Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.range (k + 1)) (tdist j)]
    refine (Finset.sum_filter_of_ne fun x _ hx => ?_).symm
    rw [Finset.mem_range]
    by_contra hc
    exact hx (by rw [hN0 x (by omega)]; simp)
  rw [h4, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  have hℓk : ℓ ≤ k := by rw [Finset.mem_range] at hℓ; omega
  have hpos : (0 : ℝ) < (2 * d : ℝ) ^ ℓ := pow_pos h2d ℓ
  have h5 : ∑ x ∈ Finset.univ.filter (fun x => tdist j x = ℓ), (N x : ℝ) * Z x
      ≤ walkC k * (2 * d : ℝ) ^ k / (2 * d : ℝ) ^ ℓ *
        ∑ x ∈ Finset.univ.filter (fun x => tdist j x = ℓ), Z x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (hZ x)
    rw [le_div_iff₀ hpos, ← (Finset.mem_filter.1 hx).2]
    exact hNb x
  refine h5.trans ((mul_le_mul_of_nonneg_left (hB ℓ hℓk) (by positivity)).trans (le_of_eq ?_))
  field_simp

/-- The two slots of one labelled tree, summed over the root and the labels. -/
private lemma tree_sum (hd : 0 < d) (T : Shape) (Z : Torus d n → Torus d n → ℝ)
    (hZ : ∀ j x, 0 ≤ Z j x) (B : ℕ → ℝ)
    (hB : ∀ (j : Torus d n), ∀ ℓ ≤ T.k, (∑ x ∈ Finset.univ.filter (fun x => tdist j x = ℓ), Z j x)
      ≤ B ℓ * (2 * d : ℝ) ^ ℓ * Z j j)
    (a b : ℕ) :
    ∑ e : Fin T.k → Fin d × Bool, ∑ v : Torus d n, Z (T.pos v e a) (T.pos v e b)
      ≤ walkC T.k * (2 * d : ℝ) ^ T.k * (∑ ℓ ∈ Finset.range (T.k + 1), B ℓ) *
        ∑ j, Z j j := by
  classical
  set σ : Fin T.k → Bool := fun i => decide (i ∈ pathE T b) with hσ
  set Q := (pathE T a \ pathE T b) ∪ (pathE T b \ pathE T a) with hQ
  have hrel : ∀ e : Fin T.k → Fin d × Bool,
      (∑ i ∈ pathE T b, (tvec (e i) : Torus d n))
        = (∑ i ∈ pathE T a, (tvec (e i) : Torus d n)) + wsum σ Q e := by
    intro e
    have h1 : (wsum σ Q e : Torus d n)
        = -(∑ i ∈ pathE T a \ pathE T b, (tvec (e i) : Torus d n))
          + ∑ i ∈ pathE T b \ pathE T a, (tvec (e i) : Torus d n) := by
      unfold wsum
      rw [hQ, Finset.sum_union disjoint_sdiff_sdiff, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [sg, hσ, (Finset.mem_sdiff.1 hi).2]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [sg, hσ, (Finset.mem_sdiff.1 hi).1]
    have h2 := Finset.sum_sdiff_sub_sum_sdiff (s₁ := pathE T a) (s₂ := pathE T b)
      (f := fun i => (tvec (e i) : Torus d n))
    rw [h1, neg_add_eq_sub, h2]
    abel
  have hv : ∀ e : Fin T.k → Fin d × Bool,
      ∑ v : Torus d n, Z (T.pos v e a) (T.pos v e b) = ∑ j, Z j (j + wsum σ Q e) := by
    intro e
    rw [← sum_pos T e a fun j => Z j (j + wsum σ Q e)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pos_eq, pos_eq, hrel, add_assoc]
  simp only [hv]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => shell_sum hd σ Q j (Z j) (hZ j) B (hB j)

theorem DomShellStmt_holds : DomShellStmt := by
  intro shl lam hlam b₀ p₀ hp₀ Ts
  set km := (Ts.map fun T => T.k).sum with hkm
  have h1 : ∀ ℓ : ℕ, ∃ (B : ℝ) (d₀ : ℕ), 1 ≤ ℓ → Large d₀ fun d n =>
      ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (α : Torus d n →₀ ℕ) (j : Torus d n),
        let r := ArwThreshold.sOf lam + z * tauOf d
        (∑ x ∈ Finset.univ.filter (fun x => tdist j x = ℓ), Zj lam r p α b₀ j x)
          ≤ B * (2 * d : ℝ) ^ ℓ * Zj lam r p α b₀ j j := by
    intro ℓ
    by_cases hℓ : 1 ≤ ℓ
    · obtain ⟨B, d₀, h⟩ := shl lam hlam b₀ ℓ hℓ p₀ hp₀
      exact ⟨B, d₀, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hℓ⟩
  choose B₀ dB hB using h1
  set B : ℕ → ℝ := fun ℓ => if ℓ = 0 then 1 else max (B₀ ℓ) 0 with hBdef
  have hB0 : ∀ ℓ, 0 ≤ B ℓ := by
    intro ℓ
    simp only [hBdef]
    split
    · exact zero_le_one
    · exact le_max_right _ _
  set M := ∑ ℓ ∈ Finset.range (km + 1), B ℓ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => hB0 _
  set K := (Ts.map fun T => ((T.k : ℝ) + 1) ^ 2 * walkC T.k * M).sum with hK
  have hK0 : 0 ≤ K := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
    positivity
  refine ⟨K, hK0, max 1 ((Finset.range (km + 1)).sup dB), fun d hd => ?_⟩
  have hd1 : 0 < d := (le_max_left _ _).trans hd
  have h2 : ∀ ℓ, ∃ m : ℕ, ℓ ∈ Finset.range (km + 1) → 1 ≤ ℓ → ∀ n, m ≤ n →
      ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (α : Torus d n →₀ ℕ) (j : Torus d n),
        let r := ArwThreshold.sOf lam + z * tauOf d
        (∑ x ∈ Finset.univ.filter (fun x => tdist j x = ℓ), Zj lam r p α b₀ j x)
          ≤ B₀ ℓ * (2 * d : ℝ) ^ ℓ * Zj lam r p α b₀ j j := by
    intro ℓ
    by_cases hℓ : ℓ ∈ Finset.range (km + 1) ∧ 1 ≤ ℓ
    · obtain ⟨m, hm⟩ := hB ℓ hℓ.2 d
        ((Finset.le_sup hℓ.1).trans ((le_max_right _ _).trans hd))
      exact ⟨m, fun _ _ => hm⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hℓ⟩
  choose m hm using h2
  refine ⟨(Finset.range (km + 1)).sup m, fun n hn z p hz hp α C Φ hC hdom => ?_⟩
  dsimp only
  set r := ArwThreshold.sOf lam + z * tauOf d with hr
  set Z : Torus d n → Torus d n → ℝ := fun j x => Zj lam r p α b₀ j x with hZ
  have hZ0 : ∀ j x, 0 ≤ Z j x := fun _ _ => measureReal_nonneg
  set W : Term d n → ℝ := fun t => ∑ j ∈ t.1 ∪ t.2.2, ∑ x ∈ t.1 ∪ t.2.2, Z j x with hW
  have hW0 : ∀ t, 0 ≤ W t := fun t =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hZ0 _ _
  change (∑ v : Torus d n, ∑ t : Term d n, |Φ v t| * W t) ≤ K * C * ∑ j, Z j j
  have hZbar : 0 ≤ ∑ j, Z j j := Finset.sum_nonneg fun _ _ => hZ0 _ _
  have h2d : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    positivity
  have htree : ∀ T ∈ Ts,
      (∑ v : Torus d n, ∑ e : Fin T.k → Fin d × Bool, W (T.term v e)) / (2 * d : ℝ) ^ T.k
        ≤ ((T.k : ℝ) + 1) ^ 2 * walkC T.k * M * ∑ j, Z j j := by
    intro T hT
    have hTk : T.k ≤ km := List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := fun T : Shape => T.k) hT)
    have hshell : ∀ (j : Torus d n), ∀ ℓ ≤ T.k,
        (∑ x ∈ Finset.univ.filter (fun x => tdist j x = ℓ), Z j x)
          ≤ B ℓ * (2 * d : ℝ) ^ ℓ * Z j j := by
      intro j ℓ hℓ
      have hℓm : ℓ ∈ Finset.range (km + 1) := Finset.mem_range.2 (by omega)
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
      · have : (Finset.univ.filter fun x : Torus d n => tdist j x = 0) = {j} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            exact (sub_eq_zero.1 (tn_eq_zero _ h)).symm
          · rintro rfl
            rw [tdist_eq, sub_self, tn_zero]
        rw [this, Finset.sum_singleton]
        simp [hBdef]
      · have h3 := hm ℓ hℓm hℓ1 n ((Finset.le_sup hℓm).trans hn) z p hz hp α j
        refine h3.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hZ0 _ _))
        simp only [hBdef]
        rw [ite_eq_right (by omega : ℓ ≠ 0)]
        exact le_max_left _ _
    have hpt : ∀ (v : Torus d n) (e : Fin T.k → Fin d × Bool),
        W (T.term v e) ≤ ∑ a : Fin (T.k + 1), ∑ b : Fin (T.k + 1),
          Z (T.pos v e a.val) (T.pos v e b.val) := by
      intro v e
      have hsub : (T.term v e).1 ∪ (T.term v e).2.2
          ⊆ Finset.univ.image fun a : Fin (T.k + 1) => T.pos v e a.val :=
        Finset.union_subset (Finset.image_subset_image (Finset.subset_univ _))
          (Finset.image_subset_image (Finset.subset_univ _))
      refine (sum_le_sum_pos T v e hsub _
        fun _ => Finset.sum_nonneg fun _ _ => hZ0 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      exact sum_le_sum_pos T v e hsub _ (hZ0 _)
    have h4 : (∑ v : Torus d n, ∑ e : Fin T.k → Fin d × Bool, W (T.term v e))
        ≤ ((T.k : ℝ) + 1) ^ 2 * (walkC T.k * (2 * d : ℝ) ^ T.k * M * ∑ j, Z j j) := by
      refine (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => hpt v e).trans ?_
      have hswap : (∑ v : Torus d n, ∑ e : Fin T.k → Fin d × Bool,
            ∑ a : Fin (T.k + 1), ∑ b : Fin (T.k + 1), Z (T.pos v e a.val) (T.pos v e b.val))
          = ∑ a : Fin (T.k + 1), ∑ b : Fin (T.k + 1), ∑ e : Fin T.k → Fin d × Bool,
              ∑ v : Torus d n, Z (T.pos v e a.val) (T.pos v e b.val) := by
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm (s := Finset.univ (α := Torus d n))
          (t := Finset.univ (α := Fin (T.k + 1)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm (s := Finset.univ (α := Torus d n))
          (t := Finset.univ (α := Fin (T.k + 1)))]
        rw [Finset.sum_comm]
      rw [hswap]
      have hab : ∀ a b : Fin (T.k + 1),
          (∑ e : Fin T.k → Fin d × Bool, ∑ v : Torus d n, Z (T.pos v e a.val) (T.pos v e b.val))
            ≤ walkC T.k * (2 * d : ℝ) ^ T.k * M * ∑ j, Z j j := by
        intro a b
        refine (tree_sum hd1 T Z hZ0 B hshell a.val b.val).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hZbar)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ => hB0 _
      refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hab a b).trans
        (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [div_le_iff₀ (pow_pos h2d _)]
    refine h4.trans (le_of_eq ?_)
    ring
  rw [show K * C * ∑ j, Z j j = C * (K * ∑ j, Z j j) by ring]
  exact dom_total hC hdom W hW0 _ _ htree

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.DomShellStmt_holds
