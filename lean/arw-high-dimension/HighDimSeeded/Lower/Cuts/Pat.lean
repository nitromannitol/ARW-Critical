/-
Cut of the row `PatStmt` (o.374-384), the sum over the sets rewritten with the patterns.
  `PatAdjStmt`  an adjacent pair is a placement of one pattern, and the number of its ordered
                presentations depends on the pattern only
  `PatAggStmt`  a sum over sets with coefficients constant on each pattern is a sum over
                placements, and the pattern kernel is bounded by the kernel of the sets
`patPiece_of_cut` (proved here) proves `PatPiece`: the polynomials, the adjacent
term and the singletons.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Rules

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- o.382-384: the adjacent pairs form one pattern; on a large torus a placement has at least two
sites and the number `adjN` of its sites does not depend on the placement. -/
def PatAdjStmt : Prop :=
  ∃ Padj : Pattern,
    (∀ (d n : ℕ) (A : Finset (Torus d n)), 0 < d → adjN A ≠ 0 →
      ∃ e : Place Padj d n, Padj.img e = A) ∧
    ∀ P : Pattern, ∃ k d₀ : ℕ, Large d₀ fun d n =>
      ∀ e : Place P d n, 2 ≤ (P.img e).card ∧ adjN (P.img e) = k

/-- Summing over sets through placements. `x.2` is the number of times a set is met among the
placements of all patterns of the list; `c` is the coefficient, constant `v P` on the placements
of `P`. -/
def PatAggStmt : Prop :=
  ∀ (d n : ℕ) (Ql : List (Pattern × ℕ)) (c : Finset (Torus d n) → ℝ) (v : Pattern → ℝ),
    (∀ x ∈ Ql, 1 ≤ x.2) →
    (∀ x ∈ Ql, ∀ e : Place x.1 d n, c (x.1.img e) = v x.1) →
    (∀ A : Finset (Torus d n),
      (Ql.map fun x => ((Finset.univ.filter fun e : Place x.1 d n => x.1.img e = A).card : ℝ)
        / x.2).sum = 1 ∨
      (c A = 0 ∧ ∀ x ∈ Ql, ∀ e : Place x.1 d n, x.1.img e ≠ A)) →
    (∀ Q : Finset (Torus d n) → ℝ,
      ∑ A : Finset (Torus d n), c A * Q A
        = (Ql.map fun x => v x.1 / x.2 * ∑ e : Place x.1 d n, Q (x.1.img e)).sum) ∧
    ∀ a b : Torus d n,
      (Ql.map fun x => |v x.1 / x.2| *
          ((Finset.univ.filter fun e : Place x.1 d n =>
            a ∈ x.1.img e ∧ b ∈ x.1.img e).card : ℝ)).sum
        ≤ ∑ A ∈ Finset.univ.filter (fun A : Finset (Torus d n) => a ∈ A ∧ b ∈ A), |c A|

/-! ## Shared by the row -/

/-- The polynomial `b(p, z) τ^3` in the variables `(r, p, τ)`. -/
noncomputable def patBPoly (lam : ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C (sOf lam * uOf lam) * MvPolynomial.X 1 ^ 2 *
    (-(MvPolynomial.X 0 - MvPolynomial.C (sOf lam)) * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.C (sOf lam * uOf lam) * (MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2) *
        MvPolynomial.X 2 ^ 3)

lemma patBPoly_ev (lam p z τ : ℝ) :
    ev (patBPoly lam) (sOf lam + z * τ) p τ = bCoef lam p z * τ ^ 3 := by
  unfold ev patBPoly bCoef
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Finitely many statements for all large tori hold together. -/
lemma pat_large_list {ι : Type*} (l : List ι) (d₀ : ι → ℕ) (P : ι → ℕ → ℕ → Prop)
    (h : ∀ i ∈ l, Large (d₀ i) (P i)) :
    ∃ D : ℕ, Large D fun d n => ∀ i ∈ l, P i d n := by
  induction l with
  | nil => exact ⟨0, fun _ _ => ⟨0, fun _ _ i hi => absurd hi List.not_mem_nil⟩⟩
  | cons a l ih =>
    obtain ⟨D, hD⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine ⟨max D (d₀ a), fun d hd => ?_⟩
    obtain ⟨n₁, h₁⟩ := hD d ((le_max_left _ _).trans hd)
    obtain ⟨n₂, h₂⟩ := h a List.mem_cons_self d ((le_max_right _ _).trans hd)
    refine ⟨max n₁ n₂, fun n hn i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact h₂ n ((le_max_right _ _).trans hn)
    · exact h₁ n ((le_max_left _ _).trans hn) i hi

/-- A step on the torus moves. -/
lemma pat_tstep_ne {d n : ℕ} (y : Torus d n) (e : Fin d × Bool) : tstep y e ≠ y := by
  intro h
  have h1 := congrFun h e.1
  unfold tstep at h1
  rw [Function.update_self] at h1
  have h2 : (if e.2 then (1 : ZMod (2 * n + 2)) else -1) = 0 := by
    exact add_left_cancel (h1.trans (add_zero _).symm)
  have : Fact (1 < 2 * n + 2) := ⟨by omega⟩
  split at h2
  · exact one_ne_zero h2
  · exact one_ne_zero (neg_eq_zero.1 h2)

lemma pat_adjN_card {d n : ℕ} (A : Finset (Torus d n)) (h : adjN A ≠ 0) : A.card = 2 := by
  unfold adjN at h
  obtain ⟨y, hy⟩ := Finset.card_ne_zero.1 h
  rw [← (Finset.mem_filter.1 hy).2, Finset.card_pair (pat_tstep_ne _ _).symm]

/-- `Σ_A adjN(A) Q(A) = B`. -/
lemma pat_sum_adj {d n : ℕ} (Q : Finset (Torus d n) → ℝ) :
    ∑ A : Finset (Torus d n), (adjN A : ℝ) * Q A
      = ∑ v : Torus d n, ∑ e : Fin d × Bool, Q {v, tstep v e} := by
  rw [← Fintype.sum_prod_type' (f := fun v e => Q {v, tstep v e})]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Torus d n × (Fin d × Bool)))
    (fun y => ({y.1, tstep y.1 y.2} : Finset (Torus d n)))]
  refine Finset.sum_congr rfl fun A _ => ?_
  unfold adjN
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]

/-- The sets with fewer than two sites are the empty set and the singletons. -/
lemma pat_sum_small {d n : ℕ} (f : Finset (Torus d n) → ℝ) (h0 : f ∅ = 0) :
    ∑ A : Finset (Torus d n), (if 2 ≤ A.card then 0 else f A) = ∑ v : Torus d n, f {v} := by
  have h1 : ∀ A : Finset (Torus d n),
      (if 2 ≤ A.card then 0 else f A) = if A.card = 1 then f A else 0 := by
    intro A
    rcases Nat.lt_or_ge A.card 2 with h | h
    · rw [ite_eq_right (by omega)]
      split
      · rfl
      · rw [Finset.card_eq_zero.1 (by omega : A.card = 0), h0]
    · rw [ite_eq_left h, ite_eq_right (by omega)]
  have h2 : (Finset.univ.filter fun A : Finset (Torus d n) => A.card = 1)
      = Finset.univ.image fun v : Torus d n => ({v} : Finset (Torus d n)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.card_eq_one]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
  rw [Finset.sum_congr rfl fun A _ => h1 A, ← Finset.sum_filter, h2,
    Finset.sum_image fun a _ b _ h => Finset.singleton_injective h]

/-! ## The row -/

theorem patPiece_of_cut (adj : PatAdjStmt) (agg : PatAggStmt) : PatPiece := by
  intro _ poly patFin patCount kern lam hlam q hq
  obtain ⟨hempty, ⟨A₀, hA₀⟩, hpat⟩ := poly lam hlam q hq
  obtain ⟨Pl, df, hfin⟩ := patFin lam hlam q hq
  obtain ⟨Padj, hadjA, hadjP⟩ := adj
  obtain ⟨Ql, dc, hcount⟩ := patCount (Padj :: Pl)
  obtain ⟨L₀, _, hker⟩ := kern lam hlam q hq
  choose cP hcP using hpat
  choose kP dP hkP using hadjP
  set v : Pattern → MvPolynomial (Fin 3) ℝ :=
    fun P => cP P - MvPolynomial.C (kP P : ℝ) * patBPoly lam with hv
  set Ps : List (Pattern × MvPolynomial (Fin 3) ℝ) :=
    Ql.map fun x => (x.1, MvPolynomial.C ((x.2 : ℝ)⁻¹) * v x.1) with hPs
  refine ⟨A₀, Ps, L₀, fun p₀ hp₀ => ?_⟩
  obtain ⟨C, dk, hk⟩ := hker p₀ hp₀
  obtain ⟨d0, h0⟩ := hA₀ p₀ hp₀
  choose dq hdq using fun P => hcP P p₀ hp₀
  obtain ⟨dL, hL⟩ := pat_large_list Ql (fun x => max (dq x.1) (dP x.1))
    (fun x d n => (∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ e : Place x.1 d n,
        cT lam (sOf lam + z * tauOf d) p q (x.1.img e)
          = ev (cP x.1) (sOf lam + z * tauOf d) p (tauOf d)) ∧
      ∀ e : Place x.1 d n, 2 ≤ (x.1.img e).card ∧ adjN (x.1.img e) = kP x.1)
    (fun x _ => by
      intro d hd
      obtain ⟨n₁, h₁⟩ := hdq x.1 d ((le_max_left _ _).trans hd)
      obtain ⟨n₂, h₂⟩ := hkP x.1 d ((le_max_right _ _).trans hd)
      exact ⟨max n₁ n₂, fun n hn =>
        ⟨h₁ n ((le_max_left _ _).trans hn), h₂ n ((le_max_right _ _).trans hn)⟩⟩)
  obtain ⟨d₁, h₁⟩ := shift_mem hlam
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    max (max (max df dc) (max dk d0)) (max dL d₁), fun d hd => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨⟨hdf, hdc⟩, hdk, hd0⟩, hdL, hdd⟩ := hd
  obtain ⟨hd1, hr⟩ := h₁ d hdd
  obtain ⟨nf, Hf⟩ := hfin d hdf
  obtain ⟨nc, Hc⟩ := hcount d hdc
  obtain ⟨nk, Hk⟩ := hk d hdk
  obtain ⟨n0, H0⟩ := h0 d hd0
  obtain ⟨nL, HL⟩ := hL d hdL
  refine ⟨max (max nf nc) (max (max nk n0) nL), fun n hn z p hz hp => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hnf, hnc⟩, ⟨hnk, hn0⟩, hnL⟩ := hn
  intro τ r
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := hr z hz
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have hτ : 0 ≤ τ := by
    change 0 ≤ tauOf d
    unfold tauOf
    positivity
  set β := bCoef lam p z * τ ^ 3 with hβ
  set c : Finset (Torus d n) → ℝ :=
    fun A => if 2 ≤ A.card then cT lam r p q A - β * adjN A else 0 with hc
  have hval : ∀ P : Pattern, ev (v P) r p τ = ev (cP P) r p τ - kP P * β := by
    intro P
    have hb : ev (patBPoly lam) r p τ = β := patBPoly_ev lam p z τ
    unfold ev at hb ⊢
    simp only [hv, map_sub, map_mul, MvPolynomial.eval_C, hb]
  have hcimg : ∀ x ∈ Ql, ∀ e : Place x.1 d n, c (x.1.img e) = ev (v x.1) r p τ := by
    intro x hx e
    obtain ⟨hA, hB⟩ := HL n hnL x hx
    obtain ⟨h2, hk'⟩ := hB e
    have h3 : cT lam r p q (x.1.img e) = ev (cP x.1) r p τ := hA z p hz hp e
    simp only [hc]
    rw [ite_eq_left h2, h3, hk', hval]
    ring
  obtain ⟨hC1, hCA, hCN⟩ := Hc n hnc
  have hcover : ∀ A : Finset (Torus d n),
      (Ql.map fun x => ((Finset.univ.filter fun e : Place x.1 d n => x.1.img e = A).card : ℝ)
        / x.2).sum = 1 ∨
      (c A = 0 ∧ ∀ x ∈ Ql, ∀ e : Place x.1 d n, x.1.img e ≠ A) := by
    intro A
    by_cases h : ∃ P ∈ Padj :: Pl, ∃ e : Place P d n, P.img e = A
    · left
      have h1 := congrArg (Rat.castHom ℝ) (hCA A h)
      rw [map_list_sum, List.map_map, map_one] at h1
      refine Eq.trans (congrArg List.sum (List.map_congr_left fun x _ => ?_)) h1
      simp
    · refine Or.inr ⟨?_, hCN A h⟩
      simp only [hc]
      split
      · rename_i h2
        have hT : cT lam r p q A = 0 := by
          by_contra hne
          obtain ⟨P, hP, e, he⟩ := Hf n hnf r p hr01 hp' A h2 hne
          exact h ⟨P, List.mem_cons_of_mem _ hP, e, he⟩
        have hN : adjN A = 0 := by
          by_contra hne
          obtain ⟨e, he⟩ := hadjA d n A hd1 hne
          exact h ⟨Padj, List.mem_cons_self, e, he⟩
        rw [hT, hN]
        simp
      · rfl
  obtain ⟨hsum, hbound⟩ := agg d n Ql c (fun P => ev (v P) r p τ) hC1 hcimg hcover
  have hPev : ∀ x : Pattern × ℕ,
      ev (MvPolynomial.C ((x.2 : ℝ)⁻¹) * v x.1) r p τ = ev (v x.1) r p τ / x.2 := by
    intro x
    unfold ev
    rw [map_mul, MvPolynomial.eval_C, div_eq_inv_mul]
  refine ⟨fun α => ?_, fun a b hab => ?_⟩
  · have hps : patSum lam r p τ α Ps = ∑ A : Finset (Torus d n), c A * Qf lam r p α A := by
      rw [hsum (Qf lam r p α)]
      unfold patSum
      rw [hPs, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      simp only [Function.comp, hPev]
    have hsplit : ∀ A : Finset (Torus d n), cT lam r p q A * Qf lam r p α A
        = c A * Qf lam r p α A + β * ((adjN A : ℝ) * Qf lam r p α A)
          + (if 2 ≤ A.card then 0 else cT lam r p q A * Qf lam r p α A) := by
      intro A
      simp only [hc]
      split
      · ring
      · rename_i h2
        have hN : adjN A = 0 := by
          by_contra hne
          exact h2 (pat_adjN_card A hne).ge
        rw [hN]
        simp
    have hsmall : ∑ A : Finset (Torus d n),
        (if 2 ≤ A.card then 0 else cT lam r p q A * Qf lam r p α A)
          = ev A₀ r p τ * Tsum lam r p α := by
      rw [pat_sum_small (fun A => cT lam r p q A * Qf lam r p α A)]
      · unfold Tsum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        have : cT lam r p q {w} = ev A₀ r p τ := H0 n hn0 z p hz hp w
        rw [this]
      · rw [hempty d n r p hd1 hr01 hp', zero_mul]
    rw [Finset.sum_congr rfl fun A _ => hsplit A, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsmall, ← Finset.mul_sum, pat_sum_adj, hps]
    unfold Bsum
    ring
  · have hk1 : patKer r p τ Ps a b
        ≤ ∑ A ∈ Finset.univ.filter (fun A : Finset (Torus d n) => a ∈ A ∧ b ∈ A), |c A| := by
      refine le_trans (le_of_eq ?_) (hbound a b)
      unfold patKer
      rw [hPs, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      simp only [Function.comp, hPev]
    have hk2 : ∑ A ∈ Finset.univ.filter (fun A : Finset (Torus d n) => a ∈ A ∧ b ∈ A), |c A|
        = ∑ A ∈ Finset.univ.filter (fun A : Finset (Torus d n) => a ∈ A ∧ b ∈ A),
          |cT lam r p q A - bCoef lam p z * τ ^ 3 * adjN A| := by
      refine Finset.sum_congr rfl fun A hA => ?_
      have h2 : 2 ≤ A.card :=
        Finset.one_lt_card.2 ⟨a, (Finset.mem_filter.1 hA).2.1, b, (Finset.mem_filter.1 hA).2.2, hab⟩
      simp only [hc]
      rw [ite_eq_left h2]
    have hW : ∀ (ℓ : ℕ) (x y : Torus d n), 0 ≤ (walkT d n ^ ℓ) x y := by
      intro ℓ
      induction ℓ with
      | zero =>
        intro x y
        rw [pow_zero, Matrix.one_apply]
        split <;> norm_num
      | succ ℓ ih =>
        intro x y
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun w _ => mul_nonneg (ih x w) (by unfold walkT; positivity)
    refine (hk1.trans (hk2.le.trans (Hk n hnk z p hz hp a b hab))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg hτ 3)) (Finset.sum_nonneg fun ℓ _ => hW ℓ a b)

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.patPiece_of_cut
