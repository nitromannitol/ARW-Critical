/-
Cut of the row `KernPiece` (`ord:eq:kern`, o.384-397).
  `LowStepsStmt`  after at most two releases a set of two or more sites is the root and one
                  other site, and appears after exactly two
  `DomPairStmt`   `rel:lem:tree` at two slots: tree domination bounds the sum over the roots
                  of the terms whose `F` holds `v` and `w` by powers of the walk
  `WalkFarStmt`   a walk of bounded length ends at a given site at distance two or more with
                  probability `O(τ^2)`
  `FreeStmt`      (in `Rules`) where the free releases are supported
`kernPiece_of_cut` (proved here) proves `KernPiece`:
the iteration of `TreeStepStmt`, the split of `cT` by the number of releases, and the adjacent and
the other pairs at two releases. The premise `SymInvStmt` is not used: `AdjStmt` holds at every
root.

Given elsewhere.
  `Cuts/TreeStep`   proves `TreeStepStmt`, a premise here; nothing of it is used again.
  `Cuts/Rules`      `FreeStmt`, `shift_mem`.
  `Cuts/Pat`        `pat_adjN_card`, `pat_tstep_ne`, `pat_large_list`; `PatStmt` takes `KernStmt`.
  `Cuts/Propag`     `prop_walk_nonneg`.
  `Proofs/Shared/Dom`       `pathE`, `pos_eq`, `dom_sum_le`.
  `Proofs/Shared/TorusWalk` the walk on the torus as the walk on `ℤ^d`.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Pat
import HighDimSeeded.Lower.Cuts.Propag

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-! ## Pieces -/

/-- o.388-390: one release cannot require two distinct hits. A set of two or more sites does not
appear after `0` or `1` releases, and after `2` releases it holds the root and has two sites. -/
def LowStepsStmt : Prop :=
  FreeStmt → ∀ (d n : ℕ) (lam r p : ℝ) (b₀ : ℕ) (v : Torus d n) (A : Finset (Torus d n)),
    2 ≤ A.card →
      aC lam r p b₀ v 0 A = 0 ∧ aC lam r p b₀ v 1 A = 0 ∧
      (aC lam r p b₀ v 2 A ≠ 0 → v ∈ A ∧ A.card = 2)

/-- `rel:lem:tree`, two slots: summing over the root puts one marked vertex under counting measure,
and the tree path to the other is a walk of as many steps as it has edges. -/
def DomPairStmt : Prop :=
  ∀ Ts : List Shape, ∃ (K : ℝ) (L : ℕ), 0 ≤ K ∧ ∀ (d n : ℕ), 0 < d → ∀ (C : ℝ)
    (Φ : Torus d n → Term d n → ℝ), 0 ≤ C → (∀ u, Dom C Ts u (Φ u)) →
      ∀ v w : Torus d n, v ≠ w →
        (∑ u : Torus d n, ∑ t : Term d n, if v ∈ t.2.1 ∧ w ∈ t.2.1 then |Φ u t| else 0)
          ≤ K * C * ∑ ℓ ∈ Finset.Icc 1 L, (walkT d n ^ ℓ) v w

/-- Used in o.392-393 for pairs which are not adjacent: the way back costs `τ^2`. -/
def WalkFarStmt : Prop :=
  ∀ L : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (d n : ℕ), 0 < d → ∀ v w : Torus d n, 2 ≤ tdist v w →
    ∀ m ∈ Finset.Icc 1 L, (walkT d n ^ m) w v ≤ K * tauOf d ^ 2

/-! ## The terms after `k` releases are dominated by trees which do not depend on `p₀` -/

/-- The tree with the root only, in the centred slot. -/
private def kernRoot : Shape where
  k := 0
  par := Fin.elim0
  earlier := fun i => i.elim0
  S := ∅
  F := ∅
  C := {0}

private lemma kern_dom_mono {d n : ℕ} {C C' : ℝ} {Ts : List Shape} {v : Torus d n}
    {Φ : Term d n → ℝ} (h : Dom C Ts v Φ) (hC : C ≤ C') : Dom C' Ts v Φ := by
  intro t
  refine (h t).trans (mul_le_mul_of_nonneg_right hC ?_)
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx
  positivity

private lemma kern_tau_pos {d : ℕ} (hd : 0 < d) : 0 < tauOf d := by
  unfold tauOf
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

private lemma kern_tau_le_one {d : ℕ} (hd : 0 < d) : tauOf d ≤ 1 := by
  unfold tauOf
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_one (by positivity)]
  linarith

private lemma kern_iter (step : TreeStepStmt) (lam : ℝ) (hlam : 0 < lam) (b₀ : ℕ) :
    ∀ k : ℕ, ∃ (C : ℝ) (Ts : List Shape), ∀ p₀ : ℝ, 0 < p₀ → ∃ d₀ : ℕ, Large d₀ fun d n =>
      0 < d ∧ ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ v : Torus d n,
        (∀ t, Phi lam (sOf lam + z * tauOf d) p b₀ v k t ≠ 0 → Wf t) ∧
        Dom (C * tauOf d ^ k) Ts v (Phi lam (sOf lam + z * tauOf d) p b₀ v k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, [kernRoot], fun p₀ _ => ⟨1, fun d hd => ⟨0, fun n _ => ⟨hd, fun z p _ _ v => ?_⟩⟩⟩⟩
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
        have h1 : (Finset.univ.filter fun e : Fin kernRoot.k → Fin d × Bool =>
            kernRoot.term v e = t) = Finset.univ := by
          refine Finset.filter_true_of_mem fun e _ => ?_
          rw [h]
          have hp : kernRoot.pos v e 0 = v := by rw [Shape.pos]
          simp [Shape.term, kernRoot] at hp ⊢
          exact hp
        have : IsEmpty (Fin kernRoot.k) := inferInstanceAs (IsEmpty (Fin 0))
        rw [h1, Finset.card_univ, Fintype.card_unique]
        simp [kernRoot]
      · rw [abs_zero]
        positivity
  | succ k ih =>
    obtain ⟨C, Ts, h⟩ := ih
    obtain ⟨C', Ts', hs⟩ := step lam hlam b₀ C Ts
    refine ⟨C', Ts', fun p₀ hp₀ => ?_⟩
    obtain ⟨d₀, h₀⟩ := h p₀ hp₀
    obtain ⟨d₁, h₁⟩ := hs p₀ hp₀
    refine ⟨max d₀ d₁, fun d hd => ?_⟩
    obtain ⟨n₀, hn₀⟩ := h₀ d ((le_max_left _ _).trans hd)
    obtain ⟨n₁, hn₁⟩ := h₁ d ((le_max_right _ _).trans hd)
    refine ⟨max n₀ n₁, fun n hn => ?_⟩
    obtain ⟨hd1, ha⟩ := hn₀ n ((le_max_left _ _).trans hn)
    have hb := hn₁ n ((le_max_right _ _).trans hn)
    refine ⟨hd1, fun z p hz hp v => ?_⟩
    have hτ := kern_tau_pos hd1
    set r := sOf lam + z * tauOf d with hr
    set τk := tauOf d ^ k with hτk
    have hτk0 : 0 < τk := pow_pos hτ k
    obtain ⟨hwf, hdom⟩ := ha z p hz hp v
    have e1 : ∀ t' : Term d n,
        (∑ t : Term d n, Phi lam r p b₀ v k t / τk * Next lam r p b₀ t t')
          = Phi lam r p b₀ v (k + 1) t' / τk := by
      intro t'
      rw [Phi, Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by ring
    have hb' := hb z p hz hp v (fun t => Phi lam r p b₀ v k t / τk)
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

/-! ## Pairs of sites on the torus -/

private lemma kern_flip {d n : ℕ} (a b : Torus d n) (e : Fin d × Bool) (h : tstep a e = b) :
    tstep b (e.1, !e.2) = a := by
  subst h
  funext i
  obtain ⟨j, s⟩ := e
  by_cases hi : i = j
  · subst hi
    cases s <;> simp [tstep]
  · simp [tstep, hi]

/-- On a torus of side at least four different steps lead to different sites. -/
private lemma kern_tstep_inj {d n : ℕ} (hn : 1 ≤ n) (v : Torus d n) :
    Function.Injective (tstep v) := by
  rintro ⟨i, s⟩ ⟨j, s'⟩ h
  have : Fact (1 < 2 * n + 2) := ⟨by omega⟩
  have h2 : (2 : ZMod (2 * n + 2)) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℕ) : ZMod (2 * n + 2)) = 0 := by exact_mod_cast h0
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 _).1 h1)
    omega
  have hij : i = j := by
    by_contra hij
    have h1 := congrFun h i
    simp only [tstep, Function.update_self, Function.update_of_ne hij] at h1
    have h3 : (if s then (1 : ZMod (2 * n + 2)) else -1) = 0 :=
      add_left_cancel (h1.trans (add_zero _).symm)
    split at h3
    · exact one_ne_zero h3
    · exact one_ne_zero (neg_eq_zero.1 h3)
  subst hij
  have h1 := congrFun h i
  simp only [tstep, Function.update_self] at h1
  have h3 := add_left_cancel h1
  cases s <;> cases s' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h3
  · rfl
  · exact absurd (by linear_combination -h3 : (2 : ZMod (2 * n + 2)) = 0) h2
  · exact absurd (by linear_combination h3 : (2 : ZMod (2 * n + 2)) = 0) h2
  · rfl

private lemma kern_adjN_adj {d n : ℕ} (hn : 1 ≤ n) (v : Torus d n) (e : Fin d × Bool) :
    adjN ({v, tstep v e} : Finset (Torus d n)) = 2 := by
  have hb := kern_flip v _ e rfl
  have hne : tstep v e ≠ v := pat_tstep_ne v e
  have h1 : (Finset.univ.filter fun y : Torus d n × (Fin d × Bool) =>
      ({y.1, tstep y.1 y.2} : Finset (Torus d n)) = {v, tstep v e})
        = {(v, e), (tstep v e, (e.1, !e.2))} := by
    ext ⟨x, f⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have hx : x ∈ ({v, tstep v e} : Finset (Torus d n)) := h ▸ Finset.mem_insert_self _ _
      have hy : tstep x f ∈ ({v, tstep v e} : Finset (Torus d n)) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl
      · rcases hy with hy | hy
        · exact absurd hy (pat_tstep_ne _ _)
        · exact Or.inl ⟨rfl, kern_tstep_inj hn _ hy⟩
      · rcases hy with hy | hy
        · exact Or.inr ⟨rfl, kern_tstep_inj hn _ (hy.trans hb.symm)⟩
        · exact absurd hy (pat_tstep_ne _ _)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · rw [hb, Finset.pair_comm]
  unfold adjN
  rw [h1, Finset.card_pair]
  intro h
  exact hne (congrArg Prod.fst h).symm

private lemma kern_walk_adj {d n : ℕ} (hn : 1 ≤ n) (v : Torus d n) (e : Fin d × Bool) :
    walkT d n v (tstep v e) = tauOf d := by
  have h1 : (Finset.univ.filter fun f : Fin d × Bool => tstep v f = tstep v e) = {e} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => kern_tstep_inj hn v h, fun h => h ▸ rfl⟩
  unfold walkT tauOf
  rw [h1, Finset.card_singleton, Nat.cast_one]

private lemma kern_adjN_far {d n : ℕ} (v w : Torus d n) (h : ∀ e, tstep v e ≠ w) :
    adjN ({v, w} : Finset (Torus d n)) = 0 := by
  unfold adjN
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, f⟩ _ hxf
  simp only at hxf
  have hx : x ∈ ({v, w} : Finset (Torus d n)) := hxf ▸ Finset.mem_insert_self _ _
  have hy : tstep x f ∈ ({v, w} : Finset (Torus d n)) :=
    hxf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl
  · rcases hy with hy | hy
    · exact pat_tstep_ne _ _ hy
    · exact h f hy
  · rcases hy with hy | hy
    · exact h _ (kern_flip _ _ _ hy)
    · exact pat_tstep_ne _ _ hy

private lemma kern_far {d n : ℕ} (v w : Torus d n) (hvw : v ≠ w) (h : ∀ e, tstep v e ≠ w) :
    2 ≤ tdist v w := by
  by_contra hc
  set f : Fin d → ℕ := fun i => ((v i - w i).valMinAbs).natAbs with hf
  have hsum : ∑ i, f i ≤ 1 := by
    unfold tdist at hc
    simp only [hf]
    omega
  have h0 : ∀ i, f i = 0 → v i = w i := by
    intro i hi
    simp only [hf, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] at hi
    exact sub_eq_zero.1 hi
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := Function.ne_iff.1 hvw
  have hfi : f i ≠ 0 := fun h => hi (h0 i h)
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have h1 : f i = 1 := by omega
  have h2 : ∀ j, j ≠ i → v j = w j := by
    intro j hj
    refine h0 j ?_
    have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    omega
  have h3 : v i - w i = 1 ∨ v i - w i = -1 := by
    have h4 := ZMod.coe_valMinAbs (v i - w i)
    simp only [hf] at h1
    rcases Int.natAbs_eq_iff.1 h1 with h5 | h5
    · rw [h5] at h4
      exact Or.inl (by simpa using h4.symm)
    · rw [h5] at h4
      exact Or.inr (by simpa using h4.symm)
  have key : ∀ b : Bool, w i = v i + (if b then 1 else -1) → False := by
    intro b hb
    refine h (i, b) ?_
    funext j
    unfold tstep
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, hb]
    · rw [Function.update_of_ne hj, h2 j hj]
  rcases h3 with h3 | h3
  · refine key false ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    linear_combination -h3
  · refine key true ?_
    simp only [↓reduceIte]
    linear_combination -h3

/-- The coefficients of the sets which hold `v` and `w` are bounded by the terms whose `F` does. -/
private lemma kern_aC_le {d n : ℕ} (lam r p : ℝ) (b₀ : ℕ) (u v w : Torus d n) (k : ℕ) :
    (∑ A ∈ Finset.univ.filter (fun A : Finset (Torus d n) => v ∈ A ∧ w ∈ A),
        |aC lam r p b₀ u k A|)
      ≤ ∑ t : Term d n, if v ∈ t.2.1 ∧ w ∈ t.2.1 then |Phi lam r p b₀ u k t| else 0 := by
  have h1 : ∀ A : Finset (Torus d n), |aC lam r p b₀ u k A|
      ≤ ∑ t : Term d n, if t.2.1 = A then |Phi lam r p b₀ u k t| else 0 := by
    intro A
    unfold aC
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    by_cases h : t.2.1 = A
    · rw [ite_eq_left h]
      split
      · rfl
      · rw [abs_zero]
        exact abs_nonneg _
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2), abs_zero]
  refine (Finset.sum_le_sum fun A _ => h1 A).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact le_rfl

/-! ## The row -/

theorem kernPiece_of_cut (low : LowStepsStmt) (pair : DomPairStmt) (far : WalkFarStmt)
    (free : FreeStmt) : KernPiece := by
  intro adj path step _ lam hlam q hq
  choose Ck Tk htree using kern_iter step lam hlam (2 * q)
  choose Kk Lk kk hpair using fun k => pair (Tk k)
  obtain ⟨L₁, hpath⟩ := path lam hlam (2 * q) (by omega)
  obtain ⟨Kf, kf, hfar⟩ := far L₁
  set L₀ := max (max L₁ 1) ((Finset.range q).sup Lk) with hL₀
  refine ⟨L₀, (le_max_right _ _).trans (le_max_left _ _), fun p₀ hp₀ => ?_⟩
  obtain ⟨Ca, da, hadj⟩ := adj lam hlam (2 * q) (by omega) p₀ hp₀
  obtain ⟨Cp, dp, hpa⟩ := hpath p₀ hp₀
  choose dk hdk using fun k => htree k p₀ hp₀
  obtain ⟨dT, hT⟩ := pat_large_list (List.range q) dk _ fun k _ => hdk k
  set CA := max Ca 0 with hCA
  set CP := max Cp 0 with hCP
  have hCA0 : 0 ≤ CA := le_max_right _ _
  have hCP0 : 0 ≤ CP := le_max_right _ _
  set E := ∑ k ∈ Finset.Ico 3 q, Kk k * max (Ck k) 0 with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ => mul_nonneg (kk k) (le_max_right _ _)
  refine ⟨2 * CA + CP * (Kf * L₁) + CP * (Kf * L₁) + E, max (max da dp) (max dT 1),
    fun d hd => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨hda, hdp⟩, hdT, hd1'⟩ := hd
  have hd1 : 0 < d := hd1'
  obtain ⟨na, Ha⟩ := hadj d hda
  obtain ⟨np, Hp⟩ := hpa d hdp
  obtain ⟨nT, HT⟩ := hT d hdT
  refine ⟨max (max na np) (max nT 1), fun n hn z p hz hp v w hvw => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hna, hnp⟩, hnT, hn1⟩ := hn
  set τ := tauOf d with hτdef
  set r := sOf lam + z * τ with hrdef
  have hτ0 : 0 < τ := kern_tau_pos hd1
  have hτ1 : τ ≤ 1 := kern_tau_le_one hd1
  set β := bCoef lam p z * τ ^ 3 with hβ
  set F := Finset.univ.filter (fun A : Finset (Torus d n) => v ∈ A ∧ w ∈ A) with hF
  set S := ∑ ℓ ∈ Finset.Icc 1 L₀, (walkT d n ^ ℓ) v w with hS
  have hW : ∀ (ℓ : ℕ) (x y : Torus d n), 0 ≤ (walkT d n ^ ℓ) x y := prop_walk_nonneg
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun ℓ _ => hW ℓ v w
  have hle : ∀ L ≤ L₀, (∑ ℓ ∈ Finset.Icc 1 L, (walkT d n ^ ℓ) v w) ≤ S := fun L hL =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hL)
      fun ℓ _ _ => hW ℓ v w
  have hFcard : ∀ A ∈ F, 2 ≤ A.card := fun A hA =>
    Finset.one_lt_card.2 ⟨v, (Finset.mem_filter.1 hA).2.1, w, (Finset.mem_filter.1 hA).2.2, hvw⟩
  set M : Finset (Torus d n) → ℝ :=
    fun A => (∑ u : Torus d n, aC lam r p (2 * q) u 2 A) - β * adjN A with hM
  -- the split by the number of releases
  have hsplit : ∀ A ∈ F, |cT lam r p q A - β * adjN A|
      ≤ |M A| + ∑ k ∈ Finset.Ico 3 q, ∑ u : Torus d n, |aC lam r p (2 * q) u k A| := by
    intro A hA
    have h1 : cT lam r p q A = (∑ u : Torus d n, aC lam r p (2 * q) u 2 A)
        + ∑ k ∈ Finset.Ico 3 q, ∑ u : Torus d n, aC lam r p (2 * q) u k A := by
      have h2 : ∀ u : Torus d n, (∑ k ∈ Finset.range q, aC lam r p (2 * q) u k A)
          = aC lam r p (2 * q) u 2 A + ∑ k ∈ Finset.Ico 3 q, aC lam r p (2 * q) u k A := by
        intro u
        obtain ⟨h0, h1, -⟩ := low free d n lam r p (2 * q) u A (hFcard A hA)
        rw [← Finset.sum_range_add_sum_Ico _ (show 3 ≤ q by omega)]
        simp [Finset.sum_range_succ, h0, h1]
      unfold cT
      rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    have h3 : cT lam r p q A - β * adjN A
        = M A + ∑ k ∈ Finset.Ico 3 q, ∑ u : Torus d n, aC lam r p (2 * q) u k A := by
      rw [h1]
      simp only [hM]
      ring
    rw [h3]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _)
  -- three releases or more
  have hlater : (∑ A ∈ F, ∑ k ∈ Finset.Ico 3 q, ∑ u : Torus d n,
      |aC lam r p (2 * q) u k A|) ≤ E * τ ^ 3 * S := by
    rw [Finset.sum_comm, hE, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk3, hkq⟩ := Finset.mem_Ico.1 hk
    have htk := (HT n hnT k (List.mem_range.2 hkq)).2 z p hz hp
    have hC0 : 0 ≤ max (Ck k) 0 * τ ^ k := mul_nonneg (le_max_right _ _) (pow_nonneg hτ0.le _)
    have h1 := hpair k d n hd1 (max (Ck k) 0 * τ ^ k)
      (fun u => Phi lam r p (2 * q) u k) hC0
      (fun u => kern_dom_mono (htk u).2
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hτ0.le _))) v w hvw
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun u _ => kern_aC_le lam r p (2 * q) u v w k).trans
      (h1.trans ?_)
    have hLk : Lk k ≤ L₀ :=
      (Finset.le_sup (Finset.mem_range.2 hkq)).trans (le_max_right _ _)
    have h2 : τ ^ k ≤ τ ^ 3 := pow_le_pow_of_le_one hτ0.le hτ1 hk3
    have h3 : 0 ≤ Kk k * max (Ck k) 0 := mul_nonneg (kk k) (le_max_right _ _)
    rw [← mul_assoc (Kk k)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 h3) (hle _ hLk)
      (Finset.sum_nonneg fun ℓ _ => hW ℓ v w) (mul_nonneg h3 (pow_nonneg hτ0.le _))
  -- two releases: only the set `{v, w}`
  have hmem : ({v, w} : Finset (Torus d n)) ∈ F :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hsingle : ∑ A ∈ F, |M A| = |M {v, w}| := by
    refine Finset.sum_eq_single_of_mem _ hmem fun A hA hne => ?_
    have hA2 : A.card ≠ 2 := by
      intro h2
      refine hne (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact (Finset.mem_filter.1 hA).2.1
        · rw [Finset.mem_singleton.1 hx]
          exact (Finset.mem_filter.1 hA).2.2
      · rw [h2, Finset.card_pair hvw]
    have h1 : ∀ u : Torus d n, aC lam r p (2 * q) u 2 A = 0 := by
      intro u
      by_contra h
      exact hA2 ((low free d n lam r p (2 * q) u A (hFcard A hA)).2.2 h).2
    have h2 : adjN A = 0 := by
      by_contra h
      exact hA2 (pat_adjN_card A h)
    simp [hM, h1, h2]
  have hroots : (∑ u : Torus d n, aC lam r p (2 * q) u 2 {v, w})
      = aC lam r p (2 * q) v 2 {v, w} + aC lam r p (2 * q) w 2 {v, w} := by
    refine Finset.sum_eq_add_of_mem v w (Finset.mem_univ _) (Finset.mem_univ _) hvw
      fun u _ hu => ?_
    by_contra h
    have h1 := ((low free d n lam r p (2 * q) u {v, w} (hFcard _ hmem)).2.2 h).1
    rcases Finset.mem_insert.1 h1 with h1 | h1
    · exact hu.1 h1
    · exact hu.2 (Finset.mem_singleton.1 h1)
  have htwo : |M {v, w}| ≤ (2 * CA + CP * (Kf * L₁) + CP * (Kf * L₁)) * τ ^ 3 * S := by
    have hX : 0 ≤ CP * (Kf * L₁) * τ ^ 3 * S :=
      mul_nonneg (mul_nonneg (mul_nonneg hCP0 (mul_nonneg kf (Nat.cast_nonneg _)))
        (pow_nonneg hτ0.le _)) hS0
    have hY : 0 ≤ 2 * CA * τ ^ 3 * S :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hτ0.le _)) hS0
    simp only [hM]
    rw [hroots]
    by_cases hadjc : ∃ e, tstep v e = w
    · obtain ⟨e, he⟩ := hadjc
      have h1 := Ha n hna z p hz hp v e
      have h2 := Ha n hna z p hz hp w (e.1, !e.2)
      rw [kern_flip v w e he, Finset.pair_comm w v] at h2
      rw [he] at h1
      have hN : adjN ({v, w} : Finset (Torus d n)) = 2 := he ▸ kern_adjN_adj hn1 v e
      have hP : τ ≤ S := by
        have h3 : (walkT d n ^ 1) v w = τ := by
          rw [pow_one, ← he]
          exact kern_walk_adj hn1 v e
        rw [← h3]
        exact Finset.single_le_sum (f := fun ℓ => (walkT d n ^ ℓ) v w) (fun ℓ _ => hW ℓ v w)
          (Finset.mem_Icc.2 ⟨le_rfl, (le_max_right _ _).trans (le_max_left _ _)⟩)
      have h4 : Ca * τ ^ 4 ≤ CA * τ ^ 3 * S := by
        rw [pow_succ τ 3, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hτ0.le _))
          hP hτ0.le (mul_nonneg hCA0 (pow_nonneg hτ0.le _))
      rw [hN, Nat.cast_ofNat]
      have h5 : aC lam r p (2 * q) v 2 {v, w} + aC lam r p (2 * q) w 2 {v, w} - β * 2
          = (aC lam r p (2 * q) v 2 {v, w} - β) + (aC lam r p (2 * q) w 2 {v, w} - β) := by ring
      rw [h5]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (h1.trans h4) (h2.trans h4)).trans ?_
      linarith
    · have hfa : ∀ e, tstep v e ≠ w := fun e h => hadjc ⟨e, h⟩
      have htd := kern_far v w hvw hfa
      have htd' := kern_far w v hvw.symm fun e h => hfa _ (kern_flip w v e h)
      have h1 := Hp n hnp z p hz hp v w htd
      have h2 := Hp n hnp z p hz hp w v htd'
      rw [Finset.pair_comm w v] at h2
      have hN : adjN ({v, w} : Finset (Torus d n)) = 0 := kern_adjN_far v w hfa
      have hfw := hfar d n hd1 v w htd
      set S₁ := ∑ m ∈ Finset.Icc 1 L₁, (walkT d n ^ m) v w with hS₁
      have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun ℓ _ => hW ℓ v w
      have hS₁S : S₁ ≤ S := hle _ ((le_max_left _ _).trans (le_max_left _ _))
      have hback : (∑ m ∈ Finset.Icc 1 L₁, (walkT d n ^ m) w v) ≤ L₁ * (Kf * τ ^ 2) := by
        refine (Finset.sum_le_sum hfw).trans (le_of_eq ?_)
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      have hback0 : 0 ≤ ∑ m ∈ Finset.Icc 1 L₁, (walkT d n ^ m) w v :=
        Finset.sum_nonneg fun ℓ _ => hW ℓ w v
      have hfin : ∀ x : ℝ, x ≤ Cp * τ * (S₁ * ∑ m ∈ Finset.Icc 1 L₁, (walkT d n ^ m) w v) →
          x ≤ CP * (Kf * L₁) * τ ^ 3 * S := by
        intro x hx
        refine hx.trans ?_
        refine (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ0.le)
          (mul_le_mul hS₁S hback hback0 hS0) (mul_nonneg hS₁0 hback0)
          (mul_nonneg hCP0 hτ0.le)).trans (le_of_eq ?_)
        ring
      rw [← Finset.sum_mul_sum] at h1 h2
      rw [mul_comm (∑ m ∈ Finset.Icc 1 L₁, (walkT d n ^ m) w v)] at h2
      rw [hN, Nat.cast_zero, mul_zero, sub_zero]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (hfin _ h1) (hfin _ h2)).trans ?_
      linarith
  -- assembly
  refine (Finset.sum_le_sum hsplit).trans ?_
  rw [Finset.sum_add_distrib, hsingle]
  refine (add_le_add htwo hlater).trans (le_of_eq ?_)
  ring

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.kernPiece_of_cut
