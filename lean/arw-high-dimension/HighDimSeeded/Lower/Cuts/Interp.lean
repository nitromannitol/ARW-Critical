/-
Cut of the rows `Interp1Stmt` and `Interp2Stmt` (o.336-343).

What the two share is one statement, `HeldInterpStmt`: for every bounded function `G` of the set of
visited sites of the held set and of an environment, which does not read the bits at the visited
sites, the terms with the coefficients `coefM G` sum to the expectation of `G` at the visited set
and at the environment left by the weak stabilization. The row (R1) is `G = G1`, the row (R2) is
`G = G2`.

  `ShiftStmt`       the release from a state with used instructions is the release on the
                    shifted instructions
  `MeasRelStmt`     the release from a hit state is measurable
  `HeldStateStmt`   after the weak stabilization: one particle at each visited held site,
                    sleepers or nothing elsewhere
  `FreshHeldStmt`   also the bits at the held sites which were not visited are fresh
  `CubeStmt`        multilinear interpolation on a finite cube of biased bits (no model)
  `HeldInterpStmt`  the shared statement
`interp_of_cut` proves `Interp1Stmt ∧ Interp2Stmt`, and `interp1Piece_of_cut`,
`interp2Piece_of_cut` the two rows with their hypotheses.
`UnreadStmt` (`Pieces3`) is a premise: the sleeper bits at unvisited sites may be drawn again. It is
one row for all its uses (also `R1ExactStmt`).

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Pieces3

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-! ## Objects -/

section
variable {d n : ℕ}

open scoped Classical in
/-- The held sites which are visited by the weak stabilization. -/
noncomputable def hitE (α : Torus d n →₀ ℕ) (S : Finset (Torus d n))
    (κ : KEnvV (Torus d n) d) : Finset (Torus d n) :=
  S.filter fun i => κ ∈ visT α S i

/-- The sites which hold a sleeper after the weak stabilization. -/
noncomputable def sleepB (α : Torus d n →₀ ℕ) (S : Finset (Torus d n))
    (κ : KEnvV (Torus d n) d) : Torus d n → Bool :=
  fun x => decide ((holdT α S κ).1 x = none)

/-- The environment left by the weak stabilization: its sleepers and the unused instructions. -/
noncomputable def restartK (α : Torus d n →₀ ℕ) (S : Finset (Torus d n))
    (κ : KEnvV (Torus d n) d) : KEnvV (Torus d n) d :=
  ((sleepB α S κ, (shiftK κ (holdT α S κ).2).1), (shiftK κ (holdT α S κ).2).2)

/-- The coefficients of the interpolation of `G` over the held set `S`. -/
noncomputable def interpK (lam r p : ℝ)
    (G : Finset (Torus d n) → KEnvV (Torus d n) d → ℝ) (S : Finset (Torus d n))
    (t' : Term d n) : ℝ :=
  if t'.1 = S ∧ t'.2.1 ⊆ t'.1 ∧ Disjoint t'.2.2 t'.1 then coefM lam r p G t'.2.1 t'.2.2 else 0

end

/-! ## Pieces -/

/-- The release reads the instructions from the counts of its initial state on, and never reads
the sleeper bits. -/
def ShiftStmt : Prop :=
  ∀ (V : Type) [DecidableEq V] (d : ℕ) (nxt : V → Fin d × Bool → V) (κ : KEnvV V d) (H : Set V)
    (j : V) (st : Conf V) (m : V → ℕ) (a : V → Bool) (k : ℕ),
    let q := levelW nxt ((a, fun x i => κ.1.2 x (m x + i)), fun x i => κ.2 x (m x + i)) H j
      (st, fun _ => 0) k
    levelW nxt κ H j (st, m) k = ((q.1.1, fun x => m x + q.1.2 x), q.2)

/-- The values of the release from a hit state are measurable. -/
def MeasRelStmt : Prop :=
  ∀ (d n : ℕ) (S : Finset (Torus d n)) (j : Torus d n) (E : Finset (Torus d n)) (k : ℕ)
    (v : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)),
    MeasurableSet {κ : KEnvV (Torus d n) d | relE κ S j E k = v}

/-- o.116-122: a held site which was visited keeps one active particle; every other site is empty
or holds a sleeper. -/
def HeldStateStmt : Prop :=
  LeastStmt → ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    p ∈ Set.Ico (0 : ℝ) 1 → ∀ (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)),
      ∀ᵐ κ ∂lawT d n lam r p, (holdT α S κ).1 = hitState (hitE α S κ) (sleepB α S κ)

/-- o.337-340: given the visited set, the other bits and the past of the stacks, the bits at the
held sites which were not visited are still independent with density `r`, and the unused
instructions and coins are fresh. -/
def FreshHeldStmt : Prop :=
  MeasStmt → FreshStmt → UnreadStmt →
    ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ Set.Ico (0 : ℝ) 1 → ∀ (α : Torus d n →₀ ℕ) (S : Finset (Torus d n))
        (f : Finset (Torus d n) → (Torus d n → Bool) → Ins d n → ℝ≥0∞),
        (∀ E b, Measurable (f E b)) →
          ∫⁻ κ, f (hitE α S κ) (sleepB α S κ) (shiftK κ (holdT α S κ).2) ∂lawT d n lam r p
            = ∫⁻ κ, ∫⁻ κ', f (hitE α S κ)
                (fun x => if x ∈ S \ hitE α S κ then κ'.1.1 x else sleepB α S κ x)
                (κ'.1.2, κ'.2) ∂lawT d n lam r p ∂lawT d n lam r p

/-- A function of a subset `E` of `S` and of bits outside `S` is the combination of the products
`1_{F' ⊆ E} Π_{C'} (a - r)` with the Möbius and Fourier coefficients. -/
def CubeStmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ (S : Finset V) (H : Finset V → (V → Bool) → ℝ),
      (∀ E a b, (∀ x, x ∉ S → a x = b x) → H E a = H E b) →
      ∀ E, E ⊆ S → ∀ a : V → Bool,
        H E a = ∑ F' ∈ S.powerset, ∑ C' ∈ Sᶜ.powerset,
          (∑ E' ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E'.card) *
              ∫ b, H E' b * ∏ x ∈ C', ((if b x then 1 else 0) - r)
                ∂Measure.pi (fun _ : V => coin01 r)) / (r * (1 - r)) ^ C'.card *
            ((if F' ⊆ E then 1 else 0) * ∏ x ∈ C', ((if a x then 1 else 0) - r))

/-- o.336-343: the interpolation over a held set. -/
def HeldInterpStmt : Prop :=
  LeastStmt → MeasStmt → HeldStateStmt → FreshHeldStmt → FreshStmt → UnreadStmt → CubeStmt →
    ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Ioo (0 : ℝ) 1 →
      p ∈ Set.Ico (0 : ℝ) 1 → ∀ (α : Torus d n →₀ ℕ) (S : Finset (Torus d n))
        (G : Finset (Torus d n) → KEnvV (Torus d n) d → ℝ),
        (∀ E κ, |G E κ| ≤ 1) → (∀ E, Measurable (G E)) →
        (∀ E (a b : Torus d n → Bool) (i : Ins d n), (∀ x, x ∉ E → a x = b x) →
          G E ((a, i.1), i.2) = G E ((b, i.1), i.2)) →
          ∑ t' : Term d n, interpK lam r p G S t' * Lt lam r p α t'
            = ∫ κ, G (hitE α S κ) (restartK α S κ) ∂lawT d n lam r p

/-! ## The sum -/

/-- A function of a value in a countable type with measurable level sets is measurable. -/
lemma meas_of_levels {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] [Countable β]
    (h : Ω → β) (hh : ∀ v, MeasurableSet {ω | h ω = v}) (g : β → γ) :
    Measurable fun ω => g (h ω) := by
  intro s _
  have : (fun ω => g (h ω)) ⁻¹' s = ⋃ v ∈ {v | g v ∈ s}, {ω | h ω = v} := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun v _ => hh v

section
variable {d n : ℕ}

/-- The release from a hit state reads the bits only through the hit state. -/
lemma relE_bits (shift : ShiftStmt) (S : Finset (Torus d n)) (j : Torus d n)
    (E : Finset (Torus d n)) (k : ℕ) (a b : Torus d n → Bool) (i : Ins d n)
    (hab : ∀ x, x ∉ E → a x = b x) :
    relE ((a, i.1), i.2) S j E k = relE ((b, i.1), i.2) S j E k := by
  have h0 : hitState E a = hitState E b := by
    funext x
    unfold hitState
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx, hab x hx]
  have h := shift _ d tstep ((a, i.1), i.2) (↑S) j (hitState E b) (fun _ => 0) b k
  simp only [Nat.zero_add] at h
  unfold relE
  dsimp only
  rw [h0, h]

lemma dlv_meas (rel : MeasRelStmt) (S : Finset (Torus d n)) (j : Torus d n)
    (E : Finset (Torus d n)) (b₀ : ℕ) (x : Torus d n) :
    MeasurableSet {κ : KEnvV (Torus d n) d | dlv κ S j E b₀ x} := by
  have : {κ : KEnvV (Torus d n) d | dlv κ S j E b₀ x}
      = ⋃ k ∈ Set.Iio b₀, {κ | x ∈ (relE κ S j E k).2} := by
    ext κ
    simp [dlv]
  rw [this]
  refine MeasurableSet.biUnion (Set.to_countable _) fun k _ => ?_
  have h := meas_of_levels (fun κ : KEnvV (Torus d n) d => relE κ S j E k)
    (rel d n S j E k) (fun v => decide (x ∈ v.2))
  have h' := h (measurableSet_singleton true)
  simpa [Set.preimage] using h'

open scoped Classical in
lemma hitProd_meas (rel : MeasRelStmt) (S F : Finset (Torus d n)) (j : Torus d n)
    (E : Finset (Torus d n)) (b₀ : ℕ) :
    Measurable fun κ : KEnvV (Torus d n) d =>
      ∏ i ∈ F, if i ∈ E ∨ dlv κ S j E b₀ i then (1 : ℝ) else 0 := by
  refine Finset.measurable_prod _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  by_cases hi : i ∈ E
  · simp [hi]
  · simpa [hi] using dlv_meas rel S j E b₀ i

lemma hitProd_bounds (F : Finset (Torus d n)) (P : Torus d n → Prop) [DecidablePred P] :
    0 ≤ (∏ i ∈ F, if P i then (1 : ℝ) else 0) ∧ (∏ i ∈ F, if P i then (1 : ℝ) else 0) ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => by split <;> norm_num,
    Finset.prod_le_one₀ (fun i _ => by split <;> norm_num) fun i _ => by split <;> norm_num⟩

lemma G1_bound (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (b₀ : ℕ) (S F C : Finset (Torus d n))
    (j : Torus d n) (E : Finset (Torus d n)) (κ : KEnvV (Torus d n) d) :
    |G1 r b₀ S F C j E κ| ≤ 1 := by
  classical
  unfold G1
  split
  · rw [abs_mul]
    have h1 := hitProd_bounds F fun i => i ∈ E ∨ dlv κ S j E b₀ i
    have h3 : |∏ i ∈ F, if i ∈ E ∨ dlv κ S j E b₀ i then (1 : ℝ) else 0| ≤ 1 := by
      rw [abs_of_nonneg h1.1]
      exact h1.2
    refine (mul_le_mul h3 ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun x _ => ?_
    rw [abs_le]
    obtain ⟨h0, h2⟩ := hr
    split <;> constructor <;> linarith
  · simp

lemma G2_bound (b₀ : ℕ) (S F : Finset (Torus d n)) (j : Torus d n) (E : Finset (Torus d n))
    (κ : KEnvV (Torus d n) d) : |G2 b₀ S F j E κ| ≤ 1 := by
  classical
  unfold G2
  split
  · have h1 := hitProd_bounds F fun i => i ∈ E ∨ dlv κ S j E b₀ i
    have h2 := hitProd_bounds F fun i => i ∈ E
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · simp

lemma G1_meas (rel : MeasRelStmt) (r : ℝ) (b₀ : ℕ) (S F C : Finset (Torus d n))
    (j : Torus d n) (E : Finset (Torus d n)) :
    Measurable (G1 (d := d) r b₀ S F C j E) := by
  classical
  unfold G1
  by_cases hj : j ∈ E
  · simp only [ite_eq_left hj]
    refine (hitProd_meas rel S F j E b₀).mul (Finset.measurable_prod _ fun x _ => ?_)
    exact meas_of_levels (fun κ : KEnvV (Torus d n) d => relE κ S j E b₀)
      (rel d n S j E b₀) (fun v => (if occW v.1.1 x then (1 : ℝ) else 0) - r)
  · simp only [ite_eq_right hj]
    exact measurable_const

lemma G2_meas (rel : MeasRelStmt) (b₀ : ℕ) (S F : Finset (Torus d n)) (j : Torus d n)
    (E : Finset (Torus d n)) : Measurable (G2 (d := d) b₀ S F j E) := by
  classical
  unfold G2
  by_cases hj : j ∈ E
  · simp only [ite_eq_left hj]
    exact (hitProd_meas rel S F j E b₀).sub measurable_const
  · simp only [ite_eq_right hj]
    exact measurable_const

/-- Where the state is a hit state, the release after the weak stabilization is the release from
that hit state on the restarted environment. -/
lemma relT_eq (shift : ShiftStmt) (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)) (j : Torus d n)
    (κ : KEnvV (Torus d n) d)
    (hκ : (holdT α (insert j S) κ).1
      = hitState (hitE α (insert j S) κ) (sleepB α (insert j S) κ)) (k : ℕ) :
    (relT α S j κ k).1.1 = (relE (restartK α (insert j S) κ) S j (hitE α (insert j S) κ) k).1.1 ∧
      (relT α S j κ k).2 = (relE (restartK α (insert j S) κ) S j (hitE α (insert j S) κ) k).2 := by
  have h := shift _ d tstep κ (↑S) j (holdT α (insert j S) κ).1 (holdT α (insert j S) κ).2
    (sleepB α (insert j S) κ) k
  have e : relE (restartK α (insert j S) κ) S j (hitE α (insert j S) κ) k
      = levelW tstep (restartK α (insert j S) κ) (↑S) j
          ((holdT α (insert j S) κ).1, fun _ => 0) k := by
    unfold relE
    rw [hκ]
    rfl
  rw [e]
  unfold relT
  dsimp only at h
  rw [show holdT α (insert j S) κ
    = ((holdT α (insert j S) κ).1, (holdT α (insert j S) κ).2) from rfl, h]
  exact ⟨rfl, rfl⟩

lemma mem_hitE (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)) (κ : KEnvV (Torus d n) d)
    (i : Torus d n) : i ∈ hitE α S κ ↔ i ∈ S ∧ κ ∈ visT α S i := by
  classical
  simp [hitE]

end

theorem interp_of_cut (least : LeastStmt) (meas : MeasStmt) (fresh : FreshStmt)
    (unread : UnreadStmt) (shift : ShiftStmt) (rel : MeasRelStmt) (state : HeldStateStmt)
    (freshH : FreshHeldStmt)
    (cube : CubeStmt) (share : HeldInterpStmt) : Interp1Stmt ∧ Interp2Stmt := by
  classical
  constructor
  · intro d n lam r p hd hlam hr hp α b₀ S F C j hwf _
    have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
    have key := share least meas state freshH fresh unread cube d n lam r p hd hlam hr hp α
      (insert j S) (G1 r b₀ S F C j) (G1_bound r hr b₀ S F C j) (G1_meas rel r b₀ S F C j)
      (fun E a b i hab => by
        have h : ∀ k, relE ((a, i.1), i.2) S j E k = relE ((b, i.1), i.2) S j E k :=
          fun k => relE_bits shift S j E k a b i hab
        unfold G1 dlv
        simp only [h]
        congr!)
    refine key.trans (integral_congr_ae ?_)
    filter_upwards [state least d n lam r p hd hlam hrI hp α (insert j S)] with κ hκ
    have hrel := relT_eq shift α S j κ hκ
    have hj : j ∈ hitE α (insert j S) κ ↔ κ ∈ visT α (insert j S) j := by
      simp [mem_hitE]
    unfold G1
    by_cases h : κ ∈ visT α (insert j S) j
    · rw [ite_eq_left (hj.2 h)]
      have h1 : ind (visT α (insert j S) j) κ = 1 := Set.indicator_of_mem h _
      rw [h1, one_mul]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hiS : i ∈ insert j S := Finset.mem_insert_of_mem (hwf.1 hi)
        have hv : κ ∈ visHat α b₀ S j i ↔ i ∈ hitE α (insert j S) κ ∨
            dlv (restartK α (insert j S) κ) S j (hitE α (insert j S) κ) b₀ i := by
          unfold visHat dlv
          rw [Set.mem_union, Set.mem_ofPred_eq, mem_hitE]
          simp only [(hrel _).2, hiS, true_and]
        simp only [ind, Set.indicator_apply, hv]
      · refine Finset.prod_congr rfl fun x _ => ?_
        have ho : κ ∈ occHat α b₀ S j x ↔
            occW (relE (restartK α (insert j S) κ) S j (hitE α (insert j S) κ) b₀).1.1 x
              = true := by
          unfold occHat
          rw [Set.mem_ofPred_eq, (hrel b₀).1]
        simp only [ind, Set.indicator_apply, ho]
    · rw [ite_eq_right (mt hj.1 h)]
      have h1 : ind (visT α (insert j S) j) κ = 0 := Set.indicator_of_notMem h _
      rw [h1, zero_mul, zero_mul]
  · intro d n lam r p hd hlam hr hp α b₀ S F j hFS hjS _
    have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
    have key := share least meas state freshH fresh unread cube d n lam r p hd hlam hr hp α
      S (G2 b₀ (S.erase j) F j) (G2_bound b₀ (S.erase j) F j) (G2_meas rel b₀ (S.erase j) F j)
      (fun E a b i hab => by
        have h : ∀ k, relE ((a, i.1), i.2) (S.erase j) j E k
            = relE ((b, i.1), i.2) (S.erase j) j E k :=
          fun k => relE_bits shift (S.erase j) j E k a b i hab
        unfold G2 dlv
        simp only [h]
        congr!)
    refine key.trans (integral_congr_ae ?_)
    filter_upwards [state least d n lam r p hd hlam hrI hp α S] with κ hκ
    have hins : insert j (S.erase j) = S := Finset.insert_erase hjS
    have hrel := relT_eq shift α (S.erase j) j κ (by rw [hins]; exact hκ)
    rw [hins] at hrel
    have hj : j ∈ hitE α S κ ↔ κ ∈ visT α S j := by simp [mem_hitE, hjS]
    unfold G2
    by_cases h : κ ∈ visT α S j
    · rw [ite_eq_left (hj.2 h)]
      have h1 : ind (visT α S j) κ = 1 := Set.indicator_of_mem h _
      rw [h1, one_mul]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hv : κ ∈ visHat α b₀ (S.erase j) j i ↔ i ∈ hitE α S κ ∨
            dlv (restartK α S κ) (S.erase j) j (hitE α S κ) b₀ i := by
          unfold visHat dlv
          rw [Set.mem_union, Set.mem_ofPred_eq, mem_hitE, hins]
          simp only [(hrel _).2, hFS hi, true_and]
        simp only [ind, Set.indicator_apply, hv]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hv : κ ∈ visT α S i ↔ i ∈ hitE α S κ := by simp [mem_hitE, hFS hi]
        simp only [ind, Set.indicator_apply, hv]
    · rw [ite_eq_right (mt hj.1 h)]
      have h1 : ind (visT α S j) κ = 0 := Set.indicator_of_notMem h _
      rw [h1, zero_mul]

theorem interp1Piece_of_cut (shift : ShiftStmt) (rel : MeasRelStmt) (state : HeldStateStmt)
    (freshH : FreshHeldStmt) (cube : CubeStmt) (share : HeldInterpStmt) : Interp1Piece :=
  fun least meas fresh unread =>
    (interp_of_cut least meas fresh unread shift rel state freshH cube share).1

theorem interp2Piece_of_cut (shift : ShiftStmt) (rel : MeasRelStmt) (state : HeldStateStmt)
    (freshH : FreshHeldStmt) (cube : CubeStmt) (share : HeldInterpStmt) : Interp2Piece :=
  fun least meas fresh unread =>
    (interp_of_cut least meas fresh unread shift rel state freshH cube share).2

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.interp_of_cut
#print axioms ArwHighDim.Seeded.Lower.LowerCut.interp1Piece_of_cut
#print axioms ArwHighDim.Seeded.Lower.LowerCut.interp2Piece_of_cut
