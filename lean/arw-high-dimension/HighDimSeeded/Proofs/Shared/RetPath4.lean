import HighDimSeeded.Proofs.GapLaw
import HighDimSeeded.Proofs.Shared.RetPath
import HighDimSeeded.Proofs.Shared.RetReduce

/-!
The return to `v` along a given path of four steps, from a state in which `v` is held and the stacks
are unused (`d4:lem:expansion`, l.259-264). A path is a square `v, a, y, k, v`, or it goes
`v, a, y, a, v`, with `a = nbr v e`, `y = nbr a f` and `k = nbr v f`.

* `along B v π`: the event on the stacks, where `B x` says that there is a sleeper at `x`.
* `along_weight`: its probability is `weight` up to a factor in `[1 - 3 τ, 1]`.
* `along_two`: two different paths together have probability at most `16 τ ^ 5`.
* `retFrom_along`: the event gives a return through the sites of the path.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace RetPath4

open RetReduce (LegalFrom)

variable {d : ℕ}

/-! ### The events at one site -/

/-- The jump number `n` of a stack is retained and goes in the direction `g`. -/
def Hit (I : ℕ → Instr d) (c : ℕ → Bool) (n : ℕ) (g : Fin d × Bool) : Prop :=
  jumpDir I n = nbr (0 : Site d) g ∧ c (jumpAt I n) = true

/-- One particle arrives, at a sleeper if `b`, and a retained jump in the direction `g` follows. -/
def Sends (b : Bool) (g : Fin d × Bool) (I : ℕ → Instr d) (c : ℕ → Bool) : Prop :=
  ((b = true ∨ gapBit I 0 = false) ∧ Hit I c 0 g) ∨
    (b = true ∧ gapBit I 1 = false ∧ Hit I c 1 g)

/-- One particle arrives and a retained jump in the direction `g` follows; then a second particle
arrives and a retained jump in the direction `h` follows. -/
def Twice (b : Bool) (g h : Fin d × Bool) (I : ℕ → Instr d) (c : ℕ → Bool) : Prop :=
  (b = true ∧ gapBit I 1 = true ∧ Hit I c 0 g ∧
      (Hit I c 1 h ∨ gapBit I 2 = false ∧ Hit I c 2 h)) ∨
    (b = true ∧ gapBit I 1 = false ∧ (Hit I c 0 g ∨ Hit I c 1 g) ∧
      gapBit I 2 = false ∧ Hit I c 2 h) ∨
    (b = false ∧ gapBit I 0 = false ∧ gapBit I 1 = false ∧ Hit I c 0 g ∧ Hit I c 1 h)

/-! ### A stack read jump by jump -/

/-- Sleep run present, direction and retention of each jump. -/
abbrev Jumps (d : ℕ) := ℕ → Bool × Site d × Bool

/-- A stack and its retention bits, read jump by jump. -/
noncomputable def read (I : ℕ → Instr d) (c : ℕ → Bool) : Jumps d :=
  fun n => (gapBit I n, jumpDir I n, c (jumpAt I n))

/-- No sleep instruction before the jump. -/
def noGap : Set (Bool × Site d × Bool) := {q | q.1 = false}

/-- A sleep instruction before the jump. -/
def gap : Set (Bool × Site d × Bool) := {q | q.1 = true}

/-- A retained jump in the direction `g`. -/
def hit (g : Fin d × Bool) : Set (Bool × Site d × Bool) := {q | q.2 = (nbr (0 : Site d) g, true)}

/-- A condition on each of the first three jumps. -/
def cyl (A B C : Set (Bool × Site d × Bool)) : Set (Jumps d) :=
  {t | t 0 ∈ A ∧ t 1 ∈ B ∧ t 2 ∈ C}

/-- `Sends` on the jumps. -/
def sendsSet (b : Bool) (g : Fin d × Bool) : Set (Jumps d) :=
  if b = true then cyl (hit g) Set.univ Set.univ ∪ cyl Set.univ (noGap ∩ hit g) Set.univ
  else cyl (noGap ∩ hit g) Set.univ Set.univ

/-- `Twice` on the jumps. -/
def twiceSet (b : Bool) (g h : Fin d × Bool) : Set (Jumps d) :=
  if b = true then
    (cyl (hit g) (gap ∩ hit h) Set.univ ∪ cyl (hit g) gap (noGap ∩ hit h)) ∪
      (cyl (hit g) noGap (noGap ∩ hit h) ∪ cyl Set.univ (noGap ∩ hit g) (noGap ∩ hit h))
  else cyl (noGap ∩ hit g) (noGap ∩ hit h) Set.univ

lemma read_mem_hit (I : ℕ → Instr d) (c : ℕ → Bool) (n : ℕ) (g : Fin d × Bool) :
    read I c n ∈ hit g ↔ Hit I c n g := by
  simp [read, hit, Hit, Prod.ext_iff]

lemma read_mem_noGap (I : ℕ → Instr d) (c : ℕ → Bool) (n : ℕ) :
    read I c n ∈ (noGap : Set (Bool × Site d × Bool)) ↔ gapBit I n = false := Iff.rfl

lemma read_mem_gap (I : ℕ → Instr d) (c : ℕ → Bool) (n : ℕ) :
    read I c n ∈ (gap : Set (Bool × Site d × Bool)) ↔ gapBit I n = true := Iff.rfl

lemma read_mem_sends (b : Bool) (g : Fin d × Bool) (I : ℕ → Instr d) (c : ℕ → Bool) :
    read I c ∈ sendsSet b g ↔ Sends b g I c := by
  cases b <;>
    simp [sendsSet, Sends, cyl, read_mem_hit, read_mem_noGap, Set.mem_inter_iff]

lemma read_mem_twice (b : Bool) (g h : Fin d × Bool) (I : ℕ → Instr d) (c : ℕ → Bool) :
    read I c ∈ twiceSet b g h ↔ Twice b g h I c := by
  cases b
  · simp [twiceSet, Twice, cyl, read_mem_hit, read_mem_noGap, Set.mem_inter_iff]
    tauto
  · simp [twiceSet, Twice, cyl, read_mem_hit, read_mem_noGap, read_mem_gap, Set.mem_inter_iff]
    tauto

/-! ### The law of the jumps at one site -/

/-- The law of one jump. -/
noncomputable def cellLaw (d : ℕ) (lam p : ℝ) : Measure (Bool × Site d × Bool) :=
  (coin01 (sOf lam)).prod ((stepLaw d).prod (coin01 p))

instance (lam p : ℝ) : IsProbabilityMeasure (cellLaw d lam p) := by
  unfold cellLaw; infer_instance

/-- The law of the jumps at one site. -/
noncomputable def siteLaw (d : ℕ) (lam p : ℝ) : Measure (Jumps d) :=
  Measure.infinitePi fun _ : ℕ => cellLaw d lam p

instance (lam p : ℝ) : IsProbabilityMeasure (siteLaw d lam p) := by
  unfold siteLaw; infer_instance

lemma meas_cell (S : Set (Bool × Site d × Bool)) : MeasurableSet S :=
  (Set.to_countable S).measurableSet

lemma meas_at (n : ℕ) (S : Set (Bool × Site d × Bool)) :
    MeasurableSet {t : Jumps d | t n ∈ S} :=
  measurable_pi_apply n (meas_cell S)

lemma meas_cyl (A B C : Set (Bool × Site d × Bool)) : MeasurableSet (cyl A B C) :=
  (meas_at 0 A).inter ((meas_at 1 B).inter (meas_at 2 C))

lemma meas_sends (b : Bool) (g : Fin d × Bool) : MeasurableSet (sendsSet b g) := by
  unfold sendsSet
  split
  · exact (meas_cyl _ _ _).union (meas_cyl _ _ _)
  · exact meas_cyl _ _ _

lemma meas_twice (b : Bool) (g h : Fin d × Bool) : MeasurableSet (twiceSet b g h) := by
  unfold twiceSet
  split
  · exact ((meas_cyl _ _ _).union (meas_cyl _ _ _)).union
      ((meas_cyl _ _ _).union (meas_cyl _ _ _))
  · exact meas_cyl _ _ _

lemma cyl_real (lam p : ℝ) (A B C : Set (Bool × Site d × Bool)) :
    (siteLaw d lam p).real (cyl A B C)
      = (cellLaw d lam p).real A * (cellLaw d lam p).real B * (cellLaw d lam p).real C := by
  have e : (cyl A B C : Set (Jumps d))
      = Set.pi (Finset.range 3 : Finset ℕ)
          (fun n => if n = 0 then A else if n = 1 then B else C) := by
    ext t
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨h0, h1, h2⟩ n hn
      match n, hn with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
    · intro h
      exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega)⟩
  rw [e, siteLaw, measureReal_def,
    Measure.infinitePi_pi _ (fun n _ => meas_cell _), ENNReal.toReal_prod]
  simp [Finset.prod_range_succ, measureReal_def]

/-! ### The probabilities of one jump -/

section Cell

variable {lam p : ℝ}

lemma sOf_mem (hlam : 0 < lam) : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sOf
  exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

lemma uOf_nonneg (hlam : 0 < lam) : 0 ≤ uOf lam := by
  have := (sOf_mem hlam).2
  unfold uOf; linarith

lemma uOf_le_one (hlam : 0 < lam) : uOf lam ≤ 1 := by
  have := (sOf_mem hlam).1
  unfold uOf; linarith

lemma coin_real_true {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (coin01 x).real {true} = x := by
  rw [measureReal_def, Sq_coin_true x hx, ENNReal.toReal_ofReal hx.1]

lemma coin_real_false {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (coin01 x).real {false} = 1 - x := by
  have e : ({false} : Set Bool) = {true}ᶜ := by
    ext b; cases b <;> simp
  rw [e, probReal_compl_eq_one_sub (MeasurableSet.singleton _), coin_real_true hx]

lemma step_real (hd : 0 < d) (g : Fin d × Bool) :
    (stepLaw d).real {nbr (0 : Site d) g} = tauOf d := by
  have hsum : (∑ e : Fin d × Bool,
      Measure.dirac (nbr (0 : Site d) e) {nbr (0 : Site d) g}) = 1 := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro e _ he
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton _)]
      exact Set.indicator_of_notMem (fun h => he (Sq_nbr_inj (Set.mem_singleton_iff.1 h))) _
    · simp
  rw [measureReal_def, stepLaw, ite_eq_left hd]
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  rw [hsum, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, tauOf]
  push_cast
  rw [one_div]

lemma real_prod3 (lam p : ℝ) (G : Set Bool) (D : Set (Site d)) (C : Set Bool) :
    (cellLaw d lam p).real (G ×ˢ (D ×ˢ C))
      = (coin01 (sOf lam)).real G * ((stepLaw d).real D * (coin01 p).real C) := by
  rw [cellLaw, measureReal_prod_prod, measureReal_prod_prod]

variable (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
include hd hlam hp

omit hlam in
lemma cell_hit (g : Fin d × Bool) : (cellLaw d lam p).real (hit g) = p * tauOf d := by
  have e : (hit g : Set (Bool × Site d × Bool))
      = Set.univ ×ˢ ({nbr (0 : Site d) g} ×ˢ {true}) := by
    ext q; simp [hit, Prod.ext_iff]
  rw [e, real_prod3, probReal_univ, step_real hd, coin_real_true hp]
  ring

lemma cell_noGap_hit (g : Fin d × Bool) :
    (cellLaw d lam p).real (noGap ∩ hit g) = uOf lam * (p * tauOf d) := by
  have e : (noGap ∩ hit g : Set (Bool × Site d × Bool))
      = {false} ×ˢ ({nbr (0 : Site d) g} ×ˢ {true}) := by
    ext q; simp [noGap, hit, Prod.ext_iff]
  rw [e, real_prod3, coin_real_false (sOf_mem hlam), step_real hd, coin_real_true hp, uOf]
  ring

lemma cell_gap_hit (g : Fin d × Bool) :
    (cellLaw d lam p).real (gap ∩ hit g) = (1 - uOf lam) * (p * tauOf d) := by
  have e : (gap ∩ hit g : Set (Bool × Site d × Bool))
      = {true} ×ˢ ({nbr (0 : Site d) g} ×ˢ {true}) := by
    ext q; simp [gap, hit, Prod.ext_iff]
  rw [e, real_prod3, coin_real_true (sOf_mem hlam), step_real hd, coin_real_true hp, uOf]
  ring

omit hd hp in
lemma cell_noGap (hd : 0 < d) : (cellLaw d lam p).real noGap = uOf lam := by
  have e : (noGap : Set (Bool × Site d × Bool)) = {false} ×ˢ (Set.univ ×ˢ Set.univ) := by
    ext q; simp [noGap]
  have _ := hd
  rw [e, real_prod3, coin_real_false (sOf_mem hlam), probReal_univ, probReal_univ, uOf]
  ring

omit hd hp in
lemma cell_gap (hd : 0 < d) : (cellLaw d lam p).real gap = 1 - uOf lam := by
  have e : (gap : Set (Bool × Site d × Bool)) = {true} ×ˢ (Set.univ ×ˢ Set.univ) := by
    ext q; simp [gap]
  have _ := hd
  rw [e, real_prod3, coin_real_true (sOf_mem hlam), probReal_univ, probReal_univ, uOf]
  ring

/-- The probability of `Sends`. -/
lemma sends_real (b : Bool) (g : Fin d × Bool) :
    (siteLaw d lam p).real (sendsSet b g)
      = p * tauOf d * (uOf lam + (1 - uOf lam * (p * tauOf d)) * (b.toNat : ℝ)) := by
  cases b
  · simp only [sendsSet, Bool.false_eq_true, ite_false, cyl_real, probReal_univ,
      cell_noGap_hit hd hlam hp, Bool.toNat_false, Nat.cast_zero]
    ring
  · have hi : (cyl (hit g) Set.univ Set.univ ∩ cyl Set.univ (noGap ∩ hit g) Set.univ
        : Set (Jumps d)) = cyl (hit g) (noGap ∩ hit g) Set.univ := by
      ext t; simp [cyl]
    have h := measureReal_union_add_inter (μ := siteLaw d lam p)
      (s := cyl (hit g) Set.univ Set.univ) (t := cyl Set.univ (noGap ∩ hit g) Set.univ)
      (meas_cyl _ _ _)
    rw [hi] at h
    simp only [cyl_real, probReal_univ, cell_noGap_hit hd hlam hp, cell_hit hd hp] at h
    simp only [sendsSet, ite_true, Bool.toNat_true, Nat.cast_one]
    linear_combination h

/-- The probability of `Twice`. -/
lemma twice_real (b : Bool) (g h : Fin d × Bool) :
    (siteLaw d lam p).real (twiceSet b g h)
      = (p * tauOf d) ^ 2
          * (uOf lam ^ 2 + (b.toNat : ℝ) * (1 - uOf lam * (p * tauOf d))) := by
  cases b
  · simp only [twiceSet, Bool.false_eq_true, ite_false, cyl_real, probReal_univ,
      cell_noGap_hit hd hlam hp, Bool.toNat_false, Nat.cast_zero]
    ring
  · set X1 : Set (Jumps d) := cyl (hit g) (gap ∩ hit h) Set.univ with hX1
    set X2 : Set (Jumps d) := cyl (hit g) gap (noGap ∩ hit h) with hX2
    set Y1 : Set (Jumps d) := cyl (hit g) noGap (noGap ∩ hit h) with hY1
    set Y2 : Set (Jumps d) := cyl Set.univ (noGap ∩ hit g) (noGap ∩ hit h) with hY2
    have hX : (X1 ∩ X2) = cyl (hit g) (gap ∩ hit h) (noGap ∩ hit h) := by
      ext t; simp only [hX1, hX2, cyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ]; tauto
    have hY : (Y1 ∩ Y2) = cyl (hit g) (noGap ∩ hit g) (noGap ∩ hit h) := by
      ext t; simp only [hY1, hY2, cyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ]; tauto
    have hdis : Disjoint (X1 ∪ X2) (Y1 ∪ Y2) := by
      have h1 : ∀ t ∈ X1 ∪ X2, (t 1).1 = true := by
        rintro t (ht | ht)
        · exact ht.2.1.1
        · exact ht.2.1
      have h2 : ∀ t ∈ Y1 ∪ Y2, (t 1).1 = false := by
        rintro t (ht | ht)
        · exact ht.2.1
        · exact ht.2.1.1
      refine Set.disjoint_left.2 fun t a b => ?_
      have := (h1 t a).symm.trans (h2 t b)
      exact Bool.noConfusion this
    have ex := measureReal_union_add_inter (μ := siteLaw d lam p) (s := X1) (t := X2)
      (meas_cyl _ _ _)
    have ey := measureReal_union_add_inter (μ := siteLaw d lam p) (s := Y1) (t := Y2)
      (meas_cyl _ _ _)
    rw [hX] at ex
    rw [hY] at ey
    simp only [hX1, hX2, hY1, hY2, cyl_real, probReal_univ, cell_noGap_hit hd hlam hp,
      cell_gap_hit hd hlam hp, cell_hit hd hp, cell_gap hlam hd,
      cell_noGap hlam hd] at ex ey
    have e := measureReal_union (μ := siteLaw d lam p) hdis
      ((meas_cyl _ _ _).union (meas_cyl _ _ _))
    simp only [twiceSet, ite_true, ← hX1, ← hX2, ← hY1, ← hY2, Bool.toNat_true, Nat.cast_one]
    rw [e]
    simp only [hX1, hX2, hY1, hY2]
    linear_combination ex + ey

/-- Two directions from one site cost a factor more. -/
lemma sends_two (b : Bool) {g g' : Fin d × Bool} (hg : g ≠ g') :
    (siteLaw d lam p).real (sendsSet b g ∩ sendsSet b g') ≤ 2 * (p * tauOf d) ^ 2 := by
  have hne : ∀ q : Bool × Site d × Bool, q ∈ hit g → q ∈ hit g' → False := by
    intro q h h'
    have := h.symm.trans h'
    exact hg (Sq_nbr_inj (Prod.ext_iff.1 this).1)
  have hq0 : 0 ≤ p * tauOf d := mul_nonneg hp.1 (Sq_tau_pos d hd).le
  cases b
  · have e : (sendsSet false g ∩ sendsSet false g' : Set (Jumps d)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun t ht => ?_
      simp only [sendsSet, Bool.false_eq_true, ite_false] at ht
      exact hne _ ht.1.1.2 ht.2.1.2
    rw [e, measureReal_empty]
    positivity
  · have hsub : (sendsSet true g ∩ sendsSet true g' : Set (Jumps d))
        ⊆ cyl (hit g) (noGap ∩ hit g') Set.univ ∪ cyl (hit g') (noGap ∩ hit g) Set.univ := by
      rintro t ⟨h, h'⟩
      simp only [sendsSet, ite_true] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact (hne _ h.1 h'.1).elim
      · exact Or.inl ⟨h.1, h'.2.1, Set.mem_univ _⟩
      · exact Or.inr ⟨h'.1, h.2.1, Set.mem_univ _⟩
      · exact (hne _ h.2.1.2 h'.2.1.2).elim
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    simp only [cyl_real, probReal_univ, cell_noGap_hit hd hlam hp, cell_hit hd hp]
    have hu := uOf_le_one hlam
    nlinarith [mul_le_mul_of_nonneg_right hu (mul_nonneg hq0 hq0)]

lemma sends_le (b : Bool) (g : Fin d × Bool) :
    (siteLaw d lam p).real (sendsSet b g) ≤ 2 * (p * tauOf d) := by
  have hq0 : 0 ≤ p * tauOf d := mul_nonneg hp.1 (Sq_tau_pos d hd).le
  have hu0 := uOf_nonneg hlam
  have hu1 := uOf_le_one hlam
  rw [sends_real hd hlam hp, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ hq0
  have := mul_nonneg hu0 hq0
  cases b <;> simp <;> linarith

end Cell

/-! ### The paths -/

/-- A path: whether it is a square, the first direction and the second. -/
abbrev Path (d : ℕ) := Bool × (Fin d × Bool) × (Fin d × Bool)

/-- A square turns; the other paths do not come back to `v` after two steps. -/
def Ok (π : Path d) : Prop :=
  if π.1 = true then π.2.2.1 ≠ π.2.1.1 else π.2.2 ≠ Sq_back π.2.1

/-- The first site of the path. -/
abbrev ptA (v : Site d) (π : Path d) : Site d := nbr v π.2.1

/-- The second site of the path. -/
abbrev ptY (v : Site d) (π : Path d) : Site d := nbr (nbr v π.2.1) π.2.2

/-- The third site of a square. -/
abbrev ptK (v : Site d) (π : Path d) : Site d := nbr v π.2.2

/-- The sites of the path other than `v`. -/
def verts (v : Site d) (π : Path d) : Finset (Site d) :=
  if π.1 = true then {ptA v π, ptY v π, ptK v π} else {ptA v π, ptY v π}

/-- The condition at each site of the path. -/
def ev (B : Site d → Bool) (v : Site d) (π : Path d) (x : Site d) : Set (Jumps d) :=
  if x = v then sendsSet false π.2.1
  else if x = ptA v π then
    (if π.1 = true then sendsSet (B x) π.2.2 else twiceSet (B x) π.2.2 (Sq_back π.2.1))
  else if x = ptY v π then
    sendsSet (B x) (if π.1 = true then Sq_back π.2.1 else Sq_back π.2.2)
  else sendsSet (B x) (Sq_back π.2.2)

/-- The return to `v` along the path `π`, on unused stacks. -/
def along (B : Site d → Bool) (v : Site d) (π : Path d) : Set (Sq_Xi d) :=
  {ξ | ∀ x ∈ insert v (verts v π), read (ξ.1 x) (ξ.2 x) ∈ ev B v π x}

/-- The main term of the probability of `along`. -/
noncomputable def weight (lam p : ℝ) (B : Site d → Bool) (v : Site d) (π : Path d) : ℝ :=
  uOf lam * (p * tauOf d) ^ 4 *
    if π.1 = true then
      (uOf lam + ((B (ptA v π)).toNat : ℝ)) * (uOf lam + ((B (ptY v π)).toNat : ℝ))
        * (uOf lam + ((B (ptK v π)).toNat : ℝ))
    else (uOf lam ^ 2 + ((B (ptA v π)).toNat : ℝ)) * (uOf lam + ((B (ptY v π)).toNat : ℝ))

/-! ### Which sites differ -/

/-- The sum of the coordinates, which changes by one along a step. -/
private def tot (x : Site d) : ℤ := ∑ i, x i

private lemma nbr_eq (x : Site d) (g : Fin d × Bool) :
    nbr x g = x + Pi.single g.1 (if g.2 = true then 1 else -1) := by
  funext i
  rcases eq_or_ne i g.1 with h | h
  · subst h; simp [nbr]
  · simp [nbr, h]

private lemma tot_nbr (x : Site d) (g : Fin d × Bool) :
    tot (nbr x g) = tot x + (if g.2 = true then 1 else -1) := by
  rw [nbr_eq, tot, tot]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true]

lemma two_ne_one (v : Site d) (e f g : Fin d × Bool) : nbr (nbr v e) f ≠ nbr v g := by
  intro h
  have := congrArg tot h
  rw [tot_nbr, tot_nbr, tot_nbr] at this
  split_ifs at this <;> omega

lemma nbr_comm (v : Site d) (e f : Fin d × Bool) : nbr (nbr v e) f = nbr (nbr v f) e := by
  simp only [nbr_eq]
  exact add_right_comm _ _ _

lemma nbr_nbr_back (v : Site d) (e : Fin d × Bool) : nbr (nbr v e) (Sq_back e) = v :=
  (Sq_nbr_back v e (Sq_back e)).2 rfl

lemma nbr_back_nbr (v : Site d) (e f : Fin d × Bool) :
    nbr (nbr (nbr v e) f) (Sq_back e) = nbr v f := by
  rw [nbr_comm v e f, nbr_nbr_back]

lemma Ok.ne_back {π : Path d} (h : Ok π) : π.2.2 ≠ Sq_back π.2.1 := by
  unfold Ok at h
  split_ifs at h with hs
  · intro e
    exact h (by rw [e]; rfl)
  · exact h

lemma Ok.y_ne_v {π : Path d} (h : Ok π) (v : Site d) : ptY v π ≠ v :=
  fun e => h.ne_back ((Sq_nbr_back v _ _).1 e)

lemma k_ne_a {π : Path d} (h : Ok π) (hs : π.1 = true) (v : Site d) : ptK v π ≠ ptA v π := by
  intro e
  unfold Ok at h
  rw [ite_eq_left hs] at h
  exact h (by rw [Sq_nbr_inj e])

lemma y_ne_k (v : Site d) (π : Path d) : ptY v π ≠ ptK v π := two_ne_one _ _ _ _

/-! ### The probability of a path -/

lemma meas_ev (B : Site d → Bool) (v : Site d) (π : Path d) (x : Site d) :
    MeasurableSet (ev B v π x) := by
  unfold ev
  split_ifs <;> first | exact meas_sends _ _ | exact meas_twice _ _ _

lemma measurable_read :
    Measurable fun z : (ℕ → Instr d) × (ℕ → Bool) => read z.1 z.2 := by
  have h : Measurable fun (w : (ℕ → Instr d) × (ℕ → Bool)) (i : ℕ) => (w.1 i, w.2 i) := by
    fun_prop
  exact Gap.measurable_out.comp h

private lemma measurable_reads :
    Measurable fun (z : Sq_Xi d) (x : Site d) => read (z.1 x) (z.2 x) := by
  have h : Measurable fun (z : Sq_Xi d) (x : Site d) => (z.1 x, z.2 x) := by fun_prop
  exact (measurable_pi_iff.2 fun x => measurable_read.comp (measurable_pi_apply x)).comp h

lemma prob_stack (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) (p : ℝ) :
    IsProbabilityMeasure (stackLaw d lam p) := by
  have := Gap.prob_instr (d := d) hd hlam
  unfold stackLaw
  infer_instance

/-- Different sites are independent. -/
lemma prod_sites {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset (Site d)) (A : Site d → Set (Jumps d)) (hA : ∀ x, MeasurableSet (A x)) :
    (stackLaw d lam p).real {ξ | ∀ x ∈ T, read (ξ.1 x) (ξ.2 x) ∈ A x}
      = ∏ x ∈ T, (siteLaw d lam p).real (A x) := by
  have e : {ξ : Sq_Xi d | ∀ x ∈ T, read (ξ.1 x) (ξ.2 x) ∈ A x}
      = (fun (z : Sq_Xi d) x => read (z.1 x) (z.2 x)) ⁻¹' Set.pi T A := by
    ext ξ; simp [Set.mem_pi]
  have h : (stackLaw d lam p).map (fun (z : Sq_Xi d) x => read (z.1 x) (z.2 x))
      = Measure.infinitePi fun _ : Site d => siteLaw d lam p :=
    GapLawStmt_holds d lam p hd hlam hp
  rw [e, measureReal_def, ← Measure.map_apply measurable_reads
    (MeasurableSet.pi T.countable_toSet fun x _ => hA x), h,
    Measure.infinitePi_pi _ (fun x _ => hA x), ENNReal.toReal_prod]
  rfl

lemma measurableSet_along (B : Site d → Bool) (v : Site d) (π : Path d) :
    MeasurableSet (along B v π) := by
  have e : along B v π
      = ⋂ x ∈ insert v (verts v π),
          (fun z : Sq_Xi d => read (z.1 x) (z.2 x)) ⁻¹' ev B v π x := by
    ext ξ; simp [along]
  rw [e]
  refine Finset.measurableSet_biInter _ fun x _ => ?_
  exact (measurable_pi_apply x).comp measurable_reads (meas_ev B v π x)

/-- The sleepers of a state. -/
def sleepers (η : Site d → Option ℕ) : Site d → Bool := fun x => decide (η x = none)

lemma measurableSet_along_prod (v : Site d) (π : Path d) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    MeasurableSet {z : (Site d → Option ℕ) × Sq_Xi d | z.2 ∈ along (sleepers z.1) v π} := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  have hη : ∀ x : Site d, MeasurableSet {z : (Site d → Option ℕ) × Sq_Xi d | z.1 x = none} := by
    intro x
    have h1 : Measurable fun z : (Site d → Option ℕ) × Sq_Xi d => z.1 x :=
      (measurable_pi_apply x).comp measurable_fst
    exact h1 (MeasurableSpace.measurableSet_top (s := ({none} : Set (Option ℕ))))
  have hr : ∀ (x : Site d) (A : Set (Jumps d)), MeasurableSet A →
      MeasurableSet {z : (Site d → Option ℕ) × Sq_Xi d | read (z.2.1 x) (z.2.2 x) ∈ A} :=
    fun x A hA => ((measurable_pi_apply x).comp measurable_reads).comp measurable_snd hA
  have e : {z : (Site d → Option ℕ) × Sq_Xi d | z.2 ∈ along (sleepers z.1) v π}
      = ⋂ x ∈ insert v (verts v π),
        ({z | z.1 x = none} ∩ {z | read (z.2.1 x) (z.2.2 x) ∈ ev (fun _ => true) v π x}) ∪
        ({z | z.1 x = none}ᶜ ∩ {z | read (z.2.1 x) (z.2.2 x) ∈ ev (fun _ => false) v π x}) := by
    ext z
    simp only [along, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall₂_congr fun x _ => ?_
    have hev : ev (sleepers z.1) v π x = ev (fun _ => decide (z.1 x = none)) v π x := by
      simp only [ev, sleepers]
    rw [hev]
    by_cases h : z.1 x = none
    · simp [h]
    · simp [h]
  rw [e]
  exact Finset.measurableSet_biInter _ fun x _ =>
    ((hη x).inter (hr x _ (meas_ev _ _ _ _))).union
      ((hη x).compl.inter (hr x _ (meas_ev _ _ _ _)))

section Prob

variable {lam p : ℝ} (B : Site d → Bool) (v : Site d) {π : Path d}

/-- The four sites of a square. -/
private lemma prod_square {M : Type*} [CommMonoid M] (h : Ok π) (hs : π.1 = true)
    (F : Site d → M) :
    ∏ x ∈ insert v (verts v π), F x = F v * F (ptA v π) * F (ptY v π) * F (ptK v π) := by
  have h1 : v ∉ ({ptA v π, ptY v π, ptK v π} : Finset (Site d)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Sq_nbr_ne _ _).symm, (h.y_ne_v v).symm, (Sq_nbr_ne _ _).symm⟩
  have h2 : ptA v π ∉ ({ptY v π, ptK v π} : Finset (Site d)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Sq_nbr_ne _ _).symm, (k_ne_a h hs v).symm⟩
  have h3 : ptY v π ∉ ({ptK v π} : Finset (Site d)) := by
    rw [Finset.mem_singleton]; exact y_ne_k v π
  rw [verts, ite_eq_left hs, Finset.prod_insert h1, Finset.prod_insert h2,
    Finset.prod_insert h3, Finset.prod_singleton]
  simp only [mul_assoc]

/-- The three sites of a path which goes out and back. -/
private lemma prod_back {M : Type*} [CommMonoid M] (h : Ok π) (hs : ¬π.1 = true)
    (F : Site d → M) :
    ∏ x ∈ insert v (verts v π), F x = F v * F (ptA v π) * F (ptY v π) := by
  have h1 : v ∉ ({ptA v π, ptY v π} : Finset (Site d)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Sq_nbr_ne _ _).symm, (h.y_ne_v v).symm⟩
  have h2 : ptA v π ∉ ({ptY v π} : Finset (Site d)) := by
    rw [Finset.mem_singleton]; exact (Sq_nbr_ne _ _).symm
  rw [verts, ite_eq_right hs, Finset.prod_insert h1, Finset.prod_insert h2,
    Finset.prod_singleton]
  simp only [mul_assoc]

private lemma ev_v (π : Path d) : ev B v π v = sendsSet false π.2.1 := by
  rw [ev, ite_eq_left rfl]

private lemma ev_a (π : Path d) : ev B v π (ptA v π)
    = if π.1 = true then sendsSet (B (ptA v π)) π.2.2
      else twiceSet (B (ptA v π)) π.2.2 (Sq_back π.2.1) := by
  rw [ev, ite_eq_right (Sq_nbr_ne _ _), ite_eq_left rfl]

private lemma ev_y (h : Ok π) : ev B v π (ptY v π)
    = sendsSet (B (ptY v π)) (if π.1 = true then Sq_back π.2.1 else Sq_back π.2.2) := by
  rw [ev, ite_eq_right (h.y_ne_v v), ite_eq_right (Sq_nbr_ne _ _), ite_eq_left rfl]

private lemma ev_k (h : Ok π) (hs : π.1 = true) :
    ev B v π (ptK v π) = sendsSet (B (ptK v π)) (Sq_back π.2.2) := by
  rw [ev, ite_eq_right (Sq_nbr_ne _ _), ite_eq_right (k_ne_a h hs v),
    ite_eq_right (y_ne_k v π).symm]

variable (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
include hd hlam hp

private lemma along_prod (π : Path d) :
    (stackLaw d lam p).real (along B v π)
      = ∏ x ∈ insert v (verts v π), (siteLaw d lam p).real (ev B v π x) :=
  prod_sites hd hlam hp _ _ (meas_ev B v π)

/-- The probability of a return along a path is its weight up to a factor `1 - 3 τ`. -/
theorem along_weight (h : Ok π) :
    (1 - 3 * tauOf d) * weight lam p B v π ≤ (stackLaw d lam p).real (along B v π) ∧
      (stackLaw d lam p).real (along B v π) ≤ weight lam p B v π := by
  have hτ0 := (Sq_tau_pos d hd).le
  have hτ := Sq_tau_le d hd
  have hu0 := uOf_nonneg hlam
  have hu1 := uOf_le_one hlam
  have hq0 : 0 ≤ p * tauOf d := mul_nonneg hp.1 hτ0
  have hqτ : p * tauOf d ≤ tauOf d := mul_le_of_le_one_left hτ0 hp.2
  have huq : uOf lam * (p * tauOf d) ≤ tauOf d :=
    (mul_le_of_le_one_left hq0 hu1).trans hqτ
  have huq0 : 0 ≤ uOf lam * (p * tauOf d) := mul_nonneg hu0 hq0
  -- the factor of one site with one arrival
  have f1 : ∀ b : Bool,
      0 ≤ (1 - tauOf d) * (uOf lam + (b.toNat : ℝ)) ∧
      (1 - tauOf d) * (uOf lam + (b.toNat : ℝ))
        ≤ uOf lam + (1 - uOf lam * (p * tauOf d)) * (b.toNat : ℝ) ∧
      uOf lam + (1 - uOf lam * (p * tauOf d)) * (b.toNat : ℝ) ≤ uOf lam + (b.toNat : ℝ) := by
    intro b
    refine ⟨mul_nonneg (by linarith) (by positivity), ?_, ?_⟩
    · cases b <;> simp
      all_goals nlinarith [mul_nonneg hτ0 hu0]
    · cases b <;> simp
      all_goals linarith
  have hc : 0 ≤ uOf lam * (p * tauOf d) ^ 4 := mul_nonneg hu0 (pow_nonneg hq0 4)
  rw [along_prod B v hd hlam hp, weight]
  by_cases hs : π.1 = true
  · rw [prod_square v h hs, ev_v, ev_a, ev_y B v h, ev_k B v h hs]
    simp only [ite_eq_left hs, sends_real hd hlam hp, Bool.toNat_false, Nat.cast_zero,
      mul_zero, add_zero]
    obtain ⟨a0, a1, a2⟩ := f1 (B (ptA v π))
    obtain ⟨y0, y1, y2⟩ := f1 (B (ptY v π))
    obtain ⟨k0, k1, k2⟩ := f1 (B (ptK v π))
    set Fa := uOf lam + (1 - uOf lam * (p * tauOf d)) * ((B (ptA v π)).toNat : ℝ) with hFa
    set Fy := uOf lam + (1 - uOf lam * (p * tauOf d)) * ((B (ptY v π)).toNat : ℝ) with hFy
    set Fk := uOf lam + (1 - uOf lam * (p * tauOf d)) * ((B (ptK v π)).toNat : ℝ) with hFk
    set Wa := uOf lam + ((B (ptA v π)).toNat : ℝ) with hWa
    set Wy := uOf lam + ((B (ptY v π)).toNat : ℝ) with hWy
    set Wk := uOf lam + ((B (ptK v π)).toNat : ℝ) with hWk
    have e : p * tauOf d * uOf lam * (p * tauOf d * Fa) * (p * tauOf d * Fy)
        * (p * tauOf d * Fk) = uOf lam * (p * tauOf d) ^ 4 * (Fa * Fy * Fk) := by ring
    rw [e]
    have hWa0 : 0 ≤ Wa := by positivity
    have hWy0 : 0 ≤ Wy := by positivity
    have hWk0 : 0 ≤ Wk := by positivity
    have up : Fa * Fy * Fk ≤ Wa * Wy * Wk :=
      mul_le_mul (mul_le_mul a2 y2 (y0.trans y1) hWa0) k2 (k0.trans k1)
        (mul_nonneg hWa0 hWy0)
    have lo : (1 - 3 * tauOf d) * (Wa * Wy * Wk) ≤ Fa * Fy * Fk := by
      have h3 : (1 - tauOf d) * Wa * ((1 - tauOf d) * Wy) * ((1 - tauOf d) * Wk)
          ≤ Fa * Fy * Fk :=
        mul_le_mul (mul_le_mul a1 y1 y0 (a0.trans a1)) k1 k0
          (mul_nonneg (a0.trans a1) (y0.trans y1))
      have h4 : 1 - 3 * tauOf d ≤ (1 - tauOf d) ^ 3 := by
        nlinarith [mul_nonneg (mul_nonneg hτ0 hτ0) (by linarith : (0 : ℝ) ≤ 3 - tauOf d)]
      refine (mul_le_mul_of_nonneg_right h4
        (mul_nonneg (mul_nonneg hWa0 hWy0) hWk0)).trans (le_of_eq_of_le ?_ h3)
      ring
    refine ⟨?_, mul_le_mul_of_nonneg_left up hc⟩
    have := mul_le_mul_of_nonneg_left lo hc
    linarith
  · rw [prod_back v h hs, ev_v, ev_a, ev_y B v h]
    simp only [ite_eq_right hs, sends_real hd hlam hp, twice_real hd hlam hp,
      Bool.toNat_false, Nat.cast_zero, mul_zero, add_zero]
    obtain ⟨y0, y1, y2⟩ := f1 (B (ptY v π))
    set Fa := uOf lam ^ 2 + ((B (ptA v π)).toNat : ℝ) * (1 - uOf lam * (p * tauOf d)) with hFa
    set Fy := uOf lam + (1 - uOf lam * (p * tauOf d)) * ((B (ptY v π)).toNat : ℝ) with hFy
    set Wa := uOf lam ^ 2 + ((B (ptA v π)).toNat : ℝ) with hWa
    set Wy := uOf lam + ((B (ptY v π)).toNat : ℝ) with hWy
    have a2 : Fa ≤ Wa := by
      rw [hFa, hWa]
      cases B (ptA v π) <;> simp
      all_goals linarith
    have a1 : (1 - tauOf d) * Wa ≤ Fa := by
      rw [hFa, hWa]
      cases B (ptA v π) <;> simp <;> nlinarith [mul_nonneg hτ0 (sq_nonneg (uOf lam))]
    have hWa0 : 0 ≤ Wa := by positivity
    have hWy0 : 0 ≤ Wy := by positivity
    have a0 : 0 ≤ (1 - tauOf d) * Wa := mul_nonneg (by linarith) hWa0
    have e : p * tauOf d * uOf lam * ((p * tauOf d) ^ 2 * Fa) * (p * tauOf d * Fy)
        = uOf lam * (p * tauOf d) ^ 4 * (Fa * Fy) := by ring
    rw [e]
    have up : Fa * Fy ≤ Wa * Wy := mul_le_mul a2 y2 (y0.trans y1) hWa0
    have lo : (1 - 3 * tauOf d) * (Wa * Wy) ≤ Fa * Fy := by
      have h3 : (1 - tauOf d) * Wa * ((1 - tauOf d) * Wy) ≤ Fa * Fy :=
        mul_le_mul a1 y1 y0 (a0.trans a1)
      have h4 : 1 - 3 * tauOf d ≤ (1 - tauOf d) ^ 2 := by
        nlinarith [sq_nonneg (tauOf d)]
      refine (mul_le_mul_of_nonneg_right h4 (mul_nonneg hWa0 hWy0)).trans
        (le_of_eq_of_le ?_ h3)
      ring
    refine ⟨?_, mul_le_mul_of_nonneg_left up hc⟩
    have := mul_le_mul_of_nonneg_left lo hc
    linarith

private lemma along_le (h : Ok π) :
    (stackLaw d lam p).real (along B v π) ≤ 8 * (p * tauOf d) ^ 4 := by
  have hu0 := uOf_nonneg hlam
  have hu1 := uOf_le_one hlam
  have hq0 : 0 ≤ p * tauOf d := mul_nonneg hp.1 (Sq_tau_pos d hd).le
  have hb : ∀ x : Site d, 0 ≤ uOf lam + ((B x).toNat : ℝ) ∧ uOf lam + ((B x).toNat : ℝ) ≤ 2 := by
    intro x
    refine ⟨by positivity, ?_⟩
    cases B x <;> simp <;> linarith
  refine (along_weight B v hd hlam hp h).2.trans ?_
  rw [weight]
  have h4 : 0 ≤ (p * tauOf d) ^ 4 := pow_nonneg hq0 4
  have key : ∀ W : ℝ, 0 ≤ W → W ≤ 8 →
      uOf lam * (p * tauOf d) ^ 4 * W ≤ 8 * (p * tauOf d) ^ 4 := by
    intro W hW0 hW
    have h1 : uOf lam * W ≤ 8 := (mul_le_of_le_one_left hW0 hu1).trans hW
    have := mul_le_mul_of_nonneg_right h1 h4
    linarith
  split_ifs
  · obtain ⟨a0, a1⟩ := hb (ptA v π)
    obtain ⟨y0, y1⟩ := hb (ptY v π)
    obtain ⟨k0, k1⟩ := hb (ptK v π)
    refine key _ (mul_nonneg (mul_nonneg a0 y0) k0) ?_
    exact (mul_le_mul (mul_le_mul a1 y1 y0 (by norm_num)) k1 k0 (by norm_num)).trans
      (by norm_num)
  · obtain ⟨y0, y1⟩ := hb (ptY v π)
    have a0 : 0 ≤ uOf lam ^ 2 + ((B (ptA v π)).toNat : ℝ) := by positivity
    have a1 : uOf lam ^ 2 + ((B (ptA v π)).toNat : ℝ) ≤ 2 := by
      have : uOf lam ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
      cases B (ptA v π) <;> simp <;> linarith
    refine key _ (mul_nonneg a0 y0) ?_
    exact (mul_le_mul a1 y1 y0 (by norm_num)).trans (by norm_num)

/-- A square and the path out and back with the same two first steps. -/
private lemma along_mixed {π π' : Path d} (h : Ok π) (h' : Ok π') (hs : π.1 = true)
    (hs' : ¬π'.1 = true) (he : π.2.1 = π'.2.1) (hf : π.2.2 = π'.2.2) :
    (stackLaw d lam p).real (along B v π ∩ along B v π') ≤ 8 * (p * tauOf d) ^ 5 := by
  have hq0 : 0 ≤ p * tauOf d := mul_nonneg hp.1 (Sq_tau_pos d hd).le
  have hu0 := uOf_nonneg hlam
  have hu1 := uOf_le_one hlam
  have hef : Sq_back π.2.1 ≠ Sq_back π.2.2 := by
    intro e
    unfold Ok at h
    rw [ite_eq_left hs] at h
    exact h (congrArg Prod.fst e).symm
  set A : Site d → Set (Jumps d) := fun x =>
    if x = ptY v π then
      sendsSet (B x) (Sq_back π.2.1) ∩ sendsSet (B x) (Sq_back π.2.2)
    else ev B v π x with hA
  have hAm : ∀ x, MeasurableSet (A x) := by
    intro x
    simp only [hA]
    split_ifs
    · exact (meas_sends _ _).inter (meas_sends _ _)
    · exact meas_ev _ _ _ _
  have hsub : along B v π ∩ along B v π'
      ⊆ {ξ | ∀ x ∈ insert v (verts v π), read (ξ.1 x) (ξ.2 x) ∈ A x} := by
    rintro ξ ⟨h1, h2⟩ x hx
    simp only [hA]
    split_ifs with hxy
    · subst hxy
      have hy : ptY v π' = ptY v π := by simp only [ptY, he, hf]
      have m1 := h1 _ hx
      rw [ev_y B v h, ite_eq_left hs] at m1
      have m2 := h2 (ptY v π') (by simp [verts, ite_eq_right hs'])
      rw [ev_y B v h', ite_eq_right hs', hy, ← hf] at m2
      exact ⟨m1, m2⟩
    · exact h1 x hx
  have := prob_stack (d := d) hd hlam p
  refine (measureReal_mono hsub).trans ?_
  rw [prod_sites hd hlam hp _ _ hAm, prod_square v h hs]
  have e1 : A v = sendsSet false π.2.1 := by
    simp only [hA]
    rw [ite_eq_right (h.y_ne_v v).symm, ev_v]
  have e2 : A (ptA v π) = sendsSet (B (ptA v π)) π.2.2 := by
    simp only [hA]
    rw [ite_eq_right (Sq_nbr_ne _ _).symm, ev_a, ite_eq_left hs]
  have e3 : A (ptY v π) = sendsSet (B (ptY v π)) (Sq_back π.2.1)
      ∩ sendsSet (B (ptY v π)) (Sq_back π.2.2) := by
    simp only [hA, ite_true]
  have e4 : A (ptK v π) = sendsSet (B (ptK v π)) (Sq_back π.2.2) := by
    simp only [hA]
    rw [ite_eq_right (y_ne_k v π).symm, ev_k B v h hs]
  rw [e1, e2, e3, e4]
  have b1 : (siteLaw d lam p).real (sendsSet false π.2.1) ≤ p * tauOf d := by
    rw [sends_real hd hlam hp]
    simpa using mul_le_of_le_one_right hq0 hu1
  have b2 := sends_le hd hlam hp (B (ptA v π)) π.2.2
  have b3 := sends_two hd hlam hp (B (ptY v π)) hef
  have b4 := sends_le hd hlam hp (B (ptK v π)) (Sq_back π.2.2)
  refine (mul_le_mul (mul_le_mul (mul_le_mul b1 b2 measureReal_nonneg hq0) b3
    measureReal_nonneg (mul_nonneg hq0 (by positivity))) b4 measureReal_nonneg
    (mul_nonneg (mul_nonneg hq0 (by positivity)) (by positivity))).trans (le_of_eq ?_)
  ring

/-- Two different paths together are smaller by a factor `τ`. -/
theorem along_two {π π' : Path d} (h : Ok π) (h' : Ok π') (hne : π ≠ π') :
    (stackLaw d lam p).real (along B v π ∩ along B v π') ≤ 16 * tauOf d ^ 5 := by
  have hτ0 := (Sq_tau_pos d hd).le
  have hq0 : 0 ≤ p * tauOf d := mul_nonneg hp.1 hτ0
  have hqτ : p * tauOf d ≤ tauOf d := mul_le_of_le_one_left hτ0 hp.2
  have h5 : (p * tauOf d) ^ 5 ≤ tauOf d ^ 5 := pow_le_pow_left₀ hq0 hqτ 5
  have h50 : 0 ≤ tauOf d ^ 5 := pow_nonneg hτ0 5
  by_cases he : π.2.1 = π'.2.1
  swap
  · have e : along B v π ∩ along B v π' = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ξ hξ => he ?_
      have m1 := hξ.1 v (Finset.mem_insert_self _ _)
      have m2 := hξ.2 v (Finset.mem_insert_self _ _)
      rw [ev_v, read_mem_sends] at m1 m2
      rcases m1 with ⟨_, m1⟩ | ⟨c, _⟩
      swap
      · exact absurd c (by simp)
      rcases m2 with ⟨_, m2⟩ | ⟨c, _⟩
      swap
      · exact absurd c (by simp)
      exact Sq_nbr_inj (m1.1.symm.trans m2.1)
    rw [e, measureReal_empty]
    positivity
  by_cases hf : π.2.2 = π'.2.2
  · have hs : π.1 ≠ π'.1 := fun hs => hne (Prod.ext hs (Prod.ext he hf))
    by_cases h1 : π.1 = true
    · have h2 : ¬π'.1 = true := fun h2 => hs (h1.trans h2.symm)
      have := along_mixed B v hd hlam hp h h' h1 h2 he hf
      linarith
    · have h2 : π'.1 = true := by
        cases a : π.1 <;> cases b : π'.1 <;> simp_all
      have := along_mixed B v hd hlam hp h' h h2 h1 he.symm hf.symm
      rw [Set.inter_comm] at this
      linarith
  -- the second site of `π'` is not a site of `π`
  set y' := ptY v π' with hy'
  have hy'a : y' = nbr (ptA v π) π'.2.2 := by simp only [hy', ptY, ptA, he]
  have n1 : y' ≠ v := h'.y_ne_v v
  have n2 : y' ≠ ptA v π := by rw [hy'a]; exact Sq_nbr_ne _ _
  have n3 : y' ≠ ptY v π := fun e => hf (by
    rw [hy'a] at e
    exact (Sq_nbr_inj e).symm)
  have n4 : y' ≠ ptK v π := by rw [hy'a]; exact two_ne_one _ _ _ _
  have hnot : y' ∉ insert v (verts v π) := by
    unfold verts
    split_ifs <;> simp [n1, n2, n3, n4]
  set g' : Fin d × Bool := if π'.1 = true then Sq_back π'.2.1 else Sq_back π'.2.2 with hg'
  set A : Site d → Set (Jumps d) := fun x =>
    if x = y' then sendsSet (B y') g' else ev B v π x with hA
  have hAm : ∀ x, MeasurableSet (A x) := by
    intro x
    simp only [hA]
    split_ifs
    · exact meas_sends _ _
    · exact meas_ev _ _ _ _
  have hsub : along B v π ∩ along B v π'
      ⊆ {ξ | ∀ x ∈ insert y' (insert v (verts v π)), read (ξ.1 x) (ξ.2 x) ∈ A x} := by
    rintro ξ ⟨h1, h2⟩ x hx
    simp only [hA]
    split_ifs with hxy
    · subst hxy
      have m := h2 y' (by
        refine Finset.mem_insert_of_mem ?_
        unfold verts
        split_ifs <;> simp [hy'])
      rwa [ev_y B v h'] at m
    · exact h1 x ((Finset.mem_insert.1 hx).resolve_left hxy)
  have := prob_stack (d := d) hd hlam p
  refine (measureReal_mono hsub).trans ?_
  rw [prod_sites hd hlam hp _ _ hAm, Finset.prod_insert hnot]
  have e1 : A y' = sendsSet (B y') g' := by simp only [hA, ite_true]
  have e2 : ∏ x ∈ insert v (verts v π), (siteLaw d lam p).real (A x)
      = (stackLaw d lam p).real (along B v π) := by
    rw [along_prod B v hd hlam hp]
    refine Finset.prod_congr rfl fun x hx => ?_
    simp only [hA]
    rw [ite_eq_right (fun e : x = y' => hnot (e ▸ hx))]
  rw [e1, e2]
  refine (mul_le_mul (sends_le hd hlam hp _ _) (along_le B v hd hlam hp h)
    measureReal_nonneg (by positivity)).trans ?_
  have : 2 * (p * tauOf d) * (8 * (p * tauOf d) ^ 4) = 16 * (p * tauOf d) ^ 5 := by ring
  rw [this]
  linarith

end Prob

/-! ### Reading `along` site by site -/

lemma mem_along_square {B : Site d → Bool} {v : Site d} {π : Path d} (h : Ok π) (hs : π.1 = true)
    (ξ : Sq_Xi d) :
    ξ ∈ along B v π ↔
      Sends false π.2.1 (ξ.1 v) (ξ.2 v) ∧
      Sends (B (ptA v π)) π.2.2 (ξ.1 (ptA v π)) (ξ.2 (ptA v π)) ∧
      Sends (B (ptY v π)) (Sq_back π.2.1) (ξ.1 (ptY v π)) (ξ.2 (ptY v π)) ∧
      Sends (B (ptK v π)) (Sq_back π.2.2) (ξ.1 (ptK v π)) (ξ.2 (ptK v π)) := by
  have e0 : ev B v π v = sendsSet false π.2.1 := by rw [ev, ite_eq_left rfl]
  have e1 : ev B v π (ptA v π) = sendsSet (B (ptA v π)) π.2.2 := by
    rw [ev, ite_eq_right (Sq_nbr_ne _ _), ite_eq_left rfl, ite_eq_left hs]
  have e2 : ev B v π (ptY v π) = sendsSet (B (ptY v π)) (Sq_back π.2.1) := by
    rw [ev, ite_eq_right (h.y_ne_v v), ite_eq_right (Sq_nbr_ne _ _), ite_eq_left rfl,
      ite_eq_left hs]
  have e3 : ev B v π (ptK v π) = sendsSet (B (ptK v π)) (Sq_back π.2.2) := by
    rw [ev, ite_eq_right (Sq_nbr_ne _ _), ite_eq_right (k_ne_a h hs v),
      ite_eq_right (y_ne_k v π).symm]
  simp only [along, verts, ite_eq_left hs, Set.mem_ofPred_eq, Finset.forall_mem_insert,
    Finset.mem_singleton, forall_eq, e0, e1, e2, e3, read_mem_sends]

lemma mem_along_back {B : Site d → Bool} {v : Site d} {π : Path d} (h : Ok π) (hs : ¬π.1 = true)
    (ξ : Sq_Xi d) :
    ξ ∈ along B v π ↔
      Sends false π.2.1 (ξ.1 v) (ξ.2 v) ∧
      Twice (B (ptA v π)) π.2.2 (Sq_back π.2.1) (ξ.1 (ptA v π)) (ξ.2 (ptA v π)) ∧
      Sends (B (ptY v π)) (Sq_back π.2.2) (ξ.1 (ptY v π)) (ξ.2 (ptY v π)) := by
  have e0 : ev B v π v = sendsSet false π.2.1 := by rw [ev, ite_eq_left rfl]
  have e1 : ev B v π (ptA v π) = twiceSet (B (ptA v π)) π.2.2 (Sq_back π.2.1) := by
    rw [ev, ite_eq_right (Sq_nbr_ne _ _), ite_eq_left rfl, ite_eq_right hs]
  have e2 : ev B v π (ptY v π) = sendsSet (B (ptY v π)) (Sq_back π.2.2) := by
    rw [ev, ite_eq_right (h.y_ne_v v), ite_eq_right (Sq_nbr_ne _ _), ite_eq_left rfl,
      ite_eq_right hs]
  simp only [along, verts, ite_eq_right hs, Set.mem_ofPred_eq, Finset.forall_mem_insert,
    Finset.mem_singleton, forall_eq, e0, e1, e2, read_mem_sends, read_mem_twice]

/-- `Sends` at a site, with the sleeper read from the state, is measurable. -/
lemma measurableSet_sends_prod (x : Site d) (g : Fin d × Bool) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    MeasurableSet {z : (Site d → Option ℕ) × Sq_Xi d |
      Sends (sleepers z.1 x) g (z.2.1 x) (z.2.2 x)} := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  have hη : MeasurableSet {z : (Site d → Option ℕ) × Sq_Xi d | z.1 x = none} := by
    have h1 : Measurable fun z : (Site d → Option ℕ) × Sq_Xi d => z.1 x :=
      (measurable_pi_apply x).comp measurable_fst
    exact h1 (MeasurableSpace.measurableSet_top (s := ({none} : Set (Option ℕ))))
  have hr : ∀ b : Bool,
      MeasurableSet {z : (Site d → Option ℕ) × Sq_Xi d | read (z.2.1 x) (z.2.2 x) ∈ sendsSet b g} :=
    fun b => ((measurable_pi_apply x).comp measurable_reads).comp measurable_snd (meas_sends b g)
  have e : {z : (Site d → Option ℕ) × Sq_Xi d | Sends (sleepers z.1 x) g (z.2.1 x) (z.2.2 x)}
      = ({z | z.1 x = none} ∩ {z | read (z.2.1 x) (z.2.2 x) ∈ sendsSet true g}) ∪
        ({z | z.1 x = none}ᶜ ∩ {z | read (z.2.1 x) (z.2.2 x) ∈ sendsSet false g}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      read_mem_sends, sleepers]
    by_cases h : z.1 x = none
    · simp [h]
    · simp [h]
  rw [e]
  exact (hη.inter (hr true)).union (hη.compl.inter (hr false))

/-! ### The run along a path -/

section Run

variable (η : Site d → Option ℕ) (ξ : Sq_Xi d)

/-- The state after `l`. -/
private abbrev st (l : List (Site d)) : Site d → Option ℕ := (runFrom η ξ l).1

/-- The instructions used after `l`. -/
private abbrev used (l : List (Site d)) : Site d → ℕ := (runFrom η ξ l).2

private lemma legal_snoc (l : List (Site d)) (x : Site d) (hl : LegalFrom η ξ l)
    (hx : 0 < actives (st η ξ l x)) : LegalFrom η ξ (l ++ [x]) := by
  intro k hk
  rcases Nat.lt_or_ge k l.length with h | h
  · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]
    exact hl k h
  · have e : k = l.length := by
      rw [List.length_append, List.length_singleton] at hk; omega
    subst e
    simpa using hx

private lemma run_snoc (l : List (Site d)) (x : Site d) :
    st η ξ (l ++ [x]) = useK nbr x (ξ.1 x (used η ξ l x)) (ξ.2 x (used η ξ l x)) (st η ξ l) ∧
      used η ξ (l ++ [x]) = Function.update (used η ξ l) x (used η ξ l x + 1) := by
  exact ⟨congrArg Prod.fst (Sq_runFrom_snoc η ξ l x), congrArg Prod.snd (Sq_runFrom_snoc η ξ l x)⟩

/-- Sleep attempts of two or more particles change nothing. -/
private lemma run_sleeps (l : List (Site d)) (x : Site d) (k n : ℕ) (hl : LegalFrom η ξ l)
    (hx : st η ξ l x = some k) (hk : 0 < n → 2 ≤ k)
    (hs : ∀ j < n, ξ.1 x (used η ξ l x + j) = none) :
    LegalFrom η ξ (l ++ List.replicate n x) ∧ st η ξ (l ++ List.replicate n x) = st η ξ l ∧
      used η ξ (l ++ List.replicate n x)
        = Function.update (used η ξ l) x (used η ξ l x + n) := by
  induction n with
  | zero => simp [hl]
  | succ n ih =>
    have h2 : 2 ≤ k := hk (by omega)
    obtain ⟨il, is, iu⟩ := ih (fun _ => h2) (fun j hj => hs j (by omega))
    have e : l ++ List.replicate (n + 1) x = (l ++ List.replicate n x) ++ [x] := by
      rw [List.replicate_succ', List.append_assoc]
    have hux : used η ξ (l ++ List.replicate n x) x = used η ξ l x + n := by
      rw [iu, Function.update_self]
    rw [e]
    refine ⟨legal_snoc η ξ _ _ il ?_, ?_, ?_⟩
    · rw [is, hx]
      simp only [actives, Option.getD_some]
      omega
    · rw [(run_snoc η ξ _ x).1, hux, hs n (by omega), is]
      have : sleepTry (st η ξ l x) = st η ξ l x := by
        rw [hx]
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rfl
      simp only [useK, this, Function.update_eq_self]
    · rw [(run_snoc η ξ _ x).2, hux, iu, Function.update_idem]
      rfl

/-- The sleep attempts at `x` before the instruction `t` and the jump there. -/
private lemma run_jump (l : List (Site d)) (x : Site d) (g : Fin d × Bool) (k c t : ℕ)
    (hl : LegalFrom η ξ l) (hx : st η ξ l x = some k) (hc : used η ξ l x = c) (hct : c ≤ t)
    (hs : ∀ j, c ≤ j → j < t → ξ.1 x j = none) (hj : ξ.1 x t = some g)
    (hk : 2 ≤ k ∨ t = c ∧ 1 ≤ k) :
    ∃ n, LegalFrom η ξ (l ++ List.replicate n x) ∧
      used η ξ (l ++ List.replicate n x) = Function.update (used η ξ l) x (t + 1) ∧
      st η ξ (l ++ List.replicate n x) = useK nbr x (some g) (ξ.2 x t) (st η ξ l) := by
  obtain ⟨il, is, iu⟩ := run_sleeps η ξ l x k (t - c) hl hx
    (fun h => hk.elim id fun h' => by omega)
    (fun j hj => by rw [hc]; exact hs _ (by omega) (by omega))
  have e : l ++ List.replicate (t - c + 1) x = (l ++ List.replicate (t - c) x) ++ [x] := by
    rw [List.replicate_succ', List.append_assoc]
  have hux : used η ξ (l ++ List.replicate (t - c) x) x = t := by
    rw [iu, Function.update_self, hc]
    omega
  refine ⟨t - c + 1, ?_⟩
  rw [e]
  refine ⟨legal_snoc η ξ _ _ il ?_, ?_, ?_⟩
  · rw [is, hx]
    simp only [actives, Option.getD_some]
    omega
  · rw [(run_snoc η ξ _ x).2, hux, iu, Function.update_idem]
  · rw [(run_snoc η ξ _ x).1, hux, hj, is]

private lemma use_self (x : Site d) (g : Fin d × Bool) (keep : Bool) (s : Site d → Option ℕ) :
    useK nbr x (some g) keep s x = some (actives (s x) - 1) := by
  have h : x ≠ nbr x g := (Sq_nbr_ne x g).symm
  cases keep <;> simp [useK, Function.update_of_ne h]

private lemma use_other (x z : Site d) (g : Fin d × Bool) (keep : Bool) (s : Site d → Option ℕ)
    (hz : z ≠ x) (h : nbr x g ≠ z ∨ keep = false) : useK nbr x (some g) keep s z = s z := by
  cases keep
  · simp [useK, Function.update_of_ne hz]
  · have h' : z ≠ nbr x g := (h.resolve_right (by simp)).symm
    simp [useK, Function.update_of_ne h', Function.update_of_ne hz]

private lemma use_target (x : Site d) (g : Fin d × Bool) (s : Site d → Option ℕ) :
    useK nbr x (some g) true s (nbr x g) = arrive (s (nbr x g)) := by
  have h : nbr x g ≠ x := Sq_nbr_ne x g
  simp [useK, Function.update_of_ne h]

private lemma arrive_pos (o : Option ℕ) : 0 < actives (arrive o) := by
  cases o <;> simp [arrive, actives]

end Run

/-! ### Where the jumps are in a stack with infinitely many -/

lemma measurableSet_jumps : MeasurableSet {I : ℕ → Instr d | {i | I i ≠ none}.Infinite} := by
  have e : {I : ℕ → Instr d | {i | I i ≠ none}.Infinite}
      = ⋂ a : ℕ, ⋃ b : ℕ, ⋃ _ : a < b, {I | I b ≠ none} := by
    ext I
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · intro h a
      obtain ⟨b, hb, hab⟩ := h.exists_gt a
      exact ⟨b, hab, hb⟩
    · intro h
      refine Set.infinite_of_forall_exists_gt fun a => ?_
      obtain ⟨b, hab, hb⟩ := h a
      exact ⟨b, hb, hab⟩
  rw [e]
  exact MeasurableSet.iInter fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => Gap.measurableSet_instr b

private lemma jump_ne (I : ℕ → Instr d) (hI : {i | I i ≠ none}.Infinite) (n : ℕ) :
    I (jumpAt I n) ≠ none :=
  Nat.nth_mem_of_infinite (p := fun i => I i ≠ none) hI n

private lemma before_first (I : ℕ → Instr d) (j : ℕ) (h : j < jumpAt I 0) : I j = none := by
  by_contra hj
  rw [jumpAt, Nat.nth_zero] at h
  exact absurd (Nat.sInf_le (show j ∈ {i | I i ≠ none} from hj)) (not_le.2 h)

private lemma jump_lt (I : ℕ → Instr d) (hI : {i | I i ≠ none}.Infinite) (n : ℕ) :
    jumpAt I n < jumpAt I (n + 1) :=
  Nat.nth_strictMono (p := fun i => I i ≠ none) hI (Nat.lt_succ_self n)

private lemma between (I : ℕ → Instr d) (n j : ℕ) (h1 : jumpAt I n < j)
    (h2 : j < jumpAt I (n + 1)) : I j = none := by
  by_contra hj
  exact absurd (Nat.le_nth_of_lt_nth_succ (p := fun i => I i ≠ none) h2 hj) (not_le.2 h1)

private lemma gap0 (I : ℕ → Instr d) (h : gapBit I 0 = false) : jumpAt I 0 = 0 := by
  simpa [gapBit] using h

private lemma gap_succ (I : ℕ → Instr d) (hI : {i | I i ≠ none}.Infinite) (n : ℕ)
    (h : gapBit I (n + 1) = false) : jumpAt I (n + 1) = jumpAt I n + 1 := by
  have h1 : ¬jumpAt I n + 1 < jumpAt I (n + 1) := by
    simpa [gapBit] using h
  have := jump_lt I hI n
  omega

/-- A retained jump in the direction `g` is the instruction `g`. -/
lemma hit_instr {I : ℕ → Instr d} {c : ℕ → Bool} {n : ℕ} {g : Fin d × Bool}
    (h : Hit I c n g) : I (jumpAt I n) = some g ∧ c (jumpAt I n) = true := by
  refine ⟨?_, h.2⟩
  have h1 := h.1
  rw [Gap.jumpDir_eq] at h1
  cases hI : I (jumpAt I n) with
  | none =>
    rw [hI] at h1
    exact absurd h1.symm (Sq_nbr_ne (0 : Site d) g)
  | some g' =>
    rw [hI] at h1
    rw [Sq_nbr_inj (v := (0 : Site d)) h1]

/-! ### The return -/

section Send

variable (η : Site d → Option ℕ) (ξ : Sq_Xi d)

/-- A site with one particle which has not been used sends a particle on in the direction `g`. -/
private lemma run_send (l : List (Site d)) (w : Site d) (b : Bool) (g : Fin d × Bool)
    (hl : LegalFrom η ξ l) (hI : {i | ξ.1 w i ≠ none}.Infinite)
    (hw0 : used η ξ l w = 0) (hw : st η ξ l w = some (1 + b.toNat))
    (hS : Sends b g (ξ.1 w) (ξ.2 w)) :
    ∃ t : List (Site d), (∀ x ∈ t, x = w) ∧ LegalFrom η ξ (l ++ t) ∧
      (∀ z, z ≠ w → used η ξ (l ++ t) z = used η ξ l z) ∧
      st η ξ (l ++ t) (nbr w g) = arrive (st η ξ l (nbr w g)) ∧
      (∀ z, z ≠ w → (∀ g', nbr w g' ≠ z) → st η ξ (l ++ t) z = st η ξ l z) := by
  have hbefore : ∀ j, 0 ≤ j → j < jumpAt (ξ.1 w) 0 → ξ.1 w j = none :=
    fun j _ hj => before_first _ _ hj
  by_cases h0 : Hit (ξ.1 w) (ξ.2 w) 0 g ∧ (b = true ∨ gapBit (ξ.1 w) 0 = false)
  · obtain ⟨h0, hb⟩ := h0
    obtain ⟨hi, hc⟩ := hit_instr h0
    obtain ⟨n, nl, nu, ns⟩ := run_jump η ξ l w g (1 + b.toNat) 0 (jumpAt (ξ.1 w) 0) hl hw hw0
      (Nat.zero_le _) hbefore hi (by
        rcases hb with hb | hb
        · exact Or.inl (by simp [hb])
        · exact Or.inr ⟨gap0 _ hb, by omega⟩)
    refine ⟨List.replicate n w, fun x hx => List.eq_of_mem_replicate hx, nl, ?_, ?_, ?_⟩
    · intro z hz
      rw [nu, Function.update_of_ne hz]
    · rw [ns, hc, use_target]
    · intro z hz h
      rw [ns, use_other w z g _ _ hz (Or.inl (h g))]
  · have h1 : b = true ∧ gapBit (ξ.1 w) 1 = false ∧ Hit (ξ.1 w) (ξ.2 w) 1 g := by
      rcases hS with ⟨hb, h⟩ | h
      · exact absurd ⟨h, hb⟩ h0
      · exact h
    obtain ⟨hb, hg, h1⟩ := h1
    have h0' : ¬Hit (ξ.1 w) (ξ.2 w) 0 g := fun h => h0 ⟨h, Or.inl hb⟩
    obtain ⟨hi, hc⟩ := hit_instr h1
    obtain ⟨g0, hg0⟩ := Option.ne_none_iff_exists'.1 (jump_ne _ hI 0)
    obtain ⟨n, nl, nu, ns⟩ := run_jump η ξ l w g0 2 0 (jumpAt (ξ.1 w) 0) hl
      (by rw [hw, hb]; rfl) hw0 (Nat.zero_le _) hbefore hg0 (Or.inl le_rfl)
    have hx2 : st η ξ (l ++ List.replicate n w) w = some 1 := by
      rw [ns, use_self, hw, hb]; rfl
    have hu2 : used η ξ (l ++ List.replicate n w) w = jumpAt (ξ.1 w) 0 + 1 := by
      rw [nu, Function.update_self]
    have h12 : jumpAt (ξ.1 w) 1 = jumpAt (ξ.1 w) 0 + 1 := gap_succ _ hI 0 hg
    obtain ⟨m, ml, mu, ms⟩ := run_jump η ξ _ w g 1 (jumpAt (ξ.1 w) 0 + 1) (jumpAt (ξ.1 w) 1)
      nl hx2 hu2 h12.ge (fun j h h' => by omega) hi (Or.inr ⟨h12, le_rfl⟩)
    have hkeep : nbr w g0 ≠ nbr w g ∨ ξ.2 w (jumpAt (ξ.1 w) 0) = false := by
      by_cases e : g0 = g
      · refine Or.inr ?_
        by_contra hk
        refine h0' ⟨?_, by simpa using hk⟩
        rw [Gap.jumpDir_eq, hg0, e]
        rfl
      · exact Or.inl fun e' => e (Sq_nbr_inj e')
    refine ⟨List.replicate n w ++ List.replicate m w, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with h | h <;> exact List.eq_of_mem_replicate h
    · rwa [← List.append_assoc]
    · intro z hz
      rw [← List.append_assoc, mu, Function.update_of_ne hz, nu, Function.update_of_ne hz]
    · rw [← List.append_assoc, ms, hc, use_target, ns,
        use_other w _ g0 _ _ (Sq_nbr_ne _ _) hkeep]
    · intro z hz h
      rw [← List.append_assoc, ms, use_other w z g _ _ hz (Or.inl (h g)), ns,
        use_other w z g0 _ _ hz (Or.inl (h g0))]

end Send

private lemma arrive_held {η : Site d → Option ℕ} {v : Site d} (hη : HeldState v η)
    {z : Site d} (hz : z ≠ v) : arrive (η z) = some (1 + (sleepers η z).toNat) := by
  have h := hη.2 z hz
  unfold sleepers
  cases e : η z with
  | none => rfl
  | some k =>
    rw [e] at h
    have : k = 0 := by simpa [actives] using h
    subst this
    rfl

/-- On stacks with infinitely many jumps at every site, `along` gives a return through the sites of
the path. -/
theorem retFrom_along {η : Site d → Option ℕ} {v : Site d} (hη : HeldState v η) {ξ : Sq_Xi d}
    (hinf : ∀ x, {i | ξ.1 x i ≠ none}.Infinite) {π : Path d} (hπ : Ok π)
    (h : ξ ∈ along (sleepers η) v π) : RetFrom η ξ v ↑(verts v π) := by
  set a := ptA v π with ha
  set y := ptY v π with hy
  have hav : a ≠ v := Sq_nbr_ne _ _
  have hyv : y ≠ v := hπ.y_ne_v v
  have hya : y ≠ a := Sq_nbr_ne _ _
  -- a list which starts at `v`, goes on inside the path and ends with `v` active gives the return
  have done : ∀ t : List (Site d), (∀ x ∈ t, x ∈ verts v π) → LegalFrom η ξ (v :: t) →
      0 < actives (st η ξ (v :: t) v) → RetFrom η ξ v ↑(verts v π) :=
    fun t ht hl hv => ⟨t, fun x hx => ht x hx, hl, hv⟩
  have hav' : a ∈ verts v π := by
    unfold verts; split_ifs <;> simp [ha]
  have hyv' : y ∈ verts v π := by
    unfold verts; split_ifs <;> simp [hy]
  -- the first toppling of `v`
  have hmv := h v (Finset.mem_insert_self _ _)
  rw [ev_v, read_mem_sends] at hmv
  obtain ⟨g0, h0⟩ : gapBit (ξ.1 v) 0 = false ∧ Hit (ξ.1 v) (ξ.2 v) 0 π.2.1 := by
    rcases hmv with ⟨hb, h0⟩ | ⟨c, _⟩
    · exact ⟨hb.resolve_left (by simp), h0⟩
    · exact absurd c (by simp)
  obtain ⟨hiv, hcv⟩ := hit_instr h0
  rw [gap0 _ g0] at hiv hcv
  obtain ⟨n, nl, nu, ns⟩ := run_jump η ξ [] v π.2.1 1 0 0 (fun k hk => absurd hk (by simp))
    hη.1 rfl le_rfl (fun j _ hj => absurd hj (by omega)) hiv (Or.inr ⟨rfl, le_rfl⟩)
  have hn : n = 1 := by
    have := congrFun nu v
    have e : ∀ m, used η ξ (List.replicate m v) v = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ', (run_snoc η ξ _ _).2, Function.update_self, ih]
    rwa [List.nil_append, e, Function.update_self] at this
  subst hn
  rw [List.nil_append, List.replicate_one] at nl nu ns
  have s0a : st η ξ [v] a = arrive (η a) := by
    rw [ns, hcv, ha]; exact use_target v π.2.1 η
  have s0 : ∀ z, z ≠ v → z ≠ a → st η ξ [v] z = η z := by
    intro z hz hza
    rw [ns, hcv]
    exact use_other v z π.2.1 true η hz (Or.inl (Ne.symm hza))
  have u0 : ∀ z, z ≠ v → used η ξ [v] z = 0 := by
    intro z hz
    rw [nu, Function.update_of_ne hz]
    rfl
  have hsa : st η ξ [v] a = some (1 + (sleepers η a).toNat) := by
    rw [s0a, arrive_held hη hav]
  have hsy : st η ξ [v] y = some (1 + (sleepers η y).toNat) → True := fun _ => trivial
  have hby : arrive (st η ξ [v] y) = some (1 + (sleepers η y).toNat) := by
    rw [s0 y hyv hya, arrive_held hη hyv]
  by_cases hs : π.1 = true
  · -- the square
    set k := ptK v π with hk
    have hkv : k ≠ v := Sq_nbr_ne _ _
    have hka : k ≠ a := k_ne_a hπ hs v
    have hky : k ≠ y := (y_ne_k v π).symm
    have hkv' : k ∈ verts v π := by
      unfold verts; rw [ite_eq_left hs]; simp [hk]
    have hma := h a (Finset.mem_insert_of_mem hav')
    rw [ha, ev_a, ite_eq_left hs, read_mem_sends, ← ha] at hma
    have hmy := h y (Finset.mem_insert_of_mem hyv')
    rw [hy, ev_y _ _ hπ, ite_eq_left hs, read_mem_sends, ← hy] at hmy
    have hmk := h k (Finset.mem_insert_of_mem hkv')
    rw [hk, ev_k _ _ hπ hs, read_mem_sends, ← hk] at hmk
    have eay : nbr a π.2.2 = y := rfl
    have eyk : nbr y (Sq_back π.2.1) = k := nbr_back_nbr v π.2.1 π.2.2
    have ekv : nbr k (Sq_back π.2.2) = v := nbr_nbr_back v π.2.2
    obtain ⟨t1, t1m, l1, u1, s1, f1⟩ := run_send η ξ [v] a (sleepers η a) π.2.2 nl (hinf a)
      (u0 a hav) hsa hma
    rw [eay] at s1
    obtain ⟨t2, t2m, l2, u2, s2, f2⟩ := run_send η ξ ([v] ++ t1) y (sleepers η y)
      (Sq_back π.2.1) l1 (hinf y) (by rw [u1 y hya, u0 y hyv]) (by rw [s1]; exact hby) hmy
    rw [eyk] at s2
    have s1k : st η ξ ([v] ++ t1) k = η k := by
      rw [f1 k hka (fun g' => two_ne_one v π.2.1 g' π.2.2), s0 k hkv hka]
    obtain ⟨t3, t3m, l3, _, s3, _⟩ := run_send η ξ ([v] ++ t1 ++ t2) k (sleepers η k)
      (Sq_back π.2.2) l2 (hinf k) (by rw [u2 k hky, u1 k hka, u0 k hkv])
      (by rw [s2, s1k, arrive_held hη hkv]) hmk
    rw [ekv] at s3
    refine done (t1 ++ t2 ++ t3) ?_ (by simpa [List.append_assoc] using l3) ?_
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · rw [t1m x hx]; exact hav'
      · rw [t2m x hx]; exact hyv'
      · rw [t3m x hx]; exact hkv'
    · have e : (v :: (t1 ++ t2 ++ t3)) = [v] ++ t1 ++ t2 ++ t3 := by simp
      rw [e, s3]
      exact arrive_pos _
  · -- out and back
    have hma := h a (Finset.mem_insert_of_mem hav')
    rw [ha, ev_a, ite_eq_right hs, read_mem_twice, ← ha] at hma
    have hmy := h y (Finset.mem_insert_of_mem hyv')
    rw [hy, ev_y _ _ hπ, ite_eq_right hs, read_mem_sends, ← hy] at hmy
    have eay : nbr a π.2.2 = y := rfl
    have eya : nbr y (Sq_back π.2.2) = a := nbr_nbr_back a π.2.2
    have eav : nbr a (Sq_back π.2.1) = v := nbr_nbr_back v π.2.1
    set I := ξ.1 a with hIdef
    set c := ξ.2 a with hcdef
    have hIa : {i | I i ≠ none}.Infinite := hinf a
    -- one jump of `a`
    have jumpA : ∀ (t : List (Site d)) (g : Fin d × Bool) (k from_ to_ : ℕ),
        (∀ x ∈ t, x ∈ verts v π) → LegalFrom η ξ (v :: t) → st η ξ (v :: t) a = some k →
        used η ξ (v :: t) a = from_ → from_ ≤ to_ → (∀ j, from_ ≤ j → j < to_ → I j = none) →
        I to_ = some g → (2 ≤ k ∨ to_ = from_ ∧ 1 ≤ k) →
        ∃ t', (∀ x ∈ t', x ∈ verts v π) ∧ LegalFrom η ξ (v :: t') ∧
          st η ξ (v :: t') a = some (k - 1) ∧ used η ξ (v :: t') a = to_ + 1 ∧
          (∀ z, z ≠ a → used η ξ (v :: t') z = used η ξ (v :: t) z) ∧
          st η ξ (v :: t') = useK nbr a (some g) (c to_) (st η ξ (v :: t)) := by
      intro t g k from_ to_ ht hl hx hu hle hsl hj hk
      obtain ⟨m, ml, mu, ms⟩ := run_jump η ξ (v :: t) a g k from_ to_ hl hx hu hle hsl hj hk
      refine ⟨t ++ List.replicate m a, ?_, ml, ?_, ?_, ?_, ms⟩
      · intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact ht x h
        · rw [List.eq_of_mem_replicate h]; exact hav'
      · rw [← List.cons_append, ms, use_self, hx]; rfl
      · rw [← List.cons_append, mu, Function.update_self]
      · intro z hz
        rw [← List.cons_append, mu, Function.update_of_ne hz]
    -- `y` sends a particle back to `a`
    have sendY : ∀ t : List (Site d), (∀ x ∈ t, x ∈ verts v π) → LegalFrom η ξ (v :: t) →
        used η ξ (v :: t) y = 0 → st η ξ (v :: t) y = some (1 + (sleepers η y).toNat) →
        ∃ t', (∀ x ∈ t', x ∈ verts v π) ∧ LegalFrom η ξ (v :: t') ∧
          st η ξ (v :: t') a = arrive (st η ξ (v :: t) a) ∧
          used η ξ (v :: t') a = used η ξ (v :: t) a := by
      intro t ht hl hu hx
      obtain ⟨t2, t2m, l2, u2, s2, _⟩ := run_send η ξ (v :: t) y (sleepers η y)
        (Sq_back π.2.2) hl (hinf y) hu hx hmy
      rw [eya] at s2
      refine ⟨t ++ t2, ?_, l2, s2, u2 a hya.symm⟩
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact ht x h
      · rw [t2m x h]; exact hyv'
    -- a retained jump of `a` back to `v` ends the proof
    have home : ∀ (t : List (Site d)) (s : Site d → Option ℕ), (∀ x ∈ t, x ∈ verts v π) →
        LegalFrom η ξ (v :: t) →
        st η ξ (v :: t) = useK nbr a (some (Sq_back π.2.1)) true s →
        RetFrom η ξ v ↑(verts v π) := by
      intro t s ht hl hst
      refine done t ht hl ?_
      have := use_target a (Sq_back π.2.1) s
      rw [eav] at this
      rw [hst, this]
      exact arrive_pos _
    have h0t : ∀ x ∈ ([] : List (Site d)), x ∈ verts v π := by simp
    have huy : used η ξ [v] y = 0 := u0 y hyv
    have hua : used η ξ [v] a = 0 := u0 a hav
    have hb0 : ∀ j, 0 ≤ j → j < jumpAt I 0 → I j = none := fun j _ hj => before_first _ _ hj
    have hbn : ∀ n j, jumpAt I n + 1 ≤ j → j < jumpAt I (n + 1) → I j = none :=
      fun n j h1 h2 => between I n j (by omega) h2
    have hle : ∀ n, jumpAt I n + 1 ≤ jumpAt I (n + 1) := fun n => jump_lt I hIa n
    have hyfresh : ∀ (s : Site d → Option ℕ), s y = st η ξ [v] y →
        useK nbr a (some π.2.2) true s y = some (1 + (sleepers η y).toNat) := by
      intro s hs'
      have := use_target a π.2.2 s
      rw [eay] at this
      rw [this, hs', hby]
    rcases hma with ⟨hb, _, hf, hret⟩ | ⟨hb, hg1, hf, hg2, hret⟩ | ⟨hb, hg0, hg1, hf, hret⟩
    · -- a sleeper with a sleep attempt between the first two jumps
      obtain ⟨hi0, hc0⟩ := hit_instr hf
      obtain ⟨t1, m1, l1, x1, w1, z1, s1⟩ := jumpA [] π.2.2 2 0 (jumpAt I 0) h0t nl
        (by rw [hsa, hb]; rfl) hua (Nat.zero_le _) hb0 hi0 (Or.inl le_rfl)
      rw [hc0] at s1
      obtain ⟨t2, m2, l2, x2, w2⟩ := sendY t1 m1 l1 (by rw [z1 y hya, huy])
        (by rw [s1]; exact hyfresh _ rfl)
      rw [x1] at x2
      rw [w1] at w2
      obtain ⟨g1, hi1⟩ := Option.ne_none_iff_exists'.1 (jump_ne I hIa 1)
      obtain ⟨t3, m3, l3, x3, w3, _, s3⟩ := jumpA t2 g1 2 (jumpAt I 0 + 1) (jumpAt I 1) m2 l2
        x2 w2 (hle 0) (hbn 0) hi1 (Or.inl le_rfl)
      rcases hret with hr | ⟨hg2, hr⟩
      · obtain ⟨hi, hc⟩ := hit_instr hr
        have e : g1 = Sq_back π.2.1 := Option.some.inj (hi1.symm.trans hi)
        rw [e, hc] at s3
        exact home t3 _ m3 l3 s3
      · obtain ⟨hi, hc⟩ := hit_instr hr
        have e12 := gap_succ I hIa 1 hg2
        obtain ⟨t4, m4, l4, _, _, _, s4⟩ := jumpA t3 (Sq_back π.2.1) 1 (jumpAt I 1 + 1)
          (jumpAt I 2) m3 l3 x3 w3 (hle 1) (hbn 1) hi (Or.inr ⟨e12, le_rfl⟩)
        rw [hc] at s4
        exact home t4 _ m4 l4 s4
    · -- a sleeper whose first two jumps are not separated
      obtain ⟨hi2, hc2⟩ := hit_instr hret
      have e01 := gap_succ I hIa 0 hg1
      have e12 := gap_succ I hIa 1 hg2
      by_cases hf0 : Hit I c 0 π.2.2
      · obtain ⟨hi0, hc0⟩ := hit_instr hf0
        obtain ⟨t1, m1, l1, x1, w1, z1, s1⟩ := jumpA [] π.2.2 2 0 (jumpAt I 0) h0t nl
          (by rw [hsa, hb]; rfl) hua (Nat.zero_le _) hb0 hi0 (Or.inl le_rfl)
        rw [hc0] at s1
        obtain ⟨t2, m2, l2, x2, w2⟩ := sendY t1 m1 l1 (by rw [z1 y hya, huy])
          (by rw [s1]; exact hyfresh _ rfl)
        rw [x1] at x2
        rw [w1] at w2
        obtain ⟨g1, hi1⟩ := Option.ne_none_iff_exists'.1 (jump_ne I hIa 1)
        obtain ⟨t3, m3, l3, x3, w3, _, _⟩ := jumpA t2 g1 2 (jumpAt I 0 + 1) (jumpAt I 1) m2 l2
          x2 w2 (hle 0) (hbn 0) hi1 (Or.inl le_rfl)
        obtain ⟨t4, m4, l4, _, _, _, s4⟩ := jumpA t3 (Sq_back π.2.1) 1 (jumpAt I 1 + 1)
          (jumpAt I 2) m3 l3 x3 w3 (hle 1) (hbn 1) hi2 (Or.inr ⟨e12, le_rfl⟩)
        rw [hc2] at s4
        exact home t4 _ m4 l4 s4
      · obtain ⟨hi1, hc1⟩ := hit_instr (hf.resolve_left hf0)
        obtain ⟨g0, hi0⟩ := Option.ne_none_iff_exists'.1 (jump_ne I hIa 0)
        obtain ⟨t1, m1, l1, x1, w1, z1, s1⟩ := jumpA [] g0 2 0 (jumpAt I 0) h0t nl
          (by rw [hsa, hb]; rfl) hua (Nat.zero_le _) hb0 hi0 (Or.inl le_rfl)
        have hkeep : nbr a g0 ≠ y ∨ c (jumpAt I 0) = false := by
          by_cases e : g0 = π.2.2
          · refine Or.inr ?_
            by_contra hk
            refine hf0 ⟨?_, by simpa using hk⟩
            rw [Gap.jumpDir_eq, hi0, e]
            rfl
          · exact Or.inl fun e' => e (Sq_nbr_inj (e'.trans eay.symm))
        have y1 : st η ξ (v :: t1) y = st η ξ [v] y := by
          rw [s1]; exact use_other a y g0 _ _ hya hkeep
        obtain ⟨t2, m2, l2, x2, w2, z2, s2⟩ := jumpA t1 π.2.2 1 (jumpAt I 0 + 1) (jumpAt I 1) m1
          l1 x1 w1 (hle 0) (hbn 0) hi1 (Or.inr ⟨e01, le_rfl⟩)
        rw [hc1] at s2
        obtain ⟨t3, m3, l3, x3, w3⟩ := sendY t2 m2 l2 (by rw [z2 y hya, z1 y hya, huy])
          (by rw [s2]; exact hyfresh _ y1)
        rw [x2] at x3
        rw [w2] at w3
        obtain ⟨t4, m4, l4, _, _, _, s4⟩ := jumpA t3 (Sq_back π.2.1) 1 (jumpAt I 1 + 1)
          (jumpAt I 2) m3 l3 x3 w3 (hle 1) (hbn 1) hi2 (Or.inr ⟨e12, le_rfl⟩)
        rw [hc2] at s4
        exact home t4 _ m4 l4 s4
    · -- no sleeper
      obtain ⟨hi0, hc0⟩ := hit_instr hf
      obtain ⟨hi1, hc1⟩ := hit_instr hret
      have e00 := gap0 I hg0
      have e01 := gap_succ I hIa 0 hg1
      obtain ⟨t1, m1, l1, x1, w1, z1, s1⟩ := jumpA [] π.2.2 1 0 (jumpAt I 0) h0t nl
        (by rw [hsa, hb]; rfl) hua (Nat.zero_le _) hb0 hi0 (Or.inr ⟨e00, le_rfl⟩)
      rw [hc0] at s1
      obtain ⟨t2, m2, l2, x2, w2⟩ := sendY t1 m1 l1 (by rw [z1 y hya, huy])
        (by rw [s1]; exact hyfresh _ rfl)
      rw [x1] at x2
      rw [w1] at w2
      obtain ⟨t3, m3, l3, _, _, _, s3⟩ := jumpA t2 (Sq_back π.2.1) 1 (jumpAt I 0 + 1)
        (jumpAt I 1) m2 l2 x2 w2 (hle 0) (hbn 0) hi1 (Or.inr ⟨e01, le_rfl⟩)
      rw [hc1] at s3
      exact home t3 _ m3 l3 s3

/-- Every stack has infinitely many jumps. -/
theorem ae_jumps {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    ∀ᵐ ξ ∂stackLaw d lam p, ∀ x : Site d, {i | ξ.1 x i ≠ none}.Infinite := by
  have := Gap.prob_instr (d := d) hd hlam
  have := Gap.prob_rho (p := p) hd hlam
  have hmap : (Gap.stream d lam p).map (fun z i => (z i).1)
      = Measure.infinitePi fun _ : ℕ => instrLaw d lam := by
    rw [Gap.stream, Measure.infinitePi_map_pi _ (fun _ => measurable_fst)]
    congr 1
    funext _
    rw [Gap.rho, Measure.map_fst_prod, measure_univ, one_smul]
  have h1 : ∀ᵐ I ∂Measure.infinitePi (fun _ : ℕ => instrLaw d lam),
      {i | I i ≠ none}.Infinite := by
    rw [← hmap, ae_map_iff Gap.measurable_fsts.aemeasurable measurableSet_jumps]
    exact Gap.ae_infinite hd hlam
  rw [ae_all_iff]
  intro x
  have hx : MeasurePreserving (fun ξ : Sq_Xi d => ξ.1 x) (stackLaw d lam p)
      (Measure.infinitePi fun _ : ℕ => instrLaw d lam) :=
    (measurePreserving_eval_infinitePi
      (fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam) x).comp
      measurePreserving_fst
  rw [← hx.map_eq] at h1
  exact ae_of_ae_map hx.measurable.aemeasurable h1

end RetPath4

end ArwHighDim.Seeded
