/-
Cut of the row `ExploStmt` (o.408-420), the deferred-arrival exploration.
  `ExploDeliverStmt`  one delivery to a stable state; a toppling of the delayed state is a
                      legal toppling of the state with the pending arrivals
  `ExploGhostPiece`   along the run: the state is stable, and with the pending arrivals it is
                      reached by a legal list
  `ExploUsedStmt`     the boundary sites are unused, and a toppled site is used
  `ExploDistStmt`     the accepted vertices are within `2 H` of the first one
  `ExploCountPiece`   the number of accepted vertices at a site is bounded in terms of `H`
  `ExploDonePiece`    the run stops
  `ExploVisitPiece`   the used sites are the visited ones
`exploStmt_of_cut` proves `ExploStmt` from these and from the rows `LeastWStmt`, `StabExistsStmt`.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Pieces2

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- Every site has jump instructions arbitrarily late: then every local toppling stops. -/
def ExploJumps (κ : KEnvV (Torus d n) d) : Prop :=
  ∀ (y : Torus d n) (i : ℕ), ∃ j, i ≤ j ∧ κ.1.2 y j ≠ none

/-- The state after `k` moves of the exploration. -/
noncomputable def exploRun (κ : KEnvV (Torus d n) d) (H : ℕ) (α : Torus d n →₀ ℕ) (k : ℕ) :
    Exp d n :=
  (Exp.step κ H)^[k] (Exp.start α κ.1.1)

/-- The deliveries which are still pending. -/
def exploPend (E : Exp d n) : List (Torus d n) := E.queue.map Prod.fst ++ E.dfr ++ E.bdry

/-- The configuration with every pending delivery made. -/
def exploFull (E : Exp d n) : Conf (Torus d n) :=
  fun x => arrive^[(exploPend E).count x] (E.conf x)

/-- The configuration `η` and the counts `cnt` are reached by a legal list of topplings. -/
def ExploGhost (α : Torus d n →₀ ℕ) (κ : KEnvV (Torus d n) d) (η : Conf (Torus d n))
    (cnt : Torus d n → ℕ) : Prop :=
  ∃ L : List (Torus d n), LegalW tstep Set.univ ∅ α κ L ∧ runListK tstep α κ L = (η, cnt)

/-! ## The parts -/

/-- One delivery to `y`, from a stable state. The last part: `c` counts the other pending
deliveries; afterwards the emitted sites are pending too. -/
def ExploDeliverStmt : Prop :=
  ∀ (d n : ℕ) (κ : KEnvV (Torus d n) d), ExploJumps κ →
    ∀ (conf : Conf (Torus d n)) (cnt : Torus d n → ℕ) (y : Torus d n),
      (∀ x, actives (conf x) = 0) →
      let t := localW tstep κ ∅ y (Function.update conf y (arrive (conf y)), cnt)
      (∀ x, actives (t.1.1 x) = 0) ∧ cnt y < t.1.2 y ∧ (∀ x, x ≠ y → t.1.2 x = cnt x) ∧
        t.2.length ≤ 2 ∧
        ∀ (α : Torus d n →₀ ℕ) (c : Torus d n → ℕ),
          ExploGhost α κ (fun x => arrive^[c x + if x = y then 1 else 0] (conf x)) cnt →
          ExploGhost α κ (fun x => arrive^[c x + t.2.count x] (t.1.1 x)) t.1.2

/-- Along the run: the state is stable, no delivery is set aside outside an epoch's forest, and
no delivery is lost. -/
def ExploGhostStmt : Prop :=
  ∀ (d n H : ℕ) (κ : KEnvV (Torus d n) d), ExploJumps κ → ∀ (α : Torus d n →₀ ℕ) (k : ℕ),
    let E := exploRun κ H α k
    (∀ x, actives (E.conf x) = 0) ∧ (E.forest = false → E.dfr = []) ∧
      ExploGhost α κ (exploFull E) E.cnt

def ExploGhostPiece : Prop := ExploDeliverStmt → ExploGhostStmt

/-- The boundary sites are unused, and only used sites are toppled. -/
def ExploUsedStmt : Prop :=
  ∀ (d n H : ℕ) (κ : KEnvV (Torus d n) d) (α : Torus d n →₀ ℕ) (k : ℕ),
    let E := exploRun κ H α k
    (∀ y ∈ E.bdry, ¬ E.used y) ∧ ∀ x, E.cnt x ≠ 0 → E.used x

/-- o.419: every accepted vertex at `x` is within `2 H` of the first one. -/
def ExploDistStmt : Prop :=
  ∀ (d n H : ℕ) (κ : KEnvV (Torus d n) d) (α : Torus d n →₀ ℕ) (k : ℕ) (x : Torus d n)
    (v w : Vtx), (exploRun κ H α k).first x = some v → (x, w) ∈ (exploRun κ H α k).acc →
      distg v w ≤ (2 * H : ℕ)

/-- o.419: every site has boundedly many accepted vertices. -/
def ExploCountStmt : Prop :=
  ∀ H : ℕ, ∃ M : ℕ, ∀ (d n : ℕ) (κ : KEnvV (Torus d n) d), ExploJumps κ →
    ∀ (α : Torus d n →₀ ℕ) (k : ℕ) (x : Torus d n),
      ((exploRun κ H α k).acc.filter fun q => decide (q.1 = x)).length ≤ M

def ExploCountPiece : Prop :=
  ExploDeliverStmt → ExploGhostStmt → ExploDistStmt → ExploCountStmt

/-- The run stops if the walk has a stabilizing list. -/
def ExploDoneStmt : Prop :=
  ∀ (d n H : ℕ) (κ : KEnvV (Torus d n) d) (α : Torus d n →₀ ℕ), ExploJumps κ →
    (∃ l, LegalW tstep Set.univ ∅ α κ l ∧ StableW tstep Set.univ ∅ α κ l) →
    ∃ N, (exploRun κ H α N).done

def ExploDonePiece : Prop :=
  LeastWStmt → ExploDeliverStmt → ExploGhostStmt → ExploUsedStmt → ExploDoneStmt

/-- o.418: at the end the used sites are the visited sites of the ordinary stabilization. -/
def ExploVisitStmt : Prop :=
  ∀ (d n H : ℕ) (κ : KEnvV (Torus d n) d) (α : Torus d n →₀ ℕ), ExploJumps κ →
    ∀ N, (exploRun κ H α N).done → ∀ x, (exploRun κ H α N).used x ↔ κ ∈ visT α ∅ x

def ExploVisitPiece : Prop :=
  LeastWStmt → ExploDeliverStmt → ExploGhostStmt → ExploUsedStmt → ExploVisitStmt

/-! ## Shared by the parts -/

/-- The count of a site is the number of times it is in the list. -/
lemma explo_runListK_count (α : Torus d n →₀ ℕ) (κ : KEnvV (Torus d n) d) (l : List (Torus d n))
    (x : Torus d n) : (runListK tstep α κ l).2 x = l.count x := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y ih =>
    have h : runListK tstep α κ (l ++ [y]) = toppleK tstep κ (runListK tstep α κ l) y := by
      unfold runListK
      rw [List.foldl_append]
      rfl
    rw [h, List.count_append, List.count_singleton, ← ih]
    unfold toppleK
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp [hxy, Ne.symm hxy]

lemma explo_instr_prob (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (instrLaw d lam) := by
  constructor
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold instrLaw
  simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  field_simp
  ring

/-- Almost surely every site has jump instructions arbitrarily late. -/
lemma explo_jumps_ae (n : ℕ) (hd : 0 < d) {lam r p : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ κ ∂lawT d n lam r p, ExploJumps κ := by
  have := explo_instr_prob hd hlam
  have msI : ∀ S : Set (Instr d), MeasurableSet S := fun _ => trivial
  have hnone : instrLaw d lam {none} = ENNReal.ofReal (lam / (1 + lam)) := by
    unfold instrLaw
    simp [Measure.dirac_apply' _ (msI {(none : Instr d)})]
  have h1 : ∀ᵐ J ∂(Measure.infinitePi fun _ : ℕ => instrLaw d lam),
      ∀ i : ℕ, ∃ j, i ≤ j ∧ J j ≠ none := by
    refine ae_all_iff.2 fun N => ?_
    rw [ae_iff]
    have hle : ∀ m : ℕ, (Measure.infinitePi fun _ : ℕ => instrLaw d lam)
        {J | ¬∃ j, N ≤ j ∧ J j ≠ none} ≤ ENNReal.ofReal (lam / (1 + lam)) ^ m := by
      intro m
      have hsub : {J : ℕ → Instr d | ¬∃ j, N ≤ j ∧ J j ≠ none}
          ⊆ Set.pi (Finset.Ico N (N + m) : Set ℕ) fun _ => {none} := by
        intro J hJ i hi
        simp only [Finset.coe_Ico, Set.mem_Ico] at hi
        by_contra h
        exact hJ ⟨i, hi.1, h⟩
      refine (measure_mono hsub).trans ?_
      rw [Measure.infinitePi_pi _ fun _ _ => msI _]
      simp [hnone]
    have hlt : ENNReal.ofReal (lam / (1 + lam)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ((div_lt_one (by linarith)).2 (by linarith))
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)
      zero_le
  have h2 : ∀ᵐ I ∂(Measure.infinitePi fun _ : Torus d n =>
      Measure.infinitePi fun _ : ℕ => instrLaw d lam),
      ∀ (y : Torus d n) (i : ℕ), ∃ j, i ≤ j ∧ I y j ≠ none := by
    refine ae_all_iff.2 fun y => ?_
    have hmp := measurePreserving_eval_infinitePi
      (fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => instrLaw d lam) y
    exact hmp.quasiMeasurePreserving.ae h1
  have hc : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → IsProbabilityMeasure (coin x) := by
    intro x hx
    constructor
    simp only [coin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hx.1 (by linarith [hx.2])]
    simp
  have := hc r hr
  unfold lawT lawKV
  exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae h2)

/-! ## The row -/

open scoped Classical in
theorem exploStmt_of_cut (leastW : LeastWStmt) (stabEx : StabExistsStmt)
    (deliver : ExploDeliverStmt) (ghost : ExploGhostPiece) (used : ExploUsedStmt)
    (dist : ExploDistStmt) (count : ExploCountPiece) (done : ExploDonePiece)
    (visit : ExploVisitPiece) : ExploStmt := by
  have hg := ghost deliver
  have hv := visit leastW deliver hg used
  have hdn := done leastW deliver hg used
  intro H
  obtain ⟨M, hM⟩ := count deliver hg dist H
  refine ⟨M, fun d n lam r p hd hlam hr hp α => ?_⟩
  filter_upwards [explo_jumps_ae (p := p) n hd hlam hr,
    stabEx (Torus d n) d tstep lam r p hd hlam hr hp Set.univ ∅ α] with κ hj hs
  have hterm : ∃ N, ((Exp.step κ H)^[N] (Exp.start α κ.1.1)).done := hdn d n H κ α hj hs
  have he : explo α H κ = exploRun κ H α (Nat.find hterm) := by
    unfold explo exploRun
    rw [dite_eq_left hterm]
  refine ⟨hterm, ?_, ?_, ?_⟩
  · rw [he]
    exact hv d n H κ α hj _ (Nat.find_spec hterm)
  · rw [he]
    exact dist d n H κ α _
  · rw [he]
    exact hM d n κ hj α _

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.exploStmt_of_cut
