/-
The first far sum is between zero and the mean number of visited sites: the rows of the walk sum
to one, and a site with an accepted vertex has been toppled by a legal list.
-/
import HighDimSeeded.Lower.Cuts.Explo
import HighDimSeeded.Lower.Cuts.Propag
import HighDimSeeded.Proofs.MeasW

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

open LowerCut

variable {d n : ℕ}

/-- One move keeps every accepted site toppled at least once. -/
private lemma wbound_step (deliver : ExploDeliverStmt) (κ : KEnvV (Torus d n) d)
    (hj : ExploJumps κ) (H : ℕ) (E : Exp d n) (hst : ∀ x, actives (E.conf x) = 0)
    (h : ∀ q ∈ E.acc, 0 < E.cnt q.1) :
    ∀ q ∈ (Exp.step κ H E).acc, 0 < (Exp.step κ H E).cnt q.1 := by
  unfold Exp.step
  rcases E.queue with _ | ⟨⟨y, w⟩, rest⟩
  · dsimp only
    split_ifs <;> exact h
  · obtain ⟨-, hlt, heq, -⟩ := deliver d n κ hj E.conf E.cnt y hst
    have hmono : ∀ x, E.cnt x
        ≤ (localW tstep κ ∅ y (Function.update E.conf y (arrive (E.conf y)), E.cnt)).1.2 x := by
      intro x
      by_cases hx : x = y
      · exact hx ▸ hlt.le
      · exact (heq x hx).ge
    dsimp only
    split_ifs
    · intro q hq
      rcases List.mem_append.1 hq with h1 | h1
      · exact lt_of_lt_of_le (h q h1) (hmono _)
      · rw [List.mem_singleton.1 h1]
        exact lt_of_le_of_lt (Nat.zero_le _) hlt
    · exact h
    · exact fun q hq => lt_of_lt_of_le (h q hq) (hmono _)

private lemma wbound_acc (deliver : ExploDeliverStmt) (ghost : ExploGhostStmt)
    (κ : KEnvV (Torus d n) d) (hj : ExploJumps κ) (H : ℕ) (α : Torus d n →₀ ℕ) (k : ℕ) :
    ∀ q ∈ (exploRun κ H α k).acc, 0 < (exploRun κ H α k).cnt q.1 := by
  induction k with
  | zero => simp [exploRun, Exp.start]
  | succ k ih =>
    have e : exploRun κ H α (k + 1) = Exp.step κ H (exploRun κ H α k) :=
      Function.iterate_succ_apply' _ _ _
    rw [e]
    exact wbound_step deliver κ hj H _ (ghost d n H κ hj α k).1 ih

/-- A site which the exploration has toppled is visited by the walk. -/
private lemma wbound_visit (ghost : ExploGhostStmt) (κ : KEnvV (Torus d n) d) (hj : ExploJumps κ)
    (H : ℕ) (α : Torus d n →₀ ℕ) (k : ℕ) (x : Torus d n) (hx : 0 < (exploRun κ H α k).cnt x) :
    κ ∈ visT α ∅ x := by
  obtain ⟨L, hL, hrun⟩ := (ghost d n H κ hj α k).2.2
  have hcnt : L.count x = (exploRun κ H α k).cnt x := by
    rw [← explo_runListK_count α κ, hrun]
  have hmem : x ∈ L := List.count_pos_iff.1 (hcnt ▸ hx)
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
  unfold visT
  rw [Finset.coe_empty]
  refine ⟨trivial, l₁, fun i hi => ?_, ?_⟩
  · have h := hL i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at h
  · have h := (hL l₁.length (by simp)).2
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
      List.take_left] at h
    exact lt_of_le_of_lt (Nat.zero_le _) h

theorem WBoundStmt_holds (deliver : ExploDeliverStmt) (ghost : ExploGhostStmt) : WBoundStmt := by
  intro d n H t lam r p hd hlam hr _ α
  have := prop_prob (n := n) (p := p) hd hlam hr
  have hnn : ∀ x y : Torus d n, 0 ≤ (walkT d n ^ 1) x y := fun x y => by
    rw [pow_one]
    unfold walkT
    positivity
  have hind : ∀ (A : Set (KEnvV (Torus d n) d)) κ, 0 ≤ ind A κ := fun A κ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) κ
  refine ⟨integral_nonneg fun κ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hnn x y) (hind _ _), ?_⟩
  have hint : ∀ x, Integrable (ind (visT α ∅ x)) (lawT d n lam r p) := fun x =>
    (integrable_const (1 : ℝ)).indicator
      ((MeasWStmt_holds (Torus d n) d tstep Set.univ _ α).2 x).1
  have hT : Tsum lam r p α = ∫ κ, ∑ x, ind (visT α ∅ x) κ ∂lawT d n lam r p := by
    rw [integral_finsetSum _ fun x _ => hint x]
    simp [Tsum, Qf, Lf]
  rw [hT]
  unfold Qfar
  refine integral_mono_of_nonneg (ae_of_all _ fun κ => Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hnn x y) (hind _ _))
    (integrable_finsetSum _ fun x _ => hint x) ?_
  filter_upwards [explo_jumps_ae n hd hlam hr] with κ hj
  refine Finset.sum_le_sum fun x _ => ?_
  have hfar : ∀ y, ind {κ | (explo α H κ).far t x y} κ ≤ ind (visT α ∅ x) κ := by
    intro y
    by_cases h : (explo α H κ).far t x y
    swap
    · unfold ind
      rw [Set.indicator_of_notMem (show κ ∉ {κ | (explo α H κ).far t x y} from h)]
      exact hind _ _
    obtain ⟨k, hk⟩ : ∃ k, explo α H κ = exploRun κ H α k := by
      unfold explo
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨0, rfl⟩
    have h' := h
    rw [hk] at h'
    obtain ⟨-, v, _, hv, -⟩ := h'
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.1 hv
    have hqx : q.1 = x := of_decide_eq_true (List.find?_some hq :)
    have hpos := wbound_acc deliver ghost κ hj H α k q (List.mem_of_find?_eq_some hq)
    rw [hqx] at hpos
    have hvis := wbound_visit ghost κ hj H α k x hpos
    unfold ind
    rw [Set.indicator_of_mem (show κ ∈ {κ | (explo α H κ).far t x y} from h),
      Set.indicator_of_mem hvis]
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfar y) (hnn x y)).trans ?_
  rw [← Finset.sum_mul, prop_walk_row hd 1 x, one_mul]

end ArwHighDim.Seeded.Lower
