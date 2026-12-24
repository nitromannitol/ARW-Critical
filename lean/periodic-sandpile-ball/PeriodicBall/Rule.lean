/- The auxiliary sending rule on the cells, for an input of finite support and either sign: the
counts stay nonnegative, a cell that has sent keeps at least `K` particles, the cells that have sent
are few and close to the positive part of the input, a finished run exists, and the full-cycle
counts satisfy a discrete Poisson identity with an error bounded by `2d`. -/
import PeriodicBall.Root
import LaplacianGrowth.Lattice.Properties

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

open Finset

variable {d : ℕ}

/-! ### Counting the particles sent in each direction -/

private lemma bigK_pos (hd : 0 < d) : 1 ≤ bigK d :=
  (by omega : 1 ≤ 2 * d).trans (Nat.le_add_left _ _)

private lemma bitR_nonneg (p : ℤ) (i : Dir d) : 0 ≤ bitR p i := by
  unfold bitR; split <;> omega

private lemma bitR_le_one (p : ℤ) (i : Dir d) : bitR p i ≤ 1 := by
  unfold bitR; split <;> omega

/-- A multiple of `2d` leaves no partial cycle. -/
private lemma bitR_mul (t : ℤ) (i : Dir d) : bitR (2 * (d : ℤ) * t) i = 0 := by
  unfold bitR
  rw [Int.mul_emod_right]
  split <;> omega

/-- Among the pairs `2j, 2j + 1` with `j < n`, exactly `r` numbers lie below `r`, for `0 ≤ r ≤ 2n`. -/
private lemma count_pairs (n : ℕ) (r : ℤ) :
    ∑ j ∈ range n, ((if 2 * (j : ℤ) + 1 < r then (1 : ℤ) else 0) +
      (if 2 * (j : ℤ) < r then (1 : ℤ) else 0)) = max 0 (min r (2 * n)) := by
  induction n with
  | zero => simp only [range_zero, sum_empty, Nat.cast_zero, mul_zero]; omega
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    split_ifs <;> omega

/-- The partial cycle of `p` sends one particle in each of the first `p mod 2d` directions. -/
private lemma sum_bitR (hd : 0 < d) (p : ℤ) : ∑ i : Dir d, bitR p i = p % (2 * d : ℤ) := by
  have h0 : 0 ≤ p % (2 * d : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : p % (2 * d : ℤ) < 2 * d := Int.emod_lt_of_pos _ (by omega)
  rw [Fintype.sum_prod_type]
  have e : ∀ j : Fin d, ∑ b : Bool, bitR p (j, b) =
      (if 2 * ((j : ℕ) : ℤ) + 1 < p % (2 * d : ℤ) then (1 : ℤ) else 0) +
      (if 2 * ((j : ℕ) : ℤ) < p % (2 * d : ℤ) then (1 : ℤ) else 0) := by
    intro j
    rw [Fintype.sum_bool]
    simp [bitR, idx]
  rw [sum_congr rfl (fun j _ => e j)]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      (if 2 * (j : ℤ) + 1 < p % (2 * d : ℤ) then (1 : ℤ) else 0) +
      (if 2 * (j : ℤ) < p % (2 * d : ℤ) then (1 : ℤ) else 0)) d, count_pairs]
  generalize p % (2 * d : ℤ) = r at *
  omega

/-- The `p` particles of a cell are split among the `2d` directions. -/
private lemma sum_sent (hd : 0 < d) (p : ℤ) : ∑ i : Dir d, sent p i = p := by
  simp only [sent, sum_add_distrib, sum_bitR hd, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  have := Int.mul_ediv_add_emod p (2 * d : ℤ)
  push_cast
  linear_combination this

/-- More particles at a cell never means fewer sent in a direction. -/
private lemma sent_mono (hd : 0 < d) (i : Dir d) {p p' : ℤ} (h : p ≤ p') :
    sent p i ≤ sent p' i := by
  have hm : (0 : ℤ) < 2 * d := by omega
  have h1 : p / (2 * d : ℤ) ≤ p' / (2 * d : ℤ) := Int.ediv_le_ediv hm h
  have e1 := Int.mul_ediv_add_emod p (2 * d : ℤ)
  have e2 := Int.mul_ediv_add_emod p' (2 * d : ℤ)
  have r1 := Int.emod_lt_of_pos p hm
  have r2 := Int.emod_nonneg p' hm.ne'
  unfold sent bitR
  generalize p / (2 * d : ℤ) = q at *
  generalize p' / (2 * d : ℤ) = q' at *
  generalize p % (2 * d : ℤ) = s at *
  generalize p' % (2 * d : ℤ) = s' at *
  rcases h1.lt_or_eq with h2 | h2
  · split_ifs <;> omega
  · subst h2
    have : s ≤ s' := by linarith
    split_ifs <;> omega

private lemma sent_nonneg (hd : 0 < d) {p : ℤ} (hp : 0 ≤ p) (i : Dir d) : 0 ≤ sent p i :=
  add_nonneg (Int.ediv_nonneg hp (by omega)) (bitR_nonneg p i)

private lemma sent_zero (i : Dir d) : sent 0 i = 0 := by
  unfold sent bitR
  simp only [Int.zero_ediv, Int.zero_emod]
  split <;> omega

/-! ### Directions -/

private lemma step_opp (i : Dir d) : step (opp i) = -step i := by
  rcases i with ⟨j, b⟩
  cases b <;> simp [step, opp, Pi.single_neg]

private lemma opp_opp (i : Dir d) : opp (opp i) = i := by
  simp [opp]

private lemma step_false (j : Fin d) : step ((j, false) : Dir d) = Pi.single j 1 := by
  simp [step]

private lemma step_true (j : Fin d) : step ((j, true) : Dir d) = Pi.single j (-1) := by
  simp [step]

private lemma step_ne_zero (i : Dir d) : step i ≠ 0 := by
  intro h
  have := congrFun h i.1
  unfold step at this
  rw [Pi.single_eq_same] at this
  split at this <;> simp at this

/-- A sum over the `2d` directions, as a sum over the coordinate axes. -/
private lemma sum_dir {R : Type*} [AddCommMonoid R] (g : Cell d → R) (x : Cell d) :
    ∑ i : Dir d, g (x + step i) =
      ∑ j : Fin d, (g (x + Pi.single j 1) + g (x - Pi.single j 1)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, step_true, step_false, Pi.single_neg, ← sub_eq_add_neg]
  exact add_comm _ _

/-! ### The identity for the full cycles -/

/-- The identity for the Laplacian of the full-cycle counts, in integers, for every `F`. -/
private lemma lap_int (hd : 0 < d) (a F : Cell d → ℤ) (x : Cell d) :
    ∑ i : Dir d, full F (x + step i) - 2 * d * full F x = height a F x - a x + errE F x := by
  have e1 : ∑ i : Dir d, bitR (F (x + step i)) (opp i) = ∑ i : Dir d, bitR (F (x - step i)) i := by
    refine Fintype.sum_equiv (Function.Involutive.toPerm opp opp_opp) _ _ (fun i => ?_)
    simp [step_opp]
  have e2 := Int.mul_ediv_add_emod (F x) (2 * d : ℤ)
  unfold height errE sent full
  simp only [sum_add_distrib, sum_sub_distrib, sum_bitR hd, e1]
  linear_combination -e2

private lemma lap_real (hd : 0 < d) (a F : Cell d → ℤ) (x : Cell d) :
    (zd d).laplacian (fun y => (full F y : ℝ)) x = ((height a F x - a x + errE F x : ℤ) : ℝ) := by
  rw [← lap_int hd a F x, zd_laplacian_apply]
  have h : ∑ i : Dir d, (full F (x + step i) : ℝ) =
      ∑ j : Fin d, ((full F (x + Pi.single j 1) : ℝ) + full F (x - Pi.single j 1)) :=
    sum_dir (fun y => (full F y : ℝ)) x
  push_cast
  rw [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma errE_abs (F : Cell d → ℤ) (x : Cell d) : |errE F x| ≤ 2 * d := by
  have hcard : ∑ _i : Dir d, (1 : ℤ) = 2 * d := by
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast
    ring
  have l : -∑ _i : Dir d, (1 : ℤ) ≤ errE F x := by
    unfold errE
    rw [← sum_neg_distrib]
    exact sum_le_sum fun i _ => by
      have := bitR_nonneg (F x) i
      have := bitR_le_one (F (x - step i)) i
      omega
  have u : errE F x ≤ ∑ _i : Dir d, (1 : ℤ) := by
    unfold errE
    exact sum_le_sum fun i _ => by
      have := bitR_le_one (F x) i
      have := bitR_nonneg (F (x - step i)) i
      omega
  rw [hcard] at l u
  rw [abs_le]
  constructor <;> linarith

/-! ### Runs -/

private lemma le_add_single (F : Cell d → ℤ) (y x : Cell d) :
    F x ≤ (F + Pi.single y 1 : Cell d → ℤ) x := by
  by_cases h : x = y
  · subst h; simp
  · simp [h]

/-- Counts are nonnegative along a run. -/
private lemma run_nonneg {a F : Cell d → ℤ} (r : Run a F) (x : Cell d) : 0 ≤ F x := by
  induction r with
  | zero => simp
  | @send F _ y _ ih => exact ih.trans (le_add_single F y x)

private lemma incoming_mono (hd : 0 < d) {F G : Cell d → ℤ} (h : ∀ x, F x ≤ G x) (x : Cell d) :
    ∑ i : Dir d, sent (F (x + step i)) (opp i) ≤ ∑ i : Dir d, sent (G (x + step i)) (opp i) :=
  sum_le_sum fun _ _ => sent_mono hd _ (h _)

/-- A cell that has sent keeps at least `K` particles. -/
private lemma run_retained (hd : 0 < d) {a F : Cell d → ℤ} (r : Run a F) (x : Cell d)
    (pos : 0 < F x) : (bigK d : ℤ) ≤ height a F x := by
  induction r with
  | zero => simp at pos
  | @send F _ y h ih =>
    have him := incoming_mono hd (le_add_single F y) x
    unfold height at h ih ⊢
    by_cases hx : x = y
    · rw [hx] at him ⊢
      have e : (F + Pi.single y 1 : Cell d → ℤ) y = F y + 1 := by simp
      rw [e]
      omega
    · have e : (F + Pi.single y 1 : Cell d → ℤ) x = F x := by simp [hx]
      rw [e] at pos ⊢
      have := ih pos
      omega

/-- The cells that have sent form a finite set. -/
private lemma run_finite {a F : Cell d → ℤ} (r : Run a F) : {x | 0 < F x}.Finite := by
  induction r with
  | zero => simp
  | @send F _ y _ ih =>
    refine (ih.insert y).subset fun x hx => ?_
    by_cases h : x = y
    · exact Set.mem_insert_iff.2 (Or.inl h)
    · refine Set.mem_insert_iff.2 (Or.inr ?_)
      simpa [h] using hx

/-- Shifting a set of cells: the cells moved out of the set carry nothing. -/
private lemma sent_shift_le (hd : 0 < d) {F : Cell d → ℤ} (hF : ∀ x, 0 ≤ F x)
    (T : Finset (Cell d)) (v : Cell d) (j : Dir d)
    (hT : ∀ z ∈ T, z + v ∉ T → F (z + v) = 0) :
    ∑ z ∈ T, sent (F (z + v)) j ≤ ∑ w ∈ T, sent (F w) j := by
  classical
  calc ∑ z ∈ T, sent (F (z + v)) j
      = ∑ z ∈ T.filter (fun z => z + v ∈ T), sent (F (z + v)) j :=
        (sum_filter_of_ne fun z hz hne => by
          by_contra hc
          exact hne (by rw [hT z hz hc, sent_zero])).symm
    _ = ∑ w ∈ (T.filter (fun z => z + v ∈ T)).image (fun z => z + v), sent (F w) j :=
        by rw [sum_image (add_left_injective v).injOn]
    _ ≤ ∑ w ∈ T, sent (F w) j := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => sent_nonneg hd (hF w) j)
        intro w hw
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
        exact (mem_filter.1 hz).2

/-- On a finite set of cells whose outside neighbours have not sent, the total height is at most
the total input: particles only move inside the set or leave it. -/
private lemma sum_height_le (hd : 0 < d) (a : Cell d → ℤ) {F : Cell d → ℤ} (hF : ∀ x, 0 ≤ F x)
    (T : Finset (Cell d)) (hT : ∀ z ∈ T, ∀ i : Dir d, z + step i ∉ T → F (z + step i) = 0) :
    ∑ z ∈ T, height a F z ≤ ∑ z ∈ T, a z := by
  have key : ∑ z ∈ T, ∑ i : Dir d, sent (F (z + step i)) (opp i) ≤ ∑ z ∈ T, F z := by
    rw [sum_comm]
    calc ∑ i : Dir d, ∑ z ∈ T, sent (F (z + step i)) (opp i)
        ≤ ∑ i : Dir d, ∑ w ∈ T, sent (F w) (opp i) :=
          sum_le_sum fun i _ => sent_shift_le hd hF T (step i) (opp i) (fun z hz h => hT z hz i h)
      _ = ∑ w ∈ T, ∑ i : Dir d, sent (F w) (opp i) := sum_comm
      _ = ∑ w ∈ T, F w := sum_congr rfl fun w _ =>
          (Fintype.sum_equiv (Function.Involutive.toPerm opp opp_opp) _ (fun i => sent (F w) i)
            (fun _ => rfl)).trans (sum_sent hd (F w))
  unfold height
  rw [sum_sub_distrib, sum_add_distrib]
  linarith

/-- `K` times the number of cells that have sent is at most the positive mass of the input. -/
private lemma run_card (hd : 0 < d) {a F : Cell d → ℤ} (ha : (Function.support a).Finite)
    (r : Run a F) : (bigK d : ℤ) * {x | 0 < F x}.ncard ≤ ∑ᶠ x, max (a x) 0 := by
  classical
  have hS := run_finite r
  have hF := run_nonneg r
  set T := hS.toFinset with hTdef
  have hT : ∀ z ∈ T, ∀ i : Dir d, z + step i ∉ T → F (z + step i) = 0 := by
    intro z _ i h
    have : ¬ 0 < F (z + step i) := fun h' => h (hS.mem_toFinset.2 h')
    have := hF (z + step i)
    omega
  have h1 := sum_height_le hd a hF T hT
  have h2 : ∑ z ∈ T, (bigK d : ℤ) ≤ ∑ z ∈ T, height a F z :=
    sum_le_sum fun z hz => run_retained hd r z (hS.mem_toFinset.1 hz)
  have h3 : ∑ z ∈ T, a z ≤ ∑ z ∈ T ∪ ha.toFinset, max (a z) 0 :=
    (sum_le_sum fun z _ => le_max_left _ _).trans
      (sum_le_sum_of_subset_of_nonneg subset_union_left fun z _ _ => le_max_right _ _)
  have h4 : ∑ᶠ x, max (a x) 0 = ∑ z ∈ T ∪ ha.toFinset, max (a z) 0 := by
    apply finsum_eq_sum_of_support_subset
    intro x hx
    rw [coe_union, Set.Finite.coe_toFinset]
    right
    rw [Set.Finite.coe_toFinset, Function.mem_support]
    intro h0
    exact hx (by simp [h0])
  rw [Set.ncard_eq_toFinset_card _ hS, h4]
  change (bigK d : ℤ) * (T.card : ℤ) ≤ _
  rw [sum_const, nsmul_eq_mul] at h2
  linarith

/-! ### Chains of cells that have sent -/

/-- The lattice graph: two cells are joined when they differ by one step. -/
private def latG (d : ℕ) : SimpleGraph (Cell d) where
  Adj u v := u ≠ v ∧ ∃ i : Dir d, v = u + step i
  symm := ⟨fun u v ⟨h, i, e⟩ => ⟨h.symm, opp i, by rw [e, step_opp]; simp⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma latG_adj {u v : Cell d} :
    (latG d).Adj u v ↔ u ≠ v ∧ ∃ i : Dir d, v = u + step i := Iff.rfl

private lemma cellPoint_add (x y : Cell d) : cellPoint (x + y) = cellPoint x + cellPoint y := by
  unfold cellPoint
  rw [← WithLp.toLp_add]
  congr 1
  funext j
  simp

private lemma cellPoint_sub (x y : Cell d) : cellPoint (x - y) = cellPoint x - cellPoint y := by
  unfold cellPoint
  rw [← WithLp.toLp_sub]
  congr 1
  funext j
  simp

private lemma cellPoint_zero : cellPoint (0 : Cell d) = 0 := by
  simpa using cellPoint_sub (0 : Cell d) 0

private lemma norm_cellPoint_step (i : Dir d) : ‖cellPoint (step i)‖ = 1 := by
  have : cellPoint (step i) = PiLp.single 2 i.1 (((if i.2 then -1 else 1 : ℤ)) : ℝ) := by
    unfold cellPoint step
    rw [← PiLp.toLp_single]
    congr 1
    funext j
    by_cases h : j = i.1
    · subst h; simp
    · simp [h]
  rw [this, PiLp.norm_single]
  split <;> simp

/-- Along a walk of the lattice the Euclidean distance grows by at most one per step. -/
private lemma walk_norm {S : Set (Cell d)} {u v : S} (p : ((latG d).induce S).Walk u v) :
    ‖cellPoint (u.1 - v.1)‖ ≤ p.length := by
  induction p with
  | nil => simp [cellPoint_zero]
  | @cons x y z h p ih =>
    obtain ⟨_, i, e⟩ := latG_adj.1 (SimpleGraph.induce_adj.1 h)
    have hw : cellPoint y.1 = cellPoint x.1 + cellPoint (step i) := by rw [e, cellPoint_add]
    rw [cellPoint_sub] at ih ⊢
    rw [SimpleGraph.Walk.length_cons]
    calc ‖cellPoint x.1 - cellPoint z.1‖
        = ‖-cellPoint (step i) + (cellPoint y.1 - cellPoint z.1)‖ := by
          rw [hw]; congr 1; abel
      _ ≤ ‖-cellPoint (step i)‖ + ‖cellPoint y.1 - cellPoint z.1‖ := norm_add_le _ _
      _ ≤ 1 + p.length := by rw [norm_neg, norm_cellPoint_step]; linarith
      _ = ((p.length + 1 : ℕ) : ℝ) := by push_cast; ring

/-- A cell that has sent is joined, through cells that have sent, to a cell where the input is
positive; hence it lies within distance the number of such cells of that cell. -/
private lemma run_reach (hd : 0 < d) {a F : Cell d → ℤ} (r : Run a F) (x : Cell d)
    (hx : 0 < F x) :
    ∃ y, 0 < a y ∧ ‖cellPoint (x - y)‖ ≤ ({z | 0 < F z}.ncard : ℝ) := by
  classical
  set S := {z | 0 < F z} with hSdef
  have hS : S.Finite := run_finite r
  have hF := run_nonneg r
  let H := (latG d).induce S
  let T : Finset (Cell d) :=
    hS.toFinset.filter (fun z => ∃ hz : z ∈ S, H.Reachable ⟨x, hx⟩ ⟨z, hz⟩)
  have hT : ∀ z ∈ T, ∀ i : Dir d, z + step i ∉ T → F (z + step i) = 0 := by
    intro z hz i hzi
    obtain ⟨hzS, hzr⟩ := (mem_filter.1 hz).2
    by_contra hne
    have hpos : 0 < F (z + step i) := lt_of_le_of_ne (hF _) (Ne.symm hne)
    have hadj : H.Adj ⟨z, hzS⟩ ⟨z + step i, hpos⟩ :=
      SimpleGraph.induce_adj.2 (latG_adj.2 ⟨fun h => step_ne_zero i (by simpa using h), i, rfl⟩)
    exact hzi (mem_filter.2 ⟨hS.mem_toFinset.2 hpos, hpos, hzr.trans hadj.reachable⟩)
  have hxT : x ∈ T := mem_filter.2 ⟨hS.mem_toFinset.2 hx, hx, SimpleGraph.Reachable.refl _⟩
  have h1 := sum_height_le hd a hF T hT
  have hK : (0 : ℤ) < bigK d := by have := bigK_pos hd; omega
  have h2 : 0 < ∑ z ∈ T, height a F z := by
    refine sum_pos (fun z hz => ?_) ⟨x, hxT⟩
    obtain ⟨hzS, _⟩ := (mem_filter.1 hz).2
    have := run_retained hd r z hzS
    omega
  obtain ⟨y, hyT, hy⟩ :=
    exists_lt_of_sum_lt (show ∑ z ∈ T, (0 : ℤ) < ∑ z ∈ T, a z by rw [sum_const_zero]; linarith)
  obtain ⟨hyS, hreach⟩ := (mem_filter.1 hyT).2
  refine ⟨y, hy, ?_⟩
  haveI : Fintype S := hS.fintype
  obtain ⟨p⟩ := hreach
  have hp := p.bypass_isPath.length_lt
  have hcard : Fintype.card S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hle : p.bypass.length ≤ S.ncard := by rw [← hcard]; exact hp.le
  calc ‖cellPoint (x - y)‖ ≤ p.bypass.length := walk_norm p.bypass
    _ ≤ S.ncard := by exact_mod_cast hle

/-! ### Every run stops -/

/-- A run stays below any nonnegative `G` whose heights are at most `K` at the cells that send. -/
private lemma run_le (hd : 0 < d) {a G : Cell d → ℤ} (hG : ∀ x, 0 ≤ G x)
    (cap : ∀ F x, Run a F → (bigK d : ℤ) < height a F x → height a G x ≤ bigK d)
    {F : Cell d → ℤ} (r : Run a F) : ∀ x, F x ≤ G x := by
  induction r with
  | zero => exact hG
  | @send F r x h ih =>
    intro y
    by_cases e : y = x
    · rw [e]
      have hu := incoming_mono hd ih x
      have hc := cap F x r h
      unfold height at h hc
      have : (F + Pi.single x 1 : Cell d → ℤ) x = F x + 1 := by simp
      rw [this]
      omega
    · have : (F + Pi.single x 1 : Cell d → ℤ) y = F y := by simp [e]
      rw [this]
      exact ih y

/-- If a family of nonnegative integer functions contains zero and admits a finitely supported
upper bound, it has a maximal member. Adapted from the library periodic-sandpiles. -/
private lemma maximal_under {V : Type} {P : (V → ℤ) → Prop} (z : P 0)
    (b : V → ℤ) (s : Finset V) (hb : ∀ x, x ∉ s → b x = 0)
    (bd : ∀ f, P f → ∀ x, 0 ≤ f x ∧ f x ≤ b x) :
    ∃ f, P f ∧ ∀ g, P g → (∀ x, f x ≤ g x) → ∀ x, g x ≤ f x := by
  classical
  let Q (a : ℤ) := ∃ f, P f ∧ ∑ x ∈ s, f x = a
  have B : ∃ m, ∀ a, Q a → a ≤ m := by
    refine ⟨∑ x ∈ s, b x, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact sum_le_sum fun x _ => (bd f hf x).2
  obtain ⟨_, ⟨f, hf, rfl⟩, maximal⟩ := Int.exists_greatest_of_bdd B ⟨_, 0, z, rfl⟩
  refine ⟨f, hf, ?_⟩
  intro g hg hle x
  by_contra! h
  have mem : x ∈ s := by
    by_contra a
    have := bd f hf x
    have := bd g hg x
    specialize hb x a
    omega
  exact (sum_lt_sum (s := s) (fun j _ => hle j) ⟨x, mem, h⟩).not_ge (maximal _ ⟨g, hg, rfl⟩)

/-- The square of the Euclidean norm of a cell. -/
private def sqn (x : Cell d) : ℤ := ∑ j, x j ^ 2

private lemma norm_sq_cellPoint (x : Cell d) : ‖cellPoint x‖ ^ 2 = (sqn x : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [cellPoint, sqn, sq_abs]

private lemma sqn_add_single (x : Cell d) (j : Fin d) (s : ℤ) :
    sqn (x + Pi.single j s) = sqn x + 2 * s * x j + s ^ 2 := by
  have h : ∀ k, (x + Pi.single j s : Cell d) k ^ 2 =
      x k ^ 2 + (if k = j then 2 * s * x j + s ^ 2 else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk
      rw [if_pos rfl, Pi.add_apply, Pi.single_eq_same]
      ring
    · simp [hk]
  unfold sqn
  rw [sum_congr rfl fun k _ => h k, sum_add_distrib, sum_ite_eq', if_pos (mem_univ j)]
  ring

/-- A concave cap `c (N - |x|²)`, cut at zero. -/
private def tentT (c N : ℤ) (x : Cell d) : ℤ := c * max 0 (N - sqn x)

/-- Where the cap is not cut, `2d` times it has the height `a x - 2 d c`. -/
private lemma height_tent (hd : 0 < d) (a : Cell d → ℤ) (c N : ℤ) (x : Cell d)
    (hx : ∀ v : Cell d, (v = 0 ∨ ∃ i : Dir d, v = step i) → sqn (x + v) ≤ N) :
    height a (fun y => 2 * d * tentT c N y) x = a x - 2 * d * c := by
  have h := lap_int hd a (fun y => 2 * d * tentT c N y) x
  have hfull : ∀ y, full (fun y => 2 * (d : ℤ) * tentT c N y) y = tentT c N y :=
    fun y => Int.mul_ediv_cancel_left _ (by omega)
  have herr : errE (fun y => 2 * (d : ℤ) * tentT c N y) x = 0 := by
    simp [errE, bitR_mul]
  simp only [hfull, herr] at h
  have hT : ∀ v, (v = 0 ∨ ∃ i : Dir d, v = step i) →
      tentT c N (x + v) = c * (N - sqn (x + v)) := fun v hv => by
    unfold tentT
    rw [max_eq_right (by linarith [hx v hv])]
  have h0 : tentT c N x = c * (N - sqn x) := by simpa using hT 0 (Or.inl rfl)
  have hp : ∀ j : Fin d, tentT c N (x + step (j, false)) = c * (N - (sqn x + 2 * x j + 1)) := by
    intro j
    rw [hT _ (Or.inr ⟨_, rfl⟩), step_false, sqn_add_single]
    ring
  have hm : ∀ j : Fin d, tentT c N (x + step (j, true)) = c * (N - (sqn x - 2 * x j + 1)) := by
    intro j
    rw [hT _ (Or.inr ⟨_, rfl⟩), step_true, sqn_add_single]
    ring
  have hsum : ∑ i : Dir d, tentT c N (x + step i) = 2 * d * (c * (N - sqn x)) - 2 * d * c := by
    calc ∑ i : Dir d, tentT c N (x + step i)
        = ∑ j : Fin d, ∑ b : Bool, tentT c N (x + step (j, b)) := Fintype.sum_prod_type _
      _ = ∑ _j : Fin d, (2 * (c * (N - sqn x)) - 2 * c) := sum_congr rfl fun j _ => by
          rw [Fintype.sum_bool, hp, hm]
          ring
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [hsum, h0] at h
  linear_combination -h

/-- Every input of finite support has a finished run. -/
private lemma done_exists (hd : 0 < d) {a : Cell d → ℤ} (ha : (Function.support a).Finite) :
    ∃ F, Done a F := by
  classical
  set M : ℤ := ∑ᶠ x, max (a x) 0 with hM
  set U := ha.toFinset with hU
  set ρ : ℝ := ∑ y ∈ U, ‖cellPoint y‖ with hρ
  set c : ℤ := ∑ y ∈ U, |a y| with hc
  set N : ℤ := ⌈((M : ℝ) + ρ + 1) ^ 2⌉ with hN
  have hc0 : 0 ≤ c := sum_nonneg fun _ _ => abs_nonneg _
  have hN0 : 0 ≤ N := Int.ceil_nonneg (sq_nonneg _)
  have hca : ∀ x, a x ≤ c := by
    intro x
    by_cases hx : x ∈ U
    · exact (le_abs_self (a x)).trans
        (single_le_sum (f := fun y => |a y|) (fun _ _ => abs_nonneg _) hx)
    · have : a x = 0 := by simpa [hU, Set.Finite.mem_toFinset, Function.mem_support] using hx
      rw [this]
      exact hc0
  -- the cells that ever send lie in a fixed ball
  have hbound : ∀ F, Run a F → ∀ x, 0 < F x → ‖cellPoint x‖ ≤ M + ρ := by
    intro F r x hx
    obtain ⟨y, hy, hxy⟩ := run_reach hd r x hx
    have h1 := run_card hd ha r
    have hK1 : (1 : ℤ) ≤ bigK d := by exact_mod_cast bigK_pos hd
    have h2 := mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg (α := ℤ) {x | 0 < F x}.ncard)
    have h3 : ({x | 0 < F x}.ncard : ℤ) ≤ M := by linarith
    have h4 : ({x | 0 < F x}.ncard : ℝ) ≤ M := by exact_mod_cast h3
    have hyU : y ∈ U := ha.mem_toFinset.2 (ne_of_gt hy)
    have hy' : ‖cellPoint y‖ ≤ ρ :=
      single_le_sum (f := fun y => ‖cellPoint y‖) (fun _ _ => norm_nonneg _) hyU
    have hsplit : cellPoint x = cellPoint (x - y) + cellPoint y := by
      rw [cellPoint_sub]; abel
    rw [hsplit]
    linarith [norm_add_le (cellPoint (x - y)) (cellPoint y)]
  have hsq : ∀ F, Run a F → ∀ x, 0 < F x →
      ∀ v : Cell d, (v = 0 ∨ ∃ i : Dir d, v = step i) → sqn (x + v) ≤ N := by
    intro F r x hx v hv
    have hv1 : ‖cellPoint v‖ ≤ 1 := by
      rcases hv with rfl | ⟨i, rfl⟩
      · rw [cellPoint_zero, norm_zero]; norm_num
      · rw [norm_cellPoint_step]
    have hn : ‖cellPoint (x + v)‖ ≤ M + ρ + 1 := by
      rw [cellPoint_add]
      linarith [norm_add_le (cellPoint x) (cellPoint v), hbound F r x hx]
    have hs : (sqn (x + v) : ℝ) ≤ ((M : ℝ) + ρ + 1) ^ 2 := by
      rw [← norm_sq_cellPoint]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    have := Int.le_ceil (((M : ℝ) + ρ + 1) ^ 2)
    exact_mod_cast hs.trans this
  let G : Cell d → ℤ := fun y => 2 * d * tentT c N y
  have hG : ∀ x, 0 ≤ G x := fun x =>
    mul_nonneg (by positivity) (mul_nonneg hc0 (le_max_left _ _))
  have cap : ∀ F x, Run a F → (bigK d : ℤ) < height a F x → height a G x ≤ bigK d := by
    intro F x r h
    have r' := Run.send r x h
    have hx' : 0 < (F + Pi.single x 1 : Cell d → ℤ) x := by
      rw [Pi.add_apply, Pi.single_eq_same]
      linarith [run_nonneg r x]
    rw [show height a G x = a x - 2 * d * c from height_tent hd a c N x (hsq _ r' x hx')]
    have := hca x
    have : c ≤ 2 * (d : ℤ) * c := by
      have : (1 : ℤ) ≤ d := by omega
      nlinarith
    have : (0 : ℤ) ≤ bigK d := by positivity
    linarith
  let box : Finset (Cell d) := Fintype.piFinset fun _ : Fin d => Icc (-N) N
  have hb : ∀ x, x ∉ box → G x = 0 := by
    intro x hx
    simp only [box, Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    rw [mem_Icc] at hj
    have h1 : x j ^ 2 ≤ sqn x :=
      single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ j)
    have h2 : N < sqn x := by
      by_cases hl : -N ≤ x j
      · have hu : N + 1 ≤ x j := by
          by_contra hu
          exact hj ⟨hl, by omega⟩
        have h4 := mul_self_le_mul_self (by omega : (0 : ℤ) ≤ N + 1) hu
        nlinarith
      · have hu : N + 1 ≤ -x j := by omega
        have h4 := mul_self_le_mul_self (by omega : (0 : ℤ) ≤ N + 1) hu
        nlinarith
    show 2 * (d : ℤ) * tentT c N x = 0
    unfold tentT
    rw [max_eq_left (by linarith)]
    ring
  obtain ⟨F, r, top⟩ := maximal_under (P := Run a) Run.zero G box hb
    (fun f rf x => ⟨run_nonneg rf x, run_le hd hG cap rf x⟩)
  refine ⟨F, ⟨r, fun x => ?_⟩⟩
  by_contra! h
  have e := top _ (r.send x h) (le_add_single F x) x
  rw [Pi.add_apply, Pi.single_eq_same] at e
  omega

/-- Row 8: the auxiliary rule for an input of finite support and either sign. Counts are
nonnegative along a run; a finished run exists; a cell that has sent keeps at least `K` particles;
the cells that have sent are finitely many, at most the positive mass over `K`, and each lies
within distance their number of a cell where the input is positive; and for every `F` the
Laplacian of the full-cycle counts is the height minus the input plus an error of size at most
`2d`. -/
theorem row08_holds : Row08 := by
  intro d hd
  have hd0 : 0 < d := by omega
  exact ⟨fun a F r x => run_nonneg r x,
    fun a ha => ⟨done_exists hd0 ha, fun F r =>
      ⟨fun x hx => run_retained hd0 r x hx, run_finite r, run_card hd0 ha r,
        fun x hx => run_reach hd0 r x hx⟩⟩,
    fun a F x => ⟨lap_real hd0 a F x, errE_abs F x⟩⟩

end LaplacianGrowth.PeriodicBall
