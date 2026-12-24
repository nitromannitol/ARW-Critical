/-
From an admissible state some strategy survives with probability close to `1`.

Trials are run in breadth-first order on a coarse lattice of side `10 L`. The marks of the trials
are taken from independent rows, so that the outcomes dominate an independent percolation; the rows
are then read one mark at a time, which gives the marks of the exploration. The trial estimate is
used at `tau ^ k`, so that `L` tends to infinity, and thinning carries the result up to `rh + eps`.
-/
import HighDimSeeded.Proofs.AdaptiveRead
import HighDimSeeded.Proofs.ReleaseLaw
import HighDimSeeded.Proofs.Thin

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded

namespace FromFrontier

variable {d : ℕ}

/-! ## Steps of an exploration -/

lemma xstep_visited (s : XState d) (i : Option ℕ) (m : XMark d) (x : Site d)
    (hx : x ∈ xvisited s) : x ∈ xvisited (xstep s i m) := by
  rcases i with _ | i
  · exact hx
  by_cases hi : i < s.pending.length
  swap
  · simpa [xstep, hi] using hx
  simp only [xstep, dite_eq_left hi]
  by_cases hxy : x = s.pending[i]
  · left
    simp [hxy]
  rcases hx with hx | hx
  · left
    simpa [Function.update_of_ne hxy] using hx
  · right
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    refine List.mem_eraseIdx_iff_getElem.2 ⟨j, hj, ?_, rfl⟩
    rintro rfl
    exact hxy rfl

lemma xstep_bits (s : XState d) (i : Option ℕ) (m : XMark d) (x : Site d)
    (hx : s.bits x ≠ none) : (xstep s i m).bits x ≠ none := by
  rcases i with _ | i
  · exact hx
  by_cases hi : i < s.pending.length
  swap
  · simpa [xstep, hi] using hx
  simp only [xstep, dite_eq_left hi]
  by_cases hxy : x = s.pending[i]
  · simp [hxy]
  · simpa [Function.update_of_ne hxy] using hx

lemma xrun_visited (s : XState d) (σ : Strategy d) (ω : ℕ → XMark d) (N : ℕ) (x : Site d)
    (hx : x ∈ xvisited s) : x ∈ xvisited (xrun s σ ω N) := by
  induction N with
  | zero => exact hx
  | succ N ih => exact xstep_visited _ _ _ _ ih

lemma xrun_bits (s : XState d) (σ : Strategy d) (ω : ℕ → XMark d) (N : ℕ) (x : Site d)
    (hx : s.bits x ≠ none) : (xrun s σ ω N).bits x ≠ none := by
  induction N with
  | zero => exact hx
  | succ N ih => exact xstep_bits _ _ _ _ ih

/-! ## Functions of finitely many marks -/

lemma finite_read {β : Type*} (N : ℕ) (F : (ℕ → XMark d) → β)
    (h : ∀ ρ ρ' : ℕ → XMark d, (∀ i < N, ρ i = ρ' i) → F ρ = F ρ') :
    (Set.range F).Countable ∧ ∀ S : Set β, MeasurableSet (F ⁻¹' S) := by
  let G : (ℕ → XMark d) → (Fin N → XMark d) := fun ρ i => ρ i.val
  let E : (Fin N → XMark d) → (ℕ → XMark d) := fun v i =>
    if hi : i < N then v ⟨i, hi⟩ else default
  have hFG : F = (F ∘ E) ∘ G := by
    funext ρ
    refine h _ _ fun i hi => ?_
    simp [E, G, hi]
  have hG : Measurable G := by fun_prop
  constructor
  · rw [hFG]
    exact (Set.countable_range (F ∘ E)).mono (Set.range_comp_subset_range _ _)
  · intro S
    rw [hFG]
    exact hG (Set.to_countable ((F ∘ E) ⁻¹' S)).measurableSet

/-! ## The coarse lattice -/

/-- The centre of the coarse site `y`. -/
def centre (L : ℝ) (w₀ : ℝ × ℝ) (y : ℤ × ℤ) : ℝ × ℝ :=
  w₀ + (10 * L * (y.1 : ℝ), 10 * L * (y.2 : ℝ))

lemma nrm_sub_le (u v w : ℝ × ℝ) : nrm (u - w) ≤ nrm (u - v) + nrm (v - w) := by
  unfold nrm
  simp only [Prod.fst_sub, Prod.snd_sub]
  refine max_le ?_ ?_
  · exact (abs_sub_le u.1 v.1 w.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_sub_le u.2 v.2 w.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma nrm_sub_comm (u v : ℝ × ℝ) : nrm (u - v) = nrm (v - u) := by
  unfold nrm
  simp only [Prod.fst_sub, Prod.snd_sub, abs_sub_comm]

lemma dist1_comm (x y : Site d) : dist1 x y = dist1 y x := by
  unfold dist1
  refine Finset.sum_congr rfl fun i _ => ?_
  omega

lemma dist1_self (x : Site d) : dist1 x x = 0 := by
  simp [dist1]

lemma nrm_proj_le_dist1 (hd : 2 ≤ d) (x y : Site d) :
    nrm (proj2 x - proj2 y) ≤ (dist1 x y : ℝ) := by
  have key : ∀ i : Fin d, |(x i : ℝ) - (y i : ℝ)| ≤ (dist1 x y : ℝ) := by
    intro i
    have h1 : (x i - y i).natAbs ≤ dist1 x y :=
      Finset.single_le_sum (f := fun i => (x i - y i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : |(x i : ℝ) - (y i : ℝ)| = ((x i - y i).natAbs : ℝ) := by
      rw [Nat.cast_natAbs]
      push_cast
      rfl
    rw [h2]
    exact_mod_cast h1
  unfold nrm proj2
  rw [dite_eq_left hd, dite_eq_left hd]
  exact max_le (key _) (key _)

/-- Coarse sites whose centres are within `A L` differ by at most `A / 10` in each coordinate. -/
lemma coarse_near (L : ℝ) (hL : 0 < L) (w₀ : ℝ × ℝ) (y z : ℤ × ℤ) (n : ℕ)
    (h : nrm (centre L w₀ y - centre L w₀ z) < 10 * L * ((n : ℝ) + 1)) :
    |y.1 - z.1| ≤ n ∧ |y.2 - z.2| ≤ n := by
  have key : ∀ a b : ℤ, |10 * L * (a : ℝ) - 10 * L * (b : ℝ)| < 10 * L * ((n : ℝ) + 1) →
      |a - b| ≤ n := by
    intro a b hab
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 10 * L)] at hab
    have h1 := lt_of_mul_lt_mul_left hab (by positivity)
    have h2 : |a - b| < (n : ℤ) + 1 := by exact_mod_cast h1
    omega
  unfold nrm centre at h
  simp only [Prod.fst_sub, Prod.snd_sub, add_sub_add_left_eq_sub, max_lt_iff] at h
  exact ⟨key _ _ h.1, key _ _ h.2⟩

/-- Points near the centres of two different coarse sites are far apart. -/
lemma far_of_ne (hd : 2 ≤ d) (L : ℝ) (hL : 0 < L) (S : ℕ) (hS : (S : ℝ) ≤ L) (w₀ : ℝ × ℝ)
    (y z : ℤ × ℤ) (hyz : y ≠ z) (x x' : Site d) (hx : nrm (proj2 x - centre L w₀ y) ≤ L)
    (hx' : nrm (proj2 x' - centre L w₀ z) ≤ L) : S < dist1 x x' := by
  by_contra hc
  have h1 : (dist1 x x' : ℝ) ≤ L := le_trans (by exact_mod_cast not_lt.1 hc) hS
  have h2 := (nrm_proj_le_dist1 hd x x').trans h1
  have h3 := nrm_sub_le (centre L w₀ y) (proj2 x) (centre L w₀ z)
  have h4 := nrm_sub_le (proj2 x) (proj2 x') (centre L w₀ z)
  rw [nrm_sub_comm] at hx
  have h5 : nrm (centre L w₀ y - centre L w₀ z) < 10 * L * (((0 : ℕ) : ℝ) + 1) := by
    push_cast
    linarith
  have h6 := coarse_near L hL w₀ y z 0 h5
  simp only [Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] at h6
  exact hyz (Prod.ext h6.1 h6.2)

/-! ## Trials in breadth-first order -/

/-- The explored state, the cluster of successful trials, the starts reserved for each coarse
site. -/
structure Glob (d : ℕ) where
  x : XState d
  cl : Cl
  Rs : ℤ × ℤ → Finset (Site d)

/-- What stays fixed. -/
structure Par (d : ℕ) where
  k : ℕ
  h : ℕ
  L : ℝ
  b : ℕ
  w₀ : ℝ × ℝ
  s₀ : XState d
  dens : ℝ
  lam : ℝ
  η : ℝ

variable (P : Par d)

/-- The reserved sites seen by the trial at the head of the queue. -/
def reserved (g : Glob d) : Finset (Site d) := g.cl.queue.tail.toFinset.biUnion g.Rs

/-- The four neighbouring squares all get `b` admissible starts. -/
def Good (g : Glob d) (z : ℤ × ℤ) (x' : XState d) : Prop :=
  ∀ y ∈ nbr2 z, ∃ E : Finset (Site d), Starts P.h x' (reserved g) E ∧ P.b ≤ E.card ∧
    ∀ x ∈ E, nrm (proj2 x - centre P.L P.w₀ y) ≤ P.L

/-- What a trial has to do. -/
def TrialProp (g : Glob d) (z : ℤ × ℤ) (σN : Strategy d × ℕ) : Prop :=
  0 < σN.2 ∧
  (∀ ω, ∃ V : Finset (Site d), V.card ≤ (2 * d) ^ Bk P.k ∧
    (∀ y ∈ V, nrm (proj2 y - centre P.L P.w₀ z) ≤ 28 * P.L) ∧
    (∀ y ∈ V, ∀ u ∈ reserved g, Hh P.h < dist1 y u) ∧
    ∀ y, (xrun g.x σN.1 ω σN.2).bits y ≠ none → g.x.bits y ≠ none ∨ y ∈ V) ∧
  ENNReal.ofReal (1 - P.η)
    ≤ xLaw d P.lam P.dens {ω | Good P g z (xrun g.x σN.1 ω σN.2)}

open Classical in
noncomputable def trial (g : Glob d) : Strategy d × ℕ :=
  match g.cl.queue with
  | [] => (fun _ => none, 1)
  | z :: _ =>
    if h : ∃ σN, TrialProp P g z σN then h.choose else (fun _ => none, 1)

lemma trial_pos (g : Glob d) : 0 < (trial P g).2 := by
  unfold trial
  split
  · exact Nat.one_pos
  · split
    · rename_i h
      exact h.choose_spec.1
    · exact Nat.one_pos

/-- The state at the end of the trial. -/
noncomputable def after (g : Glob d) (ρ : ℕ → XMark d) : XState d :=
  xrun g.x (trial P g).1 ρ (trial P g).2

open Classical in
/-- The outcome of the trial. -/
noncomputable def out (g : Glob d) (ρ : ℕ → XMark d) : Bool :=
  match g.cl.queue with
  | [] => true
  | z :: _ => decide (Good P g z (after P g ρ))

open Classical in
/-- Starts chosen for the coarse site `y`. -/
noncomputable def pick (g : Glob d) (x' : XState d) (y : ℤ × ℤ) : Finset (Site d) :=
  if h : ∃ E : Finset (Site d), Starts P.h x' (reserved g) E ∧ E.card = P.b ∧
      ∀ x ∈ E, nrm (proj2 x - centre P.L P.w₀ y) ≤ P.L
  then h.choose else ∅

open Classical in
noncomputable def stepG (g : Glob d) (ρ : ℕ → XMark d) : Glob d :=
  match g.cl.queue with
  | [] => g
  | z :: _ =>
    ⟨after P g ρ, clStep g.cl (out P g ρ), fun y =>
      if out P g ρ = true ∧ y ∈ nbr2 z ∧ y ∉ g.cl.seen then pick P g (after P g ρ) y
      else g.Rs y⟩

lemma stepG_cl (g : Glob d) (ρ : ℕ → XMark d) :
    (stepG P g ρ).cl = clStep g.cl (out P g ρ) := by
  unfold stepG
  split
  · rename_i h
    simp [clStep, h]
  · rfl

lemma after_congr (g : Glob d) (ρ ρ' : ℕ → XMark d) (h : ∀ i < (trial P g).2, ρ i = ρ' i) :
    after P g ρ = after P g ρ' :=
  Thin.xrun_congr g.x (trial P g).1 _ h

lemma out_congr (g : Glob d) (ρ ρ' : ℕ → XMark d) (h : ∀ i < (trial P g).2, ρ i = ρ' i) :
    out P g ρ = out P g ρ' := by
  unfold out
  rw [after_congr P g ρ ρ' h]

lemma stepG_congr (g : Glob d) (ρ ρ' : ℕ → XMark d) (h : ∀ i < (trial P g).2, ρ i = ρ' i) :
    stepG P g ρ = stepG P g ρ' := by
  unfold stepG
  rw [after_congr P g ρ ρ' h, out_congr P g ρ ρ' h]

/-! ## The invariant -/

structure Inv (g : Glob d) : Prop where
  seen_nodup : g.cl.seen.Nodup
  queue_nodup : g.cl.queue.Nodup
  sub : ∀ y ∈ g.cl.queue, y ∈ g.cl.seen
  count : g.cl.openCount + g.cl.queue.length ≤ g.cl.seen.length
  starts : ∀ y ∈ g.cl.seen, (g.Rs y).card = P.b ∧
    (∀ x ∈ g.Rs y, nrm (proj2 x - centre P.L P.w₀ y) ≤ P.L) ∧
    (∀ x ∈ g.Rs y, x ∈ xvisited g.x) ∧
    ∀ x ∈ g.Rs y, ∀ x' ∈ g.Rs y, x ≠ x' → Sh P.h < dist1 x x'
  ready : ∀ y ∈ g.cl.queue, ∀ x ∈ g.Rs y, x ∈ g.x.pending ∧ g.x.bits x = none ∧
    {u | g.x.bits u ≠ none ∧ dist1 x u ≤ Hh P.h}.encard ≤ (Qh P.h : ℕ∞)
  used : ∃ W : ℤ × ℤ → Finset (Site d),
    (∀ u, g.x.bits u ≠ none →
      P.s₀.bits u ≠ none ∨ ∃ z ∈ g.cl.seen, z ∉ g.cl.queue ∧ u ∈ W z) ∧
    ∀ z, (W z).card ≤ (2 * d) ^ Bk P.k ∧
      ∀ u ∈ W z, nrm (proj2 u - centre P.L P.w₀ z) ≤ 28 * P.L

/-- The conditions on the constants, true for large `d`. -/
structure Big : Prop where
  dim : 8 ≤ d
  b_pos : 0 < P.b
  b_le : P.b ≤ (2 * d) ^ Bk P.k
  L_pos : 0 < P.L
  S_le : (Sh P.h : ℝ) ≤ P.L
  eta_nonneg : 0 ≤ P.η
  fin₀ : {x | P.s₀.bits x ≠ none}.Finite
  card₀ : {x | P.s₀.bits x ≠ none}.ncard < (2 * d) ^ Bk P.k

/-- The hypotheses of the trial estimate. -/
def TrialHyp : Prop :=
  ∀ (w : ℝ × ℝ) (s : XState d) (U : Set (Site d)) (E : Finset (Site d)),
    Starts P.h s U E → P.b ≤ E.card → (∀ x ∈ E, nrm (proj2 x - w) ≤ P.L) →
    {y | (s.bits y ≠ none ∨ y ∈ U) ∧ nrm (proj2 y - w) ≤ 28 * P.L + 2 * Sh P.h}.Finite →
    {y | (s.bits y ≠ none ∨ y ∈ U) ∧ nrm (proj2 y - w) ≤ 28 * P.L + 2 * Sh P.h}.ncard
        ≤ (2 * d) ^ (Bk P.k + 2) →
    ∃ (σ : Strategy d) (N : ℕ),
      (∀ ω, ∃ V : Finset (Site d), V.card ≤ (2 * d) ^ Bk P.k ∧
        (∀ y ∈ V, nrm (proj2 y - w) ≤ 28 * P.L) ∧
        (∀ y ∈ V, ∀ u ∈ U, Hh P.h < dist1 y u) ∧
        ∀ y, (xrun s σ ω N).bits y ≠ none → s.bits y ≠ none ∨ y ∈ V) ∧
      1 - P.η ≤ (xLaw d P.lam P.dens).real {ω |
        ∀ w' ∈ ({w + (10 * P.L, 0), w - (10 * P.L, 0), w + (0, 10 * P.L), w - (0, 10 * P.L)} :
            Set (ℝ × ℝ)),
          ∃ E' : Finset (Site d), Starts P.h (xrun s σ ω N) U E' ∧ P.b ≤ E'.card ∧
            ∀ x ∈ E', nrm (proj2 x - w') ≤ P.L}

lemma centre_nbr (L : ℝ) (w₀ : ℝ × ℝ) (z y : ℤ × ℤ) (hy : y ∈ nbr2 z) :
    centre L w₀ y ∈ ({centre L w₀ z + (10 * L, 0), centre L w₀ z - (10 * L, 0),
      centre L w₀ z + (0, 10 * L), centre L w₀ z - (0, 10 * L)} : Set (ℝ × ℝ)) := by
  simp only [nbr2, List.mem_cons, List.not_mem_nil, or_false] at hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hy with rfl | rfl | rfl | rfl
  · left
    refine Prod.ext ?_ ?_ <;> simp [centre]
    ring
  · right; left
    refine Prod.ext ?_ ?_ <;> simp [centre]
    ring
  · right; right; left
    refine Prod.ext ?_ ?_ <;> simp [centre]
    ring
  · right; right; right
    refine Prod.ext ?_ ?_ <;> simp [centre]
    ring

/-- The sites used or reserved near a coarse site are few. -/
lemma local_count (hB : Big P) {g : Glob d} (hg : Inv P g) (z : ℤ × ℤ) (q : List (ℤ × ℤ))
    (hq : g.cl.queue = z :: q) :
    let T := {y | (g.x.bits y ≠ none ∨ y ∈ (reserved g : Set (Site d))) ∧
      nrm (proj2 y - centre P.L P.w₀ z) ≤ 28 * P.L + 2 * Sh P.h}
    T.Finite ∧ T.ncard ≤ (2 * d) ^ (Bk P.k + 2) := by
  intro T
  obtain ⟨W, hW, hWc⟩ := hg.used
  have hL := hB.L_pos
  have hS := hB.S_le
  set box : Finset (ℤ × ℤ) :=
    Finset.Icc (z.1 - 5) (z.1 + 5) ×ˢ Finset.Icc (z.2 - 5) (z.2 + 5) with hbox
  have hboxc : box.card = 121 := by
    rw [hbox, Finset.card_product, Int.card_Icc, Int.card_Icc]
    have e1 : (z.1 + 5 + 1 - (z.1 - 5)).toNat = 11 := by omega
    have e2 : (z.2 + 5 + 1 - (z.2 - 5)).toNat = 11 := by omega
    rw [e1, e2]
  have hmem : ∀ y : ℤ × ℤ, |y.1 - z.1| ≤ 5 → |y.2 - z.2| ≤ 5 → y ∈ box := by
    intro y h1 h2
    rw [abs_le] at h1 h2
    simp only [hbox, Finset.mem_product, Finset.mem_Icc]
    omega
  -- a point near the centre of `y` and near the centre of `z`
  have hnear : ∀ (y : ℤ × ℤ) (u : Site d) (r : ℝ), r ≤ 28 * P.L →
      nrm (proj2 u - centre P.L P.w₀ y) ≤ r →
      nrm (proj2 u - centre P.L P.w₀ z) ≤ 28 * P.L + 2 * Sh P.h → y ∈ box := by
    intro y u r hr h1 h2
    have h3 := nrm_sub_le (centre P.L P.w₀ y) (proj2 u) (centre P.L P.w₀ z)
    rw [nrm_sub_comm] at h1
    have h4 : nrm (centre P.L P.w₀ y - centre P.L P.w₀ z)
        < 10 * P.L * (((5 : ℕ) : ℝ) + 1) := by
      push_cast
      linarith
    have h5 := coarse_near P.L hL P.w₀ y z 5 h4
    exact hmem y h5.1 h5.2
  have hres : ∀ y ∈ q, y ∈ g.cl.seen := fun y hy =>
    hg.sub y (by rw [hq]; exact List.mem_cons_of_mem _ hy)
  set F₀ := hB.fin₀.toFinset with hF₀
  set F : Finset (Site d) := F₀ ∪ box.biUnion W
    ∪ box.biUnion (fun y => if y ∈ g.cl.seen then g.Rs y else ∅) with hF
  have hTF : T ⊆ (F : Set (Site d)) := by
    rintro u ⟨hu | hu, hn⟩
    · rcases hW u hu with h | ⟨y, -, -, hy⟩
      · rw [hF]
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
        exact Or.inl (Or.inl (by simpa [hF₀] using h))
      · have hyb := hnear y u _ le_rfl ((hWc y).2 u hy) hn
        rw [hF]
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
        exact Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨y, hyb, hy⟩))
    · simp only [reserved, hq, List.tail_cons, Finset.coe_biUnion, List.coe_toFinset,
        Set.mem_iUnion, Finset.mem_coe] at hu
      obtain ⟨y, hy, huy⟩ := hu
      have hys := hres y hy
      have h1 := (hg.starts y hys).2.1 u huy
      have hyb := hnear y u P.L (by linarith) h1 hn
      rw [hF]
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      refine Or.inr (Finset.mem_biUnion.2 ⟨y, hyb, ?_⟩)
      simp [hys, huy]
  refine ⟨F.finite_toSet.subset hTF, ?_⟩
  have h1 : T.ncard ≤ F.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hTF F.finite_toSet
  set M := (2 * d) ^ Bk P.k with hM
  have h0 : F₀.card ≤ M := by
    have := hB.card₀
    rw [Set.ncard_eq_toFinset_card _ hB.fin₀] at this
    exact this.le
  have h2 : (box.biUnion W).card ≤ 121 * M := by
    rw [← hboxc]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun y _ => (hWc y).1
  have h3 : (box.biUnion (fun y => if y ∈ g.cl.seen then g.Rs y else ∅)).card ≤ 121 * M := by
    rw [← hboxc]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun y _ => ?_
    split
    · rename_i hy
      rw [(hg.starts y hy).1]
      exact hB.b_le
    · simp
  have h4 : F.card ≤ 243 * M := by
    have h5 := Finset.card_union_le (F₀ ∪ box.biUnion W)
      (box.biUnion (fun y => if y ∈ g.cl.seen then g.Rs y else ∅))
    have h6 := Finset.card_union_le F₀ (box.biUnion W)
    rw [← hF] at h5
    omega
  refine h1.trans (h4.trans ?_)
  have h16 : 16 ≤ 2 * d := by have := hB.dim; omega
  calc 243 * M ≤ (2 * d) ^ 2 * M :=
        Nat.mul_le_mul_right _ ((by norm_num : 243 ≤ 16 ^ 2).trans (Nat.pow_le_pow_left h16 2))
    _ = (2 * d) ^ (Bk P.k + 2) := by rw [hM, pow_add, mul_comm]

/-- At a reachable state the trial estimate applies. -/
lemma trial_spec (hB : Big P) (hT : TrialHyp P) {g : Glob d} (hg : Inv P g) (z : ℤ × ℤ)
    (q : List (ℤ × ℤ)) (hq : g.cl.queue = z :: q) : TrialProp P g z (trial P g) := by
  have hex : ∃ σN, TrialProp P g z σN := by
    have hz : z ∈ g.cl.queue := by rw [hq]; exact List.mem_cons_self
    have hzs := hg.sub z hz
    obtain ⟨hcard, hnrm, -, hsep⟩ := hg.starts z hzs
    have hd2 : 2 ≤ d := by have := hB.dim; omega
    have hstarts : Starts P.h g.x (reserved g) (g.Rs z) := by
      refine ⟨fun x hx => ⟨(hg.ready z hz x hx).1, (hg.ready z hz x hx).2.1⟩, hsep, ?_,
        fun x hx => (hg.ready z hz x hx).2.2⟩
      intro x hx u hu
      simp only [reserved, hq, List.tail_cons, Finset.coe_biUnion, List.coe_toFinset,
        Set.mem_iUnion, Finset.mem_coe] at hu
      obtain ⟨y, hy, huy⟩ := hu
      have hzy : z ≠ y := by
        rintro rfl
        have := hg.queue_nodup
        rw [hq, List.nodup_cons] at this
        exact this.1 hy
      have hys := hg.sub y (by rw [hq]; exact List.mem_cons_of_mem _ hy)
      exact far_of_ne hd2 P.L hB.L_pos _ hB.S_le P.w₀ z y hzy x u (hnrm x hx)
        ((hg.starts y hys).2.1 u huy)
    have hc := local_count P hB hg z q hq
    obtain ⟨σ, N, hV, hP⟩ := hT (centre P.L P.w₀ z) g.x (reserved g) (g.Rs z) hstarts
      hcard.ge hnrm hc.1 hc.2
    have hgood : ENNReal.ofReal (1 - P.η)
        ≤ xLaw d P.lam P.dens {ω | Good P g z (xrun g.x σ ω N)} := by
      have : IsProbabilityMeasure (xLaw d P.lam P.dens) := by
        show IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => Thin.xm d P.lam P.dens)
        infer_instance
      refine ENNReal.ofReal_le_of_le_toReal (hP.trans ?_)
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω y hy => ?_)
      exact hω _ (centre_nbr P.L P.w₀ z y hy)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · -- a trial without steps is replaced by one idle step
      refine ⟨(fun _ => none, 1), Nat.one_pos, fun _ => ⟨∅, by simp, by simp, by simp,
        fun y hy => Or.inl hy⟩, ?_⟩
      exact hgood
    · exact ⟨(σ, N), hN, hV, hgood⟩
  unfold trial
  rw [hq]
  simp only [dite_eq_left hex]
  exact hex.choose_spec

lemma inv_step (hB : Big P) (hT : TrialHyp P) {g : Glob d} (hg : Inv P g) (ρ : ℕ → XMark d) :
    Inv P (stepG P g ρ) := by
  classical
  rcases hq : g.cl.queue with _ | ⟨z, q⟩
  · have : stepG P g ρ = g := by
      unfold stepG
      rw [hq]
    rw [this]
    exact hg
  have hspec := trial_spec P hB hT hg z q hq
  obtain ⟨-, hVall, -⟩ := hspec
  obtain ⟨V, hVc, hVn, hVfar, hVbits⟩ := hVall ρ
  set x' := after P g ρ with hx'
  change ∀ y, x'.bits y ≠ none → g.x.bits y ≠ none ∨ y ∈ V at hVbits
  have hvis : ∀ x, x ∈ xvisited g.x → x ∈ xvisited x' := fun x hx =>
    xrun_visited _ _ _ _ _ hx
  have hzq : z ∉ q ∧ q.Nodup := by
    have := hg.queue_nodup
    rwa [hq, List.nodup_cons] at this
  have hzs : z ∈ g.cl.seen := hg.sub z (by rw [hq]; exact List.mem_cons_self)
  have hqs : ∀ y ∈ q, y ∈ g.cl.seen := fun y hy =>
    hg.sub y (by rw [hq]; exact List.mem_cons_of_mem _ hy)
  have hcount := hg.count
  rw [hq, List.length_cons] at hcount
  -- the starts still waiting are not touched by this trial
  have hready : ∀ y ∈ q, ∀ x ∈ g.Rs y, x ∈ x'.pending ∧ x'.bits x = none ∧
      {u | x'.bits u ≠ none ∧ dist1 x u ≤ Hh P.h}.encard ≤ (Qh P.h : ℕ∞) := by
    intro y hy x hx
    obtain ⟨hp, hb, hc⟩ := hg.ready y (by rw [hq]; exact List.mem_cons_of_mem _ hy) x hx
    have hxU : x ∈ reserved g := by
      simp only [reserved, hq, List.tail_cons, Finset.mem_biUnion, List.mem_toFinset]
      exact ⟨y, hy, hx⟩
    have hb' : x'.bits x = none := by
      by_contra hne
      rcases hVbits x hne with h | h
      · exact h hb
      · have := hVfar x h x hxU
        rw [dist1_self] at this
        omega
    refine ⟨?_, hb', le_trans (Set.encard_le_encard ?_) hc⟩
    · rcases hvis x (Or.inr hp) with h | h
      · exact absurd hb' h
      · exact h
    · rintro u ⟨hu, hdist⟩
      refine ⟨?_, hdist⟩
      rcases hVbits u hu with h | h
      · exact h
      · have := hVfar u h x hxU
        rw [dist1_comm] at this
        omega
  obtain ⟨W, hW, hWc⟩ := hg.used
  have hW' : ∀ z', (Function.update W z V z').card ≤ (2 * d) ^ Bk P.k ∧
      ∀ u ∈ Function.update W z V z',
        nrm (proj2 u - centre P.L P.w₀ z') ≤ 28 * P.L := by
    intro z'
    rcases eq_or_ne z' z with rfl | h
    · rw [Function.update_self]
      exact ⟨hVc, hVn⟩
    · rw [Function.update_of_ne h]
      exact hWc z'
  have hused : ∀ (seen' queue' : List (ℤ × ℤ)), (∀ y ∈ g.cl.seen, y ∈ seen') →
      (∀ y ∈ queue', y ∈ g.cl.seen → y ∈ q) →
      ∀ u, x'.bits u ≠ none →
        P.s₀.bits u ≠ none ∨ ∃ z' ∈ seen', z' ∉ queue' ∧ u ∈ Function.update W z V z' := by
    intro seen' queue' hs hqu u hu
    rcases hVbits u hu with h | h
    · rcases hW u h with h | ⟨z', hz's, hz'q, hu'⟩
      · exact Or.inl h
      rw [hq, List.mem_cons, not_or] at hz'q
      refine Or.inr ⟨z', hs z' hz's, fun hc => hz'q.2 (hqu z' hc hz's), ?_⟩
      rwa [Function.update_of_ne hz'q.1]
    · refine Or.inr ⟨z, hs z hzs, fun hc => hzq.1 (hqu z hc hzs), ?_⟩
      rwa [Function.update_self]
  cases ho : out P g ρ
  · have hstep : stepG P g ρ = ⟨x', ⟨g.cl.seen, q, g.cl.openCount⟩, g.Rs⟩ := by
      unfold stepG
      rw [hq]
      simp only [ho, ← hx', Bool.false_eq_true, false_and, ite_eq_right, not_false_eq_true,
        clStep, hq]
    rw [hstep]
    refine ⟨hg.seen_nodup, hzq.2, hqs, by dsimp only; omega, ?_, hready,
      Function.update W z V, hused _ _ (fun y hy => hy) (fun y hy _ => hy), hW'⟩
    intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := hg.starts y hy
    exact ⟨h1, h2, fun x hx => hvis x (h3 x hx), h4⟩
  · set new := (nbr2 z).filter fun y => y ∉ g.cl.seen with hnew
    have hmemnew : ∀ y, y ∈ new ↔ y ∈ nbr2 z ∧ y ∉ g.cl.seen := by
      intro y
      simp [hnew]
    set R' : ℤ × ℤ → Finset (Site d) := fun y =>
      if y ∈ nbr2 z ∧ y ∉ g.cl.seen then pick P g x' y else g.Rs y with hR'
    have hstep : stepG P g ρ
        = ⟨x', ⟨g.cl.seen ++ new, q ++ new, g.cl.openCount + 1⟩, R'⟩ := by
      unfold stepG
      rw [hq]
      simp only [ho, ← hx', true_and, clStep, hq, ite_true, ← hnew, hR']
    have hgood : Good P g z x' := by
      unfold out at ho
      rw [hq] at ho
      exact of_decide_eq_true ho
    have hpick : ∀ y ∈ new, Starts P.h x' (reserved g) (R' y) ∧ (R' y).card = P.b ∧
        ∀ x ∈ R' y, nrm (proj2 x - centre P.L P.w₀ y) ≤ P.L := by
      intro y hy
      rw [hmemnew] at hy
      have hex : ∃ E : Finset (Site d), Starts P.h x' (reserved g) E ∧ E.card = P.b ∧
          ∀ x ∈ E, nrm (proj2 x - centre P.L P.w₀ y) ≤ P.L := by
        obtain ⟨E, hE, hbE, hnE⟩ := hgood y hy.1
        obtain ⟨E', hsub, hc⟩ := Finset.exists_subset_card_eq hbE
        exact ⟨E', ⟨fun x hx => hE.1 x (hsub hx), fun x hx x' hx' => hE.2.1 x (hsub hx) x'
          (hsub hx'), fun x hx => hE.2.2.1 x (hsub hx), fun x hx => hE.2.2.2 x (hsub hx)⟩, hc,
          fun x hx => hnE x (hsub hx)⟩
      have : R' y = hex.choose := by
        simp only [hR', ite_eq_left hy, pick, dite_eq_left hex]
      rw [this]
      exact hex.choose_spec
    have hold : ∀ y ∈ g.cl.seen, R' y = g.Rs y := fun y hy => by
      simp [hR', hy]
    have hnewnd : new.Nodup := by
      refine List.Nodup.filter _ ?_
      simp [nbr2, Prod.ext_iff]
      omega
    have hsn : (g.cl.seen ++ new).Nodup :=
      List.nodup_append.2 ⟨hg.seen_nodup, hnewnd, fun a ha b hb hab =>
        ((hmemnew b).1 hb).2 (hab ▸ ha)⟩
    have hqn : (q ++ new).Nodup :=
      List.nodup_append.2 ⟨hzq.2, hnewnd, fun a ha b hb hab =>
        ((hmemnew b).1 hb).2 (hab ▸ hqs a ha)⟩
    rw [hstep]
    refine ⟨hsn, hqn, ?_, ?_, ?_, ?_, Function.update W z V,
      hused _ _ (fun y hy => List.mem_append_left _ hy) ?_, hW'⟩
    · intro y hy
      rcases List.mem_append.1 hy with h | h
      · exact List.mem_append_left _ (hqs y h)
      · exact List.mem_append_right _ h
    · dsimp only
      rw [List.length_append, List.length_append]
      omega
    · intro y hy
      dsimp only at hy ⊢
      rcases List.mem_append.1 hy with h | h
      · rw [hold y h]
        obtain ⟨h1, h2, h3, h4⟩ := hg.starts y h
        exact ⟨h1, h2, fun x hx => hvis x (h3 x hx), h4⟩
      · obtain ⟨h1, h2, h3⟩ := hpick y h
        exact ⟨h2, h3, fun x hx => Or.inr (h1.1 x hx).1, h1.2.1⟩
    · intro y hy x hx
      dsimp only at hy hx ⊢
      rcases List.mem_append.1 hy with h | h
      · rw [hold y (hqs y h)] at hx
        exact hready y h x hx
      · have h1 := (hpick y h).1
        exact ⟨(h1.1 x hx).1, (h1.1 x hx).2, h1.2.2.2 x hx⟩
    · intro y hy hys
      rcases List.mem_append.1 hy with h | h
      · exact h
      · exact absurd hys ((hmemnew y).1 h).2

/-! ## The rows of marks -/

/-- The state after `t` trials, the trial `u` reading the row `ρ u`. -/
noncomputable def G (g₀ : Glob d) (ρ : ℕ → ℕ → XMark d) : ℕ → Glob d
  | 0 => g₀
  | t + 1 => stepG P (G g₀ ρ t) (ρ t)

/-- The outcomes of the trials. -/
noncomputable def bit (g₀ : Glob d) (ρ : ℕ → ℕ → XMark d) (t : ℕ) : Bool :=
  out P (G P g₀ ρ t) (ρ t)

variable (g₀ : Glob d)

lemma G_congr (ρ ρ' : ℕ → ℕ → XMark d) (t : ℕ) (h : ∀ u < t, ρ u = ρ' u) :
    G P g₀ ρ t = G P g₀ ρ' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [G, G, ih fun u hu => h u (hu.trans (Nat.lt_succ_self t)), h t (Nat.lt_succ_self t)]

lemma G_meas (t : ℕ) : (Set.range fun ρ => G P g₀ ρ t).Countable ∧
    ∀ g, MeasurableSet {ρ : ℕ → ℕ → XMark d | G P g₀ ρ t = g} := by
  induction t with
  | zero =>
    refine ⟨(Set.countable_singleton g₀).mono ?_, fun g => MeasurableSet.const (g₀ = g)⟩
    rintro _ ⟨ρ, rfl⟩
    rfl
  | succ t ih =>
    have hstep : ∀ g : Glob d, (Set.range (stepG P g)).Countable
        ∧ ∀ S : Set (Glob d), MeasurableSet (stepG P g ⁻¹' S) := fun g =>
      finite_read (trial P g).2 (stepG P g) (stepG_congr P g)
    constructor
    · refine (ih.1.biUnion fun g _ => (hstep g).1).mono ?_
      rintro _ ⟨ρ, rfl⟩
      exact Set.mem_biUnion (x := G P g₀ ρ t) ⟨ρ, rfl⟩ ⟨ρ t, rfl⟩
    · intro g'
      have : {ρ : ℕ → ℕ → XMark d | G P g₀ ρ (t + 1) = g'}
          = ⋃ g ∈ Set.range fun ρ => G P g₀ ρ t,
            {ρ | G P g₀ ρ t = g} ∩ (fun ρ => ρ t) ⁻¹' (stepG P g ⁻¹' {g'}) := by
        ext ρ
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff, exists_prop]
        constructor
        · intro h
          exact ⟨G P g₀ ρ t, ⟨ρ, rfl⟩, rfl, h⟩
        · rintro ⟨g, -, h1, h2⟩
          rw [G, h1]
          exact h2
      rw [this]
      exact MeasurableSet.biUnion ih.1 fun g _ =>
        (ih.2 g).inter (measurable_pi_apply t ((hstep g).2 _))

lemma bit_meas (t : ℕ) : Measurable fun ρ => bit P g₀ ρ t := by
  refine measurable_to_countable' fun o => ?_
  have : (fun ρ => bit P g₀ ρ t) ⁻¹' {o}
      = ⋃ g ∈ Set.range fun ρ => G P g₀ ρ t,
        {ρ | G P g₀ ρ t = g} ∩ (fun ρ => ρ t) ⁻¹' ((fun r => out P g r) ⁻¹' {o}) := by
    ext ρ
    simp only [bit, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      exact ⟨G P g₀ ρ t, ⟨ρ, rfl⟩, rfl, h⟩
    · rintro ⟨g, -, h1, h2⟩
      rw [h1]
      exact h2
  rw [this]
  exact MeasurableSet.biUnion (G_meas P g₀ t).1 fun g _ => ((G_meas P g₀ t).2 g).inter
    (measurable_pi_apply t ((finite_read (trial P g).2 _ (out_congr P g)).2 _))

lemma inv_G (hB : Big P) (hT : TrialHyp P) (h₀ : Inv P g₀) (ρ : ℕ → ℕ → XMark d) (t : ℕ) :
    Inv P (G P g₀ ρ t) := by
  induction t with
  | zero => exact h₀
  | succ t ih => exact inv_step P hB hT ih (ρ t)

lemma clRun_bit (h₀ : g₀.cl = ⟨[0], [0], 0⟩) (ρ : ℕ → ℕ → XMark d) (n : ℕ) :
    clRun (bit P g₀ ρ) n = (G P g₀ ρ n).cl := by
  induction n with
  | zero => exact h₀.symm
  | succ n ih =>
    have : clRun (bit P g₀ ρ) (n + 1) = clStep (clRun (bit P g₀ ρ) n) (bit P g₀ ρ n) := by
      simp [clRun, List.range_succ, List.foldl_append]
    rw [this, ih, G, stepG_cl]
    rfl

/-- The law of the rows. -/
noncomputable def rows (P : Par d) : Measure (ℕ → ℕ → XMark d) :=
  Measure.infinitePi fun _ : ℕ => xLaw d P.lam P.dens

instance : IsProbabilityMeasure (xLaw d P.lam P.dens) := by
  show IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => Thin.xm d P.lam P.dens)
  infer_instance

instance : IsProbabilityMeasure (rows P) := by
  unfold rows
  infer_instance

/-- Whatever happened before, a trial succeeds with probability at least `1 - η`. -/
lemma conditional (hB : Big P) (hT : TrialHyp P) (h₀ : Inv P g₀) (n : ℕ) (past : Fin n → Bool) :
    ENNReal.ofReal (1 - P.η) * rows P {ρ | ∀ i : Fin n, bit P g₀ ρ i = past i}
      ≤ rows P {ρ | (∀ i : Fin n, bit P g₀ ρ i = past i) ∧ bit P g₀ ρ n = true} := by
  classical
  set E := {ρ : ℕ → ℕ → XMark d | ∀ i : Fin n, bit P g₀ ρ i = past i} with hE
  set F := {ρ : ℕ → ℕ → XMark d |
    (∀ i : Fin n, bit P g₀ ρ i = past i) ∧ bit P g₀ ρ n = true} with hF
  have hEm : MeasurableSet E := by
    rw [hE]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      bit_meas P g₀ i (measurableSet_singleton (past i))
  have hFm : MeasurableSet F := hEm.inter (bit_meas P g₀ n (measurableSet_singleton true))
  have hup := ReleaseLaw.measurePreserving_update_infinitePi
    (fun _ : ℕ => xLaw d P.lam P.dens) n
  have hG : ∀ (ρ : ℕ → ℕ → XMark d) (r : ℕ → XMark d) (t : ℕ), t ≤ n →
      G P g₀ (Function.update ρ n r) t = G P g₀ ρ t := fun ρ r t ht =>
    G_congr P g₀ _ _ t fun u hu => Function.update_of_ne (by omega) _ _
  have hbit : ∀ (ρ : ℕ → ℕ → XMark d) (r : ℕ → XMark d) (i : Fin n),
      bit P g₀ (Function.update ρ n r) i = bit P g₀ ρ i := fun ρ r i => by
    rw [bit, bit, hG ρ r i i.isLt.le, Function.update_of_ne (Nat.ne_of_lt i.isLt)]
  have hbn : ∀ (ρ : ℕ → ℕ → XMark d) (r : ℕ → XMark d),
      bit P g₀ (Function.update ρ n r) n = out P (G P g₀ ρ n) r := fun ρ r => by
    rw [bit, hG ρ r n le_rfl, Function.update_self]
  unfold rows
  rw [← hup.measure_preimage hFm.nullMeasurableSet,
    Measure.prod_apply (hFm.preimage hup.measurable), ← lintegral_indicator_const hEm]
  refine lintegral_mono fun ρ => ?_
  by_cases hρ : ρ ∈ E
  swap
  · simp [Set.indicator_of_notMem hρ]
  rw [Set.indicator_of_mem hρ]
  have hsec : Prod.mk ρ ⁻¹' ((fun q : (ℕ → ℕ → XMark d) × (ℕ → XMark d) =>
      Function.update q.1 n q.2) ⁻¹' F) = {r | out P (G P g₀ ρ n) r = true} := by
    ext r
    simp only [hF, Set.mem_preimage, Set.mem_ofPred_eq, hbit, hbn]
    exact and_iff_right hρ
  rw [hsec]
  have hg := inv_G P g₀ hB hT h₀ ρ n
  rcases hq : (G P g₀ ρ n).cl.queue with _ | ⟨z, q⟩
  · have : {r : ℕ → XMark d | out P (G P g₀ ρ n) r = true} = Set.univ := by
      refine Set.eq_univ_of_forall fun r => ?_
      show out P (G P g₀ ρ n) r = true
      unfold out
      rw [hq]
    rw [this, measure_univ]
    refine ENNReal.ofReal_le_one.2 ?_
    have := hB.eta_nonneg
    linarith
  · have : {r : ℕ → XMark d | out P (G P g₀ ρ n) r = true}
        = {r | Good P (G P g₀ ρ n) z (xrun (G P g₀ ρ n).x (trial P (G P g₀ ρ n)).1 r
            (trial P (G P g₀ ρ n)).2)} := by
      ext r
      show out P (G P g₀ ρ n) r = true ↔ _
      unfold out
      rw [hq]
      exact decide_eq_true_iff
    rw [this]
    exact (trial_spec P hB hT hg z q hq).2.2

/-! ## One mark at a time -/

/-- The state between two trials, the number of trials made and the marks of the current one. -/
structure Pos (d : ℕ) where
  g : Glob d
  t : ℕ
  loc : List (XMark d)

noncomputable def pstep (p : Pos d) (m : XMark d) : Pos d :=
  if p.loc.length + 1 < (trial P p.g).2 then ⟨p.g, p.t, p.loc ++ [m]⟩
  else ⟨stepG P p.g (fun j => (p.loc ++ [m]).getD j default), p.t + 1, []⟩

noncomputable def pos (l : List (XMark d)) : Pos d := l.foldl (pstep P) ⟨g₀, 0, []⟩

/-- The strategy which runs the trials one after the other. -/
noncomputable def glob : Strategy d := fun l =>
  (trial P (pos P g₀ l).g).1 (pos P g₀ l).loc

/-- The row and the place in the row of the next mark. -/
noncomputable def idx (n : ℕ) (v : Fin n → XMark d) : ℕ × ℕ :=
  ((pos P g₀ (List.ofFn v)).t, (pos P g₀ (List.ofFn v)).loc.length)

lemma pos_snoc (l : List (XMark d)) (m : XMark d) :
    pos P g₀ (l ++ [m]) = pstep P (pos P g₀ l) m := by
  simp [pos, List.foldl_append]

lemma ofFn_range (ω : ℕ → XMark d) (n : ℕ) :
    List.ofFn (fun i : Fin n => ω i.val) = (List.range n).map ω := by
  refine List.ext_getElem (by simp) fun i _ _ => by simp

/-- The place of the next mark moves strictly forward. -/
lemma idx_lt (ω : ℕ → XMark d) (m n : ℕ) (hmn : m < n) :
    (pos P g₀ ((List.range m).map ω)).t < (pos P g₀ ((List.range n).map ω)).t ∨
      ((pos P g₀ ((List.range m).map ω)).t = (pos P g₀ ((List.range n).map ω)).t ∧
        (pos P g₀ ((List.range m).map ω)).loc.length
          < (pos P g₀ ((List.range n).map ω)).loc.length) := by
  have step : ∀ p : Pos d, ∀ a, p.t < (pstep P p a).t ∨
      (p.t = (pstep P p a).t ∧ p.loc.length < (pstep P p a).loc.length) := by
    intro p a
    unfold pstep
    split
    · exact Or.inr ⟨rfl, by simp⟩
    · exact Or.inl (Nat.lt_succ_self _)
  induction n with
  | zero => omega
  | succ n ih =>
    have hs : pos P g₀ ((List.range (n + 1)).map ω)
        = pstep P (pos P g₀ ((List.range n).map ω)) (ω n) := by
      rw [List.range_succ, List.map_append]
      exact pos_snoc P g₀ _ _
    rw [hs]
    have h := step (pos P g₀ ((List.range n).map ω)) (ω n)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hmn with h' | rfl
    · have := ih h'
      omega
    · exact h

lemma idx_injective (ω : ℕ → XMark d) :
    Function.Injective fun n => idx P g₀ n fun i => ω i.val := by
  intro m n h
  simp only [idx, ofFn_range, Prod.mk.injEq] at h
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · have := idx_lt P g₀ ω m n hmn
    omega
  · exact hmn
  · have := idx_lt P g₀ ω n m hmn
    omega

/-- The time at which the trial `t` begins. -/
noncomputable def tau (ρ : ℕ → ℕ → XMark d) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range t, (trial P (G P g₀ ρ u)).2

/-- The marks read from the rows. -/
noncomputable def marks (ρ : ℕ → ℕ → XMark d) : ℕ → XMark d :=
  adaptRead (idx P g₀) (Function.uncurry ρ)

lemma read_eq (ρ : ℕ → ℕ → XMark d) (n t j : ℕ)
    (h : pos P g₀ ((List.range n).map (marks P g₀ ρ)) = ⟨G P g₀ ρ t, t, (List.range j).map (ρ t)⟩) :
    marks P g₀ ρ n = ρ t j := by
  rw [marks, adaptRead_eq, ← marks]
  simp only [idx, ofFn_range, h, List.length_map, List.length_range, Function.uncurry]

/-- The trial `t` is run from time `tau t` on, with the marks of its row. -/
lemma sim (ρ : ℕ → ℕ → XMark d) (t : ℕ)
    (hpos : pos P g₀ ((List.range (tau P g₀ ρ t)).map (marks P g₀ ρ)) = ⟨G P g₀ ρ t, t, []⟩)
    (hx : xrun g₀.x (glob P g₀) (marks P g₀ ρ) (tau P g₀ ρ t) = (G P g₀ ρ t).x) :
    ∀ j < (trial P (G P g₀ ρ t)).2,
      pos P g₀ ((List.range (tau P g₀ ρ t + j)).map (marks P g₀ ρ))
          = ⟨G P g₀ ρ t, t, (List.range j).map (ρ t)⟩ ∧
      xrun g₀.x (glob P g₀) (marks P g₀ ρ) (tau P g₀ ρ t + j)
          = xrun (G P g₀ ρ t).x (trial P (G P g₀ ρ t)).1 (ρ t) j ∧
      marks P g₀ ρ (tau P g₀ ρ t + j) = ρ t j ∧
      xrun g₀.x (glob P g₀) (marks P g₀ ρ) (tau P g₀ ρ t + j + 1)
          = xrun (G P g₀ ρ t).x (trial P (G P g₀ ρ t)).1 (ρ t) (j + 1) := by
  intro j
  have full : ∀ j,
      pos P g₀ ((List.range (tau P g₀ ρ t + j)).map (marks P g₀ ρ))
          = ⟨G P g₀ ρ t, t, (List.range j).map (ρ t)⟩ →
      xrun g₀.x (glob P g₀) (marks P g₀ ρ) (tau P g₀ ρ t + j)
          = xrun (G P g₀ ρ t).x (trial P (G P g₀ ρ t)).1 (ρ t) j →
      marks P g₀ ρ (tau P g₀ ρ t + j) = ρ t j ∧
      xrun g₀.x (glob P g₀) (marks P g₀ ρ) (tau P g₀ ρ t + j + 1)
          = xrun (G P g₀ ρ t).x (trial P (G P g₀ ρ t)).1 (ρ t) (j + 1) := by
    intro j h1 h2
    have h3 := read_eq P g₀ ρ _ t j h1
    refine ⟨h3, ?_⟩
    rw [xrun, xrun, h2, h3]
    congr 1
    simp only [glob, h1]
  induction j with
  | zero =>
    intro _
    have h1 : pos P g₀ ((List.range (tau P g₀ ρ t + 0)).map (marks P g₀ ρ))
        = ⟨G P g₀ ρ t, t, (List.range 0).map (ρ t)⟩ := hpos
    exact ⟨h1, hx, full 0 h1 hx⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3, h4⟩ := ih (Nat.lt_of_succ_lt hj)
    have h5 : pos P g₀ ((List.range (tau P g₀ ρ t + (j + 1))).map (marks P g₀ ρ))
        = ⟨G P g₀ ρ t, t, (List.range (j + 1)).map (ρ t)⟩ := by
      rw [← Nat.add_assoc, List.range_succ, List.map_append, List.map_singleton, pos_snoc, h1,
        h3]
      unfold pstep
      rw [ite_eq_left (by simpa using hj)]
      simp [List.range_succ]
    exact ⟨h5, h4, full (j + 1) h5 h4⟩

lemma at_tau (ρ : ℕ → ℕ → XMark d) (t : ℕ) :
    pos P g₀ ((List.range (tau P g₀ ρ t)).map (marks P g₀ ρ)) = ⟨G P g₀ ρ t, t, []⟩ ∧
      xrun g₀.x (glob P g₀) (marks P g₀ ρ) (tau P g₀ ρ t) = (G P g₀ ρ t).x := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have hN := trial_pos P (G P g₀ ρ t)
    obtain ⟨j, hj⟩ : ∃ j, (trial P (G P g₀ ρ t)).2 = j + 1 :=
      ⟨(trial P (G P g₀ ρ t)).2 - 1, by omega⟩
    obtain ⟨h1, -, h3, h4⟩ := sim P g₀ ρ t ih.1 ih.2 j (by omega)
    have htau : tau P g₀ ρ (t + 1) = tau P g₀ ρ t + j + 1 := by
      rw [tau, Finset.sum_range_succ, ← tau, hj, Nat.add_assoc]
    have hrow : ∀ i < (trial P (G P g₀ ρ t)).2,
        ((List.range j).map (ρ t) ++ [ρ t j]).getD i default = ρ t i := by
      intro i hi
      have : (List.range j).map (ρ t) ++ [ρ t j] = (List.range (j + 1)).map (ρ t) := by
        simp [List.range_succ]
      rw [this, List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    have hG : stepG P (G P g₀ ρ t)
        (fun i => ((List.range j).map (ρ t) ++ [ρ t j]).getD i default) = G P g₀ ρ (t + 1) :=
      stepG_congr P _ _ _ hrow
    constructor
    · rw [htau, List.range_succ, List.map_append, List.map_singleton, pos_snoc, h1, h3]
      unfold pstep
      rw [ite_eq_right (by simp; omega), hG]
    · rw [htau, h4, ← hj, G]
      unfold stepG
      split
      · rename_i hq
        have : trial P (G P g₀ ρ t) = (fun _ => none, 1) := by
          unfold trial
          rw [hq]
        rw [this]
        rfl
      · rfl

/-- If the cluster is infinite, the strategy which runs the trials survives. -/
lemma survives (hB : Big P) (hT : TrialHyp P) (h₀ : Inv P g₀) (ρ : ℕ → ℕ → XMark d)
    (h : ∀ N : ℕ, ∃ n, N ≤ (G P g₀ ρ n).cl.openCount) :
    XSurvives g₀.x (glob P g₀) (marks P g₀ ρ) := by
  intro N
  obtain ⟨n, hn⟩ := h N
  have hg := inv_G P g₀ hB hT h₀ ρ n
  refine ⟨tau P g₀ ρ n, ?_⟩
  rw [(at_tau P g₀ ρ n).2]
  set g := G P g₀ ρ n with hgdef
  have hlen : N ≤ g.cl.seen.toFinset.card := by
    rw [List.toFinset_card_of_nodup hg.seen_nodup]
    have := hg.count
    omega
  have hne : ∀ y : g.cl.seen.toFinset, ∃ x, x ∈ g.Rs y.val := by
    intro y
    have hy := (hg.starts y.val (List.mem_toFinset.1 y.2)).1
    exact Finset.card_pos.1 (hy ▸ hB.b_pos)
  choose f hf using hne
  have hd2 : 2 ≤ d := by have := hB.dim; omega
  have hinj : Function.Injective f := by
    intro y y' hyy
    by_contra hc
    have h1 := (hg.starts y.val (List.mem_toFinset.1 y.2)).2.1 _ (hf y)
    have h2 := (hg.starts y'.val (List.mem_toFinset.1 y'.2)).2.1 _ (hf y')
    have := far_of_ne hd2 P.L hB.L_pos _ hB.S_le P.w₀ y.val y'.val
      (fun e => hc (Subtype.ext e)) (f y) (f y') h1 h2
    rw [hyy, dist1_self] at this
    omega
  have hsub : Set.range f ⊆ xvisited g.x := by
    rintro _ ⟨y, rfl⟩
    exact (hg.starts y.val (List.mem_toFinset.1 y.2)).2.2.1 _ (hf y)
  refine le_trans ?_ (Set.encard_le_encard hsub)
  rw [← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_coe]
  exact_mod_cast hlen

/-- The marks read from the rows are the marks of the exploration. -/
lemma law_read : (rows P).map (marks P g₀) = xLaw d P.lam P.dens
    ∧ Measurable (marks P g₀) := by
  have hf : ∀ v : ℕ → XMark d, Function.Injective fun n => idx P g₀ n fun i => v i.val :=
    idx_injective P g₀
  have hmap := AdaptiveReadStmt_holds (ℕ × ℕ) (XMark d) (Thin.xm d P.lam P.dens) (idx P g₀) hf
  have hr : Measurable (adaptRead (α := XMark d) (idx P g₀)) := measurable_adaptRead_fin _
  have hu : Measurable fun ρ : ℕ → ℕ → XMark d => Function.uncurry ρ := by
    refine Measurable.of_eval fun p => ?_
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hcurry : (rows P).map (fun ρ => Function.uncurry ρ)
      = Measure.infinitePi fun _ : ℕ × ℕ => Thin.xm d P.lam P.dens :=
    Measure.infinitePi_map_curry_symm (ι := ℕ) (κ := ℕ) (X := XMark d)
      fun _ _ => Thin.xm d P.lam P.dens
  refine ⟨?_, hr.comp hu⟩
  show (rows P).map (adaptRead (idx P g₀) ∘ fun ρ => Function.uncurry ρ) = _
  rw [← Measure.map_map hr hu, hcurry]
  exact hmap

end FromFrontier

/-! ## The constants -/

open FromFrontier in
theorem FromFrontierStmt_holds : FromFrontierStmt := by
  intro hThin hTrial hPerc hRoot lam hlam k h hk h4 hh ε hε hτε c η hc hη
  -- the percolation and the trial, with `eps' = tau ^ k`
  obtain ⟨η₀, hη₀, hperc⟩ := hPerc η hη
  have hτ : Tendsto (fun d : ℕ => tauOf d) atTop (𝓝 0) := by
    have h2 : Tendsto (fun d : ℕ => (2 : ℝ) * d) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
    refine (tendsto_inv_atTop_zero.comp h2).congr fun d => ?_
    simp [tauOf]
  have hτ0 : ∀ d : ℕ, 0 ≤ tauOf d := fun d => by
    unfold tauOf; positivity
  have hτ1 : ∀ d : ℕ, tauOf d ≤ 1 := fun d => by
    unfold tauOf
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_le_one (by positivity)]
    linarith
  have hτk : Tendsto (fun d : ℕ => tauOf d ^ k) atTop (𝓝 0) := by
    simpa [zero_pow (show k ≠ 0 by omega)] using hτ.pow k
  obtain ⟨K, R₀, hK, hR₀, htrial⟩ := hTrial lam hlam k h hk h4 hh (fun d => tauOf d ^ k) hτk
    (Eventually.of_forall fun d => le_rfl) η₀ hη₀
  -- the densities
  have hrh := (hRoot lam hlam h (by omega)).1
  have hs : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  have hdens : ∀ᶠ d : ℕ in atTop, rh d lam h + ε d ≤ 1 := by
    have h1 := hrh.add hε
    rw [add_zero] at h1
    exact h1.eventually_le_const hs
  -- the sizes
  set S : ℕ := Sh h with hS
  have hlarge : ∀ x : ℝ, ∀ᶠ d : ℕ in atTop, x ≤ (d : ℝ) := fun x =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [htrial, hdens, hτε, eventually_ge_atTop 8,
    hlarge (((S : ℝ) ^ 2 + 1) / K), hlarge (R₀ * K + 1), hlarge (1 / c)] with
    d htr hdens hτd hd8 hdS hdR hdc
  intro s hs'
  obtain ⟨E, w₀, hE, hEw, hEc, hfin, hcard⟩ := hs'
  have hdr : (8 : ℝ) ≤ d := by exact_mod_cast hd8
  have hd0 : (0 : ℝ) < d := by linarith
  have hmin : min (tauOf d ^ k) (tauOf d) = tauOf d ^ k :=
    min_eq_left (pow_le_of_le_one (hτ0 d) (hτ1 d) (by omega))
  rw [hmin] at htr
  set n : ℕ := ⌊K / tauOf d ^ k⌋₊ with hn
  set L : ℝ := Real.sqrt (n / d) with hL
  set b : ℕ := ⌈R₀ * n⌉₊ with hb
  have hKt : K / tauOf d ^ k = K * (2 * d : ℝ) ^ k := by
    unfold tauOf
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
  have hX : (1 : ℝ) ≤ 2 * d := by linarith
  have hnS : d * S ^ 2 ≤ n := by
    rw [hn, hKt]
    refine Nat.le_floor ?_
    push_cast
    have h1 : (S : ℝ) ^ 2 + 1 ≤ K * d := by
      rw [div_le_iff₀ hK] at hdS
      linarith
    have h2 : (d : ℝ) ^ 2 ≤ (2 * d : ℝ) ^ k := by
      calc (d : ℝ) ^ 2 ≤ (2 * d : ℝ) ^ 2 := pow_le_pow_left₀ hd0.le (by linarith) 2
        _ ≤ (2 * d : ℝ) ^ k := pow_le_pow_right₀ hX (by omega)
    calc (d : ℝ) * (S : ℝ) ^ 2 ≤ d * (K * d) := mul_le_mul_of_nonneg_left (by linarith) hd0.le
      _ = K * (d : ℝ) ^ 2 := by ring
      _ ≤ K * (2 * d : ℝ) ^ k := mul_le_mul_of_nonneg_left h2 hK.le
  have hS0 : 0 < S := by
    rw [hS]
    unfold Sh Hh
    omega
  have hSL : (S : ℝ) ≤ L := by
    rw [hL]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hd0]
    have : (d : ℝ) * (S : ℝ) ^ 2 ≤ n := by exact_mod_cast hnS
    linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by exact_mod_cast hS0) hSL
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by omega) (pow_pos hS0 2)) hnS
  have hb0 : 0 < b := Nat.ceil_pos.2 (mul_pos hR₀ (by exact_mod_cast hn0))
  have hbk : b ≤ (2 * d) ^ (k + 1) := by
    refine Nat.ceil_le.2 ?_
    push_cast
    have h1 : (n : ℝ) ≤ K * (2 * d : ℝ) ^ k := by
      rw [← hKt]
      exact Nat.floor_le (div_nonneg hK.le (pow_nonneg (hτ0 d) k))
    have h2 : (1 : ℝ) ≤ (2 * d : ℝ) ^ k := one_le_pow₀ hX
    calc R₀ * n ≤ R₀ * (K * (2 * d : ℝ) ^ k) := mul_le_mul_of_nonneg_left h1 hR₀.le
      _ = (R₀ * K) * (2 * d : ℝ) ^ k := by ring
      _ ≤ (2 * d : ℝ) * (2 * d : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 * d : ℝ) ^ (k + 1) := by rw [pow_succ, mul_comm]
  have hbB : b ≤ (2 * d) ^ Bk k :=
    hbk.trans (Nat.pow_le_pow_right (by omega) (by unfold Bk; omega))
  have hbE : b ≤ E.card := by
    have he : m₀ k - 2 * a₀ k = 4 * k + 23 + 1 := by
      unfold m₀ a₀
      omega
    have h1 : (b : ℝ) ≤ (2 * d : ℝ) ^ (4 * k + 23) := by
      have : (b : ℝ) ≤ (2 * d : ℝ) ^ (k + 1) := by exact_mod_cast hbk
      exact this.trans (pow_le_pow_right₀ hX (by omega))
    have h2 : (1 : ℝ) ≤ c * (2 * d) := by
      rw [div_le_iff₀ hc] at hdc
      nlinarith
    have h3 : (b : ℝ) ≤ E.card := by
      refine h1.trans (le_trans ?_ hEc)
      rw [he, pow_succ]
      calc (2 * d : ℝ) ^ (4 * k + 23) ≤ (c * (2 * d)) * (2 * d : ℝ) ^ (4 * k + 23) :=
            le_mul_of_one_le_left (by positivity) h2
        _ = c * ((2 * d : ℝ) ^ (4 * k + 23) * (2 * d)) := by ring
    exact_mod_cast h3
  -- the trials
  obtain ⟨E₀, hE₀, hE₀c⟩ := Finset.exists_subset_card_eq hbE
  set r' : ℝ := rh d lam h + tauOf d ^ k with hr'
  set P : Par d := ⟨k, h, L, b, w₀, s, r', lam, η₀⟩ with hP
  set g₀ : Glob d := ⟨s, ⟨[0], [0], 0⟩, fun y => if y = 0 then E₀ else ∅⟩ with hg₀
  have hB : Big P := ⟨hd8, hb0, hbB, hL0, hSL, hη₀.le, hfin, hcard⟩
  have hT : TrialHyp P := htr
  have hc0 : centre L w₀ 0 = w₀ := by
    simp [centre]
  have h₀ : Inv P g₀ := by
    refine ⟨List.nodup_singleton _, List.nodup_singleton _, fun y hy => hy, le_rfl, ?_, ?_,
      fun _ => ∅, fun u hu => Or.inl hu, fun _ => ⟨by simp, by simp⟩⟩
    · intro y hy
      obtain rfl : y = 0 := List.mem_singleton.1 hy
      have hR : g₀.Rs 0 = E₀ := by simp [hg₀]
      rw [hR]
      refine ⟨hE₀c, fun x hx => ?_, fun x hx => Or.inr (hE.1 x (hE₀ hx)).1,
        fun x hx x' hx' => hE.2.1 x (hE₀ hx) x' (hE₀ hx')⟩
      show nrm (proj2 x - centre L w₀ 0) ≤ L
      rw [hc0, hEw x (hE₀ hx), sub_self]
      simpa [nrm] using hL0.le
    · intro y hy x hx
      obtain rfl : y = 0 := List.mem_singleton.1 hy
      have hR : g₀.Rs 0 = E₀ := by simp [hg₀]
      rw [hR] at hx
      exact ⟨(hE.1 x (hE₀ hx)).1, (hE.1 x (hE₀ hx)).2, hE.2.2.2 x (hE₀ hx)⟩
  -- percolation
  have hbm : Measurable fun ρ : ℕ → ℕ → XMark d => fun t => bit P g₀ ρ t :=
    Measurable.of_eval fun t => bit_meas P g₀ t
  set μ := (rows P).map fun ρ t => bit P g₀ ρ t with hμ
  have : IsProbabilityMeasure μ :=
    ⟨by rw [hμ, Measure.map_apply hbm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpast : ∀ (n : ℕ) (past : Fin n → Bool),
      MeasurableSet {o : ℕ → Bool | ∀ i : Fin n, o i = past i} := fun n past => by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    show MeasurableSet ((fun o : ℕ → Bool => o i) ⁻¹' {past i})
    exact measurable_pi_apply (i : ℕ) (measurableSet_singleton (past i))
  have hcond : ∀ (n : ℕ) (past : Fin n → Bool),
      (1 - η₀) * μ.real {o | ∀ i : Fin n, o i = past i}
        ≤ μ.real {o | (∀ i : Fin n, o i = past i) ∧ o n = true} := by
    intro n past
    have h2 : MeasurableSet {o : ℕ → Bool | (∀ i : Fin n, o i = past i) ∧ o n = true} :=
      (hpast n past).inter (show MeasurableSet ((fun o : ℕ → Bool => o n) ⁻¹' {true}) from
        measurable_pi_apply n (measurableSet_singleton true))
    have h3 := conditional P g₀ hB hT h₀ n past
    unfold Measure.real
    rw [hμ, Measure.map_apply hbm (hpast n past), Measure.map_apply hbm h2]
    refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) h3)
    rw [ENNReal.toReal_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  have hinf := hperc μ this hcond
  -- the strategy at the density `r'`
  obtain ⟨hlaw, hmarks⟩ := law_read P g₀
  have hsurv : 1 - η ≤ (xLaw d lam r').real {ω | XSurvives s (glob P g₀) ω} := by
    refine hinf.trans ?_
    set A := {o : ℕ → Bool | ∀ N : ℕ, ∃ n, N ≤ (clRun o n).openCount} with hA
    have hAm : MeasurableSet A := by
      have hrun : ∀ n, Measurable fun o : ℕ → Bool => (clRun o n).openCount := fun n => by
        let F : (ℕ → Bool) → (Fin n → Bool) := fun o i => o i.val
        have hF : Measurable F := by fun_prop
        have : (fun o : ℕ → Bool => (clRun o n).openCount)
            = (fun v : Fin n → Bool => ((List.ofFn v).foldl clStep ⟨[0], [0], 0⟩).openCount)
              ∘ F := by
          funext o
          have : List.ofFn (F o) = (List.range n).map o := by
            refine List.ext_getElem (by simp) fun i _ _ => by simp [F]
          simp [clRun, this]
        rw [this]
        exact (measurable_of_countable _).comp hF
      rw [hA]
      simp only [Set.ofPred_forall, Set.ofPred_exists]
      exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
        hrun n (measurableSet_Ici (a := N))
    have hsm := Thin.measurableSet_survives s (glob P g₀)
    have : IsProbabilityMeasure (xLaw d P.lam P.dens) := by
      show IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => Thin.xm d P.lam P.dens)
      infer_instance
    change μ.real A ≤ (xLaw d P.lam P.dens).real {ω | XSurvives s (glob P g₀) ω}
    unfold Measure.real
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [hμ, Measure.map_apply hbm hAm, ← hlaw, Measure.map_apply hmarks hsm]
    refine measure_mono fun ρ hρ => ?_
    refine survives P g₀ hB hT h₀ ρ fun N => ?_
    obtain ⟨m, hm⟩ := hρ N
    exact ⟨m, by rwa [clRun_bit P g₀ rfl] at hm⟩
  -- thinning
  have hrh0 : 0 ≤ rh d lam h := Real.sInf_nonneg fun x hx => hx.1.1
  have hle : r' ≤ rh d lam h + ε d := by
    have := hτd
    rw [hr']
    linarith
  obtain ⟨σ', hσ'⟩ := hThin d lam r' (rh d lam h + ε d) (glob P g₀) s (by omega) hlam
    (add_nonneg hrh0 (pow_nonneg (hτ0 d) k)) hle hdens
  exact ⟨σ', hsurv.trans hσ'⟩

end ArwHighDim.Seeded
