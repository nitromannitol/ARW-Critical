/-
The short returns which are neither two-step, nor through one neighbour and one further site, nor
through a square (`d4:lem:expansion`, l.263).  A return is a live vertex of the tree at the start.
Take the first one.  If its generation is at least `6`, `ReturnLongGoal` pays `tau^3`.  Otherwise
it is `2` or `4`; if its ancestors suffice to come back, the path is one of the three excluded
shapes; if they do not, an earlier vertex sits on the path and the tree has three repeated axes.
-/
import HighDimSeeded.Cuts.ThreeProb
import HighDimSeeded.Proofs.Shared.RetReduce
import HighDimSeeded.Proofs.MeasTree
import HighDimSeeded.Proofs.AxisRep
import HighDimSeeded.Proofs.Shared.Parity
import HighDimSeeded.UpperTrialsRoot
import ArwPoint.CapStab

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace OtherRetPf

variable {d : ℕ}

/-! ## The binary tree -/

private lemma gen_eq_zero (k : ℕ) : gen k = 0 ↔ k = 0 := by
  unfold gen
  rw [Nat.log2_eq_log_two, Nat.log_eq_zero_iff]
  omega

private lemma gen_parent_add {k : ℕ} (hk : k ≠ 0) : gen (parent k) + 1 = gen k := by
  have h1 : gen k ≠ 0 := fun h => hk ((gen_eq_zero _).1 h)
  have h2 := gen_parent k
  omega

private lemma gen_one {k : ℕ} (h : gen k = 1) : k = 1 ∨ k = 2 := by
  unfold gen at h
  rw [Nat.log2_eq_log_two, Nat.log_eq_iff (Or.inl one_ne_zero)] at h
  omega

private def anc (k : ℕ) : Finset ℕ := (Finset.range (gen k)).image fun m => parent^[m] k

private lemma mem_anc (x k : ℕ) : x ∈ anc k ↔ x ≠ 0 ∧ Below x k := by
  unfold anc Below
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm
    have h := gen_iterate m k
    refine ⟨fun h0 => ?_, by omega, ?_⟩
    · rw [(gen_eq_zero _).2 h0] at h; omega
    · rw [h, Nat.sub_sub_self hm.le]
  · rintro ⟨hx, hle, he⟩
    have : gen x ≠ 0 := fun h => hx ((gen_eq_zero _).1 h)
    exact ⟨gen k - gen x, Finset.mem_range.2 (by omega), he⟩

private lemma card_anc (k : ℕ) : (anc k).card = gen k := by
  unfold anc
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  have h1 := gen_iterate a k
  have h2 := gen_iterate b k
  have h' : parent^[a] k = parent^[b] k := h
  rw [h'] at h1
  omega

private lemma anc_sub {i k : ℕ} (h : Below i k) : anc i ⊆ anc k := by
  intro x hx
  rw [mem_anc] at hx ⊢
  obtain ⟨hx0, hle, he⟩ := hx
  obtain ⟨hle', he'⟩ := h
  refine ⟨hx0, hle.trans hle', ?_⟩
  have : gen k - gen x = (gen i - gen x) + (gen k - gen i) := by omega
  rw [this, Function.iterate_add_apply, he', he]

private lemma pos_sum_range (ω : Marks d) (k : ℕ) :
    pos ω k = ∑ m ∈ Finset.range (gen k), (ω (parent^[m] k)).1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [pos, (gen_eq_zero 0).2 rfl, Finset.sum_range_zero]
    | succ n =>
      have hlt : parent (n + 1) < n + 1 := by unfold parent; omega
      rw [pos, ← gen_parent_add (Nat.succ_ne_zero n), Finset.sum_range_succ', ih _ hlt]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

private lemma pos_sum (ω : Marks d) (k : ℕ) : pos ω k = ∑ x ∈ anc k, (ω x).1 := by
  rw [pos_sum_range]
  unfold anc
  rw [Finset.sum_image]
  intro a ha b hb h
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  have h1 := gen_iterate a k
  have h2 := gen_iterate b k
  change parent^[a] k = parent^[b] k at h
  rw [h] at h1
  omega

/-! ## Live vertices -/

private lemma alive_step (ω : Marks d) {k : ℕ} (hk : k ≠ 0) (h : Alive false ⊤ ω k) :
    Alive false ⊤ ω (parent k) ∧ (ω k).2.2.2 = true ∧
      childNo k + (ω (parent k)).2.1.toNat < 1 + (data false ⊤ ω (parent k)).2.toNat := by
  unfold Alive at h ⊢
  rw [data_eq false ⊤ ω k] at h
  simpa only [hk, ite_false, ite_false, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

private lemma alive_iter (ω : Marks d) {k : ℕ} (h : Alive false ⊤ ω k) (m : ℕ) :
    Alive false ⊤ ω (parent^[m] k) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_cases h0 : parent^[m] k = 0
    · rw [h0] at ih ⊢
      exact ih
    · exact (alive_step ω h0 ih).1

private lemma alive_anc (ω : Marks d) {x k : ℕ} (h : Alive false ⊤ ω k) (hx : x ∈ anc k) :
    Alive false ⊤ ω x := by
  unfold anc at hx
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
  exact alive_iter ω h m

private lemma retained_of_alive (ω : Marks d) {k : ℕ} (h : Alive false ⊤ ω k) : Retained ω k :=
  fun m hm => (alive_step ω hm (alive_iter ω h m)).2.1

/-- The root has one child if its old bit is `0`. -/
private lemma not_alive_two (ω : Marks d) (h0 : (ω 0).2.2.1 = false) : ¬ Alive false ⊤ ω 2 := by
  intro h
  have h2 := (alive_step ω two_ne_zero h).2.2
  have hp : parent 2 = 0 := by decide
  have hc : childNo 2 = 1 := by decide
  have hold : (data false ⊤ ω 0).2 = false := by
    rw [data_eq false ⊤ ω 0]
    simp [h0]
  rw [hp, hc, hold] at h2
  simp only [Bool.toNat_false] at h2
  omega

private lemma root_old {d : ℕ} (κ : KEnv d) (ω' : Marks d) :
    (walkMarks false κ ω' 0).2.2.1 = κ.1.1 0 := by
  simp [walkMarks, walkStep, List.range_succ]

/-! ## Unit steps -/

private def sg (b : Bool) : ℤ := if b then 1 else -1

private lemma unit_apply (e : Fin d × Bool) (i : Fin d) :
    nbr (0 : Site d) e i = if i = e.1 then sg e.2 else 0 := by
  unfold nbr sg
  rw [Function.update_apply]
  simp

private lemma add_unit (v : Site d) (e : Fin d × Bool) : v + nbr 0 e = nbr v e := by
  funext i
  unfold nbr
  rw [Pi.add_apply, Function.update_apply, Function.update_apply]
  split_ifs with h <;> simp [h]

private lemma even_of_sum_sg (s : Finset ℕ) (b : ℕ → Bool) (h : ∑ x ∈ s, sg (b x) = 0) :
    Even s.card := by
  have h2 : ((s.card : ℕ) : ZMod 2) = 0 := by
    have h1 : ∀ x ∈ s, ((sg (b x) : ℤ) : ZMod 2) = 1 := fun x _ => by
      cases b x <;> decide
    have h3 := congrArg (fun z : ℤ => (z : ZMod 2)) h
    simp only [Int.cast_sum, Int.cast_zero] at h3
    rw [Finset.sum_congr rfl h1] at h3
    simpa using h3
  exact even_iff_two_dvd.2 ((ZMod.natCast_eq_zero_iff _ _).1 h2)

private lemma sum_axis (ω : Marks d) (e : ℕ → Fin d × Bool) (he : ∀ x, (ω x).1 = nbr 0 (e x))
    (s : Finset ℕ) (i : Fin d) :
    (∑ x ∈ s, (ω x).1) i = ∑ x ∈ s.filter (fun x => (e x).1 = i), sg (e x).2 := by
  rw [Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [he, unit_apply]
  by_cases h : i = (e x).1
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- A closed path of four steps with no visit to the start in between is a square. -/
private lemma square_steps (e1 e2 e3 f : Fin d × Bool)
    (h : nbr (0 : Site d) e1 + nbr 0 e2 + nbr 0 e3 = nbr 0 f)
    (h12 : nbr (0 : Site d) e1 + nbr 0 e2 ≠ 0) (hf : nbr (0 : Site d) f ≠ nbr 0 e1) :
    f.1 ≠ e1.1 ∧ nbr (0 : Site d) e2 = nbr 0 f := by
  have hsg : ∀ b : Bool, sg b = 1 ∨ sg b = -1 := fun b => by cases b <;> simp [sg]
  have hback : e2.1 = e1.1 → sg e2.2 = -sg e1.2 → False := by
    intro ha hb
    refine h12 (funext fun i => ?_)
    rw [Pi.add_apply, unit_apply, unit_apply, ha, hb, Pi.zero_apply]
    split_ifs <;> ring
  have h1 := congrFun h e1.1
  simp only [Pi.add_apply, unit_apply, ite_true] at h1
  have hne : f.1 ≠ e1.1 := by
    intro hfe
    have hs : sg f.2 ≠ sg e1.2 := fun hs => hf (funext fun i => by
      rw [unit_apply, unit_apply, hfe, hs])
    rw [ite_eq_left hfe.symm] at h1
    have := hsg e1.2
    have := hsg e2.2
    have := hsg e3.2
    have := hsg f.2
    by_cases ha : e1.1 = e2.1
    · rw [ite_eq_left ha] at h1
      exact hback ha.symm (by split_ifs at h1 <;> omega)
    · rw [ite_eq_right ha] at h1
      split_ifs at h1 <;> omega
  refine ⟨hne, ?_⟩
  have h2 := congrFun h f.1
  simp only [Pi.add_apply, unit_apply, ite_eq_right hne, ite_true] at h2
  rw [ite_eq_right (Ne.symm hne)] at h1
  have := hsg e1.2
  have := hsg e2.2
  have := hsg e3.2
  have := hsg f.2
  by_cases ha : e2.1 = e1.1
  · rw [ite_eq_left ha.symm] at h1
    rw [ite_eq_right (show f.1 ≠ e2.1 from fun hc => hne (hc.trans ha))] at h2
    refine (hback ha ?_).elim
    split_ifs at h1 h2 <;> omega
  · rw [ite_eq_right (Ne.symm ha)] at h1
    by_cases hb : f.1 = e2.1
    · rw [ite_eq_left hb] at h2
      have h3 : e1.1 = e3.1 := by
        by_contra hc
        rw [ite_eq_right hc] at h1
        omega
      rw [ite_eq_right (show f.1 ≠ e3.1 from fun hc => hne (hc.trans h3.symm))] at h2
      refine funext fun i => ?_
      rw [unit_apply, unit_apply, hb, show sg e2.2 = sg f.2 by omega]
    · rw [ite_eq_right hb] at h2
      split_ifs at h1 h2 with h3 h4
      · exact (hne (h4.trans h3.symm)).elim
      all_goals omega

/-! ## Three repeated axes -/

/-- Three vertices of the retention tree which repeat an axis. -/
private def Rep (ω : Marks d) : Prop :=
  ∃ t : Finset ℕ, 3 ≤ t.card ∧ ∀ m ∈ t, m ≠ 0 ∧ Retained ω m ∧
    ∃ j < m, j ≠ 0 ∧ Retained ω j ∧ ∃ i : Fin d, (ω j).1 i ≠ 0 ∧ (ω m).1 i ≠ 0

private lemma two_mul_card_le (s : Finset ℕ) (ax : ℕ → Fin d) (A : Finset (Fin d))
    (hA : A ⊆ s.image ax) (heven : ∀ i ∈ A, Even (s.filter fun x => ax x = i).card) :
    2 * A.card ≤ s.card := by
  have h1 : ∀ i ∈ A, 2 ≤ (s.filter fun x => ax x = i).card := by
    intro i hi
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.1 (hA hi)
    have h0 : 0 < (s.filter fun x => ax x = i).card :=
      Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, hxi⟩⟩
    obtain ⟨c, hc⟩ := heven i hi
    omega
  calc 2 * A.card = ∑ _i ∈ A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ A, (s.filter fun x => ax x = i).card := Finset.sum_le_sum h1
    _ = (s.filter fun x => ax x ∈ A).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ s.card := Finset.card_filter_le _ _

/-- A path of length `4` back to the start, with a further vertex on it. -/
private lemma rep_of_hit (ω : Marks d) (e : ℕ → Fin d × Bool) (he : ∀ x, (ω x).1 = nbr 0 (e x))
    {i j k : ℕ} (hk : Alive false ⊤ ω k) (hj : Alive false ⊤ ω j) (h4 : gen k = 4)
    (h0 : pos ω k = 0) (hik : Below i k) (hpos : pos ω j = pos ω i) (hj0 : j ≠ 0)
    (hnb : ¬ Below j k) : Rep ω := by
  set ax : ℕ → Fin d := fun x => (e x).1 with hax
  set U := anc j ∪ anc k with hU
  set B := anc j \ anc k with hB
  have hstep : ∀ x, (ω x).1 (ax x) ≠ 0 := fun x => by
    rw [he, unit_apply, ite_eq_left rfl]
    unfold sg
    split_ifs <;> decide
  have hUal : ∀ x ∈ U, x ≠ 0 ∧ Alive false ⊤ ω x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨((mem_anc _ _).1 h).1, alive_anc ω hj h⟩
    · exact ⟨((mem_anc _ _).1 h).1, alive_anc ω hk h⟩
  have hBpos : 0 < B.card := Finset.card_pos.2 ⟨j, Finset.mem_sdiff.2
    ⟨(mem_anc _ _).2 ⟨hj0, le_refl _, by simp⟩, fun h => hnb ((mem_anc _ _).1 h).2⟩⟩
  have hA : 2 * ((anc k).image ax).card ≤ (anc k).card := by
    refine two_mul_card_le _ ax _ subset_rfl fun a _ => ?_
    refine even_of_sum_sg _ (fun x => (e x).2) ?_
    rw [← sum_axis ω e he, ← pos_sum, h0, Pi.zero_apply]
  have hN : 2 * (B.image ax \ (anc k).image ax).card ≤ B.card := by
    refine two_mul_card_le _ ax _ Finset.sdiff_subset fun a ha => ?_
    have ha' := (Finset.mem_sdiff.1 ha).2
    have hnone : ∀ x ∈ anc k, ax x ≠ a := fun x hx h =>
      ha' (Finset.mem_image.2 ⟨x, hx, h⟩)
    have h1 : (anc i).filter (fun x => (e x).1 = a) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x hx => hnone x (anc_sub hik hx)
    have h2 : (anc j).filter (fun x => (e x).1 = a) = B.filter (fun x => ax x = a) := by
      ext x
      simp only [hB, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨⟨h.1, fun hx => hnone x hx h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    refine even_of_sum_sg _ (fun x => (e x).2) ?_
    rw [← h2, ← sum_axis ω e he, ← pos_sum, hpos, pos_sum, sum_axis ω e he, h1,
      Finset.sum_empty]
  have himg : U.image ax = (anc k).image ax ∪ (B.image ax \ (anc k).image ax) := by
    rw [Finset.union_sdiff_self_eq_union, hU, hB, ← Finset.image_union,
      Finset.union_sdiff_self_eq_union, Finset.union_comm]
  have hUcard : B.card + (anc k).card = U.card := Finset.card_sdiff_add_card _ _
  set R := U.filter fun m => ∃ m' ∈ U, m' < m ∧ ax m' = ax m with hR
  have hinj : (U \ R).card ≤ (U.image ax).card := by
    refine Finset.card_le_card_of_injOn ax (fun x hx => ?_) fun x hx y hy hxy => ?_
    · exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 hx).1
    · rw [Finset.mem_coe, Finset.mem_sdiff] at hx hy
      rcases lt_trichotomy x y with h | h | h
      · exact absurd (Finset.mem_filter.2 ⟨hy.1, x, hx.1, h, hxy⟩) hy.2
      · exact h
      · exact absurd (Finset.mem_filter.2 ⟨hx.1, y, hy.1, h, hxy.symm⟩) hx.2
  have hRU : (U \ R).card + R.card = U.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hcu := Finset.card_union_le ((anc k).image ax) (B.image ax \ (anc k).image ax)
  rw [← himg] at hcu
  refine ⟨R, ?_, fun m hm => ?_⟩
  · rw [card_anc, h4] at hA hUcard
    omega
  · obtain ⟨hmU, m', hm'U, hlt, haxm⟩ := Finset.mem_filter.1 hm
    refine ⟨(hUal m hmU).1, retained_of_alive ω (hUal m hmU).2, m', hlt, (hUal m' hm'U).1,
      retained_of_alive ω (hUal m' hm'U).2, ax m, ?_, hstep m⟩
    rw [← haxm]
    exact hstep m'

/-! ## One environment -/

private lemma retFrom_mono {η : Site d → Option ℕ}
    {ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)} {v : Site d} {S T : Set (Site d)}
    (hST : S ⊆ T) (h : RetFrom η ξ v S) : RetFrom η ξ v T := by
  obtain ⟨l, hl, h1, h2⟩ := h
  exact ⟨l, fun x hx => hST (hl x hx), h1, h2⟩

/-- The three shapes which are counted elsewhere. -/
private def Counted (η : Site d → Option ℕ)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (v : Site d) : Prop :=
  (∃ e : Fin d × Bool, RetFrom η ξ v {nbr v e}) ∨
  (∃ e f : Fin d × Bool, nbr (nbr v e) f ≠ v ∧ RetFrom η ξ v {nbr v e, nbr (nbr v e) f}) ∨
  (∃ e f : Fin d × Bool, f.1 ≠ e.1 ∧ RetFrom η ξ v {nbr v e, nbr (nbr v e) f, nbr v f})

private lemma cases_of_ret (seen : ReturnSeenGoal) (via : ReturnViaGoal) (hd : 0 < d)
    (v : Site d) (η : Site d → Option ℕ)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (ω' : Marks d) (hη : HeldState v η)
    (hinf : ∀ x, {i | ξ.1 x i ≠ none}.Infinite) (e : ℕ → Fin d × Bool)
    (he : ∀ x, (walkMarks false (envFrom η v ξ) ω' x).1 = nbr 0 (e x))
    (S : Set (Site d)) (hS : RetFrom η ξ v S) (hnc : ¬ Counted η ξ v) :
    (∃ k, 6 ≤ gen k ∧ Alive false ⊤ (walkMarks false (envFrom η v ξ) ω') k ∧
        pos (walkMarks false (envFrom η v ξ) ω') k = 0) ∨
      Rep (walkMarks false (envFrom η v ξ) ω') := by
  classical
  set ω := walkMarks false (envFrom η v ξ) ω' with hω
  have hex : ∃ k, k ≠ 0 ∧ Alive false ⊤ ω k ∧ pos ω k = 0 :=
    seen d v η ξ ω' hd hη hinf S hS
  set k := Nat.find hex with hkdef
  obtain ⟨hk0, hk, hpk⟩ := Nat.find_spec hex
  rw [← hkdef] at hk0 hk hpk
  have hmin : ∀ j < k, j ≠ 0 → Alive false ⊤ ω j → pos ω j ≠ 0 := fun j hj h0 ha hp =>
    Nat.find_min hex hj ⟨h0, ha, hp⟩
  by_cases h6 : 6 ≤ gen k
  · exact Or.inl ⟨k, h6, hk, hpk⟩
  refine Or.inr ?_
  have hg : gen k = 2 ∨ gen k = 4 := by
    have h1 : gen k ≠ 0 := fun h => hk0 ((gen_eq_zero _).1 h)
    obtain ⟨c, hc⟩ := Parity.even_gen (ω := ω) (fun n => ⟨e n, (he n).symm⟩) hpk
    omega
  have hunit : ∀ x, (ω x).1 ≠ 0 := fun x h => by
    have h1 := congrFun h (e x).1
    rw [he, unit_apply, ite_eq_left rfl, Pi.zero_apply] at h1
    revert h1
    unfold sg
    split_ifs <;> decide
  have h0 : (ω 0).2.2.1 = false := by
    rw [hω, root_old]
    change decide (η (v + 0) = none) = false
    rw [add_zero, hη.1]
    rfl
  have hpos1 : ∀ x, x ≠ 0 → pos ω x = pos ω (parent x) + (ω x).1 := fun x hx => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
    rw [pos]
  by_cases hvia : ∀ i j, Below i k → i ≠ k → j < k → Alive false ⊤ ω j → pos ω j = pos ω i →
      Below j k
  swap
  · push Not at hvia
    obtain ⟨i, j, hik, hine, hjk, hj, hpos, hnb⟩ := hvia
    have hj0 : j ≠ 0 := by
      rintro rfl
      refine hnb ⟨by rw [(gen_eq_zero 0).2 rfl]; omega, ?_⟩
      rw [(gen_eq_zero 0).2 rfl, Nat.sub_zero]
      have h := gen_iterate (gen k) k
      rw [Nat.sub_self] at h
      exact (gen_eq_zero _).1 h
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hmin j hjk hj0 hj (by rw [hpos, pos])
    have hia : i ∈ anc k := (mem_anc _ _).2 ⟨hi0, hik⟩
    rcases hg with h2 | h4
    swap
    · exact rep_of_hit ω e he hk hj h4 hpk hik hpos hj0 hnb
    exfalso
    have hgi : gen i = 1 := by
      have h1 : gen i ≠ 0 := fun h => hi0 ((gen_eq_zero _).1 h)
      have h3 := hik.1
      have h5 : gen i ≠ gen k := fun h => by
        have h7 := hik.2
        rw [h, Nat.sub_self, Function.iterate_zero_apply] at h7
        exact hine h7.symm
      omega
    have h12 : ∀ a b, gen a = 1 → gen b = 1 → Alive false ⊤ ω a → Alive false ⊤ ω b →
        a = b := by
      intro a b ha hb haa hab
      have h2n := not_alive_two ω h0
      rcases gen_one ha with rfl | rfl
      · rcases gen_one hb with rfl | rfl
        · rfl
        · exact absurd hab h2n
      · exact absurd haa h2n
    have hai : Alive false ⊤ ω i := alive_anc ω hk hia
    have hgj : gen j ≤ 2 := h2 ▸ gen_mono hjk.le
    have hgj0 : gen j ≠ 0 := fun h => hj0 ((gen_eq_zero _).1 h)
    by_cases hj1 : gen j = 1
    · have := h12 j i hj1 hgi hj hai
      exact hnb (this ▸ hik)
    · have hpj : gen (parent j) = 1 := by
        have := gen_parent_add hj0
        omega
      have := h12 (parent j) i hpj hgi (alive_step ω hj0 hj).1 hai
      rw [hpos1 j hj0, this] at hpos
      exact hunit j (by simpa using hpos)
  · exfalso
    apply hnc
    have hT := via d v η ξ ω' hd hη hinf k hk0 hk hpk hvia
    rw [← hω] at hT
    have hmem : ∀ i, Below i k → i ≠ k → i ≠ 0 →
        ∃ m, 1 ≤ m ∧ m < gen k ∧ i = parent^[m] k := by
      intro i hik hine hi0
      have h1 : i ∈ anc k := (mem_anc _ _).2 ⟨hi0, hik⟩
      unfold anc at h1
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h1
      refine ⟨m, Nat.one_le_iff_ne_zero.2 fun h => hine (by rw [h]; rfl),
        Finset.mem_range.1 hm, rfl⟩
    have hgp : ∀ x, x ≠ 0 → gen (parent x) = gen x - 1 := fun x _ => gen_parent x
    have hne0 : ∀ x, 0 < gen x → x ≠ 0 := fun x hx h => by
      rw [(gen_eq_zero _).2 h] at hx
      omega
    have hroot : ∀ x, gen x = 1 → pos ω x = (ω x).1 := fun x hx => by
      have hx0 := hne0 x (by omega)
      have : parent x = 0 := (gen_eq_zero _).1 (by rw [hgp x hx0, hx])
      rw [hpos1 x hx0, this, pos, zero_add]
    rcases hg with h2 | h4
    · refine Or.inl ⟨e (parent k), retFrom_mono ?_ hT⟩
      rintro _ ⟨i, ⟨hik, hine, hi0⟩, rfl⟩
      obtain ⟨m, hm1, hm2, rfl⟩ := hmem i hik hine hi0
      obtain rfl : m = 1 := by omega
      change v + pos ω (parent k) = nbr v (e (parent k))
      rw [hroot _ (by rw [hgp k hk0, h2]), he, add_unit]
    · set c := parent k with hc
      set b := parent c with hb
      set a := parent b with ha
      have hgc : gen c = 3 := by rw [hc, hgp k hk0, h4]
      have hc0 : c ≠ 0 := hne0 c (by omega)
      have hgb : gen b = 2 := by rw [hb, hgp c hc0, hgc]
      have hb0 : b ≠ 0 := hne0 b (by omega)
      have hga : gen a = 1 := by rw [ha, hgp b hb0, hgb]
      have hpa : pos ω a = nbr 0 (e a) := by rw [hroot a hga, he]
      have hpb : pos ω b = nbr 0 (e a) + nbr 0 (e b) := by rw [hpos1 b hb0, ← ha, hpa, he]
      have hpc : pos ω c = nbr 0 (e a) + nbr 0 (e b) + nbr 0 (e c) := by
        rw [hpos1 c hc0, ← hb, hpb, he]
      have hsum : pos ω c + (ω k).1 = 0 := by rw [hc, ← hpos1 k hk0, hpk]
      have hba : Alive false ⊤ ω b :=
        (alive_step ω hc0 (alive_step ω hk0 hk).1).1
      have hbk : b < k := by
        have h1 : c < k := by rw [hc]; unfold parent; omega
        have h3 : b < c := by rw [hb]; unfold parent; omega
        omega
      have hpb0 : pos ω b ≠ 0 := hmin b hbk hb0 hba
      have hsub : (fun i => v + pos ω i) '' {i | Below i k ∧ i ≠ k ∧ i ≠ 0}
          ⊆ {v + pos ω a, v + pos ω b, v + pos ω c} := by
        rintro _ ⟨i, ⟨hik, hine, hi0⟩, rfl⟩
        obtain ⟨m, hm1, hm2, rfl⟩ := hmem i hik hine hi0
        rw [h4] at hm2
        have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      have hva : v + pos ω a = nbr v (e a) := by rw [hpa, add_unit]
      have hvb : v + pos ω b = nbr (nbr v (e a)) (e b) := by
        rw [hpb, ← add_assoc, add_unit, add_unit]
      have hbv : nbr (nbr v (e a)) (e b) ≠ v := fun h => by
        rw [← hvb] at h
        exact hpb0 (by simpa using h)
      by_cases hca : pos ω c = pos ω a
      · refine Or.inr (Or.inl ⟨e a, e b, hbv, retFrom_mono (hsub.trans ?_) hT⟩)
        rw [hca, hva, hvb]
        rintro x (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · obtain ⟨f, hf⟩ : ∃ f : Fin d × Bool, f = ((e k).1, !(e k).2) := ⟨_, rfl⟩
        have hfk : nbr (0 : Site d) f = -(ω k).1 := by
          have hs : sg (!(e k).2) = -sg (e k).2 := by cases (e k).2 <;> simp [sg]
          funext t
          rw [Pi.neg_apply, he, unit_apply, unit_apply, hf]
          change (if t = (e k).1 then sg (!(e k).2) else 0)
            = -(if t = (e k).1 then sg (e k).2 else 0)
          rw [hs]
          split_ifs <;> simp
        have hpcf : pos ω c = nbr 0 f := by rw [hfk]; exact eq_neg_of_add_eq_zero_left hsum
        obtain ⟨hfa, hbf⟩ := square_steps (e a) (e b) (e c) f (hpc.symm.trans hpcf)
          (hpb ▸ hpb0) (fun h => hca (by rw [hpcf, hpa, h]))
        have hvc : v + pos ω c = nbr v f := by rw [hpcf, add_unit]
        have hvbf : v + pos ω b = nbr (nbr v (e a)) f := by
          rw [hpb, hbf, ← add_assoc, add_unit, add_unit]
        refine Or.inr (Or.inr ⟨e a, f, hfa, retFrom_mono (hsub.trans ?_) hT⟩)
        rw [hva, hvbf, hvc]

/-! ## The probability on fresh stacks -/

private lemma ae_unit (hd : 0 < d) (lam r p : ℝ) :
    ∀ᵐ ω ∂marksLaw d lam r p, ∀ x, ∃ e : Fin d × Bool, (ω x).1 = nbr 0 e := by
  have h1 : ∀ᵐ y ∂stepLaw d, ∃ e : Fin d × Bool, y = nbr (0 : Site d) e := by
    rw [ae_iff]
    unfold stepLaw
    rw [ite_eq_left hd, Measure.smul_apply, Measure.finsetSum_apply]
    rw [Finset.sum_eq_zero fun e _ => ?_, smul_zero]
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem]
    exact fun h => h ⟨e, rfl⟩
  have h2 : ∀ᵐ m ∂markLaw d lam r p, ∃ e : Fin d × Bool, m.1 = nbr (0 : Site d) e := by
    unfold markLaw
    exact Measure.quasiMeasurePreserving_fst.ae h1
  rw [ae_all_iff]
  intro x
  unfold marksLaw
  exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ => markLaw d lam r p) x).quasiMeasurePreserving.ae
    h2

private lemma measurable_skel : Measurable (skel : Marks d → ℕ → Site d × Bool) :=
  Measurable.of_eval fun k =>
    (measurable_pi_apply k).fst.prodMk (measurable_pi_apply k).snd.snd.snd

private lemma measurableSet_rep :
    MeasurableSet {σ : ℕ → Site d × Bool | Rep (unskel σ)} := by
  have hR : ∀ m, MeasurableSet {σ : ℕ → Site d × Bool | Retained (unskel σ) m} := by
    intro m
    have : {σ : ℕ → Site d × Bool | Retained (unskel σ) m}
        = ⋂ n, {σ | parent^[n] m ≠ 0 → (σ (parent^[n] m)).2 = true} := by
      ext σ
      simp only [Retained, unskel, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    refine MeasurableSet.iInter fun n => ?_
    by_cases h : parent^[n] m = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, forall_const]
      exact (MeasurableSet.of_discrete (s := {y : Site d × Bool | y.2 = true})).preimage
        (measurable_pi_apply (parent^[n] m))
  have hS : ∀ (m : ℕ) (i : Fin d), MeasurableSet {σ : ℕ → Site d × Bool | (σ m).1 i ≠ 0} :=
    fun m i => (MeasurableSet.of_discrete (s := {y : Site d × Bool | y.1 i ≠ 0})).preimage
      (measurable_pi_apply m)
  have : {σ : ℕ → Site d × Bool | Rep (unskel σ)}
      = ⋃ t : Finset ℕ, ⋃ (_ : 3 ≤ t.card), ⋂ m ∈ t,
          ({_σ : ℕ → Site d × Bool | m ≠ 0} ∩ {σ | Retained (unskel σ) m} ∩
            ⋃ j, ⋃ (_ : j < m), ({_σ : ℕ → Site d × Bool | j ≠ 0} ∩
              {σ | Retained (unskel σ) j} ∩ ⋃ i : Fin d,
                ({σ | (σ j).1 i ≠ 0} ∩ {σ | (σ m).1 i ≠ 0}))) := by
    ext σ
    simp only [Rep, Set.mem_iUnion, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop, and_assoc, unskel]
  rw [this]
  refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
  refine ((MeasurableSet.const _).inter (hR m)).inter ?_
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_
  refine ((MeasurableSet.const _).inter (hR j)).inter ?_
  exact MeasurableSet.iUnion fun i => (hS j i).inter (hS m i)

/-- The event on the state and the unused stacks. -/
private def Ev (v : Site d) :
    Set ((Site d → Option ℕ) × ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool))) :=
  {z | (∃ S : Finset (Site d), RetFrom z.1 z.2 v S) ∧ ¬ Counted z.1 z.2 v}

private lemma measurableSet_Ev (v : Site d) :
    letI : MeasurableSpace (Option ℕ) := ⊤
    MeasurableSet (Ev v) := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  have h := fun S => RetReduce.measurableSet_retFrom (d := d) v S
  have : Ev v = (⋃ S : Finset (Site d), {z | RetFrom z.1 z.2 v S}) ∩
      ((⋃ e : Fin d × Bool, {z | RetFrom z.1 z.2 v {nbr v e}}) ∪
        (⋃ e : Fin d × Bool, ⋃ f : Fin d × Bool, ⋃ (_ : nbr (nbr v e) f ≠ v),
          {z | RetFrom z.1 z.2 v {nbr v e, nbr (nbr v e) f}}) ∪
        (⋃ e : Fin d × Bool, ⋃ f : Fin d × Bool, ⋃ (_ : f.1 ≠ e.1),
          {z | RetFrom z.1 z.2 v {nbr v e, nbr (nbr v e) f, nbr v f}}))ᶜ := by
    ext z
    simp only [Ev, Counted, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union,
      Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, or_assoc]
  rw [this]
  refine (MeasurableSet.iUnion fun S => h _).inter (MeasurableSet.compl ?_)
  refine ((MeasurableSet.iUnion fun e => h _).union ?_).union ?_
  · exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun f =>
      MeasurableSet.iUnion fun _ => h _
  · exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun f =>
      MeasurableSet.iUnion fun _ => h _

private lemma stack_bound (facts : ReturnFacts) (hd : 0 < d) {lam p : ℝ} (hlam : 0 < lam)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (v : Site d) (η : Site d → Option ℕ) (hη : HeldState v η)
    (CL CA : ℝ)
    (hL : ((stackLaw d lam p).prod (marksLaw d lam 0 p))
        {z | ∃ k, 2 * 3 ≤ gen k ∧ Alive false ⊤ (walkMarks false (envFrom η v z.1) z.2) k ∧
          pos (walkMarks false (envFrom η v z.1) z.2) k = 0}
      ≤ ENNReal.ofReal (CL * tauOf d ^ 3))
    (hA : (∫⁻ ω, retSize ω ^ 0 * (if ((3 : ℕ) : ℕ∞) ≤ axisReps ω then 1 else 0)
        ∂marksLaw d lam 0 p) ≤ ENNReal.ofReal (CA * tauOf d ^ 3)) :
    (stackLaw d lam p).real {ξ | (η, ξ) ∈ Ev v}
      ≤ (max CL 0 + max CA 0) * tauOf d ^ 3 := by
  classical
  obtain ⟨seen, via, law, -⟩ := facts
  have htau : 0 ≤ tauOf d ^ 3 := by
    have : 0 ≤ tauOf d := by unfold tauOf; positivity
    positivity
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stackLaw d lam p) := by unfold stackLaw; infer_instance
  have : IsProbabilityMeasure (marksLaw d lam 0 p) := by unfold marksLaw; infer_instance
  set μ := (stackLaw d lam p).prod (marksLaw d lam 0 p) with hμ
  set f := fun z : ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) × Marks d =>
    skel (walkMarks false (envFrom η v z.1) z.2) with hf
  obtain ⟨hfm, hmap⟩ := law d lam p hd hlam hp v η
  have hinf : ∀ᵐ z ∂μ, ∀ x, {i | z.1.1 x i ≠ none}.Infinite := by
    have h1 : ∀ᵐ s ∂(Measure.infinitePi fun _ : Site d =>
        Measure.infinitePi fun _ : ℕ => instrLaw d lam), ∀ x, {i | s x i ≠ none}.Infinite :=
      ArwPoint.ae_infinite_jumps (Nat.succ_le_of_lt hd) hlam
    have h2 : ∀ᵐ ξ ∂stackLaw d lam p, ∀ x, {i | ξ.1 x i ≠ none}.Infinite := by
      unfold stackLaw
      exact Measure.quasiMeasurePreserving_fst.ae h1
    exact Measure.quasiMeasurePreserving_fst.ae h2
  have hunit : ∀ᵐ z ∂μ, ∀ x, ∃ e : Fin d × Bool, (f z x).1 = nbr 0 e := by
    have hU : MeasurableSet {σ : ℕ → Site d × Bool |
        ∀ x, ∃ e : Fin d × Bool, (σ x).1 = nbr 0 e} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x => (MeasurableSet.of_discrete
        (s := {y : Site d × Bool | ∃ e : Fin d × Bool, y.1 = nbr 0 e})).preimage
        (measurable_pi_apply x)
    have h1 : ∀ᵐ σ ∂(marksLaw d lam 0 p).map skel,
        ∀ x, ∃ e : Fin d × Bool, (σ x).1 = nbr 0 e :=
      (ae_map_iff measurable_skel.aemeasurable hU).2 (ae_unit hd lam 0 p)
    rw [← hmap] at h1
    exact ae_of_ae_map hfm h1
  have hrep : μ (f ⁻¹' {σ | Rep (unskel σ)}) ≤ ENNReal.ofReal (CA * tauOf d ^ 3) := by
    refine (Measure.le_map_apply hfm _).trans ?_
    rw [hmap, Measure.map_apply measurable_skel measurableSet_rep,
      ← lintegral_indicator_one (measurable_skel measurableSet_rep)]
    refine le_trans (lintegral_mono fun ω => ?_) hA
    by_cases hω : ω ∈ skel ⁻¹' {σ : ℕ → Site d × Bool | Rep (unskel σ)}
    swap
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
    rw [Set.indicator_of_mem hω]
    obtain ⟨t, ht, hm⟩ := hω
    have h3 : ((3 : ℕ) : ℕ∞) ≤ axisReps ω := by
      have h4 : (t : Set ℕ) ⊆ {k : ℕ | k ≠ 0 ∧ Retained ω k ∧
          ∃ j < k, j ≠ 0 ∧ Retained ω j ∧ ∃ i : Fin d, (ω j).1 i ≠ 0 ∧ (ω k).1 i ≠ 0} :=
        fun m hmt => hm m hmt
      have h5 := Set.encard_le_encard h4
      rw [Set.encard_coe_eq_coe_finsetCard] at h5
      exact le_trans (by exact_mod_cast ht) h5
    simp only [pow_zero, one_mul, h3, ite_true, Pi.one_apply, le_refl]
  have hsub : μ {z | (η, z.1) ∈ Ev v}
      ≤ ENNReal.ofReal (CL * tauOf d ^ 3) + ENNReal.ofReal (CA * tauOf d ^ 3) := by
    refine le_trans (measure_mono_ae ?_) (le_trans (measure_union_le
      {z | ∃ k, 2 * 3 ≤ gen k ∧ Alive false ⊤ (walkMarks false (envFrom η v z.1) z.2) k ∧
        pos (walkMarks false (envFrom η v z.1) z.2) k = 0}
      (f ⁻¹' {σ | Rep (unskel σ)})) (add_le_add hL hrep))
    filter_upwards [hinf, hunit] with z h1 h2 hz
    change (η, z.1) ∈ Ev v at hz
    obtain ⟨⟨S, hS⟩, hnc⟩ := hz
    choose e he using h2
    exact cases_of_ret seen via hd v η z.1 z.2 hη h1 e he S hS hnc
  have hprod : (stackLaw d lam p) {ξ | (η, ξ) ∈ Ev v} = μ {z | (η, z.1) ∈ Ev v} := by
    have : {z : ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) × Marks d | (η, z.1) ∈ Ev v}
        = {ξ | (η, ξ) ∈ Ev v} ×ˢ Set.univ := by
      ext z
      simp
    rw [this, hμ, Measure.prod_prod, measure_univ, mul_one]
  have hfin : ENNReal.ofReal (CL * tauOf d ^ 3) + ENNReal.ofReal (CA * tauOf d ^ 3)
      ≤ ENNReal.ofReal ((max CL 0 + max CA 0) * tauOf d ^ 3) := by
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) htau)
      (mul_nonneg (le_max_right _ _) htau)]
    exact add_le_add
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) htau))
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) htau))
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) htau) ?_
  rw [hprod]
  exact hsub.trans hfin

open scoped Classical in
/-- The expected range is at most the expected size of the retention tree. -/
private lemma Tm_le (lam r p C : ℝ)
    (h : (∫⁻ ω, (∑' k, if Retained ω k then (1 : ℝ≥0∞) else 0) ^ 1 ∂marksLaw d lam r p)
      ≤ ENNReal.ofReal C) : Tm d lam r p ≤ max C 0 := by
  classical
  refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ?_
  unfold newMean
  refine le_trans (lintegral_mono fun ω => ?_)
    (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  rw [pow_one]
  unfold newCount
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : Alive false ⊤ ω k ∧ IsNew false ⊤ ω k
  · rw [ite_eq_left hk, ite_eq_left (retained_of_alive ω hk.1)]
  · rw [ite_eq_right hk]
    exact zero_le

end OtherRetPf

open OtherRetPf in
theorem OtherRetStmt_holds : OtherRetStmt := by
  intro conserv subcrit _ fin _ _ fresh facts lam hlam p hp0 hp8
  classical
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  obtain ⟨CL, hL⟩ := facts.2.2.2 p hp0 hp8 3
  obtain ⟨CA, hA⟩ := AxisRepStmt_holds subcrit lam hlam p hp0 hp8 3 0
  obtain ⟨CT, hT⟩ := subcrit lam hlam p hp0 hp8 1
  obtain ⟨CW, hW⟩ := fin lam hlam p hp0 hp8 1
  obtain ⟨_, ρ, d₀, hρ, hC⟩ := conserv lam hlam p hp0 hp8
  have hs : sOf lam = lam / (1 + lam) := rfl
  have hs0 : 0 < sOf lam := by rw [hs]; positivity
  have hs1 : sOf lam < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
  refine ⟨(max CL 0 + max CA 0) * max CT 0, min ρ (min (sOf lam) (1 - sOf lam)), max d₀ 1,
    lt_min hρ (lt_min hs0 (by linarith)), fun d hd r hr => ?_⟩
  have hd1 : 0 < d := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hd)
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := abs_le.1 (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  obtain ⟨hsum, hTm, -, -⟩ := hC d (le_trans (le_max_left _ _) hd) r (hr.trans (min_le_left _ _))
  have hwb := (hW d r hd1 hr01).1
  have : IsProbabilityMeasure (lawK d lam r p) := by
    have := isProbabilityMeasure_instrLaw d lam hd1 hlam
    have hc : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr01.2, max_eq_right hr01.1]
    have : IsProbabilityMeasure (coin r) := by rw [hc]; infer_instance
    unfold lawK lawKV
    infer_instance
  have htau : 0 ≤ tauOf d ^ 3 := by
    have : 0 ≤ tauOf d := by unfold tauOf; positivity
    positivity
  set c := (max CL 0 + max CA 0) * tauOf d ^ 3 with hc
  have hc0 : 0 ≤ c := mul_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) htau
  have hone : ∀ v : Site d,
      (lawK d lam r p).real {κ | OtherRet v κ} ≤ c * pRel d lam r p v 0 := by
    intro v
    have h1 := RetReduce.real_held_fresh_le fresh hd1 hlam hr01 hp hwb v 0 (Ev v)
      (measurableSet_Ev v) c hc0 fun η hη =>
        stack_bound facts hd1 hlam hp v η hη CL CA (hL d lam hd1 hlam v η)
          (hA d 0 hd1 ⟨le_rfl, zero_le_one⟩)
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h1
    filter_upwards [hwb] with κ hκ hz
    change OtherRet v κ at hz
    obtain ⟨⟨hH, S, -, -, hS⟩, h2, h3, h4⟩ := hz
    refine ⟨hH, ⟨S, (RetReduce.retAt_iff hκ v 0 _).1 hS⟩, ?_⟩
    rintro (⟨e, h⟩ | ⟨e, f, hne, h⟩ | ⟨e, f, hne, h⟩)
    · exact h2 ⟨hH, e, (RetReduce.retAt_iff hκ v 0 _).2 h⟩
    · exact h3 ⟨hH, e, f, hne, (RetReduce.retAt_iff hκ v 0 _).2 h⟩
    · exact h4 ⟨e, f, hne, (RetReduce.retAt_iff hκ v 0 _).2 h⟩
  have hmaj : Summable fun v : Site d => c * pRel d lam r p v 0 := hsum.mul_left c
  have hsumO : Summable fun v : Site d => (lawK d lam r p).real {κ | OtherRet v κ} :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hone hmaj
  have hTle := Tm_le lam r p CT (hT d r ⊤ hd1 hr01).2
  calc (∑' v : Site d, (lawK d lam r p).real {κ | OtherRet v κ})
      ≤ ∑' v : Site d, c * pRel d lam r p v 0 := hsumO.tsum_le_tsum hone hmaj
    _ = c * Tm d lam r p := by rw [tsum_mul_left, hTm]
    _ ≤ c * max CT 0 := mul_le_mul_of_nonneg_left hTle hc0
    _ = (max CL 0 + max CA 0) * max CT 0 * tauOf d ^ 3 := by rw [hc]; ring

end ArwHighDim.Seeded
