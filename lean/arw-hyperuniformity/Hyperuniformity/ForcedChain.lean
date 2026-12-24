/-
The finite chain side of the identity `π^0 = a_i B(1) π^1`. The operator `q_i(1)` kills the
stationary law, since the projection which avoids `i` is harmonic and vanishes when every site is
active. The weighted chain with weight zero on the letters into `i` is the stabilization which
avoids `i`.
-/
import Hyperuniformity.WlawBasic
import ArwMonotonicity.Sampling
import ArwMonotonicity.StartCone

open Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-- The finite chain of the system: the sleep rate is `s / (1 - s)`. -/
noncomputable def chainData : Data S.V := ⟨S.net.P, fun i => S.s i / (1 - S.s i)⟩

/-- A sum against the jump probabilities from `i` is a sum over the letters at `i`. -/
private lemma sum_row (i : S.V) (F : Option S.V → ℝ) :
    ∑ j, S.net.P i j * F (some j) + (1 - ∑ j, S.net.P i j) * F none
      = ∑ a, (S.net.p i a).toReal * F (S.net.head i a) := by
  have h1 : ∑ a, (S.net.p i a).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => (S.net.p i).apply_ne_top a,
      ← tsum_fintype (L := .unconditional _), (S.net.p i).tsum_coe, ENNReal.toReal_one]
  have h2 : ∀ G : S.V → ℝ, ∑ j, S.net.P i j * G j
      = ∑ a, (S.net.p i a).toReal * (S.net.head i a).elim 0 G := by
    intro G
    unfold Net.P
    simp only [Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases h : S.net.head i a <;> simp [ite_mul]
  have h3 : ∑ j, S.net.P i j = ∑ a, (S.net.p i a).toReal * (S.net.head i a).elim 0 1 := by
    rw [← h2 1]
    simp
  rw [h2 fun j => F (some j), h3, sub_mul, one_mul, Finset.sum_mul]
  conv_lhs => enter [2, 1]; rw [← one_mul (F none), ← h1, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases S.net.head i a <;> simp

lemma chainData_admissible : Admissible S.chainData where
  nonneg i j := by
    change 0 ≤ S.net.P i j
    unfold Net.P
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> simp
  row_le_one i := by
    change ∑ j, S.net.P i j ≤ 1
    have h := S.sum_row i fun o => o.elim 0 1
    simp only [Option.elim_some, Option.elim_none, Pi.one_apply, mul_one, mul_zero,
      add_zero] at h
    rw [h, ← ENNReal.toReal_one, ← (S.net.p i).tsum_coe, tsum_fintype (L := .unconditional _),
      ENNReal.toReal_sum fun a _ => (S.net.p i).apply_ne_top a]
    refine Finset.sum_le_sum fun a _ => mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
    cases S.net.head i a <;> simp
  zero_diag := S.zeroDiag
  transient := S.transient
  lam_pos i := div_pos (S.s_pos i) (sub_pos.2 (S.s_lt i))

lemma chainData_sleepProb (i : S.V) : sleepProb S.chainData i = S.s i := by
  have h := (sub_pos.2 (S.s_lt i)).ne'
  change S.s i / (1 - S.s i) / (1 + S.s i / (1 - S.s i)) = S.s i
  have e : 1 + S.s i / (1 - S.s i) = (1 - S.s i)⁻¹ := by
    field_simp
    ring
  rw [e]
  field_simp

/-- The state after the added particle of the letter `a` at `i`, started from the pattern `x`
with `i` emptied. -/
def forcedState (i : S.V) (x : S.V → Bool) (a : S.A i) : Conf S.V :=
  (S.net.head i a).elim (emptyAt i (ofPattern x)) (addParticle (emptyAt i (ofPattern x)))

private lemma pattern_of (x : S.V → Bool) : pattern (ofPattern x) = x := by
  funext k
  cases h : x k <;> simp [pattern, ofPattern, h]

private lemma stable_of (W : Finset S.V) (x : S.V → Bool) : StableOn W (ofPattern x) := by
  intro k _
  cases h : x k <;> simp [ofPattern, actives, h]

/-- `q_i(1) π = 0`, written out at the final state `η`. -/
theorem forced_chain_identity (i : S.V) (η : S.V → Bool) (hη : η i = false) :
    ArwMonotonicity.law S.chainData (fun _ => 1) η
      = (1 - S.s i) / S.s i * ∑ x, (if x i = true then
          ArwMonotonicity.law S.chainData (fun _ => 1) x *
            ∑ a, (S.net.p i a).toReal * avoid S.chainData (Finset.univ.erase i) {i} (atPat η)
              (S.forcedState i x a)
          else 0) := by
  set N := S.chainData with hNd
  have hN : Admissible N := S.chainData_admissible
  set G := avoid N (Finset.univ.erase i) {i} (atPat η) with hG
  set H := proj N Finset.univ ∅ i (atPat η) with hH
  have harm : HarmonicOn N Finset.univ H :=
    projHarmonic S.V N hN Finset.univ ∅ i (Finset.mem_univ i) (Finset.disjoint_empty_right _) _
  have hfix : H = stab N Finset.univ H :=
    stabUnique S.V N hN Finset.univ H H harm fun _ _ => rfl
  have h0 : ∑ z, ArwMonotonicity.law N (fun _ => 1) z * H (ofPattern z) = 0 := by
    refine (sum_lawFrom_mul hN H (fun _ => some 1)).trans ?_
    rw [← congrFun hfix]
    exact proj_of_active _ (by simp [actives])
  have hz : ∀ z, ArwMonotonicity.law N (fun _ => 1) z * H (ofPattern z)
      = (if z = η then ArwMonotonicity.law N (fun _ => 1) z else 0)
        - (1 - S.s i) / S.s i * (if z i = true then
            ArwMonotonicity.law N (fun _ => 1) z *
              ∑ a, (S.net.p i a).toReal * G (S.forcedState i z a)
          else 0) := by
    intro z
    have hins : (insert i ∅ : Finset S.V) = {i} := rfl
    cases h : z i
    · have he : ofPattern z i = some 0 := by simp [ofPattern, h]
      have hval : H (ofPattern z) = if z = η then 1 else 0 := by
        rw [hH]
        unfold proj
        rw [ite_eq_left he, hins]
        unfold avoid
        rw [(stabSpec S.V N hN _ _).2 _ (S.stable_of _ z), ite_eq_left]
        · unfold atPat
          rw [S.pattern_of]
        · simpa using he
      rw [hval]
      simp [mul_ite]
    · have hne : z ≠ η := fun e => by simp [e, hη] at h
      have he : ofPattern z i = none := by simp [ofPattern, h]
      have hval : H (ofPattern z)
          = -((1 - S.s i) / S.s i) * ∑ a, (S.net.p i a).toReal * G (S.forcedState i z a) := by
        rw [hH]
        unfold proj
        rw [ite_eq_right (by simp [he]), ite_eq_left he, hins, S.chainData_sleepProb]
        refine congrArg _ ?_
        unfold sendOut
        refine (S.sum_row i fun o => G (o.elim (emptyAt i (ofPattern z))
          (addParticle (emptyAt i (ofPattern z))))).trans ?_
        rfl
      rw [hval, ite_eq_right hne, ite_eq_left rfl]
      ring
  simp only [hz, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum] at h0
  exact sub_eq_zero.1 h0

/-! ### Weight zero on the letters into `i` -/

/-- Weight zero on the letters into `i`, one on the others. -/
noncomputable def killW (i : S.V) : ∀ k, S.A k → ℝ≥0∞ :=
  fun k a => if S.net.head k a = some i then 0 else 1

lemma killW_le_one (i : S.V) (k : S.V) (a : S.A k) : S.killW i k a ≤ 1 := by
  unfold killW
  split_ifs <;> simp

private lemma lift_leave (ζ : Conf S.V) {i c : S.V} (hc : c ≠ i) :
    leave (Function.update ζ i none) c = Function.update (leave ζ c) i none := by
  unfold leave
  rw [Function.update_of_ne hc, Function.update_comm hc]

private lemma lift_attempt (ζ : Conf S.V) {i c : S.V} (hc : c ≠ i) :
    attempt (Function.update ζ i none) c = Function.update (attempt ζ c) i none := by
  unfold attempt
  rw [Function.update_of_ne hc, Function.update_comm hc]

private lemma lift_move (ζ : Conf S.V) {i c : S.V} (hc : c ≠ i) (o : Option S.V)
    (ho : o ≠ some i) :
    Chain.moveTo (Function.update ζ i none) c o
      = Function.update (Chain.moveTo ζ c o) i none := by
  cases o with
  | none => exact S.lift_leave ζ hc
  | some j =>
    have hj : j ≠ i := fun e => ho (e ▸ rfl)
    change jump (Function.update ζ i none) c j = Function.update (jump ζ c j) i none
    unfold jump
    rw [S.lift_leave ζ hc, Function.update_of_ne hj, Function.update_comm hj]

private lemma move_at (ζ : Conf S.V) {i c : S.V} (hc : c ≠ i) (o : Option S.V)
    (ho : o ≠ some i) : Chain.moveTo ζ c o i = ζ i := by
  cases o with
  | none => exact Function.update_of_ne hc.symm _ _
  | some j =>
    have hj : i ≠ j := fun e => ho (e ▸ rfl)
    change jump ζ c j i = ζ i
    unfold jump leave
    rw [Function.update_of_ne hj, Function.update_of_ne hc.symm]

private lemma move_into (ζ : Conf S.V) (i c : S.V) :
    Chain.moveTo ζ c (some i) i ≠ some 0 := by
  change jump ζ c i i ≠ some 0
  unfold jump
  rw [Function.update_self]
  exact arrive_ne_empty _

/-- The weighted chain with weight zero on the letters into `i`, started with a sleeper at `i`, is
the stabilization of the other sites with no particle arriving at `i`. -/
theorem wlaw_killed (i : S.V) (y : S.V → Bool) (hy : y i = false) (ζ : Conf S.V)
    (hζ : ζ i = some 0) :
    S.wlaw (S.killW i) (Function.update ζ i none) (Function.update y i true)
      = ENNReal.ofReal (avoid S.chainData (Finset.univ.erase i) {i} (atPat y) ζ) := by
  set N := S.chainData with hNd
  have hN : Admissible N := S.chainData_admissible
  set U : Finset S.V := Finset.univ.erase i with hU
  set g : Conf S.V → ℝ := fun ξ => if ∀ d ∈ ({i} : Finset S.V), ξ d = some 0 then atPat y ξ else 0
    with hg
  set h : Conf S.V → ℝ≥0∞ :=
    fun ξ => if Stable ξ ∧ pattern ξ = Function.update y i true then 1 else 0 with hh
  -- the order in which `wstep` picks its sites
  let p : Conf S.V → S.V → ℝ := fun ξ k =>
    if hex : ∃ j, 0 < actives (Function.update ξ i none j) then
      (if k = hex.choose then 1 else 0) else 0
  have hmemU : ∀ (ξ : Conf S.V) (j : S.V), 0 < actives (Function.update ξ i none j) →
      j ∈ U ∧ 0 < actives (ξ j) := by
    intro ξ j hj
    have hji : j ≠ i := by
      rintro rfl
      simp [actives] at hj
    rw [Function.update_of_ne hji] at hj
    exact ⟨Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩, hj⟩
  have hstab : ∀ ξ : Conf S.V, StableOn U ξ ↔ Stable (Function.update ξ i none) := by
    intro ξ
    constructor
    · intro hs j
      rcases eq_or_ne j i with rfl | hj
      · simp [actives]
      · rw [Function.update_of_ne hj]
        exact hs j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    · intro hs j hj
      have := hs j
      rwa [Function.update_of_ne (Finset.ne_of_mem_erase hj)] at this
  have hex : ∀ ξ : Conf S.V, ¬ StableOn U ξ → ∃ j, 0 < actives (Function.update ξ i none j) := by
    intro ξ hs
    obtain ⟨j, hj⟩ := not_forall.1 ((hstab ξ).not.1 hs)
    exact ⟨j, Nat.pos_of_ne_zero hj⟩
  have hp : LegalPolicy U p := by
    refine ⟨fun ξ k => ?_, fun ξ hs => ?_, fun ξ k hk => ?_⟩
    · simp only [p]
      split_ifs <;> norm_num
    · simp only [p, dite_eq_left (hex ξ hs)]
      simp
    · simp only [p] at hk
      split_ifs at hk with he hc
      · exact hc ▸ hmemU ξ _ he.choose_spec
      all_goals exact absurd rfl hk
  set Q : ℕ → Conf S.V → ℝ := fun n => (pstep N U p)^[n] (onStable U g) with hQ
  have key : ∀ n ξ, 0 ≤ Q n ξ ∧ (ξ i ≠ some 0 → Q n ξ = 0) ∧
      (ξ i = some 0 → (S.wstep (S.killW i))^[n] h (Function.update ξ i none)
        = ENNReal.ofReal (Q n ξ)) := by
    intro n
    induction n with
    | zero =>
      intro ξ
      have hQ0 : Q 0 ξ = if StableOn U ξ then g ξ else 0 := rfl
      have hgξ : g ξ = if ξ i = some 0 then atPat y ξ else 0 := by simp [hg]
      refine ⟨?_, fun hne => ?_, fun he => ?_⟩
      · rw [hQ0, hgξ]
        unfold atPat
        split_ifs <;> norm_num
      · rw [hQ0, hgξ, ite_eq_right hne, ite_self]
      · have hpat : pattern (Function.update ξ i none) = Function.update y i true
            ↔ pattern ξ = y := by
          constructor
          · intro e
            funext k
            rcases eq_or_ne k i with rfl | hk
            · simp [pattern, he, hy]
            · have := congrFun e k
              simpa [pattern, Function.update_of_ne hk] using this
          · intro e
            funext k
            rcases eq_or_ne k i with rfl | hk
            · simp [pattern]
            · have := congrFun e k
              simpa [pattern, Function.update_of_ne hk] using this
        change h (Function.update ξ i none) = _
        rw [hQ0, hgξ, ite_eq_left he]
        unfold atPat
        simp only [hh, ← hstab, hpat]
        by_cases hs : StableOn U ξ
        · by_cases hy' : pattern ξ = y <;> simp [hs, hy']
        · simp [hs]
    | succ n ih =>
      intro ξ
      have hQs : Q (n + 1) ξ = if StableOn U ξ then Q n ξ else ∑ k, p ξ k * topple N k (Q n) ξ := by
        simp only [hQ]
        rw [Function.iterate_succ_apply']
        rfl
      by_cases hs : StableOn U ξ
      · rw [ite_eq_left hs] at hQs
        rw [hQs]
        refine ⟨(ih ξ).1, (ih ξ).2.1, fun he => ?_⟩
        rw [Function.iterate_succ_apply', S.wstep_of_stable _ _ _ ((hstab ξ).1 hs)]
        exact (ih ξ).2.2 he
      have he' := hex ξ hs
      set c := he'.choose with hc
      have hcU := hmemU ξ c he'.choose_spec
      have hci : c ≠ i := Finset.ne_of_mem_erase hcU.1
      have htop : Q (n + 1) ξ = topple N c (Q n) ξ := by
        rw [hQs, ite_eq_right hs]
        simp only [p, dite_eq_left he', ← hc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      have hsum : topple N c (Q n) ξ = S.s c * Q n (attempt ξ c)
          + (1 - S.s c) * ∑ a, (S.net.p c a).toReal * Q n (Chain.moveTo ξ c (S.net.head c a)) := by
        unfold topple
        rw [S.chainData_sleepProb]
        congr 2
        exact S.sum_row c fun o => Q n (Chain.moveTo ξ c o)
      have hs0 : 0 ≤ S.s c := (S.s_pos c).le
      have hs1 : 0 ≤ 1 - S.s c := sub_nonneg.2 (S.s_lt c).le
      have hA := (ih (attempt ξ c)).1
      have hJ : ∀ a ∈ (Finset.univ : Finset (S.A c)),
          0 ≤ (S.net.p c a).toReal * Q n (Chain.moveTo ξ c (S.net.head c a)) :=
        fun a _ => mul_nonneg ENNReal.toReal_nonneg (ih _).1
      rw [htop, hsum]
      refine ⟨add_nonneg (mul_nonneg hs0 hA)
        (mul_nonneg hs1 (Finset.sum_nonneg hJ)), fun hne => ?_, fun he => ?_⟩
      · have h1 : Q n (attempt ξ c) = 0 :=
          (ih _).2.1 (by rwa [attempt, Function.update_of_ne hci.symm])
        have h2 : ∀ a, Q n (Chain.moveTo ξ c (S.net.head c a)) = 0 := fun a => by
          refine (ih _).2.1 ?_
          by_cases ho : S.net.head c a = some i
          · rw [ho]
            exact S.move_into ξ i c
          · rwa [S.move_at ξ hci _ ho]
        simp [h1, h2]
      have hact : ∃ j, 0 < actives (Function.update ξ i none j) := he'
      rw [Function.iterate_succ_apply', S.wstep_of_active _ _ _ hact,
        ENNReal.ofReal_add (mul_nonneg hs0 hA) (mul_nonneg hs1 (Finset.sum_nonneg hJ)),
        ENNReal.ofReal_mul hs0, ENNReal.ofReal_mul hs1, ENNReal.ofReal_sum_of_nonneg hJ]
      change ENNReal.ofReal (S.s c) * _ + ENNReal.ofReal (1 - S.s c) * _ = _
      congr 1
      · rw [S.lift_attempt ξ hci, (ih _).2.2]
        rwa [attempt, Function.update_of_ne hci.symm]
      unfold jumpSum
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      change S.net.p c a * S.killW i c a * _ = _
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((S.net.p c).apply_ne_top a)]
      rw [show S.killW i c a = if S.net.head c a = some i then 0 else 1 from rfl]
      by_cases ho : S.net.head c a = some i
      · have h0 : Q n (Chain.moveTo ξ c (S.net.head c a)) = 0 := by
          refine (ih _).2.1 ?_
          rw [ho]
          exact S.move_into ξ i c
        rw [ite_eq_left ho, h0]
        simp
      · have h0 : Chain.moveTo ξ c (S.net.head c a) i = some 0 := by
          rw [S.move_at ξ hci _ ho, he]
        rw [ite_eq_right ho, mul_one, S.lift_move ξ hci _ ho, (ih _).2.2 h0]
  have hmono : Monotone fun n => (S.wstep (S.killW i))^[n] h (Function.update ζ i none) := by
    have h1 : h ≤ S.wstep (S.killW i) h := by
      intro ξ
      by_cases hs : Stable ξ
      · rw [S.wstep_of_stable _ _ _ hs]
      · simp [hh, hs]
    exact fun m n hmn => (S.wstep_mono (S.killW i)).monotone_iterate_of_le_map h1 hmn _
  have hlim : Tendsto (fun n => Q n ζ) atTop (𝓝 (stab N U g ζ)) :=
    anyOrder S.V N hN U p hp g ζ
  refine tendsto_nhds_unique (tendsto_atTop_iSup hmono) ?_
  refine (ENNReal.tendsto_ofReal hlim).congr fun n => ?_
  exact ((key n ζ).2.2 hζ).symm

/-- The configuration of the forced experiment in `start` form. -/
lemma start_forced (i : S.V) (x : S.V → Bool) (hx : x i = true) (a : S.A i)
    (ha : S.net.head i a ≠ some i) :
    S.start x (fun k => if k ≠ i ∧ S.net.head i a = some k then 1 else 0)
      = Function.update (S.forcedState i x a) i none ∧ S.forcedState i x a i = some 0 := by
  have h0 : emptyAt i (ofPattern x) i = some 0 := by simp [emptyAt]
  unfold forcedState
  cases ho : S.net.head i a with
  | none =>
    refine ⟨funext fun k => ?_, h0⟩
    rcases eq_or_ne k i with rfl | hk
    · simp [start, hx]
    · simp [start, emptyAt, ofPattern, Function.update_of_ne hk]
  | some j =>
    have hj : j ≠ i := fun e => ha (e ▸ ho)
    refine ⟨funext fun k => ?_, ?_⟩
    swap
    · simp only [Option.elim_some, addParticle, Function.update_of_ne hj.symm, h0]
    rcases eq_or_ne k i with rfl | hk
    · simp [start, hx]
    rcases eq_or_ne k j with rfl | hkj
    · cases h : x k <;>
        simp [start, addParticle, emptyAt, ofPattern, arrive, hk, h]
    · simp [start, addParticle, emptyAt, ofPattern, Function.update_of_ne hk,
        Function.update_of_ne hkj, hkj.symm]

end Sys
end ArwLower
