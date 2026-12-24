/-
The finite chain side of `ColumnIsMop`. Every pattern of sleepers has positive probability in the
stationary law, the column `piCol` is that law, the weighted chain with weight zero on the letters
into `i` is the stabilization which avoids `i` in the network with the held site, and the projection
at `i` is written out on a pattern.
-/
import Hyperuniformity.Weight
import Hyperuniformity.ForcedChain
import ArwMonotonicity.Projection

open Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-! ### Every pattern has positive probability -/

/-- There is a path of the walk from `v` which ends in the sink. -/
private inductive ToSink : S.V → Prop
  | leak (v : S.V) : ∑ j, S.net.P v j < 1 → ToSink v
  | step (v w : S.V) : 0 < S.net.P v w → ToSink w → ToSink v

private lemma toSink (v : S.V) : S.ToSink v := by
  by_contra hv
  have hN := S.chainData_admissible
  have key : ∀ n u, ¬ S.ToSink u → ∑ j, (S.net.P ^ n) u j = 1 := by
    intro n
    induction n with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      intro u hu
      have h1 : ∑ k, S.net.P u k = 1 :=
        le_antisymm (hN.row_le_one u) (not_lt.1 fun h => hu (.leak u h))
      simp only [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      refine (Finset.sum_congr rfl fun k _ => ?_).trans h1
      rcases eq_or_lt_of_le (show 0 ≤ S.net.P u k from hN.nonneg u k) with h | h
      · rw [← h, zero_mul]
      · rw [ih k fun hk => hu (.step u k h hk), mul_one]
  have h : Tendsto (fun n => ∑ j, (S.net.P ^ n) v j) atTop (𝓝 (∑ _j : S.V, (0 : ℝ))) :=
    tendsto_finsetSum _ fun j _ => ((continuous_id.matrix_elem v j).tendsto _).comp S.transient
  simp only [key _ v hv, Finset.sum_const_zero] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- A move of positive probability to a state of positive weight gives positive weight. -/
private lemma pos_of_move (x : S.V → Bool) (η : Conf S.V) (v : S.V) (ha : 0 < actives (η v)) :
    let G := stab S.chainData Finset.univ (atPat x)
    (0 < G (attempt η v) → 0 < G η) ∧ (∀ j, 0 < S.net.P v j → 0 < G (jump η v j) → 0 < G η) ∧
      (∑ j, S.net.P v j < 1 → 0 < G (leave η v) → 0 < G η) := by
  intro G
  have hN := S.chainData_admissible
  have hG : ∀ ζ, 0 ≤ G ζ := fun ζ =>
    stab_nonneg hN (fun θ _ => by unfold atPat; split_ifs <;> norm_num) ζ
  have h : S.s v * G (attempt η v) + (1 - S.s v) * (∑ j, S.net.P v j * G (jump η v j)
      + (1 - ∑ j, S.net.P v j) * G (leave η v)) = G η := by
    have := harmonic_stab (W := Finset.univ) hN (atPat x) η v (Finset.mem_univ v) ha
    unfold topple at this
    rwa [S.chainData_sleepProb] at this
  have hs := S.s_pos v
  have hs1 : 0 < 1 - S.s v := sub_pos.2 (S.s_lt v)
  have hrow : 0 ≤ 1 - ∑ j, S.net.P v j := sub_nonneg.2 (hN.row_le_one v)
  have hsum : ∀ j ∈ Finset.univ, 0 ≤ S.net.P v j * G (jump η v j) := fun j _ =>
    mul_nonneg (hN.nonneg v j) (hG _)
  have hjump := Finset.sum_nonneg hsum
  have hleave := mul_nonneg hrow (hG (leave η v))
  refine ⟨fun h0 => ?_, fun j hj h0 => ?_, fun hj h0 => ?_⟩
  · rw [← h]
    exact add_pos_of_pos_of_nonneg (mul_pos hs h0) (mul_nonneg hs1.le (add_nonneg hjump hleave))
  · rw [← h]
    refine add_pos_of_nonneg_of_pos (mul_nonneg hs.le (hG _))
      (mul_pos hs1 (add_pos_of_pos_of_nonneg ?_ hleave))
    exact Finset.sum_pos' hsum ⟨j, Finset.mem_univ j, mul_pos hj h0⟩
  · rw [← h]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le (hG _))
      (mul_pos hs1 (add_pos_of_nonneg_of_pos hjump (mul_pos (sub_pos.2 hj) h0)))

/-- One particle can be walked from `v` to the sink when no site sleeps. -/
private lemma pos_of_walk (x : S.V → Bool) (v : S.V) (hv : S.ToSink v) :
    ∀ η : Conf S.V, (∀ i, η i ≠ none) → ∀ k, η v = some (k + 1) →
      0 < stab S.chainData Finset.univ (atPat x) (Function.update η v (some k)) →
      0 < stab S.chainData Finset.univ (atPat x) η := by
  induction hv with
  | leak v hv =>
    intro η _ k hk h
    refine (S.pos_of_move x η v (by rw [hk]; exact Nat.succ_pos k)).2.2 hv ?_
    have e : leave η v = Function.update η v (some k) := by
      unfold leave
      rw [hk]
      rfl
    rwa [e]
  | step v w hw _ ih =>
    intro η hη k hk h
    refine (S.pos_of_move x η v (by rw [hk]; exact Nat.succ_pos k)).2.1 w hw ?_
    have hwv : w ≠ v := by
      rintro rfl
      exact hw.ne' (S.zeroDiag w)
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (hη w)
    have e : jump η v w = Function.update (Function.update η v (some k)) w (some (m + 1)) := by
      unfold jump leave
      rw [hk, Function.update_of_ne hwv, hm]
      rfl
    rw [e]
    refine ih _ (fun i => ?_) m (Function.update_self _ _ _) ?_
    · rcases eq_or_ne i w with rfl | hi
      · simp
      rw [Function.update_of_ne hi]
      rcases eq_or_ne i v with rfl | hi'
      · simp
      · rw [Function.update_of_ne hi']
        exact hη i
    · rw [Function.update_idem]
      have e' : Function.update (Function.update η v (some k)) w (some m)
          = Function.update η v (some k) := by
        rw [Function.update_eq_self_iff, Function.update_of_ne hwv, hm]
      rwa [e']

private lemma pattern_ofPattern' (x : S.V → Bool) : pattern (ofPattern x) = x := by
  funext k
  cases h : x k <;> simp [pattern, ofPattern, h]

private lemma stableOn_ofPattern (W : Finset S.V) (x : S.V → Bool) : StableOn W (ofPattern x) := by
  intro k _
  cases h : x k <;> simp [ofPattern, actives, h]

/-- Every stable pattern has positive probability when one particle starts at every site. -/
theorem chain_law_pos (x : S.V → Bool) :
    0 < stab S.chainData Finset.univ (atPat x) (fun _ => some 1) := by
  set G := stab S.chainData Finset.univ (atPat x) with hG
  -- the state with one active particle at the sites where `x` is true, and none elsewhere
  set c : Finset S.V → Conf S.V := fun A v => if v ∈ A then some 0 else some 1 with hc
  set T : Finset S.V := Finset.univ.filter fun v => x v = false with hT
  have hempty : ∀ A : Finset S.V, 0 < G (c A) → 0 < G (c ∅) := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact id
    | insert v A hv ih =>
      intro h
      refine ih (S.pos_of_walk x v (S.toSink v) (c A) (fun i => ?_) 0 (by simp [hc, hv]) ?_)
      · simp only [hc]
        split_ifs <;> simp
      have e : Function.update (c A) v (some 0) = c (insert v A) := by
        funext u
        rcases eq_or_ne u v with rfl | hu
        · simp [hc]
        · simp [hc, hu]
      rwa [e]
  set d : Finset S.V → Conf S.V := fun B v => if v ∈ B then none else c T v with hd
  set U : Finset S.V := Finset.univ.filter fun v => x v = true with hU
  have hsleep : ∀ B : Finset S.V, B ⊆ U → 0 < G (d B) → 0 < G (d ∅) := by
    intro B
    induction B using Finset.induction_on with
    | empty => exact fun _ => id
    | insert v B hv ih =>
      intro hsub h
      have hx : x v = true := (Finset.mem_filter.1 (hsub (Finset.mem_insert_self v B))).2
      have h1 : d B v = some 1 := by simp [hd, hc, hT, hv, hx]
      refine ih (fun u hu => hsub (Finset.mem_insert_of_mem hu))
        ((S.pos_of_move x (d B) v (by rw [h1]; exact Nat.one_pos)).1 ?_)
      have e : attempt (d B) v = d (insert v B) := by
        unfold attempt
        rw [h1]
        funext u
        rcases eq_or_ne u v with rfl | hu
        · simp [hd, sleepTry]
        · simp [hd, hu]
      rwa [e]
  have hfull : d U = ofPattern x := by
    funext v
    cases h : x v <;> simp [hd, hc, hU, hT, ofPattern, h]
  have h1 : G (d U) = 1 := by
    rw [hfull, hG, stab_of_stable (S.stableOn_ofPattern _ x), atPat, S.pattern_ofPattern',
      ite_eq_left rfl]
  have h0 : d ∅ = c T := by
    funext v
    simp [hd]
  have h2 := hsleep U subset_rfl (by rw [h1]; exact one_pos)
  rw [h0] at h2
  have h3 := hempty T h2
  have e : c ∅ = fun _ => some 1 := by
    funext v
    simp [hc]
  rwa [e] at h3

/-! ### The network with the held site -/

private lemma liftC_update (ζ : Conf S.V) (v : S.V) (o : Option ℕ) :
    Function.update (S.liftC ζ) (some v) o = S.liftC (Function.update ζ v o) := by
  funext k
  cases k with
  | none => simp [liftC, Function.update_of_ne]
  | some j =>
    rcases eq_or_ne j v with rfl | hj
    · simp [liftC]
    · rw [Function.update_of_ne (by simpa using hj)]
      simp [liftC, Function.update_of_ne hj]

private lemma liftC_attempt (ζ : Conf S.V) (v : S.V) :
    attempt (S.liftC ζ) (some v) = S.liftC (attempt ζ v) :=
  S.liftC_update ζ v _

private lemma liftC_leave (ζ : Conf S.V) (v : S.V) :
    leave (S.liftC ζ) (some v) = S.liftC (leave ζ v) :=
  S.liftC_update ζ v _

private lemma liftC_jump (ζ : Conf S.V) (v j : S.V) :
    jump (S.liftC ζ) (some v) (some j) = S.liftC (jump ζ v j) := by
  unfold jump
  rw [S.liftC_leave]
  exact S.liftC_update (leave ζ v) j _

/-- A sum over the jumps from a site of the network with the held site. -/
private lemma topple_aug_eq (r : ∀ i, S.A i → ℝ≥0∞) (c : S.V) (F : Conf (Option S.V) → ℝ)
    (ξ : Conf (Option S.V)) :
    topple (S.aug r) (some c) F ξ = S.s c * F (attempt ξ (some c))
      + (1 - S.s c) * ((1 - ∑ j, S.wP r c j - S.wSink r c) * F (jump ξ (some c) none)
        + ∑ j, S.wP r c j * F (jump ξ (some c) (some j))
        + S.wSink r c * F (leave ξ (some c))) := by
  have hp : sleepProb (S.aug r) (some c) = S.s c := S.chainData_sleepProb c
  have hrow : 1 - ∑ o, (S.aug r).P (some c) o = S.wSink r c := by
    rw [Fintype.sum_option]
    change 1 - ((1 - ∑ j, S.wP r c j - S.wSink r c) + ∑ j, S.wP r c j) = _
    ring
  unfold topple
  rw [hp, hrow, Fintype.sum_option]
  rfl

private lemma wP_one (v j : S.V) : S.wP (fun _ _ => 1) v j = S.net.P v j := by
  unfold wP Net.P
  simp only [mul_one, Matrix.of_apply]

/-- A sum over the letters at `i`, sorted by where they lead. -/
private lemma sum_letters (i : S.V) (w : S.A i → ℝ) (u : S.V → ℝ) (v : ℝ) :
    ∑ a, w a * (S.net.head i a).elim v u
      = ∑ j, (∑ a, if S.net.head i a = some j then w a else 0) * u j
        + (∑ a, if S.net.head i a = none then w a else 0) * v := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : S.net.head i a with
  | none => simp
  | some k => simp [ite_mul]

private lemma loss_one (v : S.V) :
    1 - ∑ j, S.wP (fun _ _ => 1) v j - S.wSink (fun _ _ => 1) v = 0 := by
  have h := S.sum_letters v (fun a => (S.net.p v a).toReal) (fun _ => 1) 1
  have h1 : ∑ a, (S.net.p v a).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => (S.net.p v).apply_ne_top a,
      ← tsum_fintype (L := .unconditional _), (S.net.p v).tsum_coe, ENNReal.toReal_one]
  have e : ∀ a, (S.net.head v a).elim (1 : ℝ) (fun _ => 1) = 1 := fun a => by
    cases S.net.head v a <;> rfl
  simp only [e, mul_one, h1] at h
  unfold wP wSink
  simp only [mul_one]
  linarith

/-- The column `piCol` is the law of the finite chain started with every site active. -/
theorem piCol_eq_law (hA : AugAdmissible) (x : S.V → Bool) :
    S.piCol x = stab S.chainData Finset.univ (atPat x) (fun _ => some 1) := by
  have hN1 : Admissible (S.aug fun _ _ => 1) := hA S _ fun _ _ => le_rfl
  set F := stab (S.aug fun _ _ => 1) S.onV (S.ind x) with hF
  have harm : HarmonicOn S.chainData Finset.univ fun ζ => F (S.liftC ζ) := by
    intro ζ v _ ha
    have h := harmonic_stab (W := S.onV) hN1 (S.ind x) (S.liftC ζ) (some v)
      (by simp [onV]) ha
    rw [← hF, S.topple_aug_eq, S.loss_one, zero_mul, zero_add] at h
    have hw : S.wSink (fun _ _ => 1) v = 1 - ∑ j, S.net.P v j := by
      have := S.loss_one v
      simp only [S.wP_one] at this
      linarith
    simp only [S.wP_one, hw, S.liftC_attempt, S.liftC_leave, S.liftC_jump] at h
    unfold topple
    rw [S.chainData_sleepProb]
    exact h
  have hbd : ∀ ζ, StableOn Finset.univ ζ → F (S.liftC ζ) = atPat x ζ := by
    intro ζ hζ
    have hs : StableOn S.onV (S.liftC ζ) := by
      intro k hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hk
      exact hζ j (Finset.mem_univ j)
    have h0 : S.liftC ζ none = some 0 := rfl
    have hp : pattern (fun j => S.liftC ζ (some j)) = pattern ζ := rfl
    rw [hF, stab_of_stable hs, ind, atPat]
    simp only [h0, hp, true_and]
  have e := stabUnique S.V S.chainData S.chainData_admissible Finset.univ _ _ harm hbd
  exact congrFun e fun _ => some 1

/-! ### Weight zero on the letters into `i` -/

/-- The stabilization of the sites other than `i` which keeps `i` and the held site empty. -/
noncomputable def killedTest (r : ∀ i, S.A i → ℝ≥0∞) (i : S.V) (η : S.V → Bool) :
    Conf (Option S.V) → ℝ :=
  avoid (S.aug r) (S.onV.erase (some i)) (insert (some i) S.cem) (S.ind η)

lemma killedTest_nonneg (hA : AugAdmissible) (r : ∀ i, S.A i → ℝ≥0∞) (hr : ∀ i a, r i a ≤ 1)
    (i : S.V) (η : S.V → Bool) (ζ : Conf (Option S.V)) : 0 ≤ S.killedTest r i η ζ := by
  refine stab_nonneg (hA S r hr) (fun θ _ => ?_) ζ
  unfold ind
  split_ifs <;> norm_num

private lemma none_notMem (i : S.V) : (none : Option S.V) ∉ S.onV.erase (some i) := by
  simp [onV]

private lemma none_mem (i : S.V) : (none : Option S.V) ∈ insert (some i) S.cem := by
  simp [cem]

lemma killedTest_of_true (hA : AugAdmissible) (r : ∀ i, S.A i → ℝ≥0∞) (hr : ∀ i a, r i a ≤ 1)
    (i : S.V) (η : S.V → Bool) (hη : η i = true) (ζ : Conf (Option S.V)) :
    S.killedTest r i η ζ = 0 := by
  unfold killedTest avoid
  rw [stab_congr (g := fun _ => 0) (fun θ _ => ?_), stab_const (hA S r hr)]
  split_ifs with h
  swap
  · rfl
  unfold ind
  refine ite_eq_right fun ⟨_, hp⟩ => ?_
  have h1 := congrFun hp i
  simp [pattern, h (some i) (Finset.mem_insert_self _ _), hη] at h1

/-- With weight zero on the letters into `i`, the weighted chain started with a sleeper at `i` is
the stabilization in the network with the held site which keeps `i` empty. -/
theorem wlaw_column (hA : AugAdmissible) (hC : CemeteryLaw) (r : ∀ i, S.A i → ℝ≥0∞)
    (hr : ∀ i a, r i a ≤ 1) (i : S.V) (η : S.V → Bool) (hη : η i = false) (ζ : Conf S.V)
    (hζ : ζ i = some 0) :
    S.wlaw (fun k a => S.killW i k a * r k a) (Function.update ζ i none)
        (Function.update η i true)
      = ENNReal.ofReal (S.killedTest r i η (S.liftC ζ)) := by
  set r' : ∀ k, S.A k → ℝ≥0∞ := fun k a => S.killW i k a * r k a with hr'
  have hr'1 : ∀ k a, r' k a ≤ 1 := fun k a => mul_le_one' (S.killW_le_one i k a) (hr k a)
  have hN := hA S r hr
  have hN' := hA S r' hr'1
  set y := Function.update η i true with hy
  set F := stab (S.aug r') S.onV (S.ind y) with hF
  rw [hC S r' hr'1]
  refine congrArg _ ?_
  -- the held site never loses a particle
  have hheld : ∀ θ : Conf (Option S.V), θ none ≠ some 0 → F θ = 0 := by
    intro θ hθ
    have e : F = avoid (S.aug r') S.onV {none} (S.ind y) := by
      rw [hF]
      unfold avoid
      refine congrArg _ (funext fun ξ => ?_)
      split_ifs with h
      · rfl
      unfold ind
      exact ite_eq_right fun c => h fun d hd => by rw [Finset.mem_singleton.1 hd]; exact c.1
    rw [e]
    exact avoid_eq_zero hN' _ (Finset.mem_singleton_self _) (by simp [onV]) hθ
  set H : Conf (Option S.V) → ℝ :=
    fun ξ => if ξ (some i) = some 0 then F (Function.update ξ (some i) none) else 0 with hH
  have harm : HarmonicOn (S.aug r) (S.onV.erase (some i)) H := by
    intro ξ k hk ha
    obtain ⟨hki, hkV⟩ := Finset.mem_erase.1 hk
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hkV
    change topple (S.aug r) (some c) H ξ = H ξ
    have hci : c ≠ i := fun e => hki (by rw [e]; rfl)
    have hsome : (some i : Option S.V) ≠ some c := by simpa using hci.symm
    have hleave : leave ξ (some c) (some i) = ξ (some i) := Function.update_of_ne hsome _ _
    have hatt : attempt ξ (some c) (some i) = ξ (some i) := Function.update_of_ne hsome _ _
    have hjump : ∀ o : Option S.V, o ≠ some i → jump ξ (some c) o (some i) = ξ (some i) :=
      fun o ho => (Function.update_of_ne ho.symm _ _).trans hleave
    have hinto : jump ξ (some c) (some i) (some i) ≠ some 0 := by
      unfold jump
      rw [Function.update_self]
      exact arrive_ne_empty _
    have hzero : H (jump ξ (some c) (some i)) = 0 := ite_eq_right hinto
    have hnone : (none : Option S.V) ≠ some i := nofun
    rw [S.topple_aug_eq]
    by_cases hi : ξ (some i) = some 0
    swap
    · have h0 : H ξ = 0 := ite_eq_right hi
      have h1 : H (attempt ξ (some c)) = 0 := ite_eq_right (by rwa [hatt])
      have h2 : H (leave ξ (some c)) = 0 := ite_eq_right (by rwa [hleave])
      have h3 : ∀ o, H (jump ξ (some c) o) = 0 := by
        intro o
        rcases eq_or_ne o (some i) with rfl | ho
        · exact hzero
        · exact ite_eq_right (by rwa [hjump o ho])
      simp [h0, h1, h2, h3]
    set ξ' := Function.update ξ (some i) none with hξ'
    have hval : H ξ = F ξ' := ite_eq_left hi
    have hact : 0 < actives (ξ' (some c)) := by
      rwa [hξ', Function.update_of_ne hsome.symm]
    have h := harmonic_stab (W := S.onV) hN' (S.ind y) ξ' (some c) (by simp [onV]) hact
    rw [← hF, S.topple_aug_eq] at h
    have hcomm : ∀ (φ : Option S.V) (a b : Option ℕ) (θ : Conf (Option S.V)), φ ≠ some i →
        Function.update (Function.update θ φ a) (some i) b
          = Function.update (Function.update θ (some i) b) φ a :=
      fun φ a b θ hφ => Function.update_comm hφ _ _ _
    have hsame : ∀ φ : Option S.V, φ ≠ some i → ξ' φ = ξ φ := fun φ hφ =>
      Function.update_of_ne hφ _ _
    have hA1 : H (attempt ξ (some c)) = F (attempt ξ' (some c)) := by
      refine (ite_eq_left (by rwa [hatt])).trans (congrArg F ?_)
      unfold attempt
      rw [hsame _ hsome.symm, hcomm _ _ _ _ hsome.symm]
    have hL : leave ξ' (some c) = Function.update (leave ξ (some c)) (some i) none := by
      unfold leave
      rw [hsame _ hsome.symm, hcomm _ _ _ _ hsome.symm]
    have hA2 : H (leave ξ (some c)) = F (leave ξ' (some c)) := by
      refine (ite_eq_left (by rwa [hleave])).trans (congrArg F hL.symm)
    have hA3 : ∀ o : Option S.V, o ≠ some i → H (jump ξ (some c) o) = F (jump ξ' (some c) o) := by
      intro o ho
      refine (ite_eq_left (by rwa [hjump o ho])).trans (congrArg F ?_)
      have e : leave ξ' (some c) o = leave ξ (some c) o := by
        rw [hL]
        exact Function.update_of_ne ho _ _
      unfold jump
      rw [e, hL, hcomm _ _ _ _ ho]
    have hheld' : F (jump ξ' (some c) none) = 0 := by
      refine hheld _ ?_
      unfold jump
      rw [Function.update_self]
      exact arrive_ne_empty _
    have hP : ∀ j, S.wP r c j * H (jump ξ (some c) (some j))
        = S.wP r' c j * F (jump ξ' (some c) (some j)) := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · have h0 : S.wP r' c j = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          split_ifs with ha'
          · simp [hr', killW, ha']
          · rfl
        rw [hzero, h0, mul_zero, zero_mul]
      have h1 : S.wP r' c j = S.wP r c j := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with ha'
        · simp [hr', killW, ha', hj]
        · rfl
      rw [h1, hA3 _ (by simpa using hj)]
    have hQ : S.wSink r' c = S.wSink r c := by
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with ha'
      · simp [hr', killW, ha']
      · rfl
    rw [hval, hA1, hA2, hA3 none hnone, hheld', Finset.sum_congr rfl fun j _ => hP j, ← hQ]
    rw [hheld', mul_zero] at h
    rwa [mul_zero]
  have hbd : ∀ ξ, StableOn (S.onV.erase (some i)) ξ →
      H ξ = if ∀ d ∈ insert (some i) S.cem, ξ d = some 0 then S.ind η ξ else 0 := by
    intro ξ hξ
    by_cases hi : ξ (some i) = some 0
    swap
    · rw [ite_eq_right fun c => hi (c _ (Finset.mem_insert_self _ _))]
      exact ite_eq_right hi
    set ξ' := Function.update ξ (some i) none with hξ'
    have hs : StableOn S.onV ξ' := by
      intro k hk
      rcases eq_or_ne k (some i) with rfl | hki
      · simp [hξ', actives]
      · rw [hξ', Function.update_of_ne hki]
        exact hξ k (Finset.mem_erase.2 ⟨hki, hk⟩)
    have h0 : ξ' none = ξ none := Function.update_of_ne (by simp) _ _
    have hp : pattern (fun j => ξ' (some j)) = y ↔ pattern (fun j => ξ (some j)) = η := by
      have e : pattern (fun j => ξ' (some j))
          = Function.update (pattern fun j => ξ (some j)) i true := by
        funext k
        rcases eq_or_ne k i with rfl | hk
        · simp [pattern, hξ']
        · simp [pattern, hξ', hk]
      have hat : pattern (fun j => ξ (some j)) i = false := by simp [pattern, hi]
      rw [e, hy]
      constructor
      · intro h
        funext k
        rcases eq_or_ne k i with rfl | hk
        · rw [hat, hη]
        · simpa [Function.update_of_ne hk] using congrFun h k
      · intro h
        rw [h]
    have hD : (∀ d ∈ insert (some i) S.cem, ξ d = some 0) ↔ ξ none = some 0 := by
      simp [cem, hi]
    change (if ξ (some i) = some 0 then F ξ' else 0) = _
    rw [ite_eq_left hi, hF, stab_of_stable hs]
    unfold ind
    simp only [h0, hp, hD]
    by_cases hn : ξ none = some 0 <;> simp [hn]
  have e := stabUnique (Option S.V) (S.aug r) hN _ _ _ harm hbd
  have h := congrFun e (S.liftC ζ)
  have hl : S.liftC (Function.update ζ i none) = Function.update (S.liftC ζ) (some i) none :=
    (S.liftC_update ζ i none).symm
  have hi : S.liftC ζ (some i) = some 0 := hζ
  rw [hl]
  change H (S.liftC ζ) = S.killedTest r i η (S.liftC ζ) at h
  rw [← h]
  exact (ite_eq_left hi).symm

/-! ### The projection at `i` on a pattern -/

/-- `s_i Q_i` on the test of `η`, at the pattern `x`. -/
theorem proj_column (hA : AugAdmissible) (r : ∀ i, S.A i → ℝ≥0∞) (hr : ∀ i a, r i a ≤ 1)
    (i : S.V) (η x : S.V → Bool) :
    proj (S.aug r) S.onV S.cem (some i) (S.ind η) (S.liftC (ofPattern x))
      = if x i = true then
          -((1 - S.s i) / S.s i) * ∑ a, (S.net.p i a * r i a).toReal *
            S.killedTest r i η (S.liftC (S.forcedState i x a))
        else if x = η then 1 else 0 := by
  have hN := hA S r hr
  have hp : sleepProb (S.aug r) (some i) = S.s i := S.chainData_sleepProb i
  set F := S.killedTest r i η with hF
  cases h : x i
  · have he : S.liftC (ofPattern x) (some i) = some 0 := by simp [liftC, ofPattern, h]
    have hs : StableOn (S.onV.erase (some i)) (S.liftC (ofPattern x)) := by
      intro k hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_erase.1 hk).2
      exact S.stableOn_ofPattern Finset.univ x j (Finset.mem_univ j)
    have hD : ∀ d ∈ insert (some i) S.cem, S.liftC (ofPattern x) d = some 0 := by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact he
      · rw [Finset.mem_singleton.1 hd]
        rfl
    have h0 : S.liftC (ofPattern x) none = some 0 := rfl
    have hpat : pattern (fun j => S.liftC (ofPattern x) (some j)) = x := S.pattern_ofPattern' x
    unfold proj
    rw [ite_eq_left he]
    unfold avoid
    rw [stab_of_stable hs, ite_eq_left hD]
    unfold ind
    simp only [h0, hpat, true_and, Bool.false_eq_true, ite_false]
  · have he : S.liftC (ofPattern x) (some i) = none := by simp [liftC, ofPattern, h]
    have hξ : emptyAt (some i) (S.liftC (ofPattern x)) = S.liftC (emptyAt i (ofPattern x)) :=
      S.liftC_update _ _ _
    set ζ := emptyAt i (ofPattern x) with hζ
    unfold proj
    rw [ite_eq_right (by rw [he]; simp), ite_eq_left he, hp, ite_eq_left rfl]
    refine congrArg _ ?_
    change sendOut (S.aug r) (some i) F (emptyAt (some i) (S.liftC (ofPattern x))) = _
    have hrow : 1 - ∑ o, (S.aug r).P (some i) o = S.wSink r i := by
      rw [Fintype.sum_option]
      change 1 - ((1 - ∑ j, S.wP r i j - S.wSink r i) + ∑ j, S.wP r i j) = _
      ring
    have hheld : F (addParticle (S.liftC ζ) none) = 0 := by
      rw [hF]
      refine avoid_eq_zero hN _ (S.none_mem i) (S.none_notMem i) ?_
      unfold addParticle
      rw [Function.update_self]
      exact arrive_ne_empty _
    have hadd : ∀ j, addParticle (S.liftC ζ) (some j) = S.liftC (addParticle ζ j) :=
      fun j => S.liftC_update ζ j _
    have hfs : ∀ a, F (S.liftC (S.forcedState i x a))
        = (S.net.head i a).elim (F (S.liftC ζ)) fun j => F (S.liftC (addParticle ζ j)) := by
      intro a
      unfold forcedState
      cases S.net.head i a <;> rfl
    unfold sendOut
    rw [hξ, hrow, Fintype.sum_option, hheld, mul_zero, zero_add]
    simp only [hadd, hfs]
    rw [S.sum_letters i (fun a => (S.net.p i a * r i a).toReal)]
    rfl

end Sys
end ArwLower
