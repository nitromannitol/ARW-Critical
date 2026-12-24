/-
The critical density is the zero of `A_h` near `s` (lines 130-132). Below `s - ρ` each visit has
less than one child in the mean; near `s` the sign of `γ - 1` decides.
-/
import LongRange.Tree.CritCount
import LongRange.Tree.TreeStatePiece
import LongRange.Tree.OperatorPiece
import LongRange.Tree.OrderPiece
import LongRange.Tree.RealOps
import LongRange.WalkMassPiece

namespace ArwLongrange
namespace StageB

open TreeVisits OrderAux ArwMonotonicity

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s r : ℝ}

/-! ## One visit at real parameters -/

lemma visitW_mono' (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (L : (ℕ → TCell G) → ℕ → G → Option Bool) (m : ℕ)
    {g g' : (ℕ → TCell G) → ℝ} (hg : IsBdd g) (hg' : IsBdd g') (hle : ∀ t, g t ≤ g' t)
    (t : ℕ → TCell G) : visitW L P s r 1 m g t ≤ visitW L P s r 1 m g' t := by
  have hp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  unfold visitW
  split_ifs
  swap
  · exact hle t
  refine Summable.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (sub_nonneg.1 ?_) (hP0 x))
    (summable_visit hP0 hP hg m t _) (summable_visit hP0 hP hg' m t _)
  rw [← oldSum_sub]
  refine oldSum_nonneg hr _ fun a n => ?_
  rw [← emitSum_sub]
  exact emitSum_nonneg hs hp a fun b k => sub_nonneg.2 (hle _)

lemma visitsW_mono' (hP0 : ∀ x, 0 ≤ P x) (hP : HasSum P 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (L : (ℕ → TCell G) → ℕ → G → Option Bool) (l : List ℕ)
    {g g' : (ℕ → TCell G) → ℝ} (hg : IsBdd g) (hg' : IsBdd g') (hle : ∀ t, g t ≤ g' t)
    (t : ℕ → TCell G) : visitsW L P s r 1 l g t ≤ visitsW L P s r 1 l g' t := by
  induction l generalizing t with
  | nil => exact hle t
  | cons m l ih =>
    exact visitW_mono' hP0 hP hs hr L m (isBdd_visitsW hP0 hP hg l)
      (isBdd_visitsW hP0 hP hg' l) ih t

lemma visitsW_smul (L : (ℕ → TCell G) → ℕ → G → Option Bool) (l : List ℕ) (c : ℝ)
    (g : (ℕ → TCell G) → ℝ) (t : ℕ → TCell G) :
    visitsW L P s r 1 l (fun u => c * g u) t = c * visitsW L P s r 1 l g t := by
  induction l generalizing t with
  | nil => rfl
  | cons m l ih =>
    have e : visitsW L P s r 1 l (fun u => c * g u) = fun u => c * visitsW L P s r 1 l g u :=
      funext ih
    simp only [visitsW, e, visitW]
    split_ifs
    swap
    · rfl
    rw [← tsum_mul_left]
    refine tsum_congr fun x => ?_
    have h1 : ∀ (a : Bool) (g₁ : Bool → Fin 3 → ℝ),
        emitSum s 1 a (fun b k => c * g₁ b k) = c * emitSum s 1 a g₁ := by
      intro a g₁
      simp only [emitSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∀ (o : Option Bool) (g₁ : Bool → Bool → ℝ),
        oldSum r o (fun a n => c * g₁ a n) = c * oldSum r o g₁ := by
      intro o g₁
      cases o <;> simp only [oldSum]
      ring
    simp only [h1, h2]
    ring

/-! ## The number of earlier vertices which a visit can find -/

/-- The vertices before `m` under the ancestor `h` generations up. -/
def readSet (h m : ℕ) : Finset ℕ := (Finset.range m).filter (Under (max 1 (m / 2 ^ h)))

lemma card_readSet (h m : ℕ) : (readSet h m).card ≤ 2 ^ (h + 1) := by
  set a := max 1 (m / 2 ^ h) with ha
  have hsub : readSet h m
      ⊆ (Finset.range (h + 1)).biUnion fun k => Finset.Ico (a * 2 ^ k) (a * 2 ^ k + 2 ^ k) := by
    intro j hj
    rw [readSet, Finset.mem_filter, Finset.mem_range, ← ha] at hj
    obtain ⟨hjm, hu⟩ := hj
    unfold Under at hu
    set k := Nat.log2 j - Nat.log2 a with hk
    have hd := Nat.div_add_mod j (2 ^ k)
    have hm := Nat.mod_lt j (Nat.two_pow_pos k)
    rw [hu, mul_comm] at hd
    have hm2 : m < (a + 1) * 2 ^ h := by
      have h1 : m / 2 ^ h < a + 1 := by omega
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).1 h1
    have hkh : k ≤ h := by
      by_contra hc
      have h1 : 2 ^ (h + 1) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
      have h2 : (a + 1) * 2 ^ h ≤ a * 2 ^ (h + 1) := by
        rw [pow_succ, mul_comm (2 ^ h), ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      have h3 := Nat.mul_le_mul_left a h1
      omega
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 (by omega),
      Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left]
  exact (Nat.geomSum_lt le_rfl fun k hk => Finset.mem_range.1 hk).le

/-- The probability that the step leads to the site of an earlier vertex which is read. -/
lemma tsum_found (hP : IsStepLaw P δ) (h : ℕ) (t : ℕ → TCell G) (m : ℕ) (y : G) (c : ℝ) :
    ∑' x : G, P x * (c + if (lastBitBack h t m (y + x)).isSome then 1 else 0)
      ≤ c + δ * 2 ^ (h + 1) := by
  have hδ : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  set S := (readSet h m).image fun j => posOf t j - y with hS
  have hmem : ∀ x, (lastBitBack h t m (y + x)).isSome → x ∈ S := by
    intro x hx
    unfold lastBitBack at hx
    rw [Option.isSome_map, List.find?_isSome] at hx
    obtain ⟨j, hj, hj'⟩ := hx
    rw [List.mem_reverse, List.mem_range] at hj
    have hj2 := of_decide_eq_true hj'
    refine Finset.mem_image.2 ⟨j, ?_, by rw [hj2.2.1, add_sub_cancel_left]⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hj2.2.2⟩
  have h1 : HasSum (fun x => P x * c + if x ∈ S then P x else 0) (c + ∑ x ∈ S, P x) := by
    refine HasSum.add (by simpa using hP.2.1.mul_right c) ?_
    have := hasSum_sum_of_ne_finset_zero (s := S) (f := fun x => if x ∈ S then P x else 0)
      (L := SummationFilter.unconditional G) fun x hx => ite_eq_right hx
    rwa [Finset.sum_congr rfl fun x hx => ite_eq_left hx] at this
  have h2 : ∀ x, P x * (c + if (lastBitBack h t m (y + x)).isSome then 1 else 0)
      ≤ P x * c + if x ∈ S then P x else 0 := by
    intro x
    rw [mul_add]
    refine add_le_add le_rfl ?_
    by_cases hx : (lastBitBack h t m (y + x)).isSome
    · rw [ite_eq_left hx, ite_eq_left (hmem x hx), mul_one]
    · rw [ite_eq_right hx, mul_zero]
      split_ifs
      exacts [hP.1 x, le_rfl]
  have h3 : ∑ x ∈ S, P x ≤ δ * 2 ^ (h + 1) := by
    refine (Finset.sum_le_card_nsmul S P δ fun x _ => hP.2.2 x).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hδ
    exact_mod_cast Finset.card_image_le.trans (card_readSet h m)
  by_cases hsum : Summable fun x => P x * (c + if (lastBitBack h t m (y + x)).isSome then 1 else 0)
  · exact (Summable.tsum_le_tsum h2 hsum h1.summable).trans
      (h1.tsum_eq.le.trans (add_le_add le_rfl h3))
  · refine absurd (Summable.of_norm_bounded (hP.2.1.summable.mul_right (|c| + 1)) fun x => ?_) hsum
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.1 x)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (hP.1 x)
    split_ifs <;> simp

/-! ## Below `s`: less than one child in the mean -/

/-- The number of children of `v`, if it is there. -/
def kidsAt (v : ℕ) (T : ℕ → TCell G) : ℝ := if Present T v then ((T v).kids : ℕ) else 0

/-- `1` if `v` is there. -/
def hereAt (v : ℕ) (T : ℕ → TCell G) : ℝ := if Present T v then 1 else 0

lemma isBdd_kidsAt (v : ℕ) : IsBdd (kidsAt (G := G) v) := by
  refine ⟨2, fun T => ?_⟩
  have := (T v).kids.isLt
  unfold kidsAt
  split_ifs
  · rw [Real.norm_natCast]
    exact_mod_cast (by omega : ((T v).kids : ℕ) ≤ 2)
  · simp

lemma isBdd_hereAt (v : ℕ) : IsBdd (hereAt (G := G) v) :=
  ⟨1, fun T => by unfold hereAt; split_ifs <;> simp⟩

lemma present_keep {t u : ℕ → TCell G} {m v : ℕ} (hv : v < 2 ^ (m + 1)) (l : List ℕ)
    (hl : ∀ i ∈ l, 2 ^ m ≤ i) (e : ∀ i ∉ l, u i = t i) : Present u v ↔ Present t v := by
  refine present_congr fun i hi => e i fun hc => ?_
  have := hl i hc
  rw [pow_succ] at hv
  omega

lemma expect_kids (hr : r ∈ Set.Icc (0 : ℝ) 1) (v : ℕ) (o : Option Bool)
    (t : ℕ → TCell G) (x : G) :
    (oldSum r o fun a n => emitSum s 1 a fun b k =>
        kidsAt v (Function.update t v ⟨x, b, n, k⟩))
      ≤ if Present t v then (1 - s + r) + (if o.isSome then 1 else 0) else 0 := by
  have hpres : ∀ c : TCell G, Present (Function.update t v c) v ↔ Present t v := fun c => by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · exact iff_of_false (fun h => by have := h.1; omega) (fun h => by have := h.1; omega)
    · exact present_update t c (by omega)
  simp only [kidsAt, hpres, Function.update_self]
  split_ifs with hp ho
  rotate_left 2
  · cases o <;> simp [oldSum, emitSum]
  all_goals
    have e : ∀ a : Bool, emitSum s 1 a (fun _ k => ((k : ℕ) : ℝ)) = 1 - s + a.toNat := by
      intro a
      cases a <;> (simp [emitSum, bern, binw, Fin.sum_univ_three]; try ring)
    simp only [e]
    cases o with
    | none => simp_all [oldSum]; try linarith
    | some a =>
      cases a <;> simp_all [oldSum] <;> linarith [hr.1]

lemma visit_kids (hP : IsStepLaw P δ) (_hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h v : ℕ) (_hv : 1 ≤ v) (t : ℕ → TCell G) :
    visitW (lastBitBack h) P s r 1 v (kidsAt v) t
      ≤ (1 - s + r + δ * 2 ^ (h + 1)) * hereAt v t := by
  unfold visitW hereAt
  split_ifs with hp
  swap
  · simp [kidsAt, hp]
  rw [mul_one]
  refine le_trans ?_ (tsum_found hP h t v (posOf t (v / 2)) (1 - s + r))
  have hle : ∀ x, P x * (oldSum r (lastBitBack h t v (posOf t (v / 2) + x)) fun a n =>
      emitSum s 1 a fun b k => kidsAt v (Function.update t v ⟨x, b, n, k⟩))
        ≤ P x * ((1 - s + r)
          + if (lastBitBack h t v (posOf t (v / 2) + x)).isSome then 1 else 0) := fun x =>
    mul_le_mul_of_nonneg_left
      ((expect_kids hr v _ t x).trans_eq (ite_eq_left hp)) (hP.1 x)
  refine Summable.tsum_le_tsum hle
    (summable_visit (𝕜 := ℝ) hP.1 hP.2.1 (isBdd_kidsAt v) v t _)
    (Summable.of_norm_bounded (hP.2.1.summable.mul_right (|1 - s + r| + 1)) fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.1 x)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (hP.1 x)
  split_ifs <;> simp

/-- The visits of one depth give at most `q` children for each vertex. -/
lemma block_le (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h m : ℕ) (t : ℕ → TCell G) :
    visitsW (lastBitBack h) P s r 1 (List.range' (2 ^ m) (2 ^ m))
        (fun T => ∑ v ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), kidsAt v T) t
      ≤ (1 - s + r + δ * 2 ^ (h + 1))
        * ∑ v ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), hereAt v t := by
  set q := 1 - s + r + δ * 2 ^ (h + 1) with hq
  rw [visitsW_sum hP.1 hP.2.1 (Finset.Ico (2 ^ m) (2 ^ (m + 1))) (g := kidsAt)
    (fun v _ => isBdd_kidsAt v), Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [Finset.mem_Ico] at hv
  have hv1 : 1 ≤ v := Nat.one_le_two_pow.trans hv.1
  have hmem : v ∈ List.range' (2 ^ m) (2 ^ m) := by
    rw [List.mem_range'_1]
    exact ⟨hv.1, by rw [pow_succ] at hv; omega⟩
  obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hmem
  have hnd : (l₁ ++ v :: l₂).Nodup := e ▸ List.nodup_range'
  have hge : ∀ i ∈ l₁ ++ v :: l₂, 2 ^ m ≤ i := fun i hi => by
    rw [← e, List.mem_range'_1] at hi
    exact hi.1
  have hv2 : v ∉ l₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hv3 : v ∉ l₁ := fun hc => (List.nodup_append.1 hnd).2.2 v hc v List.mem_cons_self rfl
  rw [e, visitsW_append]
  have h2 : visitsW (lastBitBack h) P s r 1 l₂ (kidsAt v) = kidsAt (G := G) v := by
    funext u
    refine visitsW_of_const hP.2.1 l₂ u _ fun u' hu => ?_
    have hp := present_keep (m := m) hv.2 l₂
      (fun i hi => hge i (List.mem_append_right _ (List.mem_cons_of_mem _ hi))) hu
    simp only [kidsAt, hp, hu v hv2]
  simp only [visitsW, h2]
  refine (visitsW_mono' hP.1 hP.2.1 hs hr _ l₁ (isBdd_visitW hP.1 hP.2.1 (isBdd_kidsAt v) v)
    (g' := fun u => q * hereAt v u) ?_ (visit_kids hP hs hr h v hv1) t).trans_eq ?_
  · obtain ⟨B, hB⟩ := isBdd_hereAt (G := G) v
    exact ⟨‖q‖ * B, fun u => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hB u) (norm_nonneg _))⟩
  refine visitsW_of_const hP.2.1 l₁ t _ fun u' hu => ?_
  have hp := present_keep (m := m) hv.2 l₁
    (fun i hi => hge i (List.mem_append_left _ hi)) hu
  simp only [hereAt, hp]

/-- The number of vertices of depth `m` which are there. -/
def atDepth (m : ℕ) (T : ℕ → TCell G) : ℝ :=
  (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (Present T)).card : ℝ)

lemma atDepth_eq (m : ℕ) (T : ℕ → TCell G) :
    atDepth m T = ∑ v ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), hereAt v T := by
  unfold atDepth hereAt
  rw [Finset.sum_boole]

lemma atDepth_succ (m : ℕ) (T : ℕ → TCell G) :
    atDepth (m + 1) T = ∑ v ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), kidsAt v T := by
  rw [atDepth_eq, sum_depth_succ]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv1 : 1 ≤ v := Nat.one_le_two_pow.trans (Finset.mem_Ico.1 hv).1
  have h2 : ∀ c : Fin 2, hereAt (2 * v + c) T
      = if Present T v ∧ (c : ℕ) < ((T v).kids : ℕ) then 1 else 0 := fun c => by
    unfold hereAt
    simp only [present_child T hv1 c.isLt]
  have h3 := (T v).kids.isLt
  rw [Fin.sum_univ_two, h2, h2, kidsAt]
  by_cases hp : Present T v
  · simp only [hp, true_and, ite_true, Fin.val_zero, Fin.val_one]
    obtain hk | hk | hk : ((T v).kids : ℕ) = 0 ∨ ((T v).kids : ℕ) = 1 ∨ ((T v).kids : ℕ) = 2 := by
      omega
    all_goals simp [hk]
    norm_num
  · simp [hp]

lemma isBdd_atDepth (m : ℕ) : IsBdd (atDepth (G := G) m) := by
  have e : atDepth (G := G) m = fun T => ∑ v ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), hereAt v T :=
    funext (atDepth_eq m)
  rw [e]
  exact isBdd_sum _ fun v _ => isBdd_hereAt v

/-- The visits which `depthMean` averages over give at most `q` times as many vertices one depth
further down. -/
lemma tree_le (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h m : ℕ) (hm : 1 ≤ m) (t : ℕ → TCell G) :
    visitsW (lastBitBack h) P s r 1 (List.range' 2 (2 ^ (m + 2) - 2)) (atDepth (m + 1)) t
      ≤ (1 - s + r + δ * 2 ^ (h + 1))
        * visitsW (lastBitBack h) P s r 1 (List.range' 2 (2 ^ (m + 1) - 2)) (atDepth m) t := by
  set q := 1 - s + r + δ * 2 ^ (h + 1) with hq
  have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  have split : ∀ k : ℕ, 2 ≤ 2 ^ k → List.range' 2 (2 ^ (k + 1) - 2)
      = List.range' 2 (2 ^ k - 2) ++ List.range' (2 ^ k) (2 ^ k) := by
    intro k hk
    have e1 : 2 + (2 ^ k - 2) = 2 ^ k := by omega
    have e2 : 2 ^ (k + 1) - 2 = (2 ^ k - 2) + 2 ^ k := by rw [pow_succ]; omega
    rw [e2, ← List.range'_append_1, e1]
  have h4 : 2 ≤ 2 ^ (m + 1) := h2.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ m))
  have keep : ∀ k u, visitsW (lastBitBack h) P s r 1 (List.range' (2 ^ k) (2 ^ k)) (atDepth k) u
      = atDepth (G := G) k u := by
    intro k u
    refine visitsW_of_const hP.2.1 _ u _ fun u' hu => ?_
    rw [atDepth_eq, atDepth_eq]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hp := present_keep (m := k) (Finset.mem_Ico.1 hv).2 _
      (fun i hi => (List.mem_range'_1.1 hi).1) hu
    simp only [hereAt, hp]
  rw [split (m + 1) h4, visitsW_append, funext (keep (m + 1)), split m h2, visitsW_append,
    visitsW_append, funext (keep m), ← visitsW_smul]
  have hb : IsBdd fun u => q * atDepth (G := G) m u := by
    obtain ⟨B, hB⟩ := isBdd_atDepth (G := G) m
    exact ⟨‖q‖ * B, fun u => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hB u) (norm_nonneg _))⟩
  refine visitsW_mono' hP.1 hP.2.1 hs hr _ _
    (isBdd_visitsW hP.1 hP.2.1 (isBdd_atDepth _) _) hb (fun u => ?_) t
  rw [funext (atDepth_succ (G := G) m), atDepth_eq]
  exact block_le hP hs hr h m u

lemma depthMean_le (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h m : ℕ) (hm : 1 ≤ m) :
    depthMean P s r 1 h (m + 1)
      ≤ (1 - s + r + δ * 2 ^ (h + 1)) * depthMean P s r 1 h m := by
  set q := 1 - s + r + δ * 2 ^ (h + 1) with hq
  have hp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e : ∀ k, depthMean P s r 1 h k = oldSum r none fun a _ => emitSum s 1 a fun b j =>
      visitsW (lastBitBack h) P s r 1 (List.range' 2 (2 ^ (k + 1) - 2)) (atDepth k)
        (rootTree b j) := by
    intro k
    unfold depthMean
    simp only [visitsBack_eq]
    rfl
  have h1 : ∀ (a : Bool) (g : Bool → Fin 3 → ℝ),
      emitSum s 1 a (fun b k => q * g b k) = q * emitSum s 1 a g := by
    intro a g
    simp only [emitSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∀ g : Bool → Bool → ℝ,
      oldSum r none (fun a n => q * g a n) = q * oldSum r none g := by
    intro g
    simp only [oldSum]
    ring
  rw [e, e, ← h2]
  refine sub_nonneg.1 ?_
  rw [← oldSum_sub]
  refine oldSum_nonneg hr _ fun a _ => ?_
  rw [← h1, ← emitSum_sub]
  exact emitSum_nonneg hs hp a fun b k => sub_nonneg.2 (tree_le hP hs hr h m hm _)

/-! ## Near `s`: the sign of `γ - 1` decides -/

lemma summable_iff_gamma (hP : IsStepLaw P δ) {lam C γ : ℝ} (hh : 1 ≤ h)
    (hs : sOf lam ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hsmall : C * δ * (2 ^ (h + 1) + 2) < 1) (hγ : 0 ≤ γ) {V l : TState G h → ℝ}
    (S : IsSpec lam P r 1 C δ γ V l) :
    Summable (fun j => nu (h := h) P (sOf lam) r 1 ((meanOp P (sOf lam) r 1)^[j] Wfun))
      ↔ γ < 1 := by
  set s := sOf lam
  have hW : Bdd (2 ^ (h + 1) : ℝ) (Wfun (𝕜 := ℝ) (G := G) (h := h)) := fun t => by
    rw [Wfun, Real.norm_natCast, pow_succ]
    exact_mod_cast frontier_le_two_pow t
  have hCδ : 0 ≤ C * δ := mul_nonneg hC hδ
  have h2 : (0 : ℝ) ≤ 2 ^ (h + 1) := by positivity
  have hCδ1 : C * δ ≤ 1 := by nlinarith
  set B : ℝ := 2 ^ (h + 1) + 1 with hB
  have hV : Bdd B V := fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (S.V_nonneg t)]
    have h1 := (abs_le.1 (S.V_near t)).2
    have h3 := (le_abs_self _).trans (hW t)
    linarith
  have hsm : C * δ * B < 1 := by nlinarith
  set N := nu (h := h) P s r 1 (Wfun (G := G) (h := h)) with hN
  have hN0 : 0 ≤ N := by
    change 0 ≤ rootMean P s r 1 none (Wfun (G := G) (h := h))
    unfold rootMean
    have hp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine oldSum_nonneg hr _ fun a _ => emitSum_nonneg hs hp a fun b k => ?_
    exact visits_nonneg hP hs hr hp _ (fun _ => Nat.cast_nonneg _) _
  have hlV := S.l_near V B hV
  rw [S.unit] at hlV
  have hNne : N ≠ 0 := by
    intro h0
    rw [← hN, h0, div_zero, sub_zero, abs_one] at hlV
    linarith
  have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNne)
  have hnuV : 0 < nu (h := h) P s r 1 V := by
    have h1 := (abs_le.1 hlV).2
    have h3 : 0 < nu (h := h) P s r 1 V / N := by
      rw [← hN] at h1
      linarith
    exact (div_pos_iff_of_pos_right hNpos).1 h3
  have hlW : 0 < rowSum l (Wfun (G := G) (h := h)) := by
    have h1 := S.l_near Wfun (2 ^ (h + 1)) hW
    rw [← hN, div_self hNne] at h1
    have h3 := (abs_le.1 h1).1
    have h4 : C * δ * 2 ^ (h + 1) < 1 := by nlinarith
    linarith
  set c := rowSum l (Wfun (G := G) (h := h)) * nu (h := h) P s r 1 V with hc
  have hc0 : 0 < c := mul_pos hlW hnuV
  set K := 2 * 125 ^ (2 ^ h) * (C * 2 ^ (h + 1)) with hK
  have hn2 : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ‖x‖ ≤ 2 := fun x hx => by
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    linarith [hx.2]
  have h1n : ‖(1 : ℝ)‖ ≤ 2 := by norm_num
  have key : ∀ j : ℕ, |nu (h := h) P s r 1 ((meanOp P s r 1)^[j] Wfun) - c * γ ^ j|
      ≤ K * (1 / 2) ^ j := by
    intro j
    set E : TState G h → ℝ := fun t => (meanOp P s r 1)^[j] Wfun t
      - γ ^ j * V t * rowSum l (Wfun (G := G) (h := h)) with hE
    have hEb : Bdd (C * (1 / 2) ^ j * 2 ^ (h + 1)) E := fun t => S.rest Wfun _ hW j t
    set D := max B (C * (1 / 2) ^ j * 2 ^ (h + 1)) with hD
    have hlin := rootMean_lin (𝕜 := ℝ) (r := r) (p := 1) hP hs (hn2 r hr) h1n none
      (f := V) (g := E) (B := D) (fun t => (hV t).trans (le_max_left _ _))
      (fun t => (hEb t).trans (le_max_right _ _)) (γ ^ j * rowSum l (Wfun (G := G) (h := h)))
    have e : (fun t => γ ^ j * rowSum l (Wfun (G := G) (h := h)) * V t + E t)
        = (meanOp P s r 1)^[j] Wfun := by
      funext t
      simp only [hE]
      ring
    rw [e] at hlin
    have hnorm := rootMean_norm (𝕜 := ℝ) (r := r) (p := 1) hP hs (hn2 r hr) h1n hh none hEb
    rw [Real.norm_eq_abs] at hnorm
    have e2 : nu (h := h) P s r 1 ((meanOp P s r 1)^[j] Wfun) - c * γ ^ j
        = rootMean P s r 1 none E := by
      unfold nu
      rw [hlin, hc]
      unfold nu
      ring
    rw [e2]
    exact hnorm.trans_eq (by rw [hK]; ring)
  have hgeo : Summable fun j : ℕ => K * (1 / 2 : ℝ) ^ j :=
    summable_geometric_two.mul_left K
  constructor
  · intro hsum
    by_contra hγ1
    rw [not_lt] at hγ1
    have h0 : Filter.Tendsto (fun j => nu (h := h) P s r 1 ((meanOp P s r 1)^[j] Wfun)
        + K * (1 / 2) ^ j) Filter.atTop (nhds (0 + 0)) :=
      hsum.tendsto_atTop_zero.add hgeo.tendsto_atTop_zero
    rw [add_zero] at h0
    refine absurd (ge_of_tendsto' h0 fun j => ?_) (not_le.2 hc0)
    have h1 := (abs_le.1 (key j)).1
    have h3 := le_mul_of_one_le_right hc0.le (one_le_pow₀ (n := j) hγ1)
    linarith
  · intro hγ1
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one hγ hγ1).mul_left c).add hgeo) fun j => ?_
    have h1 := abs_le.1 (key j)
    have h3 : 0 ≤ c * γ ^ j := mul_nonneg hc0.le (pow_nonneg hγ _)
    have h4 : 0 ≤ K * (1 / 2 : ℝ) ^ j := by positivity
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h1.1, h1.2]

/-! ## The critical density -/

lemma tsum_ofReal_top_iff {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (∑' n, ENNReal.ofReal (f n)) = ⊤ ↔ ¬ Summable f := by
  refine ⟨fun h hs => hs.tsum_ofReal_ne_top h, fun h => ?_⟩
  by_contra hc
  exact h ((ENNReal.summable_toReal hc).congr fun n => ENNReal.toReal_ofReal (hf n))

/-- From the root of `A_h`, the eigenvalue near `1`, its sign at the root, and the reading
of the tree from the marks. -/
theorem CritPiece_of (hR : RootPiece) (hS : SpectrumPiece) (hG : GammaRootPiece)
    (hM : TreeMarkPiece) : CritPiece := by
  intro d hd lam hlam h hh
  obtain ⟨_, cw, Cw, hcw, hcC, hw⟩ := WalkMassPiece_holds d hd
  have hCw : 0 < Cw := hcw.trans_le hcC
  set s := sOf lam with hsdef
  have hs0 : 0 < s := div_pos hlam (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
  obtain ⟨δ₁, ρ₁, C₁, hδ₁, hρ₁, hC₁, root⟩ := hR h hh lam hlam
  obtain ⟨δ₂, ρ₂, C₂, hδ₂, hρ₂, hC₂, spec⟩ := hS h hh lam hlam
  obtain ⟨δ₃, ρ₃, C₃, hδ₃, hρ₃, hC₃, gam⟩ := hG h hh lam hlam C₂ hC₂
  set ρ := min ρ₁ (min ρ₂ ρ₃) with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ (lt_min hρ₂ hρ₃)
  have hρ1 : ρ ≤ ρ₁ := min_le_left _ _
  have hρ2 : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ ρ₃ := (min_le_right _ _).trans (min_le_right _ _)
  set N : ℝ := 2 ^ (h + 1) with hN
  have hN0 : 0 < N := by positivity
  have hu : 0 < min s (1 - s) := lt_min hs0 (sub_pos.2 hs1)
  set δ₀ := min δ₁ (min δ₂ (min δ₃ (min (ρ / (C₁ + 1)) (min (min s (1 - s) / (C₁ + 1))
    (min (1 / ((C₂ + 1) * (N + 3))) (min ((1 - s) / (C₂ + 1))
      (min (1 / (C₃ + 1)) (ρ / (N + 1))))))))) with hδ₀def
  have hδ₀ : 0 < δ₀ := by
    have := sub_pos.2 hs1
    refine lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min ?_ (lt_min ?_ (lt_min ?_
      (lt_min ?_ (lt_min ?_ ?_)))))))
    all_goals positivity
  refine ⟨min (1 / 4) (δ₀ / Cw), C₁, lt_min (by norm_num) (div_pos hδ₀ hCw), hC₁, fun α hα => ?_⟩
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  obtain ⟨hlo, hup, hmass, hsum⟩ := hw α hα4
  set δ := eps d α with hδdef
  set P : Site d → ℝ := fun x => stepP α x with hPdef
  have hP : IsStepLaw P δ := ⟨fun x => (hmass x).1, hsum, fun x => (hmass x).2.1⟩
  have hδ : 0 < δ := (mul_pos hcw hα.1).trans_le hlo
  have hδle : δ ≤ δ₀ := by
    refine hup.trans ?_
    have := (le_div_iff₀ hCw).1 (hα.2.trans (min_le_right _ _))
    rwa [mul_comm]
  rw [hδ₀def] at hδle
  simp only [le_min_iff] at hδle
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hδle
  rw [le_div_iff₀ (by linarith)] at h4 h5 h7 h8
  rw [le_div_iff₀ (by positivity)] at h6 h9
  obtain ⟨r₀, _, hr₀C, hr₀A, _⟩ := root (Site d) P δ hP h1
  have hr₀ρ : |r₀ - s| ≤ ρ := hr₀C.trans (by linarith only [h4, hδ])
  have hr₀ : r₀ ∈ Set.Icc (0 : ℝ) 1 := by
    have h10 : |r₀ - s| < min s (1 - s) := hr₀C.trans_lt (by linarith only [h5, hδ])
    have h11 := abs_lt.1 h10
    have h12 := min_le_left s (1 - s)
    have h13 := min_le_right s (1 - s)
    exact ⟨by linarith [h11.1], by linarith [h11.2]⟩
  have size : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (meanSize d lam α h r = ⊤ ↔ ¬ Summable fun m => depthMean P s r 1 h m) ∧
        ∀ m, 0 ≤ depthMean P s r 1 h m := by
    intro r hr
    obtain ⟨e, h0⟩ := TreeCrit.meanSize_eq (d := d) (h := h) hM hh hlam hr hP
    exact ⟨by rw [e]; exact tsum_ofReal_top_iff h0, h0⟩
  have near : ∀ r ∈ Set.Icc (0 : ℝ) 1, |r - s| ≤ ρ → ∃ γ : ℝ,
      |γ - 1 - (r - r₀)| ≤ C₃ * δ * |r - r₀| ∧
        ((Summable fun m => depthMean P s r 1 h m) ↔ γ < 1) := by
    intro r hr hrs
    obtain ⟨γ, V, l, S⟩ := spec (Site d) P δ hP h2 r 1 (hrs.trans hρ2)
      ⟨by linarith, le_rfl⟩
    refine ⟨γ, gam (Site d) P δ hP h3 r r₀ γ (hrs.trans hρ3) (hr₀ρ.trans hρ3) hr₀A V l S, ?_⟩
    have hγ : 0 ≤ γ := by
      have h10 := (abs_le.1 S.near).1
      have h11 : bOf lam r (1 : ℝ) = 1 - s + r := by simp [bOf, uOf, hsdef]
      rw [h11] at h10
      linarith only [h10, h7, hδ, hr.1]
    have h12 : C₂ * δ * (2 ^ (h + 1) + 2) < 1 := by
      rw [← hN]
      linarith only [h6, mul_pos hδ hN0, hδ, mul_nonneg hC₂.le hδ.le]
    have h13 := summable_iff_gamma hP hh hs hr hC₂.le hδ.le h12 hγ S
    have e : (fun j => nu (h := h) P s r 1 ((meanOp P s r 1)^[j] Wfun))
        = fun j => depthMean P s r 1 h (j + h) := by
      funext j
      rw [add_comm j h]
      exact (TreeStatePiece_holds (Site d) P δ hP ℝ s r 1 h hh).2 j
    rw [e] at h13
    exact (summable_nat_add_iff h).symm.trans h13
  have least : IsLeast {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ meanSize d lam α h r = ⊤} r₀ := by
    refine ⟨⟨hr₀, ?_⟩, fun r ⟨hr, htop⟩ => ?_⟩
    · obtain ⟨γ, hγ, hiff⟩ := near r₀ hr₀ hr₀ρ
      rw [sub_self, abs_zero, mul_zero, sub_zero, abs_nonpos_iff, sub_eq_zero] at hγ
      rw [(size r₀ hr₀).1, hiff, hγ]
      exact lt_irrefl 1
    by_contra hlt
    rw [not_le] at hlt
    rw [(size r hr).1] at htop
    refine htop ?_
    by_cases hrs : |r - s| ≤ ρ
    · obtain ⟨γ, hγ, hiff⟩ := near r hr hrs
      rw [abs_sub_comm r, abs_of_pos (sub_pos.2 hlt)] at hγ
      have h10 : C₃ * δ < 1 := by linarith only [h8, hδ]
      exact hiff.2 (by
        nlinarith only [(abs_le.1 hγ).2, mul_pos (sub_pos.2 h10) (sub_pos.2 hlt)])
    have hfar : r - s < -ρ := by
      rcases lt_abs.1 (not_le.1 hrs) with h10 | h10
      · linarith [(abs_le.1 hr₀ρ).2]
      · linarith
    set q := 1 - s + r + δ * 2 ^ (h + 1) with hq
    have hq1 : q < 1 := by
      rw [hq, ← hN]
      linarith only [hfar, h9, hδ]
    have hq0 : 0 ≤ q := by
      have : 0 ≤ δ * 2 ^ (h + 1) := by positivity
      linarith [hr.1]
    have hdec : ∀ m, depthMean P s r 1 h (m + 1) ≤ q ^ m * depthMean P s r 1 h 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        refine (depthMean_le hP hs hr h (m + 1) (Nat.le_add_left 1 m)).trans ?_
        rw [pow_succ' q, mul_assoc]
        exact mul_le_mul_of_nonneg_left ih hq0
    exact (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun m => (size r hr).2 _) hdec
      ((summable_geometric_of_lt_one hq0 hq1).mul_right _))
  have e : rCrit d lam α h = r₀ := least.csInf_eq
  rw [e]
  exact ⟨hr₀C, hr₀A⟩

end StageB
end ArwLongrange
