/-
The proposal tree of one particle: a binary tree whose edges are retained with probability at most
`1/8`, with independent symmetric steps. Bounds for the fourth moment of its size, for the pairs of
vertices at one site and for the sum of the step weight over the far pairs, l.261.
-/
import LongRange.StageBFarCut
import LongRange.Model.WalkConv
import LongRange.MarkLaws

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

namespace PropTree

/-! ## The edges above an address -/

/-- The nonempty prefixes of an address. -/
def pref (w : List (Fin 2)) : Finset (List (Fin 2)) :=
  (Finset.range w.length).image fun k => w.take (k + 1)

lemma take_injOn (w : List (Fin 2)) :
    Set.InjOn (fun k => w.take (k + 1)) (Finset.range w.length : Set ℕ) := by
  intro a ha b hb h
  have h' := congrArg List.length h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  simp only [List.length_take] at h'
  omega

lemma card_pref (w : List (Fin 2)) : (pref w).card = w.length := by
  rw [pref, Finset.card_image_of_injOn (take_injOn w), Finset.card_range]

lemma mem_pref {u w : List (Fin 2)} : u ∈ pref w ↔ ∃ k < w.length, w.take (k + 1) = u := by
  simp [pref]

lemma pref_take (w : List (Fin 2)) (k : ℕ) : pref (w.take k) ⊆ pref w := by
  intro u hu
  obtain ⟨j, hj, rfl⟩ := mem_pref.1 hu
  rw [List.length_take] at hj
  exact mem_pref.2 ⟨j, by omega, by rw [List.take_take, Nat.min_eq_left (by omega)]⟩

lemma pref_mono {u w : List (Fin 2)} (h : u ∈ pref w) : pref u ⊆ pref w := by
  obtain ⟨k, -, rfl⟩ := mem_pref.1 h
  exact pref_take w _

lemma pref_cons (a : Fin 2) (s : List (Fin 2)) :
    pref (a :: s) = insert [a] ((pref s).image (List.cons a)) := by
  ext u
  simp only [Finset.mem_insert, Finset.mem_image, mem_pref, List.length_cons]
  constructor
  · rintro ⟨k, hk, rfl⟩
    cases k with
    | zero => exact Or.inl (by simp)
    | succ k => exact Or.inr ⟨s.take (k + 1), ⟨k, by omega, rfl⟩, by simp⟩
  · rintro (rfl | ⟨v, ⟨k, hk, rfl⟩, rfl⟩)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨k + 1, by omega, by simp⟩

lemma nil_notMem_pref (w : List (Fin 2)) : [] ∉ pref w := by
  rw [mem_pref]
  rintro ⟨k, hk, h⟩
  have := congrArg List.length h
  simp only [List.length_take, List.length_nil] at this
  omega

lemma card_inter_pref : ∀ v w : List (Fin 2), (pref v ∩ pref w).card = lcp v w
  | [], w => by simp [pref, lcp]
  | a :: s, [] => by simp [pref, lcp]
  | a :: s, b :: t => by
      by_cases h : a = b
      · subst h
        have hi : pref (a :: s) ∩ pref (a :: t)
            = insert [a] ((pref s ∩ pref t).image (List.cons a)) := by
          rw [pref_cons, pref_cons, ← Finset.insert_inter_distrib,
            Finset.image_inter _ _ List.cons_injective]
        have hn : [a] ∉ (pref s ∩ pref t).image (List.cons a) := by
          rw [Finset.mem_image]
          rintro ⟨u, hu, hua⟩
          rw [List.cons.injEq] at hua
          exact nil_notMem_pref s (hua.2 ▸ (Finset.mem_inter.1 hu).1)
        rw [hi, Finset.card_insert_of_notMem hn,
          Finset.card_image_of_injective _ List.cons_injective, card_inter_pref s t]
        simp [lcp]
      · have hi : pref (a :: s) ∩ pref (b :: t) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          rw [Finset.mem_inter, pref_cons, pref_cons] at hu
          simp only [Finset.mem_insert, Finset.mem_image] at hu
          obtain ⟨h1, h2⟩ := hu
          have ha : u.head? = some a := by
            rcases h1 with rfl | ⟨x, -, rfl⟩ <;> rfl
          have hb : u.head? = some b := by
            rcases h2 with rfl | ⟨x, -, rfl⟩ <;> rfl
          exact h (Option.some.inj (ha.symm.trans hb))
        rw [hi]
        simp [lcp, h]

lemma card_sdiff_add (v w : List (Fin 2)) :
    (pref v \ pref w).card + (pref w \ pref v).card = wdist v w := by
  have h1 := Finset.card_sdiff_add_card_inter (pref v) (pref w)
  have h2 := Finset.card_sdiff_add_card_inter (pref w) (pref v)
  rw [Finset.inter_comm (pref w)] at h2
  rw [card_inter_pref, card_pref] at h1 h2
  unfold wdist
  omega

lemma present_iff {G : Type} (m : PropMarks G) (w : List (Fin 2)) :
    PPresent m w ↔ ∀ u ∈ pref w, (m u).1 = true := by
  constructor
  · intro h u hu
    obtain ⟨k, hk, rfl⟩ := mem_pref.1 hu
    exact h k hk
  · exact fun h k hk => h _ (mem_pref.2 ⟨k, hk, rfl⟩)

lemma ppos_eq {G : Type} [AddCommMonoid G] (m : PropMarks G) (w : List (Fin 2)) :
    ppos m w = ∑ u ∈ pref w, (m u).2 := by
  rw [pref, Finset.sum_image (take_injOn w)]
  rfl

/-! ## Adding one address to a set of edges -/

/-- The constants of the moments. -/
noncomputable def c (j : ℕ) : ℝ≥0∞ :=
  ∑' s : List (Fin 2), (8 : ℝ≥0∞)⁻¹ ^ s.length * (1 + (s.length : ℝ≥0∞)) ^ j

lemma c_ne_top (j : ℕ) : c j ≠ ⊤ := by
  have hr : Summable fun n : ℕ => ((n : ℝ) + 1) ^ j * (1 / 4) ^ n := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) j (r := 1 / 4)
      (by rw [Real.norm_of_nonneg] <;> norm_num)
    refine (((summable_nat_add_iff 1).2 h).mul_left 4).congr fun n => ?_
    push_cast
    ring
  have hlevel : c j = ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ j * (1 / 4) ^ n) := by
    rw [c, ← (Equiv.sigmaFiberEquiv (List.length : List (Fin 2) → ℕ)).tsum_eq,
      ENNReal.tsum_sigma']
    refine tsum_congr fun n => ?_
    have hf : ∀ s : {s : List (Fin 2) // s.length = n},
        (8 : ℝ≥0∞)⁻¹ ^ (Equiv.sigmaFiberEquiv List.length ⟨n, s⟩).length
          * (1 + ((Equiv.sigmaFiberEquiv List.length ⟨n, s⟩).length : ℝ≥0∞)) ^ j
          = (8 : ℝ≥0∞)⁻¹ ^ n * (1 + (n : ℝ≥0∞)) ^ j := by
      intro s
      change (8 : ℝ≥0∞)⁻¹ ^ s.1.length * (1 + (s.1.length : ℝ≥0∞)) ^ j = _
      rw [s.2]
    let : Fintype {s : List (Fin 2) // s.length = n} :=
      inferInstanceAs (Fintype (List.Vector (Fin 2) n))
    have hcard : Fintype.card {s : List (Fin 2) // s.length = n} = 2 ^ n :=
      (card_vector (α := Fin 2) n).trans (by rw [Fintype.card_fin])
    rw [tsum_congr hf, tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    have h8 : (8 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 8) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    have h2 : ((2 ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 ^ n) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    have h1 : 1 + (n : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one, add_comm]
    rw [h8, h2, h1, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (1 / 4 : ℝ) = 2 * (1 / 8) by norm_num, mul_pow]
    ring
  rw [hlevel, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hr]
  exact ENNReal.ofReal_ne_top

/-- A set of edges which contains the edges above each of its members. -/
def Closed (U : Finset (List (Fin 2))) : Prop := ∀ u ∈ U, pref u ⊆ U

lemma closed_empty : Closed ∅ := fun u hu => absurd hu (Finset.notMem_empty u)

lemma closed_union {U : Finset (List (Fin 2))} (h : Closed U) (w : List (Fin 2)) :
    Closed (U ∪ pref w) := by
  intro u hu
  rcases Finset.mem_union.1 hu with hu | hu
  · exact (h u hu).trans Finset.subset_union_left
  · exact (pref_mono hu).trans Finset.subset_union_right

lemma split_at {U : Finset (List (Fin 2))} (hU : Closed U) (w : List (Fin 2)) :
    w.take (w.length - (pref w \ U).card) ∈ insert [] U := by
  classical
  set k := Nat.findGreatest (fun k => w.take k ∈ insert [] U) w.length with hk
  have hP : w.take k ∈ insert [] U :=
    Nat.findGreatest_spec (P := fun k => w.take k ∈ insert [] U) (Nat.zero_le _) (by simp)
  have hkw : k ≤ w.length := Nat.findGreatest_le _
  have hin : pref (w.take k) ⊆ U := by
    rcases Finset.mem_insert.1 hP with h | h
    · rw [h]
      simp [pref]
    · exact hU _ h
  have hdiff : pref w \ U = pref w \ pref (w.take k) := by
    ext u
    simp only [Finset.mem_sdiff]
    refine and_congr_right fun hu => ⟨fun h h' => h (hin h'), fun h h' => h ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_pref.1 hu
    have hik : i + 1 ≤ k :=
      Nat.le_findGreatest (by omega) (Finset.mem_insert_of_mem h')
    exact mem_pref.2 ⟨i, by rw [List.length_take]; omega,
      by rw [List.take_take, Nat.min_eq_left hik]⟩
  have hcard : (pref w \ U).card = w.length - k := by
    rw [hdiff, Finset.card_sdiff_of_subset (pref_take w k), card_pref, card_pref,
      List.length_take, Nat.min_eq_left hkw]
  rwa [hcard, Nat.sub_sub_self hkw]

lemma extend {U : Finset (List (Fin 2))} (hU : Closed U) {t : ℝ≥0∞} (ht : t ≤ (8 : ℝ≥0∞)⁻¹)
    (j : ℕ) :
    ∑' w, t ^ (U ∪ pref w).card * (1 + ((U ∪ pref w).card : ℝ≥0∞)) ^ j
      ≤ t ^ U.card * (1 + (U.card : ℝ≥0∞)) ^ (j + 1) * c j := by
  set f : List (Fin 2) → ℝ≥0∞ := fun s => (8 : ℝ≥0∞)⁻¹ ^ s.length * (1 + (s.length : ℝ≥0∞)) ^ j
    with hf
  let cut : List (Fin 2) → ℕ := fun w => w.length - (pref w \ U).card
  have hlen : ∀ w, (w.drop (cut w)).length = (pref w \ U).card := by
    intro w
    have : (pref w \ U).card ≤ w.length :=
      (Finset.card_le_card Finset.sdiff_subset).trans (card_pref w).le
    rw [List.length_drop]
    simp only [cut]
    omega
  have hterm : ∀ w, t ^ (U ∪ pref w).card * (1 + ((U ∪ pref w).card : ℝ≥0∞)) ^ j
      ≤ t ^ U.card * (1 + (U.card : ℝ≥0∞)) ^ j * f (w.drop (cut w)) := by
    intro w
    have hc : (U ∪ pref w).card = U.card + (pref w \ U).card := by
      rw [← Finset.union_sdiff_self_eq_union,
        Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    have hle : 1 + ((U.card + (pref w \ U).card : ℕ) : ℝ≥0∞)
        ≤ (1 + (U.card : ℝ≥0∞)) * (1 + ((pref w \ U).card : ℝ≥0∞)) := by
      have : 1 + (U.card + (pref w \ U).card) ≤ (1 + U.card) * (1 + (pref w \ U).card) := by
        nlinarith
      exact_mod_cast this
    calc t ^ (U ∪ pref w).card * (1 + ((U ∪ pref w).card : ℝ≥0∞)) ^ j
        ≤ (t ^ U.card * (8 : ℝ≥0∞)⁻¹ ^ (pref w \ U).card)
            * ((1 + (U.card : ℝ≥0∞)) * (1 + ((pref w \ U).card : ℝ≥0∞))) ^ j := by
          rw [hc, pow_add]
          gcongr
      _ = t ^ U.card * (1 + (U.card : ℝ≥0∞)) ^ j * f (w.drop (cut w)) := by
          simp only [hf, hlen]
          rw [mul_pow]
          ring
  let g : List (Fin 2) → ↥(insert [] U) × List (Fin 2) :=
    fun w => (⟨w.take (cut w), split_at hU w⟩, w.drop (cut w))
  have hg : Function.Injective g := by
    intro a b h
    simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at h
    rw [← List.take_append_drop (cut a) a, ← List.take_append_drop (cut b) b, h.1, h.2]
  have hsum : ∑' w : List (Fin 2), f (w.drop (cut w)) ≤ (1 + (U.card : ℝ≥0∞)) * c j := by
    refine (ENNReal.tsum_comp_le_tsum_of_injective hg fun x => f x.2).trans ?_
    rw [ENNReal.tsum_prod', tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    refine mul_le_mul' ?_ le_rfl
    have : (insert [] U).card ≤ 1 + U.card := by
      rw [add_comm]
      exact Finset.card_insert_le _ _
    exact_mod_cast this
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl hsum).trans_eq ?_
  ring

lemma two_words {t : ℝ≥0∞} (ht : t ≤ (8 : ℝ≥0∞)⁻¹) :
    ∑' v, ∑' w, t ^ (pref v ∪ pref w).card ≤ c 0 * c 1 := by
  have h1 : ∀ v, ∑' w, t ^ (pref v ∪ pref w).card
      ≤ c 0 * (t ^ (∅ ∪ pref v).card * (1 + ((∅ ∪ pref v).card : ℝ≥0∞)) ^ 1) := by
    intro v
    have hc := closed_union closed_empty v
    have h := extend hc ht 0
    simp only [Finset.empty_union, pow_zero, mul_one, zero_add] at h hc ⊢
    exact h.trans_eq (mul_comm _ _)
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  simpa using extend closed_empty ht 1

lemma four_words {t : ℝ≥0∞} (ht : t ≤ (8 : ℝ≥0∞)⁻¹) :
    ∑' a, ∑' b, ∑' d, ∑' e, t ^ (pref a ∪ pref b ∪ pref d ∪ pref e).card
      ≤ c 0 * c 1 * c 2 * c 3 := by
  have step : ∀ (j : ℕ) (K : ℝ≥0∞) (U : Finset (List (Fin 2))), Closed U →
      ∑' w, K * (t ^ (U ∪ pref w).card * (1 + ((U ∪ pref w).card : ℝ≥0∞)) ^ j)
        ≤ K * c j * (t ^ U.card * (1 + (U.card : ℝ≥0∞)) ^ (j + 1)) := by
    intro j K U hU
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl (extend hU ht j)).trans_eq ?_
    ring
  have ha : ∀ a, Closed (pref a) := fun a => by
    simpa using closed_union closed_empty a
  have h3 : ∀ a b d, ∑' e, t ^ (pref a ∪ pref b ∪ pref d ∪ pref e).card
      ≤ c 0 * (t ^ (pref a ∪ pref b ∪ pref d).card
        * (1 + ((pref a ∪ pref b ∪ pref d).card : ℝ≥0∞)) ^ 1) := by
    intro a b d
    simpa using step 0 1 _ (closed_union (closed_union (ha a) b) d)
  have h2 : ∀ a b, ∑' d, ∑' e, t ^ (pref a ∪ pref b ∪ pref d ∪ pref e).card
      ≤ c 0 * c 1 * (t ^ (pref a ∪ pref b).card
        * (1 + ((pref a ∪ pref b).card : ℝ≥0∞)) ^ 2) := fun a b =>
    (ENNReal.tsum_le_tsum (h3 a b)).trans (step 1 (c 0) _ (closed_union (ha a) b))
  have h1 : ∀ a, ∑' b, ∑' d, ∑' e, t ^ (pref a ∪ pref b ∪ pref d ∪ pref e).card
      ≤ c 0 * c 1 * c 2 * (t ^ (∅ ∪ pref a).card
        * (1 + ((∅ ∪ pref a).card : ℝ≥0∞)) ^ 3) := by
    intro a
    rw [Finset.empty_union]
    exact (ENNReal.tsum_le_tsum (h2 a)).trans (step 2 (c 0 * c 1) _ (ha a))
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  simpa using step 3 (c 0 * c 1 * c 2) ∅ closed_empty

/-! ## The law of a signed sum of steps -/

section Law
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  (f : G → ℝ≥0∞) (hf : ∑ y, f y = 1) (hsym : ∀ y, f (-y) = f y)

lemma E_succ (l : ℕ) (x : G) :
    WalkConv.E f (l + 1) x = ∑ y, f y * WalkConv.E f l (x - y) := by
  show ∑' y, f y * WalkConv.E f l (x - y) = _
  rw [tsum_fintype]

include hf in
lemma E_bound {D : ℕ} {M : ℝ≥0∞} (hD : ∀ x, WalkConv.E f D x ≤ M) :
    ∀ l, D ≤ l → ∀ x, WalkConv.E f l x ≤ M := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact hD
  | succ l _ ih =>
    intro x
    rw [E_succ]
    refine (Finset.sum_le_sum fun y _ => mul_le_mul' le_rfl (ih (x - y))).trans_eq ?_
    rw [← Finset.sum_mul, hf, one_mul]

include hsym in
lemma sum_E_mul (l : ℕ) : ∑ z, WalkConv.E f l z * f z = WalkConv.E f (l + 1) 0 := by
  rw [E_succ]
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun z => ?_
  rw [Equiv.neg_apply, zero_sub, neg_neg, hsym, mul_comm]

include hf hsym in
lemma signed_law_fin : ∀ (n : ℕ) (s : Fin n → ℤ), (∀ i, s i = 0 ∨ s i = 1 ∨ s i = -1) →
    ∀ g : G → ℝ≥0∞, ∑ x : Fin n → G, g (∑ i, s i • x i) * ∏ i, f (x i)
      = ∑ z, WalkConv.E f (Finset.univ.filter fun i => s i ≠ 0).card z * g z := by
  intro n
  induction n with
  | zero =>
    intro s _ g
    simp [WalkConv.E, ite_mul]
  | succ n ih =>
    intro s hs g
    set k := (Finset.univ.filter fun i : Fin n => s i.succ ≠ 0).card with hk
    have hsplit : ∑ x : Fin (n + 1) → G, g (∑ i, s i • x i) * ∏ i, f (x i)
        = ∑ a, f a * ∑ z, WalkConv.E f k z * g (s 0 • a + z) := by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => G).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← ih (fun i => s i.succ) (fun i => hs _) fun z => g (s 0 • a + z), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      ring
    have hcard : (Finset.univ.filter fun i => s i ≠ 0).card = (if s 0 ≠ 0 then 1 else 0) + k := by
      rw [hk, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    have hshift : ∑ a, f a * ∑ z, WalkConv.E f k z * g (a + z)
        = ∑ w, WalkConv.E f (k + 1) w * g w := by
      have h1 : ∀ a, ∑ z, WalkConv.E f k z * g (a + z)
          = ∑ w, WalkConv.E f k (w - a) * g w := fun a =>
        Fintype.sum_equiv (Equiv.addLeft a) _ _ fun z => by simp
      simp only [h1, E_succ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
    rw [hsplit, hcard]
    rcases hs 0 with h | h | h
    · simp only [h, zero_smul, zero_add, ne_eq, not_true_eq_false, ite_false]
      rw [← Finset.sum_mul, hf, one_mul]
    · rw [ite_eq_left (by omega), add_comm 1 k, ← hshift]
      simp only [h, one_smul]
    · rw [ite_eq_left (by omega), add_comm 1 k, ← hshift]
      refine Fintype.sum_equiv (Equiv.neg G) _ _ fun a => ?_
      simp only [h, neg_smul, one_smul, Equiv.neg_apply, hsym]

include hf hsym in
lemma signed_law {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℤ)
    (hs : ∀ i, s i = 0 ∨ s i = 1 ∨ s i = -1) (g : G → ℝ≥0∞) :
    ∑ x : ι → G, g (∑ i, s i • x i) * ∏ i, f (x i)
      = ∑ z, WalkConv.E f (Finset.univ.filter fun i => s i ≠ 0).card z * g z := by
  set e := Fintype.equivFin ι
  have hcard : (Finset.univ.filter fun i => s i ≠ 0).card
      = (Finset.univ.filter fun i => s (e.symm i) ≠ 0).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact (e.symm.sum_comp fun i => if s i ≠ 0 then 1 else 0).symm
  rw [hcard, ← signed_law_fin f hf hsym _ (fun i => s (e.symm i)) (fun i => hs _) g]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl G)) _ _ fun x => ?_
  have h1 : ∑ i, s (e.symm i) • x (e.symm i) = ∑ i, s i • x i :=
    e.symm.sum_comp fun i => s i • x i
  have h2 : ∏ i, f (x (e.symm i)) = ∏ i, f (x i) := e.symm.prod_comp fun i => f (x i)
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
  rw [h1, h2]
end Law

/-! ## The marks -/

section Marks
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] [MeasurableSpace G]
  [MeasurableSingletonClass G] (ν : Measure G) [IsProbabilityMeasure ν] (p : ℝ)

/-- The law of the marks. -/
noncomputable def law : Measure (PropMarks G) :=
  Measure.infinitePi fun _ : List (Fin 2) => (coin p).prod ν

omit [AddCommGroup G] [DecidableEq G] in
lemma sum_mass : ∑ y : G, ν {y} = 1 := by
  rw [sum_measure_singleton, Finset.coe_univ, measure_univ]

omit [AddCommGroup G] [DecidableEq G] in
lemma sum_prod_mass (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ x : ι → G, ∏ i, ν {x i} = 1 := by
  rw [← Fintype.prod_sum fun (_ : ι) (y : G) => ν {y}]
  simp

variable (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hp0 hp1

omit [AddCommGroup G] [DecidableEq G] in
/-- The bits of the edges in `U` are independent of their steps. -/
lemma integral_split (U : Finset (List (Fin 2))) (g : (U → G) → ℝ≥0∞) :
    ∫⁻ m, (if ∀ u ∈ U, (m u).1 = true then g (fun u => (m u.1).2) else 0) ∂(law ν p)
      = ENNReal.ofReal p ^ U.card * ∑ x : U → G, g x * ∏ u, ν {x u} := by
  have : IsProbabilityMeasure (coin p) := Short.MarkLaws.coin_prob hp0 hp1
  set F : (U → Bool × G) → ℝ≥0∞ := fun y =>
    if ∀ u, (y u).1 = true then g (fun u => (y u).2) else 0 with hF
  have h1 : ∀ m : PropMarks G,
      (if ∀ u ∈ U, (m u).1 = true then g (fun u => (m u.1).2) else 0) = F (U.restrict m) := by
    intro m
    simp only [hF, Finset.restrict, Subtype.forall]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  simp only [h1]
  rw [law, ← lintegral_map (measurable_of_countable F) (Finset.measurable_restrict U),
    Measure.infinitePi_map_restrict, lintegral_fintype,
    ← (Equiv.arrowProdEquivProdArrow U (fun _ => Bool) (fun _ => G)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_eq_single (fun _ => true)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hbit : coin p {true} = ENNReal.ofReal p := by simp [coin]
    have hpi : Measure.pi (fun _ : U => (coin p).prod ν) {fun u => (true, x u)}
        = ENNReal.ofReal p ^ U.card * ∏ u, ν {x u} := by
      rw [Measure.pi_singleton]
      have : ∀ u : U, (coin p).prod ν {(true, x u)} = ENNReal.ofReal p * ν {x u} := by
        intro u
        rw [← Set.singleton_prod_singleton, Measure.prod_prod, hbit]
      simp only [this]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have he : (Equiv.arrowProdEquivProdArrow U (fun _ => Bool) (fun _ => G)).symm
        (fun _ => true, x) = fun u => (true, x u) := rfl
    rw [he, hpi]
    simp only [hF, implies_true, ite_true]
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun x _ => ?_
    have : ¬ ∀ u, b u = true := fun h => hb (funext h)
    have he : ∀ u, ((Equiv.arrowProdEquivProdArrow U (fun _ => Bool) (fun _ => G)).symm
        (b, x) u).1 = b u := fun _ => rfl
    simp only [hF, he, this, ite_false, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [AddCommGroup G] [DecidableEq G] in
lemma integral_present (U : Finset (List (Fin 2))) :
    ∫⁻ m, (if ∀ u ∈ U, (m u).1 = true then 1 else 0) ∂(law ν p) = ENNReal.ofReal p ^ U.card := by
  rw [integral_split ν p hp0 hp1 U fun _ => 1]
  simp only [one_mul]
  rw [sum_prod_mass ν, mul_one]

/-- The law of the difference of the positions of two addresses. -/
lemma pair_law (hsym : ∀ y : G, ν {-y} = ν {y}) (v w : List (Fin 2)) (g : G → ℝ≥0∞) :
    ∫⁻ m, (if ∀ u ∈ pref v ∪ pref w, (m u).1 = true then g (ppos m v - ppos m w) else 0)
        ∂(law ν p)
      = ENNReal.ofReal p ^ (pref v ∪ pref w).card
        * ∑ z, WalkConv.E (fun y => ν {y}) (wdist v w) z * g z := by
  set U := pref v ∪ pref w with hU
  set s : U → ℤ := fun u => (if u.1 ∈ pref v then 1 else 0) - (if u.1 ∈ pref w then 1 else 0)
    with hs
  have hpos : ∀ m : PropMarks G, ppos m v - ppos m w = ∑ u : U, s u • (m u.1).2 := by
    intro m
    have hsum : ∀ A, A ⊆ U → ∑ u ∈ A, (m u).2 = ∑ u ∈ U, if u ∈ A then (m u).2 else 0 := by
      intro A hA
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hA]
    rw [ppos_eq, ppos_eq, hsum _ Finset.subset_union_left, hsum _ Finset.subset_union_right,
      ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hs]
    split_ifs <;> simp
  simp only [hpos]
  rw [integral_split ν p hp0 hp1 U fun x => g (∑ u, s u • x u),
    signed_law (fun y => ν {y}) (sum_mass ν) hsym s (fun u => by
      simp only [hs]
      split_ifs <;> simp)]
  have hcard : (Finset.univ.filter fun u => s u ≠ 0).card = wdist v w := by
    have h : (Finset.univ.filter fun u => s u ≠ 0).map (Function.Embedding.subtype _)
        = (pref v \ pref w) ∪ (pref w \ pref v) := by
      ext a
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right,
        Finset.mem_union, Finset.mem_sdiff, hs, hU]
      by_cases h1 : a ∈ pref v <;> by_cases h2 : a ∈ pref w <;> simp [h1, h2]
    rw [← Finset.card_map (Function.Embedding.subtype _), h,
      Finset.card_union_of_disjoint disjoint_sdiff_sdiff, card_sdiff_add]
  rw [hcard]
end Marks

end PropTree

open PropTree in
theorem PropTreePiece_holds : PropTreePiece := by
  intro H L q Cw hqH hqL
  set C0 : ℝ := max Cw 1 with hC0
  have hC01 : 1 ≤ C0 := le_max_right _ _
  set K4 : ℝ := (c 0 * c 1 * c 2 * c 3).toReal with hK4
  set K2 : ℝ := (c 0 * c 1).toReal with hK2
  have h2top : c 0 * c 1 ≠ ⊤ := ENNReal.mul_ne_top (c_ne_top 0) (c_ne_top 1)
  have h4top : c 0 * c 1 * c 2 * c 3 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top h2top (c_ne_top 2)) (c_ne_top 3)
  have hK40 : 0 ≤ K4 := ENNReal.toReal_nonneg
  have hK20 : 0 ≤ K2 := ENNReal.toReal_nonneg
  have hC00 : 0 ≤ C0 := zero_le_one.trans hC01
  refine ⟨K4 + K2 * C0, add_nonneg hK40 (mul_nonneg hK20 hC00), ?_⟩
  intro G _ _ _ _ _ P ε p hstep hε hp ν _ hν
  obtain ⟨hP0, -, hPs, hP1, -, -, hconv⟩ := hstep
  have hp0 : 0 ≤ p := hp.1
  have hp1 : p ≤ 1 := hp.2.trans (by norm_num)
  have ht : ENNReal.ofReal p ≤ (8 : ℝ≥0∞)⁻¹ := by
    refine (ENNReal.ofReal_le_ofReal hp.2).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hmass : ∀ y : G, ν {y} = ENNReal.ofReal (P y) := fun y => by
    rw [← hν y, ofReal_measureReal]
  have hsym : ∀ y : G, ν {-y} = ν {y} := fun y => by rw [hmass, hmass, hPs]
  set f : G → ℝ≥0∞ := fun y => ν {y} with hfdef
  have hf1 : ∑ y, f y = 1 := sum_mass ν
  have hfP : f = fun y => ENNReal.ofReal (P y) := funext hmass
  have hsum : Summable P := Summable.of_finite
  have htot : ∑' x, P x ≤ 1 := by rw [tsum_fintype, hP1]
  have hlow : ∀ D ≤ 2 * q, ∀ x, WalkConv.E f D x ≤ ENNReal.ofReal (C0 * ε ^ D) := by
    intro D hD x
    have hfin : WalkConv.E f D x ≤ 1 := by
      rw [hfP]
      exact WalkConv.E_le_one P hP0 hsum htot D x
    rcases Nat.eq_zero_or_pos D with h | h
    · refine hfin.trans ?_
      rw [h, pow_zero, mul_one]
      exact ENNReal.one_le_ofReal.2 hC01
    · have h1 : convPow P D x = (WalkConv.E f D x).toReal := by
        rw [hfP]
        exact WalkConv.conv_eq P hP0 hsum htot D x
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hfin), ← h1]
      exact ENNReal.ofReal_le_ofReal ((hconv D h hD x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε _)))
  have hhigh : ∀ D ≤ 2 * q, ∀ l, D ≤ l → ∀ x, WalkConv.E f l x ≤ ENNReal.ofReal (C0 * ε ^ D) :=
    fun D hD => E_bound f hf1 (hlow D hD)
  have hmeas : ∀ U : Finset (List (Fin 2)),
      MeasurableSet {m : PropMarks G | ∀ u ∈ U, (m u).1 = true} := by
    intro U
    simp only [Set.ofPred_forall]
    exact MeasurableSet.biInter U.countable_toSet fun u _ =>
      (measurable_fst.comp (measurable_pi_apply u)) (measurableSet_singleton true)
  have hposm : ∀ w : List (Fin 2), Measurable fun m : PropMarks G => ppos m w := fun w =>
    Finset.measurable_sum _ fun k _ => measurable_snd.comp (measurable_pi_apply _)
  have hpair : ∀ (v w : List (Fin 2)) (g : G → ℝ≥0∞), Measurable fun m : PropMarks G =>
      if ∀ u ∈ pref v ∪ pref w, (m u).1 = true then g (ppos m v - ppos m w) else 0 := by
    intro v w g
    exact Measurable.ite (hmeas _)
      ((measurable_of_countable g).comp ((hposm v).sub (hposm w))) measurable_const
  have hboth : ∀ (m : PropMarks G) (v w : List (Fin 2)),
      PPresent m v ∧ PPresent m w ↔ ∀ u ∈ pref v ∪ pref w, (m u).1 = true := by
    intro m v w
    rw [present_iff, present_iff, Finset.forall_mem_union]
  change (∫⁻ m, propSize m ^ 4 ∂(PropTree.law ν p)) ≤ _ ∧ (∫⁻ m, propMeet H m ∂(PropTree.law ν p)) ≤ _ ∧
    (∫⁻ m, propFar L P m ∂(PropTree.law ν p)) ≤ _
  refine ⟨?_, ?_⟩
  · -- the fourth moment of the size
    set I : Finset (List (Fin 2)) → PropMarks G → ℝ≥0∞ := fun U m =>
      if ∀ u ∈ U, (m u).1 = true then 1 else 0 with hI
    have hIm : ∀ U, Measurable (I U) := fun U =>
      Measurable.ite (hmeas U) measurable_const measurable_const
    have hmul : ∀ U V m, I U m * I V m = I (U ∪ V) m := by
      intro U V m
      simp only [hI, Finset.forall_mem_union, ite_and]
      split_ifs <;> simp
    have hsize : ∀ m : PropMarks G, propSize m = ∑' w, I (pref w) m := by
      intro m
      refine tsum_congr fun w => ?_
      simp only [hI, present_iff]
    have h4 : ∀ m : PropMarks G, propSize m ^ 4
        = ∑' a, ∑' b, ∑' d, ∑' e, I (pref a ∪ pref b ∪ pref d ∪ pref e) m := by
      intro m
      simp only [← hmul, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← hsize]
      ring
    have hint : ∫⁻ m, propSize m ^ 4 ∂(PropTree.law ν p)
        = ∑' a, ∑' b, ∑' d, ∑' e,
          ENNReal.ofReal p ^ (pref a ∪ pref b ∪ pref d ∪ pref e).card := by
      have m3 : ∀ a b d, Measurable fun m => ∑' e, I (pref a ∪ pref b ∪ pref d ∪ pref e) m :=
        fun a b d => Measurable.tsum fun e => hIm _
      have m2 : ∀ a b, Measurable fun m =>
          ∑' d, ∑' e, I (pref a ∪ pref b ∪ pref d ∪ pref e) m :=
        fun a b => Measurable.tsum (m3 a b)
      have m1 : ∀ a, Measurable fun m =>
          ∑' b, ∑' d, ∑' e, I (pref a ∪ pref b ∪ pref d ∪ pref e) m :=
        fun a => Measurable.tsum (m2 a)
      simp only [h4]
      rw [lintegral_tsum fun a => (m1 a).aemeasurable]
      refine tsum_congr fun a => ?_
      rw [lintegral_tsum fun b => (m2 a b).aemeasurable]
      refine tsum_congr fun b => ?_
      rw [lintegral_tsum fun d => (m3 a b d).aemeasurable]
      refine tsum_congr fun d => ?_
      rw [lintegral_tsum fun e => (hIm _).aemeasurable]
      exact tsum_congr fun e => integral_present ν p hp0 hp1 _
    rw [hint]
    refine (four_words ht).trans ?_
    rw [← ENNReal.ofReal_toReal h4top]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg hK20 hC00))
  -- the pairs: a bound for each, then the sum over the addresses
  have hsumpairs : ∀ (F : List (Fin 2) → List (Fin 2) → PropMarks G → ℝ≥0∞) (δ : ℝ), 0 ≤ δ →
      (∀ v w, Measurable (F v w)) →
      (∀ v w, ∫⁻ m, F v w m ∂(PropTree.law ν p)
        ≤ ENNReal.ofReal p ^ (pref v ∪ pref w).card * ENNReal.ofReal (C0 * δ)) →
      ∫⁻ m, ∑' v, ∑' w, F v w m ∂(PropTree.law ν p) ≤ ENNReal.ofReal ((K4 + K2 * C0) * δ) := by
    intro F δ hδ hFm hF
    have h1 : ∫⁻ m, ∑' v, ∑' w, F v w m ∂(PropTree.law ν p) = ∑' v, ∑' w, ∫⁻ m, F v w m ∂(PropTree.law ν p) := by
      rw [lintegral_tsum fun v => (Measurable.tsum (hFm v)).aemeasurable]
      exact tsum_congr fun v => lintegral_tsum fun w => (hFm v w).aemeasurable
    rw [h1]
    refine (ENNReal.tsum_le_tsum fun v => ENNReal.tsum_le_tsum fun w => hF v w).trans ?_
    simp only [ENNReal.tsum_mul_right]
    refine (mul_le_mul' (two_words ht) le_rfl).trans ?_
    rw [← ENNReal.ofReal_toReal h2top, ← ENNReal.ofReal_mul hK20, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK40) hδ)
  refine ⟨?_, ?_⟩
  · set g : G → ℝ≥0∞ := fun z => if z = 0 then 1 else 0 with hg
    set F : List (Fin 2) → List (Fin 2) → PropMarks G → ℝ≥0∞ := fun v w m =>
      if H < wdist v w then
        (if ∀ u ∈ pref v ∪ pref w, (m u).1 = true then g (ppos m v - ppos m w) else 0)
      else 0 with hFdef
    have hmeet : ∀ m : PropMarks G, propMeet H m = ∑' v, ∑' w, F v w m := by
      intro m
      refine tsum_congr fun v => tsum_congr fun w => ?_
      simp only [hFdef, hg, sub_eq_zero]
      by_cases h1 : H < wdist v w
      · by_cases h : PPresent m v ∧ PPresent m w
        · rw [ite_eq_left h1, ite_eq_left ((hboth m v w).1 h)]
          simp [h.1, h.2, h1]
        · rw [ite_eq_left h1, ite_eq_right (mt (hboth m v w).2 h), ite_eq_right]; exact fun h' => h ⟨h'.1, h'.2.1⟩
      · rw [ite_eq_right h1, ite_eq_right]; exact fun h' => h1 h'.2.2.1
    simp only [hmeet]
    refine hsumpairs F _ (pow_nonneg hε _) (fun v w => ?_) (fun v w => ?_)
    · by_cases h : H < wdist v w
      · simp only [hFdef, ite_eq_left h]
        exact hpair v w g
      · simp only [hFdef, ite_eq_right h]
        exact measurable_const
    · by_cases h : H < wdist v w
      · simp only [hFdef, ite_eq_left h]
        rw [pair_law ν p hp0 hp1 hsym]
        refine mul_le_mul' le_rfl ?_
        simp only [hg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact hhigh (2 * q) le_rfl _ (by omega) 0
      · simp only [hFdef, ite_eq_right h, lintegral_zero]
        exact zero_le
  · set F : List (Fin 2) → List (Fin 2) → PropMarks G → ℝ≥0∞ := fun v w m =>
      if L < wdist v w then
        (if ∀ u ∈ pref v ∪ pref w, (m u).1 = true then f (ppos m v - ppos m w) else 0)
      else 0 with hFdef
    have hfar : ∀ m : PropMarks G, propFar L P m = ∑' v, ∑' w, F v w m := by
      intro m
      refine tsum_congr fun v => tsum_congr fun w => ?_
      simp only [hFdef, hfP]
      by_cases h1 : L < wdist v w
      · by_cases h : PPresent m v ∧ PPresent m w
        · rw [ite_eq_left h1, ite_eq_left ((hboth m v w).1 h)]
          simp [h.1, h.2, h1]
        · rw [ite_eq_left h1, ite_eq_right (mt (hboth m v w).2 h), ite_eq_right]; exact fun h' => h ⟨h'.1, h'.2.1⟩
      · rw [ite_eq_right h1, ite_eq_right]; exact fun h' => h1 h'.2.2
    simp only [hfar]
    refine hsumpairs F _ (pow_nonneg hε _) (fun v w => ?_) (fun v w => ?_)
    · by_cases h : L < wdist v w
      · simp only [hFdef, ite_eq_left h]
        exact hpair v w f
      · simp only [hFdef, ite_eq_right h]
        exact measurable_const
    · by_cases h : L < wdist v w
      · simp only [hFdef, ite_eq_left h]
        rw [pair_law ν p hp0 hp1 hsym]
        refine mul_le_mul' le_rfl ?_
        rw [← hfdef, sum_E_mul f hsym]
        exact hhigh q (by omega) _ (by omega) 0
      · simp only [hFdef, ite_eq_right h, lintegral_zero]
        exact zero_le

end Forest
end ArwLongrange

#print axioms ArwLongrange.Forest.PropTreePiece_holds
