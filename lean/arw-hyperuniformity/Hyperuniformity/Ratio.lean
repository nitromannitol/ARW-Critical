/-
The ratio bound (lower.tex, l.429-431): one further particle at `x` costs at most the factor
`1 - (1 - z) p_x` of the generating function, hence the particles of `g` at most the product.
-/
import Hyperuniformity.PenaltySteps
import ArwStacks.LeastExists

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

/-! ### The walk which ends with a marked exit -/

/-- The first jump of the walk: a marked exit now, or a move and a marked exit later. -/
private lemma p1_add_sum (S : Sys) (mark : ∀ i, Finset (S.A i)) (x : S.V) :
    S.p1 mark x + ∑ y, ENNReal.ofReal (S.net.P x y) * ENNReal.ofReal (S.pm mark y)
      = ENNReal.ofReal (S.pm mark x) := by
  have hG : ∀ i j, 0 ≤ S.net.green i j := fun i j => Least.green_nonneg S.net S.transient i j
  have hP : ∀ i j, 0 ≤ S.net.P i j := fun i j => Least.P_nonneg S.net i j
  have hpm : ∀ j, 0 ≤ S.pm mark j := fun j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hG j i) ENNReal.toReal_nonneg
  have hinv : (1 - S.net.P) * S.net.green = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (Stops.det_ne_zero S.net S.transient))
  have hrec : ∀ i, S.net.green x i
      = (1 : Matrix S.V S.V ℝ) x i + ∑ y, S.net.P x y * S.net.green y i := by
    intro i
    have h := congrFun (congrFun hinv x) i
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply] at h
    linarith
  have e : (S.p1 mark x).toReal + ∑ y, S.net.P x y * S.pm mark y = S.pm mark x := by
    have h1 : S.pm mark x = ∑ i, (1 : Matrix S.V S.V ℝ) x i * (S.p1 mark i).toReal
        + ∑ i, ∑ y, S.net.P x y * S.net.green y i * (S.p1 mark i).toReal := by
      unfold Sys.pm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrec i, add_mul, Finset.sum_mul]
    have h2 : ∑ i, (1 : Matrix S.V S.V ℝ) x i * (S.p1 mark i).toReal = (S.p1 mark x).toReal := by
      simp [Matrix.one_apply]
    rw [h1, h2, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Sys.pm
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have htop : S.p1 mark x ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun a _ => ((S.net.p x).apply_ne_top a).lt_top).ne
  rw [← e, ENNReal.ofReal_add ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (hpm y)),
    ENNReal.ofReal_toReal htop,
    ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hP x y) (hpm y)]
  simp only [ENNReal.ofReal_mul (hP x _)]

/-- A sum over lists: the empty list, and the lists with a given head. -/
private lemma tsum_list {V : Type} [Fintype V] (g : List V → ℝ≥0∞) :
    ∑' l, g l = g [] + ∑ j, ∑' l, g (j :: l) := by
  rw [ENNReal.tsum_eq_add_tsum_ite []]
  congr 1
  have inj : Function.Injective fun p : V × List V => p.1 :: p.2 := fun a b h => by
    injection h with h1 h2
    exact Prod.ext h1 h2
  rw [← inj.tsum_eq]
  · rw [ENNReal.tsum_prod', tsum_fintype]
    exact Finset.sum_congr rfl fun j _ => tsum_congr fun l => ite_eq_right (List.cons_ne_nil _ _)
  · intro l hl
    cases l with
    | nil => exact absurd (ite_eq_left rfl) hl
    | cons a t => exact ⟨(a, t), rfl⟩

/-- The walks from `x` have total weight at most `p_x`. -/
private lemma tsum_walkW_le (S : Sys) (mark : ∀ i, Finset (S.A i)) (x : S.V) :
    ∑' l : List S.V, S.walkW mark (x :: l) ≤ ENNReal.ofReal (S.pm mark x) := by
  have key : ∀ (n : ℕ) (x : S.V),
      ∑' l : List S.V, (if l.length < n then S.walkW mark (x :: l) else 0)
        ≤ ENNReal.ofReal (S.pm mark x) := by
    intro n
    induction n with
    | zero => exact fun x => by simp
    | succ n ih =>
      intro x
      rw [tsum_list, ← p1_add_sum S mark x]
      refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
      · rw [ite_eq_left (show ([] : List S.V).length < n + 1 from Nat.succ_pos n)]
        exact le_rfl
      have e : ∀ l : List S.V,
          (if (j :: l).length < n + 1 then S.walkW mark (x :: j :: l) else 0)
            = ENNReal.ofReal (S.net.P x j)
              * (if l.length < n then S.walkW mark (j :: l) else 0) := by
        intro l
        simp only [List.length_cons, Nat.add_lt_add_iff_right, mul_ite, mul_zero]
        rfl
      rw [tsum_congr e, ENNReal.tsum_mul_left]
      exact mul_le_mul_right (ih j) _
  refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  refine le_trans (Finset.sum_le_sum fun l hl => ?_)
    ((ENNReal.sum_le_tsum s).trans (key (s.sup List.length + 1) x))
  rw [ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hl))]

/-! ### One particle, then all of them -/

private lemma gen_le_one (S : Sys) (mark : ∀ i, Finset (S.A i)) {z : ℝ≥0∞} (hz : z ≤ 1)
    (h : S.V → ℕ) : S.gen mark z h ≤ 1 := by
  have : IsZeroOrProbabilityMeasure S.law := by
    unfold Sys.law Net.lawG
    infer_instance
  calc S.gen mark z h ≤ ∫⁻ _, 1 ∂S.law := lintegral_mono fun _ => pow_le_one₀ zero_le hz
    _ ≤ 1 := by rw [lintegral_one]; exact prob_le_one

private lemma one_particle (iter : EqIter) (mass : MassBound) (S : Sys)
    (mark : ∀ i, Finset (S.A i)) (hm : S.SinkMarks mark) {z : ℝ≥0∞} (hz0 : 0 < z) (hz : z ≤ 1)
    (h : S.V → ℕ) (x : S.V) :
    S.gen mark z h * (1 - (1 - z) * ENNReal.ofReal (S.pm mark x))
      ≤ S.gen mark z (h + S.unit x) := by
  have htop : S.gen mark z h ≠ ⊤ :=
    ((gen_le_one S mark hz h).trans_lt ENNReal.one_lt_top).ne
  have hmean : S.markedMean mark x (fun γ => S.mass (S.Mpath mark z γ (S.vec mark z h)))
      ≤ ENNReal.ofReal (S.pm mark x) * S.gen mark z h := by
    refine le_trans (ENNReal.tsum_le_tsum fun l =>
      mul_le_mul_right (mass S mark hm z hz0 hz h (x :: l)) _) ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left (tsum_walkW_le S mark x) _
  rw [ENNReal.mul_sub fun _ _ => htop, mul_one, tsub_le_iff_right]
  calc S.gen mark z h
      = S.gen mark z (h + S.unit x) + (1 - z)
          * S.markedMean mark x (fun γ => S.mass (S.Mpath mark z γ (S.vec mark z h))) :=
        (iter S mark hm z hz0 hz h x).symm
    _ ≤ S.gen mark z (h + S.unit x)
          + (1 - z) * (ENNReal.ofReal (S.pm mark x) * S.gen mark z h) := by gcongr
    _ = _ := by ring

/-- `eq:ratio` (l.429-431). -/
theorem pieceRatio_holds : PieceRatio := by
  intro _ iter mass S mark hm z hz0 hz h g
  set f : S.V → ℝ≥0∞ := fun j => 1 - (1 - z) * ENNReal.ofReal (S.pm mark j) with hf
  have key : ∀ (n : ℕ) (g : S.V → ℕ), ∑ j, g j = n →
      S.gen mark z h * ∏ j, f j ^ g j ≤ S.gen mark z (h + g) := by
    intro n
    induction n with
    | zero =>
      intro g hg
      have h0 : g = 0 :=
        funext fun j => (Finset.sum_eq_zero_iff.1 hg) j (Finset.mem_univ j)
      simp [h0]
    | succ n ih =>
      intro g hg
      obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
        by_contra hc
        push Not at hc
        simp [hc] at hg
      set g' : S.V → ℕ := Function.update g x (g x - 1) with hg'
      have e : g = g' + S.unit x := by
        funext j
        by_cases hj : j = x
        · subst hj
          simp only [hg', Sys.unit, Pi.add_apply, Function.update_self, Pi.single_eq_same]
          omega
        · simp [hg', Sys.unit, hj]
      have hsum : ∑ j, g' j = n := by
        have h1 : ∑ j, S.unit x j = 1 := by simp [Sys.unit]
        have h2 : ∑ j, g j = ∑ j, g' j + ∑ j, S.unit x j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => congrFun e j
        omega
      have hprod : ∏ j, f j ^ g j = (∏ j, f j ^ g' j) * f x := by
        have h1 : ∏ j, f j ^ S.unit x j = f x := by
          rw [Finset.prod_eq_single x]
          · simp [Sys.unit]
          · intro j _ hj
            simp [Sys.unit, hj]
          · exact fun hc => absurd (Finset.mem_univ x) hc
        rw [← h1, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_add]
        exact congrArg (f j ^ ·) (congrFun e j)
      rw [hprod, ← mul_assoc]
      refine le_trans (mul_le_mul_left (ih g' hsum) _) ?_
      refine le_trans (one_particle iter mass S mark hm hz0 hz (h + g') x) ?_
      rw [add_assoc, ← e]
  exact key _ g rfl

end ArwLower
