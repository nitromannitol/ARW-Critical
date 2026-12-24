/-
T2, l.663-672: the bound on `H_x` and the iteration of `eq:step`.

In the box without `i`, the probability that the walk from `j` leaves by a jump into `i` is
`G(j,i) / G(i,i)`, with `G` the Green function of the whole box. This gives the lower bound of this
probability at the far site and the upper bound of `H_x` by the first lattice sum. The one particle
step `eq:step` is then used `k` times with `θ = 1 - exp(-t)`, which lies in `[t/2, t]`.
-/
import Hyperuniformity.PenaltySteps
import ArwStacks.LeastExists
import ArwStacks.Restriction
import ArwStacks.GreenOrder
import ArwStacks.GreenFreeCut

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Matrix

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

namespace Transform

variable (d : ℕ) [NeZero d]

omit [NeZero d] in
private lemma greenMat_nonneg (hd : 1 ≤ d) (W : Finset (Site d)) (a b : W) :
    0 ≤ greenMat d W a b := (GreenOrder_holds d hd W a b).1

private lemma one_sub_walk_mul (W : Finset (Site d)) :
    (1 - walk d W) * greenMat d W = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (Restrict.det_ne_zero W))

private lemma mul_one_sub_walk (W : Finset (Site d)) :
    greenMat d W * (1 - walk d W) = 1 :=
  mul_eq_one_comm.1 (one_sub_walk_mul d W)

/-- The equation of one column of the Green matrix. -/
private lemma green_column (W : Finset (Site d)) (a b : W) :
    greenMat d W a b - ∑ m, walk d W a m * greenMat d W m b = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (one_sub_walk_mul d W) a) b
  rwa [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h

private lemma one_le_diag (hd : 1 ≤ d) (W : Finset (Site d)) (a : W) :
    1 ≤ greenMat d W a a := by
  have h := green_column d W a a
  rw [ite_eq_left rfl] at h
  have h0 : 0 ≤ ∑ m, walk d W a m * greenMat d W m a := by
    refine Finset.sum_nonneg fun m _ => mul_nonneg ?_ (greenMat_nonneg d hd W m a)
    unfold walk
    rw [Matrix.of_apply]
    split <;> positivity
  linarith

/-! ### The exit probability into `i` -/

private lemma sinkMarks (W : Finset (Site d)) (i : Site d) (lam : ℝ) (hlam : 0 < lam) :
    (gridSys d (W.erase i) lam hlam).SinkMarks (marksInto d (W.erase i) i) := by
  have key : ∀ (j : W.erase i) (a : Fin d × Bool), a ∈ marksInto d (W.erase i) i j →
      (gridNet d (W.erase i)).head j a = none := by
    intro j a ha
    have h : nbr (j : Site d) a = i := by
      simpa [marksInto] using ha
    change (if h : nbr (j : Site d) a ∈ W.erase i then some (⟨_, h⟩ : W.erase i) else none) = none
    rw [dite_eq_right]
    rw [h]
    exact Finset.notMem_erase i W
  exact key

/-- The one jump probability of a marked exit is the entry of the walk on the whole set. -/
private lemma p1_eq (W : Finset (Site d)) (i : W) (lam : ℝ) (hlam : 0 < lam)
    (j : W.erase (i : Site d)) :
    ((gridSys d (W.erase (i : Site d)) lam hlam).p1
        (marksInto d (W.erase (i : Site d)) i) j).toReal
      = walk d W ⟨j.1, Finset.mem_of_mem_erase j.2⟩ i := by
  rw [← GridNetWalk_holds d W]
  change (∑ a ∈ marksInto d (W.erase (i : Site d)) i j,
      PMF.uniformOfFintype (Fin d × Bool) a).toReal
    = ∑ a, if (gridNet d W).head ⟨j.1, Finset.mem_of_mem_erase j.2⟩ a = some i then
        (PMF.uniformOfFintype (Fin d × Bool) a).toReal else 0
  rw [ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ a, marksInto, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => if_congr ?_ rfl rfl
  change nbr (j : Site d) a = (i : Site d) ↔
    (if h : nbr (j : Site d) a ∈ W then some (⟨_, h⟩ : W) else none) = some i
  by_cases h : nbr (j : Site d) a ∈ W
  · rw [dite_eq_left h, Option.some_inj, Subtype.ext_iff]
  · rw [dite_eq_right h]
    exact ⟨fun e => (h (by rw [e]; exact i.2)).elim, fun e => by simp at e⟩

omit [NeZero d] in
private lemma sum_split (W : Finset (Site d)) (i : W) (f : W → ℝ) :
    ∑ m : W, f m
      = f i + ∑ m : W.erase (i : Site d), f ⟨m.1, Finset.mem_of_mem_erase m.2⟩ := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)]
  congr 1
  symm
  refine Finset.sum_bij (fun m _ => (⟨m.1, Finset.mem_of_mem_erase m.2⟩ : W)) ?_ ?_ ?_ ?_
  · intro m _
    refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩
    exact (Finset.mem_erase.1 m.2).1 (congrArg Subtype.val e)
  · intro a _ b _ e
    have := congrArg Subtype.val e
    exact Subtype.ext this
  · intro b hb
    have hb' : (b : Site d) ≠ (i : Site d) := fun e => (Finset.mem_erase.1 hb).1 (Subtype.ext e)
    exact ⟨⟨b.1, Finset.mem_erase.2 ⟨hb', b.2⟩⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

/-- `p_j G(i,i) = G(j,i)`: the walk reaches `i` before it leaves `W`. -/
private lemma pm_mul_diag (W : Finset (Site d)) (i : W) (lam : ℝ) (hlam : 0 < lam)
    (j : W.erase (i : Site d)) :
    (gridSys d (W.erase (i : Site d)) lam hlam).pm (marksInto d (W.erase (i : Site d)) i) j
        * greenMat d W i i
      = greenMat d W ⟨j.1, Finset.mem_of_mem_erase j.2⟩ i := by
  set g : W.erase (i : Site d) → ℝ :=
    fun m => greenMat d W ⟨m.1, Finset.mem_of_mem_erase m.2⟩ i with hg
  set q : W.erase (i : Site d) → ℝ :=
    fun m => walk d W ⟨m.1, Finset.mem_of_mem_erase m.2⟩ i with hq
  have heq : (1 - walk d (W.erase (i : Site d))) *ᵥ g = greenMat d W i i • q := by
    funext l
    have hne : (⟨l.1, Finset.mem_of_mem_erase l.2⟩ : W) ≠ i := fun e =>
      (Finset.mem_erase.1 l.2).1 (congrArg Subtype.val e)
    have h := green_column d W ⟨l.1, Finset.mem_of_mem_erase l.2⟩ i
    rw [ite_eq_right hne, sum_split d W i] at h
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have e : (walk d (W.erase (i : Site d)) *ᵥ g) l
        = ∑ m : W.erase (i : Site d), walk d W ⟨l.1, Finset.mem_of_mem_erase l.2⟩
        ⟨m.1, Finset.mem_of_mem_erase m.2⟩ * g m := rfl
    rw [e, mul_comm]
    simp only [hg, hq] at h ⊢
    linarith
  have hsol : g = greenMat d W i i • (greenMat d (W.erase (i : Site d)) *ᵥ q) := by
    have h := congrArg (fun v => greenMat d (W.erase (i : Site d)) *ᵥ v) heq
    simp only [Matrix.mulVec_mulVec, mul_one_sub_walk, Matrix.one_mulVec, Matrix.mulVec_smul] at h
    exact h
  have hpm : (gridSys d (W.erase (i : Site d)) lam hlam).pm
        (marksInto d (W.erase (i : Site d)) i) j
      = (greenMat d (W.erase (i : Site d)) *ᵥ q) j := by
    unfold Sys.pm
    refine Finset.sum_congr rfl fun m _ => ?_
    have hgreen : (gridSys d (W.erase (i : Site d)) lam hlam).net.green
        = greenMat d (W.erase (i : Site d)) := by
      change (1 - (gridNet d (W.erase (i : Site d))).P)⁻¹ = (1 - walk d (W.erase (i : Site d)))⁻¹
      rw [GridNetWalk_holds d (W.erase (i : Site d))]
    rw [hgreen, p1_eq d W i lam hlam m]
  rw [hpm, mul_comm]
  exact (congrFun hsol j).symm

/-! ### The iteration of `eq:step` -/

private lemma gen_le_one (S : Sys) (mark : ∀ i, Finset (S.A i)) {z : ℝ≥0∞} (hz : z ≤ 1)
    (h : S.V → ℕ) : S.gen mark z h ≤ 1 := by
  have h1 : S.law Set.univ ≤ 1 := by
    unfold Sys.law Net.lawG ProbabilityTheory.cond
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  calc S.gen mark z h ≤ ∫⁻ _, 1 ∂S.law := lintegral_mono fun ω => pow_le_one₀ (zero_le) hz
    _ = S.law Set.univ := lintegral_one
    _ ≤ 1 := h1

private lemma iterate_step (ex : ExitStep) (S : Sys) (mark : ∀ i, Finset (S.A i))
    (hm : S.SinkMarks mark) (x : S.V) (hp : 0 < S.pm mark x) (θ : ℝ) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (k : ℕ) :
    S.gen mark (ENNReal.ofReal (1 - θ)) (fun j => if j = x then k else 0)
      ≤ ENNReal.ofReal (Real.exp (-(k * (θ * S.pm mark x * Real.exp (-4 * θ * S.Hx mark x))))) := by
  set β := θ * S.pm mark x * Real.exp (-4 * θ * S.Hx mark x) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hz : ENNReal.ofReal (1 - θ) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  induction k with
  | zero =>
    simpa using gen_le_one S mark hz (fun j => if j = x then 0 else 0)
  | succ k ih =>
    have e : (fun j => if j = x then k + 1 else 0)
        = (fun j => if j = x then k else 0) + S.unit x := by
      funext j
      by_cases h : j = x
      · subst h
        simp [Sys.unit]
      · simp [Sys.unit, h]
    have h := ex S mark hm (fun j => if j = x then k else 0) x hp θ hθ hθ2
    rw [← e, ← hβ] at h
    set a := S.gen mark (ENNReal.ofReal (1 - θ)) (fun j => if j = x then k + 1 else 0)
    set b := S.gen mark (ENNReal.ofReal (1 - θ)) (fun j => if j = x then k else 0)
    have hb : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (gen_le_one S mark hz _)
    have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb (le_trans (le_add_right le_rfl) h)
    have hab : a.toReal + β * b.toReal ≤ b.toReal := by
      have h' := ENNReal.toReal_mono hb h
      rwa [ENNReal.toReal_add ha (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ0] at h'
    have hbk : b.toReal ≤ Real.exp (-(k * β)) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top ih
      rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at this
    refine (ENNReal.le_ofReal_iff_toReal_le ha (Real.exp_nonneg _)).2 ?_
    have h1 : 1 - β ≤ Real.exp (-β) := by
      have := Real.add_one_le_exp (-β)
      linarith
    calc a.toReal ≤ (1 - β) * b.toReal := by linarith
      _ ≤ Real.exp (-β) * Real.exp (-(k * β)) :=
          mul_le_mul h1 hbk ENNReal.toReal_nonneg (Real.exp_nonneg _)
      _ = Real.exp (-(((k + 1 : ℕ) : ℝ) * β)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-! ### `θ = 1 - exp(-t)` -/

private lemma half_le_theta {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : t / 2 ≤ 1 - Real.exp (-t) := by
  have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h2 : Real.exp (-t) ≤ (t + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : (t + 1)⁻¹ ≤ 1 - t / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

private lemma theta_le (t : ℝ) : 1 - Real.exp (-t) ≤ t := by
  have := Real.add_one_le_exp (-t)
  linarith

end Transform

open Transform

/-- **T2** (l.663-672): the restricted experiment gives `eq:transform`. -/
theorem pT2_holds : pT2 := by
  intro _ _ _ gf ls ex rb d _ hd lam hlam
  have hd1 : 1 ≤ d := by omega
  obtain ⟨cg, Cg, hcg, hCg, hfree, hle, Mg, _, hlow⟩ := gf d hd
  set M := max Mg 4 with hM
  have hM4 : 4 ≤ M := le_max_right _ _
  obtain ⟨Cs, hCs⟩ := (ls d hd).1 M (le_trans (by norm_num) hM4)
  set p0 := cg / Cg with hp0
  set C1 := Cg ^ 3 * max Cs 1 / cg with hC1
  have hp0' : 0 < p0 := div_pos hcg hCg
  have hC1' : 0 < C1 := div_pos (mul_pos (pow_pos hCg 3) (lt_max_of_lt_right one_pos)) hcg
  refine ⟨p0 / 2, 4 * C1, by positivity, by positivity, fun L hL => ⟨box d (M * L), ?_⟩⟩
  intro V hV i hi k t ht ht2
  refine (rb d hd lam hlam M hM4 L hL V hV i hi k t ht).trans ?_
  set W := box d (M * L) with hW
  have hiL : ∀ n, 1 ≤ (i : Site d) n ∧ (i : Site d) n ≤ L := fun n => by
    have h := Finset.mem_Icc.1 hi
    exact ⟨h.1 n, h.2 n⟩
  have hisup : supNorm (i : Site d) ≤ L := by
    refine (GreenFreeCut.supNorm_le_iff _ _).2 fun n => ?_
    have := hiL n
    omega
  have hfsup : supNorm (far d L) ≤ 4 * L := by
    refine (GreenFreeCut.supNorm_le_iff _ _).2 fun n => ?_
    unfold far
    split_ifs <;> omega
  have h4M : 4 * L ≤ M * L := Nat.mul_le_mul_right L hM4
  have h1M : L ≤ M * L := le_trans (by omega) h4M
  have hiW : (i : Site d) ∈ W := GreenFreeCut.mem_box_of _ _ (le_trans hisup h1M)
  have hfW : far d L ∈ W := GreenFreeCut.mem_box_of _ _ (le_trans hfsup h4M)
  have hfi : far d L ≠ (i : Site d) := by
    intro e
    have h1 : (⟨1, by omega⟩ : Fin d).val ≠ 0 := by simp
    have h2 := congrFun e ⟨1, by omega⟩
    unfold far at h2
    rw [ite_eq_right h1] at h2
    have := (hiL ⟨1, by omega⟩).1
    omega
  set iW : W := ⟨i, hiW⟩ with hiWd
  set U := W.erase (i : Site d) with hU
  set S := gridSys d U lam hlam with hS
  set mark := marksInto d U (i : Site d) with hmark
  set x : U := ⟨far d L, Finset.mem_erase.2 ⟨hfi, hfW⟩⟩ with hx
  set xW : W := ⟨far d L, hfW⟩ with hxW
  have hrpos : (0 : ℝ) < (L : ℝ) ^ ((2 : ℤ) - d) := zpow_pos (by positivity) _
  -- the Green entries
  have hGii1 : 1 ≤ greenMat d W iW iW := one_le_diag d hd1 W iW
  have hat : ∀ (A : Finset (Site d)) (a b : A), greenMat d A a b = greenAt d A a b := by
    intro A a b
    unfold greenAt
    rw [dite_eq_left ⟨a.2, b.2⟩]
  have hup : ∀ (A : Finset (Site d)) (a b : A),
      greenMat d A a b ≤ Cg * (1 + (supNorm ((a : Site d) - (b : Site d)) : ℝ)) ^ ((2 : ℤ) - d) := by
    intro A a b
    rw [hat]
    exact (hle A _ _).trans (hfree _ _).2
  have hGii : greenMat d W iW iW ≤ Cg := by
    refine (hup W iW iW).trans_eq ?_
    have : supNorm ((iW : Site d) - (iW : Site d)) = 0 :=
      Nat.le_zero.1 ((GreenFreeCut.supNorm_le_iff _ _).2 fun n => by simp)
    rw [this]
    simp
  have hGxi : cg * (L : ℝ) ^ ((2 : ℤ) - d) ≤ greenMat d W xW iW := by
    rw [hat]
    refine hlow L hL W ?_ _ _ (le_trans hfsup (by omega)) (le_trans hisup (by omega))
    intro y hy
    have h : supNorm y ≤ Mg * L := by
      refine (GreenFreeCut.supNorm_le_iff _ _).2 fun n => ?_
      have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hy n)
      omega
    exact GreenFreeCut.mem_box_of _ _ (le_trans h (Nat.mul_le_mul_right L (le_max_left _ _)))
  have hpm : ∀ j : U, S.pm mark j
      = greenMat d W ⟨j.1, Finset.mem_of_mem_erase j.2⟩ iW / greenMat d W iW iW := by
    intro j
    rw [eq_div_iff (by linarith)]
    exact pm_mul_diag d W iW lam hlam j
  have hpx : p0 * (L : ℝ) ^ ((2 : ℤ) - d) ≤ S.pm mark x := by
    rw [hpm x, hp0, div_mul_eq_mul_div]
    exact div_le_div₀ (greenMat_nonneg d hd1 W _ _) hGxi (by linarith) hGii
  have hpxpos : 0 < S.pm mark x := lt_of_lt_of_le (mul_pos hp0' hrpos) hpx
  -- the bound of `H_x`
  have hHx : S.Hx mark x ≤ C1 * loss d L := by
    set F : Site d → ℝ := fun j => (1 + (supNorm (far d L - j) : ℝ)) ^ ((2 : ℤ) - d)
      * (1 + (supNorm (j - (i : Site d)) : ℝ)) ^ (4 - 2 * (d : ℤ)) with hF
    have hF0 : ∀ j, 0 ≤ F j := fun j =>
      mul_nonneg (zpow_nonneg (by positivity) _) (zpow_nonneg (by positivity) _)
    have hsum : ∑ j ∈ W, F j ≤ Cs * (L : ℝ) ^ ((2 : ℤ) - d) * loss d L := hCs L hL i hi
    have hloss : 0 ≤ loss d L := by
      unfold loss
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL
      split_ifs
      · positivity
      · exact Real.log_nonneg (by linarith)
      · norm_num
    have hgreen : S.net.green = greenMat d U := by
      change (1 - (gridNet d U).P)⁻¹ = (1 - walk d U)⁻¹
      rw [GridNetWalk_holds d U]
    have hterm : ∀ j : U, S.net.green x j * S.pm mark j ^ 2
        ≤ Cg ^ 3 / greenMat d W iW iW ^ 2 * F j := by
      intro j
      have h1 := hup U x j
      have h2 := hup W ⟨j.1, Finset.mem_of_mem_erase j.2⟩ iW
      have h3 := greenMat_nonneg d hd1 W ⟨j.1, Finset.mem_of_mem_erase j.2⟩ iW
      have h4 := pow_le_pow_left₀ h3 h2 2
      have e : ((1 + (supNorm ((j : Site d) - (i : Site d)) : ℝ)) ^ ((2 : ℤ) - d)) ^ 2
          = (1 + (supNorm ((j : Site d) - (i : Site d)) : ℝ)) ^ (4 - 2 * (d : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul]
        congr 1
        push_cast
        ring
      rw [mul_pow, e] at h4
      rw [hgreen, hpm j, div_pow, hF, div_mul_eq_mul_div, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      refine (mul_le_mul h1 h4 (sq_nonneg _) ?_).trans_eq (by ring)
      exact mul_nonneg hCg.le (zpow_nonneg (by positivity) _)
    have hnum : ∑ j, S.net.green x j * S.pm mark j ^ 2
        ≤ Cg ^ 3 / greenMat d W iW iW ^ 2 * (max Cs 1 * (L : ℝ) ^ ((2 : ℤ) - d) * loss d L) := by
      refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
      refine (Finset.mul_sum _ _ _).symm.trans_le ?_
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) (sq_nonneg _))
      change ∑ j : U, F j.1 ≤ _
      rw [Finset.sum_coe_sort U F]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun j _ _ => hF0 j).trans (hsum.trans ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpos.le) hloss
    have hden : cg * (L : ℝ) ^ ((2 : ℤ) - d) / greenMat d W iW iW ≤ S.pm mark x := by
      rw [hpm x]
      exact div_le_div_of_nonneg_right hGxi (by linarith)
    unfold Sys.Hx
    rw [div_le_iff₀ hpxpos]
    have hB : 0 ≤ max Cs 1 * (L : ℝ) ^ ((2 : ℤ) - d) * loss d L :=
      mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hrpos.le) hloss
    refine hnum.trans ((?_ : _ ≤ C1 * loss d L
      * (cg * (L : ℝ) ^ ((2 : ℤ) - d) / greenMat d W iW iW)).trans
      (mul_le_mul_of_nonneg_left hden (mul_nonneg hC1'.le hloss)))
    have e : C1 * loss d L * (cg * (L : ℝ) ^ ((2 : ℤ) - d) / greenMat d W iW iW)
        = Cg ^ 3 / greenMat d W iW iW
          * (max Cs 1 * (L : ℝ) ^ ((2 : ℤ) - d) * loss d L) := by
      rw [hC1]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hB
    refine div_le_div_of_nonneg_left (by positivity) (by linarith) ?_
    exact le_self_pow₀ hGii1 two_ne_zero
  -- the iteration
  set θ := 1 - Real.exp (-t) with hθ
  have hθ1 : t / 2 ≤ θ := half_le_theta ht.le (by linarith)
  have hθt : θ ≤ t := theta_le t
  have hθ0 : 0 < θ := lt_of_lt_of_le (by linarith) hθ1
  have hdrive : (fun j : U => if (j : Site d) = far d L then k else 0)
      = fun j => if j = x then k else 0 := by
    funext j
    refine if_congr ?_ rfl rfl
    rw [Subtype.ext_iff]
  have hz : ENNReal.ofReal (Real.exp (-t)) = ENNReal.ofReal (1 - θ) := by
    rw [hθ, sub_sub_cancel]
  change S.gen mark _ (fun j : U => if (j : Site d) = far d L then k else 0) ≤ _
  rw [hdrive, hz]
  refine (iterate_step ex S mark (sinkMarks d W i lam hlam) x hpxpos θ hθ0 (by linarith) k).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hexp : Real.exp (-(4 * C1) * t * loss d L) ≤ Real.exp (-4 * θ * S.Hx mark x) := by
    refine Real.exp_le_exp.2 ?_
    have hH0 : 0 ≤ S.Hx mark x := by
      unfold Sys.Hx
      refine div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)) hpxpos.le
      have hg : S.net.green = greenMat d U := by
        change (1 - (gridNet d U).P)⁻¹ = (1 - walk d U)⁻¹
        rw [GridNetWalk_holds d U]
      rw [hg]
      exact greenMat_nonneg d hd1 U x j
    have := mul_le_mul hθt hHx hH0 ht.le
    nlinarith
  have hβ : t / 2 * (p0 * (L : ℝ) ^ ((2 : ℤ) - d)) * Real.exp (-(4 * C1) * t * loss d L)
      ≤ θ * S.pm mark x * Real.exp (-4 * θ * S.Hx mark x) :=
    mul_le_mul (mul_le_mul hθ1 hpx (mul_pos hp0' hrpos).le hθ0.le) hexp
      (Real.exp_nonneg _) (mul_nonneg hθ0.le hpxpos.le)
  have := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg (α := ℝ) k)
  refine le_trans (neg_le_neg this) (le_of_eq ?_)
  ring_nf

end ArwLower
