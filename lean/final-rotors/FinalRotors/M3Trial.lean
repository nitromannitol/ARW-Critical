/-
Symmetry in final rotors, the first cost estimate: the trial estimate on the two ends of an edge,
telescoped to a nearest index.
-/
import FinalRotors.M3
import FinalRotors.M0
import FinalRotors.G1a0

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace M3Trial

/-! ### Exponential tails over the labels -/

/-- The tail of `W^{1/32}` at the label `k`. -/
noncomputable def W (ζ : ℂ) (k : Z2) : ℝ := Wtail (1 / 32) ζ (toC k)

noncomputable def g (k : Z2) : ℝ := Real.exp (-(1 / 32 * M0.nl k))

noncomputable def S : ℝ := ∑' k, g k

lemma summable_g : Summable g := M0.summable_exp_nl (by norm_num)

lemma S_nonneg : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le

lemma W_pos (ζ : ℂ) (k : Z2) : 0 < W ζ k := Real.exp_pos _

lemma W_half (ζ : ℂ) (k : Z2) : Wtail (1 / 32) ζ (toC k + hhalf) = W (ζ - hhalf) k := by
  unfold W Wtail
  have a : (toC k + hhalf).re - ζ.re = (toC k).re - (ζ - hhalf).re := by
    rw [add_re, sub_re]; ring
  have b : (toC k + hhalf).im - ζ.im = (toC k).im - (ζ - hhalf).im := by
    rw [add_im, sub_im]; ring
  rw [a, b]

lemma sum_shift (s : Finset Z2) (n : Z2) : ∑ k ∈ s, g (k - n) ≤ S := by
  rw [← Finset.sum_image (f := g) (g := fun k => k - n) (s := s)
    (fun a _ b _ h => sub_left_injective h)]
  exact summable_g.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

/-- Comparison of two tails along the step from `n` to `k`. -/
lemma W_le {ζ : ℂ} {k n : Z2} {e : ℝ}
    (h : |(n 0 : ℝ) - ζ.re| + |(n 1 : ℝ) - ζ.im| + M0.nl (k - n) - e
      ≤ |(k 0 : ℝ) - ζ.re| + |(k 1 : ℝ) - ζ.im|) :
    W ζ k ≤ Real.exp (e / 32) * W ζ n * g (k - n) := by
  have w : ∀ j : Z2, W ζ j = Real.exp (-(1 / 32) * (|(j 0 : ℝ) - ζ.re| + |(j 1 : ℝ) - ζ.im|)) := by
    intro j
    simp [W, Wtail, toC]
  rw [w, w, g, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma near (t : ℝ) (m : ℤ) : |(m : ℝ) - (round t : ℝ)| - 1 / 2 ≤ |(m : ℝ) - t| := by
  have h := abs_sub_round t
  have h2 := abs_sub_le (m : ℝ) t (round t : ℝ)
  linarith

/-- A label between `round t` and `m` lies on the way from `t` to `m`. -/
lemma between (t : ℝ) (m n : ℤ) (h1 : min (round t) m ≤ n) (h2 : n ≤ max (round t) m) :
    |(n : ℝ) - t| + |(m : ℝ) - (n : ℝ)| - 1 ≤ |(m : ℝ) - t| := by
  have e : |m - round t| = |m - n| + |n - round t| := by
    rcases le_total (round t) m with h | h
    · rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      omega
    · rw [min_eq_right h] at h1
      rw [max_eq_left h] at h2
      rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
      omega
  have e' : |(m : ℝ) - (round t : ℝ)| = |(m : ℝ) - n| + |(n : ℝ) - (round t : ℝ)| := by
    exact_mod_cast e
  have h3 := near t m
  have h4 := abs_sub_round t
  have h5 := abs_sub_le (n : ℝ) (round t : ℝ) t
  rw [abs_sub_comm (round t : ℝ) t] at h5
  linarith

/-- The total of the tails over labels and the two directions. -/
noncomputable def Ntot : ℝ := 2 * (Real.exp (1 / 32) * S)

lemma Ntot_nonneg : 0 ≤ Ntot := by
  have := S_nonneg
  unfold Ntot
  positivity

lemma sum_W (ζ : ℂ) (s : Finset Z2) : ∑ k ∈ s, W ζ k ≤ Real.exp (1 / 32) * S := by
  have h : ∀ k ∈ s, W ζ k ≤ Real.exp (1 / 32) * g (k - kstar ζ) := by
    intro k _
    have w : W ζ k = Real.exp (-(1 / 32) * (|(k 0 : ℝ) - ζ.re| + |(k 1 : ℝ) - ζ.im|)) := by
      simp [W, Wtail, toC]
    rw [w, g, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have a := near ζ.re (k 0)
    have b := near ζ.im (k 1)
    have n : M0.nl (k - kstar ζ)
        = |(k 0 : ℝ) - (round ζ.re : ℝ)| + |(k 1 : ℝ) - (round ζ.im : ℝ)| := by
      simp [M0.nl, kstar]
    rw [n]
    linarith
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_shift _ _) (Real.exp_pos _).le

lemma bounded_sum (ζ : ℂ) (D : Z2 × Fin 2 → ℝ) (B : ℝ) (h0 : ∀ e, 0 ≤ D e) (hB : ∀ e, D e ≤ B) :
    Summable (fun e => W ζ e.1 * D e) ∧ ∑' e, W ζ e.1 * D e ≤ B * Ntot := by
  have hB0 : 0 ≤ B := (h0 (0, 0)).trans (hB _)
  have nn : ∀ e : Z2 × Fin 2, 0 ≤ W ζ e.1 * D e := fun e => mul_nonneg (W_pos _ _).le (h0 e)
  have fin : ∀ u : Finset (Z2 × Fin 2), ∑ e ∈ u, W ζ e.1 * D e ≤ B * Ntot := by
    intro u
    have sub : u ⊆ u.image Prod.fst ×ˢ (Finset.univ : Finset (Fin 2)) := by
      intro e he
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, Finset.mem_univ _⟩
    calc ∑ e ∈ u, W ζ e.1 * D e
        ≤ ∑ e ∈ u.image Prod.fst ×ˢ (Finset.univ : Finset (Fin 2)), B * W ζ e.1 := by
          refine (Finset.sum_le_sum fun e _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg sub fun e _ _ =>
              mul_nonneg hB0 (W_pos _ _).le)
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB e) (W_pos _ _).le
      _ = B * (2 * ∑ k ∈ u.image Prod.fst, W ζ k) := by
          rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [two_mul, mul_add]
      _ ≤ B * Ntot := by
          unfold Ntot
          exact mul_le_mul_of_nonneg_left (by linarith [sum_W ζ (u.image Prod.fst)]) hB0
  exact ⟨summable_of_sum_le nn fin, Real.tsum_le_of_sum_le nn fin⟩

/-! ### Telescoping to a nearest label -/

lemma line (f : ℤ → ℝ) (a b : ℤ) :
    |f b - f a| ≤ ∑ m ∈ Finset.Ico (min a b) (max a b), |f (m + 1) - f m| := by
  have up : ∀ a b : ℤ, a ≤ b → |f b - f a| ≤ ∑ m ∈ Finset.Ico a b, |f (m + 1) - f m| := by
    intro a b h
    induction b, h using Int.le_induction with
    | base => simp
    | succ n hn ih =>
      have e : Finset.Ico a (n + 1) = insert n (Finset.Ico a n) := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [e, Finset.sum_insert (by simp)]
      have t := abs_sub_le (f (n + 1)) (f n) (f a)
      linarith
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact up a b h
  · rw [min_eq_right h, max_eq_left h, abs_sub_comm]
    exact up b a h

/-- The edges of the path from `c` to `k`: first in the coordinate `0`, then in the coordinate
`1`. -/
noncomputable def path (c k : Z2) : Finset (Z2 × Fin 2) :=
  (Finset.Ico (min (c 0) (k 0)) (max (c 0) (k 0))).image (fun m => (![m, c 1], 0))
    ∪ (Finset.Ico (min (c 1) (k 1)) (max (c 1) (k 1))).image (fun m => (![k 0, m], 1))

lemma along (a : Z2 → ℝ) (c k : Z2) :
    |a k - a c| ≤ ∑ e ∈ path c k, |a (e.1 + unitStep e.2) - a e.1| := by
  have disj : Disjoint
      ((Finset.Ico (min (c 0) (k 0)) (max (c 0) (k 0))).image
        (fun m => ((![m, c 1], 0) : Z2 × Fin 2)))
      ((Finset.Ico (min (c 1) (k 1)) (max (c 1) (k 1))).image (fun m => (![k 0, m], 1))) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    exact absurd (congrArg Prod.snd h) (by simp)
  unfold path
  rw [Finset.sum_union disj, Finset.sum_image, Finset.sum_image]
  rotate_left
  · intro m _ n _ h
    simpa using congrFun (congrArg Prod.fst h) 1
  · intro m _ n _ h
    simpa using congrFun (congrArg Prod.fst h) 0
  have s0 : ∀ m : ℤ, (![m, c 1] : Z2) + unitStep 0 = ![m + 1, c 1] := by
    intro m
    funext i
    fin_cases i <;> simp [unitStep]
  have s1 : ∀ m : ℤ, (![k 0, m] : Z2) + unitStep 1 = ![k 0, m + 1] := by
    intro m
    funext i
    fin_cases i <;> simp [unitStep]
  have h0 := line (fun m => a ![m, c 1]) (c 0) (k 0)
  have h1 := line (fun m => a ![k 0, m]) (c 1) (k 1)
  have ec : (![c 0, c 1] : Z2) = c := by
    funext i
    fin_cases i <;> rfl
  have ek : (![k 0, k 1] : Z2) = k := by
    funext i
    fin_cases i <;> rfl
  simp only [ec, ek] at h0 h1
  simp only [s0, s1]
  have t := abs_sub_le (a k) (a ![k 0, c 1]) (a c)
  linarith

lemma path_tail (ζ : ℂ) (k : Z2) (e : Z2 × Fin 2) (he : e ∈ path (kstar ζ) k) :
    W ζ k ≤ Real.exp (1 / 16) * W ζ e.1 * g (k - e.1) := by
  have h16 : (1 / 16 : ℝ) = 2 / 32 := by norm_num
  rw [h16]
  refine W_le ?_
  have c0 : kstar ζ 0 = round ζ.re := rfl
  have c1 : kstar ζ 1 = round ζ.im := rfl
  have nl : ∀ n : Z2, M0.nl (k - n) = |(k 0 : ℝ) - n 0| + |(k 1 : ℝ) - n 1| := by
    intro n
    simp [M0.nl]
  rcases Finset.mem_union.mp he with h | h
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ico, c0] at hm
    have a := between ζ.re (k 0) m hm.1 hm.2.le
    have b := near ζ.im (k 1)
    have b' := abs_sub_round ζ.im
    rw [abs_sub_comm] at b'
    rw [nl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, c1]
    linarith
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ico, c1] at hm
    have a := between ζ.im (k 1) m hm.1 hm.2.le
    rw [nl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero]
    linarith

/-- The constant of the telescoping. -/
noncomputable def Mtel : ℝ := Real.exp (1 / 16) * S

lemma Mtel_nonneg : 0 ≤ Mtel := mul_nonneg (Real.exp_pos _).le S_nonneg

lemma tele (ζ : ℂ) (a : Z2 → ℝ)
    (ha : Summable fun e : Z2 × Fin 2 => W ζ e.1 * |a (e.1 + unitStep e.2) - a e.1|) :
    ∑' k, W ζ k * |a k - a (kstar ζ)|
      ≤ Mtel * ∑' e : Z2 × Fin 2, W ζ e.1 * |a (e.1 + unitStep e.2) - a e.1| := by
  set D : Z2 × Fin 2 → ℝ := fun e => |a (e.1 + unitStep e.2) - a e.1| with hD
  set c := kstar ζ with hc
  have D0 : ∀ e, 0 ≤ D e := fun e => abs_nonneg _
  have nn : ∀ k, 0 ≤ W ζ k * |a k - a c| := fun k => mul_nonneg (W_pos _ _).le (abs_nonneg _)
  refine Real.tsum_le_of_sum_le nn fun s => ?_
  set U := s.biUnion fun k => path c k with hU
  have h1 : ∑ k ∈ s, W ζ k * |a k - a c|
      ≤ ∑ k ∈ s, ∑ e ∈ U, if e ∈ path c k then W ζ k * D e else 0 := by
    refine Finset.sum_le_sum fun k hk => ?_
    have sub : path c k ⊆ U := Finset.subset_biUnion_of_mem (fun k => path c k) hk
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr sub, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (along a c k) (W_pos _ _).le
  have h2 : ∀ e ∈ U, (∑ k ∈ s, if e ∈ path c k then W ζ k * D e else 0)
      ≤ Mtel * (W ζ e.1 * D e) := by
    intro e _
    have each : ∀ k ∈ s, (if e ∈ path c k then W ζ k * D e else 0)
        ≤ Real.exp (1 / 16) * (W ζ e.1 * D e) * g (k - e.1) := by
      intro k _
      split_ifs with h
      · refine (mul_le_mul_of_nonneg_right (path_tail ζ k e h) (D0 e)).trans (le_of_eq ?_)
        ring
      · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (W_pos _ _).le (D0 e)))
          (Real.exp_pos _).le
    refine (Finset.sum_le_sum each).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_shift s e.1)
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (W_pos _ _).le (D0 e)))).trans (le_of_eq ?_)
    unfold Mtel
    ring
  refine h1.trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ Mtel_nonneg
  exact ha.sum_le_tsum U fun e _ => mul_nonneg (W_pos _ _).le (D0 e)

/-! ### The weighted means over the references -/

lemma pair_summable (Cst σ : ℝ) (hσ : 0 < σ) (s : Scale) (one : Bool) (ζ : ℂ) (F : Z2 × Z2 → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hF : ∀ a : Z2 × Z2, Compatible a.1 a.2 → |F a| ≤ L * (1 + M0.nl a.1)) :
    Summable fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * F a := by
  obtain ⟨c, C, hc, hC, hw⟩ := M0.wt_decay Cst σ hσ s one ζ
  obtain ⟨h, h0, hs, M, hM, hb⟩ := M0.pair_bound hc hC hw
    (fun k ℓ hk => M0.wt_eq_zero Cst σ s one ζ hk)
  have hp : Summable fun a : Z2 × Z2 => h a.1 * h a.2 := hs.mul_of_nonneg hs h0 h0
  refine Summable.of_norm_bounded (hp.mul_left (L * M)) fun a => ?_
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hk : Compatible a.1 a.2
  swap
  · rw [M0.wt_eq_zero Cst σ s one ζ hk, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hL hM) (mul_nonneg (h0 _) (h0 _))
  have n := M0.nl_nonneg a.1
  have sq : 1 + M0.nl a.1 ≤ (1 + M0.nl a.1) ^ 2 := by nlinarith
  calc |wt_a Cst σ s one ζ a.1 a.2| * |F a|
      ≤ |wt_a Cst σ s one ζ a.1 a.2| * (L * (1 + M0.nl a.1) ^ 2) :=
        mul_le_mul_of_nonneg_left ((hF a hk).trans (mul_le_mul_of_nonneg_left sq hL)) (abs_nonneg _)
    _ = L * (|wt_a Cst σ s one ζ a.1 a.2| * (1 + M0.nl a.1) ^ 2) := by ring
    _ ≤ L * (M * (h a.1 * h a.2)) := mul_le_mul_of_nonneg_left (hb _ _) hL
    _ = L * M * (h a.1 * h a.2) := by ring

lemma marg_fst (w : Z2 → Z2 → ℝ) (f : Z2 → ℝ)
    (hs : Summable fun a : Z2 × Z2 => w a.1 a.2 * f a.1) :
    ∑' a : Z2 × Z2, w a.1 a.2 * f a.1 = ∑' k, (∑' ℓ, w k ℓ) * f k := by
  rw [hs.tsum_prod]
  refine tsum_congr fun k => ?_
  show ∑' ℓ, w k ℓ * f k = (∑' ℓ, w k ℓ) * f k
  exact tsum_mul_right

lemma marg_snd (w : Z2 → Z2 → ℝ) (f : Z2 → ℝ)
    (hs : Summable fun a : Z2 × Z2 => w a.1 a.2 * f a.2) :
    ∑' a : Z2 × Z2, w a.1 a.2 * f a.2 = ∑' ℓ, (∑' k, w k ℓ) * f ℓ := by
  have hs' : Summable fun a : Z2 × Z2 => w a.2 a.1 * f a.1 :=
    hs.comp_injective (Equiv.prodComm Z2 Z2).injective
  have e : ∑' a : Z2 × Z2, w a.1 a.2 * f a.2 = ∑' a : Z2 × Z2, w a.2 a.1 * f a.1 :=
    ((Equiv.prodComm Z2 Z2).tsum_eq fun a => w a.1 a.2 * f a.2).symm
  rw [e]
  exact marg_fst (fun a b => w b a) f hs'

lemma mean_k (Cst σ : ℝ) (hσ : 0 < σ) (s : Scale) (one : Bool) (ζ : ℂ) (f : Z2 → ℝ)
    (hf : M0.Lin f) :
    ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * f a.1
      = ∑' k, (∑' ℓ, wt_a Cst σ s one ζ k ℓ) * f k := by
  obtain ⟨L, hL, h⟩ := hf
  exact marg_fst (wt_a Cst σ s one ζ) f
    (pair_summable Cst σ hσ s one ζ (fun a => f a.1) L hL fun a _ => h a.1)

lemma mean_l (Cst σ : ℝ) (hσ : 0 < σ) (s : Scale) (one : Bool) (ζ : ℂ) (f : Z2 → ℝ)
    (hf : M0.Lin f) :
    ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * f a.2
      = ∑' ℓ, (∑' k, wt_a Cst σ s one ζ k ℓ) * f ℓ := by
  obtain ⟨L, hL, h⟩ := hf
  refine marg_snd (wt_a Cst σ s one ζ) f
    (pair_summable Cst σ hσ s one ζ (fun a => f a.2) (3 * L) (by positivity) fun a ha => ?_)
  refine (h a.2).trans ?_
  have n := M0.nl_le_of_compatible ha
  have n0 := M0.nl_nonneg a.1
  nlinarith

/-! ### The two potentials -/

lemma stepVal_add (F G : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) :
    stepVal (fun i y => F i y + G i y) x d = stepVal F x d + stepVal G x d := by
  fin_cases d <;> simp [stepVal] <;> ring

lemma stepVal_const (c : ℂ) (x : Z2) (d : Fin 4) :
    stepVal (constField c) x d = (c * (starRingEnd ℂ) (toC (step d))).re := by
  fin_cases d <;> simp [stepVal, constField, step, toC, Complex.mul_re]

lemma zero_mem_fund (q : Z2) (hq : q ≠ 0) : (0 : Z2) ∈ fund q := by
  have h0 : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
  have hq' : toC q ≠ 0 := by
    intro h
    apply hq
    funext i
    have a := congrArg Complex.re h
    have b := congrArg Complex.im h
    simp [toC] at a b
    fin_cases i
    · simpa using a
    · simpa using b
  have hN : 0 < NN q := Complex.normSq_pos.2 hq'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, hN]

lemma exists_pot {q m : Z2} (T : TorusFields q m) (hq : q ≠ 0) (ℓ : Z2) :
    ∃ P, IsPot q (T.al0 ℓ) P := by
  obtain ⟨P, hper, hgrad⟩ := T.al0_grad ℓ
  have hfin := G1a0.fund_finite hq
  have hne : hfin.toFinset.Nonempty :=
    ⟨0, by rw [Set.Finite.mem_toFinset]; exact zero_mem_fund q hq⟩
  set c : ℝ := (∑ x ∈ hfin.toFinset, P x) / hfin.toFinset.card with hc
  refine ⟨fun x => P x - c, fun x z => by simp only [hper], fun i x => by rw [hgrad]; ring, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, hc, mul_div_cancel₀, sub_self]
  exact_mod_cast hne.card_pos.ne'

/-- The reference potential gradient changes by at most `2` under a unit step. -/
lemma al_change {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (x ℓ : Z2) (j : Fin 2) (d : Fin 4) :
    |stepVal (T.al ζ (ℓ + unitStep j)) x d - stepVal (T.al ζ ℓ) x d| ≤ 2 := by
  obtain ⟨cyc, hc⟩ := T.unit_al ℓ j
  set w : ℂ := toC (unitStep j) / (starRingEnd ℂ) (toC q) with hw
  set G : Fin 2 → Z2 → ℝ :=
    fun i x => T.al0 (ℓ + unitStep j) i x + constField w i x - T.al0 ℓ i x with hG
  have hGb : ∀ i y, |G i y| ≤ 2 := by
    intro i y
    fin_cases i
    · have := hc 1 (y - unitStep 1)
      simp only [dualRot, one_ne_zero, if_false, sub_add_cancel] at this
      change |G 0 y| ≤ 2
      rw [this]
      exact M0.abs_flow_le cyc _ _
    · have := hc 0 (y - unitStep 0)
      simp only [dualRot, if_true, sub_add_cancel] at this
      change |G 1 y| ≤ 2
      rw [← abs_neg, this]
      exact M0.abs_flow_le cyc _ _
  have e : T.al ζ (ℓ + unitStep j) = fun i y => T.al ζ ℓ i y + G i y := by
    funext i y
    have hc' : toC (ℓ + unitStep j) = toC ℓ + toC (unitStep j) := by
      apply Complex.ext <;> simp [toC]
    have hf : constField ((toC (ℓ + unitStep j) + hhalf - ζ) / (starRingEnd ℂ) (toC q)) i y
        = constField ((toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q)) i y + constField w i y := by
      have e : (toC (ℓ + unitStep j) + hhalf - ζ) / (starRingEnd ℂ) (toC q)
          = (toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q) + w := by
        rw [hc', hw]
        ring
      rw [e]
      unfold constField
      split_ifs <;> simp
    simp only [TorusFields.al, hG]
    rw [hf]
    ring
  rw [e, stepVal_add, add_sub_cancel_left]
  unfold stepVal
  split_ifs
  · exact hGb _ _
  · exact hGb _ _
  · rw [abs_neg]; exact hGb _ _
  · rw [abs_neg]; exact hGb _ _

/-- The face to the right of the edge `(x, d)`. -/
def fR (x : Z2) (d : Fin 4) : Z2 :=
  ![x - unitStep 1, x, x - unitStep 0, x - unitStep 0 - unitStep 1] d

/-- The face to the left. -/
def fL (x : Z2) (d : Fin 4) : Z2 :=
  ![x, x - unitStep 0, x - unitStep 0 - unitStep 1, x - unitStep 1] d

lemma face_diff (x : Z2) (d : Fin 4) : toC (fL x d) - toC (fR x d) = I * toC (step d) := by
  fin_cases d <;> apply Complex.ext <;> simp [fL, fR, toC, step, unitStep]

lemma face_near (x : Z2) (d : Fin 4) :
    ‖toC (fR x d) + hhalf - toC x‖ ≤ 2 ∧ ‖toC (fL x d) + hhalf - toC x‖ ≤ 2 := by
  have hr : hhalf.re = 1 / 2 := by simp [hhalf]
  have hi : hhalf.im = 1 / 2 := by simp [hhalf]
  have low : ∀ t : ℝ, |t - 1 + 1 / 2 - t| = 1 / 2 := fun t => by
    rw [show t - 1 + 1 / 2 - t = -(1 / 2) by ring, abs_neg, abs_of_nonneg (by norm_num)]
  constructor <;> refine (norm_le_abs_re_add_abs_im _).trans ?_ <;>
    fin_cases d <;> simp [fL, fR, toC, unitStep, hr, hi, low] <;>
    norm_num [abs_of_nonneg, abs_of_nonpos, low]

lemma stream_diff (q : Z2) (F : Fin 2 → Z2 → ℝ) (H : Z2 → ℝ) (h : IsStream q F H) (x : Z2)
    (d : Fin 4) : H (fL x d) - H (fR x d) = stepVal F x d := by
  have a := h.2.1
  have s01 : ∀ y : Z2, y - unitStep 0 + unitStep 0 = y := fun y => sub_add_cancel _ _
  fin_cases d
  · have e := a 1 (x - unitStep 1)
    rw [sub_add_cancel] at e
    simpa [fL, fR, stepVal, dualRot] using e
  · have e := a 0 (x - unitStep 0)
    rw [sub_add_cancel] at e
    simp [fL, fR, stepVal, dualRot] at e ⊢
    linarith
  · have e := a 1 (x - unitStep 0 - unitStep 1)
    rw [sub_add_cancel] at e
    simp [fL, fR, stepVal, dualRot] at e ⊢
    linarith
  · have e := a 0 (x - unitStep 0 - unitStep 1)
    have c : x - unitStep 0 - unitStep 1 + unitStep 0 = x - unitStep 1 := by abel
    simp [fL, fR, stepVal, dualRot] at e ⊢
    rw [c] at e
    linarith

lemma Et_diff {q m : Z2} {T : TorusFields q m} {R : RotorFields T} {Cst σ C : ℝ} {s : Scale}
    {one : Bool} {lam θ : ℂ} (F : TrialFields T R Cst σ C s one lam θ) (x : Z2) (d : Fin 4) :
    F.Fs (fL x d) - F.Fs (fR x d) = stepVal F.Et x d := by
  have c : x - unitStep 1 - unitStep 0 = x - unitStep 0 - unitStep 1 := by abel
  fin_cases d <;> simp [fL, fR, stepVal, TrialFields.Et, c]

lemma alt_diff {q m : Z2} {T : TorusFields q m} {R : RotorFields T} {Cst σ C : ℝ} {s : Scale}
    {one : Bool} {lam θ : ℂ} (F : TrialFields T R Cst σ C s one lam θ) (x : Z2) (d : Fin 4) :
    F.Fp (x + step d) - F.Fp x = stepVal F.alt x d := by
  have h0 : step 0 = unitStep 0 := by decide
  have h1 : step 1 = unitStep 1 := by decide
  have h2 : x + step 2 = x - unitStep 0 := by
    have : step 2 = -unitStep 0 := by decide
    rw [this, sub_eq_add_neg]
  have h3 : x + step 3 = x - unitStep 1 := by
    have : step 3 = -unitStep 1 := by decide
    rw [this, sub_eq_add_neg]
  fin_cases d <;> simp [stepVal, TrialFields.alt, h0, h1, h2, h3]

lemma pot_diff (q : Z2) (F : Fin 2 → Z2 → ℝ) (P : Z2 → ℝ) (h : IsPot q F P) (x : Z2) (d : Fin 4) :
    P (x + step d) - P x = stepVal F x d := by
  have a := h.2.1
  have h0 : step 0 = unitStep 0 := by decide
  have h1 : step 1 = unitStep 1 := by decide
  have h2 : x + step 2 = x - unitStep 0 := by
    have : step 2 = -unitStep 0 := by decide
    rw [this, sub_eq_add_neg]
  have h3 : x + step 3 = x - unitStep 1 := by
    have : step 3 = -unitStep 1 := by decide
    rw [this, sub_eq_add_neg]
  fin_cases d
  · simp [stepVal, a, h0]
  · simp [stepVal, a, h1]
  · simp [stepVal, a, h2]
  · simp [stepVal, a, h3]

end M3Trial

open M3Trial in
theorem m3_trial_holds : m3_trial := by
  intro hx hk _ c0 Cu Cst C _ _
  set K : ℝ := max (2 * Ntot) (|C| * (Mtel + 1)) with hK
  refine ⟨K, 1, one_pos, fun σ hσ _ => ⟨1, fun one lam q m _ hQ T R _ θ s F x d => ?_⟩⟩
  intro ζ
  have hq : q ≠ 0 := by
    rintro rfl
    have h0 : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
    rw [h0, norm_zero] at hQ
    linarith
  have err : 0 ≤ epsOf lam q m / NN q := div_nonneg (norm_nonneg _) (Complex.normSq_nonneg _)
  have N0 := Ntot_nonneg
  have M0' := Mtel_nonneg
  -- the change of the two currents under a unit step of the label
  have dE : ∀ e : Z2 × Fin 2,
      |stepVal (T.E ζ (e.1 + unitStep e.2)) x d - stepVal (T.E ζ e.1) x d| ≤ 1 := by
    intro e
    have h := (hk q m T hq).1 ζ x e.1 (e.1 + unitStep e.2) ⟨e.2, Or.inl rfl⟩
    rcases h with h | ⟨i, j, _, hi, hj, h0⟩
    · have := congrFun h d
      simp only [Pi.zero_apply] at this
      rw [this, abs_zero]
      exact zero_le_one
    · by_cases a : d = i
      · subst a
        exact le_of_eq ((congrArg abs hi).trans abs_one)
      by_cases b : d = j
      · subst b
        exact le_of_eq ((congrArg abs hj).trans (by rw [abs_neg, abs_one]))
      exact le_of_eq_of_le ((congrArg abs (h0 d a b)).trans abs_zero) zero_le_one
  have BE := bounded_sum ζ _ 1 (fun e => abs_nonneg _) dE
  have BP := bounded_sum (ζ - hhalf) _ 2 (fun e => abs_nonneg _)
    (fun e => al_change T ζ x e.1 e.2 d)
  have eBE : termBE T ζ x d = fun e => W ζ e.1
      * |stepVal (T.E ζ (e.1 + unitStep e.2)) x d - stepVal (T.E ζ e.1) x d| := rfl
  have eBP : termBP T ζ x d = fun e => W (ζ - hhalf) e.1
      * |stepVal (T.al ζ (e.1 + unitStep e.2)) x d - stepVal (T.al ζ e.1) x d| := by
    funext e
    unfold termBP
    rw [W_half]
  have sE : Summable (termBE T ζ x d) := by rw [eBE]; exact BE.1
  have sP : Summable (termBP T ζ x d) := by rw [eBP]; exact BP.1
  have leE : sumBE T ζ x d ≤ K := by
    unfold sumBE
    rw [eBE]
    exact BE.2.trans (le_trans (by linarith) (le_max_left _ _))
  have leP : sumBP T ζ x d ≤ K := by
    unfold sumBP
    rw [eBP]
    exact BP.2.trans (le_max_left _ _)
  have nE : 0 ≤ sumBE T ζ x d := by
    unfold sumBE
    rw [eBE]
    exact tsum_nonneg fun e => mul_nonneg (W_pos _ _).le (abs_nonneg _)
  have nP : 0 ≤ sumBP T ζ x d := by
    unfold sumBP
    rw [eBP]
    exact tsum_nonneg fun e => mul_nonneg (W_pos _ _).le (abs_nonneg _)
  -- from the telescoped sum to the constant
  have fin : ∀ X S1 B : ℝ, 0 ≤ B → 0 ≤ S1 → S1 ≤ Mtel * B →
      X ≤ C * (σ ^ 2 * S1 + epsOf lam q m / NN q) → X ≤ K * (σ ^ 2 * B + epsOf lam q m / NN q) := by
    intro X S1 B hB h1 h2 h3
    have s2 := sq_nonneg σ
    have a : σ ^ 2 * S1 + epsOf lam q m / NN q
        ≤ (Mtel + 1) * (σ ^ 2 * B + epsOf lam q m / NN q) := by
      have b := mul_le_mul_of_nonneg_left h2 s2
      nlinarith [mul_nonneg s2 hB, mul_nonneg M0' err]
    have a0 : 0 ≤ σ ^ 2 * S1 + epsOf lam q m / NN q := add_nonneg (mul_nonneg s2 h1) err
    have rhs : 0 ≤ σ ^ 2 * B + epsOf lam q m / NN q := add_nonneg (mul_nonneg s2 hB) err
    calc X ≤ C * (σ ^ 2 * S1 + epsOf lam q m / NN q) := h3
      _ ≤ |C| * (σ ^ 2 * S1 + epsOf lam q m / NN q) := mul_le_mul_of_nonneg_right (le_abs_self _) a0
      _ ≤ |C| * ((Mtel + 1) * (σ ^ 2 * B + epsOf lam q m / NN q)) :=
          mul_le_mul_of_nonneg_left a (abs_nonneg _)
      _ = |C| * (Mtel + 1) * (σ ^ 2 * B + epsOf lam q m / NN q) := by ring
      _ ≤ K * (σ ^ 2 * B + epsOf lam q m / NN q) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) rhs
  refine ⟨sE, sP, leE, leP, ?_, ?_⟩
  · choose H hH using (hx q m T hq).1
    set a : Z2 → ℝ := fun k => stepVal (T.E ζ k) x d with ha
    have U : ∀ k : Z2, H k (fL x d) - H k (fR x d)
        + ((toC k - ζ) * (starRingEnd ℂ) (I * (toC (fL x d) - toC (fR x d)) / toC q)).re = a k := by
      intro k
      have c : (toC k - ζ) * (starRingEnd ℂ) (I * (toC (fL x d) - toC (fR x d)) / toC q)
          = (ζ - toC k) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d)) := by
        have i : I * (I * toC (step d)) = -toC (step d) := by
          rw [← mul_assoc, I_mul_I, neg_one_mul]
        rw [face_diff, i, map_div₀, map_neg]
        ring
      rw [stream_diff q _ _ (hH k), c, ← stepVal_const, ← stepVal_add]
      rfl
    have est := F.est_s H hH x (fR x d) (fL x d) (face_near x d).1 (face_near x d).2
      (a (kstar ζ)) (1 / 32) (Or.inl rfl)
    rw [show zetaAt T lam θ x = ζ from rfl] at est
    simp only [U] at est
    rw [Et_diff] at est
    have mean : Etil T Cst σ s one ζ x d = ∑' k, (∑' ℓ, wt_a Cst σ s one ζ k ℓ) * a k :=
      mean_k Cst σ hσ s one ζ a (M0.lin_E T ζ x d)
    rw [← mean] at est
    have t := tele ζ a BE.1
    exact fin _ _ _ nE (tsum_nonneg fun k => mul_nonneg (W_pos _ _).le (abs_nonneg _)) t est
  · choose P hP using exists_pot T hq
    set b : Z2 → ℝ := fun ℓ => stepVal (T.al ζ ℓ) x d with hb
    have U : ∀ ℓ : Z2, P ℓ (x + step d) - P ℓ x
        + ((toC ℓ + hhalf - ζ) * (starRingEnd ℂ) ((toC (x + step d) - toC x) / toC q)).re
          = b ℓ := by
      intro ℓ
      have c : (toC ℓ + hhalf - ζ) * (starRingEnd ℂ) ((toC (x + step d) - toC x) / toC q)
          = (toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d)) := by
        rw [Circuit.toC_add, add_sub_cancel_left, map_div₀]
        ring
      rw [pot_diff q _ _ (hP ℓ), c, ← stepVal_const, ← stepVal_add]
      rfl
    have near0 : ‖toC x - toC x‖ ≤ 2 := by simp
    have near1 : ‖toC (x + step d) - toC x‖ ≤ 2 := by
      rw [Circuit.toC_add, add_sub_cancel_left]
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      fin_cases d <;> simp [toC, step] <;> norm_num
    have est := F.est_p P hP x x (x + step d) near0 near1 (b (kstar (ζ - hhalf))) (1 / 32)
      (Or.inl rfl)
    rw [show zetaAt T lam θ x = ζ from rfl] at est
    simp only [U] at est
    rw [alt_diff] at est
    simp only [W_half] at est
    have mean : altil T Cst σ s one ζ x d = ∑' ℓ, (∑' k, wt_a Cst σ s one ζ k ℓ) * b ℓ :=
      mean_l Cst σ hσ s one ζ b (M0.lin_al T ζ x d)
    rw [← mean] at est
    have t := tele (ζ - hhalf) b BP.1
    have eP : sumBP T ζ x d = ∑' e : Z2 × Fin 2, W (ζ - hhalf) e.1
        * |b (e.1 + unitStep e.2) - b e.1| := by
      unfold sumBP
      rw [eBP]
    rw [← eP] at t
    exact fin _ _ _ nP (tsum_nonneg fun k => mul_nonneg (W_pos _ _).le (abs_nonneg _)) t est

end FinalRotors

#print axioms FinalRotors.m3_trial_holds
