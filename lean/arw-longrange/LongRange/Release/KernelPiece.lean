/-
The step law of the walk on a large odd torus is a `Kernel` with a constant which depends on the
dimension only, its atoms are small for small `α`, and the chain it defines is admissible
(lines 95-99, `eq:walk`).
-/
import LongRange.StageBRelease
import LongRange.WalkShells
import LongRange.Model.WalkConv
import LongRange.Bridge.BridgeChainPiece

open ArwMonotonicity

namespace ArwLongrange
namespace StageB
namespace Release

variable {d N : ℕ} [NeZero N]

private lemma step_nonneg (α : ℝ) (x : Torus d N) : 0 ≤ torusStep α x :=
  mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun _ _ => WalkConv.weight_nn _ _))
    (WalkConv.weight_nn _ _)

private lemma step_le_eps {α : ℝ} (hα : 0 < α) (x : Torus d N) : torusStep α x ≤ torusEps d N α :=
  mul_le_of_le_one_right (inv_nonneg.2 (Finset.sum_nonneg fun _ _ => WalkConv.weight_nn _ _))
    (WalkShells.weight_le_one hα _)

private lemma norm_neg (z : Torus d N) : euclNorm (torusLift (-z)) = euclNorm (torusLift z) := by
  have _ := ‹NeZero N›
  unfold euclNorm torusLift
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Int.natAbs_eq_natAbs_iff.1 (ZMod.natAbs_valMinAbs_neg (z i)) with h | h <;> simp [h]

private lemma lift_eq_zero_iff (z : Torus d N) : torusLift z = 0 ↔ z = 0 := by
  have _ := ‹NeZero N›
  simp only [funext_iff, torusLift, Pi.zero_apply, ZMod.valMinAbs_eq_zero]

private lemma step_neg (α : ℝ) (z : Torus d N) : torusStep α (-z) = torusStep α z := by
  unfold torusStep torusWeight weight
  simp only [lift_eq_zero_iff, neg_eq_zero, norm_neg]

private lemma step_zero (α : ℝ) : torusStep α (0 : Torus d N) = 0 := by
  unfold torusStep torusWeight
  rw [(lift_eq_zero_iff (0 : Torus d N)).2 rfl, WalkConv.weight_zero, mul_zero]

private lemma one_le_lift {x : Torus d N} (hx : x ≠ 0) : 1 ≤ euclNorm (torusLift x) :=
  WalkConv.one_le_norm _ (mt (lift_eq_zero_iff x).1 hx)

private lemma norm_add (a b : Torus d N) :
    euclNorm (torusLift (a + b)) ≤ euclNorm (torusLift a) + euclNorm (torusLift b) := by
  have _ := ‹NeZero N›
  refine le_trans ?_ (WalkConv.euclNorm_add _ _)
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.2 ?_)
  have h := ZMod.natAbs_valMinAbs_add_le (a i) (b i)
  have h' : |(a i + b i).valMinAbs| ≤ |(a i).valMinAbs + (b i).valMinAbs| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast h
  exact_mod_cast h'

private lemma conv_one (α : ℝ) (v : Torus d N) :
    convPow (fun w : Torus d N => torusStep α w) 1 v = torusStep α v := by
  change ∑' y, torusStep α y * (if v - y = 0 then (1 : ℝ) else 0) = torusStep α v
  rw [tsum_eq_single v]
  · simp
  · intro y hy
    rw [ite_eq_right (sub_ne_zero.2 (Ne.symm hy)), mul_zero]

private lemma conv_two (α : ℝ) (v : Torus d N) :
    convPow (fun w : Torus d N => torusStep α w) 2 v
      = ∑ a, torusStep α a * torusStep α (v - a) := by
  change ∑' a, torusStep α a * convPow (fun w : Torus d N => torusStep α w) 1 (v - a) = _
  simp only [conv_one, tsum_fintype]

private lemma two_steps (α : ℝ) (x y : Torus d N) :
    ∑ z, torusStep α (z - x) * torusStep α (y - z)
      = convPow (fun w : Torus d N => torusStep α w) 2 (y - x) := by
  rw [conv_two, ← Equiv.sum_comp (Equiv.subRight x)
    (fun a => torusStep α a * torusStep α (y - x - a))]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right]

private lemma squares (α : ℝ) :
    ∑ z : Torus d N, torusStep α z ^ 2 = convPow (fun w : Torus d N => torusStep α w) 2 0 := by
  rw [conv_two]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [zero_sub, step_neg, sq]

/-- Line 99: a displacement at least half as long costs at most `2 ^ (d + 1)`. -/
private lemma step_half {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) {h b : Torus d N} (hh : h ≠ 0)
    (hb : euclNorm (torusLift h) ≤ 2 * euclNorm (torusLift b)) :
    torusStep α b ≤ (2 : ℝ) ^ (d + 1) * torusStep α h := by
  have h1 := one_le_lift hh
  have hb0 : b ≠ 0 := by
    intro h0
    rw [(lift_eq_zero_iff b).2 h0, WalkConv.euclNorm_zero] at hb
    linarith
  set s : ℝ := (d : ℝ) + α with hs
  have hs0 : 0 ≤ s := add_nonneg (Nat.cast_nonneg _) hα.1.le
  have hw : torusWeight α b ≤ (2 : ℝ) ^ (d + 1) * torusWeight α h := by
    unfold torusWeight
    rw [WalkConv.weight_ne α _ (mt (lift_eq_zero_iff b).1 hb0),
      WalkConv.weight_ne α _ (mt (lift_eq_zero_iff h).1 hh), ← hs]
    have hhalf : (0 : ℝ) < euclNorm (torusLift h) / 2 := by linarith
    refine (Real.rpow_le_rpow_of_nonpos hhalf (by linarith) (neg_nonpos.2 hs0)).trans ?_
    rw [Real.div_rpow (by linarith) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    push_cast
    linarith [hα.2]
  unfold torusStep
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hw
    (inv_nonneg.2 (Finset.sum_nonneg fun _ _ => WalkConv.weight_nn _ _))

private lemma step_anti {α : ℝ} (hα : 0 < α) {a b : Torus d N} (hb : b ≠ 0)
    (h : euclNorm (torusLift b) ≤ euclNorm (torusLift a)) : torusStep α a ≤ torusStep α b := by
  have h1 := one_le_lift hb
  have ha : a ≠ 0 := by
    intro h0
    rw [(lift_eq_zero_iff a).2 h0, WalkConv.euclNorm_zero] at h
    linarith
  unfold torusStep torusWeight
  refine mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.2 (Finset.sum_nonneg fun _ _ => WalkConv.weight_nn _ _))
  rw [WalkConv.weight_ne α _ (mt (lift_eq_zero_iff a).1 ha),
    WalkConv.weight_ne α _ (mt (lift_eq_zero_iff b).1 hb)]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) h
    (neg_nonpos.2 (add_nonneg (Nat.cast_nonneg _) hα.le))

/-- Line 99: one of two steps is at least half of the total displacement. -/
private lemma step_point {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) {a b : Torus d N}
    (hab : a + b ≠ 0) :
    torusStep α a ^ 2 * torusStep α b ≤
      (2 : ℝ) ^ (d + 1) * torusStep α (a + b) * (torusStep α a ^ 2 + torusStep α b ^ 2) := by
  have hPa := step_nonneg α a
  have hPb := step_nonneg α b
  have hM : 0 ≤ (2 : ℝ) ^ (d + 1) * torusStep α (a + b) :=
    mul_nonneg (pow_nonneg zero_le_two _) (step_nonneg α _)
  have hR : 0 ≤ (2 : ℝ) ^ (d + 1) * torusStep α (a + b) *
      (torusStep α a ^ 2 + torusStep α b ^ 2) :=
    mul_nonneg hM (add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases ha : a = 0
  · rw [ha, step_zero] at hR ⊢
    simpa using hR
  by_cases hb : b = 0
  · rw [hb, step_zero] at hR ⊢
    simpa using hR
  have htri := norm_add a b
  rcases le_total (euclNorm (torusLift b)) (euclNorm (torusLift a)) with h | h
  · have h1 : torusStep α a ≤ (2 : ℝ) ^ (d + 1) * torusStep α (a + b) :=
      step_half hα hab (by linarith)
    have h2 : torusStep α a ≤ torusStep α b := step_anti hα.1 hb h
    calc torusStep α a ^ 2 * torusStep α b
        = torusStep α a * (torusStep α a * torusStep α b) := by ring
      _ ≤ (2 : ℝ) ^ (d + 1) * torusStep α (a + b) * (torusStep α b * torusStep α b) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hPb) (mul_nonneg hPa hPb) hM
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hM
          rw [← sq]
          exact le_add_of_nonneg_left (sq_nonneg _)
  · have h1 : torusStep α b ≤ (2 : ℝ) ^ (d + 1) * torusStep α (a + b) :=
      step_half hα hab (by linarith)
    calc torusStep α a ^ 2 * torusStep α b
        ≤ torusStep α a ^ 2 * ((2 : ℝ) ^ (d + 1) * torusStep α (a + b)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (2 : ℝ) ^ (d + 1) * torusStep α (a + b) * torusStep α a ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hM

private lemma two_steps_sq {α S : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hS : ∑ z : Torus d N, torusStep α z ^ 2 ≤ S) {x y : Torus d N} (hxy : x ≠ y) :
    ∑ z, torusStep α (z - x) ^ 2 * torusStep α (y - z) ≤
      (2 : ℝ) ^ (d + 2) * S * torusStep α (y - x) := by
  have hyx : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have hM : 0 ≤ (2 : ℝ) ^ (d + 1) * torusStep α (y - x) :=
    mul_nonneg (pow_nonneg zero_le_two _) (step_nonneg α _)
  have h : ∀ z : Torus d N, torusStep α (z - x) ^ 2 * torusStep α (y - z) ≤
      (2 : ℝ) ^ (d + 1) * torusStep α (y - x) *
        (torusStep α (z - x) ^ 2 + torusStep α (y - z) ^ 2) := fun z => by
    have hz : z - x + (y - z) = y - x := by abel
    have := step_point hα (a := z - x) (b := y - z) (by rwa [hz])
    rwa [hz] at this
  have h1 : ∑ z : Torus d N, torusStep α (z - x) ^ 2 = ∑ z : Torus d N, torusStep α z ^ 2 :=
    Equiv.sum_comp (Equiv.subRight x) fun z : Torus d N => torusStep α z ^ 2
  have h2 : ∑ z : Torus d N, torusStep α (y - z) ^ 2 = ∑ z : Torus d N, torusStep α z ^ 2 :=
    Equiv.sum_comp (Equiv.subLeft y) fun z : Torus d N => torusStep α z ^ 2
  calc ∑ z, torusStep α (z - x) ^ 2 * torusStep α (y - z)
      ≤ ∑ z, (2 : ℝ) ^ (d + 1) * torusStep α (y - x) *
          (torusStep α (z - x) ^ 2 + torusStep α (y - z) ^ 2) := Finset.sum_le_sum fun z _ => h z
    _ = (2 : ℝ) ^ (d + 1) * torusStep α (y - x) *
          (∑ z : Torus d N, torusStep α z ^ 2 + ∑ z : Torus d N, torusStep α z ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, h1, h2]
    _ ≤ (2 : ℝ) ^ (d + 1) * torusStep α (y - x) * (S + S) :=
        mul_le_mul_of_nonneg_left (add_le_add hS hS) hM
    _ = (2 : ℝ) ^ (d + 2) * S * torusStep α (y - x) := by ring

theorem KernelPiece_holds : KernelPiece := by
  intro hwm hwt d hd
  obtain ⟨C, hC0, hC⟩ := (hwt hwm d hd).2 2 one_le_two
  obtain ⟨c₀, C₀, hc₀, hcC₀, hw⟩ := (hwm d hd).2
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC₀
  set c : ℝ := max 1 ((2 : ℝ) ^ (d + 2) * C) with hc
  have hCc' : (2 : ℝ) ^ (d + 2) * C ≤ c := le_max_right _ _
  have hCc : C ≤ c := (le_mul_of_one_le_left hC0.le (one_le_pow₀ one_le_two)).trans hCc'
  refine ⟨c, le_max_left _ _, fun ε₀ hε₀ => ?_⟩
  refine ⟨min (1 / 4) (ε₀ / (2 * C₀)), lt_min (by norm_num) (div_pos hε₀ (by positivity)),
    min_le_left _ _, fun α hα => ?_⟩
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  have hsmall : 2 * eps d α ≤ ε₀ := by
    have h1 : α * (2 * C₀) ≤ ε₀ :=
      (le_div_iff₀ (by positivity)).1 (hα.2.trans (min_le_right _ _))
    linarith [(hw α hα4).2.1]
  have heps : 0 ≤ eps d α := (mul_nonneg hc₀.le hα.1.le).trans (hw α hα4).1
  obtain ⟨N₀, h⟩ := (hwt hwm d hd).1 α hα4
  refine ⟨N₀, fun N _ hN hodd => ?_⟩
  obtain ⟨hlow, hup, hsum⟩ := h N hN hodd
  have hconv := hC α hα4 N hodd hup
  have hsq : ∀ x : Torus d N, convPow (fun w : Torus d N => torusStep α w) 2 x ≤
      C * torusEps d N α ^ 2 := fun x =>
    (hconv.1 x).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ heps hlow 2) hC0.le)
  refine ⟨hup.trans hsmall, hsum, ?_, fun p lam hp0 hp1 hlam =>
    ChainPiece_holds d N lam α p hlam hp0.le hp1 hsum⟩
  refine
    { nonneg := fun x y => step_nonneg α _
      shift := fun x y z => by rw [add_sub_add_right_eq_sub]
      symm := fun x y => by rw [← step_neg α (y - x), neg_sub]
      sum := fun x => (Equiv.sum_comp (Equiv.subRight x) (fun z => torusStep α z)).trans hsum
      diag := fun x => by rw [sub_self, step_zero]
      le := fun x y => step_le_eps hα.1 _
      conv := fun x y hxy => ?_
      sup := fun x y => ?_
      sq := fun x y hxy => ?_ }
  · rw [two_steps]
    exact (hconv.2 _ (sub_ne_zero.2 (Ne.symm hxy))).trans
      (mul_le_mul_of_nonneg_right hCc (step_nonneg α _))
  · rw [two_steps]
    exact (hsq _).trans (mul_le_mul_of_nonneg_right hCc (sq_nonneg _))
  · have hS : ∑ z : Torus d N, torusStep α z ^ 2 ≤ C * torusEps d N α ^ 2 := by
      rw [squares]
      exact hsq 0
    refine (two_steps_sq hα4 hS hxy).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCc' (sq_nonneg _))
      (step_nonneg α _)

end Release
end StageB
end ArwLongrange

#print axioms ArwLongrange.StageB.Release.KernelPiece_holds
