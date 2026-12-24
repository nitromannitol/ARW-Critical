import LongRange.Seed.ProjectPairVisits

/-!
# The product of the two child columns without lookback (lines 150-153)
-/

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB
namespace ProjectPair

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {P : G → ℝ} {δ s : ℝ} {r p : 𝕜}

lemma freshVisits_pairW (hP : IsStepLaw P δ) (hh : 1 ≤ h) (b : Bool) (k : Fin 3) :
    freshVisits P s r p (List.range' 2 (2 ^ (h + 1) - 2))
        (fun T => if ((T 1).kids : ℕ) = 2 then
          Wfun (childState h T 0) * Wfun (childState h T 1) else 0)
        (RankMean.rootState b k)
      = if (k : ℕ) = 2 then RankMean.freshNu P s r p (Wfun (G := G) (h := h)) ^ 2 else 0 := by
  set w : (ℕ → TCell G) → 𝕜 := fun T => Wfun (h := h) (fun i => T i) with hw
  set a : (ℕ → TCell G) → 𝕜 := fun T => if ((T 1).kids : ℕ) = 2 then 1 else 0 with ha
  set F : (ℕ → TCell G) → 𝕜 := fun T => w (RankExact.sub 2 T) * w (RankExact.sub 3 T) with hF
  set low : List ℕ := List.range' 2 (2 ^ h - 2) with hlow
  have h2h : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
  have elow : RankExact.lv 1 h = List.range' 2 (2 ^ (h + 1) - 2) := by
    rw [RankExact.lv, Nat.add_comm 1 h, pow_one]
  have eshort : RankExact.lv 1 (h - 1) = low := by
    rw [RankExact.lv, show 1 + (h - 1) = h by omega, pow_one]
  have split : RankExact.lv 1 h = [2, 3] ++ RankExact.lv 2 (h - 1) := by
    conv_lhs => rw [show h = 1 + (h - 1) by omega]
    rw [RankExact.lv_add]
    rfl
  have efun : (fun T : ℕ → TCell G => if ((T 1).kids : ℕ) = 2 then
      Wfun (𝕜 := 𝕜) (childState h T 0) * Wfun (childState h T 1) else 0)
      = fun T => a T * F T := by
    funext T
    simp only [a, F, w, childState_eq, ite_mul, one_mul, zero_mul]
    rfl
  have deep : ∀ m ∈ RankExact.lv 2 (h - 1), 4 ≤ m ∧ 1 ≤ Nat.log2 m ∧
      (m / 2 ^ (Nat.log2 m - 1) = 2 ∨ m / 2 ^ (Nat.log2 m - 1) = 3) := by
    intro m hm
    have h4 : 4 ≤ m := ((RankExact.mem_lv _ _ _).1 hm).1
    have m0 : m ≠ 0 := by omega
    have hl : 1 ≤ Nat.log2 m := (Nat.le_log2 m0).2 (by omega)
    have e : 2 ^ Nat.log2 m = 2 * 2 ^ (Nat.log2 m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have l1 := Nat.log2_self_le m0
    have l2 := Nat.lt_log2_self (n := m)
    rw [pow_succ, e] at l2
    rw [e] at l1
    have q1 : 2 ≤ m / 2 ^ (Nat.log2 m - 1) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 l1
    have q2 : m / 2 ^ (Nat.log2 m - 1) < 4 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)
    exact ⟨h4, hl, by omega⟩
  have inner : freshVisits P s r p (RankExact.lv 2 (h - 1)) (fun T => a T * F T)
      = fun T => a T *
        (freshVisits P s r p ((RankExact.lv 1 (h - 1)).map (RankExact.sh 2))
            (fun T => w (RankExact.sub 2 T)) T
          * freshVisits P s r p ((RankExact.lv 1 (h - 1)).map (RankExact.sh 3))
            (fun T => w (RankExact.sub 3 T)) T) := by
    rw [freshVisits_mul _ (a := a) (g := F) fun m hm T c => by
      have := (deep m hm).1
      simp only [a, Function.update_of_ne (show (1 : ℕ) ≠ m by omega)]]
    have f2 : (RankExact.lv 2 (h - 1)).filter
          (fun m => decide (m / 2 ^ (Nat.log2 m - 1) = 2))
        = (RankExact.lv 1 (h - 1)).map (RankExact.sh 2) :=
      RankExact.filter_lv 2 1 (h - 1) (by omega)
    have f3 : (RankExact.lv 2 (h - 1)).filter
          (fun m => decide (¬ m / 2 ^ (Nat.log2 m - 1) = 2))
        = (RankExact.lv 1 (h - 1)).map (RankExact.sh 3) := by
      have e3 : Nat.log2 3 = 1 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
      have := RankExact.filter_lv 3 1 (h - 1) (by omega)
      rw [e3] at this
      rw [← this]
      refine List.filter_congr fun m hm => ?_
      have := (deep m hm).2.2
      exact decide_eq_decide.2 (by omega)
    have prod := freshVisits_prod (P := P) (s := s) (r := r) (p := p)
      (fun m => m / 2 ^ (Nat.log2 m - 1) = 2) (RankExact.lv 2 (h - 1))
      (f := fun T => w (RankExact.sub 2 T)) (g := fun T => w (RankExact.sub 3 T))
      (fun m hm hq T c => by
        simp only [sub_other T 2 m le_rfl (by omega) (deep m hm).1 hq])
      (fun m hm hq T c => by
        simp only [sub_other T 3 m (by omega) le_rfl (deep m hm).1 (by omega)])
      (fun m hm n hn hqm hqn => by
        have key : ∀ x ∈ RankExact.lv 2 (h - 1), ∀ y ∈ RankExact.lv 2 (h - 1), ∀ j,
            x / 2 ^ j = y → x / 2 ^ (Nat.log2 x - 1) = y / 2 ^ (Nat.log2 y - 1) := by
          intro x hx y hy j e
          have hy1 := (deep y hy).2.1
          have ly : Nat.log2 y = Nat.log2 x - j := by rw [← e, log2_div_pow]
          rw [← e, Nat.div_div_eq_div_mul, ← pow_add, e, ly]
          congr 2
          omega
        exact ⟨fun j e => hqn ((key n hn m hm j e).trans hqm),
          fun j e => hqn ((key m hm n hn j e).symm.trans hqm)⟩)
    rw [f2, f3] at prod
    rw [show F = fun T => w (RankExact.sub 2 T) * w (RankExact.sub 3 T) from rfl, prod]
  rw [efun, ← elow, split, freshVisits_append, inner]
  set Φ : Bool → Fin 3 → 𝕜 := fun b k =>
    freshVisits P s r p low w (RankMean.rootState b k) with hΦ
  set H : (ℕ → TCell G) → 𝕜 := fun T => a T *
    (freshVisits P s r p ((RankExact.lv 1 (h - 1)).map (RankExact.sh 2))
        (fun T => w (RankExact.sub 2 T)) T
      * freshVisits P s r p ((RankExact.lv 1 (h - 1)).map (RankExact.sh 3))
        (fun T => w (RankExact.sub 3 T)) T) with hH
  set T0 : ℕ → TCell G := RankMean.rootState b k with hT0
  have T01 : T0 1 = ⟨0, b, true, k⟩ := by simp [T0, RankMean.rootState]
  split_ifs with hk
  swap
  · have z : freshVisits P s r p [2, 3] H T0 = freshVisits P s r p [2, 3] (fun _ => 0) T0 := by
      refine freshVisits_congr _ _ fun T hT => ?_
      have : T 1 = T0 1 := hT 1 (by simp)
      simp only [H, a, this, T01, ite_eq_right hk, zero_mul]
    rw [z, RankExact.freshVisits_zero]
  · have N : RankMean.freshNu P s r p (Wfun (G := G) (h := h)) = rootAvg s r p Φ := rfl
    -- the two children, once their roots are visited
    have val : ∀ c2 c3 : TCell G, c2.new = true → c3.new = true →
        H (Function.update (Function.update T0 2 c2) 3 c3)
          = Φ c2.bit c2.kids * Φ c3.bit c3.kids := by
      intro c2 c3 n2 n3
      set T := Function.update (Function.update T0 2 c2) 3 c3 with hT
      have T1 : T 1 = T0 1 := by
        rw [hT, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have kids : ((T 1).kids : ℕ) = 2 := by rw [T1, T01]; exact hk
      have one : ∀ (v : ℕ) (c : TCell G), 2 ≤ v → v ≤ 3 → T v = c → c.new = true →
          freshVisits P s r p ((RankExact.lv 1 (h - 1)).map (RankExact.sh v))
            (fun T => w (RankExact.sub v T)) T = Φ c.bit c.kids := by
        intro v c hv hv3 hTv hc
        have pres : Present T v := by
          have := (RankExact.present_child_one T (v - 2) (by omega)).2 (by omega)
          rwa [show 2 + (v - 2) = v by omega] at this
        rw [RankExact.freshVisits_shift v _ (fun m hm => ?_) w T pres, eshort]
        swap
        · exact ((RankExact.mem_lv _ _ _).1 hm).1
        have : RankExact.sub v T = RankMean.rootState c.bit c.kids := by
          funext i
          by_cases i0 : i = 0
          · rw [i0, RankExact.sub_zero, RankMean.rootState, Function.update_of_ne (by omega)]
          by_cases i1 : i = 1
          · rw [i1, RankExact.sub_one, hTv, RankMean.rootState, Function.update_self, ← hc]
          have h2 : 2 ≤ i := by omega
          have big : 4 ≤ RankExact.sh v i := by
            have l1 : 1 ≤ Nat.log2 i := (Nat.le_log2 i0).2 (by omega)
            have : 1 * 2 ≤ (v - 1) * 2 ^ Nat.log2 i :=
              Nat.mul_le_mul (by omega) (le_self_pow₀ one_le_two (by omega))
            unfold RankExact.sh
            omega
          rw [RankExact.sub_two v i h2, hT, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), hT0, RankMean.rootState,
            Function.update_of_ne (by omega), RankMean.rootState, Function.update_of_ne i1]
        rw [this]
      have e2 : T 2 = c2 := by
        rw [hT, Function.update_of_ne (by omega), Function.update_self]
      have e3 : T 3 = c3 := by rw [hT, Function.update_self]
      simp only [H, a, kids, ite_true, one_mul]
      rw [one 2 c2 le_rfl (by omega) e2 n2, one 3 c3 (by omega) le_rfl e3 n3]
    have p2 : Present T0 2 :=
      (RankExact.present_child_one T0 0 (by omega)).2 (by rw [T01]; simp [hk])
    have p3 : ∀ c, Present (Function.update T0 2 c) 3 := fun c =>
      (RankExact.present_child_one _ 1 (by omega)).2 (by
        rw [Function.update_of_ne (by omega), T01]
        simp [hk])
    simp only [freshVisits, freshVisit, ite_eq_left p2, ite_eq_left (p3 _)]
    have step : ∀ c2 : TCell G, c2.new = true →
        freshMean P s r p (fun c3 => H (Function.update (Function.update T0 2 c2) 3 c3))
          = Φ c2.bit c2.kids * rootAvg s r p Φ := by
      intro c2 n2
      rw [freshMean_of_new hP (h := fun b3 k3 => Φ c2.bit c2.kids * Φ b3 k3)
        fun x b3 k3 => val c2 ⟨x, b3, true, k3⟩ n2 rfl]
      simp only [mul_comm (Φ c2.bit c2.kids), rootAvg_mul_right]
    rw [freshMean_of_new hP (h := fun b2 k2 => Φ b2 k2 * rootAvg s r p Φ)
      fun x b2 k2 => step ⟨x, b2, true, k2⟩ rfl, rootAvg_mul_right, N, sq]

end ProjectPair
end StageB
end ArwLongrange
