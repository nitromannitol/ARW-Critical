/-
Many jumps in a small range are very unlikely (l. 234-236): the visited sites form a connected set,
and each such set is bounded by the weight along the jumps.
-/
import Threshold.ExplorationRun

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

open Explore

variable {d : ℕ}

private lemma legal_take {ω : Env d} {l : List (Site d)} (h : Legal ω l) (i : ℕ) :
    Legal ω (l.take i) := by
  intro k hk
  rw [List.length_take] at hk
  have := h k (by omega)
  rwa [List.getElem_take, List.take_take, min_eq_left (by omega)]

/-- A site which is active after a legal list is joined to the origin by visited sites. -/
private lemma joined_of_active (ω : Env d) (S : Finset (Site d))
    (hS : ∀ x, x ∈ Visited ω → x ∈ S) (l : List (Site d)) (hl : Legal ω l) (x : Site d)
    (hx : 0 < act ω l x) : Relation.ReflTransGen (Joined S) 0 x := by
  induction h : l.length using Nat.strong_induction_on generalizing l x with
  | _ n ih =>
    rcases arrival ω x l hx with rfl | ⟨y, j, p, hj, -, rfl⟩
    · exact Relation.ReflTransGen.refl
    have hy : y ∈ l := List.count_pos_iff.1 (by omega)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    have ha : 0 < act ω (l.take i) l[i] := hl i hi
    have hlt : (l.take i).length < n := by
      rw [List.length_take]
      omega
    refine (ih _ hlt (l.take i) (legal_take hl i) _ ha rfl).tail ?_
    exact ⟨hS _ ⟨_, legal_take hl i, ha⟩, hS _ ⟨l, hl, hx⟩, p, rfl⟩

private lemma origin_visited (ω : Env d) : (0 : Site d) ∈ Visited ω := by
  refine ⟨[], fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
  change 0 < actives (initState ω.1 0)
  simp [initState, actives]

private lemma sum_geom_le {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ r ∈ Finset.range m, q ^ (r + 1) ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h : 2 * q ^ m ≤ q ^ (m + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hq (pow_nonneg (by linarith) _)
    linarith

/-- The number of sets of size `r + 1` times the bound for one of them. -/
private lemma count_term {d : ℕ} (hd : 4 ≤ d) (r : ℕ) :
    ((2 * d) ^ (2 * r) : ℝ) * (d : ℝ) ^ (r + 1) ≤ ((d : ℝ) ^ 4) ^ (r + 1) := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ d := by linarith
  have h2 : (2 * d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hd4 (sq_nonneg (d : ℝ))
    nlinarith
  rw [pow_mul]
  calc ((2 * d : ℝ) ^ 2) ^ r * (d : ℝ) ^ (r + 1)
      ≤ ((d : ℝ) ^ 3) ^ r * (d : ℝ) ^ (r + 1) := by gcongr
    _ = (d : ℝ) ^ (4 * r + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
    _ ≤ (d : ℝ) ^ (4 * (r + 1)) := pow_le_pow_right₀ h1 (by omega)
    _ = ((d : ℝ) ^ 4) ^ (r + 1) := by rw [pow_mul]

/-- The powers of `d` at the end: `4 m - n / 8 ≤ - n / 16` when `64 m ≤ n`. -/
private lemma power_bound {d n m : ℕ} (hd : 1 ≤ d) (hm : 64 * m ≤ n) :
    ((d : ℝ) ^ (-(1 / 8) : ℝ)) ^ n * ((d : ℝ) ^ 4) ^ m ≤ (d : ℝ) ^ (-((n : ℝ) / 16)) := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < d := by linarith
  have hm' : 64 * (m : ℝ) ≤ n := by exact_mod_cast hm
  rw [← Real.rpow_mul_natCast h0.le, ← pow_mul, ← Real.rpow_natCast (d : ℝ) (4 * m),
    ← Real.rpow_add h0]
  refine Real.rpow_le_rpow_of_exponent_le h1 ?_
  push_cast
  linarith

/-- Many jumps in a small range are very unlikely. -/
theorem ConfinedStep_holds : ConfinedStep := by
  intro hM hG hC hSh hW hHeat hF hLA lam hlam A hA
  obtain ⟨d₀, hd₀⟩ := hSh hHeat A hA
  refine ⟨2, two_pos, max d₀ 4, fun d hd ρ hρ n _ hnA => ?_⟩
  classical
  have hd4 : 4 ≤ d := (le_max_right _ _).trans hd
  have hd1 : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have := (hM d lam ρ hd1 hlam hρ).1
  set μ := law d lam ρ with hμ
  set m := n / 64 with hm
  set a := (d : ℝ) ^ (-(1 / 8) : ℝ) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg d) _
  choose T hTcard hT using fun r : ℕ => hC d (r + 1) hd1 (Nat.succ_pos r)
  set U : ℕ → Finset (Finset (Site d)) := fun r =>
    (T r).filter fun S => S.card = r + 1 with hU
  set E : Finset (Site d) → Set (Env d) := fun S => {ω | (n : ℕ∞) ≤ J ω ∧ Visited ω ⊆ ↑S} with hE
  have hsub : {ω : Env d | (n : ℕ∞) ≤ J ω ∧ 64 * R ω ≤ n}
      ⊆ ⋃ r ∈ Finset.range m, ⋃ S ∈ U r, E S := by
    rintro ω ⟨hJ, hR⟩
    have htop : (Visited ω).encard ≠ ⊤ := by
      intro h
      unfold R at hR
      rw [h, ENat.mul_top (by norm_num)] at hR
      exact ENat.natCast_ne_top n (top_le_iff.1 hR)
    have hfin : (Visited ω).Finite := Set.encard_ne_top_iff.1 htop
    set S := hfin.toFinset with hS
    have h64 : 64 * S.card ≤ n := by
      unfold R at hR
      rw [hfin.encard_eq_coe_toFinset_card, ← hS] at hR
      exact_mod_cast hR
    have h0 : (0 : Site d) ∈ S := hfin.mem_toFinset.2 (origin_visited ω)
    have hpos : 0 < S.card := Finset.card_pos.2 ⟨0, h0⟩
    obtain ⟨r, hr⟩ : ∃ r, S.card = r + 1 := ⟨S.card - 1, by omega⟩
    have hcon : ∀ x ∈ S, Relation.ReflTransGen (Joined S) 0 x := by
      intro x hx
      obtain ⟨l, hl, hx'⟩ := hfin.mem_toFinset.1 hx
      exact joined_of_active ω S (fun y hy => hfin.mem_toFinset.2 hy) l hl x hx'
    refine Set.mem_iUnion₂.2 ⟨r, Finset.mem_range.2 (by omega), ?_⟩
    refine Set.mem_iUnion₂.2 ⟨S, Finset.mem_filter.2 ⟨hT r S h0 hr hcon, hr⟩, hJ, ?_⟩
    rw [hS, hfin.coe_toFinset]
  have hone : ∀ r ∈ Finset.range m, ∀ S ∈ U r, μ.real (E S) ≤ a ^ n * (d : ℝ) ^ (r + 1) := by
    intro r hr S hS
    have hcard := (Finset.mem_filter.1 hS).2
    have hrn : r + 1 ≤ n := by
      have := Finset.mem_range.1 hr
      omega
    have hSA : (S.card : ℝ) ≤ A * (d : ℝ) ^ 2 := by
      rw [hcard]
      exact le_trans (by exact_mod_cast hrn) hnA
    obtain ⟨f, hf⟩ := hd₀ d ((le_max_left _ _).trans hd) S hSA
    rw [← hcard]
    exact hW hM hG hF hLA d lam ρ hd1 hlam hρ S f a d ha0 hdR hf n
  have hq : (2 : ℝ) ≤ (d : ℝ) ^ 4 :=
    le_trans (by exact_mod_cast (show 2 ≤ d by omega)) (le_self_pow₀ hdR (by norm_num))
  change μ.real {ω : Env d | (n : ℕ∞) ≤ J ω ∧ 64 * R ω ≤ n} ≤ 2 * (d : ℝ) ^ (-((n : ℝ) / 16))
  calc μ.real {ω : Env d | (n : ℕ∞) ≤ J ω ∧ 64 * R ω ≤ n}
      ≤ μ.real (⋃ r ∈ Finset.range m, ⋃ S ∈ U r, E S) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ r ∈ Finset.range m, ∑ S ∈ U r, μ.real (E S) :=
        (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun r _ => measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ r ∈ Finset.range m, a ^ n * ((d : ℝ) ^ 4) ^ (r + 1) := by
        refine Finset.sum_le_sum fun r hr => ?_
        refine (Finset.sum_le_sum (hone r hr)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (count_term hd4 r)) (pow_nonneg ha0 _)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h := (Finset.card_filter_le (T r) fun S => S.card = r + 1).trans (hTcard r)
        rw [show 2 * (r + 1 - 1) = 2 * r by omega] at h
        exact_mod_cast h
    _ ≤ a ^ n * (2 * ((d : ℝ) ^ 4) ^ m) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_geom_le hq m) (pow_nonneg ha0 _)
    _ = 2 * (a ^ n * ((d : ℝ) ^ 4) ^ m) := by ring
    _ ≤ 2 * (d : ℝ) ^ (-((n : ℝ) / 16)) :=
        mul_le_mul_of_nonneg_left (power_bound hd1 (by omega)) zero_le_two

end ArwThreshold
