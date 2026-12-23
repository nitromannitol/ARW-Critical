import FourSectors.StatementsRate
import AlignedRotor.Comparison
import AlignedRotor.Deviation

/-!
# The sign lemma for the dual function

For a word `l` in the two axis steps `e₀ = step k` and `e₁ = step (k+1)`, the function `PsiSum G k l` is a sum
of shifted copies of the dual function. Its discrete derivative in direction `i` equals the difference of the
net current `J i` between `x` and `x - v`, where `v` is the sum of the word, plus a correction made of charges
along the prefixes of the word. Charges are never positive and vanish on occupied sites other than the origin.
Comparing the numbers of departures on both sides of the boundary of `Dset G v` then gives the sign.
-/

namespace AlignedRotor.FourSectors
open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

namespace Sign

/-- Every element of `Fin 2` is `0` or `1`. -/
theorem fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  exacts [Or.inl rfl, Or.inr rfl]

/-- The direction in `Fin 4` of the axis step `i`. -/
def dir (k : Fin 4) (i : Fin 2) : Fin 4 := ![k, k + 1] i

theorem axis_eq (k : Fin 4) (i : Fin 2) : axis k i = step (dir k i) := by
  rcases fin2 i with rfl | rfl <;> rfl

theorem fin4_add (k : Fin 4) : k + 1 + 2 = k + 3 := by
  revert k; decide

/-- The four directions `k, k+1, k+2, k+3` run through all of `Fin 4`. -/
theorem four_sum (f : Fin 4 → ℤ) (k : Fin 4) : f k + f (k + 1) + f (k + 2) + f (k + 3) = ∑ d, f d := by
  rw [← Equiv.sum_comp (Equiv.addLeft k) f, Fin.sum_univ_four]
  simp only [Equiv.coe_addLeft, add_zero]

theorem zdot_sub (x y z : Z2) : zdot (x - y) z = zdot x z - zdot y z := by
  simp only [zdot, Pi.sub_apply]; ring

theorem zdot_self (k : Fin 4) : zdot (step k) (step k) = 1 := by
  revert k; decide

theorem zdot_cross (k : Fin 4) : zdot (step k) (step (k + 1)) = 0 := by
  revert k; decide

theorem zdot_cross' (k : Fin 4) : zdot (step (k + 1)) (step k) = 0 := by
  revert k; decide

/-- Balance of the net currents: their discrete divergence is the source minus the occupation. -/
theorem balance (G : Agg) (k : Fin 4) (x : Z2) :
    (netJ G k x - netJ G k (x - step k)) + (netJ G (k + 1) x - netJ G (k + 1) (x - step (k + 1))) =
      (if x = 0 then (G.n : ℤ) else 0) - G.A.indicator (fun _ => (1 : ℤ)) x := by
  have hin := AggregateInflow_holds G.n G.A G.v G.isAgg x
  simp only [inflow] at hin
  have h1 : dep k (G.v x : ℤ) + dep (k + 1) (G.v x : ℤ) + dep (k + 2) (G.v x : ℤ) + dep (k + 3) (G.v x : ℤ) =
      ∑ d : Fin 4, dep d (G.v x : ℤ) := four_sum (fun d => dep d (G.v x : ℤ)) k
  have h2 : dep k (G.v (x - step k) : ℤ) + dep (k + 1) (G.v (x - step (k + 1)) : ℤ) +
      dep (k + 2) (G.v (x - step (k + 2)) : ℤ) + dep (k + 3) (G.v (x - step (k + 3)) : ℤ) =
      ∑ d : Fin 4, dep d (G.v (x - step d) : ℤ) := four_sum (fun d => dep d (G.v (x - step d) : ℤ)) k
  rw [sum_dep] at h1
  have e2 : x + step k = x - step (k + 2) := by rw [step_add_two, sub_neg_eq_add]
  have e3 : x + step (k + 1) = x - step (k + 3) := by
    rw [← fin4_add, step_add_two, sub_neg_eq_add]
  simp only [netJ, sub_add_cancel, e2, e3, fin4_add]
  linarith

theorem partialD_zero' (k : Fin 4) (f : Z2 → ℤ) (x : Z2) : partialD k 0 f x = f (x - axis k 1) - f x := rfl

theorem partialD_one' (k : Fin 4) (f : Z2 → ℤ) (x : Z2) : partialD k 1 f x = f x - f (x - axis k 0) := rfl

theorem partialD_const (k : Fin 4) (i : Fin 2) (x : Z2) : partialD k i (fun _ => 0) x = 0 := by
  rcases fin2 i with rfl | rfl <;> simp [partialD_zero', partialD_one']

theorem partialD_add (k : Fin 4) (i : Fin 2) (f g : Z2 → ℤ) (x : Z2) :
    partialD k i (fun y => f y + g y) x = partialD k i f x + partialD k i g x := by
  rcases fin2 i with rfl | rfl <;> simp only [partialD_zero', partialD_one'] <;> ring

theorem partialD_shift (k : Fin 4) (i : Fin 2) (f : Z2 → ℤ) (a x : Z2) :
    partialD k i (fun y => f (y - a)) x = partialD k i f (x - a) := by
  rcases fin2 i with rfl | rfl
  · show f (x - axis k 1 - a) - f (x - a) = f (x - a - axis k 1) - f (x - a)
    rw [sub_right_comm x]
  · show f (x - a) - f (x - axis k 0 - a) = f (x - a) - f (x - a - axis k 0)
    rw [sub_right_comm x]

/-- The discrete derivative of one dual function: the difference of a net current, plus the charge at `x`
when the two indices agree. -/
theorem partialD_psiAt (G : Agg) (k : Fin 4) (i j : Fin 2) (x : Z2) :
    partialD k i (psiAt G k j) x =
      netJ G (dir k i) x - netJ G (dir k i) (x - axis k j) + (if i = j then charge G x else 0) := by
  have hb := balance G k x
  rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl
  · rw [if_pos rfl]
    have hz : zdot (x - step (k + 1)) (step (k + 1)) = zdot x (step (k + 1)) - 1 := by
      rw [zdot_sub, zdot_self]
    show (zdot (x - step (k + 1)) (step (k + 1)) + netJ G (k + 1) (x - step (k + 1))) -
        (zdot x (step (k + 1)) + netJ G (k + 1) x) = netJ G k x - netJ G k (x - step k) + charge G x
    rw [hz]; unfold charge; linarith
  · rw [if_neg (by decide)]
    have hz : zdot (x - step (k + 1)) (step k) = zdot x (step k) := by
      rw [zdot_sub, zdot_cross', sub_zero]
    show (-zdot (x - step (k + 1)) (step k) - netJ G k (x - step (k + 1))) -
        (-zdot x (step k) - netJ G k x) = netJ G k x - netJ G k (x - step (k + 1)) + 0
    rw [hz]; ring
  · rw [if_neg (by decide)]
    have hz : zdot (x - step k) (step (k + 1)) = zdot x (step (k + 1)) := by
      rw [zdot_sub, zdot_cross, sub_zero]
    show (zdot x (step (k + 1)) + netJ G (k + 1) x) -
        (zdot (x - step k) (step (k + 1)) + netJ G (k + 1) (x - step k)) =
        netJ G (k + 1) x - netJ G (k + 1) (x - step k) + 0
    rw [hz]; ring
  · rw [if_pos rfl]
    have hz : zdot (x - step k) (step k) = zdot x (step k) - 1 := by
      rw [zdot_sub, zdot_self]
    show (-zdot x (step k) - netJ G k x) - (-zdot (x - step k) (step k) - netJ G k (x - step k)) =
        netJ G (k + 1) x - netJ G (k + 1) (x - step (k + 1)) + charge G x
    rw [hz]; unfold charge; linarith

/-- The correction term: the charges at the prefixes of the word that are followed by the letter `i`. -/
noncomputable def corr (G : Agg) (k : Fin 4) (i : Fin 2) : List (Fin 2) → Z2 → ℤ
  | [], _ => 0
  | j :: l, x => (if i = j then charge G x else 0) + corr G k i l (x - axis k j)

/-- The discrete derivative of `PsiSum` along a word: a difference of net currents plus the correction. -/
theorem partialD_psiSum (G : Agg) (k : Fin 4) (i : Fin 2) : ∀ (l : List (Fin 2)) (x : Z2),
    partialD k i (PsiSum G k l) x =
      netJ G (dir k i) x - netJ G (dir k i) (x - (l.map (axis k)).sum) + corr G k i l x
  | [], x => by
    have hf : PsiSum G k [] = fun _ => 0 := funext fun _ => rfl
    rw [hf, partialD_const]
    simp [corr]
  | j :: l, x => by
    have hf : PsiSum G k (j :: l) = fun y => psiAt G k j y + PsiSum G k l (y - axis k j) :=
      funext fun _ => rfl
    rw [hf, partialD_add, partialD_shift k i (PsiSum G k l) (axis k j) x, partialD_psiAt,
      partialD_psiSum G k i l (x - axis k j)]
    simp only [corr, List.map_cons, List.sum_cons, sub_sub]
    ring

/-- Charges are never positive. -/
theorem charge_nonpos (G : Agg) (x : Z2) : charge G x ≤ 0 := by
  classical
  unfold charge
  rw [Set.indicator_apply]
  split_ifs <;> omega

/-- The charge vanishes on occupied sites other than the origin. -/
theorem charge_eq_zero (G : Agg) (x : Z2) (hA : x ∈ G.A) (h0 : x ≠ 0) : charge G x = 0 := by
  unfold charge
  rw [Set.indicator_of_mem hA, if_neg h0]
  norm_num

theorem corr_nonpos (G : Agg) (k : Fin 4) (i : Fin 2) : ∀ (l : List (Fin 2)) (x : Z2), corr G k i l x ≤ 0
  | [], x => by simp [corr]
  | j :: l, x => by
    have h := corr_nonpos G k i l (x - axis k j)
    have hc := charge_nonpos G x
    simp only [corr]
    split_ifs <;> linarith

theorem corr_eq_zero (G : Agg) (k : Fin 4) (i : Fin 2) :
    ∀ (l : List (Fin 2)) (x : Z2), Prefixes G k l x → corr G k i l x = 0
  | [], x, _ => by simp [corr]
  | j :: l, x, h => by
    have h0 := h 0 (by simp)
    simp only [List.take_zero, List.map_nil, List.sum_nil, sub_zero] at h0
    have ht : Prefixes G k l (x - axis k j) := by
      intro m hm
      have := h (m + 1) (by simpa using hm)
      simpa only [List.take_succ_cons, List.map_cons, List.sum_cons, sub_sub] using this
    simp only [corr, charge_eq_zero G x h0.1 h0.2, ite_self, corr_eq_zero G k i l _ ht, add_zero]

theorem ind_le_one (G : Agg) (x : Z2) : G.A.indicator (fun _ => (1 : ℕ)) x ≤ 1 := by
  classical
  rw [Set.indicator_apply]
  split_ifs <;> omega

/-- Inside `Dset G w` the number of departures does not drop along `w`. -/
theorem v_le_of_mem (G : Agg) (w x : Z2) (h : x ∈ Dset G w) : G.v (x - w) ≤ G.v x := by
  have h' : visits G (x - w) < visits G x := h
  unfold visits at h'
  have := ind_le_one G (x - w)
  have := ind_le_one G x
  omega

/-- Outside `Dset G w` the number of departures does not rise along `w`. -/
theorem v_le_of_not_mem (G : Agg) (w y : Z2) (h : y ∉ Dset G w) : G.v y ≤ G.v (y - w) := by
  have h' : visits G y ≤ visits G (y - w) := not_lt.mp h
  unfold visits at h'
  have := ind_le_one G (y - w)
  by_cases hy : y ∈ G.A
  · have h1 : G.A.indicator (fun _ => (1 : ℕ)) y = 1 := Set.indicator_of_mem hy _
    omega
  · have : G.v y = 0 := by
      by_contra h0
      exact hy (Deviation.mem_of_pos G y (Nat.pos_of_ne_zero h0))
    omega

/-- The difference of a net current between `x` and `x - w`, sorted into the two departure counts. -/
theorem netJ_diff (G : Agg) (k : Fin 4) (i : Fin 2) (x w : Z2) :
    netJ G (dir k i) x - netJ G (dir k i) (x - w) =
      (dep (dir k i) (G.v x) - dep (dir k i) (G.v (x - w))) +
        (dep (dir k i + 2) (G.v (x + axis k i - w)) - dep (dir k i + 2) (G.v (x + axis k i))) := by
  simp only [netJ, ← axis_eq, sub_add_eq_add_sub]
  ring

end Sign

open Sign

/-- The sign lemma: across the boundary of `Dset G v`, the discrete derivative of `PsiSum` has a sign. -/
theorem signLemma_holds : SignLemma := by
  intro G k l i x
  rw [partialD_psiSum]
  refine ⟨fun hx hxe hp => ?_, fun hx hxe => ?_⟩
  · have h1 := v_le_of_mem G _ _ hx
    have h2 := v_le_of_not_mem G _ _ hxe
    have a1 : dep (dir k i) (G.v (x - (l.map (axis k)).sum) : ℤ) ≤ dep (dir k i) (G.v x : ℤ) :=
      dep_mono _ (by exact_mod_cast h1)
    have a2 : dep (dir k i + 2) (G.v (x + axis k i) : ℤ) ≤
        dep (dir k i + 2) (G.v (x + axis k i - (l.map (axis k)).sum) : ℤ) :=
      dep_mono _ (by exact_mod_cast h2)
    rw [netJ_diff, corr_eq_zero G k i l x hp]
    linarith
  · have h1 := v_le_of_not_mem G _ _ hx
    have h2 := v_le_of_mem G _ _ hxe
    have a1 : dep (dir k i) (G.v x : ℤ) ≤ dep (dir k i) (G.v (x - (l.map (axis k)).sum) : ℤ) :=
      dep_mono _ (by exact_mod_cast h1)
    have a2 : dep (dir k i + 2) (G.v (x + axis k i - (l.map (axis k)).sum) : ℤ) ≤
        dep (dir k i + 2) (G.v (x + axis k i) : ℤ) :=
      dep_mono _ (by exact_mod_cast h2)
    have hc := corr_nonpos G k i l x
    rw [netJ_diff]
    linarith

end AlignedRotor.FourSectors
