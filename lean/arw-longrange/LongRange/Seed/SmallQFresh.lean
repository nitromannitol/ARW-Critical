/-
Steps which draw new cells, for `SmallQStep`: one such step maps the function
`t ↦ 1 - (1 - y) ^ W(t)` to the same function at `1 - (1 - r p y) (1 - u p y)`, since each of the
`W(t)` pending vertices draws its number of children independently.

Text: line 150.
-/
import LongRange.StageBSeedParts
import LongRange.Tree.OrderPiece
import LongRange.Tree.RankMeanCore
import LongRange.Tree.StrongKillingPiece

open Filter
open scoped Topology

namespace ArwLongrange
namespace StageB
namespace SmallQ

open TorusLimit OrderAux

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s r p : ℝ}

/-- The chance that a new vertex survives one step more, from the chance `y` of each child. -/
def yStep (s r p y : ℝ) : ℝ := 1 - (1 - r * p * y) * (1 - (1 - s) * p * y)

lemma yStep_mem (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    yStep s r p y ∈ Set.Icc (0 : ℝ) 1 := by
  have key : ∀ a ∈ Set.Icc (0 : ℝ) 1, 1 - a * p * y ∈ Set.Icc (0 : ℝ) 1 := fun a ha => by
    have h1 : a * p * y ≤ 1 :=
      (mul_le_of_le_one_left hy.1 ((mul_le_of_le_one_left hp.1 ha.2).trans hp.2)).trans hy.2
    have h2 : 0 ≤ a * p * y := mul_nonneg (mul_nonneg ha.1 hp.1) hy.1
    exact ⟨by linarith, by linarith⟩
  have a := key r hr
  have b := key (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have c : (1 - r * p * y) * (1 - (1 - s) * p * y) ≤ 1 :=
    (mul_le_of_le_one_left b.1 a.2).trans b.2
  exact ⟨by unfold yStep; linarith, by unfold yStep; linarith [mul_nonneg a.1 b.1]⟩

private lemma rootAvg_pow (s r p y K : ℝ) :
    rootAvg s r p (fun _ k => (1 - y) ^ (k : ℕ) * K) = (1 - yStep s r p y) * K := by
  simp [rootAvg, oldSum, emitSum, bern, binw, Fin.sum_univ_three, yStep]
  ring

private lemma fresh_const (hP : IsStepLaw P δ) (l : List ℕ) (c : ℝ) :
    freshVisits P s r p l (fun _ => c) = fun _ : ℕ → TCell G => c := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext T
    simp only [freshVisits, ih, freshVisit]
    split_ifs
    · rw [freshMean_of_new hP (h := fun _ _ => c) fun _ _ _ => rfl, rootAvg_const]
    · rfl

lemma visits_const (hP : IsStepLaw P δ) (l : List ℕ) (c : ℝ) (T : ℕ → TCell G) :
    visits P s r p l (fun _ => c) T = c := by
  induction l generalizing T with
  | nil => rfl
  | cons m l ih =>
    simp only [visits, visit, ih]
    split_ifs
    · have em : ∀ a, emitSum s p a (fun _ _ => c) = c := fun a => by
        cases a <;> simp [emitSum, bern, binw, Fin.sum_univ_three] <;> ring
      have : ∀ o : Option Bool, (oldSum r o fun a _ => emitSum s p a fun _ _ => c) = c := by
        intro o
        cases o <;> simp only [oldSum, em]
        ring
      simp only [this]
      rw [tsum_mul_right]
      exact (congrArg (· * c) hP.2.1.tsum_eq).trans (one_mul c)
    · rfl

lemma visits_absent (l : List ℕ) (g : (ℕ → TCell G) → ℝ) (T : ℕ → TCell G)
    (hl : ∀ m ∈ l, ¬ Present T m) :
    visits P s r p l g T = g T ∧ freshVisits P s r p l g T = g T := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons m l ih =>
    have h0 := hl m List.mem_cons_self
    have ih' := ih fun n hn => hl n (List.mem_cons_of_mem _ hn)
    simp only [visits, freshVisits, visit, freshVisit, ite_eq_right h0]
    exact ih'

/-- The factor of one pending vertex. -/
private def fac (y : ℝ) (m : ℕ) (T : ℕ → TCell G) : ℝ :=
  (1 - y) ^ (if Present T m then ((T m).kids : ℕ) else 0)

/-- The pending vertices draw their numbers of children independently. -/
private lemma fresh_prod (hP : IsStepLaw P δ) (y : ℝ) (l : List ℕ) (hn : l.Nodup)
    (hl : ∀ m ∈ l, 2 ^ h ≤ m ∧ m < 2 ^ (h + 1)) :
    freshVisits P s r p l (fun T => (l.map fun m => fac y m T).prod)
      = fun T : ℕ → TCell G =>
        (l.map fun m => if Present T m then 1 - yStep s r p y else 1).prod := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [List.nodup_cons] at hn
    have hm := hl m List.mem_cons_self
    have hl' : ∀ n ∈ l, 2 ^ h ≤ n ∧ n < 2 ^ (h + 1) := fun n h => hl n (List.mem_cons_of_mem _ h)
    have ind : ∀ n ∈ l, Indep (fac (G := G) y m) n := fun n h T c => by
      have hne : m ≠ n := fun e => hn.1 (e ▸ h)
      simp only [fac, StrongKill.level_keep (hl' n h).1 hm.2, Function.update_of_ne hne]
    simp only [List.map_cons, List.prod_cons, freshVisits]
    rw [freshVisits_mul l ind, ih hn.2 hl']
    funext T
    have keep : ∀ c, (l.map fun n => if Present (Function.update T m c) n
          then 1 - yStep s r p y else 1).prod
        = (l.map fun n => if Present T n then 1 - yStep s r p y else 1).prod := fun c =>
      congrArg List.prod (List.map_congr_left fun n h => by
        simp only [StrongKill.level_keep hm.1 (hl' n h).2])
    unfold freshVisit
    split_ifs with hp
    · rw [← rootAvg_pow]
      refine freshMean_of_new hP fun x b k => ?_
      dsimp only
      rw [keep]
      simp only [fac, StrongKill.level_keep hm.1 hm.2, ite_eq_left hp, Function.update_self]
    · simp only [fac, ite_eq_right hp, pow_zero]

def surv (y : ℝ) (t : TState G h) : ℝ := 1 - (1 - y) ^ frontier t

omit [DecidableEq G] in
lemma surv_mem {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (t : TState G h) :
    surv y t ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ 1 - y := by linarith [hy.2]
  have h1 := pow_le_one₀ (n := frontier t) h0 (by linarith [hy.1])
  exact ⟨by unfold surv; linarith, by unfold surv; linarith [pow_nonneg h0 (frontier t)]⟩

private lemma prod_level (f : ℕ → ℝ) :
    ((List.range' (2 ^ h) (2 ^ h)).map f).prod = ∏ m ∈ Finset.Ico (2 ^ h) (2 ^ (h + 1)), f m := by
  rw [← List.prod_toFinset f List.nodup_range']
  congr 1
  ext m
  rw [List.mem_toFinset, List.mem_range'_1, Finset.mem_Ico, pow_succ, mul_two]

private lemma prod_fac (hh : 1 ≤ h) (y : ℝ) (T : ℕ → TCell G) :
    ((List.range' (2 ^ h) (2 ^ h)).map fun m => fac y m T).prod
      = (1 - y) ^ ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ)
          then frontier (childState h T j) else 0 := by
  have _ := ‹DecidableEq G›
  rw [prod_level, ← RankMean.level_children T h hh, ← Finset.prod_pow_eq_pow_sum]
  rfl

private lemma kid_eq (hh : 1 ≤ h) (y : ℝ) (T : ℕ → TCell G) :
    kidSum (surv (h := h) y) T - pairKid (surv (h := h) y) T
      = 1 - ((List.range' (2 ^ h) (2 ^ h)).map fun m => fac y m T).prod := by
  rw [prod_fac hh]
  unfold kidSum pairKid surv
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  generalize (T 1).kids = k
  fin_cases k <;> norm_num [pow_add]
  ring

/-- **One step with new cells.** -/
lemma surv_step (hP : IsStepLaw P δ) (H : Small s r p) (hh : 1 ≤ h) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (t : TState G h) :
    freshVisits P s r p (List.range' (2 ^ h) (2 ^ h))
        (fun T => kidSum (surv (h := h) y) T - pairKid (surv (h := h) y) T) t.tree
      = surv (yStep s r p y) t := by
  have hl : ∀ m ∈ List.range' (2 ^ h) (2 ^ h), 2 ^ h ≤ m ∧ m < 2 ^ (h + 1) := fun m hm => by
    rw [List.mem_range'_1] at hm
    rw [pow_succ]
    omega
  have bprod : ∀ T : ℕ → TCell G,
      ‖((List.range' (2 ^ h) (2 ^ h)).map fun m => fac y m T).prod‖ ≤ 1 := fun T => by
    have h0 : 0 ≤ 1 - y := by linarith [hy.2]
    rw [prod_fac hh, Real.norm_of_nonneg (pow_nonneg h0 _)]
    exact pow_le_one₀ h0 (by linarith [hy.1])
  simp only [kid_eq hh]
  rw [freshVisits_sub hP H _ (g := fun _ => (1 : ℝ)) (B := 1) (by simp) bprod]
  simp only [fresh_const hP]
  rw [fresh_prod hP y _ List.nodup_range' hl]
  unfold surv
  dsimp only
  rw [prod_level, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.card_filter, RankMean.count_level t.tree h hh]
  rfl

end SmallQ
end StageB
end ArwLongrange
