/-
`LinkExplorePiece`, second part: the steps of the waiting words are averaged one after the other,
and one step of the exploration becomes one arrival sum, with the retained children.
-/
import LongRange.Seed.LinkExploreStep

open MeasureTheory ArwMonotonicity ArwLongrange.TreeMark ArwLongrange.TreeVisits
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Link

variable {d h : ℕ} {K : Set (Site d)}

/-! ## The mean over the steps of the waiting words -/

/-- The queue lists each waiting word with the position of its parent; the mean over the step of each
of them, with weights `c`, of `f` of the queue with the positions of the words themselves. -/
noncomputable def Av (c : Site d → ℝ) :
    List (List (Fin 2) × Site d) → (List (List (Fin 2) × Site d) → ℝ) → ℝ
  | [], f => f []
  | q :: l, f => ∑' z, c z * Av c l fun m => f ((q.1, q.2 + z) :: m)

structure Weights (c : Site d → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ c z
  sum : HasSum c 1

variable {c : Site d → ℝ}

lemma summable_weighted (hc : Weights c) {f : Site d → ℝ} {B : ℝ} (hf : ∀ z, |f z| ≤ B) :
    Summable fun z => c z * f z := by
  refine Summable.of_norm_bounded (g := fun z => c z * B) (hc.sum.summable.mul_right B) fun z => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc.nonneg z)]
  exact mul_le_mul_of_nonneg_left (hf z) (hc.nonneg z)

lemma abs_weighted_le (hc : Weights c) {f : Site d → ℝ} {B : ℝ} (hf : ∀ z, |f z| ≤ B) :
    |∑' z, c z * f z| ≤ B := by
  have e : ∑' z, c z * B = B := by rw [tsum_mul_right, hc.sum.tsum_eq, one_mul]
  rw [← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (g := fun z => c z * B)
    (hc.sum.summable.mul_right B).hasSum fun z => ?_).trans_eq e
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc.nonneg z)]
  exact mul_le_mul_of_nonneg_left (hf z) (hc.nonneg z)

lemma abs_Av_le (hc : Weights c) (l : List (List (Fin 2) × Site d))
    {f : List (List (Fin 2) × Site d) → ℝ} {B : ℝ} (hf : ∀ m, |f m| ≤ B) : |Av c l f| ≤ B := by
  induction l generalizing f with
  | nil => exact hf []
  | cons q l ih => exact abs_weighted_le hc fun z => ih fun m => hf _

/-- Only the values of `f` on queues with the same words matter. -/
lemma Av_congr (l : List (List (Fin 2) × Site d)) {f g : List (List (Fin 2) × Site d) → ℝ}
    (e : ∀ m, m.map Prod.fst = l.map Prod.fst → f m = g m) : Av c l f = Av c l g := by
  induction l generalizing f g with
  | nil => exact e [] rfl
  | cons q l ih =>
    exact tsum_congr fun z => congrArg _ (ih fun m hm => e _ (by simp [hm]))

lemma Av_append (l l' : List (List (Fin 2) × Site d)) (f : List (List (Fin 2) × Site d) → ℝ) :
    Av c (l ++ l') f = Av c l fun m => Av c l' fun m' => f (m ++ m') := by
  induction l generalizing f with
  | nil => rfl
  | cons q l ih =>
    simp only [List.cons_append, Av]
    exact tsum_congr fun z => congrArg _ (ih _)

/-- `Av` commutes with a finite sum. -/
lemma Av_sum (hc : Weights c) {ι : Type*} (L : List ι) (w : ι → ℝ)
    (F : ι → List (List (Fin 2) × Site d) → ℝ) {B : ℝ} (hF : ∀ i m, |F i m| ≤ B)
    (l : List (List (Fin 2) × Site d)) :
    Av c l (fun m => (L.map fun i => w i * F i m).sum)
      = (L.map fun i => w i * Av c l (F i)).sum := by
  induction l generalizing F with
  | nil => rfl
  | cons q l ih =>
    have hs : ∀ i, Summable fun z => c z * Av c l fun m => F i ((q.1, q.2 + z) :: m) :=
      fun i => summable_weighted hc fun z => abs_Av_le hc l fun m => hF i _
    have e : ∀ z, Av c l (fun m => (L.map fun i => w i * F i ((q.1, q.2 + z) :: m)).sum)
        = (L.map fun i => w i * Av c l fun m => F i ((q.1, q.2 + z) :: m)).sum :=
      fun z => ih (fun i m => F i ((q.1, q.2 + z) :: m)) fun i m => hF i _
    have key : ∀ L' : List ι,
        HasSum (fun z => c z * (L'.map fun i => w i * Av c l fun m => F i ((q.1, q.2 + z) :: m)).sum)
          (L'.map fun i => w i * Av c (q :: l) (F i)).sum := by
      intro L'
      induction L' with
      | nil => simp [hasSum_zero]
      | cons i L' ih' =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        refine HasSum.add ?_ ih'
        simp only [mul_left_comm (c _) (w i)]
        exact (hs i).hasSum.mul_left (w i)
    simp only [Av, e]
    exact (key L).tsum_eq

/-! ## The retained children -/

/-- The sum over the sets of retained children, among `n` born, each retained with probability
`p`. -/
def keptSum (p : ℝ) (n : ℕ) (f : List ℕ → ℝ) : ℝ :=
  ((List.range n).sublists.map fun k => p ^ k.length * (1 - p) ^ (n - k.length) * f k).sum

/-- The queue entries of the retained children `k` of the word `w` at the position `x`. -/
def born (w : List (Fin 2)) (x : Site d) (k : List ℕ) : List (List (Fin 2) × Site d) :=
  k.map fun i => (w ++ [Fin.ofNat 2 i], x)

lemma keptSum_zero (p : ℝ) (f : List ℕ → ℝ) : keptSum p 0 f = f [] := by
  simp [keptSum]

lemma keptSum_one (p : ℝ) (f : List ℕ → ℝ) : keptSum p 1 f = (1 - p) * f [] + p * f [0] := by
  have e : (List.range 1).sublists = [[], [0]] := by decide
  simp [keptSum]

lemma keptSum_two (p : ℝ) (f : List ℕ → ℝ) :
    keptSum p 2 f = (1 - p) ^ 2 * f [] + p * (1 - p) * f [0] + p * (1 - p) * f [1]
      + p ^ 2 * f [0, 1] := by
  have e : (List.range 2).sublists = [[], [0], [1], [0, 1]] := by decide
  simp [keptSum, e]
  ring

/-- A step is retained with probability `p`, and then it has the weights `c`. -/
def Thins (d : ℕ) (α : ℝ) (K : Set (Site d)) (p : ℝ) (c : Site d → ℝ) : Prop :=
  ∀ (A : Site d → ℝ) (b B : ℝ), (∀ y, |A y| ≤ B) →
    ∫ y, (open Classical in if y ∈ K then A y else b) ∂stepLaw d α
      = p * (∑' y, c y * A y) + (1 - p) * b

variable {α p : ℝ}

/-- The mean over the two steps of the children. -/
lemma thinning (hprob : IsProbabilityMeasure (stepLaw d α)) (ht : Thins d α K p c)
    (hc : Weights c) (w : List (Fin 2)) (x : Site d) {n : ℕ} (hn : n ≤ 2)
    {f : List (List (Fin 2) × Site d) → ℝ} {B : ℝ} (hf : ∀ m, |f m| ≤ B) :
    ∫ y0, (∫ y1, f (kidsK K w x n ![y0, y1]) ∂stepLaw d α) ∂stepLaw d α
      = keptSum p n fun k => Av c (born w x k) f := by
  classical
  have h0 : Fin.ofNat 2 0 = (0 : Fin 2) := rfl
  have h1 : Fin.ofNat 2 1 = (1 : Fin 2) := rfl
  interval_cases n
  · simp [kidsK, keptSum_zero, born, Av]
  · have e : ∀ y0 y1 : Site d, f (kidsK K w x 1 ![y0, y1])
        = if y0 ∈ K then f [(w ++ [0], x + y0)] else f [] := by
      intro y0 y1
      have r1 : List.range 1 = [0] := rfl
      by_cases hy : y0 ∈ K <;> simp [kidsK, r1, hy]
    simp only [e, integral_const, probReal_univ, one_smul]
    rw [ht _ _ B fun y => hf _, keptSum_one]
    simp only [born, List.map_nil, List.map_cons, Av, h0]
    ring
  · have r2 : List.range 2 = [0, 1] := rfl
    have e : ∀ y0 y1 : Site d, f (kidsK K w x 2 ![y0, y1])
        = if y1 ∈ K then
            (if y0 ∈ K then f [(w ++ [0], x + y0), (w ++ [1], x + y1)]
              else f [(w ++ [1], x + y1)])
          else (if y0 ∈ K then f [(w ++ [0], x + y0)] else f []) := by
      intro y0 y1
      by_cases hy0 : y0 ∈ K <;> by_cases hy1 : y1 ∈ K <;> simp [kidsK, r2, hy0, hy1]
    have inner : ∀ y0 : Site d, ∫ y1, f (kidsK K w x 2 ![y0, y1]) ∂stepLaw d α
        = if y0 ∈ K then
            p * (∑' y1, c y1 * f [(w ++ [0], x + y0), (w ++ [1], x + y1)])
              + (1 - p) * f [(w ++ [0], x + y0)]
          else p * (∑' y1, c y1 * f [(w ++ [1], x + y1)]) + (1 - p) * f [] := by
      intro y0
      simp only [e]
      rw [ht _ _ B fun y1 => ?_]
      · by_cases hy0 : y0 ∈ K <;> simp [hy0]
      · split_ifs <;> exact hf _
    have s2 : Summable fun y0 => c y0 *
        ∑' y1, c y1 * f [(w ++ [0], x + y0), (w ++ [1], x + y1)] :=
      summable_weighted hc fun y0 => abs_weighted_le hc fun y1 => hf _
    have s0 : Summable fun y0 => c y0 * f [(w ++ [0], x + y0)] :=
      summable_weighted hc fun y0 => hf _
    have hA : ∀ y0 : Site d,
        |p * (∑' y1, c y1 * f [(w ++ [0], x + y0), (w ++ [1], x + y1)])
          + (1 - p) * f [(w ++ [0], x + y0)]| ≤ |p| * B + |1 - p| * B := by
      intro y0
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_weighted_le hc fun y1 => hf _) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)
    have split : ∑' y0, c y0 * (p * (∑' y1, c y1 * f [(w ++ [0], x + y0), (w ++ [1], x + y1)])
          + (1 - p) * f [(w ++ [0], x + y0)])
        = p * (∑' y0, c y0 * ∑' y1, c y1 * f [(w ++ [0], x + y0), (w ++ [1], x + y1)])
          + (1 - p) * ∑' y0, c y0 * f [(w ++ [0], x + y0)] := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (s2.mul_left p).tsum_add (s0.mul_left (1 - p))]
      exact tsum_congr fun y0 => by ring
    simp only [inner]
    rw [ht _ _ _ hA, split, keptSum_two]
    simp only [born, List.map_nil, List.map_cons, Av, h0, h1]
    ring

/-! ## The mean from a state with waiting words -/

variable {lam r : ℝ}

/-- The mean of `G` of the processed vertices after `S` further steps. -/
noncomputable def V (K : Set (Site d)) (h : ℕ) (lam α r : ℝ) (c : Site d → ℝ)
    (G : List (Visit d) → ℝ) (S : ℕ) (done : List (Visit d))
    (pend : List (List (Fin 2) × Site d)) : ℝ :=
  Av c pend fun q => ∫ ω, G ((exploreKeep K h ω)^[S] (done, q)).1 ∂markLaw d lam α r

lemma abs_mean_le (g : Good d lam α r) {G : List (Visit d) → ℝ} {B : ℝ} (hB : ∀ l, |G l| ≤ B)
    (S : ℕ) (σ : Exploration d) :
    |∫ ω, G ((exploreKeep K h ω)^[S] σ).1 ∂markLaw d lam α r| ≤ B := by
  have := prob_markLaw g
  have := norm_integral_le_of_norm_le_const (μ := markLaw d lam α r)
    (f := fun ω => G ((exploreKeep K h ω)^[S] σ).1) (C := B)
    (ae_of_all _ fun ω => by simpa using hB _)
  simpa using this

/-- **One step of the exploration.** -/
theorem V_succ (g : Good d lam α r) (ht : Thins d α K p c) (hc : Weights c)
    (hprob : IsProbabilityMeasure (stepLaw d α)) {G : List (Visit d) → ℝ} {B : ℝ}
    (hB : ∀ l, |G l| ≤ B) (S : ℕ) (done : List (Visit d)) (w : List (Fin 2)) (x : Site d)
    (pend : List (List (Fin 2) × Site d)) (hpend : ∀ q ∈ pend, ¬ q.1 <+: w ∧ ¬ w <+: q.1)
    (f : Mark d → Mark d) (hf : Measurable f) (q : List (List (Fin 2) × Site d))
    (hq : q.map Prod.fst = pend.map Prod.fst) :
    ∫ ω, G ((exploreKeep K h (Function.update ω w (f (ω w))))^[S + 1] (done, (w, x) :: q)).1
        ∂markLaw d lam α r
      = ∫ u, keptSum p (1 + (memBit h done w x (f u).1).toNat - (f u).2.1.toNat)
          (fun k => Av c (born w x k) fun l =>
            ∫ ω, G ((exploreKeep K h ω)^[S] (⟨w, x, (f u).2.1⟩ :: done, q ++ l)).1
              ∂markLaw d lam α r) ∂mu d lam α r := by
  have hq' : ∀ a ∈ q, ¬ a.1 <+: w ∧ ¬ w <+: a.1 := by
    intro a ha
    have : a.1 ∈ pend.map Prod.fst := hq ▸ List.mem_map_of_mem ha
    obtain ⟨b, hb, e⟩ := List.mem_map.1 this
    exact e ▸ hpend b hb
  rw [integral_step g f hf S done w x q hq' (G := G) (B := B) hB]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  have hn : 1 + (memBit h done w x (f u).1).toNat - (f u).2.1.toNat ≤ 2 := by
    have := Bool.toNat_le (memBit h done w x (f u).1)
    omega
  exact thinning hprob ht hc w x hn
    (f := fun l => ∫ ω, G ((exploreKeep K h ω)^[S]
      (⟨w, x, (f u).2.1⟩ :: done, q ++ l)).1 ∂markLaw d lam α r)
    fun l => abs_mean_le g hB S _

end Link
end StageB
end ArwLongrange
