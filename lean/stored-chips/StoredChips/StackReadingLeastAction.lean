import StoredChips.StackReadingLaw
import ArwStacks.CountCocycle

/-!
The least action argument for the forward reading.

If `c` counts the particles taken in at each site, then the letters used at `j` are those up to
`c j + b j 0 - b j (c j)`, which is nondecreasing in `c j`, and `c` stays below the least solution
`C` of `C = δ + (arrivals produced by C)` until the two agree.

The lemmas `count_eq_sum` and `arr_eq_arrN` are copied from the library `arw-thermodynamic`, file
`Thermodynamic/Sandpile/Split.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open ArwMonotonicity ArwDensity
open StoredChips (Rule State Heights run step receive neighbour)

namespace HeightStacks

variable {R : Rule} {d : ℕ} {W : Finset (Site d)}

/-! ### Arrivals, counted forward -/

/-- Arrivals at `x` when the first `c i` letters of every site `i` are used. -/
def arrN (e : W → ℕ → Fin d × Bool) (c : W → ℕ) (x : W) : ℕ :=
  ∑ i, ∑ k ∈ Finset.range (c i), if neighbour (i : Site d) (e i k) = (x : Site d) then 1 else 0

lemma arrN_mono (e : W → ℕ → Fin d × Bool) {c c' : W → ℕ} (h : c ≤ c') (x : W) :
    arrN e c x ≤ arrN e c' x :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.range_mono (h i))

/-- `n` further letters at `i`. -/
lemma arrN_add_single (e : W → ℕ → Fin d × Bool) (c : W → ℕ) (i x : W) (n : ℕ) :
    arrN e (c + Pi.single i n) x = arrN e c x
      + (Finset.univ.filter fun t : Fin n =>
          neighbour (i : Site d) (e i (c i + t)) = (x : Site d)).card := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range
    fun k => if neighbour (i : Site d) (e i (c i + k)) = (x : Site d) then 1 else 0]
  unfold arrN
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Pi.add_apply, Pi.single_eq_same,
    Finset.sum_range_add, add_right_comm]
  refine congrArg (fun z => _ + z + _) (Finset.sum_congr rfl fun j hj => ?_)
  rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]

lemma count_eq_sum (w : ℤ → Fin d × Bool) (S : Set (Fin d × Bool)) (n : ℕ) :
    ArwStacks.count w S (n : ℤ)
      = ∑ k ∈ Finset.range n, if w ((k : ℤ) + 1) ∈ S then (1 : ℤ) else 0 := by
  induction n with
  | zero => simp [ArwStacks.count]
  | succ n ih =>
    rw [Nat.cast_succ, ArwStacks.count_succ, ih, Finset.sum_range_succ]

lemma arr_eq_arrN [NeZero d] (e : W → ℤ → Fin d × Bool) (c : W → ℕ) (j : W) :
    (gridNet d W).arr e (fun i => (c i : ℤ)) j
      = (arrN (fun i n => e i ((n : ℤ) + 1)) c j : ℤ) := by
  unfold ArwStacks.Net.arr arrN
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [count_eq_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have key : (gridNet d W).head i (e i ((n : ℤ) + 1)) = some j
      ↔ neighbour (i : Site d) (e i ((n : ℤ) + 1)) = (j : Site d) := by
    have e1 : neighbour (i : Site d) (e i ((n : ℤ) + 1))
        = nbr (i : Site d) (e i ((n : ℤ) + 1)) := rfl
    rw [e1]
    simp only [HeightStacks.gridNet, ArwStacks.gridNet]
    by_cases h : nbr (i : Site d) (e i ((n : ℤ) + 1)) ∈ W
    · rw [dite_eq_left h, Option.some_inj, Subtype.ext_iff]
    · rw [dite_eq_right h]
      exact iff_of_false (Option.some_ne_none j).symm fun hj => h (hj ▸ j.2)
  by_cases h : neighbour (i : Site d) (e i ((n : ℤ) + 1)) = (j : Site d)
  · rw [ite_eq_left h]
    exact ite_eq_left (key.2 h)
  · rw [ite_eq_right h]
    exact ite_eq_right fun h' => h (key.1 h')

/-! ### The reading of given stacks -/

/-- Letters used at `j` after `n` particles have been taken in there. -/
def dSeq (b : W → ℕ → Fin (R.B + 1)) (j : W) (n : ℕ) : ℕ := n + b j 0 - b j n

/-- The letters not used after `c`. -/
def eAt (e : W → ℕ → Fin d × Bool) (b : W → ℕ → Fin (R.B + 1)) (c : W → ℕ) :
    W → ℕ → Fin d × Bool :=
  fun j m => e j (dSeq b j (c j) + m)

/-- The heights from the present ones on, after `c`. -/
def bAt (b : W → ℕ → Fin (R.B + 1)) (c : W → ℕ) : W → ℕ → Fin (R.B + 1) :=
  fun j m => b j (c j + m)

/-- The state after `c`, from the waiting particles `δ`. -/
def conf (e : W → ℕ → Fin d × Bool) (b : W → ℕ → Fin (R.B + 1)) (δ c : W → ℕ) : State R W :=
  (fun j => b j (c j), fun j => δ j + arrN e (fun l => dSeq b l (c l)) j - c j)

lemma height_le (b : W → ℕ → Fin (R.B + 1)) (hb : ∀ j n, (b j (n + 1) : ℕ) ≤ b j n + 1) (j : W)
    {n m : ℕ} (h : n ≤ m) : (b j m : ℕ) + n ≤ b j n + m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have := hb j m
    omega

/-- If `C = δ + (arrivals produced by C)` is the least solution, the reading ends at `C`. -/
lemma fwd_least (e : W → ℕ → Fin d × Bool) (b : W → ℕ → Fin (R.B + 1)) (δ C : W → ℕ)
    (hb : ∀ j n, (b j (n + 1) : ℕ) ≤ b j n + 1)
    (hC : ∀ j, C j = δ j + arrN e (fun l => dSeq b l (C l)) j)
    (hmin : ∀ c : W → ℕ, (∀ j, δ j + arrN e (fun l => dSeq b l (c l)) j ≤ c j) → C ≤ c) :
    ∃ k, fwd k ((fun j => b j 0, δ) : State R W) e b = (fun j => b j (C j), 0) := by
  have hD : ∀ c c' : W → ℕ, c ≤ c' →
      (fun l => dSeq b l (c l)) ≤ fun l => dSeq b l (c' l) := by
    intro c c' h j
    have := height_le b hb j (h j)
    have := height_le b hb j (Nat.zero_le (c j))
    simp only [dSeq]
    omega
  have claim : ∀ (n : ℕ) (c : W → ℕ), c ≤ C →
      (∀ j, c j ≤ δ j + arrN e (fun l => dSeq b l (c l)) j) →
      ∃ c' : W → ℕ, c' ≤ C ∧
        fwd n (conf e b δ c) (eAt e b c) (bAt b c) = conf e b δ c' ∧
        ((conf e b δ c').2 = 0 ∨ ∑ j, c j + n ≤ ∑ j, c' j) := by
    intro n
    induction n with
    | zero => exact fun c hc _ => ⟨c, hc, rfl, Or.inr le_rfl⟩
    | succ n ih =>
      intro c hc hfront
      by_cases h : ∃ j, 1 ≤ (conf e b δ c).2 j
      swap
      · refine ⟨c, hc, fwd_stuck _ _ _ _ h, Or.inl (funext fun j => ?_)⟩
        have := not_exists.1 h j
        rw [Pi.zero_apply]
        omega
      obtain ⟨i, hi0⟩ : ∃ i, i = h.choose := ⟨_, rfl⟩
      have hi : c i < δ i + arrN e (fun l => dSeq b l (c l)) i := by
        have := h.choose_spec
        rw [← hi0] at this
        simp only [conf] at this
        omega
      set c1 := Function.update c i (c i + 1) with hc1def
      have hc1i : c1 i = c i + 1 := Function.update_self ..
      have hc1j : ∀ j, j ≠ i → c1 j = c j := fun j hj => Function.update_of_ne hj ..
      have hle : c ≤ c1 := by
        intro j
        rcases eq_or_ne j i with rfl | hj
        · exact (Nat.le_succ _).trans_eq hc1i.symm
        · exact (hc1j j hj).ge
      set N := (b i (c i) : ℕ) + 1 - b i (c i + 1) with hN
      have hdi : dSeq b i (c i + 1) = dSeq b i (c i) + N := by
        have := hb i (c i)
        have := height_le b hb i (Nat.zero_le (c i))
        simp only [dSeq, hN]
        omega
      have hd1 : (fun l => dSeq b l (c1 l))
          = (fun l => dSeq b l (c l)) + Pi.single i N := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · rw [Pi.add_apply, Pi.single_eq_same, hc1i, hdi]
        · rw [Pi.add_apply, Pi.single_eq_of_ne hj, hc1j j hj, add_zero]
      have harr : ∀ x, arrN e (fun l => dSeq b l (c1 l)) x
          = arrN e (fun l => dSeq b l (c l)) x
            + (Finset.univ.filter fun t : Fin N =>
              neighbour (i : Site d) (e i (dSeq b i (c i) + t)) = (x : Site d)).card := by
        intro x
        rw [hd1, arrN_add_single]
      have hstate : receive (conf e b δ c) i (b i (c i + 1))
          (fun m : Fin N => e i (dSeq b i (c i) + m)) = conf e b δ c1 := by
        refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
        · rcases eq_or_ne x i with rfl | hx
          · simp [receive, conf, hc1i]
          · simp [receive, conf, hc1j x hx, hx]
        · have := harr x
          have := hfront x
          simp only [receive, conf]
          rcases eq_or_ne x i with rfl | hx
          · rw [Function.update_self, hc1i]
            omega
          · rw [Function.update_of_ne hx, hc1j x hx]
            omega
      have he : dropAt i N (eAt e b c) = eAt e b c1 := by
        funext j m
        rcases eq_or_ne j i with rfl | hj
        · simp only [dropAt, eAt, Function.update_self, hc1i, hdi]
          exact congrArg _ (by omega)
        · simp only [dropAt, eAt, Function.update_of_ne hj, hc1j j hj]
      have hbb : dropAt i 1 (bAt b c) = bAt b c1 := by
        funext j m
        rcases eq_or_ne j i with rfl | hj
        · simp only [dropAt, bAt, Function.update_self, hc1i]
          exact congrArg _ (by omega)
        · simp only [dropAt, bAt, Function.update_of_ne hj, hc1j j hj]
      have hstep : fwd (n + 1) (conf e b δ c) (eAt e b c) (bAt b c)
          = fwd n (conf e b δ c1) (eAt e b c1) (bAt b c1) := by
        refine (fwd_succ n _ _ _ h).trans ?_
        rw [← hi0, ← hstate, ← he, ← hbb]
        rfl
      have hc1C : c1 ≤ C := by
        intro j
        dsimp only
        rcases eq_or_ne j i with rfl | hj
        · have := arrN_mono e (hD c C hc) j
          have := hC j
          omega
        · rw [hc1j j hj]
          exact hc j
      have hfront1 : ∀ j, c1 j ≤ δ j + arrN e (fun l => dSeq b l (c1 l)) j := by
        intro j
        have := arrN_mono e (hD c c1 hle) j
        have := hfront j
        rcases eq_or_ne j i with rfl | hj
        · omega
        · rw [hc1j j hj]
          omega
      obtain ⟨c', hc', hf, hend⟩ := ih c1 hc1C hfront1
      refine ⟨c', hc', hstep.trans hf, hend.imp_right fun hsum => ?_⟩
      have e1 : ∑ j, c1 j = ∑ j, c j + 1 := by
        have e2 : c1 = c + Pi.single i 1 := by
          funext j
          rcases eq_or_ne j i with rfl | hj
          · rw [Pi.add_apply, Pi.single_eq_same, hc1i]
          · rw [Pi.add_apply, Pi.single_eq_of_ne hj, hc1j j hj, add_zero]
        rw [e2]
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
          ite_true]
      omega
  obtain ⟨c', hc', hf, hend⟩ := claim (∑ j, C j + 1) 0 (fun _ => Nat.zero_le _)
    fun _ => Nat.zero_le _
  have e0 : eAt e b 0 = e := by
    funext j m
    simp [eAt, dSeq]
  have b0 : bAt b 0 = b := by
    funext j m
    simp [bAt]
  have s0 : conf e b δ 0 = ((fun j => b j 0, δ) : State R W) := by
    refine Prod.ext rfl (funext fun j => ?_)
    simp [conf, dSeq, arrN]
  rw [e0, b0, s0] at hf
  refine ⟨_, hf.trans ?_⟩
  rcases hend with h0 | hsum
  swap
  · have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hc' j
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add] at hsum
    omega
  have hCc : C ≤ c' := hmin c' fun j => by
    have := congrFun h0 j
    simp only [conf, Pi.zero_apply] at this
    omega
  obtain rfl := le_antisymm hc' hCc
  refine Prod.ext rfl (funext fun j => ?_)
  have := congrFun h0 j
  exact this

end HeightStacks
