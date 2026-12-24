/-
Lemma 7(a) one level up: every tried box lies in the middle half of the box of level `n + 1`.
-/
import LongRange.ShortPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

namespace ConfineUpPiece

variable {d : ℕ}

/-- The index `I` of level `n` is at distance at most `s` from `R` in every coordinate. -/
def Near (R : Site d) (s : ℝ) (I : Site d) : Prop := ∀ i, |(I i : ℝ) - (R i : ℝ)| ≤ s

theorem Near.mono {R I : Site d} {s t : ℝ} (h : Near R s I) (hst : s ≤ t) : Near R t I :=
  fun i => (h i).trans hst

theorem near_self (R : Site d) {s : ℝ} (hs : 0 ≤ s) : Near R s R := fun i => by simpa using hs

theorem near_add {R I v : Site d} {s c : ℝ} (hI : Near R s I) (hv : euclNorm v ≤ c) :
    Near R (s + c) (I + v) := by
  intro i
  have hvi : |(v i : ℝ)| ≤ c := by
    refine le_trans ?_ hv
    unfold euclNorm
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun j => ((v j : ℝ)) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h : ((I + v) i : ℝ) - R i = ((I i : ℝ) - R i) + v i := by
    simp only [Pi.add_apply, Int.cast_add]; ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (hI i) hvi)

/-- All tried boxes and the boxes of all waiting jumps are at distance at most `s` from `R`. -/
def Inv (sc : Scale) (n : ℕ) (R : Site d) (s : ℝ)
    (t : List (Site d) × List (List (Site d × ℕ))) : Prop :=
  (∀ I ∈ t.1, Near R s I) ∧ ∀ L ∈ t.2, ∀ q ∈ L, Near R s (boxAt d sc n q.1)

theorem Inv.mono {sc : Scale} {n : ℕ} {R : Site d} {s t : ℝ}
    {p : List (Site d) × List (List (Site d × ℕ))} (h : Inv sc n R s p) (hst : s ≤ t) :
    Inv sc n R t p :=
  ⟨fun I hI => (h.1 I hI).mono hst, fun L hL q hq => (h.2 L hL q hq).mono hst⟩

/-- Using a list of jumps from boxes at distance `s` keeps everything at distance `s + cut`. -/
theorem inv_foldl (sc : Scale) (ξ : Marks d) (n : ℕ)
    (child : Site d → Option (List (Site d × ℕ))) (R : Site d) (s : ℝ)
    (hv : ∀ q : Site d × ℕ, euclNorm (vv ξ (n + 1) q) ≤ cut d sc (n + 1))
    (hchild : ∀ (q : Site d × ℕ) (I : Site d), ∀ out,
      child (entrance d sc ξ q n I) = some out → ∀ p ∈ out, boxAt d sc n p.1 = I)
    (l : List (Site d × ℕ)) (hl : ∀ q ∈ l, Near R s (boxAt d sc n q.1))
    (t : List (Site d) × List (List (Site d × ℕ)))
    (ht : Inv sc n R (s + cut d sc (n + 1)) t) :
    Inv sc n R (s + cut d sc (n + 1)) (l.foldl (useJump sc ξ n child) t) := by
  induction l generalizing t with
  | nil => exact ht
  | cons q l ih =>
    rw [List.foldl_cons]
    refine ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) _ ?_
    unfold useJump
    dsimp only
    split_ifs with h0 hI
    · exact ht
    · have hnear := near_add (hl q List.mem_cons_self) (hv q)
      refine ⟨fun I hI' => ?_, fun L hL p hp => ?_⟩
      · rcases List.mem_cons.1 hI' with rfl | hI'
        · exact hnear
        · exact ht.1 I hI'
      · rcases List.mem_append.1 hL with hL | hL
        · exact ht.2 L hL p hp
        · rw [Option.mem_toList] at hL
          rw [hchild q _ L hL p hp]
          exact hnear
    · exact ht

/-- The invariant of the exploration: after `m` processed boxes everything is within `m` steps. -/
theorem inv_iterate (sc : Scale) (ξ : Marks d) (n : ℕ)
    (child : Site d → Option (List (Site d × ℕ))) (R : Site d)
    (hc : 0 ≤ cut d sc (n + 1))
    (hv : ∀ q : Site d × ℕ, euclNorm (vv ξ (n + 1) q) ≤ cut d sc (n + 1))
    (hchild : ∀ (q : Site d × ℕ) (I : Site d), ∀ out,
      child (entrance d sc ξ q n I) = some out → ∀ p ∈ out, boxAt d sc n p.1 = I)
    (s₀ : StateUp d)
    (h₀ : s₀.done.length ≤ max 1 (kn sc (n + 1)) ∧
      Inv sc n R ((s₀.done.length : ℝ) * cut d sc (n + 1)) (s₀.tried, s₀.queue))
    (T : ℕ) :
    let s := (stepUp sc ξ n child)^[T] s₀
    s.done.length ≤ max 1 (kn sc (n + 1)) ∧
      Inv sc n R ((s.done.length : ℝ) * cut d sc (n + 1)) (s.tried, s.queue) := by
  induction T with
  | zero => exact h₀
  | succ T ih =>
    intro s
    have hs : s = stepUp sc ξ n child ((stepUp sc ξ n child)^[T] s₀) :=
      Function.iterate_succ_apply' _ _ _
    rw [hs]
    set u := (stepUp sc ξ n child)^[T] s₀ with hu
    obtain ⟨hlen, hinv⟩ := ih
    unfold stepUp
    split_ifs with hlt
    swap
    · exact ⟨hlen, hinv⟩
    rcases hq : u.queue with _ | ⟨L, rest⟩
    · exact ⟨hlen, hinv⟩
    dsimp only
    rw [hq] at hinv
    have hlen' : (u.done ++ [L]).length = u.done.length + 1 := by simp
    have hcast : ((u.done ++ [L]).length : ℝ) * cut d sc (n + 1)
        = (u.done.length : ℝ) * cut d sc (n + 1) + cut d sc (n + 1) := by
      rw [hlen']; push_cast; ring
    refine ⟨by omega, ?_⟩
    rw [hcast]
    refine inv_foldl sc ξ n child R _ hv hchild _ (fun q hq' => ?_) _ ?_
    · exact hinv.2 L List.mem_cons_self q (List.mem_of_mem_take hq')
    · refine Inv.mono (s := (u.done.length : ℝ) * cut d sc (n + 1))
        ⟨hinv.1, fun L' hL' => hinv.2 L' (List.mem_cons_of_mem _ hL')⟩ (by linarith)

end ConfineUpPiece

open ConfineUpPiece in
theorem ConfineUpPiece_holds : ConfineUpPiece := by
  intro hent d lam c₀ C₀ α _ n hn sc hloc e he ξ hgood L₀ hL₀ I hI y hy
  set R := boxAt d sc n e with hR
  set M := side d sc (n + 1) with hM
  have hc : 0 ≤ cut d sc (n + 1) := by unfold cut; positivity
  have hv : ∀ q : Site d × ℕ, euclNorm (vv ξ (n + 1) q) ≤ cut d sc (n + 1) := fun q =>
    (((hgood q.1).2 q.2).2 (n + 1) (by omega)).2
  have hchild : ∀ (q : Site d × ℕ) (I : Site d), ∀ out,
      trial d sc ξ n (entrance d sc ξ q n I) = some out → ∀ p ∈ out, boxAt d sc n p.1 = I := by
    intro q I out hout p hp
    have hz : ∀ i, 1 ≤ i → i ≤ n → zz ξ i q ∈ zBox d sc i := fun i hi _ =>
      (((hgood q.1).2 q.2).2 i hi).1
    obtain ⟨hbox, hoff⟩ := (hent d sc ξ q n I).1 hz
    have hcen : Central d sc n (entrance d sc ξ q n I) := fun m h1 h2 => by
      rw [hoff m h1 h2]; exact hz m h1 h2
    have h := ((hloc _ hcen ξ hgood).2 out hout).2.2 p hp
    rw [h.2.1, hbox]
  have hen : Central d sc n e := fun m h1 h2 => he m h1 (by omega)
  have hroot : ∀ q ∈ L₀, boxAt d sc n q.1 = R := fun q hq =>
    (((hloc e hen ξ hgood).2 L₀ hL₀).2.2 q hq).2.1
  -- the root box
  have hfirst : Inv sc n R ((0 : ℝ) + cut d sc (n + 1))
      ((L₀.take (rootUse d sc n)).foldl (useJump sc ξ n (trial d sc ξ n)) ([R], [])) := by
    refine inv_foldl sc ξ n _ R 0 hv hchild _ (fun q hq => ?_) _ ⟨fun J hJ => ?_, by simp⟩
    · rw [hroot q (List.mem_of_mem_take hq)]
      exact near_self R le_rfl
    · rw [List.mem_singleton.1 hJ]
      exact near_self R (by linarith)
  -- all boxes
  have hfin := inv_iterate sc ξ n (trial d sc ξ n) R hc hv hchild
    ⟨((L₀.take (rootUse d sc n)).foldl (useJump sc ξ n (trial d sc ξ n)) ([R], [])).1,
      ((L₀.take (rootUse d sc n)).foldl (useJump sc ξ n (trial d sc ξ n)) ([R], [])).2, [L₀]⟩
    ⟨le_max_left _ _, by simpa using hfirst⟩ (kn sc (n + 1))
  obtain ⟨hlen, hinv⟩ := hfin
  have hI' := hinv.1 I hI
  set m := (runUp sc ξ n (trial d sc ξ n) e L₀).done.length with hm
  have hlen2 : m ≤ max 1 (kn sc (n + 1)) := hlen
  have hfar : (m : ℝ) * cut d sc (n + 1) ≤ (M : ℝ) / 100 := by
    rcases Nat.eq_zero_or_pos (kn sc (n + 1)) with h0 | h0
    · have : cut d sc (n + 1) = 0 := by simp [cut, h0]
      rw [this, mul_zero]
      positivity
    · have hle : (m : ℝ) ≤ (kn sc (n + 1) : ℝ) := by
        exact_mod_cast hlen2.trans (max_le h0 le_rfl)
      have hk : (0 : ℝ) < (kn sc (n + 1) : ℝ) := by exact_mod_cast h0
      refine (mul_le_mul_of_nonneg_right hle hc).trans (le_of_eq ?_)
      unfold cut
      rw [← hM]
      field_simp
  have hnear : Near R ((M : ℝ) / 100) I := Near.mono (s := (m : ℝ) * cut d sc (n + 1)) hI' hfar
  -- the offset
  set c := boxAt d sc (n + 1) e with hcdef
  have hcen : ∀ i, 8 * |R i - (M : ℤ) * c i| ≤ (M : ℤ) := fun i => by
    have h := he (n + 1) (by omega) le_rfl i
    simpa [offset, ← hM, ← hR, ← hcdef] using h
  have h4 : ∀ i, 4 * |I i - (M : ℤ) * c i| ≤ (M : ℤ) := by
    intro i
    have h1 : (8 : ℝ) * |(R i : ℝ) - (M : ℝ) * (c i : ℝ)| ≤ (M : ℝ) := by
      exact_mod_cast hcen i
    have h2 := hnear i
    have h3 := abs_sub_le (I i : ℝ) (R i : ℝ) ((M : ℝ) * (c i : ℝ))
    have h5 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have : (4 : ℝ) * |(I i : ℝ) - (M : ℝ) * (c i : ℝ)| ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hodd : M % 2 = 1 := by rw [hM]; unfold side; omega
  have hbox : boxAt d sc (n + 1) y = c := by
    funext i
    have hMz : (M : ℤ) ≠ 0 := by omega
    have habs : |I i - (M : ℤ) * c i| ≤ (M : ℤ) / 2 := by
      have := h4 i
      have := abs_nonneg (I i - (M : ℤ) * c i)
      omega
    obtain ⟨hlo, hhi⟩ := abs_le.1 habs
    show (boxAt d sc n y i + (side d sc (n + 1) : ℤ) / 2) / (side d sc (n + 1) : ℤ) = c i
    rw [hy, ← hM]
    have hsplit : I i + (M : ℤ) / 2 = (I i - (M : ℤ) * c i + (M : ℤ) / 2) + (M : ℤ) * c i := by
      ring
    rw [hsplit, Int.add_mul_ediv_left _ _ hMz, Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]
  refine ⟨hbox, fun i => ?_⟩
  have : offset d sc (n + 1) y i = I i - (M : ℤ) * c i := by
    simp [offset, hy, hbox, ← hM]
  rw [this]
  exact h4 i

end Short
end ArwLongrange
