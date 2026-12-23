import ArwHockey.ChainProb
import ArwHockey.MeanSteps
import ArwHockey.Prob

/-!
Convergence in probability, uniformly on bounded time intervals.

The number of particles grows by at most one in each step, so it is enough to control it on a
finite grid of times.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

variable {d : ℕ} {lam : ℝ} {V : Finset (Site d)}

/-- On a trajectory of positive probability the number of particles grows by at most the number of
steps. -/
lemma occ_path_le (hS : StepSupport) (hd : 1 ≤ d) (hlam : 0 < lam) {K : ℕ}
    {γ : Fin (K + 1) → (V → Bool)} (hγ : pathLaw d lam V K γ ≠ 0) (a b : Fin (K + 1))
    (hab : (a : ℕ) ≤ b) : occ (γ b) ≤ occ (γ a) + ((b : ℕ) - a) := by
  have hstep : ∀ j : Fin K, occ (γ j.succ) ≤ occ (γ j.castSucc) + 1 := fun j => by
    refine hS d lam hd hlam V _ _ fun h0 => hγ ?_
    unfold pathLaw
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
  have key : ∀ (m : ℕ) (h : (a : ℕ) + m < K + 1), occ (γ ⟨a + m, h⟩) ≤ occ (γ a) + m := by
    intro m
    induction m with
    | zero => intro h; simp
    | succ m ih =>
      intro h
      have h' : (a : ℕ) + m < K := by omega
      have h1 : occ (γ ⟨a + (m + 1), h⟩) ≤ occ (γ ⟨a + m, by omega⟩) + 1 := hstep ⟨a + m, h'⟩
      exact h1.trans (Nat.add_le_add_right (ih (by omega)) 1)
  have h : (a : ℕ) + ((b : ℕ) - a) < K + 1 := by omega
  have hb : (⟨a + ((b : ℕ) - a), h⟩ : Fin (K + 1)) = b := Fin.ext (by simp; omega)
  have := key _ h
  rwa [hb] at this

theorem pathPiece : PathPiece := by
  intro _ hS hH d lam hd hlam T hT ε hε
  have hM : MeanSteps := meanStepsPiece wordLaw hS
  have hP : HockeyProb := probPiece hM hH
  set δ : ℝ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set M : ℕ := ⌊T / δ⌋₊ with hMdef
  set s : ℕ → ℝ := fun i => min ((i : ℝ) * δ) T with hs
  have hs0 : ∀ i, 0 ≤ s i := fun i => le_min (by positivity) hT
  have hsT : ∀ i, s i ≤ T := fun i => min_le_right _ _
  have hlim : Tendsto (fun L : ℕ => ∑ i ∈ Finset.range (M + 2),
      ∑ y ∈ Finset.univ.filter (fun y : vbox d L → Bool => ε / 2 < |frac y - curve d lam (s i)|),
        chain d lam (vbox d L) ⌊s i * (L : ℝ) ^ d⌋₊ y) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range (M + 2)) fun i _ =>
      hP d lam hd hlam (s i) (hs0 i) (ε / 2) (by positivity)
    simpa using this
  have hsmall : Tendsto (fun L : ℕ => 1 / (L : ℝ) ^ d) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_volume hd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun L => Finset.sum_nonneg fun γ _ => pathLaw_nonneg hd hlam _ γ) ?_
  filter_upwards [eventually_ge_atTop 1, hsmall.eventually_lt_const hδ0] with L hL hinv
  have hV := vbox_nonempty d hL
  have hn : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  set n : ℝ := (L : ℝ) ^ d with hndef
  set K : ℕ := ⌊T * n⌋₊ with hK
  have hidx : ∀ i, ⌊s i * n⌋₊ < K + 1 := fun i =>
    Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right (hsT i) hn.le))
  set idx : ℕ → Fin (K + 1) := fun i => ⟨⌊s i * n⌋₊, hidx i⟩ with hidxdef
  set bad : ℕ → (Fin (K + 1) → (vbox d L → Bool)) → Prop :=
    fun i γ => ε / 2 < |frac (γ (idx i)) - curve d lam (s i)| with hbad
  have hmarg : ∀ i, ∑ γ, (if bad i γ then pathLaw d lam (vbox d L) K γ else 0) =
      ∑ y ∈ Finset.univ.filter (fun y : vbox d L → Bool => ε / 2 < |frac y - curve d lam (s i)|),
        chain d lam (vbox d L) ⌊s i * n⌋₊ y := by
    intro i
    have h := sum_pathLaw_apply (d := d) (lam := lam) hd hlam hV K (idx i)
      (fun y => if ε / 2 < |frac y - curve d lam (s i)| then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_filter]
    exact h
  rw [← Finset.sum_congr rfl fun i _ => hmarg i, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_le_sum fun γ _ => ?_
  have hnn : ∀ i ∈ Finset.range (M + 2),
      0 ≤ (if bad i γ then pathLaw d lam (vbox d L) K γ else 0) := fun i _ => by
    split_ifs
    · exact pathLaw_nonneg hd hlam _ γ
    · exact le_rfl
  split_ifs with hex
  swap
  · exact Finset.sum_nonneg hnn
  by_cases hγ : pathLaw d lam (vbox d L) K γ = 0
  · rw [hγ]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> exact le_rfl
  obtain ⟨t, ht0, htT, j, hj, hfar⟩ := hex
  have hsome : ∃ i ∈ Finset.range (M + 2), bad i γ := by
    by_contra hall
    push Not at hall
    refine absurd hfar (not_lt.mpr ?_)
    set i : ℕ := ⌊t / δ⌋₊ with hi
    have hiM : i ≤ M := Nat.floor_mono (by gcongr)
    have hit : (i : ℝ) * δ ≤ t := (le_div_iff₀ hδ0).mp (Nat.floor_le (by positivity))
    have hti : t ≤ ((i + 1 : ℕ) : ℝ) * δ := by
      push_cast
      exact ((div_lt_iff₀ hδ0).mp (Nat.lt_floor_add_one _)).le
    have hsa : s i = (i : ℝ) * δ := min_eq_left (hit.trans htT)
    have hat : s i ≤ t := hsa ▸ hit
    have htb : t ≤ s (i + 1) := le_min hti htT
    have hab : s (i + 1) ≤ s i + δ := by
      rw [hsa]
      refine (min_le_left _ _).trans (le_of_eq ?_)
      push_cast
      ring
    have h1 : ¬ bad i γ := hall i (Finset.mem_range.mpr (by omega))
    have h2 : ¬ bad (i + 1) γ := hall (i + 1) (Finset.mem_range.mpr (by omega))
    simp only [hbad, not_lt] at h1 h2
    have haj : (idx i : ℕ) ≤ j := by
      rw [hj]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right hat hn.le)
    have hjb : (j : ℕ) ≤ idx (i + 1) := by
      rw [hj]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right htb hn.le)
    have hgap : (((idx (i + 1) : ℕ) : ℝ) - ((idx i : ℕ) : ℝ)) / n ≤ δ + 1 / n := by
      have hb : ((idx (i + 1) : ℕ) : ℝ) ≤ s (i + 1) * n :=
        Nat.floor_le (mul_nonneg (hs0 _) hn.le)
      have ha : s i * n < ((idx i : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm : s (i + 1) * n ≤ (s i + δ) * n := mul_le_mul_of_nonneg_right hab hn.le
      have e : δ + 1 / n = (δ * n + 1) / n := by field_simp
      rw [e]
      refine div_le_div_of_nonneg_right ?_ hn.le
      nlinarith
    have hinc : ∀ a b : Fin (K + 1), (a : ℕ) ≤ b →
        frac (γ b) ≤ frac (γ a) + (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) / n := by
      intro a b hab'
      have h := occ_path_le hS hd hlam hγ a b hab'
      have h' : (occ (γ b) : ℝ) ≤ (occ (γ a) : ℝ) + (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) := by
        rw [← Nat.cast_sub hab']
        exact_mod_cast h
      unfold frac
      rw [← hndef, ← add_div]
      exact div_le_div_of_nonneg_right h' hn.le
    have hai : ((idx i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast haj
    have hbi : ((j : ℕ) : ℝ) ≤ ((idx (i + 1) : ℕ) : ℝ) := by exact_mod_cast hjb
    have hup : frac (γ j) ≤ frac (γ (idx i)) + (δ + 1 / n) := by
      refine (hinc _ _ haj).trans (add_le_add le_rfl (le_trans ?_ hgap))
      exact div_le_div_of_nonneg_right (by linarith) hn.le
    have hlo : frac (γ (idx (i + 1))) ≤ frac (γ j) + (δ + 1 / n) := by
      refine (hinc _ _ hjb).trans (add_le_add le_rfl (le_trans ?_ hgap))
      exact div_le_div_of_nonneg_right (by linarith) hn.le
    have hc1 : curve d lam (s i) ≤ curve d lam t := min_le_min hat le_rfl
    have hc2 : curve d lam t ≤ curve d lam (s (i + 1)) := min_le_min htb le_rfl
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  obtain ⟨i, hi, hib⟩ := hsome
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hi)
  rw [ite_eq_left hib]

#print axioms pathPiece

end ArwHockey
