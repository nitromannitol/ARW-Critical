import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

theorem HighStmt_holds : HighStmt := by
  intro Ω _ P _ F G q κ h l u v p0 hl huv hp0 hpulse k hk x a c
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  set p : Fin (n + 2) → ℚ := fun i => x + (i.1 : ℚ) * l with hpdef
  have hp : StrictMono p := by
    intro i j hij
    have h1 : (i.1 : ℚ) < j.1 := by exact_mod_cast hij
    have h2 := mul_lt_mul_of_pos_right h1 hl
    simp only [hpdef]
    linarith
  set K : ℝ := ((n + 1 : ℕ) : ℝ) with hK
  have hK0 : 0 < K := by positivity
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  set σ : ℕ → ℝ := fun m => a + (c - a) * m / K + (l : ℝ) * (u + v) / 4 * (m * ((m : ℝ) - K))
    with hσ
  set s : Fin (n + 2) → ℝ := fun i => σ i.1 with hs
  have hd : ∀ m : ℕ, (σ (m + 1) - σ m) / (l : ℝ)
      = (c - a) / (K * l) + (u + v) / 4 * (2 * m + 1 - K) := by
    intro m
    have hK' := hK0.ne'
    have hl' := hlR.ne'
    simp only [hσ]
    push_cast
    field_simp
    ring
  have hlen : ∀ i : Fin (n + 1), p i.succ = p i.castSucc + l := by
    intro i
    simp only [hpdef, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  have hlenR : ∀ i : Fin (n + 1), ((p i.succ : ℚ) : ℝ) - (p i.castSucc : ℚ) = (l : ℝ) := by
    intro i
    rw [hlen i]
    push_cast
    ring
  have hw : ∀ i : Fin (n + 1), p i.castSucc < p i.succ := fun i => hp Fin.castSucc_lt_succ
  set E : Fin (n + 1) → Set Ω := fun i =>
    {ω | u ≤ (resid F G (p i.castSucc) (p i.succ) (s i.castSucc) (s i.succ) ω).1 ∧
      v ≤ (resid F G (p i.castSucc) (p i.succ) (s i.castSucc) (s i.succ) ω).2} with hEdef
  have hE : ∀ i, ENNReal.ofReal p0 ≤ P (E i) := by
    intro i
    simp only [hEdef]
    rw [hlen i]
    exact hpulse _ _ _
  have hprod : P (⋂ i, E i) = ∏ i, P (E i) := by
    have hind := h.indep (n + 1) p hp
    set top : ∀ i : Fin (n + 1),
        {s : ℚ × ℚ // p i.castSucc ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ p i.succ} :=
      fun i => ⟨(p i.castSucc, p i.succ), le_rfl, hw i, le_rfl⟩ with htop
    set T : ∀ i : Fin (n + 1), Set ({s : ℚ × ℚ // p i.castSucc ≤ s.1 ∧ s.1 < s.2 ∧
          s.2 ≤ p i.succ} → ℝ → ℝ → ℝ × ℝ) := fun i =>
      {d | u ≤ (d (top i) (s i.castSucc) (s i.succ)).1
          - (s i.castSucc - s i.succ) / (((p i.succ : ℚ) : ℝ) - (p i.castSucc : ℚ)) ∧
        v ≤ (d (top i) (s i.castSucc) (s i.succ)).2
          - (s i.succ - s i.castSucc) / (((p i.succ : ℚ) : ℝ) - (p i.castSucc : ℚ))} with hT
    have hTm : ∀ i, MeasurableSet (T i) := by
      intro i
      have hm : Measurable fun d : {s : ℚ × ℚ // p i.castSucc ≤ s.1 ∧ s.1 < s.2 ∧
          s.2 ≤ p i.succ} → ℝ → ℝ → ℝ × ℝ => d (top i) (s i.castSucc) (s i.succ) :=
        (measurable_pi_apply (s i.succ)).comp
          ((measurable_pi_apply (s i.castSucc)).comp (measurable_pi_apply (top i)))
      exact (measurableSet_le measurable_const ((measurable_fst.comp hm).sub_const _)).inter
        (measurableSet_le measurable_const ((measurable_snd.comp hm).sub_const _))
    have := hind.measure_inter_preimage_eq_mul Finset.univ (sets := T) (fun i _ => hTm i)
    simp only [Finset.mem_univ, iInter_true] at this
    exact this
  have hsub : (⋂ i, E i) ≤ᵐ[P]
      {ω | u + (((n + 1 : ℕ) : ℝ) - 1) * (u + v) / 4
          ≤ (resid F G x (x + ((n + 1 : ℕ) : ℚ) * l) a c ω).1 ∧
        v + (((n + 1 : ℕ) : ℝ) - 1) * (u + v) / 4
          ≤ (resid F G x (x + ((n + 1 : ℕ) : ℚ) * l) a c ω).2} := by
    filter_upwards [h.glueUp] with ω hg
    intro hω
    have hω' : ∀ i : Fin (n + 1),
        u ≤ F (p i.castSucc) (p i.succ) (s i.castSucc) (s i.succ) ω
            + (σ (i.1 + 1) - σ i.1) / (l : ℝ) ∧
          v ≤ G (p i.castSucc) (p i.succ) (s i.castSucc) (s i.succ) ω
            - (σ (i.1 + 1) - σ i.1) / (l : ℝ) := by
      intro i
      have h1 : ω ∈ E i := Set.mem_iInter.1 hω i
      obtain ⟨h2, h3⟩ := h1
      unfold resid at h2 h3
      simp only at h2 h3
      rw [hlenR i] at h2 h3
      have e1 : s i.castSucc = σ i.1 := rfl
      have e2 : s i.succ = σ (i.1 + 1) := rfl
      have e3 : (s i.castSucc - s i.succ) / (l : ℝ) = -((σ (i.1 + 1) - σ i.1) / (l : ℝ)) := by
        rw [e1, e2]; ring
      have e4 : (s i.succ - s i.castSucc) / (l : ℝ) = (σ (i.1 + 1) - σ i.1) / (l : ℝ) := by
        rw [e1, e2]
      rw [e3] at h2
      rw [e4] at h3
      constructor <;> linarith
    have hgl := hg n p hp s (fun i => by
      have h1 := (hω' i.castSucc).2
      have h2 := (hω' i.succ).1
      rw [Fin.succ_castSucc] at h1 ⊢
      rw [hd] at h1 h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      push_cast at h1 h2
      linarith)
    have hp0' : p 0 = x := by simp [hpdef]
    have hplast : p (Fin.last (n + 1)) = x + ((n + 1 : ℕ) : ℚ) * l := by simp [hpdef]
    have hs0 : s 0 = a := by simp [hs, hσ]
    have hslast : s (Fin.last (n + 1)) = c := by
      have hK' := hK0.ne'
      simp only [hs, hσ, Fin.val_last]
      rw [← hK, sub_self, mul_zero, mul_zero, add_zero, mul_div_cancel_right₀ _ hK']
      ring
    have hden : ((x + ((n + 1 : ℕ) : ℚ) * l : ℚ) : ℝ) - (x : ℝ) = K * l := by
      rw [hK]
      push_cast
      ring
    have hfirst := (hω' 0).1
    have hlast := (hω' (Fin.last n)).2
    rw [hd] at hfirst hlast
    simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, mul_zero, zero_add] at hfirst hlast
    have hn : (n : ℝ) = K - 1 := by rw [hK]; push_cast; ring
    rw [hn] at hlast
    have hF : F (p (0 : Fin (n + 1)).castSucc) (p (0 : Fin (n + 1)).succ)
          (s (0 : Fin (n + 1)).castSucc) (s (0 : Fin (n + 1)).succ) ω
        ≤ F x (x + ((n + 1 : ℕ) : ℚ) * l) a c ω := by
      have := hgl.1
      rw [hp0', hplast, hs0, hslast] at this
      rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hp0', hs0]
      exact this
    have hG : G (p (Fin.last n).castSucc) (p (Fin.last n).succ)
          (s (Fin.last n).castSucc) (s (Fin.last n).succ) ω
        ≤ G x (x + ((n + 1 : ℕ) : ℚ) * l) a c ω := by
      have := hgl.2
      rw [Fin.succ_last]
      rw [hp0', hplast, hs0, hslast] at this
      rw [hplast, hslast]
      exact this
    have e1 : (a - c) / (K * (l : ℝ)) = -((c - a) / (K * l)) := by ring
    change _ ∧ _
    unfold resid
    simp only
    rw [hden, e1, ← hK]
    constructor <;> linarith
  calc ENNReal.ofReal (p0 ^ (n + 1)) = ∏ _i : Fin (n + 1), ENNReal.ofReal p0 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hp0.le]
    _ ≤ ∏ i, P (E i) := Finset.prod_le_prod (fun i _ => hE i)
    _ = P (⋂ i, E i) := hprod.symm
    _ ≤ _ := measure_mono_ae hsub

end ArwHyper.Paths

#print axioms ArwHyper.Paths.HighStmt_holds
