/-
The first inequality for the expected odometer (lower.tex, l.529-556, its part on `π_V`): the
state of the site `i` and any increasing function of the other sites are bounded below by the
product of `s_i` and the terminal mean of the network without `i`.

The argument compares, on the finite chain, the network with a second one in which the sleep
rate at `i` is `t`, stabilizes first outside `i`, and lets `t` tend to infinity. Monotonicity
in the domain is applied to the second network. The law `ν` of the text is not defined here:
the same two steps are run on the finite chain.
-/
import Hyperuniformity.PenaltySteps
import ArwMonotonicity.Main
import ArwStacks.TerminalLawARW
import ArwStacks.AllMeasurable
import ArwStacks.RestrictTransient

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

private lemma integral_stat_eq_law {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (N : Data V) (hN : Admissible N) (hP : net.P = N.P) (s : V → ℝ)
    (hs : ∀ i, N.lam i / (1 + N.lam i) = s i) (F : (V → Bool) → ℝ) :
    ∫ x, F x ∂net.stat (iidBits s) = ∑ x, F x * ArwMonotonicity.law N (fun _ => 1) x := by
  have hs' : (fun i => N.lam i / (1 + N.lam i)) = s := funext hs
  have hm : Measurable fun ω => net.eta ω 1 := by
    refine Measurable.of_eval fun i => ?_
    have hb : Measurable fun p : ℤ × Env A => p.2.2 i p.1 :=
      measurable_from_prod_countable_right fun n =>
        (measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_snd)
    exact hb.comp (((measurable_pi_apply i).comp
      ((AllMeasurable_holds net).2.2.1 1)).prodMk measurable_id)
  have hpt : ∀ x, net.stat (iidBits s) {x}
      = ENNReal.ofReal (ArwMonotonicity.law N (fun _ => 1) x) := by
    intro x
    rw [Net.stat, Measure.map_apply hm (measurableSet_singleton x), ← hs']
    exact TerminalLawARW_holds net N hN hP (fun _ => 1) x
  have : IsFiniteMeasure (net.stat (iidBits s)) :=
    ⟨by
      rw [← Finset.coe_univ, ← sum_measure_singleton]
      exact ENNReal.sum_lt_top.2 fun x _ => by rw [hpt]; exact ENNReal.ofReal_lt_top⟩
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [measureReal_def, hpt,
    ENNReal.toReal_ofReal ((lawIsProbability V N hN (fun _ => 1)).1 x), smul_eq_mul, mul_comm]

private lemma net_row_le_one {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
    [∀ i, Fintype (A i)] (net : Net V A) (i : V) : ∑ j, net.P i j ≤ 1 := by
  have h1 : ∑ a, (net.p i a).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => (net.p i).apply_ne_top a,
      ← tsum_fintype (L := .unconditional _), (net.p i).tsum_coe, ENNReal.toReal_one]
  simp only [Net.P, Matrix.of_apply]
  rw [Finset.sum_comm, ← h1]
  refine Finset.sum_le_sum fun a _ => ?_
  cases h : net.head i a with
  | none => simp
  | some k => simp [Finset.sum_ite_eq]

section Chain

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V} {i : V}

omit [Fintype V] in
private lemma site_held {η : Conf V} (h : 0 < actives (η i)) {j : V} (hj : j ≠ i)
    (m : Move V) : 0 < actives (move j m η i) := by
  have ha : ∀ o : Option ℕ, 0 < actives (arrive o) := fun o => by
    cases o <;> simp [arrive, actives]
  have hl : leave η j i = η i := Function.update_of_ne hj.symm _ _
  match m with
  | none => rwa [show move j none η i = η i from Function.update_of_ne hj.symm _ _]
  | some none => change 0 < actives (leave η j i); rwa [hl]
  | some (some k) =>
      change 0 < actives (Function.update (leave η j) k (arrive (leave η j k)) i)
      rcases eq_or_ne i k with rfl | hk
      · rw [Function.update_self]; exact ha _
      · rwa [Function.update_of_ne hk, hl]

private lemma topple_nonneg' (hN : Admissible N) (j : V) {f : Conf V → ℝ} (hf : ∀ ζ, 0 ≤ f ζ)
    (η : Conf V) : 0 ≤ topple N j f η := by
  have := topple_mono_of hN j (f := fun _ => 0) (g := f) (η := η) (hf _) (fun _ => hf _) (hf _)
  rwa [topple_const] at this

private lemma reach_nonneg (hN : Admissible N) (U : Finset V) (k : ℕ) (η : Conf V) :
    0 ≤ reachX N i U k η := by
  induction k generalizing η with
  | zero => exact zero_le_one
  | succ k ih =>
      refine stab_nonneg hN (fun ζ _ => ?_) η
      split
      · exact topple_nonneg' hN i ih ζ
      · exact le_rfl

/-- The comparison of the two chains. `Nt` differs from `N` only in the sleep rate at `i`. -/
private lemma sleep_compare (hN : Admissible N) {Nt : Data V} (hNt : Admissible Nt)
    (hP : Nt.P = N.P) (hlam : ∀ j, j ≠ i → Nt.lam j = N.lam j) {M : ℝ} (hM : 0 ≤ M)
    (g : (↥(Finset.univ.erase i) → Bool) → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hgM : ∀ y, g y ≤ M)
    (η0 : Conf V) (h0 : 0 < actives (η0 i)) :
    sleepProb N i * (stab Nt Finset.univ (fun ζ => g fun k => pattern ζ k.1) η0
        - (1 - sleepProb Nt i) * M)
      ≤ stab N Finset.univ (fun ζ => Sys.num (pattern ζ i) * g fun k => pattern ζ k.1) η0 := by
  let U : Finset V := Finset.univ.erase i
  obtain ⟨F, hF⟩ : ∃ F : Conf V → ℝ, F = stab N Finset.univ
      (fun ζ => Sys.num (pattern ζ i) * g fun k => pattern ζ k.1) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Conf V → ℝ, H = stab Nt Finset.univ
      (fun ζ => g fun k : U => pattern ζ k.1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sleepProb N i := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (1 - sleepProb Nt i) * M := ⟨_, rfl⟩
  rw [← hF, ← hH, ← hs, ← hσ]
  have s0 : 0 ≤ s := hs ▸ (sleepProb_pos hN i).le
  have s1 : s < 1 := hs ▸ sleepProb_lt_one hN i
  have t0 : 0 ≤ sleepProb Nt i := (sleepProb_pos hNt i).le
  have t1 : 0 ≤ 1 - sleepProb Nt i := sub_nonneg.2 (sleepProb_lt_one hNt i).le
  have σ0 : 0 ≤ σ := hσ ▸ mul_nonneg t1 hM
  have num0 : ∀ b, 0 ≤ Sys.num b := fun b => by unfold Sys.num; split <;> norm_num
  have F0 : ∀ η, 0 ≤ F η := fun η => hF ▸
    stab_nonneg hN (fun ζ _ => mul_nonneg (num0 _) (hg0 _)) η
  have H0 : ∀ η, 0 ≤ H η := fun η => hH ▸ stab_nonneg hNt (fun ζ _ => hg0 _) η
  have HM : ∀ η, H η ≤ M := fun η => by
    have := stab_mono (W := Finset.univ) hNt
      (f := fun ζ => g fun k : U => pattern ζ k.1) (g := fun _ => M) (fun ζ _ => hgM _) η
    rwa [stab_const hNt, ← hH] at this
  have Fh : HarmonicOn N Finset.univ F := hF ▸ harmonic_stab hN _
  have Hh : HarmonicOn Nt Finset.univ H := hH ▸ harmonic_stab hNt _
  have same : ∀ j, j ≠ i → ∀ (f : Conf V → ℝ) (η), topple N j f η = topple Nt j f η := by
    intro j hj f η
    unfold topple sleepProb
    rw [hP, hlam j hj]
  obtain ⟨D, hD⟩ : ∃ D : Conf V → ℝ, D = fun η => F η - s * H η + s * σ := ⟨_, rfl⟩
  have Dtop : ∀ (j : V) (η), topple N j D η
      = topple N j F η - s * topple N j H η + s * σ := by
    intro j η
    rw [hD, topple_add, topple_sub, topple_smul, topple_const]
  have DM : ∀ η, -M ≤ D η := by
    intro η
    have h1 : s * H η ≤ 1 * M := mul_le_mul s1.le (HM η) (H0 η) zero_le_one
    have h2 := mul_nonneg s0 σ0
    have h3 := F0 η
    simp only [hD]
    linarith
  have Dstab : D = stab N U D := by
    refine eq_stab_of_harmonic hN (fun η j hj ha => ?_) (fun _ _ => rfl)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [Dtop, Fh η j (Finset.mem_univ _) ha, same j hji H,
      Hh η j (Finset.mem_univ _) ha]
    exact (congrFun hD η).symm
  have key : ∀ (k : ℕ) (η : Conf V), 0 < actives (η i) → -M * reachX N i U k η ≤ D η := by
    intro k
    induction k with
    | zero =>
        intro η _
        rw [show reachX N i U 0 η = 1 from rfl, mul_one]
        exact DM η
    | succ k ih =>
        intro η hη
        set h : Conf V → ℝ := fun ζ =>
          if 0 < actives (ζ i) then topple N i (reachX N i U k) ζ else 0 with hh
        have e : reachX N i U (k + 1) η = stab N U h η := rfl
        have hsum : stab N U (fun ζ => D ζ + M * h ζ) η = D η + M * stab N U h η := by
          rw [stab_add hN, stab_smul hN, ← Dstab]
        have hpos : 0 ≤ stab N U (fun ζ => D ζ + M * h ζ) η := by
          rw [stab_congr_on (fun ζ => 0 < actives (ζ i))
            (fun ζ hζ j hj _ m => site_held hζ (Finset.ne_of_mem_erase hj) m)
            (g := fun ζ => if 0 < actives (ζ i) then D ζ + M * h ζ else 0)
            (fun ζ hζ _ => (ite_eq_left hζ).symm) hη]
          refine stab_nonneg hN (fun ζ hζ => ?_) η
          split
          case isFalse => exact le_rfl
          case isTrue ha =>
          simp only [hh, ite_eq_left ha]
          have Rtop := topple_nonneg' hN i (reach_nonneg (i := i) hN U k) ζ
          obtain ⟨c, hc⟩ : ∃ c, ζ i = some c := by
            cases hi : ζ i with
            | none => simp [hi, actives] at ha
            | some c => exact ⟨c, rfl⟩
          have hc0 : 0 < c := by simpa [hc, actives] using ha
          rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hc0.ne') with h1 | h2
          · -- one particle at `i`: the sleep instruction gives the inequality
            have hat : attempt ζ i = Function.update ζ i none := by
              unfold attempt; rw [hc, ← h1]; rfl
            have hst : StableOn Finset.univ (attempt ζ i) := by
              intro j _
              rw [hat]
              rcases eq_or_ne j i with rfl | hj
              · simp [actives]
              · rw [Function.update_of_ne hj]
                exact hζ j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
            have hpU : (fun k : U => pattern (attempt ζ i) k.1) = fun k : U => pattern ζ k.1 := by
              funext k
              have hk : k.1 ≠ i := Finset.ne_of_mem_erase k.2
              simp only [pattern, hat, Function.update_of_ne hk]
            have hpi : pattern (attempt ζ i) i = true := by
              simp [pattern, hat]
            set p := g fun k : U => pattern ζ k.1 with hp
            have Fa : F (attempt ζ i) = p := by
              rw [hF, stab_of_stable hst]
              simp only [hpi, Sys.num, ite_true, one_mul, hp]
              exact congrArg g hpU
            have Ha : H (attempt ζ i) = p := by
              rw [hH, stab_of_stable hst]
              exact (congrArg g hpU).trans hp.symm
            have Fge : s * p ≤ F ζ := by
              rw [← Fh ζ i (Finset.mem_univ _) ha, topple, ← hs, Fa]
              refine le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 s1.le) ?_)
              exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hN.nonneg i j) (F0 _))
                (mul_nonneg (sink_nonneg hN i) (F0 _))
            have Hle : H ζ ≤ p + σ := by
              rw [hσ, ← Hh ζ i (Finset.mem_univ _) ha, topple, Ha]
              have havg : ∑ j, Nt.P i j * H (jump ζ i j)
                  + (1 - ∑ j, Nt.P i j) * H (leave ζ i) ≤ M := by
                calc _ ≤ ∑ j, Nt.P i j * M + (1 - ∑ j, Nt.P i j) * M :=
                      add_le_add (Finset.sum_le_sum fun j _ =>
                          mul_le_mul_of_nonneg_left (HM _) (hNt.nonneg i j))
                        (mul_le_mul_of_nonneg_left (HM _) (sink_nonneg hNt i))
                  _ = M := by rw [← Finset.sum_mul]; ring
              have h3 : sleepProb Nt i * p ≤ p :=
                mul_le_of_le_one_left (hg0 _) (sleepProb_lt_one hNt i).le
              exact add_le_add h3 (mul_le_mul_of_nonneg_left havg t1)
            have h4 : s * H ζ ≤ s * (p + σ) := mul_le_mul_of_nonneg_left Hle s0
            have h5 := mul_nonneg hM Rtop
            simp only [hD]
            linarith
          · -- at least two particles at `i`: the sleep instruction does nothing
            have hat : attempt ζ i = ζ := by
              have : sleepTry (ζ i) = ζ i := by
                obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
                rw [hc]; rfl
              unfold attempt; rw [this, Function.update_eq_self]
            have hlv : 0 < actives (leave ζ i i) := by
              have : leave ζ i i = some (c - 1) := by
                unfold leave; rw [Function.update_self, hc]; rfl
              rw [this]
              change 0 < c - 1
              omega
            have hjp : ∀ j, 0 < actives (jump ζ i j i) := by
              intro j
              unfold jump
              rcases eq_or_ne i j with rfl | hj
              · rw [Function.update_self]
                cases leave ζ i i <;> simp [arrive, actives]
              · rwa [Function.update_of_ne hj]
            have Htop : topple N i H ζ = H ζ := by
              have h1 := Hh ζ i (Finset.mem_univ _) ha
              unfold topple at h1 ⊢
              rw [hat, hP] at h1
              rw [hat, ← hs]
              set J := ∑ j, N.P i j * H (jump ζ i j) + (1 - ∑ j, N.P i j) * H (leave ζ i) with hJ
              have h2 : (1 - sleepProb Nt i) * (J - H ζ) = 0 := by linear_combination h1
              have h3 : J = H ζ := by
                rcases mul_eq_zero.1 h2 with h4 | h4
                · exact absurd h4 (sub_pos.2 (sleepProb_lt_one hNt i)).ne'
                · exact sub_eq_zero.1 h4
              rw [h3]; ring
            have Deq : topple N i D ζ = D ζ := by
              rw [Dtop, Fh ζ i (Finset.mem_univ _) ha, Htop]
              exact (congrFun hD ζ).symm
            have hmono := topple_mono_of hN i (f := fun ξ => -M * reachX N i U k ξ) (g := D)
              (η := ζ) (ih _ (by rwa [hat])) (fun j => ih _ (hjp j)) (ih _ hlv)
            rw [topple_smul, Deq] at hmono
            linarith
        rw [e]
        rw [hsum] at hpos
        linarith
  have hD0 : 0 ≤ D η0 := by
    have ht := (tailAtSite V N hN i η0).const_mul (-M)
    rw [mul_zero] at ht
    exact le_of_tendsto' ht fun k => key k η0 h0
  simp only [hD] at hD0
  linarith

/-- The first inequality on the finite chain. -/
private lemma chain_first (hN : Admissible N) (g : (↥(Finset.univ.erase i) → Bool) → ℝ)
    (hg : Monotone g) (hg0 : ∀ y, 0 ≤ g y) :
    sleepProb N i * ∑ y, g y * ArwMonotonicity.law (N.restrict (Finset.univ.erase i))
        (fun _ => 1) y
      ≤ ∑ x : V → Bool,
          Sys.num (x i) * g (fun k => x k.1) * ArwMonotonicity.law N (fun _ => 1) x := by
  let U : Finset V := Finset.univ.erase i
  obtain ⟨M, hMdef⟩ : ∃ M, M = ∑ y, g y := ⟨_, rfl⟩
  have hM : 0 ≤ M := hMdef ▸ Finset.sum_nonneg fun y _ => hg0 y
  have hgM : ∀ y, g y ≤ M := fun y => hMdef ▸
    Finset.single_le_sum (f := g) (fun z _ => hg0 z) (Finset.mem_univ y)
  obtain ⟨η0, hη0⟩ : ∃ η0 : Conf V, η0 = fun _ => some 1 := ⟨_, rfl⟩
  have h0 : 0 < actives (η0 i) := by simp [hη0, actives]
  have hF : stab N Finset.univ (fun ζ => Sys.num (pattern ζ i) * g fun k : U => pattern ζ k.1) η0
      = ∑ x : V → Bool, Sys.num (x i) * g (fun k => x k.1)
          * ArwMonotonicity.law N (fun _ => 1) x :=
    hη0 ▸ stab_pattern hN (fun z => Sys.num (z i) * g fun k : U => z k.1) η0
  rw [← hF]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set t := M / ε + 1 with ht
  have t0 : 0 < t := by have := div_nonneg hM hε.le; linarith
  set Nt : Data V := ⟨N.P, Function.update N.lam i t⟩ with hNtdef
  have hNt : Admissible Nt := by
    refine ⟨hN.nonneg, hN.row_le_one, hN.zero_diag, hN.transient, fun j => ?_⟩
    change 0 < Function.update N.lam i t j
    rcases eq_or_ne j i with rfl | hj
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hj]; exact hN.lam_pos j
  have hlam : ∀ j, j ≠ i → Nt.lam j = N.lam j := fun j hj => Function.update_of_ne hj _ _
  have hres : Nt.restrict U = N.restrict U := by
    unfold Data.restrict
    congr 1
    funext u
    exact hlam u.1 (Finset.ne_of_mem_erase u.2)
  have hG : ∑ y, g y * ArwMonotonicity.law (N.restrict U) (fun _ => 1) y
      ≤ stab Nt Finset.univ (fun ζ => g fun k : U => pattern ζ k.1) η0 := by
    subst hη0
    have h1 := domainMonotonicity V Nt hNt (fun _ => 1) U g hg
    rw [hres] at h1
    refine h1.trans_eq ?_
    rw [stab_pattern hNt (fun z => g fun k : U => z k.1)]
    change _ = ∑ x : V → Bool, g (x ∘ Subtype.val) * ArwMonotonicity.law Nt (fun _ => 1) x
    rw [← Finset.sum_fiberwise Finset.univ (fun x : V → Bool => x ∘ (Subtype.val : U → V))
      (fun x => g (x ∘ Subtype.val) * ArwMonotonicity.law Nt (fun _ => 1) x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold marginal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
  have hcmp := sleep_compare hN hNt rfl hlam hM g hg0 hgM η0 h0
  have s0 : 0 ≤ sleepProb N i := (sleepProb_pos hN i).le
  have s1 : sleepProb N i ≤ 1 := (sleepProb_lt_one hN i).le
  have hσ : 1 - sleepProb Nt i = 1 / (1 + t) := by
    have : sleepProb Nt i = t / (1 + t) := by
      unfold sleepProb
      rw [show Nt.lam i = t from Function.update_self _ _ _]
    rw [this, eq_div_iff (by positivity)]
    field_simp
    ring
  have hσε : (1 - sleepProb Nt i) * M ≤ ε := by
    rw [hσ, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    have : ε * (1 + t) = M + 2 * ε := by rw [ht]; field_simp; ring
    linarith
  have h1 := mul_le_mul_of_nonneg_left hG s0
  have h2 : sleepProb N i * ((1 - sleepProb Nt i) * M) ≤ 1 * ε :=
    mul_le_mul s1 hσε (mul_nonneg (sub_nonneg.2 (sleepProb_lt_one hNt i).le) hM) zero_le_one
  rw [mul_sub] at hcmp
  linarith

end Chain

/-- M2: the first inequality, from the law of the bits at index zero. -/
theorem pM2_holds : pM2 := by
  intro _ _ hzero S i g hg hg0
  let N : Data S.V := ⟨S.net.P, fun k => S.s k / (1 - S.s k)⟩
  have hN : Admissible N := by
    refine ⟨Restr.P_nonneg S.net, net_row_le_one S.net, S.zeroDiag, S.transient, fun k => ?_⟩
    exact div_pos (S.s_pos k) (sub_pos.2 (S.s_lt k))
  have hlam : ∀ k, N.lam k / (1 + N.lam k) = S.s k := by
    intro k
    have h : 1 - S.s k ≠ 0 := (sub_pos.2 (S.s_lt k)).ne'
    have e : 1 + S.s k / (1 - S.s k) = (1 - S.s k)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [add_mul, div_mul_cancel₀ _ h]; ring
    change S.s k / (1 - S.s k) / (1 + S.s k / (1 - S.s k)) = S.s k
    rw [e, div_inv_eq_mul, div_mul_cancel₀ _ h]
  have hPU : (S.net.restrict (Finset.univ.erase i)).P
      = (N.restrict (Finset.univ.erase i)).P := by
    ext k j
    exact Restr.P_restrict S.net _ k j
  have hstat := integral_stat_eq_law (S.net.restrict (Finset.univ.erase i))
    (N.restrict (Finset.univ.erase i)) (restrictAdmissible S.V N hN _) hPU
    (fun k => S.s k.1) (fun k => hlam k.1) g
  have hbits : Measurable (bits0 : Env S.A → S.V → Bool) :=
    Measurable.of_eval fun k =>
      (measurable_pi_apply 0).comp ((measurable_pi_apply k).comp measurable_snd)
  have hR : ∫ ω, Sys.num (bits0 ω i) * g (fun k => bits0 ω k.1) ∂S.law
      = ∑ x : S.V → Bool, Sys.num (x i) * g (fun k => x k.1)
          * ArwMonotonicity.law N (fun _ => 1) x := by
    rw [← integral_stat_eq_law S.net N hN rfl S.s hlam (fun x => Sys.num (x i) * g fun k => x k.1),
      ← hzero S, integral_map hbits.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have hs : sleepProb N i = S.s i := hlam i
  rw [hstat, hR, ← hs]
  exact chain_first hN g hg hg0

end ArwLower
