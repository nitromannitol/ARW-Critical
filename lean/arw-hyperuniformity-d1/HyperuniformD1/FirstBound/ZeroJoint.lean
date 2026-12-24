import HyperuniformD1.FirstBound.Steps
import HyperuniformD1.Common.LeastExistence
import ArwStacks.LeastExists
import ArwStacks.LeastSolves
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import ArwStacks.AllMeasurable
import ArwStacks.SelectionProb
import ArwStacks.ShiftBijection
import ArwStacks.InverseEquation
import ArwStacks.FreshDirections
import HyperuniformD1.Common.Responses

/-!
Under `P^tree` at zero source, on the event that the terminal sleepers are `x`, the two responses
have the law of the exit counts of independent walks started at the sleepers.

The shift bijection turns the responses into the exit counts of ordinary walks in the shifted
stacks, started at the terminal sleepers. These counts read only letters of positive index, which
are independent of the bits under the conditioning on the image.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal Classical

namespace ArwHyper

/-- The source of one particle at every site of `x`. -/
private def P1_ZeroJoint_src {n : ℕ} (x : Fin n → Bool) : Fin n → ℤ :=
  fun i => if x i = true then 1 else 0

/-- Stacks with the given letters at positive indices and left arrows elsewhere. -/
private def P1_ZeroJoint_pos {n : ℕ} (f : Fin n → ℕ → Bool) : Dirs (fun _ : Fin n => Bool) :=
  fun i k => if 0 < k then f i (k - 1).toNat else false

/-- The exit counts to the left and to the right of the walks from `x`. -/
private noncomputable def P1_ZeroJoint_exit {n : ℕ} (hn : 0 < n) (_x : Fin n → Bool)
    (e : Dirs (fun _ : Fin n => Bool)) (q : Fin n → ℤ) : ℤ × ℤ :=
  (ArwStacks.count (e ⟨0, hn⟩) {false} (q ⟨0, hn⟩),
    ArwStacks.count (e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) {true} (q ⟨n - 1,
        Nat.sub_lt hn Nat.one_pos⟩))

/-- Putting a measurable integer into a family of measurable functions. -/
private lemma P1_ZeroJoint_comp {A : Type*} [MeasurableSpace A] (F : ℤ → A → ℤ) (L : A → ℤ)
    (hF : ∀ l, Measurable (F l)) (hL : Measurable L) : Measurable fun a => F (L a) a := by
  have h : Measurable fun p : ℤ × A => F p.1 p.2 := measurable_from_prod_countable_right hF
  exact h.comp (hL.prodMk measurable_id)

/-- If the arrows at index zero have no cycle, every solution of a nonnegative source is
nonnegative. -/
private lemma P1_ZeroJoint_nonneg {n : ℕ} (e : Dirs (fun _ : Fin n => Bool))
    (he : (lineZ n).Acyclic fun i => e i 0) (s q : Fin n → ℤ) (hs : ∀ i, 0 ≤ s i)
    (hq : (lineZ n).Super0 e s q) : 0 ≤ q := by
  by_contra hneg
  set C : Finset (Fin n) := Finset.univ.filter fun i => q i < 0 with hC
  have hCne : C.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, q i < 0 := by
      by_contra h
      exact hneg fun i => not_lt.1 fun hi => h ⟨i, hi⟩
    exact ⟨i, by simpa [hC] using hi⟩
  obtain ⟨i0, hi0, hleave⟩ := he C hCne
  set m : Fin n → ℤ := fun i => min (q i) 0 with hm
  set ind : Fin n → ℤ → Fin n → ℤ := fun i k j =>
    if (lineZ n).head i (e i k) = some j then 1 else 0 with hind
  have hcount : ∀ i j, ArwStacks.count (e i) {a | (lineZ n).head i a = some j} (m i)
      = - ∑ k ∈ Finset.Ioc (m i) 0, ind i k j := by
    intro i j
    have h0 : m i ≤ 0 := min_le_right _ _
    unfold ArwStacks.count
    rw [Finset.Ioc_eq_empty (not_lt.2 h0), Finset.sum_empty, zero_sub]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    simp only [hind, Set.mem_ofPred_eq]
    split_ifs <;> rfl
  have hw : ∀ j ∈ C, - m j ≤ ∑ i, ∑ k ∈ Finset.Ioc (m i) 0, ind i k j := by
    intro j hj
    have hj' : q j < 0 := by simpa [hC] using hj
    have h1 : (lineZ n).arr e m j ≤ (lineZ n).arr e q j :=
      Finset.sum_le_sum fun i _ => Least.count_mono _ _ (min_le_left _ _)
    have h2 : (lineZ n).arr e m j = - ∑ i, ∑ k ∈ Finset.Ioc (m i) 0, ind i k j := by
      unfold Net.arr
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hcount i j
    have h3 := hq j
    have h4 : m j = q j := min_eq_left hj'.le
    have h5 := hs j
    omega
  have hone : ∀ i k, ∑ j ∈ C, ind i k j ≤ 1 := by
    intro i k
    simp only [hind]
    rcases h : (lineZ n).head i (e i k) with _ | j0
    · simp
    · simp only [Option.some_inj, Finset.sum_ite_eq]
      split_ifs <;> omega
  have hzero : ∑ j ∈ C, ind i0 0 j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [hind]
    exact ite_eq_right (hleave j hj)
  have hmC : ∑ i, - m i = ∑ i ∈ C, - m i := by
    refine (Finset.sum_subset (Finset.subset_univ C) fun i _ hi => ?_).symm
    have : ¬ q i < 0 := by simpa [hC] using hi
    simp only [hm]
    omega
  have hcard : ∀ i, ∑ _k ∈ Finset.Ioc (m i) 0, (1 : ℤ) = - m i := by
    intro i
    have h0 : m i ≤ 0 := min_le_right _ _
    rw [Finset.sum_const, Int.card_Ioc, nsmul_one]
    omega
  have hlt : ∑ i, ∑ k ∈ Finset.Ioc (m i) 0, ∑ j ∈ C, ind i k j
      < ∑ i, ∑ _k ∈ Finset.Ioc (m i) 0, (1 : ℤ) := by
    refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun k _ => hone i k)
      ⟨i0, Finset.mem_univ _, ?_⟩
    have hi0' : q i0 < 0 := by simpa [hC] using hi0
    refine Finset.sum_lt_sum (fun k _ => hone i0 k) ⟨0, Finset.mem_Ioc.2 ⟨?_, le_rfl⟩, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) hi0'
    · rw [hzero]
      exact one_pos
  have hswap : ∑ j ∈ C, ∑ i, ∑ k ∈ Finset.Ioc (m i) 0, ind i k j
      = ∑ i, ∑ k ∈ Finset.Ioc (m i) 0, ∑ j ∈ C, ind i k j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hle := Finset.sum_le_sum hw
  rw [hswap] at hle
  simp only [hcard] at hlt
  rw [hmC] at hlt
  exact absurd hle (not_le.2 hlt)

/-- The exit counts of the least solution are read off the letters of positive index. -/
private lemma P1_ZeroJoint_read {n : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    (e : Dirs (fun _ : Fin n => Bool)) (q : Fin n → ℤ) (h0 : 0 ≤ q)
    (hq : IsLeast {q | (lineZ n).Super0 e (P1_ZeroJoint_src x) q} q) :
    P1_ZeroJoint_exit hn x (P1_ZeroJoint_pos fun i k => e i (k + 1))
        ((lineZ n).qsol (P1_ZeroJoint_pos fun i k => e i (k + 1)) (P1_ZeroJoint_src x))
      = P1_ZeroJoint_exit hn x e q := by
  set e' := P1_ZeroJoint_pos (n := n) fun i k => e i (k + 1) with he'
  have hpos : ∀ i (k : ℤ), 0 < k → e' i k = e i k := by
    intro i k hk
    simp only [he', P1_ZeroJoint_pos, ite_eq_left hk]
    exact congrArg _ (by omega)
  have hcount : ∀ i (S : Set Bool) (l : ℤ), 0 ≤ l → ArwStacks.count (e' i) S l = ArwStacks.count
      (e i) S l := by
    intro i S l hl
    unfold ArwStacks.count
    rw [Finset.Ioc_eq_empty (not_lt.2 hl), Finset.sum_empty, Finset.sum_empty]
    refine congrArg (· - 0) (Finset.sum_congr rfl fun k hk => ?_)
    rw [hpos i k (Finset.mem_Ioc.1 hk).1]
  have harr : ∀ j, (lineZ n).arr e' q j = (lineZ n).arr e q j := fun j =>
    Finset.sum_congr rfl fun i _ => hcount i _ _ (h0 i)
  have htree : (lineZ n).Acyclic fun i => e' i 0 := by
    intro C hC
    refine ⟨C.min' hC, C.min'_mem hC, fun j hj h => ?_⟩
    have h1 : e' (C.min' hC) 0 = false := by simp [he', P1_ZeroJoint_pos]
    change (lineZ n).head (C.min' hC) (e' (C.min' hC) 0) = some j at h
    rw [h1] at h
    have h2 := C.min'_le j hj
    simp only [lineZ, Bool.cond_false] at h
    split at h
    · cases h
    · rw [Option.some_inj] at h
      have h3 : (C.min' hC).1 - 1 = j.1 := congrArg Fin.val h
      have h4 : (C.min' hC).1 ≤ j.1 := h2
      omega
  have hs : ∀ i, 0 ≤ P1_ZeroJoint_src x i := fun i => by
    unfold P1_ZeroJoint_src
    split_ifs <;> omega
  have hq' : IsLeast {q | (lineZ n).Super0 e' (P1_ZeroJoint_src x) q} q := by
    refine ⟨fun j => ?_, fun q' hq' => hq.2 fun j => ?_⟩
    · rw [harr j]
      exact hq.1 j
    · have h0' := P1_ZeroJoint_nonneg e' htree _ q' hs hq'
      have : (lineZ n).arr e' q' j = (lineZ n).arr e q' j :=
        Finset.sum_congr rfl fun i _ => hcount i _ _ (h0' i)
      rw [← this]
      exact hq' j
  have hqsol : (lineZ n).qsol e' (P1_ZeroJoint_src x) = q := by
    have hex : ∃ z, IsLeast {q | (lineZ n).Super0 e' (P1_ZeroJoint_src x) q} z := ⟨q, hq'⟩
    unfold Net.qsol least
    rw [dite_eq_left hex]
    exact hex.choose_spec.unique hq'
  rw [hqsol]
  unfold P1_ZeroJoint_exit
  rw [hcount _ _ _ (h0 _), hcount _ _ _ (h0 _)]

set_option maxHeartbeats 1000000 in
-- one long computation: the transfer to the image law and the product over the sites
theorem P1_ZeroJoint_holds : P1_ZeroJoint := by
  intro _ _ _ _ hTree hPi hWalk lam hlam n hn x θ₁ θ₂
  have hn0 : 0 < n := hn
  set l0 : Fin n := ⟨0, hn0⟩ with hl0
  set l1 : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ with hl1
  set ν : Measure (Bits (Fin n)) := iidBits fun _ => lam / (1 + lam) with hν
  have hstat : Stationary ν := LeastAE.stationary_iidBits _
  have htr : (lineZ n).Transient := LeastAE.transient_lineZ n
  have hmeas : AllMeasurable (lineZ n) := AllMeasurable_holds (lineZ n)
  set μ := (lineZ n).law ν with hμ
  set μF := (lineZ n).lawF ν with hμF
  set μG := (lineZ n).lawG ν with hμG
  have hmap : (lawTree lam n).map (restr 0 n) = μF := hTree lam hlam n
  have hrestr : Measurable (restr 0 n) := measurable_restr 0 n
  -- the weight and the variables
  set g : ℤ × ℤ → ℝ := fun p => Real.exp (θ₁ * p.1 + θ₂ * p.2) with hg
  have hgm : Measurable g := measurable_of_countable _
  set H : (Fin n → ℕ → Bool) → ℤ × ℤ := fun f =>
    P1_ZeroJoint_exit hn0 x (P1_ZeroJoint_pos f)
      ((lineZ n).qsol (P1_ZeroJoint_pos f) (P1_ZeroJoint_src x)) with hH
  have hHm : Measurable H := by
    have hposm : Measurable fun f : Fin n → ℕ → Bool => P1_ZeroJoint_pos f := by
      refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
      unfold P1_ZeroJoint_pos
      split_ifs
      · exact (measurable_pi_apply (k - 1).toNat).comp (measurable_pi_apply i)
      · exact measurable_const
    have hq : Measurable fun f : Fin n → ℕ → Bool =>
        (lineZ n).qsol (P1_ZeroJoint_pos f) (P1_ZeroJoint_src x) :=
      (hmeas.2.2.2.2.1 (P1_ZeroJoint_src x)).comp hposm
    have hc : ∀ (i : Fin n) (S : Set Bool), Measurable fun f : Fin n → ℕ → Bool =>
        ArwStacks.count (P1_ZeroJoint_pos f i) S
          ((lineZ n).qsol (P1_ZeroJoint_pos f) (P1_ZeroJoint_src x) i) := by
      intro i S
      have h1 : ∀ l : ℤ, Measurable fun f : Fin n → ℕ → Bool =>
          ArwStacks.count (P1_ZeroJoint_pos f i) S l := fun l =>
        AllMeas.measurable_count (fun f => P1_ZeroJoint_pos f i)
          (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hposm)) S
          S.toFinite.measurableSet l
      exact P1_ZeroJoint_comp
        (fun l f => ArwStacks.count (P1_ZeroJoint_pos f i) S l)
        (fun f => (lineZ n).qsol (P1_ZeroJoint_pos f) (P1_ZeroJoint_src x) i)
        h1 ((measurable_pi_apply i).comp hq)
    exact (hc _ _).prodMk (hc _ _)
  set future : Env (fun _ : Fin n => Bool) → Fin n → ℕ → Bool :=
    fun ω i k => ω.1 i (k + 1) with hfut
  set past : Env (fun _ : Fin n => Bool) → (Fin n → ℕ → Bool) × Bits (Fin n) :=
    fun ω => (fun i k => ω.1 i (-(k : ℤ)), ω.2) with hpast
  have hfm : Measurable future := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
    (measurable_pi_apply ((k : ℤ) + 1)).comp ((measurable_pi_apply i).comp measurable_fst)
  set b0 : Env (fun _ : Fin n => Bool) → Fin n → Bool := fun ω i => ω.2 i 0 with hb0
  have hb0m : Measurable b0 := measurable_pi_iff.2 fun i =>
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)
  set B : Set (Env (fun _ : Fin n => Bool)) := b0 ⁻¹' {x} with hB
  have hBm : MeasurableSet B := hb0m (measurableSet_singleton x)
  set K : Env (fun _ : Fin n => Bool) → ℝ :=
    fun ω => B.indicator (fun _ => (1 : ℝ)) ω * g (H (future ω)) with hK
  have hKm : Measurable K :=
    (measurable_const.indicator hBm).mul (hgm.comp (hHm.comp hfm))
  -- the map of the bijection
  have hPhim : Measurable ((lineZ n).Phi 0) :=
    (Bij.measure_inter_preimage_Phi (net := lineZ n) (ν := ν) CountCocycle_holds
      (ShiftsPreserve_holds (lineZ n) ν) hmeas hstat htr 0).1
  have hbij : μF.map ((lineZ n).Phi 0) = μG :=
    ShiftBijection_holds CountCocycle_holds (ShiftsPreserve_holds (lineZ n) ν) hmeas hstat htr 0
  have hbit : ∀ ω, b0 ((lineZ n).Phi 0 ω) = (lineZ n).eta ω 0 := by
    intro ω
    funext i
    change ω.2 i ((lineZ n).zsol ω 0 i + 0) = ω.2 i ((lineZ n).zsol ω 0 i)
    rw [add_zero]
  have hetam : Measurable fun ω => (lineZ n).eta ω 0 := by
    have : (fun ω => (lineZ n).eta ω 0) = fun ω => b0 ((lineZ n).Phi 0 ω) :=
      funext fun ω => (hbit ω).symm
    rw [this]
    exact hb0m.comp hPhim
  -- what holds almost surely under the tree conditioning
  have hFae : ∀ᵐ ω ∂μF, ω ∈ (lineZ n).Fev := by
    have hF : MeasurableSet (lineZ n).Fev := hmeas.1
    exact ae_cond_mem hF
  have hex : ∀ᵐ ω ∂μF, (∃ z, IsLeast {z | (lineZ n).Super ω 0 z} z) ∧
      (∃ q, IsLeast {q | (lineZ n).Super0 ω.1 (P1_ZeroJoint_src x) q} q) := by
    have h := LeastExists_holds (lineZ n) ν hstat htr
    refine cond_absolutelyContinuous.ae_le (h.mono fun ω hω => ?_)
    exact ⟨(hω 0).1, (hω (P1_ZeroJoint_src x)).2.1⟩
  have hinv : ∀ᵐ ω ∂μF, IsLeast {q | (lineZ n).Super0 ((lineZ n).Phi 0 ω).1
      (bit ω.2 ((lineZ n).zsol ω 0) - 0) q} (-((lineZ n).ysol ω 0)) :=
    (InverseEquation_holds (lineZ n) ν hstat htr).mono fun ω h => h 0
  -- the responses
  set F0 : Env (fun _ : Fin n => Bool) → ℤ × ℤ := fun ω =>
    (-(ArwStacks.count (ω.1 l0) {false} ((lineZ n).ysol ω 0 l0)),
      -(ArwStacks.count (ω.1 l1) {true} ((lineZ n).ysol ω 0 l1))) with hF0
  set K0 : Env (fun _ : Fin n => Bool) → ℝ := fun ω =>
    {ω | (lineZ n).eta ω 0 = x}.indicator (fun _ => (1 : ℝ)) ω * g (F0 ω) with hK0
  have hKae : ∀ᵐ ω ∂μF, K0 ω = K ((lineZ n).Phi 0 ω) := by
    filter_upwards [hex, hinv] with ω h1 h2
    by_cases hx : (lineZ n).eta ω 0 = x
    swap
    · have h3 : (lineZ n).Phi 0 ω ∉ B := fun h => hx ((hbit ω).symm.trans h)
      have h4 : ω ∉ {ω | (lineZ n).eta ω 0 = x} := hx
      simp only [hK0, hK, Set.indicator_of_notMem h3, Set.indicator_of_notMem h4, zero_mul]
    have h3 : (lineZ n).Phi 0 ω ∈ B := (hbit ω).trans hx
    have h4 : ω ∈ {ω | (lineZ n).eta ω 0 = x} := hx
    simp only [hK0, hK, Set.indicator_of_mem h3, Set.indicator_of_mem h4, one_mul]
    set z := (lineZ n).zsol ω 0 with hzdef
    set y := (lineZ n).ysol ω 0 with hydef
    have hz : IsLeast {z | (lineZ n).Super ω 0 z} z := by
      rw [hzdef]
      unfold Net.zsol least
      rw [dite_eq_left h1.1]
      exact h1.1.choose_spec
    have h0 : (lineZ n).Super ω 0 0 := by
      intro j
      rw [Pi.zero_apply, zero_add]
      refine Finset.sum_nonpos fun i _ => ?_
      refine (Least.count_mono _ _ ?_).trans_eq (Compare.count_zero _ _)
      unfold dep bit
      simp only [Pi.sub_apply, Pi.zero_apply]
      split_ifs <;> omega
    have hy0 : 0 ≤ -y := by
      intro i
      have h5 : z i ≤ 0 := hz.2 h0 i
      have h6 : y i = z i - bit ω.2 z i := rfl
      have h7 : 0 ≤ bit ω.2 z i := by
        unfold bit
        split_ifs <;> omega
      change (0 : ℤ) ≤ -(y i)
      omega
    have hsrc : bit ω.2 z - 0 = P1_ZeroJoint_src x := by
      rw [sub_zero]
      funext i
      have h5 : ω.2 i (z i) = x i := congrFun hx i
      unfold bit P1_ZeroJoint_src
      rw [h5]
    rw [hsrc] at h2
    have h5 := P1_ZeroJoint_read hn0 x ((lineZ n).Phi 0 ω).1 (-y) hy0 h2
    have h6 : H (future ((lineZ n).Phi 0 ω)) = P1_ZeroJoint_exit hn0 x ((lineZ n).Phi 0 ω).1 (-y) :=
      h5
    have h7 : ∀ (i : Fin n) (S : Set Bool),
        ArwStacks.count (((lineZ n).Phi 0 ω).1 i) S ((-y) i) = -(ArwStacks.count (ω.1 i) S (y i)) :=
            by
      intro i S
      have h := CountCocycle_holds (ω.1 i) S (y i) (-(y i))
      rw [add_neg_cancel, Compare.count_zero] at h
      change ArwStacks.count (fun k => ω.1 i (y i + k)) S (-(y i)) = _
      omega
    rw [h6]
    unfold P1_ZeroJoint_exit
    rw [h7, h7]
  have hsecond : ∀ᵐ ω ∂μF, g (H (future ω))
      = g (P1_ZeroJoint_exit hn0 x ω.1 ((lineZ n).qsol ω.1 (P1_ZeroJoint_src x))) := by
    filter_upwards [hFae, hex] with ω hω h
    obtain ⟨q, hq⟩ := h.2
    have hqsol : (lineZ n).qsol ω.1 (P1_ZeroJoint_src x) = q := by
      have hex' : ∃ z, IsLeast {q | (lineZ n).Super0 ω.1 (P1_ZeroJoint_src x) q} z := ⟨q, hq⟩
      unfold Net.qsol least
      rw [dite_eq_left hex']
      exact hex'.choose_spec.unique hq
    have hq0 : 0 ≤ q := P1_ZeroJoint_nonneg ω.1 hω _ q (fun i => by
      unfold P1_ZeroJoint_src
      split_ifs <;> omega) hq.1
    rw [hqsol]
    exact congrArg g (P1_ZeroJoint_read hn0 x ω.1 q hq0 hq)
  -- freshness of the letters of positive index
  have hfresh := FreshDirections_holds (lineZ n) ν SelectionProb_holds hmeas
    hstat htr
  have hF := hfresh (lineZ n).Fev (by simp)
  have hG := hfresh (lineZ n).Gev (by simp)
  have hfutF : μF.map future = μ.map future := hF.2
  have hfutG : μG.map future = μ.map future := hG.2
  have hind : IndepFun future past μG := hG.1
  set W : ℝ := ∫ f, g (H f) ∂(μ.map future) with hW
  have hWm : AEStronglyMeasurable (fun f => g (H f)) (μ.map future) :=
    (hgm.comp hHm).aestronglyMeasurable
  have hWF : ∫ ω, g (H (future ω)) ∂μF = W := by
    rw [hW, ← hfutF, integral_map hfm.aemeasurable]
    rw [hfutF]
    exact hWm
  have hWG : ∫ ω, g (H (future ω)) ∂μG = W := by
    rw [hW, ← hfutG, integral_map hfm.aemeasurable]
    rw [hfutG]
    exact hWm
  -- the probability of the terminal state
  have hterm : ∀ A : Set (Fin n → Bool),
      (lawTree lam n).real {ω | termBits ω n ∈ A} = μF.real {ω | (lineZ n).eta ω 0 ∈ A} := by
    intro A
    have h := map_measureReal_apply (μ := lawTree lam n) hrestr
      (s := {ω | (lineZ n).eta ω 0 ∈ A}) (hetam (Set.toFinite A).measurableSet)
    rw [hmap] at h
    exact h.symm
  have hGx : μG.real B = piFin lam n {x} := by
    rw [← hbij, map_measureReal_apply hPhim hBm, ← hPi lam hlam n {x}, hterm {x}]
    refine congrArg _ ?_
    ext ω
    simp only [hB, Set.mem_preimage, Set.mem_singleton_iff, hbit, Set.mem_ofPred_eq]
  -- the integral under the image
  have hKG : ∫ ω, K ω ∂μG = piFin lam n {x} * W := by
    set G1 : (Fin n → ℕ → Bool) × Bits (Fin n) → ℝ :=
      fun p => {p : (Fin n → ℕ → Bool) × Bits (Fin n) | (fun i => p.2 i 0) = x}.indicator
        (fun _ => (1 : ℝ)) p with hG1
    have hG1m : Measurable G1 := by
      refine measurable_const.indicator ?_
      have : Measurable fun p : (Fin n → ℕ → Bool) × Bits (Fin n) => fun i => p.2 i 0 :=
        measurable_pi_iff.2 fun i =>
          (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)
      exact this (measurableSet_singleton x)
    have hpm : Measurable past := by
      refine Measurable.prodMk ?_ measurable_snd
      exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
        (measurable_pi_apply (-(k : ℤ))).comp ((measurable_pi_apply i).comp measurable_fst)
    have hsplit : ∀ ω, K ω = G1 (past ω) * g (H (future ω)) := fun ω => rfl
    have hi := (hind.comp (φ := fun f => g (H f)) (ψ := G1) (hgm.comp hHm) hG1m)
    have h := hi.integral_fun_mul_eq_mul_integral
      (hgm.comp (hHm.comp hfm)).aestronglyMeasurable
      (hG1m.comp hpm).aestronglyMeasurable
    have h1 : ∫ ω, G1 (past ω) ∂μG = μG.real B := by
      have : (fun ω => G1 (past ω)) = B.indicator 1 := rfl
      rw [this, integral_indicator_one hBm]
    calc ∫ ω, K ω ∂μG = ∫ ω, g (H (future ω)) * G1 (past ω) ∂μG :=
          integral_congr_ae (ae_of_all _ fun ω => by rw [hsplit, mul_comm])
      _ = (∫ ω, g (H (future ω)) ∂μG) * ∫ ω, G1 (past ω) ∂μG := h
      _ = piFin lam n {x} * W := by rw [hWG, h1, hGx, mul_comm]
  -- the walks
  set v : ℤ → ℤ := fun y => if h : 1 ≤ y ∧ y ≤ (n : ℤ) then
    P1_ZeroJoint_src x ⟨(y - 1).toNat, by omega⟩ else 0 with hv
  have hv0 : ∀ y, 0 ≤ v y := by
    intro y
    simp only [hv, P1_ZeroJoint_src]
    split_ifs <;> omega
  have hvi : ∀ i : Fin n, v (1 + i.1) = P1_ZeroJoint_src x i := by
    intro i
    have hi := i.2
    have h : (1 : ℤ) ≤ 1 + (i.1 : ℤ) ∧ 1 + (i.1 : ℤ) ≤ n := by omega
    simp only [hv, dite_eq_left h]
    exact congrArg _ (Fin.ext (by change (1 + (i.1 : ℤ) - 1).toNat = i.1; omega))
  have hwalk : ∫ ω, g (H (future ω)) ∂μF
      = ∫ ω, Real.exp (θ₁ * (exitsW n v ω).1 + θ₂ * (exitsW n v ω).2) ∂lawTree lam n := by
    rw [integral_congr_ae hsecond]
    have hm : AEStronglyMeasurable (fun ω : Env (fun _ : Fin n => Bool) =>
        g (P1_ZeroJoint_exit hn0 x ω.1 ((lineZ n).qsol ω.1 (P1_ZeroJoint_src x))))
        ((lawTree lam n).map (restr 0 n)) := by
      rw [hmap]
      exact (hgm.comp (hHm.comp hfm)).aestronglyMeasurable.congr hsecond
    rw [← hmap, integral_map hrestr.aemeasurable hm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have hq : walkQ n v ω = (lineZ n).qsol (restr 0 n ω).1 (P1_ZeroJoint_src x) := by
      unfold walkQ
      exact congrArg _ (funext hvi)
    have h1 : walkAt n v ω 1 = walkQ n v ω l0 := by
      unfold walkAt
      rw [dite_eq_left (show (1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ n by omega)]
      exact congrArg _ (Fin.ext (by change ((1 : ℤ) - 1).toNat = 0; omega))
    have h2 : walkAt n v ω n = walkQ n v ω l1 := by
      unfold walkAt
      rw [dite_eq_left (show (1 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ n by omega)]
      exact congrArg _ (Fin.ext (by change ((n : ℤ) - 1).toNat = n - 1; omega))
    have h3 : (restr 0 n ω).1 l0 = ω.1 1 := by
      funext k
      change ω.1 (0 + 1 + ((0 : ℕ) : ℤ)) k = _
      rw [Nat.cast_zero, add_zero, zero_add]
    have h4 : (restr 0 n ω).1 l1 = ω.1 n := by
      funext k
      change ω.1 (0 + 1 + ((n - 1 : ℕ) : ℤ)) k = _
      rw [show (0 : ℤ) + 1 + ((n - 1 : ℕ) : ℤ) = n by omega]
    have h5 : exitsW n v ω = P1_ZeroJoint_exit hn0 x (restr 0 n ω).1
        ((lineZ n).qsol (restr 0 n ω).1 (P1_ZeroJoint_src x)) := by
      unfold exitsW P1_ZeroJoint_exit
      rw [h1, h2, hq, h3, h4]
    simp only [hg, h5]
  -- assembly
  have hresp : ∀ ω, respS 0 ω 0 n 0 0
      = (((F0 (restr 0 n ω)).1 : ℝ), ((F0 (restr 0 n ω)).2 : ℝ)) := by
    intro ω
    have ht : srcAt 0 0 n 0 0 = 0 := by
      funext i
      simp [srcAt]
    have hys : ysolS 0 ω 0 n 0 0 = (lineZ n).ysol (restr 0 n ω) 0 := by
      unfold ysolS
      rw [ht]
    have h3 : (restr 0 n ω).1 l0 = ω.1 (0 + 1) := by
      funext k
      change ω.1 (0 + 1 + ((0 : ℕ) : ℤ)) k = _
      rw [Nat.cast_zero, add_zero]
    have h4 : (restr 0 n ω).1 l1 = ω.1 (0 + n) := by
      funext k
      change ω.1 (0 + 1 + ((n - 1 : ℕ) : ℤ)) k = _
      rw [show (0 : ℤ) + 1 + ((n - 1 : ℕ) : ℤ) = 0 + n by omega]
    have hout : outS 0 ω 0 n 0 0
        = (ArwStacks.count ((restr 0 n ω).1 l0) {false} ((lineZ n).ysol (restr 0 n ω) 0 l0),
          ArwStacks.count ((restr 0 n ω).1 l1) {true} ((lineZ n).ysol (restr 0 n ω) 0 l1)) := by
      unfold outS
      rw [dite_eq_left hn0, hys, h3, h4]
    unfold respS
    rw [hout]
    simp only [hF0, zero_sub]
  have hset : {ω : LineEnv | termBits ω n = x}
      = restr 0 n ⁻¹' {ω | (lineZ n).eta ω 0 = x} := rfl
  have hEm : MeasurableSet {ω : Env (fun _ : Fin n => Bool) | (lineZ n).eta ω 0 = x} :=
    hetam (measurableSet_singleton x)
  have hsm : MeasurableSet {ω : LineEnv | termBits ω n = x} := by
    rw [hset]
    exact hrestr hEm
  have hK0m : AEStronglyMeasurable K0 ((lawTree lam n).map (restr 0 n)) := by
    rw [hmap]
    refine ((hKm.comp hPhim).aestronglyMeasurable).congr ?_
    exact hKae.mono fun ω h => h.symm
  have hfirst : ∫ ω in {ω | termBits ω n = x},
        Real.exp (θ₁ * (respS 0 ω 0 n 0 0).1 + θ₂ * (respS 0 ω 0 n 0 0).2) ∂lawTree lam n
      = ∫ ω, K0 ω ∂μF := by
    rw [← hmap, integral_map hrestr.aemeasurable hK0m, ← integral_indicator hsm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : termBits ω n = x
    · have h1 : ω ∈ {ω : LineEnv | termBits ω n = x} := h
      have h2 : restr 0 n ω ∈ {ω | (lineZ n).eta ω 0 = x} := h
      simp only [hK0, Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_mul, hresp, hg]
    · have h1 : ω ∉ {ω : LineEnv | termBits ω n = x} := h
      have h2 : restr 0 n ω ∉ {ω | (lineZ n).eta ω 0 = x} := h
      simp only [hK0, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, zero_mul]
  have hW' : W = ∏ i ∈ Finset.Icc 1 n,
      ((1 - (i : ℝ) / (n + 1)) * Real.exp θ₁ + (i : ℝ) / (n + 1) * Real.exp θ₂) ^ (v i).toNat := by
    rw [← hWF, hwalk]
    exact hWalk lam hlam n hn v hv0 θ₁ θ₂
  have hprod : (∏ i ∈ Finset.Icc 1 n,
        ((1 - (i : ℝ) / (n + 1)) * Real.exp θ₁ + (i : ℝ) / (n + 1) * Real.exp θ₂) ^ (v i).toNat)
      = ∏ i : Fin n, if x i = true then
          (1 - ((i.1 : ℝ) + 1) / (n + 1)) * Real.exp θ₁ + ((i.1 : ℝ) + 1) / (n + 1) * Real.exp θ₂
        else 1 := by
    have hIcc : Finset.Icc 1 n = (Finset.range n).image fun k => k + 1 := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩
        omega
    rw [hIcc, Finset.prod_image (fun a _ b _ h => Nat.succ_injective h), Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h : v ((i.1 + 1 : ℕ) : ℤ) = P1_ZeroJoint_src x i := by
      rw [show ((i.1 + 1 : ℕ) : ℤ) = 1 + (i.1 : ℤ) by push_cast; ring]
      exact hvi i
    rw [h]
    unfold P1_ZeroJoint_src
    split_ifs
    · rw [show (1 : ℤ).toNat = 1 from rfl, pow_one]
      push_cast
      ring
    · rw [show (0 : ℤ).toNat = 0 from rfl, pow_zero]
  calc _ = ∫ ω, K0 ω ∂μF := hfirst
    _ = ∫ ω, K ((lineZ n).Phi 0 ω) ∂μF := integral_congr_ae hKae
    _ = ∫ ω, K ω ∂μG := by
        rw [← hbij, integral_map hPhim.aemeasurable hKm.aestronglyMeasurable]
    _ = piFin lam n {x} * W := hKG
    _ = _ := by rw [hW', hprod]

end ArwHyper
