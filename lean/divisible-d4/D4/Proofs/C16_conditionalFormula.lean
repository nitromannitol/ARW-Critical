-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
C16: the density of the gap at time `n - L` and the conditional expectation of the
replaced charge (l.1036-1044).

The path from time `k` to time `n - L` (`W`), the last `L` units of variance (`Λ`)
and the path up to time `k` (`Y`) are independent.  Each is sampled at countably
many times, and the expectation over `W` and `Λ` is computed with `Y` fixed.
-/
import D4.Pieces.Charge
import D4.Proofs.Shared.Payoff

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The payoff vector of a path sampled at the times `pathLaw_time L n`. -/
private noncomputable def C16_vec (a L u z : ℝ) (lam : ℕ × Z4 → ℝ) : Z4 → ℝ :=
  fun y => open scoped Classical in
    if ∀ n, u + lam (n, y) - a * pathLaw_time L n ≤ z then
      max (u + lam (0, y) - a * L) 0 else 0

private theorem C16_vec_eq_Rpay {Ω : Type} {Ψ : ℝ → Z4 → Ω → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (a u z : ℝ) (ω : Ω) (hc : ∀ y, Continuous fun s => Ψ s y ω) :
    Rpay a L u z Ψ ω = C16_vec a L u z (fun p => Ψ (pathLaw_time L p.1) p.2 ω) := by
  funext y
  have hcont : Continuous fun s => u + Ψ s y ω - a * s :=
    (continuous_const.add (hc y)).sub (continuous_const.mul continuous_id)
  have h := pathLaw_forall_iff hL hcont z
  unfold Rpay C16_vec
  dsimp only
  by_cases hA : ∀ s ∈ Set.Icc 0 L, u + Ψ s y ω - a * s ≤ z
  · rw [ite_eq_left hA, ite_eq_left (h.2 hA)]
    rfl
  · rw [ite_eq_right hA, ite_eq_right fun h' => hA (h.1 h')]

private theorem C16_vec_measurable (a L z : ℝ) :
    Measurable fun p : ℝ × (ℕ × Z4 → ℝ) => C16_vec a L p.1 z p.2 := by
  refine Measurable.of_eval fun y => ?_
  have he : ∀ n : ℕ, Measurable fun p : ℝ × (ℕ × Z4 → ℝ) => p.2 (n, y) := fun n =>
    (measurable_pi_apply (n, y)).comp measurable_snd
  unfold C16_vec
  refine Measurable.ite ?_ (((measurable_fst.add (he 0)).sub_const _).max measurable_const)
    measurable_const
  have : {p : ℝ × (ℕ × Z4 → ℝ) | ∀ n, p.1 + p.2 (n, y) - a * pathLaw_time L n ≤ z} =
      ⋂ n, {p : ℝ × (ℕ × Z4 → ℝ) | p.1 + p.2 (n, y) - a * pathLaw_time L n ≤ z} := by
    ext p
    simp
  rw [this]
  exact MeasurableSet.iInter fun n =>
    measurableSet_le ((measurable_fst.add (he n)).sub_const _) measurable_const

theorem C16_conditionalFormula_holds (h1 : P03_killed) (h2 : C14_lastUnits)
    (h3 : S08_variance) (h4 : C02_bounds) : C16_conditionalFormula := by
  intro χ hχ N L k hN hL hk hkv M _ b d Ω _ P _ h Fl H Ω' _ P' _ Ψ Fl' H' x n a v z α
  have hv : 0 < v := by
    have : k < n - L := hkv
    change 0 < n - L - k
    linarith
  have hkv' : k + v = n - L := by
    change k + (n - L - k) = n - L
    ring
  have hn : 0 < n := by linarith
  have hLn : L ≤ n := by linarith
  have ha : a * n = mlat n := by
    change mlat n / n * n = mlat n
    field_simp
  have ha0 : 0 < a := by
    have hlog := Real.log_le_self hn.le
    have : 0 < mlat n := by
      unfold mlat
      linarith
    exact div_pos this hn
  set Q : Finset Z4 := cubeOf M x with hQ
  obtain ⟨hid, hΛind⟩ := h2 χ hχ N L hN hL hLn Ω P h Fl H Ω' P' Ψ Fl' H'
  -- the three sampled paths
  set eL : ℕ → ℝ := pathLaw_time L with heL
  set ev : ℕ → ℝ := pathLaw_time v with hev
  set ek : ℕ → ℝ := pathLaw_time k with hek
  have heLm : ∀ m, eL m ∈ Set.Icc 0 L := pathLaw_time_mem hL.le
  have hevm : ∀ m, ev m ∈ Set.Icc 0 v := pathLaw_time_mem hv.le
  have hekm : ∀ m, ek m ∈ Set.Icc 0 k := pathLaw_time_mem hk
  set Y : Ω → (Set.Icc (0 : ℝ) k × Z4 → ℝ) := fun ω p => h p.1 p.2 ω with hY
  set W : Ω → ℕ → ℝ := fun ω m => h (k + ev m) x ω - h k x ω with hW
  set Λ : Ω → ℕ × Z4 → ℝ := fun ω p =>
    h (n - L + eL p.1) p.2 ω - h (n - L) p.2 ω with hΛ
  have hYm : Measurable Y := Measurable.of_eval fun p => H.measurable_h _ _
  have hWm : Measurable W := Measurable.of_eval fun m =>
    (H.measurable_h _ _).sub (H.measurable_h _ _)
  have hΛm : Measurable Λ := Measurable.of_eval fun p =>
    (H.measurable_h _ _).sub (H.measurable_h _ _)
  -- the variables of `ω` in terms of the paths
  set yk : Set.Icc (0 : ℝ) k := ⟨k, hk, le_rfl⟩ with hyk
  set αf : (Set.Icc (0 : ℝ) k × Z4 → ℝ) → ℝ := fun y => b + a * k - y (yk, x) with hαf
  have hαm : Measurable αf := measurable_const.sub (measurable_pi_apply _)
  have hαY : ∀ ω, αf (Y ω) = α ω := fun ω => rfl
  set A0 : Set (Set.Icc (0 : ℝ) k × Z4 → ℝ) :=
    {y | ∀ m, y (⟨ek m, hekm m⟩, x) - a * ek m ≤ b} with hA0
  have hA0m : MeasurableSet A0 := by
    have : A0 = ⋂ m, {y : Set.Icc (0 : ℝ) k × Z4 → ℝ |
        y (⟨ek m, hekm m⟩, x) - a * ek m ≤ b} := by
      ext y
      simp [hA0]
    rw [this]
    exact MeasurableSet.iInter fun m =>
      measurableSet_le ((measurable_pi_apply _).sub_const _) measurable_const
  have hcont : ∀ (y : Z4) (ω : Ω) (c : ℝ), Continuous fun s => h s y ω - c - a * s :=
    fun y ω c => ((H.continuous y ω).sub continuous_const).sub
      (continuous_const.mul continuous_id)
  have hA0iff : ∀ ω, Y ω ∈ A0 ↔ ∀ s ∈ Set.Icc 0 k, h s x ω - a * s ≤ b := by
    intro ω
    exact pathLaw_forall_iff hk (f := fun s => h s x ω - a * s)
      ((H.continuous x ω).sub (continuous_const.mul continuous_id)) b
  -- the functional of the three paths
  set Sc : ℝ → Set (ℕ → ℝ) := fun c => {w | ∀ m, w m - a * ev m ≤ c} with hSc
  set cf : ℝ → (ℕ × Z4 → ℝ) → ℝ := fun r lam =>
    charge Q (C16_vec a L (z - r) z lam) x with hcf
  have hcfm : Measurable fun p : ℝ × (ℕ × Z4 → ℝ) => cf p.1 p.2 :=
    pathPay_charge_measurable h4 Q x ((C16_vec_measurable a L z).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  clear_value cf
  set G : ℝ → (ℕ → ℝ) × (ℕ × Z4 → ℝ) → ℝ := fun c p =>
    open scoped Classical in
    if p.1 ∈ Sc c then cf (c + a * v - p.1 0) p.2 else 0 with hG
  have hGm : Measurable fun q : ℝ × ((ℕ → ℝ) × (ℕ × Z4 → ℝ)) => G q.1 q.2 := by
    have hw : ∀ m : ℕ, Measurable fun q : ℝ × ((ℕ → ℝ) × (ℕ × Z4 → ℝ)) => q.2.1 m :=
      fun m => (measurable_pi_apply m).comp (measurable_fst.comp measurable_snd)
    refine Measurable.ite ?_ (hcfm.comp (((measurable_fst.add_const _).sub (hw 0)).prodMk
      (measurable_snd.comp measurable_snd))) measurable_const
    have : {q : ℝ × ((ℕ → ℝ) × (ℕ × Z4 → ℝ)) | q.2.1 ∈ Sc q.1} =
        ⋂ m, {q : ℝ × ((ℕ → ℝ) × (ℕ × Z4 → ℝ)) | q.2.1 m - a * ev m ≤ q.1} := by
      ext q
      simp [hSc]
    rw [this]
    exact MeasurableSet.iInter fun m => measurableSet_le ((hw m).sub_const _) measurable_fst
  set Φ : Ω → ℝ := fun ω => charge Q (payoff n b d (colPath n L h x) ω) x with hΦ
  -- `Φ` as a function of the paths
  have hΦeq : ∀ ω, Φ ω = open scoped Classical in
      if Y ω ∈ A0 then G (αf (Y ω)) (W ω, Λ ω) else 0 := by
    intro ω
    set A : Prop := ∀ s ∈ Set.Icc 0 (n - L), h s x ω - a * s ≤ b with hA
    set r : ℝ := αf (Y ω) + a * v - W ω 0 with hr
    have hr' : r = b + a * (n - L) - h (n - L) x ω := by
      have e0 : ev 0 = v := rfl
      have eY : Y ω (yk, x) = h k x ω := rfl
      simp only [hr, hαf, hW, e0, eY]
      rw [← hkv']
      ring
    have hΛt : ∀ y : Z4, (∀ m, z - r + Λ ω (m, y) - a * eL m ≤ z) ↔
        ∀ t ∈ Set.Icc 0 L, h (n - L + t) y ω - h (n - L) y ω - a * t ≤ r := by
      intro y
      have hc : Continuous fun t => h (n - L + t) y ω - h (n - L) y ω - a * t :=
        (((H.continuous y ω).comp (continuous_const.add continuous_id)).sub
          continuous_const).sub (continuous_const.mul continuous_id)
      rw [← pathLaw_forall_iff hL.le hc r]
      refine forall_congr' fun m => ?_
      simp only [hΛ]
      constructor <;> intro hh <;> linarith
    have hpay : payoff n b d (colPath n L h x) ω = fun y =>
        open scoped Classical in if A then C16_vec a L (z - r) z (Λ ω) y else 0 := by
      funext y
      have hbelow : Below n b (colPath n L h x) ω y ↔
          A ∧ ∀ t ∈ Set.Icc 0 L, h (n - L + t) y ω - h (n - L) y ω - a * t ≤ r := by
        have early : ∀ s ≤ n - L, colPath n L h x s y ω = h s x ω := by
          intro s hs
          simp only [colPath, min_eq_left hs]
          ring
        have late : ∀ s, n - L ≤ s →
            colPath n L h x s y ω = h (n - L) x ω + h s y ω - h (n - L) y ω := by
          intro s hs
          simp only [colPath, min_eq_right hs]
        constructor
        · intro hB
          refine ⟨fun s hs => ?_, fun t ht => ?_⟩
          · have := hB s ⟨hs.1, hs.2.trans (by linarith)⟩
            rwa [early s hs.2] at this
          · have := hB (n - L + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
            rw [late _ (by linarith [ht.1])] at this
            change _ - a * (n - L + t) ≤ b at this
            rw [hr']
            linarith
        · rintro ⟨hE, hF⟩ s hs
          change _ - a * s ≤ b
          rcases le_total s (n - L) with hsl | hsl
          · rw [early s hsl]
            exact hE s ⟨hs.1, hsl⟩
          · have := hF (s - (n - L)) ⟨by linarith, by linarith [hs.2]⟩
            rw [show n - L + (s - (n - L)) = s by ring, hr'] at this
            rw [late s hsl]
            linarith
      have hval : max (colPath n L h x n y ω - mlat n + d) 0 =
          max (z - r + Λ ω (0, y) - a * L) 0 := by
        have e0 : eL 0 = L := rfl
        have : colPath n L h x n y ω = h (n - L) x ω + h n y ω - h (n - L) y ω := by
          simp only [colPath, min_eq_right (show n - L ≤ n by linarith)]
        rw [this, ← ha, hr']
        simp only [hΛ, e0, show n - L + L = n by ring]
        congr 1
        change _ = b + d - _ + _ - _
        ring
      unfold payoff C16_vec
      by_cases hAω : A
      · rw [ite_eq_left hAω]
        by_cases hF : ∀ t ∈ Set.Icc 0 L, h (n - L + t) y ω - h (n - L) y ω - a * t ≤ r
        · rw [ite_eq_left (hbelow.2 ⟨hAω, hF⟩), ite_eq_left ((hΛt y).2 hF), hval]
        · rw [ite_eq_right fun hB => hF (hbelow.1 hB).2, ite_eq_right fun hB => hF ((hΛt y).1 hB)]
      · rw [ite_eq_right hAω, ite_eq_right fun hB => hAω (hbelow.1 hB).1]
    have hWiff : W ω ∈ Sc (αf (Y ω)) ↔
        ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ αf (Y ω) := by
      have hc : Continuous fun s => h (k + s) x ω - h k x ω - a * s :=
        (((H.continuous x ω).comp (continuous_const.add continuous_id)).sub
          continuous_const).sub (continuous_const.mul continuous_id)
      exact pathLaw_forall_iff hv.le hc (αf (Y ω))
    have hAiff : A ↔ Y ω ∈ A0 ∧ W ω ∈ Sc (αf (Y ω)) := by
      rw [hA0iff, hWiff]
      have eY : αf (Y ω) = b + a * k - h k x ω := rfl
      constructor
      · intro hh
        refine ⟨fun s hs => hh s ⟨hs.1, hs.2.trans (by linarith)⟩, fun s hs => ?_⟩
        have := hh (k + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [eY]
        linarith
      · rintro ⟨hE, hF⟩ s hs
        rcases le_total s k with hsk | hsk
        · exact hE s ⟨hs.1, hsk⟩
        · have := hF (s - k) ⟨by linarith, by linarith [hs.2]⟩
          rw [show k + (s - k) = s by ring, eY] at this
          linarith
    have hzero : charge Q (fun _ : Z4 => (0 : ℝ)) x = 0 := by
      have := pathPay_charge_bounds h4 Q (fun _ => 0) x
      simp only [max_self] at this
      exact le_antisymm this.2 this.1
    change charge Q (payoff n b d (colPath n L h x) ω) x = _
    rw [hpay]
    by_cases hAω : A
    · obtain ⟨hY0, hWS⟩ := hAiff.1 hAω
      simp only [ite_eq_left hAω, ite_eq_left hY0, hG, ite_eq_left hWS, hcf]
      rfl
    · simp only [ite_eq_right hAω, hzero]
      by_cases hY0 : Y ω ∈ A0
      · rw [ite_eq_left hY0]
        simp only [hG]
        rw [ite_eq_right fun hWS => hAω (hAiff.2 ⟨hY0, hWS⟩)]
      · rw [ite_eq_right hY0]
  -- integrability of `Φ`
  have hΦm : Measurable Φ := by
    have : Φ = fun ω => open scoped Classical in
        if Y ω ∈ A0 then G (αf (Y ω)) (W ω, Λ ω) else 0 := funext hΦeq
    rw [this]
    exact Measurable.ite (hYm hA0m)
      (hGm.comp ((hαm.comp hYm).prodMk (hWm.prodMk hΛm))) measurable_const
  have hΦ0 : ∀ ω, 0 ≤ Φ ω := fun ω => (pathPay_charge_bounds h4 Q _ x).1
  have hΦle : ∀ ω, ‖Φ ω‖ ≤ |h n x ω| + (|mlat n| + |d|) := by
    intro ω
    have hb : 0 ≤ |h n x ω| + (|mlat n| + |d|) := by positivity
    refine (pathPay_charge_norm h4 Q _ x).trans (max_le ?_ hb)
    unfold payoff
    split_ifs
    · have e : colPath n L h x n x ω = h n x ω := by
        simp only [colPath]
        ring
      rw [e]
      refine max_le ?_ hb
      linarith [le_abs_self (h n x ω), neg_abs_le (mlat n), le_abs_self d]
    · exact hb
  have hΦi : Integrable Φ P :=
    Integrable.mono' (((pathLaw_memLp H n x).integrable one_le_two).abs.add
      (integrable_const _)) hΦm.aestronglyMeasurable (Eventually.of_forall hΦle)
  -- independence
  have gauss : IsGaussianProcess (Sum.elim (fun p ω => Y ω p) (fun m ω => W ω m)) P := by
    refine (pathLaw_gaussian H).of_isGaussianProcess fun i => ?_
    classical
    rcases i with p | m
    · refine ⟨{((p.1 : ℝ), p.2)},
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨((p.1 : ℝ), p.2), by simp⟩,
        fun ω => ?_⟩
      simp [hY]
    · refine ⟨{(k + ev m, x), (k, x)},
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨(k + ev m, x), by simp⟩ -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨(k, x), by simp⟩,
        fun ω => ?_⟩
      simp [hW]
  have hkn : k ≤ n := by linarith
  have indYW : IndepFun Y W P := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero gauss
      (fun p => (H.measurable_h _ _).aemeasurable)
      (fun m => ((H.measurable_h _ _).sub (H.measurable_h _ _)).aemeasurable) fun p m => ?_
    have hs : (p.1 : ℝ) ∈ Set.Icc 0 (Vsc χ N) := ⟨p.1.2.1, p.1.2.2.trans hkn⟩
    have hk1 : k ∈ Set.Icc 0 (Vsc χ N) := ⟨hk, hkn⟩
    have hk2 : k + ev m ∈ Set.Icc 0 (Vsc χ N) :=
      ⟨add_nonneg hk (hevm m).1, by
        change k + ev m ≤ n
        linarith [(hevm m).2]⟩
    have cv : ∀ t ∈ Set.Icc 0 (Vsc χ N),
        cov[h p.1 p.2, h t x; P] = covH χ N p.1 t p.2 x := by
      intro t ht
      rw [covariance_eq_sub (pathLaw_memLp H _ _) (pathLaw_memLp H _ _), H.centred_h,
        zero_mul, sub_zero]
      exact H.cov_h _ hs t ht p.2 x
    change cov[h p.1 p.2, h (k + ev m) x - h k x; P] = 0
    rw [covariance_sub_right (pathLaw_memLp H _ _) (pathLaw_memLp H _ _) (pathLaw_memLp H _ _),
      cv _ hk2, cv _ hk1]
    have m1 : min (p.1 : ℝ) (k + ev m) = p.1 :=
      min_eq_left (p.1.2.2.trans (by linarith [(hevm m).1]))
    have m2 : min (p.1 : ℝ) k = p.1 := min_eq_left p.1.2.2
    unfold covH
    rw [m1, m2, sub_self]
  have indΛ : IndepFun (fun ω => (Y ω, W ω)) Λ P := by
    have mem1 : ∀ m, k + ev m ∈ Set.Icc 0 (n - L) := fun m =>
      ⟨add_nonneg hk (hevm m).1, by linarith [(hevm m).2]⟩
    have mem0 : k ∈ Set.Icc 0 (n - L) := ⟨hk, by linarith⟩
    have mems : ∀ s : Set.Icc (0 : ℝ) k, (s : ℝ) ∈ Set.Icc 0 (n - L) := fun s =>
      ⟨s.2.1, s.2.2.trans (by linarith)⟩
    have mF : ∀ i : Set.Icc (0 : ℝ) (n - L) × Z4,
        Measurable fun q : Set.Icc (0 : ℝ) (n - L) × Z4 → ℝ => q i :=
      fun i => measurable_pi_apply i
    have mG : ∀ i : Set.Icc (0 : ℝ) L × Z4,
        Measurable fun l : Set.Icc (0 : ℝ) L × Z4 → ℝ => l i :=
      fun i => measurable_pi_apply i
    have m1 : Measurable fun q : Set.Icc (0 : ℝ) (n - L) × Z4 → ℝ =>
        fun p : Set.Icc (0 : ℝ) k × Z4 => q (⟨(p.1 : ℝ), mems p.1⟩, p.2) :=
      Measurable.of_eval fun p => mF _
    have m2 : Measurable fun q : Set.Icc (0 : ℝ) (n - L) × Z4 → ℝ =>
        fun m : ℕ => q (⟨k + ev m, mem1 m⟩, x) - q (⟨k, mem0⟩, x) :=
      Measurable.of_eval fun m => (mF _).sub (mF _)
    have m3 : Measurable fun l : Set.Icc (0 : ℝ) L × Z4 → ℝ =>
        fun p : ℕ × Z4 => l (⟨eL p.1, heLm p.1⟩, p.2) :=
      Measurable.of_eval fun p => mG _
    have := hΛind.symm.comp (m1.prodMk m2) m3
    exact this
  set μY := P.map Y with hμY
  set μW := P.map W with hμW
  set μΛ := P.map Λ with hμΛ
  have : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure μW :=
    (Measure.isProbabilityMeasure_map_iff hWm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure μΛ :=
    (Measure.isProbabilityMeasure_map_iff hΛm.aemeasurable).2 inferInstance
  set T3 : Ω → (Set.Icc (0 : ℝ) k × Z4 → ℝ) × ((ℕ → ℝ) × (ℕ × Z4 → ℝ)) :=
    fun ω => (Y ω, (W ω, Λ ω)) with hT3
  have hT3m : Measurable T3 := hYm.prodMk (hWm.prodMk hΛm)
  have hlaw : P.map T3 = μY.prod (μW.prod μΛ) := by
    have e1 := (indepFun_iff_map_prod_eq_prod_map_map (hYm.prodMk hWm).aemeasurable
      hΛm.aemeasurable).1 indΛ
    have e2 := (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable
      hWm.aemeasurable).1 indYW
    rw [e2] at e1
    calc P.map T3
        = (P.map (fun ω => ((Y ω, W ω), Λ ω))).map MeasurableEquiv.prodAssoc := by
          rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable
            ((hYm.prodMk hWm).prodMk hΛm)]
          rfl
      _ = ((μY.prod μW).prod μΛ).map MeasurableEquiv.prodAssoc := by rw [e1]
      _ = μY.prod (μW.prod μΛ) := Measure.prodAssoc_prod
  -- the expectation over `W` and `Λ`
  set chat : ℝ → ℝ := fun r => ∫ ω', charge Q (Rpay a L (z - r) z Ψ ω') x ∂P' with hchat
  have hchat0 : ∀ r, 0 ≤ chat r := fun r =>
    integral_nonneg fun ω' => (pathPay_charge_bounds h4 Q _ x).1
  have hΛlaw : ∀ r, ∫ lam, cf r lam ∂μΛ = chat r := by
    intro r
    have hR : Measurable fun l : Set.Icc (0 : ℝ) L × Z4 → ℝ =>
        fun p : ℕ × Z4 => l (⟨eL p.1, heLm p.1⟩, p.2) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hid' := hid.comp hR
    have hcfr : Measurable (cf r) := hcfm.comp (measurable_const.prodMk measurable_id)
    have hΨm : AEMeasurable (fun ω' (p : ℕ × Z4) => Ψ (eL p.1) p.2 ω') P' :=
      (Measurable.of_eval fun p => H'.measurable_h _ _).aemeasurable
    have e : μΛ = P'.map (fun ω' (p : ℕ × Z4) => Ψ (eL p.1) p.2 ω') := hid'.map_eq
    rw [e, integral_map hΨm hcfr.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
    simp only [hcf]
    rw [C16_vec_eq_Rpay hL.le a (z - r) z ω' fun y => H'.continuous y ω']
  have hchatm : Measurable chat := by
    have : chat = fun r => ∫ lam, cf r lam ∂μΛ := funext fun r => (hΛlaw r).symm
    rw [this]
    exact (hcfm.stronglyMeasurable.integral_prod_right' (ν := μΛ)).measurable
  set g : ℝ → ℝ := fun c => ∫ p, G c p ∂(μW.prod μΛ) with hg
  have hgm : Measurable g :=
    (hGm.stronglyMeasurable.integral_prod_right' (ν := μW.prod μΛ)).measurable
  have hW0i : Integrable (fun w : ℕ → ℝ => |w 0|) μW := by
    rw [hμW, integrable_map_measure
      (measurable_pi_apply 0).abs.aestronglyMeasurable hWm.aemeasurable]
    exact (((pathLaw_memLp H (k + ev 0) x).integrable one_le_two).sub
      ((pathLaw_memLp H k x).integrable one_le_two)).abs
  have hΛ0i : Integrable (fun l : ℕ × Z4 → ℝ => |l (0, x)|) μΛ := by
    rw [hμΛ, integrable_map_measure
      (measurable_pi_apply (0, x)).abs.aestronglyMeasurable hΛm.aemeasurable]
    exact (((pathLaw_memLp H (n - L + eL 0) x).integrable one_le_two).sub
      ((pathLaw_memLp H (n - L) x).integrable one_le_two)).abs
  have hGi : ∀ c, Integrable (G c) (μW.prod μΛ) := by
    intro c
    refine Integrable.mono' (g := fun p => |z - c - a * v - a * L| + |p.1 0| + |p.2 (0, x)|)
      (((integrable_const _).add (hW0i.comp_fst μΛ)).add (hΛ0i.comp_snd μW))
      (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have hb : 0 ≤ |z - c - a * v - a * L| + |p.1 0| + |p.2 (0, x)| := by positivity
    simp only [hG, hcf]
    split_ifs
    · refine (pathPay_charge_norm h4 Q _ x).trans (max_le ?_ hb)
      unfold C16_vec
      split_ifs
      · refine max_le ?_ hb
        linarith [le_abs_self (z - c - a * v - a * L), le_abs_self (p.1 0),
          le_abs_self (p.2 (0, x))]
      · exact hb
    · rwa [norm_zero]
  have hg_eq : ∀ c, g c = ∫ ω in {ω | ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ c},
      chat (c + a * v - (h (k + v) x ω - h k x ω)) ∂P := by
    intro c
    have hScm : MeasurableSet (Sc c) := by
      have : Sc c = ⋂ m, {w : ℕ → ℝ | w m - a * ev m ≤ c} := by
        ext w
        simp [hSc]
      rw [this]
      exact MeasurableSet.iInter fun m =>
        measurableSet_le ((measurable_pi_apply m).sub_const _) measurable_const
    have hin : ∀ w, ∫ lam, G c (w, lam) ∂μΛ =
        (Sc c).indicator (fun w => chat (c + a * v - w 0)) w := by
      intro w
      by_cases hw : w ∈ Sc c
      · rw [Set.indicator_of_mem hw, ← hΛlaw]
        simp only [hG, ite_eq_left hw]
      · rw [Set.indicator_of_notMem hw]
        simp only [hG, ite_eq_right hw, integral_zero]
    have hfm : Measurable ((Sc c).indicator fun w => chat (c + a * v - w 0)) :=
      (hchatm.comp (measurable_const.sub (measurable_pi_apply 0))).indicator hScm
    have hset : {ω | ∀ s ∈ Set.Icc 0 v, h (k + s) x ω - h k x ω - a * s ≤ c} =
        W ⁻¹' Sc c := by
      ext ω
      have hc : Continuous fun s => h (k + s) x ω - h k x ω - a * s :=
        (((H.continuous x ω).comp (continuous_const.add continuous_id)).sub
          continuous_const).sub (continuous_const.mul continuous_id)
      exact (pathLaw_forall_iff hv.le hc c).symm
    change ∫ p, G c p ∂(μW.prod μΛ) = _
    rw [integral_prod _ (hGi c)]
    simp_rw [hin]
    rw [hμW, integral_map hWm.aemeasurable hfm.aestronglyMeasurable, hset,
      ← integral_indicator (hWm hScm)]
    rfl
  set F : ℝ → ℝ := fun c => ∫ r in Set.Ioi 0,
    Real.exp (a * (r - c) - a ^ 2 * v / 2) * killedDensity v c r * chat r with hF
  have hvV : k + v ≤ Vsc χ N := by
    change k + v ≤ n
    linarith
  have hgF : ∀ c, 0 ≤ c → g c = F c := by
    intro c hc
    rw [hg_eq c]
    rcases hc.eq_or_lt with rfl | hc
    · rw [setIntegral_measure_zero _
        (pathLaw_prob_zero h1 h3 hχ hN H x hk hv hvV a)]
      simp [hF, killedDensity]
    · have hdens : ∀ r ∈ Set.Ioi (0 : ℝ),
          0 ≤ Real.exp (a * (r - c) - a ^ 2 * v / 2) * killedDensity v c r := fun r hr =>
        mul_nonneg (Real.exp_pos _).le (pathLaw_density_nonneg hv hc.le (le_of_lt hr))
      have key := pathLaw_killed h1 h3 hχ hN H x hk hv hvV a c hc
        (fun r => ENNReal.ofReal (chat r)) hchatm.ennreal_ofReal
      have hm1 : Measurable fun ω => chat (c + a * v - (h (k + v) x ω - h k x ω)) :=
        hchatm.comp (measurable_const.sub ((H.measurable_h _ _).sub (H.measurable_h _ _)))
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => hchat0 _)
        hm1.aestronglyMeasurable, key]
      simp only [hF]
      rw [integral_eq_lintegral_of_nonneg_ae]
      · congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [ENNReal.ofReal_mul (hdens r hr)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact mul_nonneg (hdens r hr) (hchat0 r)
      · refine (Measurable.aestronglyMeasurable ?_)
        refine Measurable.mul (Continuous.measurable ?_) hchatm
        unfold killedDensity
        fun_prop
  -- the conditional expectation
  set φ : (Set.Icc (0 : ℝ) k × Z4 → ℝ) → ℝ := A0.indicator fun y => g (αf y) with hφ
  have hφm : Measurable φ := (hgm.comp hαm).indicator hA0m
  have hσ : coarseSigma h k = MeasurableSpace.comap Y inferInstance := by
    unfold coarseSigma
    change _ = MeasurableSpace.comap Y MeasurableSpace.pi
    unfold MeasurableSpace.pi
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    simp only [iSup_prod, iSup_subtype]
    rfl
  have hm : coarseSigma h k ≤ (inferInstance : MeasurableSpace Ω) := by
    rw [hσ]
    exact hYm.comap_le
  -- Fubini
  have fub : ∀ E : Set (Set.Icc (0 : ℝ) k × Z4 → ℝ), MeasurableSet E →
      Integrable (E.indicator φ) μY ∧ ∫ y, E.indicator φ y ∂μY = ∫ ω in Y ⁻¹' E, Φ ω ∂P := by
    intro E hE
    set Fn : (Set.Icc (0 : ℝ) k × Z4 → ℝ) × ((ℕ → ℝ) × (ℕ × Z4 → ℝ)) → ℝ := fun q =>
      (E ∩ A0).indicator (fun y => G (αf y) q.2) q.1 with hFn
    have hFnm : Measurable Fn := by
      have : Fn = (Prod.fst ⁻¹' (E ∩ A0)).indicator fun q => G (αf q.1) q.2 := by
        funext q
        rfl
      rw [this]
      exact (hGm.comp ((hαm.comp measurable_fst).prodMk measurable_snd)).indicator
        (measurable_fst (hE.inter hA0m))
    have hcomp : (fun ω => Fn (T3 ω)) = (Y ⁻¹' E).indicator Φ := by
      funext ω
      classical
      simp only [hFn, hT3, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage, hΦeq ω]
      by_cases h₁ : Y ω ∈ E <;> by_cases h₂ : Y ω ∈ A0 <;> simp [h₁, h₂]
    have hFni : Integrable Fn (μY.prod (μW.prod μΛ)) := by
      rw [← hlaw, integrable_map_measure hFnm.aestronglyMeasurable hT3m.aemeasurable,
        Function.comp_def, hcomp]
      exact hΦi.indicator (hYm hE)
    have hsec : (fun y => ∫ p, Fn (y, p) ∂(μW.prod μΛ)) = E.indicator φ := by
      funext y
      classical
      simp only [hFn, hφ, Set.indicator_apply, Set.mem_inter_iff]
      by_cases h₁ : y ∈ E <;> by_cases h₂ : y ∈ A0 <;> simp [h₁, h₂, hg]
    refine ⟨hsec ▸ hFni.integral_prod_left, ?_⟩
    rw [← hsec, ← integral_prod _ hFni, ← hlaw,
      integral_map hT3m.aemeasurable hFnm.aestronglyMeasurable, hcomp,
      integral_indicator (hYm hE)]
  have hφi : Integrable (fun ω => φ (Y ω)) P := by
    have := (fub Set.univ MeasurableSet.univ).1
    rw [Set.indicator_univ, hμY, integrable_map_measure hφm.aestronglyMeasurable
      hYm.aemeasurable] at this
    exact this
  have hcond : (fun ω => φ (Y ω)) =ᵐ[P] P[Φ|coarseSigma h k] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hΦi (fun s _ _ => hφi.integrableOn)
      (fun s hs _ => ?_) ?_
    · rw [hσ] at hs
      obtain ⟨E, hE, rfl⟩ := hs
      rw [← (fub E hE).2, integral_indicator hE, hμY,
        setIntegral_map hE hφm.aestronglyMeasurable hYm.aemeasurable]
    · rw [hσ]
      exact (hφm.comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable
  refine hcond.symm.trans (Eventually.of_forall fun ω => ?_)
  change φ (Y ω) = _
  dsimp only
  by_cases hE : ∀ s ∈ Set.Icc 0 k, h s x ω - a * s ≤ b
  · have hY0 : Y ω ∈ A0 := (hA0iff ω).2 hE
    have hα0 : 0 ≤ α ω := by
      have := hE k ⟨hk, le_rfl⟩
      change 0 ≤ b + a * k - h k x ω
      linarith
    rw [hφ, Set.indicator_of_mem hY0, ite_eq_left hE]
    exact hgF _ hα0
  · rw [hφ, Set.indicator_of_notMem fun hY0 => hE ((hA0iff ω).1 hY0), ite_eq_right hE]

end D4
