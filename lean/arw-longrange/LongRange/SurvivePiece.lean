/-
Lemma 12, the queue: the exploration of a box of level one processes `K` sites with probability at
least `15 a / 8`.
-/
import LongRange.LevelOne

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace SurviveProof

open LevelOne

variable {d : ℕ}

/-- The mean of `t` to the number of local jumps made at a site with an old bit. -/
def mean (u p r t : ℝ) : ℝ := (1 - u * p * (1 - t)) * (1 - r * p * (1 - t))

/-- The potential: `0` once `K` sites are processed, and else `t` to the length of the queue, with
the mean of the site which is still to be read. -/
def pot (K : ℕ) (u p r t : ℝ) (s : MState d) : ℝ :=
  if s.root then
    if K ≤ s.done.length then 0
    else if s.pend.isSome then mean u p r t * t ^ s.queue.length
    else t ^ s.queue.length
  else 1 - u * p * (1 - t)

/-- The numeric step of the queue: a jump lands on a processed site with probability at most
`g / 8`. -/
lemma numeric {g p π : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) (hp : 1 - g / 8 ≤ p) (hp1 : p ≤ 1)
    (hπ0 : 0 ≤ π) (hπ : π ≤ g / 8) :
    π + (1 - π) * mean (2 * g) p ((1 - 2 * g) + g) (Real.exp (-(g / 2)))
      ≤ Real.exp (-(g / 2)) := by
  set t := Real.exp (-(g / 2)) with ht
  set θ := g / 2 with hθ
  set a := 2 * g * p with ha
  set b := (1 - 2 * g + g) * p with hb
  have hθ0 : 0 ≤ θ := by positivity
  have habs : |θ| ≤ 1 := by
    rw [abs_of_nonneg hθ0, hθ]
    linarith
  have hp0 : 0 ≤ p := le_trans (by linarith) hp
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    have : a ≤ 2 * g * 1 := mul_le_mul_of_nonneg_left hp1 (by positivity)
    linarith
  have hb0 : 0 ≤ b := mul_nonneg (by linarith) hp0
  have hb1 : b ≤ 1 := by
    have : b ≤ (1 - 2 * g + g) * 1 := mul_le_mul_of_nonneg_left hp1 (by linarith)
    linarith
  have hup : Real.exp θ ≤ 1 + θ + θ ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le habs)).2
    linarith
  have hdown : Real.exp (-θ) ≤ 1 - θ + θ ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -θ) (by rwa [abs_neg]))).2
    nlinarith
  have hmul : t * Real.exp θ = 1 := by
    rw [ht, ← Real.exp_add]
    simp
  have htθ : t = Real.exp (-θ) := by rw [ht]
  have hmean : (1 + g) * p - 1 = a + b - 1 := by
    rw [ha, hb]
    ring
  have hbig : θ ≤ (1 - π) * ((1 + g) * p) - 1 := by
    have h1 : 1 - g / 8 ≤ 1 - π := by linarith
    have h2 : (1 - g / 8) * (1 - g / 8) ≤ (1 - π) * p :=
      mul_le_mul h1 hp (by linarith) (by linarith)
    have h3 : (1 - g / 8) * (1 - g / 8) * (1 + g) ≤ (1 - π) * p * (1 + g) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have h4 : 1 + g / 2 ≤ (1 - g / 8) * (1 - g / 8) * (1 + g) := by
      nlinarith [mul_nonneg hg (sub_nonneg.2 (show g ≤ 1 by linarith)), pow_nonneg hg 3]
    rw [hθ]
    nlinarith
  have hX : (1 - a + a * t) * (1 - b + b * t) * Real.exp θ
      ≤ 1 - θ * (a + b - 1) + θ ^ 2 := by
    have e : (1 - a + a * t) * (1 - b + b * t) * Real.exp θ
        = (1 - a) * (1 - b) * Real.exp θ + (a * (1 - b) + b * (1 - a)) + a * b * t := by
      have : (1 - a + a * t) * (1 - b + b * t) * Real.exp θ
          = (1 - a) * (1 - b) * Real.exp θ
            + (a * (1 - b) + b * (1 - a)) * (t * Real.exp θ) + a * b * t * (t * Real.exp θ) := by
        ring
      rw [this, hmul]
      ring
    have n0 : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hup n0
    have h2 := mul_le_mul_of_nonneg_left (htθ ▸ hdown) (mul_nonneg ha0 hb0)
    have h3 : ((1 - a) * (1 - b) + a * b) * θ ^ 2 ≤ θ ^ 2 := by
      have : (1 - a) * (1 - b) + a * b ≤ 1 := by
        nlinarith [mul_nonneg ha0 (sub_nonneg.2 hb1), mul_nonneg hb0 (sub_nonneg.2 ha1)]
      nlinarith [sq_nonneg θ]
    rw [e]
    nlinarith
  have e : mean (2 * g) p ((1 - 2 * g) + g) t = (1 - a + a * t) * (1 - b + b * t) := by
    unfold mean
    rw [ha, hb]
    ring
  rw [e]
  have hE : 0 < Real.exp θ := Real.exp_pos _
  have hfinal : (π + (1 - π) * ((1 - a + a * t) * (1 - b + b * t))) * Real.exp θ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hup hπ0
    have h2 := mul_le_mul_of_nonneg_left hX (show 0 ≤ 1 - π by linarith)
    have h3 : θ * θ ≤ θ * ((1 - π) * ((1 + g) * p) - 1) := mul_le_mul_of_nonneg_left hbig hθ0
    have h4 : (1 - π) * ((1 + g) * p) = (1 - π) * (a + b) := by
      rw [ha, hb]
      ring
    rw [h4] at h3
    nlinarith
  have := mul_le_mul_of_nonneg_left hfinal (Real.exp_pos (-θ)).le
  rw [mul_one, ← htθ] at this
  calc π + (1 - π) * ((1 - a + a * t) * (1 - b + b * t))
      = t * ((π + (1 - π) * ((1 - a + a * t) * (1 - b + b * t))) * Real.exp θ) := by
        linear_combination (-(π + (1 - π) * ((1 - a + a * t) * (1 - b + b * t)))) * hmul
    _ ≤ t := this

/-- The means of `t` to the number of local jumps made at a site. -/
lemma sum_local {s t : ℝ} (C : Measure (Fin 3)) [IsProbabilityMeasure C] :
    (s * t ^ (([] : List (Fin 3)).count 0) + (1 - s) * ∑ c, C.real {c} * t ^ ([c].count 0)
        = 1 - (1 - s) * C.real {0} * (1 - t)) ∧
    ∑ c, C.real {c} * (s * t ^ ([c].count 0)
          + (1 - s) * ∑ c', C.real {c'} * t ^ ([c, c'].count 0))
        = (1 - (1 - s) * C.real {0} * (1 - t)) * (1 - C.real {0} * (1 - t)) := by
  have h1 : C.real {0} + C.real {1} + C.real {2} = 1 := by
    rw [← Fin.sum_univ_three (fun c => C.real {c}), sum_measureReal_singleton, Finset.coe_univ,
      probReal_univ]
  have h2 : C.real {2} = 1 - C.real {0} - C.real {1} := by linarith
  simp only [Fin.sum_univ_three, List.count_cons, List.count_nil,
    show ((1 : Fin 3) == 0) = false from rfl, show ((2 : Fin 3) == 0) = false from rfl,
    show ((0 : Fin 3) == 0) = true from rfl, Bool.false_eq_true, ↓reduceIte, h2, Nat.add_zero,
    Nat.zero_add, pow_zero, pow_one, Nat.reduceAdd]
  constructor <;> ring

lemma length_locals (x : Site d) (γ : Bool) (k : Key) :
    (locals (emitK x γ k)).length = (catsOf γ k).count 0 := by
  rw [← map_snd_emitK x γ k, locals, List.length_map, ← List.countP_eq_length_filter,
    List.count_eq_countP, List.countP_map]
  refine List.countP_congr fun p _ => ?_
  simp

end SurviveProof

open MarkLaws LevelOne SurviveProof in
theorem SurvivePiece_holds : SurvivePiece := by
  intro hS hP d lam c₀ C₀ α hset e sc
  have hlam : 0 < lam := hset.2.1
  have h : Probs d lam sc := probs_of_split hS hset
  have H := hS d lam c₀ C₀ α hset 1 le_rfl
  obtain ⟨_, _, _, _, _, _, hp16, hpg, hw, hpw, _, _, hatom, _, _⟩ := H
  replace hatom := hatom rfl
  change 15 / 16 ≤ pN d sc 1 at hp16
  change 1 - gOf lam / 8 ≤ pN d sc 1 at hpg
  change 0 ≤ omegaN d sc 1 at hw
  change pN d sc 1 + omegaN d sc 1 < 1 at hpw
  change ∀ y, (vLaw d sc 1).real {y} ≤ eps d α / pN d sc 1 at hatom
  obtain ⟨hK2, heps, hKeps⟩ := bigK_facts hset
  change 2 ≤ sc.K at hK2
  change (sc.K : ℝ) * eps d α ≤ gOf lam / 16 at hKeps
  have hs0 := sOf_nonneg hlam
  have hs1 := sOf_lt_one hlam
  obtain ⟨hr0, hr1⟩ := rOf_mem hlam
  have := h.catP 0
  have := h.vP 0
  have := h.coinR
  have := h.marks
  set p := pN d sc 1 with hpdef
  set u := uOf lam with hu
  set r := rOf lam with hr
  set g := gOf lam with hg
  set t := Real.exp (-(g / 2)) with ht
  have hu0 : 0 < u := by
    rw [hu, uOf]
    linarith
  have hu1 : u ≤ 1 := by
    rw [hu, uOf]
    linarith
  have hg0 : 0 ≤ g := by
    rw [hg, gOf, ← hu]
    linarith
  have hg' : g ≤ 1 / 2 := by
    rw [hg, gOf, ← hu]
    linarith
  have hsu : 1 - sOf lam = u := by rw [hu, uOf]
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by linarith
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := by
    rw [ht, Real.exp_le_one_iff]
    linarith
  have hC : (catLaw d sc 1).real {0} = p := (cat_real hw hpw.le).1
  have h1t : 0 ≤ 1 - t := by linarith
  have hupt : u * p * (1 - t) ≤ 1 - t :=
    mul_le_of_le_one_left h1t ((mul_le_of_le_one_left hp0 hu1).trans hp1)
  have hrpt : r * p * (1 - t) ≤ 1 - t :=
    mul_le_of_le_one_left h1t ((mul_le_of_le_one_left hp0 hr1).trans hp1)
  have hmean0 : 0 ≤ mean u p r t := by
    unfold mean
    exact mul_nonneg (by linarith) (by linarith)
  have hmean1 : mean u p r t ≤ 1 := by
    unfold mean
    have h1 : 0 ≤ u * p * (1 - t) := mul_nonneg (mul_nonneg hu0.le hp0) h1t
    have h2 : 0 ≤ r * p * (1 - t) := mul_nonneg (mul_nonneg hr0 hp0) h1t
    refine (mul_le_of_le_one_left ?_ ?_).trans ?_ <;> linarith
  have hpot0 : ∀ s : MState d, 0 ≤ pot sc.K u p r t s := by
    intro s
    unfold pot
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hmean0 (pow_nonneg ht0.le _)
    · exact pow_nonneg ht0.le _
    · linarith
  -- the mean over the instructions of a site
  have hcats : ∀ γ : Bool,
      ∫⁻ w, ENNReal.ofReal (t ^ ((catsOf γ (keyOf w)).count 0))
          ∂Measure.infinitePi (fun _ : ℕ => (coin (sOf lam)).prod (catLaw d sc 1))
        = ENNReal.ofReal (if γ then (1 - u * p * (1 - t)) * (1 - p * (1 - t))
            else 1 - u * p * (1 - t)) := by
    intro γ
    rw [lintegral_cats hs0 hs1 (catLaw d sc 1) γ (fun l => t ^ (l.count 0))
      (fun l => pow_nonneg ht0.le _)]
    have hsum := sum_local (s := sOf lam) (t := t) (catLaw d sc 1)
    rw [hC, hsu] at hsum
    congr 1
    cases γ
    · simpa only [Bool.false_eq_true, ↓reduceIte, hsu] using hsum.1
    · simpa only [↓reduceIte, hsu] using hsum.2
  have hsite : ∫⁻ v, ENNReal.ofReal (t ^ ((catsOf v.1 (keyOf v.2)).count 0)) ∂siteLaw d lam sc
      = ENNReal.ofReal (mean u p r t) := by
    rw [lintegral_site hr0 hr1 hs0 hs1
      (fun γ k => ENNReal.ofReal (t ^ ((catsOf γ k).count 0))), hcats, hcats, ← hr]
    have h1 : 0 ≤ 1 - u * p * (1 - t) := by linarith
    have h2 : 0 ≤ 1 - p * (1 - t) := by
      have := mul_le_of_le_one_left h1t hp1
      linarith
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul (sub_nonneg.2 hr1),
      ← ENNReal.ofReal_add (mul_nonneg hr0 (mul_nonneg h1 h2))
        (mul_nonneg (sub_nonneg.2 hr1) h1)]
    congr 1
    unfold mean
    ring
  have hentr : ∫⁻ v, ENNReal.ofReal (t ^ ((catsOf false (keyOf v.2)).count 0)) ∂siteLaw d lam sc
      = ENNReal.ofReal (1 - u * p * (1 - t)) := by
    rw [lintegral_entrance hr0 hr1 hs0 hs1
      (fun k => ENNReal.ofReal (t ^ ((catsOf false k).count 0))), hcats]
    rfl
  -- the potential does not increase
  have hΦ : ∀ (s : MState d) i, next e sc.K s = some i →
      ∫⁻ v, ENNReal.ofReal (pot sc.K u p r t (move s i v)) ∂coordLaw d lam sc i
        ≤ ENNReal.ofReal (pot sc.K u p r t s) := by
    intro s i hi
    have hask : ask e sc.K s = some i := (Option.filter_eq_some_iff.1 hi).1
    have hseen := not_mem_of_next hi
    unfold ask at hask
    by_cases hroot : s.root = true
    swap
    · rw [ite_eq_right hroot, Option.some.injEq] at hask
      subst hask
      have hs : pot sc.K u p r t s = 1 - u * p * (1 - t) := by
        rw [pot, ite_eq_right hroot]
      rw [hs, ← hentr]
      refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
      change pot sc.K u p r t (siteK s e (v : SiteVal).1 (keyOf (v : SiteVal).2)) ≤ _
      rw [siteK, ite_eq_right hroot, pot]
      simp only [↓reduceIte, Option.isSome_none, Bool.false_eq_true, length_locals]
      split_ifs
      · exact pow_nonneg ht0.le _
      · exact le_rfl
    rw [ite_eq_left hroot] at hask
    cases hpend : s.pend with
    | some x =>
      rw [hpend] at hask
      simp only [Option.some.injEq] at hask
      subst hask
      have hmove : ∀ v : SiteVal, move s (.inl x) v
          = ⟨true, x :: s.done,
              s.queue ++ locals (emitK x v.1 (keyOf v.2)), s.used, none,
              s.out ++ emitK x v.1 (keyOf v.2)⟩ := fun v => by
        change siteK s x v.1 (keyOf v.2) = _
        rw [siteK, ite_eq_left hroot]
      by_cases hK : sc.K ≤ s.done.length
      · refine le_trans (le_of_eq ?_) zero_le
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun v => ?_)
        change ENNReal.ofReal (pot sc.K u p r t (move s (.inl x) v)) = 0
        rw [show move s (.inl x) v = _ from hmove v, pot]
        have : sc.K ≤ s.done.length + 1 := by omega
        simp [this]
      · have hs : pot sc.K u p r t s = t ^ s.queue.length * mean u p r t := by
          rw [pot, ite_eq_left hroot, ite_eq_right hK, hpend]
          simp [mul_comm]
        rw [hs, ENNReal.ofReal_mul (pow_nonneg ht0.le _), ← hsite,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        change _ ≤ ∫⁻ v, _ ∂siteLaw d lam sc
        refine lintegral_mono fun v => ?_
        change ENNReal.ofReal (pot sc.K u p r t (move s (.inl x) v)) ≤ _
        rw [show move s (.inl x) v = _ from hmove v, ← ENNReal.ofReal_mul (pow_nonneg ht0.le _), ← pow_add,
          ← length_locals x, pot]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [↓reduceIte, Option.isSome_none, Bool.false_eq_true, List.length_append]
        split_ifs
        · exact pow_nonneg ht0.le _
        · exact le_rfl
    | none =>
      rw [hpend] at hask
      simp only at hask
      split_ifs at hask with hK
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hask
      obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.1 hq
      have hK' : ¬ sc.K ≤ s.done.length := Nat.not_le.2 hK
      have hs : pot sc.K u p r t s = t ^ rest.length * t := by
        rw [pot, ite_eq_left hroot, ite_eq_right hK', hpend, hrest]
        simp [pow_succ]
      set B : Set (Site d) := {v | q.1 + v ∈ s.done} with hB
      have hBm : MeasurableSet B := (Set.to_countable _).measurableSet
      have hπ : (vLaw d sc 1).real B ≤ g / 8 := by
        have hsub : B ⊆ (s.done.toFinset.image fun x => x - q.1 : Finset (Site d)) := by
          intro v hv
          rw [Finset.coe_image, Set.mem_image]
          exact ⟨q.1 + v, by simpa using (show q.1 + v ∈ s.done from hv), by simp⟩
        have hcard : (s.done.toFinset.image fun x => x - q.1).card ≤ sc.K :=
          le_trans Finset.card_image_le (le_trans (List.toFinset_card_le _) hK.le)
        calc (vLaw d sc 1).real B
            ≤ (vLaw d sc 1).real (s.done.toFinset.image fun x => x - q.1 : Finset (Site d)) :=
              measureReal_mono hsub
          _ = ∑ y ∈ s.done.toFinset.image fun x => x - q.1, (vLaw d sc 1).real {y} :=
              (sum_measureReal_singleton _).symm
          _ ≤ ∑ _y ∈ s.done.toFinset.image fun x => x - q.1, eps d α / p :=
              Finset.sum_le_sum fun y _ => hatom y
          _ ≤ sc.K * (eps d α / p) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                (div_nonneg heps.le hp0)
          _ = sc.K * eps d α / p := by ring
          _ ≤ g / 8 := by
              rw [div_le_iff₀ (by linarith)]
              have := mul_le_mul_of_nonneg_left hp16 (show 0 ≤ g / 8 by linarith)
              linarith
      have hmove : ∀ v : Site d, pot sc.K u p r t (jumpStep s q v)
          = t ^ rest.length * B.indicator 1 v
            + t ^ rest.length * mean u p r t * Bᶜ.indicator 1 v := by
        intro v
        rw [pot, jumpStep]
        simp only [hroot, ↓reduceIte, ite_eq_right hK', hrest, List.tail_cons]
        by_cases hv : q.1 + v ∈ s.done
        · have hvB : v ∈ B := hv
          simp [hv, hvB]
        · have hvB : v ∉ B := hv
          simp [hv, hvB, mul_comm]
      change ∫⁻ v : Site d, ENNReal.ofReal (pot sc.K u p r t (jumpStep s q v)) ∂vLaw d sc 1 ≤ _
      have hint : ∀ (S : Set (Site d)), MeasurableSet S →
          Integrable (S.indicator (1 : Site d → ℝ)) (vLaw d sc 1) :=
        fun S hS => (integrable_const 1).indicator hS
      rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun v => hpot0 _), hs]
      swap
      · simp only [hmove]
        exact ((hint B hBm).const_mul _).add ((hint Bᶜ hBm.compl).const_mul _)
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hmove]
      rw [integral_add ((hint B hBm).const_mul _) ((hint Bᶜ hBm.compl).const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator_one hBm,
        integral_indicator_one hBm.compl, probReal_compl_eq_one_sub hBm]
      have hnum := numeric (π := (vLaw d sc 1).real B) hg0 hg' hpg hp1 measureReal_nonneg hπ
      have h2g : 2 * g = u := by
        rw [hg, gOf, ← hu]
        ring
      have hrg : 1 - 2 * g + g = r := by
        have : g = u / 2 := by rw [hg, gOf, ← hu]
        rw [this, hr, rOf, hu, uOf]
        ring
      rw [hrg, h2g, ← ht] at hnum
      have := mul_le_mul_of_nonneg_left hnum (pow_nonneg ht0.le rest.length)
      linear_combination this
  -- the final state
  have hA : ∀ ξ ∈ (Full1 sc e)ᶜ, (1 : ℝ≥0∞)
      ≤ ENNReal.ofReal (pot sc.K u p r t ((LevelOne.run e sc.K (coords ξ))^[4 * sc.K + 3] LevelOne.init)) := by
    intro ξ hξ
    obtain ⟨m, hm, hR, hI, hstop⟩ := sim sc (by omega) ξ e
    have hne : ¬ sc.K ≤ m.done.length := by
      intro hge
      apply hξ
      change (run1 sc ξ e).done.length = sc.K
      rw [hR.done]
      exact le_antisymm hI.le hge
    have hq : m.queue = [] := hstop.resolve_left hne
    rw [hm, pot, ite_eq_left hR.root, ite_eq_right hne, hR.pend, hq]
    simp
  have key := marks_le hP h e sc.K (4 * sc.K + 3) (fun s => ENNReal.ofReal (pot sc.K u p r t s))
    hΦ 1 _ hA
  rw [one_mul] at key
  have hinit : pot sc.K u p r t (LevelOne.init : MState d) = 1 - u * p * (1 - t) := by
    simp [pot, LevelOne.init]
  rw [hinit] at key
  have hnn : 0 ≤ 1 - u * p * (1 - t) := by linarith
  have hc : (marksLaw d lam sc).real (Full1 sc e)ᶜ ≤ 1 - u * p * (1 - t) :=
    ENNReal.toReal_le_of_le_ofReal hnn key
  have hunion : 1 ≤ (marksLaw d lam sc).real (Full1 sc e)
      + (marksLaw d lam sc).real (Full1 sc e)ᶜ := by
    have := measureReal_union_le (μ := marksLaw d lam sc) (Full1 sc e) (Full1 sc e)ᶜ
    rwa [Set.union_compl_self, probReal_univ] at this
  have ha : aOf lam = u * (1 - t) / 2 := by rw [aOf, ← hu, ← hg, ← ht]
  rw [ha]
  have hmul := mul_le_mul_of_nonneg_left hp16 (mul_nonneg hu0.le h1t)
  nlinarith

end Short
end ArwLongrange
