/-
`TreeHitStmt`: in the binary tree of retention bits the paths of length at least `2n` which end at
the start have probability `O(τ^n)`. Union bound over the vertices; the steps and the retention
bits along one path are independent.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.Far

set_option autoImplicit false

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace TreeHitProof

open FarProof

variable {d : ℕ}

/-- The step and the retention bit of a mark. -/
def sk (x : Mark d) : Site d × Bool := (x.1, x.2.2.2)

lemma map_sk (lam p : ℝ) :
    (markLaw d lam 0 p).map sk = (stepLaw d).prod (coin01 p) := by
  have h2 : ((coin01 (sOf lam)).prod ((coin01 0).prod (coin01 p))).map (Prod.snd ∘ Prod.snd)
      = coin01 p := by
    rw [← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have e : (sk : Mark d → Site d × Bool) = Prod.map id (Prod.snd ∘ Prod.snd) := rfl
  rw [e, markLaw, ← Measure.map_prod_map _ _ measurable_id (measurable_snd.comp measurable_snd),
    Measure.map_id, h2]

/-- The steps and retention bits at distinct vertices are independent. -/
lemma map_sks {m : ℕ} (lam p : ℝ) (e : Fin m → ℕ) (he : Function.Injective e) :
    (marksLaw d lam 0 p).map (fun ω t => sk (ω (e t)))
      = Measure.pi fun _ : Fin m => (stepLaw d).prod (coin01 p) := by
  have hco : iIndepFun (fun (i : ℕ) (ω : Marks d) => ω i) (marksLaw d lam 0 p) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hsk : Measurable (sk : Mark d → Site d × Bool) := by unfold sk; fun_prop
  have h2 : iIndepFun (fun (t : Fin m) (ω : Marks d) => sk (ω (e t))) (marksLaw d lam 0 p) :=
    (hco.precomp he).comp (fun _ => sk) fun _ => hsk
  have hm : ∀ t : Fin m, Measurable fun ω : Marks d => sk (ω (e t)) := fun t =>
    hsk.comp (measurable_pi_apply (e t))
  have : IsProbabilityMeasure (marksLaw d lam 0 p) := by unfold marksLaw; infer_instance
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun t => (hm t).aemeasurable).1 h2]
  congr 1
  funext t
  have h3 : (marksLaw d lam 0 p).map (fun ω => ω (e t)) = markLaw d lam 0 p :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam 0 p) (e t)).map_eq
  rw [show (fun ω : Marks d => sk (ω (e t))) = sk ∘ fun ω => ω (e t) from rfl,
    ← Measure.map_map hsk (measurable_pi_apply (e t)), h3, map_sk]

lemma coin_true (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : coin01 p {true} = ENNReal.ofReal p := by
  rw [coin01, min_eq_left h1, max_eq_right h0, coin]
  simp

/-- The path to `k` is retained and its steps add up to zero. -/
def Hit (d k : ℕ) : Set (Marks d) :=
  {ω | (∀ t : Fin (gen k), (ω (parent^[t.val] k)).2.2.2 = true) ∧
    ∑ t : Fin (gen k), (ω (parent^[t.val] k)).1 = 0}

lemma ne_zero_of_lt {k t : ℕ} (ht : t < gen k) : parent^[t] k ≠ 0 := by
  intro h
  have hg := gen_iter k t ht.le
  rw [h] at hg
  have : gen 0 = 0 := by simp [gen, Nat.log2_eq_log_two]
  omega

lemma mem_Hit (ω : Marks d) (k : ℕ) (hr : Retained ω k) (hp : pos ω k = 0) : ω ∈ Hit d k := by
  refine ⟨fun t => hr t.val (ne_zero_of_lt t.isLt), ?_⟩
  have h := pos_sum ω k (gen k) le_rfl
  rw [iter_gen, hp, pos, zero_add] at h
  rw [Fin.sum_univ_eq_sum_range (fun t => (ω (parent^[t] k)).1) (gen k), ← h]

lemma measure_Hit (hd : 0 < d) (lam p c : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ)
    (hc : (Measure.pi fun _ : Fin (gen k) => stepLaw d).real {e | ∑ i, e i = 0} ≤ c) :
    marksLaw d lam 0 p (Hit d k) ≤ ENNReal.ofReal c * ENNReal.ofReal p ^ gen k := by
  have _ := hd
  have he : Function.Injective fun t : Fin (gen k) => parent^[t.val] k := by
    intro a b hab
    have ha := gen_iter k a.val a.isLt.le
    have hb := gen_iter k b.val b.isLt.le
    have hab' : parent^[a.val] k = parent^[b.val] k := hab
    rw [hab', hb] at ha
    have := a.isLt
    have := b.isLt
    exact Fin.ext (by omega)
  have hf : Measurable fun (ω : Marks d) (t : Fin (gen k)) => sk (ω (parent^[t.val] k)) := by
    refine measurable_pi_iff.2 fun t => ?_
    have hsk : Measurable (sk : Mark d → Site d × Bool) := by unfold sk; fun_prop
    exact hsk.comp (measurable_pi_apply _)
  set A : Set (Fin (gen k) → Site d) := {e | ∑ i, e i = 0} with hA
  set B : Set (Fin (gen k) → Bool) := Set.univ.pi fun _ => {true} with hB
  have hAm : MeasurableSet A := A.to_countable.measurableSet
  have hBm : MeasurableSet B := B.to_countable.measurableSet
  have hsplit := measurePreserving_arrowProdEquivProdArrow (Site d) Bool (Fin (gen k))
    (fun _ => stepLaw d) (fun _ => coin01 p)
  have e : Hit d k = (fun (ω : Marks d) (t : Fin (gen k)) => sk (ω (parent^[t.val] k))) ⁻¹'
      (MeasurableEquiv.arrowProdEquivProdArrow (Site d) Bool (Fin (gen k)) ⁻¹' (A ×ˢ B)) := by
    ext ω
    change (_ ∧ _) ↔ (∑ t : Fin (gen k), (ω (parent^[t.val] k)).1 = 0) ∧
      (fun t : Fin (gen k) => (ω (parent^[t.val] k)).2.2.2) ∈ B
    simp only [hB, Set.mem_univ_pi, Set.mem_singleton_iff]
    exact and_comm
  rw [e, ← Measure.map_apply hf
    (hsplit.measurable (hAm.prod hBm)), map_sks lam p _ he,
    hsplit.measure_preimage (hAm.prod hBm).nullMeasurableSet, Measure.prod_prod]
  have hBv : (Measure.pi fun _ : Fin (gen k) => coin01 p) B = ENNReal.ofReal p ^ gen k := by
    rw [hB, Measure.pi_pi]
    simp [coin_true p h0 h1]
  rw [hBv]
  refine mul_le_mul_left ?_ _
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hc

end TreeHitProof

open TreeHitProof FarProof in
theorem TreeHitStmt_holds : TreeHitStmt := by
  intro hPB p hp0 hp8 n
  obtain ⟨C, hC, hPB⟩ := hPB n
  refine ⟨2 * C * 2 ^ n, fun d lam hd => ?_⟩
  have hskel : Measurable (skel : Marks d → ℕ → Site d × Bool) := by
    refine measurable_pi_iff.2 fun k => ?_
    unfold skel
    fun_prop
  have hun : Measurable (unskel : (ℕ → Site d × Bool) → Marks d) := by
    refine measurable_pi_iff.2 fun k => ?_
    unfold unskel
    fun_prop
  set c : ℝ := C / (d : ℝ) ^ n with hcdef
  have hc0 : 0 ≤ c := by positivity
  -- the event, on marks
  set T : Set (Marks d) := ⋃ g : ℕ, ⋃ k ∈ genSet (2 * n + g), Hit d k with hT
  have hHm : ∀ k, MeasurableSet (Hit d k) := by
    intro k
    have h1 : ∀ t : Fin (gen k),
        Measurable fun ω : Marks d => (ω (parent^[t.val] k)).2.2.2 := fun t => by fun_prop
    have h2 : Measurable fun ω : Marks d => ∑ t : Fin (gen k), (ω (parent^[t.val] k)).1 :=
      Finset.measurable_sum _ fun t _ => by fun_prop
    refine MeasurableSet.inter ?_ (h2 (measurableSet_singleton 0))
    have e : {ω : Marks d | ∀ t : Fin (gen k), (ω (parent^[t.val] k)).2.2.2 = true}
        = ⋂ t : Fin (gen k), (fun ω : Marks d => (ω (parent^[t.val] k)).2.2.2) ⁻¹' {true} := by
      ext ω
      simp
    exact (congrArg MeasurableSet e).mpr
      (MeasurableSet.iInter fun t => h1 t (measurableSet_singleton true))
  have hsub : {σ : ℕ → Site d × Bool |
        ∃ k, 2 * n ≤ gen k ∧ Retained (unskel σ) k ∧ pos (unskel σ) k = 0}
      ⊆ unskel ⁻¹' T := by
    rintro σ ⟨k, hk, hr, hp⟩
    refine Set.mem_iUnion.2 ⟨gen k - 2 * n, Set.mem_iUnion₂.2 ⟨k, ?_, mem_Hit _ k hr hp⟩⟩
    rw [mem_genSet]
    omega
  have hTm : MeasurableSet T :=
    MeasurableSet.iUnion fun g => (genSet (2 * n + g)).measurableSet_biUnion fun k _ => hHm k
  -- marks rebuilt from their steps and retention bits have the same paths
  have hback : skel ⁻¹' (unskel ⁻¹' T) = T := by
    ext ω
    simp only [hT, Set.mem_preimage, Set.mem_iUnion]
    exact Iff.rfl
  refine le_trans (measure_mono hsub) ?_
  rw [Measure.map_apply hskel (hun hTm), hback]
  set q : ℝ≥0∞ := ENNReal.ofReal p with hq
  have hq2 : 2 * q ≤ 2⁻¹ := by
    have h4 : q ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal (by linarith)
    refine le_trans (mul_le_mul_right h4 2) ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hgen : ∀ g, marksLaw d lam 0 p (⋃ k ∈ genSet (2 * n + g), Hit d k)
      ≤ ENNReal.ofReal c * 2⁻¹ ^ g := by
    intro g
    refine le_trans (measure_biUnion_finset_le _ _) ?_
    have hk : ∀ k ∈ genSet (2 * n + g),
        marksLaw d lam 0 p (Hit d k) ≤ ENNReal.ofReal c * q ^ (2 * n + g) := by
      intro k hk
      rw [mem_genSet] at hk
      have h := measure_Hit hd lam p c hp0.le (by linarith) k
        (hPB d hd (gen k) (by omega) 0)
      rwa [hk] at h
    refine le_trans (Finset.sum_le_sum hk) ?_
    have hcard : (genSet (2 * n + g)).card = 2 ^ (2 * n + g) := by
      rw [genSet, Nat.card_Ico, pow_succ]
      have := Nat.one_le_two_pow (n := 2 * n + g)
      omega
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_left_comm,
      ← mul_pow]
    refine mul_le_mul_right ?_ _
    refine le_trans (pow_le_pow_left' hq2 _) ?_
    exact pow_le_pow_of_le_one zero_le (by simp) (by omega)
  refine le_trans (measure_iUnion_le _) (le_trans (ENNReal.tsum_le_tsum hgen) ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul hc0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hcdef, tauOf, one_div, inv_pow, mul_pow]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hd' : (d : ℝ) ^ n ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  field_simp

end ArwHighDim.Seeded
