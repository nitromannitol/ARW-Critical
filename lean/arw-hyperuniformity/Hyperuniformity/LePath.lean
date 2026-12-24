/-
The greatest reverse response to `h + 2` on the sites of the list reads every direction which the
reverse procedure along the list has read, and its marked exits have the law of the forward ones
(lower.tex, l.492-497). Hence the comparison of the generating function with the mass of the
product of the operators.
-/
import Hyperuniformity.RevMass
import ArwStacks.LeastSolves

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

/-- The forward marked exits have the law of the reverse ones. -/
private lemma gen_eq_back (rest : RestUsed) (S : Sys) (mark : ∀ i, Finset (S.A i))
    (z : ℝ≥0∞) (h : S.V → ℕ) :
    S.gen mark z h = ∫⁻ ω, z ^ (S.backExits mark h ω).toNat ∂S.law := by
  have hν : Stationary (iidBits S.s) := (BitLawsStationary_holds S.V).1 S.s
  have hfb : ForwardBackward S.net (iidBits S.s) := (rest S _).2.2.2.2.2.1
  have hzp := AllMeas.measurable_zL S.net (S.int h)
  have hzm := AllMeas.measurable_zL S.net (-(S.int h))
  set f1 : Env S.A → (S.V → Bool) × (∀ i, S.A i → ℤ) := fun ω =>
    (fun i => ω.2 i (S.net.zL ω (S.int h) i), outCount ω (S.net.zL ω (S.int h))) with hf1
  set f2 : Env S.A → (S.V → Bool) × (∀ i, S.A i → ℤ) := fun ω =>
    (fun i => ω.2 i 0, -(outCount ω (S.net.zL ω (-(S.int h))))) with hf2
  have hm1 : Measurable f1 :=
    Measurable.prodMk
      (measurable_pi_iff.2 fun i => measurable_bits_at ((measurable_pi_apply i).comp hzp) i)
      (measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun a =>
        measurable_outCount_at hzp k a)
  have hm2 : Measurable f2 :=
    Measurable.prodMk
      (measurable_pi_iff.2 fun i => (measurable_pi_apply 0).comp
        ((measurable_pi_apply i).comp measurable_snd))
      (measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun a =>
        (measurable_of_countable fun n : ℤ => -n).comp (measurable_outCount_at hzm k a))
  set G : (S.V → Bool) × (∀ i, S.A i → ℤ) → ℝ≥0∞ := fun p =>
    z ^ (∑ k, ∑ a ∈ mark k, p.2 k a).toNat with hG
  have hGm : Measurable G := measurable_of_countable G
  have hmap : Measure.map f1 S.law = Measure.map f2 S.law := hfb hν S.transient (S.int h)
  have heq : ∫⁻ ω, G (f1 ω) ∂S.law = ∫⁻ ω, G (f2 ω) ∂S.law := by
    rw [← lintegral_map hGm hm1, ← lintegral_map hGm hm2, hmap]
  have h1 : S.gen mark z h = ∫⁻ ω, G (f1 ω) ∂S.law := rfl
  have h2 : ∫⁻ ω, G (f2 ω) ∂S.law = ∫⁻ ω, z ^ (S.backExits mark h ω).toNat ∂S.law := by
    refine lintegral_congr fun ω => ?_
    have e : ∑ k, ∑ a ∈ mark k, (f2 ω).2 k a = S.backExits mark h ω := by
      simp only [hf2, Pi.neg_apply, Finset.sum_neg_distrib]
      rfl
    simp only [hG, e]
  rw [h1, heq, h2]

/-- The greatest reverse response to `h + 2` on the list counts every marked letter which the
reverse procedure has counted. -/
private lemma revTotal_le (rest : RestUsed) (tel : Telescope) (S : Sys)
    (mark : ∀ i, Finset (S.A i)) (hmark : S.SinkMarks mark) (h : S.V → ℕ) (γ : List S.V) :
    ∀ᵐ ω ∂S.law, ∀ c : Fin γ.length → Bool,
      S.revTotal mark h γ c ω
        ≤ (S.backExits mark (h + fun i => if i ∈ γ then 2 else 0) ω).toNat := by
  have hν : Stationary (iidBits S.s) := (BitLawsStationary_holds S.V).1 S.s
  have hgb : GreatestBackward S.net (iidBits S.s) := (rest S _).2.2.2.2.2.2.1
  have hg := hgb hν S.transient
  filter_upwards [tel S mark hmark h γ, show ∀ᵐ ω ∂S.law, _ from hg] with ω ht hgω
  intro c
  obtain ⟨r, a, hA, hR, hB, hE⟩ := ht c
  set h' : S.V → ℕ := h + fun i => if i ∈ γ then 2 else 0 with hh'
  set a' : S.V → ℕ := a + fun i => if i ∈ γ then 2 else 0 with ha'
  have hdL : dL ω.2 (fun i => -(a' i : ℤ)) ≤ fun j => -(r j : ℤ) := by
    intro j
    change _ ≤ -(r j : ℤ)
    have h1 := hR j
    have h2 : dL ω.2 (fun i => -(a' i : ℤ)) j
        = -(a' j : ℤ) - (if ω.2 j (-(a' j : ℤ)) then 1 else 0) + (if ω.2 j 0 then 1 else 0) := by
      simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
      ring
    rw [h2]
    by_cases hj : j ∈ γ
    · have h3 : (a' j : ℤ) = a j + 2 := by simp [ha', hj]
      revert h1
      split_ifs <;> omega
    · have h3 : a' j = a j := by simp [ha', hj]
      rw [hB j hj] at h1
      rw [h3]
      omega
  have hmem : ∀ j, (a' j : ℤ) ≤ h' j - S.net.arr ω.1 (dL ω.2 fun i => -(a' i : ℤ)) j := by
    intro j
    have h1 := hA j
    have h2 : (a' j : ℤ) - a j = (h' j : ℤ) - h j := by
      simp only [ha', hh', Pi.add_apply]
      omega
    have h3 : S.net.arr ω.1 (dL ω.2 fun i => -(a' i : ℤ)) j
        ≤ S.net.arr ω.1 (fun k => -(r k : ℤ)) j := Least.arr_mono S.net ω.1 hdL j
    omega
  obtain ⟨hz, hgr⟩ := hgω h'
  have hle := hgr.2 hmem
  have hzL : dL ω.2 (S.net.zL ω (-(S.int h'))) ≤ fun j => -(r j : ℤ) := by
    intro j
    refine le_trans (dL_le_dL _ j ?_) (hdL j)
    have h1 : a' j ≤ (-(S.net.zL ω (fun i => -(h' i : ℤ)) j)).toNat := hle j
    have h2 : S.net.zL ω (fun i => -(h' i : ℤ)) j ≤ 0 := hz j
    change S.net.zL ω (fun i => -(h' i : ℤ)) j ≤ -(a' j : ℤ)
    omega
  have hcount : S.revMarks mark ω r ≤ S.backExits mark h' ω := by
    have e : S.backExits mark h' ω = -(∑ k, ∑ b ∈ mark k,
        ArwStacks.count (ω.1 k) {b} (dL ω.2 (S.net.zL ω (-(S.int h'))) k)) := rfl
    rw [e]
    unfold Sys.revMarks
    simp only [Finset.sum_neg_distrib]
    exact neg_le_neg (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun b _ =>
      Least.count_mono _ _ (hzL k))
  rw [← hE] at hcount
  omega

/-- P2: the greatest reverse response (l.492-497). -/
theorem pP2_holds : pP2 := by
  intro _ rest _ mass tel S mark hmark z hz hz1 h γ
  have hback : ∀ g : S.V → ℕ, Measurable fun ω : Env S.A => S.backExits mark g ω := fun g =>
    (measurable_of_countable fun n : ℤ => -n).comp
      (measurable_marked_at mark (AllMeas.measurable_zL S.net (-(S.int g))))
  have htot : Measurable fun x : Env S.A × (Fin γ.length → Bool) =>
      z ^ S.revTotal mark h γ x.2 x.1 := by
    refine measurable_from_prod_countable_left fun c => ?_
    have hr := measurable_revRun S mark γ.reverse (List.ofFn c).reverse
    exact (measurable_of_countable fun n : ℤ => z ^ n.toNat).comp
      (hr.2.add ((hback h).comp hr.1))
  have : IsProbabilityMeasure (S.coins γ) := by unfold Sys.coins; infer_instance
  rw [mass S mark hmark z hz hz1 h γ, lintegral_prod _ htot.aemeasurable,
    gen_eq_back rest]
  refine lintegral_mono_ae ?_
  filter_upwards [revTotal_le rest tel S mark hmark h γ] with ω hω
  calc z ^ (S.backExits mark (h + fun i => if i ∈ γ then 2 else 0) ω).toNat
      = ∫⁻ _, z ^ (S.backExits mark (h + fun i => if i ∈ γ then 2 else 0) ω).toNat
          ∂S.coins γ := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ c, z ^ S.revTotal mark h γ c ω ∂S.coins γ :=
        lintegral_mono fun c => pow_le_pow_of_le_one zero_le hz1 (hω c)

end ArwLower
