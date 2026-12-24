/-
The marks of the explored vertices are independent of everything which does not read them, and have
the weights of `oExplore`.

One vertex at a time: its mark is independent of the factor `H` and of the other marks, so it can be
summed out by the three things the exploration reads from it: the direction, the fresh bit and the
proposed old bit. The fourth bit is not read.
-/
import HighDimSeeded.Cuts.ManyToOne
import HighDimSeeded.Proofs.VLaw

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace OLaw

variable {d : ℕ}

/-! ## The law of what is read from one mark -/

lemma odir_nbr [NeZero d] (e : Fin d × Bool) : odir (nbr (0 : Site d) e) = e := by
  have h : nbr (0 : Site d) (odir (nbr (0 : Site d) e)) = nbr (0 : Site d) e :=
    Classical.epsilon_spec (p := fun e' : Fin d × Bool => nbr (0 : Site d) e' = nbr 0 e) ⟨e, rfl⟩
  exact Init.nbr_zero_injective h

lemma step_odir [NeZero d] (e : Fin d × Bool) :
    stepLaw d {x : Site d | odir x = e} = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [← Init.stepLaw_nbr hd e]
  refine measure_congr ?_
  have h0 : ∀ᵐ x ∂stepLaw d, x ∈ Set.range (nbr (0 : Site d)) :=
    mem_ae_iff.2 (Init.stepLaw_compl hd)
  filter_upwards [h0] with x hx
  obtain ⟨e', rfl⟩ := hx
  refine propext ?_
  change odir (nbr (0 : Site d) e') = e ↔ nbr (0 : Site d) e' = nbr 0 e
  rw [odir_nbr]
  exact ⟨fun h => by rw [h], fun h => Init.nbr_zero_injective h⟩

lemma mark_weight [NeZero d] {lam r : ℝ} (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (c : (Fin d × Bool) × Bool × Bool) :
    markLaw d lam r 1 {m : Mark d | ocmark m = c} = ENNReal.ofReal (oWeight d lam r c) := by
  have hs0 : 0 ≤ sOf lam := (sOf_pos' hlam).le
  have hs1 : sOf lam ≤ 1 := (sOf_lt_one' hlam).le
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hset : {m : Mark d | ocmark m = c}
      = {x : Site d | odir x = c.1} ×ˢ
          (({c.2.1} : Set Bool) ×ˢ (({c.2.2} : Set Bool) ×ˢ (Set.univ : Set Bool))) := by
    ext ⟨x, a, b, z⟩
    obtain ⟨e, a', b'⟩ := c
    simp [ocmark]
  rw [hset]
  unfold markLaw
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, step_odir,
    Init.coin01_single _ hs0 hs1, Init.coin01_single _ hr.1 hr.2, measure_univ, mul_one]
  have hsw : 0 ≤ Init.bw (sOf lam) c.2.1 := by
    unfold Init.bw
    split <;> linarith
  have hd' : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by
    have : 0 < 2 * d := by omega
    exact_mod_cast this
  have hdir : ((2 * d : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (2 * d) : ℝ) := by
    rw [one_div, show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_inv_of_pos hd', ENNReal.ofReal_natCast]
  have hw : oWeight d lam r c
      = (1 / (2 * d) : ℝ) * (Init.bw (sOf lam) c.2.1 * Init.bw r c.2.2) := by
    unfold oWeight Init.bw
    ring
  rw [hdir, hw, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hsw]

/-! ## Integrating out one mark -/

lemma split_mark [NeZero d] {lam r : ℝ} (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (j : ℕ)
    (c : (Fin d × Bool) × Bool × Bool) (H : Marks d → ℝ≥0∞) (hH : Measurable H)
    (hind : ∀ ω x, H (Function.update ω j x) = H ω) :
    ∫⁻ ω, H ω * {m : Mark d | ocmark m = c}.indicator 1 (ω j) ∂marksLaw d lam r 1
      = (∫⁻ ω, H ω ∂marksLaw d lam r 1) * ENNReal.ofReal (oWeight d lam r c) := by
  set g : Mark d → ℝ≥0∞ := {m : Mark d | ocmark m = c}.indicator 1 with hg
  have hgm : Measurable g := measurable_of_countable g
  have hF : Measurable fun ω : Marks d => H ω * g (ω j) :=
    hH.mul (hgm.comp (measurable_pi_apply j))
  have hmp := VLawAux.mp_single (markLaw d lam r 1) j
  have hmar : marksLaw d lam r 1 = Measure.infinitePi fun _ : ℕ => markLaw d lam r 1 := rfl
  rw [← hmar] at hmp
  rw [← hmp.lintegral_comp hF]
  simp only [hind, Function.update_self]
  rw [lintegral_prod_mul hH.aemeasurable hgm.aemeasurable, hg,
    lintegral_indicator_one (Set.to_countable _).measurableSet, mark_weight hlam hr]

/-! ## The exploration -/

lemma oRun_cons (c : ℕ → (Fin d × Bool) × Bool × Bool) (k : ℕ) (ks : List ℕ) (F : OForest d) :
    oRun c (k :: ks) F = oRun c ks (if oPending F k then oAdd F k (c k) else F) := rfl

lemma run_meas [NeZero d] (ι : ℕ → ℕ) (Ψ : OForest d → ℝ≥0∞) :
    ∀ ks F, Measurable fun ω : Marks d => Ψ (oRun (fun k => ocmark (ω (ι k))) ks F) := by
  intro ks
  induction ks with
  | nil =>
      intro F
      simp only [oRun, List.foldl_nil]
      exact measurable_const
  | cons k ks ih =>
      intro F
      by_cases hp : oPending F k
      · have e : (fun ω : Marks d => Ψ (oRun (fun k => ocmark (ω (ι k))) (k :: ks) F))
            = fun ω => ∑ c : (Fin d × Bool) × Bool × Bool,
              if ocmark (ω (ι k)) = c then
                Ψ (oRun (fun k => ocmark (ω (ι k))) ks (oAdd F k c)) else 0 := by
          funext ω
          rw [oRun_cons, ite_eq_left hp, Finset.sum_ite_eq]
          simp
        rw [e]
        refine Finset.measurable_sum _ fun c _ => Measurable.ite ?_ (ih _) measurable_const
        exact (Set.to_countable {m : Mark d | ocmark m = c}).measurableSet.preimage
          (measurable_pi_apply (ι k))
      · have e : (fun ω : Marks d => Ψ (oRun (fun k => ocmark (ω (ι k))) (k :: ks) F))
            = fun ω => Ψ (oRun (fun k => ocmark (ω (ι k))) ks F) := by
          funext ω
          rw [oRun_cons, ite_eq_right hp]
        rw [e]
        exact ih F

end OLaw

open OLaw in
theorem OLawStmt_holds : OLawStmt := by
  intro lam hlam d _ r hr ks hks ι hι F Φ hΦ H hH hind
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hnn : ∀ ks F, 0 ≤ oExplore lam r Φ ks F := by
    intro ks F
    rw [oExplore_eq_gExplore]
    refine le_of_eq_of_le (gExplore_const hd (add := oAdd) (lam := lam) (r := r) 0 ks F).symm ?_
    exact gExplore_mono hlam hr hΦ ks F
  induction ks generalizing F H with
  | nil =>
      simp only [oRun, List.foldl_nil, oExplore]
      exact lintegral_mul_const _ hH
  | cons k ks ih =>
      have hk : k ∉ ks := (List.nodup_cons.1 hks).1
      have hks' : ks.Nodup := (List.nodup_cons.1 hks).2
      have hsub : ∀ ω ω' : Marks d, (∀ i, (∀ k ∈ ks, i ≠ ι k) → ω i = ω' i) → H ω = H ω' :=
        fun ω ω' h => hind ω ω' fun i hi => h i fun k' hk' => hi k' (List.mem_cons_of_mem _ hk')
      by_cases hp : oPending F k
      swap
      · have hq : ¬ (F (parent k)).elim false
            (fun n => if childNo k = 0 then n.2.2.2.2.1 else n.2.2.2.2.2) = true := hp
        simp only [OLaw.oRun_cons, ite_eq_right hp, oExplore, ite_eq_right hq]
        exact ih hks' F H hH hsub
      have hq : (F (parent k)).elim false
          (fun n => if childNo k = 0 then n.2.2.2.2.1 else n.2.2.2.2.2) = true := hp
      set g : (Fin d × Bool) × Bool × Bool → Mark d → ℝ≥0∞ :=
        fun c => {m : Mark d | ocmark m = c}.indicator 1 with hg
      have hgm : ∀ c, Measurable fun ω : Marks d => g c (ω (ι k)) := fun c =>
        (measurable_of_countable (g c)).comp (measurable_pi_apply (ι k))
      have hsplit : ∀ ω : Marks d,
          H ω * ENNReal.ofReal (Φ (oRun (fun k => ocmark (ω (ι k))) (k :: ks) F))
            = ∑ c, (H ω * g c (ω (ι k)))
                * ENNReal.ofReal (Φ (oRun (fun k => ocmark (ω (ι k))) ks (oAdd F k c))) := by
        intro ω
        rw [Finset.sum_eq_single (ocmark (ω (ι k)))]
        · have h1 : g (ocmark (ω (ι k))) (ω (ι k)) = 1 := Set.indicator_of_mem (by simp) _
          rw [h1, mul_one, OLaw.oRun_cons, ite_eq_left hp]
        · intro c _ hc
          have h0 : g c (ω (ι k)) = 0 := Set.indicator_of_notMem (by simpa using Ne.symm hc) _
          rw [h0, mul_zero, zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
      have hupd : ∀ (ω : Marks d) x, H (Function.update ω (ι k) x) = H ω := by
        intro ω x
        refine hind _ _ fun i hi => ?_
        exact Function.update_of_ne (hi k (List.mem_cons_self ..)) _ _
      have hterm : ∀ c,
          ∫⁻ ω, (H ω * g c (ω (ι k)))
              * ENNReal.ofReal (Φ (oRun (fun k => ocmark (ω (ι k))) ks (oAdd F k c)))
              ∂marksLaw d lam r 1
            = (∫⁻ ω, H ω ∂marksLaw d lam r 1)
                * (ENNReal.ofReal (oWeight d lam r c)
                  * ENNReal.ofReal (oExplore lam r Φ ks (oAdd F k c))) := by
        intro c
        rw [ih hks' (oAdd F k c) (fun ω => H ω * g c (ω (ι k))) (hH.mul (hgm c)),
          OLaw.split_mark hlam hr (ι k) c H hH hupd, mul_assoc]
        intro ω ω' h
        have h1 : ω (ι k) = ω' (ι k) := h _ fun k' hk' he => hk (hι he ▸ hk')
        simp only [hsub ω ω' h, h1]
      simp only [hsplit]
      rw [lintegral_finsetSum]
      swap
      · exact fun c _ => (hH.mul (hgm c)).mul
          (OLaw.run_meas ι (fun G => ENNReal.ofReal (Φ G)) ks _)
      simp only [hterm]
      have he : oExplore lam r Φ (k :: ks) F
          = ∑ c, oWeight d lam r c * oExplore lam r Φ ks (oAdd F k c) := by
        rw [oExplore, ite_eq_left hq]
        rfl
      rw [← Finset.mul_sum, he,
        ENNReal.ofReal_sum_of_nonneg fun c _ =>
          mul_nonneg (oWeight_nonneg hlam hr c) (hnn _ _)]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← ENNReal.ofReal_mul (oWeight_nonneg hlam hr c)]

end ArwHighDim.Seeded
