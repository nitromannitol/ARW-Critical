/-
Each coefficient per site of the large cubes tends to a polynomial in `d` (driven.tex,
l.329-331), for the stochastic sandpile: from the decomposition over edge sets, the support of
`kappaS`, its invariance under embeddings and the count of copies of a digraph.
-/
import HighDim.SSMPieces
import HighDim.PolyFrom

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology Classical

namespace ArwHighDim

open PolyAux

namespace SSMPolyAux

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma Phic_zero (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (x : Matrix V V ℝ) (t : ℝ) : Phic β 0 x t = 1 := by
  have h : Gcut x 0 = Set.univ := by
    refine Set.eq_univ_of_forall fun ω w hw hsum => ?_
    exact absurd (funext fun i => by
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      omega) hw
  have : IsProbabilityMeasure (mu β x t) := by
    unfold mu Net.law bitsT
    infer_instance
  unfold Phic
  rw [h, measure_univ, ENNReal.toReal_one]

private lemma mS_zero (d : ℕ) (A : Finset (Site d)) : mS d A 0 = 0 := by
  have h : pcoef ssmSite 0 d A 0 = fun _ => 0 := by
    funext t
    simp [pcoef, coef, Phic_zero]
  unfold mS
  rw [h, deriv_const]

private lemma kappaS_empty {n : ℕ} (hn : 1 ≤ n) : kappaS n (∅ : Finset (V × V)) = 0 := by
  have h : (fun t => coef (fun y => Real.log (Phic ssmSite n (ind (∅ : Finset (V × V)) y) t)) n)
      = fun _ => 0 := by
    funext t
    have h' : (fun y => Real.log (Phic ssmSite n (ind (∅ : Finset (V × V)) y) t))
        = fun _ => Real.log (Phic ssmSite n (0 : Matrix V V ℝ) t) := by
      funext y
      congr 2
    rw [h']
    unfold coef
    simp [iteratedDerivWithin_const, show n ≠ 0 by omega]
  unfold kappaS
  rw [Finset.powerset_empty, Finset.sum_singleton, h, deriv_const, mul_zero]

/-- The coefficient of an edge set vanishes unless it is strongly connected with at most `n`
edges. -/
private lemma kappaS_supp (hsup : SupportGen) (hsm : SmoothSSM) {n : ℕ} (hn : 1 ≤ n)
    (E : Finset (V × V)) (hod : OffDiag E) (hne : E.Nonempty) (h : ¬ StrongE E ∨ n < E.card) :
    kappaS n E = 0 := by
  have hd : ∀ E' : Finset (V × V),
      DifferentiableAt ℝ (fun t => coef (fun y => Real.log (Phic ssmSite n (ind E' y) t)) n) 0 :=
    fun E' => (hsup ssmSite hsm V n E' hn).1
  have h0 : (fun t => ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) *
      coef (fun y => Real.log (Phic ssmSite n (ind E' y) t)) n) = fun _ => 0 := by
    funext t
    exact (hsup ssmSite hsm V n E hn).2 hod hne h t
  have h1 : deriv (fun t => ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) *
      coef (fun y => Real.log (Phic ssmSite n (ind E' y) t)) n) 0 = kappaS n E := by
    rw [deriv_fun_sum fun E' _ => (hd E').const_mul _]
    unfold kappaS
    exact Finset.sum_congr rfl fun E' _ => deriv_const_mul _ (hd E')
  rw [← h1, h0, deriv_const]

/-- The coefficient of an edge set is unchanged when its sites are embedded into a larger finite
set. -/
private lemma kappaS_map (hinv : InvarianceB) {W : Type} [Fintype W] [DecidableEq W]
    (f : V ↪ W) (n : ℕ) (E : Finset (V × V)) :
    kappaS n (E.map (f.prodMap f)) = kappaS n E := by
  have hc : ∀ E' ⊆ E, ∀ t : ℝ,
      coef (fun y => Real.log (Phic ssmSite n (ind (E'.map (f.prodMap f)) y) t)) n =
        coef (fun y => Real.log (Phic ssmSite n (ind E' y) t)) n := by
    intro E' hE' t
    have hδ : (0 : ℝ) < 1 / ((E.card : ℝ) + 1) := by positivity
    have key : ∀ y : ℝ, 0 ≤ y → y * ((E.card : ℝ) + 1) ≤ 1 →
        Real.log (Phic ssmSite n (ind (E'.map (f.prodMap f)) y) t) =
          Real.log (Phic ssmSite n (ind E' y) t) := by
      intro y hy0 hy1
      have hsub : Sub (ind E' y) := by
        refine ⟨fun i j => ?_, fun i => ?_⟩
        · simp only [ind, Matrix.of_apply]
          split <;> [exact hy0; exact le_rfl]
        · have hrow : ∑ j, ind E' y i j =
              ((Finset.univ.filter fun j => (i, j) ∈ E').card : ℝ) * y := by
            simp only [ind, Matrix.of_apply]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter fun j => (i, j) ∈ E').card ≤ E.card := by
            refine le_trans ?_ (Finset.card_le_card hE')
            exact Finset.card_le_card_of_injOn (fun j => (i, j))
              (fun j hj => by simpa using hj)
              (fun a _ b _ h => (Prod.mk.inj h).2)
          have hcard' : ((Finset.univ.filter fun j => (i, j) ∈ E').card : ℝ) ≤ E.card := by
            exact_mod_cast hcard
          rw [hrow]
          linarith [mul_le_mul_of_nonneg_right hcard' hy0]
      rw [hinv ssmSite V W f n E' y t hsub]
    unfold coef
    congr 1
    refine Filter.EventuallyEq.iteratedDerivWithin_eq ?_ (key 0 le_rfl (by simp))
    filter_upwards [Ico_mem_nhdsGE hδ] with y hy
    refine key y hy.1 ?_
    have h1 := hy.2
    rw [lt_div_iff₀ (by positivity)] at h1
    exact h1.le
  have hpow : (E.map (f.prodMap f)).powerset =
      E.powerset.map ⟨fun s => s.map (f.prodMap f), Finset.map_injective _⟩ := by
    ext t
    rw [Finset.mem_powerset, Finset.subset_map_iff, Finset.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, Finset.mem_powerset.2 hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, Finset.mem_powerset.1 hu, rfl⟩
  unfold kappaS
  rw [hpow, Finset.sum_map]
  refine Finset.sum_congr rfl fun E' hE' => ?_
  simp only [Function.Embedding.coeFn_mk, Finset.card_map]
  congr 1
  congr 1
  funext t
  exact hc E' (Finset.mem_powerset.1 hE') t

end SSMPolyAux

open SSMPolyAux in
theorem polyB_holds : PolyB := by
  intro hDec hSup hSm hInv hEmb n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, by simp, fun d _ => ?_⟩
    simp [mS_zero]
  have hP : ∀ k, ∀ F ∈ tpl n k, ∃ P : Polynomial ℝ, 2 * P.natDegree ≤ n ∧ ∀ d : ℕ, 1 ≤ d →
      Tendsto (fun w => ((Finset.univ.filter fun f : Fin k → cube d w =>
          Function.Injective f ∧ ∀ e ∈ F, Adj (f e.1 : Site d) (f e.2)).card : ℝ) / (w : ℝ) ^ d)
        atTop (𝓝 (P.eval (d : ℝ))) := by
    intro k F hF
    obtain ⟨_, hne, hod, hst, hv, hc⟩ := Finset.mem_filter.1 hF
    obtain ⟨P, hdeg, hlim⟩ := hEmb k F hne hod hst hv
    exact ⟨P, hdeg.trans hc, hlim⟩
  choose! P hdeg hlim using hP
  refine ⟨∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
    Polynomial.C (kappaS n F / k.factorial) * P k F, ?_, fun d hd => ?_⟩
  · have : (∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
        Polynomial.C (kappaS n F / k.factorial) * P k F).natDegree ≤ n / 2 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun F hF => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have := hdeg k F hF
      omega
    omega
  have key : ∀ w, mS d (cube d w) n
      = (∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k, kappaS n F / k.factorial *
          ((Finset.univ.filter fun f : Fin k → cube d w =>
            Function.Injective f ∧ ∀ e ∈ F, Adj (f e.1 : Site d) (f e.2)).card : ℝ))
        / (2 * (d : ℝ)) ^ n := by
    intro w
    set A := Finset.univ.filter fun e : cube d w × cube d w => Adj (e.1 : Site d) e.2 with hA
    have hAne : ∀ e ∈ A, e.1 ≠ e.2 := by
      intro e he h
      have := (Finset.mem_filter.1 he).2
      rw [h] at this
      simp [Adj] at this
    rw [hDec d hd (cube d w) n hn, ← hA]
    congr 1
    set G := (A.powerset).filter fun E => E.Nonempty ∧ StrongE E ∧ E.card ≤ n with hG
    have h1 : ∑ E ∈ A.powerset, kappaS n E = ∑ E ∈ G, kappaS n E := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun E hE hnG => ?_).symm
      rcases Finset.eq_empty_or_nonempty E with rfl | hne
      · exact kappaS_empty hn
      have hod : OffDiag E := fun e he => hAne e (Finset.mem_powerset.1 hE he)
      refine kappaS_supp hSup hSm hn E hod hne ?_
      by_contra h
      rw [not_or, not_not, not_lt] at h
      exact hnG (Finset.mem_filter.2 ⟨hE, hne, h.1, h.2⟩)
    have h2 : ∀ E ∈ G, (verts E).card ∈ Finset.range (n + 1) := by
      intro E hE
      obtain ⟨hE1, _, hst, hc⟩ := Finset.mem_filter.1 hE
      have hod : OffDiag E := fun e he => hAne e (Finset.mem_powerset.1 hE1 he)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le ((card_verts_le hod hst).trans hc))
    rw [h1, ← Finset.sum_fiberwise_of_maps_to h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 := sum_good A hAne n k (kappaS n) (kappaS n) (fun f hf F _ => by
      have h := kappaS_map hInv ⟨f, hf⟩ n F
      rwa [Finset.map_eq_image] at h)
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h4 : ∀ F : Finset (Fin k × Fin k), maps A F
        = Finset.univ.filter fun f : Fin k → cube d w =>
            Function.Injective f ∧ ∀ e ∈ F, Adj (f e.1 : Site d) (f e.2) := by
      intro F
      ext f
      simp [maps, hA]
    have h5 : ∑ E ∈ good A n k, kappaS n E
        = (∑ F ∈ tpl n k, ((maps A F).card : ℝ) * kappaS n F) / k.factorial := by
      rw [eq_div_iff hk, mul_comm]
      exact h3
    change ∑ E ∈ good A n k, kappaS n E = _
    rw [h5, Finset.sum_div]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [h4]
    ring
  have hlimit : Tendsto (fun w => (∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
      kappaS n F / k.factorial * (((Finset.univ.filter fun f : Fin k → cube d w =>
        Function.Injective f ∧ ∀ e ∈ F, Adj (f e.1 : Site d) (f e.2)).card : ℝ) / (w : ℝ) ^ d))
        / (2 * (d : ℝ)) ^ n) atTop
      (𝓝 ((∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
        kappaS n F / k.factorial * (P k F).eval (d : ℝ)) / (2 * (d : ℝ)) ^ n)) := by
    refine Tendsto.div_const (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun F hF => ?_) _
    exact (hlim k F hF d hd).const_mul _
  have e : (∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
      Polynomial.C (kappaS n F / k.factorial) * P k F).eval (d : ℝ)
      = ∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
        kappaS n F / k.factorial * (P k F).eval (d : ℝ) := by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [e]
  refine hlimit.congr fun w => ?_
  rw [key w, div_right_comm]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun F _ => by ring

end ArwHighDim
