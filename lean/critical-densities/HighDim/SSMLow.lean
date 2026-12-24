/-
The coefficients of degree at most four of the stochastic sandpile: the piece `LowB`. Up to
degree four only the edge, the two-edge path and the oriented square contribute, and their copies
in large cubes are counted as for activated random walk.
-/
import HighDim.SSMPieces
import HighDim.LowFrom

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- The logarithm of the probability, as a function of the weight on the edges. -/
private theorem lowb_empty_coef {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (hn : 1 ≤ n)
    (t : ℝ) :
    coef (fun y => Real.log (Phic ssmSite n (ind (∅ : Finset (V × V)) y) t)) n = 0 := by
  have h : (fun y => Real.log (Phic ssmSite n (ind (∅ : Finset (V × V)) y) t))
      = fun _ => Real.log (Phic ssmSite n (ind (∅ : Finset (V × V)) 0) t) := by
    funext y
    have e : ∀ z : ℝ, ind (∅ : Finset (V × V)) z = 0 := fun z => by
      ext i j
      simp [ind]
    rw [e, e]
  unfold coef
  rw [h, iteratedDerivWithin_const, ite_eq_right (by omega), zero_div]

private theorem lowb_empty {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) :
    kappaS n (∅ : Finset (V × V)) = 0 := by
  unfold kappaS
  rw [Finset.powerset_empty, Finset.sum_singleton]
  simp only [lowb_empty_coef hn, deriv_const, mul_zero]

private theorem lowb_vanish (hsupp : SupportGen) (hsm : SmoothSSM)
    {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) (E : Finset (V × V))
    (hoff : OffDiag E) (hne : E.Nonempty) (h : ¬ StrongE E ∨ n < E.card) :
    kappaS n E = 0 := by
  have hS := hsupp ssmSite hsm V n
  have hdiff : ∀ E' : Finset (V × V),
      DifferentiableAt ℝ (fun t => coef (fun y => Real.log (Phic ssmSite n (ind E' y) t)) n) 0 :=
    fun E' => (hS E' hn).1
  have hz := (hS E hn).2 hoff hne h
  have e : kappaS n E = deriv (fun t => ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) *
      coef (fun y => Real.log (Phic ssmSite n (ind E' y) t)) n) 0 := by
    rw [deriv_fun_sum fun E' _ => (hdiff E').const_mul _]
    exact Finset.sum_congr rfl fun E' _ => (deriv_const_mul_field _).symm
  rw [e, funext hz, deriv_const]

/-- Sites which carry no edge do not change the coefficient. -/
private theorem lowb_inv (hinv : InvarianceB) {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (f : V ↪ W) (n : ℕ) (E : Finset (V × V)) :
    kappaS n (E.map (f.prodMap f)) = kappaS n E := by
  have hcoef : ∀ (E' : Finset (V × V)) (t : ℝ),
      coef (fun y => Real.log (Phic ssmSite n (ind (E'.map (f.prodMap f)) y) t)) n
        = coef (fun y => Real.log (Phic ssmSite n (ind E' y) t)) n := by
    intro E' t
    set y1 : ℝ := 1 / ((Fintype.card V : ℝ) + 1) with hy1
    have hN : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
    have hy10 : 0 < y1 := by positivity
    have hPQ : ∀ y ∈ Set.Icc (0 : ℝ) y1,
        Real.log (Phic ssmSite n (ind (E'.map (f.prodMap f)) y) t)
          = Real.log (Phic ssmSite n (ind E' y) t) := by
      intro y hy
      have hsub : Sub (ind E' y) := by
        refine sub_ind E' y hy.1 ?_
        have h1 := hy.2
        rw [hy1, le_div_iff₀ hN] at h1
        nlinarith [hy.1]
      rw [hinv ssmSite V W f n E' y t hsub]
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y1 := ⟨le_rfl, hy10.le⟩
    have heq : (fun y => Real.log (Phic ssmSite n (ind (E'.map (f.prodMap f)) y) t))
        =ᶠ[𝓝[Set.Ici 0] 0] fun y => Real.log (Phic ssmSite n (ind E' y) t) := by
      filter_upwards [Icc_mem_nhdsGE hy10] with y hy
      exact hPQ y hy
    unfold coef
    rw [heq.iteratedDerivWithin_eq (hPQ 0 h0mem)]
  unfold kappaS
  have hpow : (E.map (f.prodMap f)).powerset
      = E.powerset.map (Finset.mapEmbedding (f.prodMap f)).toEmbedding := by
    ext F
    simp only [Finset.mem_powerset, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    rw [Finset.subset_map_iff]
    exact exists_congr fun u => and_congr_right' eq_comm
  rw [hpow, Finset.sum_map]
  refine Finset.sum_congr rfl fun E' _ => ?_
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map, hcoef]

private theorem lowb_images (hinv : InvarianceB) (n : ℕ) {k d : ℕ} {P : Finset (Fin k × Fin k)}
    {V : Finset (Site d)} {E : Finset (V × V)} (hE : E ∈ Low.images P V) :
    kappaS n E = kappaS n P := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hE
  have h := lowb_inv hinv ⟨f, (Low.mem_copies.mp hf).1⟩ n P
  rw [Finset.map_eq_image] at h
  exact h

private theorem lowb_zero (d : ℕ) (V : Finset (Site d)) : mS d V 0 = 0 := by
  have h : pcoef ssmSite 0 d V 0 = fun _ => 0 := by
    funext t
    have e : (0 : ℝ) • walkM d V = ind (∅ : Finset (V × V)) 0 := by
      ext i j
      simp [ind]
    have hsub : Sub (ind (∅ : Finset (V × V)) (0 : ℝ)) :=
      sub_ind _ 0 le_rfl (by simp)
    have hP : Phic ssmSite 0 (ind (∅ : Finset (V × V)) 0) t = 1 := by
      rw [cycle_Phic_poly ssmSite (∅ : Finset (V × V)) 0 t hsub]
      have hspec : IsEmpty (Spec V 0) := ⟨fun S => by
        have h1 := S.2.card_le
        have h2 := S.2.nonempty.card_pos
        omega⟩
      rw [Finset.univ_eq_empty, Finset.powerset_empty, Finset.sum_singleton]
      have hb : bitP ssmSite (∅ : Finset (Spec V 0)) t = 1 := by
        have : IsProbabilityMeasure (bitsT (V := V) ssmSite t) := by
          unfold bitsT; infer_instance
        simp [bitP]
      have hc : Consistent (∅ : Finset (Spec V 0)) ∧
          usedEdges (∅ : Finset (Spec V 0)) ⊆ (∅ : Finset (V × V)) := by
        constructor
        · intro a ha
          simp [slots] at ha
        · simp [usedEdges, slots]
      have hs : (slots (∅ : Finset (Spec V 0))).card = 0 := by simp [slots]
      rw [cycleCo, edgeWt, ite_eq_left hc, hb, hs, Finset.card_empty, pow_zero, pow_zero,
        one_mul, one_mul]
    unfold pcoef coef
    rw [iteratedDerivWithin_zero, Nat.factorial_zero, Nat.cast_one, div_one, e, hP, Real.log_one]
  rw [mS, h, deriv_const]

open Low in
theorem LowB_holds : LowB := by
  intro e2 e3 e4 eC hdec hsupp hsm hinv
  refine ⟨kappaS 4 P2, fun d hd => ?_⟩
  have o2 : OffDiag P2 := by unfold OffDiag; decide
  have o3 : OffDiag P3 := by unfold OffDiag; decide
  have o4 : OffDiag P4 := by unfold OffDiag; decide
  have n2 : P2.Nonempty := by decide
  have n3 : P3.Nonempty := by decide
  have n4 : P4.Nonempty := by decide
  -- the limit of degree between one and four
  have main : ∀ n, 1 ≤ n → n ≤ 4 →
      Tendsto (fun w => mS d (cube d w) n / (w : ℝ) ^ d) atTop
        (𝓝 (((d : ℝ) * kappaS n P2 + (d : ℝ) * (2 * d - 1) * kappaS n P3
          + (d : ℝ) * (d - 1) * kappaS n P4) / (2 * (d : ℝ)) ^ n)) := by
    intro n hn1 hn4
    have hsum : ∀ w, mS d (cube d w) n
        = (((images P2 (cube d w)).card : ℝ) * kappaS n P2
          + ((images P3 (cube d w)).card : ℝ) * kappaS n P3
          + ((images P4 (cube d w)).card : ℝ) * kappaS n P4) / (2 * (d : ℝ)) ^ n := by
      intro w
      rw [hdec d hd (cube d w) n hn1]
      congr 1
      set V := cube d w with hV
      have h23 : Disjoint (images P2 V) (images P3 V) := by
        rw [Finset.disjoint_left]
        intro E h2 h3
        exact absurd ((card_of_images h2).symm.trans (card_of_images h3)) (by decide)
      have h24 : Disjoint (images P2 V) (images P4 V) := by
        rw [Finset.disjoint_left]
        intro E h2 h4
        exact absurd ((card_of_images h2).symm.trans (card_of_images h4)) (by decide)
      have h234 : Disjoint (images P2 V ∪ images P3 V) (images P4 V) :=
        Finset.disjoint_union_left.mpr ⟨h24, disjoint_three_four V⟩
      have hsub : images P2 V ∪ images P3 V ∪ images P4 V ⊆
          (Finset.univ.filter fun e : V × V => Adj (e.1 : Site d) e.2).powerset := by
        intro E hE
        have hadj : ∀ e ∈ E, Adj (e.1 : Site d) e.2 := by
          rcases Finset.mem_union.mp hE with h | h
          · rcases Finset.mem_union.mp h with h | h
            · exact adj_of_images h
            · exact adj_of_images h
          · exact adj_of_images h
        exact Finset.mem_powerset.mpr fun e he =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj e he⟩
      rw [← Finset.sum_subset hsub, Finset.sum_union h234, Finset.sum_union h23,
        Finset.sum_congr rfl fun E hE => lowb_images hinv n hE,
        Finset.sum_congr rfl fun E hE => lowb_images hinv n hE,
        Finset.sum_congr rfl fun E hE => lowb_images hinv n hE]
      · simp only [Finset.sum_const, nsmul_eq_mul]
      intro E hE hnot
      by_contra hk
      have hadj : ∀ e ∈ E, Adj (e.1 : Site d) e.2 := fun e he =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hE he)).2
      have hne : E.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        exact hk (lowb_empty hn1)
      have hoff : OffDiag E := fun e he h =>
        adj_ne (hadj e he) (congrArg Subtype.val h)
      have hstrong : StrongE E := by
        by_contra h
        exact hk (lowb_vanish hsupp hsm hn1 E hoff hne (Or.inl h))
      have hcard : E.card ≤ 4 := by
        by_contra h
        exact hk (lowb_vanish hsupp hsm hn1 E hoff hne (Or.inr (by omega)))
      refine hnot ?_
      rcases classify hadj hstrong hcard hne with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
    have h := ((((tendsto_two (d := d)).mul_const (kappaS n P2)).add
      ((tendsto_three (d := d)).mul_const (kappaS n P3))).add
      ((tendsto_four hd).mul_const (kappaS n P4))).div_const ((2 * (d : ℝ)) ^ n)
    refine h.congr fun w => ?_
    rw [hsum w]
    ring
  have vanish : ∀ (k : ℕ) (P : Finset (Fin k × Fin k)) (n : ℕ), 1 ≤ n → OffDiag P → P.Nonempty →
      n < P.card → kappaS n P = 0 :=
    fun k P n hn hP hne h => lowb_vanish hsupp hsm hn P hP hne (Or.inr h)
  change kappaS 2 P2 = 1 at e2
  change kappaS 3 P2 = -1 at e3
  change kappaS 4 P3 = 1 at e4
  change kappaS 4 P4 = 2 at eC
  have z3 : ∀ n, 1 ≤ n → n < 4 → kappaS n P3 = 0 := fun n hn1 hn =>
    vanish 3 P3 n hn1 o3 n3 (lt_of_lt_of_le hn (by decide))
  have z4 : ∀ n, 1 ≤ n → n < 4 → kappaS n P4 = 0 := fun n hn1 hn =>
    vanish 4 P4 n hn1 o4 n4 (lt_of_lt_of_le hn (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [lowb_zero, zero_div]
    exact tendsto_const_nhds
  · have h := main 1 le_rfl (by omega)
    rw [vanish 2 P2 1 le_rfl o2 n2 (by decide), z3 1 le_rfl (by omega),
      z4 1 le_rfl (by omega)] at h
    simpa using h
  · have h := main 2 (by omega) (by omega)
    rw [e2, z3 2 (by omega) (by omega), z4 2 (by omega) (by omega)] at h
    convert h using 2
    ring
  · have h := main 3 (by omega) (by omega)
    rw [e3, z3 3 (by omega) (by omega), z4 3 (by omega) (by omega)] at h
    convert h using 2
    ring
  · have h := main 4 (by omega) le_rfl
    rw [e4, eC] at h
    convert h using 2
    ring

end ArwHighDim
