/-
Basic properties of the quantities `μ` and `μ*`: duality between `μ*` and `μ`, invariance of `μ`
under translations, subadditivity of `μ` in the set. The parameter `s` is
treated in `MuTranslate`.

Proves muStar_eq_mu.
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.volume_slopes_eq_sum

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-! ### Duality -/

/-- The operator `T` commutes with the change of sign. -/
private lemma muBasics_T_neg (f : Pt d → ℤ) (z : Pt d) : T (fun w => -f w) z = -T f z := by
  simp only [T, nbr, ← neg_add, Finset.sum_neg_distrib]
  ring

/-- The quadratic function of `-M` and `-h` is the negative of that of `M` and `h`. -/
private lemma muBasics_quadQ_neg (M : SymMat d) (h : ℝ) (z : Pt d) :
    quadQ (negS M) (-h) z = -quadQ M h z := by
  simp only [quadQ, negS, Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- `f` is a supersolution for `ζ` if and only if `-f` is a subsolution for `2d - ζ`. -/
private lemma muBasics_supersol_iff (A : Finset (Pt d)) (ζ f : Pt d → ℤ) :
    Supersol A ζ f ↔ Subsol A (fun z => 2 * (d : ℤ) - ζ z) (fun z => -f z) := by
  simp only [Supersol, Subsol, muBasics_T_neg]
  refine forall₂_congr fun _ _ => ?_
  constructor <;> intro hz <;> linarith

/-- Lemma mu (i): `μ*` is `μ` for `2d - ζ`, `-M`, `-h` and `-s`. -/
theorem muStar_eq_mu (A : Finset (Pt d)) (ζ : Pt d → ℤ) (M : SymMat d) (h s : ℝ) :
    muStar A ζ M h s = mu A (fun z => 2 * (d : ℤ) - ζ z) (negS M) (-h) (-s) := by
  have hfun : ∀ (a : ℤ) (z : Pt d), -((a : ℝ) - quadQ M h z + s * quadP z) =
      ((-a : ℤ) : ℝ) - quadQ (negS M) (-h) z + -s * quadP z := by
    intro a z
    rw [muBasics_quadQ_neg]
    push_cast
    ring
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    simp only [hfun]
    exact le_iSup₂ (f := fun (g : Pt d → ℤ) (_ : Subsol A (fun z => 2 * (d : ℤ) - ζ z) g) =>
      volume (slopes (fun z => (g z : ℝ) - quadQ (negS M) (-h) z + -s * quadP z) A))
      (fun z => -f z) ((muBasics_supersol_iff A ζ f).1 hf)
  · refine iSup₂_le fun g hg => ?_
    have hf : Supersol A ζ (fun z => -g z) :=
      (muBasics_supersol_iff A ζ _).2 (by simpa only [neg_neg] using hg)
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (f : Pt d → ℤ) (_ : Supersol A ζ f) =>
      volume (slopes (fun z => -((f z : ℝ) - quadQ M h z + s * quadP z)) A)) (fun z => -g z) hf)
    simp only [hfun, neg_neg]

/-! ### Translations -/

/-- The sum over the neighbours commutes with a translation. -/
private lemma muBasics_nbr_comp_add (f : Pt d → ℤ) (t : ℤ) (a b : Site d) :
    nbr (fun x => f (t, x + a)) b = nbr (fun x => f (t, x)) (b + a) := by
  simp only [nbr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_right_comm b (unit i) a, sub_add_eq_add_sub b (unit i) a]

/-- The operator `T` commutes with a translation. -/
private lemma muBasics_T_comp_add (f : Pt d → ℤ) (y z : Pt d) :
    T (fun w => f (w + y)) z = T f (z + y) := by
  have e : ∀ x : Site d, ((z.1 - 1, x) + y : Pt d) = ((z + y).1 - 1, x + y.2) := fun x =>
    Prod.ext (show z.1 - 1 + y.1 = z.1 + y.1 - 1 by ring) rfl
  (simp only [T, e, muBasics_nbr_comp_add]; rfl)

/-- A translation maps the subsolutions in `A` onto the subsolutions in the translate of `A`. -/
private lemma muBasics_subsol_translate (A : Finset (Pt d)) (ζ f : Pt d → ℤ) (y : Pt d) :
    Subsol (A.image (· + y)) ζ f ↔ Subsol A (shift y ζ) (fun z => f (z + y)) := by
  simp only [Subsol, Finset.forall_mem_image, muBasics_T_comp_add, shift]

/-- The parents of a translated point are the translated parents. -/
private lemma muBasics_parents_add (a y : Pt d) : parents (a + y) = (parents a).image (· + y) := by
  have e0 : ((a.1 - 1, a.2) + y : Pt d) = ((a + y).1 - 1, (a + y).2) :=
    Prod.ext (show a.1 - 1 + y.1 = a.1 + y.1 - 1 by ring) rfl
  have e1 : ∀ i, ((a.1 - 1, a.2 + unit i) + y : Pt d) = ((a + y).1 - 1, (a + y).2 + unit i) :=
    fun i => Prod.ext (show a.1 - 1 + y.1 = a.1 + y.1 - 1 by ring)
      (show a.2 + unit i + y.2 = a.2 + y.2 + unit i by abel)
  have e2 : ∀ i, ((a.1 - 1, a.2 - unit i) + y : Pt d) = ((a + y).1 - 1, (a + y).2 - unit i) :=
    fun i => Prod.ext (show a.1 - 1 + y.1 = a.1 + y.1 - 1 by ring)
      (show a.2 - unit i + y.2 = a.2 + y.2 - unit i by abel)
  simp only [parents, Finset.image_insert, Finset.biUnion_image, Finset.image_singleton, e0, e1, e2]

/-- The closure of a translated set is the translated closure. -/
private lemma muBasics_clos_image (A : Finset (Pt d)) (y : Pt d) :
    clos (A.image (· + y)) = (clos A).image (· + y) := by
  simp only [clos, Finset.image_union, Finset.image_biUnion, Finset.biUnion_image,
    muBasics_parents_add]

private lemma muBasics_toRd_add (a b : Site d) : toRd (a + b) = toRd a + toRd b := by
  simp only [toRd]
  rw [← WithLp.toLp_add]
  congr 1
  funext i
  simp

/-- The slopes at a translated point of the translated set are the slopes of the translated
function, up to the shear `(p, λ) ↦ (p, λ + p · w)`. -/
private lemma muBasics_slopeAt_translate (u v : Pt d → ℝ) (A : Finset (Pt d)) (y z : Pt d)
    (hv : ∀ w, u (w + y) = v w) :
    slopeAt u (z + y) (A.image (· + y)) =
      (fun p : Rd d × ℝ => (p.1, p.2 + inner ℝ p.1 (toRd y.2))) ⁻¹' slopeAt v z A := by
  ext ⟨p, l⟩
  simp only [slopeAt, Set.mem_ofPred_eq, Set.mem_preimage, muBasics_clos_image,
    Finset.forall_mem_image, Prod.fst_add, Prod.snd_add, muBasics_toRd_add, inner_add_right,
    add_lt_add_iff_right, add_left_inj, hv]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx ht => by linarith [h1 hx ht], by linarith,
      fun x hx ht => by linarith [h3 hx ht]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx ht => by linarith [h1 x hx ht], by linarith,
      fun x hx ht => by linarith [h3 x hx ht]⟩

private lemma muBasics_slopes_translate (u v : Pt d → ℝ) (A : Finset (Pt d)) (y : Pt d)
    (hv : ∀ w, u (w + y) = v w) :
    slopes u (A.image (· + y)) =
      (fun p : Rd d × ℝ => (p.1, p.2 + inner ℝ p.1 (toRd y.2))) ⁻¹' slopes v A := by
  simp only [slopes, Finset.set_biUnion_finset_image,
    fun z => muBasics_slopeAt_translate u v A y z hv, Set.preimage_iUnion₂]

/-- The shear `(p, λ) ↦ (p, λ + p · a)` preserves the Lebesgue measure. -/
private lemma muBasics_volume_preimage_shear (a : Rd d) (E : Set (Rd d × ℝ)) :
    volume ((fun p : Rd d × ℝ => (p.1, p.2 + inner ℝ p.1 a)) ⁻¹' E) = volume E := by
  have hm : Measurable (fun p : Rd d × ℝ => p.2 + inner ℝ p.1 a) :=
    (continuous_snd.add (continuous_fst.inner continuous_const)).measurable
  have hm' : Measurable (fun p : Rd d × ℝ => p.2 - inner ℝ p.1 a) :=
    (continuous_snd.sub (continuous_fst.inner continuous_const)).measurable
  have hS : MeasurePreserving (fun p : Rd d × ℝ => (p.1, p.2 + inner ℝ p.1 a))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun p l => l + inner ℝ p a) hm
      (ae_of_all _ fun p => (measurePreserving_add_right volume (inner ℝ p a)).map_eq)
  have hsurj : Function.Surjective (fun p : Rd d × ℝ => (p.1, p.2 + inner ℝ p.1 a)) :=
    fun p => ⟨(p.1, p.2 - inner ℝ p.1 a), by simp⟩
  have he : MeasurableEmbedding (fun p : Rd d × ℝ => (p.1, p.2 + inner ℝ p.1 a)) :=
    MeasurableEmbedding.of_measurable_inverse (g := fun p : Rd d × ℝ => (p.1, p.2 - inner ℝ p.1 a))
      (measurable_fst.prodMk hm) (by rw [hsurj.range_eq]; exact MeasurableSet.univ)
      (measurable_fst.prodMk hm') (fun p => by simp)
  rw [Measure.volume_eq_prod]
  exact hS.measure_preimage_emb he E

/-- Expansion of the quadratic form at a sum. -/
private lemma muBasics_quad_add (N : Matrix (Fin d) (Fin d) ℝ) (hN : ∀ i j, N j i = N i j)
    (a b : Fin d → ℝ) :
    (1 / 2) * (∑ i, ∑ j, (a i + b i) * N i j * (a j + b j)) =
      (1 / 2) * (∑ i, ∑ j, a i * N i j * a j) + ∑ i, (∑ j, N i j * b j) * a i +
        (1 / 2) * (∑ i, ∑ j, b i * N i j * b j) := by
  have hsym : ∑ i, ∑ j, b i * N i j * a j = ∑ i, ∑ j, a i * N i j * b j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hN]
    ring
  have h1 : ∑ i, (∑ j, N i j * b j) * a i = ∑ i, ∑ j, a i * N i j * b j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, (a i + b i) * N i j * (a j + b j) =
      (∑ i, ∑ j, a i * N i j * a j) + (∑ i, ∑ j, a i * N i j * b j) +
        (∑ i, ∑ j, b i * N i j * a j) + ∑ i, ∑ j, b i * N i j * b j := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h1, hsym]
  ring

private lemma muBasics_quadQ_add (M : SymMat d) (h : ℝ) (w y : Pt d) :
    quadQ M h (w + y) = quadQ M h w + ∑ i, (∑ j, M.1 i j * (y.2 j : ℝ)) * (w.2 i : ℝ) +
      quadQ M h y := by
  have := muBasics_quad_add M.1 (fun i j => M.2.apply i j) (fun i => (w.2 i : ℝ))
    (fun i => (y.2 i : ℝ))
  simp only [quadQ, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add]
  linear_combination this

private lemma muBasics_quadP_add (w y : Pt d) :
    quadP (w + y) = quadP w + ∑ i, (y.2 i : ℝ) * (w.2 i : ℝ) + quadP y := by
  have : ∑ i, ((w.2 i : ℝ) + (y.2 i : ℝ)) ^ 2 =
      ∑ i, (w.2 i : ℝ) ^ 2 + 2 * ∑ i, (y.2 i : ℝ) * (w.2 i : ℝ) + ∑ i, (y.2 i : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [quadP, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add]
  linear_combination (1 / 2 : ℝ) * this

private lemma muBasics_inner_toLp (c : Fin d → ℝ) (x : Site d) :
    inner ℝ (WithLp.toLp 2 c : Rd d) (toRd x) = ∑ i, c i * (x i : ℝ) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [toRd, mul_comm]

/-- After a translation of the variable, `f - Q_{M,h} + sP` changes by an affine function of the
space variable. -/
private lemma muBasics_affine_shift (f : Pt d → ℤ) (M : SymMat d) (h s : ℝ) (y w : Pt d) :
    (f (w + y) : ℝ) - quadQ M h (w + y) + s * quadP (w + y) =
      ((f (w + y) : ℝ) - quadQ M h w + s * quadP w) +
        (inner ℝ (WithLp.toLp 2 (fun i => s * (y.2 i : ℝ) - ∑ j, M.1 i j * (y.2 j : ℝ)) : Rd d)
          (toRd w.2) + (s * quadP y - quadQ M h y)) := by
  rw [muBasics_inner_toLp, muBasics_quadQ_add, muBasics_quadP_add]
  have : ∑ i, (s * (y.2 i : ℝ) - ∑ j, M.1 i j * (y.2 j : ℝ)) * (w.2 i : ℝ) =
      s * ∑ i, (y.2 i : ℝ) * (w.2 i : ℝ) - ∑ i, (∑ j, M.1 i j * (y.2 j : ℝ)) * (w.2 i : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

/-- The measure of the slopes does not change under the translation of the set and the
function. -/
private lemma muBasics_volume_slopes_translate
    (h_slopeAt_add_affine : type_of% @DirectedSandpile.slopeAt_add_affine)
    (f : Pt d → ℤ) (M : SymMat d) (h s : ℝ) (A : Finset (Pt d)) (y : Pt d) :
    volume (slopes (fun z => (f z : ℝ) - quadQ M h z + s * quadP z) (A.image (· + y))) =
      volume (slopes (fun z => (f (z + y) : ℝ) - quadQ M h z + s * quadP z) A) := by
  rw [muBasics_slopes_translate (fun z => (f z : ℝ) - quadQ M h z + s * quadP z) _ A y
    (muBasics_affine_shift f M h s y), muBasics_volume_preimage_shear]
  have : (volume : Measure (Rd d × ℝ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  simp only [slopes, h_slopeAt_add_affine, ← Set.image_iUnion₂]
  rw [Set.image_add_right, measure_preimage_add_right]

/-- Lemma mu (ii): `μ` is invariant under translations. -/
theorem mu_translate_of (h_slopeAt_add_affine : type_of% @DirectedSandpile.slopeAt_add_affine)
    (A : Finset (Pt d)) (ζ : Pt d → ℤ) (M : SymMat d) (h s : ℝ) (y : Pt d) :
    mu (A.image (· + y)) ζ M h s = mu A (shift y ζ) M h s := by
  have hvol := fun f : Pt d → ℤ =>
    muBasics_volume_slopes_translate h_slopeAt_add_affine f M h s A y
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    rw [hvol f]
    exact le_iSup₂ (f := fun (g : Pt d → ℤ) (_ : Subsol A (shift y ζ) g) =>
      volume (slopes (fun z => (g z : ℝ) - quadQ M h z + s * quadP z) A))
      (fun z => f (z + y)) ((muBasics_subsol_translate A ζ f y).1 hf)
  · refine iSup₂_le fun g hg => ?_
    have hf : Subsol (A.image (· + y)) ζ (fun w => g (w - y)) :=
      (muBasics_subsol_translate A ζ _ y).2 (by simpa only [add_sub_cancel_right] using hg)
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (f : Pt d → ℤ)
      (_ : Subsol (A.image (· + y)) ζ f) =>
      volume (slopes (fun z => (f z : ℝ) - quadQ M h z + s * quadP z) (A.image (· + y))))
      (fun w => g (w - y)) hf)
    simp only [hvol, add_sub_cancel_right]

/-! ### Subadditivity -/

/-- Lemma mu (iii): `μ` is subadditive in the set. -/
theorem mu_union_le_of (h_slopes_restrict : type_of% @DirectedSandpile.slopes_restrict)
    (A B : Finset (Pt d)) (ζ : Pt d → ℤ) (M : SymMat d) (h s : ℝ) :
    mu (A ∪ B) ζ M h s ≤ mu A ζ M h s + mu B ζ M h s := by
  refine iSup₂_le fun f hf => ?_
  refine le_trans (h_slopes_restrict (fun z => (f z : ℝ) - quadQ M h z + s * quadP z) A B).2
    (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun (g : Pt d → ℤ) (_ : Subsol A ζ g) =>
      volume (slopes (fun z => (g z : ℝ) - quadQ M h z + s * quadP z) A)) f
      (fun z hz => hf z (Finset.mem_union_left B hz))
  · exact le_iSup₂ (f := fun (g : Pt d → ℤ) (_ : Subsol B ζ g) =>
      volume (slopes (fun z => (g z : ℝ) - quadQ M h z + s * quadP z) B)) f
      (fun z hz => hf z (Finset.mem_union_right A hz))

/-! ### The parameter `s` -/

end DirectedSandpile
