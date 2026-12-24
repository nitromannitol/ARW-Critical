/-
`l:force` (`localization.tex` l.568-595): after the addition some projection in the ball of
side `r^(d+2)` has mass at least `r^(-3(d+2))`. Otherwise one added particle has almost the same
effect at all sites of the middle half of the ball, so that the sleepers gained in far cubes can
be counted together, and there are more of them than particles added.
-/
import Localization.Pieces
import ArwDensity.Invisible
import ArwMonotonicity.ConeIncrease
import ArwMonotonicity.Sampling
import ArwMonotonicity.Coupling

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity Filter
open scoped NNReal ENNReal Classical Topology

namespace ArwLocalization

variable {d : ℕ} {lam : ℝ} {V : Finset (Site d)}

/-! ### A measure of the cone reads the stable states -/

private lemma cone_mono {μ : Fn d V} (hμ : InCone (net d lam V) Finset.univ μ) {f g : Conf V → ℝ}
    (h : ∀ η, StableOn Finset.univ η → f η ≤ g η) : μ f ≤ μ g := by
  have h1 : 0 ≤ μ (g - f) := hμ.nonneg _ fun η hs => by
    simpa using h η hs
  have h2 := (IsLinearMap.mk' μ hμ.lin).map_sub g f
  simp only [IsLinearMap.mk'_apply] at h2
  linarith

private lemma cone_congr {μ : Fn d V} (hμ : InCone (net d lam V) Finset.univ μ)
    {f g : Conf V → ℝ} (h : ∀ η, StableOn Finset.univ η → f η = g η) : μ f = μ g :=
  le_antisymm (cone_mono hμ fun η hs => (h η hs).le) (cone_mono hμ fun η hs => (h η hs).ge)

private lemma cone_const {μ : Fn d V} (hμ : InCone (net d lam V) Finset.univ μ)
    (h1 : μ (fun _ => 1) = 1) (c : ℝ) : μ (fun _ => c) = c := by
  have e : (fun _ : Conf V => c) = c • fun _ => (1 : ℝ) := by
    funext; simp
  rw [e, hμ.lin.map_smul, h1, smul_eq_mul, mul_one]

private lemma cone_abs {μ : Fn d V} (hμ : InCone (net d lam V) Finset.univ μ)
    (h1 : μ (fun _ => 1) = 1) {f : Conf V → ℝ} {c : ℝ} (h : ∀ η, |f η| ≤ c) : |μ f| ≤ c := by
  rw [abs_le]
  exact ⟨(cone_const hμ h1 (-c)).ge.trans (cone_mono hμ fun η _ => (abs_le.1 (h η)).1),
    (cone_mono hμ fun η _ => (abs_le.1 (h η)).2).trans_eq (cone_const hμ h1 c)⟩

private lemma cone_sum {μ : Fn d V} (hμ : InCone (net d lam V) Finset.univ μ) {ι : Type*}
    (s : Finset ι) (f : ι → Conf V → ℝ) : μ (fun η => ∑ a ∈ s, f a η) = ∑ a ∈ s, μ (f a) := by
  have h := map_sum (IsLinearMap.mk' μ hμ.lin) f s
  simp only [IsLinearMap.mk'_apply] at h
  rw [← h]
  congr 1
  funext η
  rw [Finset.sum_apply]

/-! ### Single additions, which commute -/

/-- Add one active particle at `x` and stabilize, on functions. -/
private noncomputable def op (lam : ℝ) (x : V) (F : Conf V → ℝ) : Conf V → ℝ := fun η =>
  stab (net d lam V) Finset.univ F (addParticle η x)

/-- The additions at the sites of a list. -/
private noncomputable def opL (lam : ℝ) (l : List V) (F : Conf V → ℝ) : Conf V → ℝ :=
  l.foldr (op lam) F

private lemma addParticle_comm (η : Conf V) (x y : V) :
    addParticle (addParticle η x) y = addParticle (addParticle η y) x := by
  by_cases h : x = y
  · rw [h]
  · unfold addParticle
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h, Function.update_comm h]

private lemma op_comm (hN : Admissible (net d lam V)) (x y : V) (F : Conf V → ℝ) :
    op lam x (op lam y F) = op lam y (op lam x F) := by
  have h : ∀ (a b : V) (η : Conf V), op lam a (op lam b F) η
      = stab (net d lam V) Finset.univ F (addParticle (addParticle η a) b) := fun a b η =>
    (heldInput _ _ hN _ b F (addParticle η a)).symm
  funext η
  rw [h, h, addParticle_comm]

private lemma op_opL (hN : Admissible (net d lam V)) (x : V) (l : List V) (F : Conf V → ℝ) :
    op lam x (opL lam l F) = opL lam l (op lam x F) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    change op lam x (op lam y (opL lam l F)) = op lam y (opL lam l (op lam x F))
    rw [op_comm hN, ih]

private lemma stab_opL (hN : Admissible (net d lam V)) (l : List V) (F : Conf V → ℝ)
    (η : Conf V) : stab (net d lam V) Finset.univ (opL lam l F) η
      = stab (net d lam V) Finset.univ F (l.foldl addParticle η) := by
  induction l generalizing η with
  | nil => rfl
  | cons x l ih => exact (heldInput _ _ hN _ x (opL lam l F) η).symm.trans (ih _)

private lemma abs_op (hN : Admissible (net d lam V)) (x : V) {F : Conf V → ℝ} {c : ℝ}
    (h : ∀ η, |F η| ≤ c) (η : Conf V) : |op lam x F η| ≤ c := by
  rw [abs_le]
  exact ⟨(stab_const hN (-c) _).ge.trans (stab_mono hN (fun ζ _ => (abs_le.1 (h ζ)).1) _),
    (stab_mono hN (fun ζ _ => (abs_le.1 (h ζ)).2) _).trans_eq (stab_const hN c _)⟩

private lemma abs_opL (hN : Admissible (net d lam V)) (l : List V) {F : Conf V → ℝ} {c : ℝ}
    (h : ∀ η, |F η| ≤ c) : ∀ η, |opL lam l F η| ≤ c := by
  induction l with
  | nil => exact h
  | cons x l ih => exact abs_op hN x ih

private lemma cone_opL (hN : Admissible (net d lam V)) {μ : Fn d V}
    (hμ : InCone (net d lam V) Finset.univ μ) (l : List V) (F : Conf V → ℝ) :
    μ (opL lam l F)
      = μ (fun η => stab (net d lam V) Finset.univ F (l.foldl addParticle η)) :=
  cone_congr hμ fun η hs => by rw [← stab_opL hN, stab_of_stable hs]

private lemma foldl_add (l : List V) (hl : l.Nodup) (η : Conf V) (i : V) :
    l.foldl addParticle η i = if i ∈ l then arrive (η i) else η i := by
  induction l generalizing η with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2]
    by_cases hx : i = x
    · subst hx
      simp [hl.1, addParticle]
    · simp [hx, addParticle]

private lemma addAll_eq (hN : Admissible (net d lam V)) {μ : Fn d V}
    (hμ : InCone (net d lam V) Finset.univ μ) (D : Finset (Site d)) (l : List V) (hl : l.Nodup)
    (hD : ∀ i : V, i ∈ l ↔ (i : Site d) ∈ D) (F : Conf V → ℝ) :
    addAll d lam V D μ F = μ (opL lam l F) := by
  rw [cone_opL hN hμ]
  refine cone_congr hμ fun η _ => ?_
  have e : addOn d V D η = l.foldl addParticle η := by
    funext i
    rw [foldl_add l hl]
    simp only [addOn, hD]
  rw [e]

private lemma telescope (hN : Admissible (net d lam V)) (ξ : Fn d V) (e : ℝ) (P : List (V × V))
    (h : ∀ p ∈ P, ∀ G : Conf V → ℝ, (∀ η, |G η| ≤ 1) → |ξ (op lam p.1 G) - ξ (op lam p.2 G)| ≤ e)
    (F : Conf V → ℝ) (hF : ∀ η, |F η| ≤ 1) :
    |ξ (opL lam (P.map Prod.fst) F) - ξ (opL lam (P.map Prod.snd) F)| ≤ P.length * e := by
  induction P generalizing F with
  | nil => simp [opL]
  | cons p P ih =>
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (op lam p.1 F) (abs_op hN p.1 hF)
    have h2 := h p List.mem_cons_self (opL lam (P.map Prod.snd) F) (abs_opL hN _ hF)
    rw [← op_opL hN, ← op_opL hN] at h1
    change |ξ (op lam p.1 (opL lam (P.map Prod.fst) F))
      - ξ (op lam p.2 (opL lam (P.map Prod.snd) F))| ≤ _
    refine (abs_sub_le _ (ξ (op lam p.1 (opL lam (P.map Prod.snd) F))) _).trans
      ((add_le_add h1 h2).trans_eq ?_)
    push_cast [List.length_cons]
    ring

/-! ### The effect of one addition is almost harmonic in its site -/

/-- The mean over the neighbours of a function which vanishes outside `V` is the row of the
matrix. -/
private lemma nbr_mean_eq_row (i : V) (F : Site d → ℝ) (hF : ∀ y ∉ V, F y = 0) :
    (∑ e : Fin d × Bool, F (nbr (i : Site d) e)) / (2 * d)
      = ∑ j : V, (net d lam V).P i j * F j := by
  have inj : Function.Injective (nbr (i : Site d)) := by
    rintro ⟨k, a⟩ ⟨l, b⟩ h
    have hk := congrFun h k
    have hkl : k = l := by
      by_contra hne
      rw [nbr, nbr, Function.update_self, Function.update_of_ne hne] at hk
      cases a <;> simp at hk
    subst hkl
    rw [nbr, nbr, Function.update_self, Function.update_self] at hk
    cases a <;> cases b <;> simp at hk ⊢
  have img : (Finset.univ.image (nbr (i : Site d))).filter (· ∈ V)
      = V.filter (fun y => Adj (i : Site d) y) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e, rfl⟩, hy⟩
      exact ⟨hy, adj_nbr _ _⟩
    · rintro ⟨hy, ha⟩
      obtain ⟨e, he⟩ := exists_nbr_of_adj ha
      exact ⟨⟨e, he.symm⟩, hy⟩
  have h1 : ∑ e : Fin d × Bool, F (nbr (i : Site d) e)
      = ∑ y ∈ V.filter (fun y => Adj (i : Site d) y), F y := by
    rw [← img, Finset.sum_filter_of_ne (fun y _ hy => by_contra fun hv => hy (hF y hv)),
      Finset.sum_image fun a _ b _ h => inj h]
  have h2 : ∑ j : V, (net d lam V).P i j * F j
      = ∑ y ∈ V, (if Adj (i : Site d) y then 1 / (2 * (d : ℝ)) else 0) * F y :=
    Finset.sum_coe_sort V (fun y => (if Adj (i : Site d) y then 1 / (2 * (d : ℝ)) else 0) * F y)
  rw [h1, h2, Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  split <;> ring

private lemma qMass_nonneg {μ : Fn d V} (hμ : InCone (net d lam V) Finset.univ μ) (i : V) :
    0 ≤ qMass d lam V i μ :=
  hμ.proj i (Finset.mem_univ i) _ (fun _ _ _ => rfl) fun _ _ => zero_le_one

/-- A projection of a bounded function is small when the mass of the projection is. -/
private lemma abs_proj (hd : 1 ≤ d) (hlam : 0 < lam) (hC : ConeFacts) {μ : Fn d V}
    (hμ : InCone (net d lam V) Finset.univ μ) (i : V) (h : Conf V → ℝ) (c : ℝ)
    (hh : ∀ η, StableOn Finset.univ η → |h η| ≤ c) :
    |μ (proj (net d lam V) Finset.univ ∅ i h)| ≤ c * qMass d lam V i μ := by
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  have pos : ∀ s : ℝ, |s| ≤ 1 →
      0 ≤ c * qMass d lam V i μ + s * μ (proj (net d lam V) Finset.univ ∅ i h) := by
    intro s hs
    have lin : proj (net d lam V) Finset.univ ∅ i (fun η => c + s * h η)
        = c • proj (net d lam V) Finset.univ ∅ i (fun _ => 1)
          + s • proj (net d lam V) Finset.univ ∅ i h := by
      funext η
      have := proj_sum (R := Finset.univ) hN i (Finset.univ : Finset (Fin 2)) ![c, s]
        ![fun _ => (1 : ℝ), h] η
      simpa [Fin.sum_univ_two] using this
    have := ((hC d lam hd hlam V μ hμ i).1 (fun η => c + s * h η)
      (fun η ζ e => by rw [show η = ζ from funext fun j => e j (Finset.mem_univ j)])
      (fun η hst => by
        have : |s * h η| ≤ c := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hh η hst)
        linarith [(abs_le.1 this).1])).1
    rw [lin, hμ.lin.map_add, hμ.lin.map_smul, hμ.lin.map_smul] at this
    simpa [qMass] using this
  rw [abs_le]
  constructor
  · linarith [pos 1 (by simp)]
  · linarith [pos (-1) (by simp)]

/-- The effect on `G` of one addition at `y`; no addition outside `V`. -/
private noncomputable def eff (lam : ℝ) (ξ : Fn d V) (G : Conf V → ℝ) (y : Site d) : ℝ :=
  if h : y ∈ V then ξ (op lam ⟨y, h⟩ G) else ξ G

private lemma mean_error (hd : 1 ≤ d) (hlam : 0 < lam) (hC : ConeFacts) (hR : Recursion)
    {ξ : Fn d V} (hξ : InCone (net d lam V) Finset.univ ξ) {G : Conf V → ℝ}
    (hG : ∀ η, |G η| ≤ 1) (i : V) :
    |eff lam ξ G i - (∑ e : Fin d × Bool, eff lam ξ G (nbr (i : Site d) e)) / (2 * d)|
      ≤ 4 * qMass d lam V i ξ := by
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq := qMass_nonneg hξ i
  have hs0 : 0 ≤ sP lam := div_nonneg hlam.le (by linarith)
  have hs1 : sP lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  set a := ξ (proj (net d lam V) Finset.univ ∅ i (fun η => G (Function.update η i none) - G η))
  set b : V → ℝ := fun j => ξ (proj (net d lam V) Finset.univ ∅ i (op lam j G))
  set c := ξ (proj (net d lam V) Finset.univ ∅ i G)
  have ha : |a| ≤ 2 * qMass d lam V i ξ := abs_proj hd hlam hC hξ i _ 2 fun η _ =>
    (abs_sub _ _).trans (by linarith [hG (Function.update η i none), hG η])
  have hb : ∀ j, |b j| ≤ 1 * qMass d lam V i ξ := fun j =>
    abs_proj hd hlam hC hξ i _ 1 fun η _ => abs_op hN j hG η
  have hc : |c| ≤ 1 * qMass d lam V i ξ := abs_proj hd hlam hC hξ i _ 1 fun η _ => hG η
  have r : ξ (op lam i G) - ξ G = sP lam * a + ∑ j : V, (net d lam V).P i j *
      ((ξ (op lam j G) - sP lam * b j) - (ξ G - sP lam * c)) := hR d lam hd hlam V ξ hξ i G
  have split : ∑ j : V, (net d lam V).P i j *
        ((ξ (op lam j G) - sP lam * b j) - (ξ G - sP lam * c))
      = ∑ j : V, (net d lam V).P i j * (ξ (op lam j G) - ξ G)
        - sP lam * ∑ j : V, (net d lam V).P i j * (b j - c) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have m := nbr_mean_eq_row (lam := lam) i (fun y => eff lam ξ G y - ξ G)
    (fun y hy => by simp [eff, hy])
  have mr : ∑ j : V, (net d lam V).P i j * (eff lam ξ G j - ξ G)
      = ∑ j : V, (net d lam V).P i j * (ξ (op lam j G) - ξ G) :=
    Finset.sum_congr rfl fun j _ => by simp [eff]
  have ml : (∑ e : Fin d × Bool, (eff lam ξ G (nbr (i : Site d) e) - ξ G)) / (2 * d)
      = (∑ e : Fin d × Bool, eff lam ξ G (nbr (i : Site d) e)) / (2 * d) - ξ G := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    field_simp
  have e1 : eff lam ξ G i - (∑ e : Fin d × Bool, eff lam ξ G (nbr (i : Site d) e)) / (2 * d)
      = sP lam * a - sP lam * ∑ j : V, (net d lam V).P i j * (b j - c) := by
    have h0 : eff lam ξ G i = ξ (op lam i G) := by simp [eff]
    linarith
  have hsum : |∑ j : V, (net d lam V).P i j * (b j - c)| ≤ 2 * qMass d lam V i ξ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ Finset.univ, |(net d lam V).P i j * (b j - c)|
        ≤ (net d lam V).P i j * (2 * qMass d lam V i ξ) := fun j _ => by
      rw [abs_mul, abs_of_nonneg (hN.nonneg i j)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hb j, hc]))
        (hN.nonneg i j)
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by linarith) (hN.row_le_one i)
  rw [e1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs0]
  have h1 := (mul_le_of_le_one_left (abs_nonneg a) hs1).trans ha
  have h2 := (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hsum
  linarith

/-! ### Sleepers do not decrease, and there are not more new ones than new particles -/

private lemma walkD_nonneg (hd : 1 ≤ d) (hlam : 0 < lam) (hC : ConeFacts) (x : V) (n : ℕ)
    (i : Site d) (μ : Fn d V) (hμ : InCone (net d lam V) Finset.univ μ) :
    0 ≤ walkD d lam V x n i μ := by
  induction n generalizing i μ with
  | zero => simp [walkD]
  | succ n ih =>
    simp only [walkD]
    split
    next h =>
      refine add_nonneg ?_ (div_nonneg (Finset.sum_nonneg fun e _ =>
        ih _ _ (hC d lam hd hlam V μ hμ ⟨i, h⟩).2) (by positivity))
      split
      · exact mul_nonneg (div_nonneg hlam.le (by linarith)) (qMass_nonneg hμ _)
      · exact le_rfl
    next => exact le_rfl

private lemma occ_grows (hd : 1 ≤ d) (hlam : 0 < lam) (hA : AddCone) (hC : ConeFacts)
    (hL : Loss) (x : V) (l : List V) (μ : Fn d V) (hμ : InCone (net d lam V) Finset.univ μ) :
    μ (occAt d V x) ≤ μ (opL lam l (occAt d V x)) := by
  induction l generalizing μ with
  | nil => exact le_rfl
  | cons y l ih =>
    have h1 : μ (occAt d V x) ≤ addOp d lam V y μ (occAt d V x) := by
      have := ge_of_tendsto' (hL d lam hd hlam V μ hμ y x) fun n =>
        walkD_nonneg hd hlam hC x n y μ hμ
      linarith
    exact h1.trans (ih _ (hA d lam hd hlam V μ hμ y).1)

private lemma mass_fold (l : List V) (η : Conf V) :
    mass (l.foldl addParticle η) = mass η + l.length := by
  induction l generalizing η with
  | nil => rfl
  | cons x l ih =>
    have h := mass_update η x (arrive (η x))
    rw [count_arrive'] at h
    rw [List.foldl_cons, ih, List.length_cons]
    unfold addParticle
    omega

private lemma occ_total (hN : Admissible (net d lam V)) {ξ : Fn d V}
    (hξ : InCone (net d lam V) Finset.univ ξ) (h1 : ξ (fun _ => 1) = 1) (l : List V) :
    ∑ x : V, (ξ (opL lam l (occAt d V x)) - ξ (occAt d V x)) ≤ l.length := by
  have le : ∀ ζ : Conf V, ∑ x, occAt d V x ζ ≤ (mass ζ : ℝ) := fun ζ => by
    rw [mass, Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold occAt
    split
    next h => simp [h, count]
    next => exact Nat.cast_nonneg _
  have eq : ∀ ζ : Conf V, StableOn Finset.univ ζ → (mass ζ : ℝ) = ∑ x, occAt d V x ζ :=
    fun ζ hs => by
      rw [mass, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx := hs x (Finset.mem_univ x)
      unfold occAt
      cases h : ζ x with
      | none => simp [count]
      | some k =>
        rw [h] at hx
        simp only [actives, Option.getD_some] at hx
        simp [count, hx]
  have key : ξ (fun η => ∑ x, stab (net d lam V) Finset.univ (occAt d V x)
        (l.foldl addParticle η))
      ≤ ξ (fun η => ∑ x, occAt d V x η) + l.length := by
    have hc : ξ (fun η => ∑ x, occAt d V x η) + l.length
        = ξ (fun η => (∑ x, occAt d V x η) + l.length) := by
      rw [show (fun η => (∑ x, occAt d V x η) + (l.length : ℝ))
          = (fun η => ∑ x, occAt d V x η) + fun _ => (l.length : ℝ) from rfl,
        hξ.lin.map_add, cone_const hξ h1]
    rw [hc]
    refine cone_mono hξ fun η hs => ?_
    rw [← stab_sum hN Finset.univ (occAt d V)]
    refine (stab_mono_mass hN (m := mass (l.foldl addParticle η))
      (g := fun _ => (mass (l.foldl addParticle η) : ℝ))
      (fun ζ hζ _ => (le ζ).trans (Nat.cast_le.2 hζ)) le_rfl).trans ?_
    rw [stab_const hN, mass_fold, Nat.cast_add, eq η hs]
  simp only [cone_opL hN hξ]
  rw [Finset.sum_sub_distrib, ← cone_sum hξ, ← cone_sum hξ]
  linarith

/-! ### Cubes and balls -/

private lemma mem_cube (z : Site d) (r : ℕ) (x : Site d) :
    x ∈ cubeAt d z r ↔ ∀ j, z j ≤ x j ∧ x j < z j + r := by
  simp only [cubeAt, ArwDensity.shift, ArwDensity.cube, Finset.mem_map_equiv,
    Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun j => ?_
  have e : (Equiv.addRight z).symm x j = x j - z j := by
    simp [sub_eq_add_neg]
  rw [e]
  omega

private lemma card_cube (z : Site d) (r : ℕ) : (cubeAt d z r).card = r ^ d := by
  simp [cubeAt, ArwDensity.shift, ArwDensity.cube]

private lemma mem_ball (z : Site d) (n : ℕ) (x : Site d) :
    x ∈ ballAt d z n ↔ ∀ j, -(n : ℤ) ≤ x j - z j ∧ x j - z j ≤ n := by
  simp only [ballAt, ArwDensity.shift, ArwDensity.box, Finset.mem_map_equiv,
    Fintype.mem_piFinset, Finset.mem_Icc]
  refine forall_congr' fun j => ?_
  have e : (Equiv.addRight z).symm x j = x j - z j := by
    simp [sub_eq_add_neg]
  rw [e]

private lemma large_r (d : ℕ) (C m δ : ℝ) (hC : 0 < C) (hm : 0 ≤ m) (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, (r : ℝ) ^ d * (C * (1 + r * m)
      * ((Real.log ((r ^ (d + 2) : ℕ) : ℝ) + 4) / ((r ^ (d + 2) : ℕ) : ℝ))) ≤ δ := by
  have h0 : Tendsto (fun x : ℝ => (((d : ℝ) + 2) * Real.log x + 4) / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (4 : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have := (h1.const_mul ((d : ℝ) + 2)).add h2
    rw [mul_zero, add_zero] at this
    exact this.congr fun x => by ring
  have h3 := (h0.comp tendsto_natCast_atTop_atTop).eventually_le_const
    (show (0 : ℝ) < δ / (C * (m + 1)) by positivity)
  filter_upwards [h3, eventually_ge_atTop 1] with r hr h1r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h1r
  simp only [Function.comp] at hr
  rw [le_div_iff₀ (by positivity)] at hr
  have hlog : Real.log ((r ^ (d + 2) : ℕ) : ℝ) = ((d : ℝ) + 2) * Real.log r := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  have hl : 0 ≤ Real.log r := Real.log_nonneg hr1
  rw [hlog, Nat.cast_pow]
  set A := ((d : ℝ) + 2) * Real.log r + 4 with hA
  have hA0 : 0 ≤ A := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  calc (r : ℝ) ^ d * (C * (1 + r * m) * (A / (r : ℝ) ^ (d + 2)))
      = C * (1 + r * m) * A / (r : ℝ) ^ 2 := by
        rw [pow_add]
        field_simp
    _ ≤ C * (r * (m + 1)) * A / (r : ℝ) ^ 2 := by
        gcongr
        nlinarith
    _ = A / r * (C * (m + 1)) := by field_simp
    _ ≤ δ := hr

/-! ### `l:force` -/

theorem Force_holds : Force := by
  intro hG hHarm hAdd hCone hRec hLoss hB hA hT hDen hSp d lam hd2 hlam p hp
  have hd : 1 ≤ d := by omega
  obtain ⟨C0, c0, hc0, r0, hgain⟩ := hG hB hA hT hDen hSp d lam hd2 hlam p hp
  obtain ⟨C, hC, hharm⟩ := hHarm d hd2
  set δ : ℝ := ((rhoC d lam : ℝ) - p) / 5 with hδ
  have hδ0 : 0 < δ := by
    have : (p : ℝ) < rhoC d lam := by exact_mod_cast hp
    exact div_pos (by linarith) (by norm_num)
  obtain ⟨m, hmδ⟩ : ∃ m : ℕ, 1 < (m : ℝ) * δ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    exact ⟨m, (div_lt_iff₀ hδ0).1 hm⟩
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hmδ
    linarith
  obtain ⟨r2, hr2⟩ := eventually_atTop.1 (large_r d C m δ hC (Nat.cast_nonneg _) hδ0)
  refine ⟨C0, c0, hc0, max (max r0 r2) (max 4 (2 * m)),
    fun N r hN1 hr hlog z hz q hq a ha ξ hξ => ?_⟩
  by_contra hcon
  push Not at hcon
  simp only [max_le_iff] at hr
  obtain ⟨⟨hr0, hr2'⟩, hr4, h2m⟩ := hr
  have hsize := hr2 r hr2'
  set L := r ^ (d + 2) with hLdef
  have hrL : 2 * (r * m) ≤ L := by
    calc 2 * (r * m) = r * (2 * m) := by ring
      _ ≤ r * r := Nat.mul_le_mul_left r h2m
      _ = r ^ 2 := (sq r).symm
      _ ≤ L := Nat.pow_le_pow_right (by omega) (by omega)
  have hrm : r * m ≤ L / 2 := by omega
  have hL4 : 4 ≤ L := hr4.trans (Nat.le_self_pow (by omega) r)
  have hN : Admissible (net d lam (box d N)) := gridAdmissible d hd lam hlam (box d N)
  have h1 : ξ (fun _ => 1) = 1 := hξ.mass
  set j0 : Fin d := ⟨0, by omega⟩
  set v : ℕ → Site d := fun k => Pi.single j0 ((r : ℤ) * k) with hv
  have hshift : ∀ (k : ℕ) (x : Site d), x + v k ∈ cubeAt d (z + v k) r ↔ x ∈ cubeAt d z r := by
    intro k x
    rw [mem_cube, mem_cube]
    refine forall_congr' fun j => ?_
    simp only [Pi.add_apply]
    omega
  have hv0 : z + v 0 = z := by simp [hv]
  have hin : ∀ k < m, ∀ x ∈ cubeAt d (z + v k) r, x ∈ ballAt d z (L / 2) := by
    intro k hk x hx
    rw [mem_cube] at hx
    rw [mem_ball]
    intro j
    have hxj := hx j
    have h2 : (r : ℤ) * m ≤ ((L / 2 : ℕ) : ℤ) := by exact_mod_cast hrm
    have h3 : (r : ℤ) * k + r ≤ r * m := by
      exact_mod_cast (Nat.mul_succ r k).symm.le.trans (Nat.mul_le_mul_left r hk)
    have h4 : (0 : ℤ) ≤ r * k := by positivity
    by_cases hj : j = j0
    · subst hj
      simp only [hv, Pi.add_apply, Pi.single_eq_same] at hxj
      constructor <;> linarith [hxj.1, hxj.2]
    · simp only [hv, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero] at hxj
      constructor <;> linarith [hxj.1, hxj.2]
  have hhalf : ∀ x ∈ ballAt d z (L / 2), x ∈ box d N := by
    intro x hx
    refine hz ?_
    rw [mem_ball] at hx ⊢
    intro j
    have := hx j
    omega
  have hcube : ∀ k < m, cubeAt d (z + v k) r ⊆ box d N := fun k hk x hx =>
    hhalf x (hin k hk x hx)
  have hcube0 : ∀ x ∈ cubeAt d z r, x ∈ ballAt d z (L / 2) := fun x hx =>
    hin 0 (by omega) x (by rwa [hv0])
  -- one added particle has almost the same effect at all sites of the middle half
  set e : ℝ := C * (1 + r * m) * ((Real.log (L : ℝ) + 4) / (L : ℝ)) with he
  have equi : ∀ x y : box d N, (x : Site d) ∈ ballAt d z (L / 2) →
      (y : Site d) ∈ ballAt d z (L / 2) →
      (∑ j, |((x.1 j - y.1 j : ℤ) : ℝ)|) ≤ r * m →
      ∀ G : Conf (box d N) → ℝ, (∀ η, |G η| ≤ 1) → |ξ (op lam x G) - ξ (op lam y G)| ≤ e := by
    intro x y hx hy hxy G hG1
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have bound : ∀ s ∈ ballAt d z (L + 1), |eff lam ξ G s| ≤ 1 := by
      intro s _
      unfold eff
      split
      · exact cone_abs hξ.cone h1 (abs_op hN _ hG1)
      · exact cone_abs hξ.cone h1 hG1
    have harm : ∀ s ∈ ballAt d z L, |eff lam ξ G s
        - (∑ w : Fin d × Bool, eff lam ξ G (nbr s w)) / (2 * d)| ≤ 4 * ((L : ℝ) ^ 3)⁻¹ := by
      intro s hs
      refine (mean_error hd hlam hCone hRec hξ.cone hG1 ⟨s, hz hs⟩).trans ?_
      exact mul_le_mul_of_nonneg_left (hcon ⟨s, hz hs⟩ hs).le (by norm_num)
    have := hharm z L hL4 (eff lam ξ G) (4 * ((L : ℝ) ^ 3)⁻¹) (by positivity) bound harm
      x hx y hy
    have ex : eff lam ξ G (x : Site d) = ξ (op lam x G) := by simp [eff]
    have ey : eff lam ξ G (y : Site d) = ξ (op lam y G) := by simp [eff]
    have er : Real.log L / L + (L : ℝ) ^ 2 * (4 * ((L : ℝ) ^ 3)⁻¹)
        = (Real.log L + 4) / L := by
      field_simp
    rw [ex, ey, er] at this
    refine this.trans ?_
    have hlogL : 0 ≤ Real.log (L : ℝ) := Real.log_natCast_nonneg L
    rw [he]
    gcongr
  -- the cube at the origin and its translates
  set l0 : List (box d N) :=
    (Finset.univ.filter fun i : box d N => (i : Site d) ∈ cubeAt d z r).toList with hl0
  have hX : ∀ i : box d N, i ∈ l0 ↔ (i : Site d) ∈ cubeAt d z r := fun i => by simp [hl0]
  have hXn : l0.Nodup := Finset.nodup_toList _
  have hlen : l0.length = r ^ d := by
    rw [hl0, Finset.length_toList, ← card_cube z r,
      ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨⟨x, hhalf x (hcube0 x hx)⟩, hx, rfl⟩
  set S : ℕ → Finset (box d N) := fun k =>
    Finset.univ.filter fun i : box d N => (i : Site d) ∈ cubeAt d (z + v k) r with hS
  set Δ : box d N → ℝ := fun x =>
    ξ (opL lam l0 (occAt d (box d N) x)) - ξ (occAt d (box d N) x)
  have hrd : (0 : ℝ) < (r : ℝ) ^ d := pow_pos (by exact_mod_cast (by omega : 0 < r)) d
  have hbig : ∀ k < m, δ * (r : ℝ) ^ d ≤ ∑ x ∈ S k, Δ x := by
    intro k hk
    set σ : box d N → box d N := fun i =>
      if h : (i : Site d) + v k ∈ box d N then ⟨(i : Site d) + v k, h⟩ else i with hσ
    have σval : ∀ i ∈ l0, (σ i : Site d) = i + v k := fun i hi => by
      have : (i : Site d) + v k ∈ box d N := hcube k hk ((hshift k _).2 ((hX i).1 hi))
      simp only [hσ, dite_eq_left this]
    have hY : ∀ i : box d N, i ∈ l0.map σ ↔ (i : Site d) ∈ cubeAt d (z + v k) r := by
      intro i
      rw [List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [σval x hx]
        exact (hshift k _).2 ((hX x).1 hx)
      · intro hi
        have h0 : (i : Site d) - v k ∈ cubeAt d z r :=
          (hshift k _).1 (by rwa [sub_add_cancel])
        have hb : (i : Site d) - v k ∈ box d N := hhalf _ (hcube0 _ h0)
        refine ⟨⟨_, hb⟩, (hX _).2 h0, Subtype.ext ?_⟩
        rw [σval _ ((hX _).2 h0)]
        exact sub_add_cancel _ _
    have hYn : (l0.map σ).Nodup := by
      refine List.Nodup.map_on (fun x hx y hy h => Subtype.ext ?_) hXn
      have := congrArg Subtype.val h
      rw [σval x hx, σval y hy] at this
      exact add_right_cancel this
    have hpairs : ∀ pr ∈ l0.map (fun i => (i, σ i)), ∀ G : Conf (box d N) → ℝ,
        (∀ η, |G η| ≤ 1) → |ξ (op lam pr.1 G) - ξ (op lam pr.2 G)| ≤ e := by
      intro pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hpr
      refine equi i (σ i) (hcube0 _ ((hX i).1 hi))
        (hin k hk _ ((hY _).1 (List.mem_map_of_mem hi))) ?_
      have h2 : ∀ j, |((i.1 j - (σ i).1 j : ℤ) : ℝ)|
          = if j = j0 then (r : ℝ) * k else 0 := fun j => by
        rw [σval i hi, Pi.add_apply, sub_add_cancel_left, Int.cast_neg, abs_neg]
        by_cases hj : j = j0
        · subst hj
          rw [ite_eq_left rfl]
          simp only [hv, Pi.single_eq_same, Int.cast_mul, Int.cast_natCast]
          exact abs_of_nonneg (by positivity)
        · simp [hv, hj]
      simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk.le) (Nat.cast_nonneg _)
    set O : Conf (box d N) → ℝ := occIn d (box d N) (cubeAt d (z + v k) r) with hO
    have hOS : O = fun η => ∑ x ∈ S k, occAt d (box d N) x η := by
      funext η
      simp only [hO, hS, occIn, occAt, Finset.sum_boole, Finset.filter_filter]
    have hOle : ∀ η, |((r : ℝ) ^ d)⁻¹ * O η| ≤ 1 := by
      intro η
      have h0 : 0 ≤ O η := Nat.cast_nonneg _
      have h2 : O η ≤ (r : ℝ) ^ d := by
        rw [← Nat.cast_pow, ← card_cube (z + v k) r]
        refine Nat.cast_le.2 (Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_)
          Subtype.val_injective.injOn)
        exact (Finset.mem_filter.1 hx).2.1
      rw [abs_of_nonneg (by positivity), inv_mul_le_one₀ hrd]
      exact h2
    have htel := telescope hN ξ e (l0.map fun i => (i, σ i)) hpairs _ hOle
    have m1 : (l0.map fun i => (i, σ i)).map Prod.fst = l0 := by
      simp [List.map_map, Function.comp_def]
    have m2 : (l0.map fun i => (i, σ i)).map Prod.snd = l0.map σ := by
      simp [List.map_map, Function.comp_def]
    have sm : ∀ l : List (box d N), ξ (opL lam l fun η => ((r : ℝ) ^ d)⁻¹ * O η)
        = ((r : ℝ) ^ d)⁻¹ * ξ (opL lam l O) := by
      intro l
      rw [cone_opL hN hξ.cone, cone_opL hN hξ.cone]
      simp only [stab_smul hN]
      exact hξ.cone.lin.map_smul _ _
    rw [m1, m2, sm, sm, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hrd), inv_mul_le_iff₀ hrd,
      List.length_map, hlen, Nat.cast_pow] at htel
    have hsmall : (r : ℝ) ^ d * ((r : ℝ) ^ d * e) ≤ (r : ℝ) ^ d * δ :=
      mul_le_mul_of_nonneg_left hsize hrd.le
    have hg : 2 * δ * (r : ℝ) ^ d ≤ addAll d lam (box d N) (cubeAt d (z + v k) r) ξ O - ξ O :=
      hgain N r hN1 hr0 hlog (z + v k) (hcube k hk) q hq a ha ξ hξ
    rw [addAll_eq hN hξ.cone _ (l0.map σ) hYn hY] at hg
    have hsum : ∑ x ∈ S k, Δ x = ξ (opL lam l0 O) - ξ O := by
      rw [Finset.sum_sub_distrib, hOS, cone_opL hN hξ.cone, cone_sum hξ.cone]
      simp only [stab_sum hN, cone_sum hξ.cone, cone_opL hN hξ.cone]
    rw [hsum]
    have := (abs_le.1 (htel.trans hsmall)).1
    linarith
  -- more sleepers than particles
  have hdisj : (Finset.range m : Set ℕ).PairwiseDisjoint S := by
    intro k _ k' _ hkk
    refine Finset.disjoint_left.2 fun x hx hx' => hkk ?_
    have h2 := (mem_cube _ _ _).1 (Finset.mem_filter.1 hx).2 j0
    have h3 := (mem_cube _ _ _).1 (Finset.mem_filter.1 hx').2 j0
    simp only [hv, Pi.add_apply, Pi.single_eq_same] at h2 h3
    have far : ∀ a b : ℕ, a < b → (r : ℤ) * a + r ≤ r * b := fun a b h => by
      exact_mod_cast (Nat.mul_succ r a).symm.le.trans (Nat.mul_le_mul_left r h)
    rcases lt_trichotomy k k' with h | h | h
    · linarith [far k k' h, h2.2, h3.1]
    · exact h
    · linarith [far k' k h, h3.2, h2.1]
  have hsum : (m : ℝ) * (δ * (r : ℝ) ^ d) ≤ (r : ℝ) ^ d := by
    calc (m : ℝ) * (δ * (r : ℝ) ^ d) = ∑ _k ∈ Finset.range m, δ * (r : ℝ) ^ d := by simp
      _ ≤ ∑ k ∈ Finset.range m, ∑ x ∈ S k, Δ x :=
          Finset.sum_le_sum fun k hk => hbig k (Finset.mem_range.1 hk)
      _ = ∑ x ∈ (Finset.range m).biUnion S, Δ x := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ x, Δ x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun x _ _ => sub_nonneg.2 (occ_grows hd hlam hAdd hCone hLoss x l0 ξ hξ.cone)
      _ ≤ l0.length := occ_total hN hξ.cone h1 l0
      _ = (r : ℝ) ^ d := by rw [hlen, Nat.cast_pow]
  have : (m : ℝ) * δ ≤ 1 := by
    rw [← mul_assoc] at hsum
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hrd
  linarith

end ArwLocalization
