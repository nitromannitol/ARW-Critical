/-
The estimate `e:after` of the localization theorem (localization.tex l.558-563): after one
particle is added at every site of a cube `D` to a stable state and the box is stabilized,
`D` keeps fewer than `(ρ_c - δ) r^d` sleepers only with probability `e^{-c r^d}`.

The union bound runs over the numbers of particles which enter `D` through its boundary, and is
proved by induction on the number of instructions used: if fewer than `M` are used, then at
most `M` particles enter at each boundary site.
-/
import Localization.Pieces
import ArwDensity.OdoExchange
import ArwDensity.FirstStep
import ArwDensity.OdoMeas
import ArwDensity.MoveLawSpec
import ArwDensity.Driven
import ArwDensity.StabRelabel

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal Classical

namespace ArwLocalization

section General

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V}

/-! ### Waking sleepers only increases the number of instructions used -/

/-- `η'` is `η` with some sleepers woken. -/
def Woken (η η' : Conf V) : Prop := ∀ i, η' i = η i ∨ (η i = none ∧ η' i = some 1)

omit [Fintype V] in
lemma woken_move {η η' : Conf V} (h : Woken η η') (i : V) (hi : 0 < actives (η i))
    (m : Move V) : Woken (move i m η) (move i m η') := by
  have hii : η' i = η i := (h i).resolve_right fun hc => by simp [hc.1, actives] at hi
  have hl : Woken (leave η i) (leave η' i) := fun k => by
    unfold leave
    rcases eq_or_ne k i with rfl | hk
    · exact Or.inl (by simp [hii])
    · simpa [Function.update_of_ne hk] using h k
  match m with
  | none =>
    intro k
    show attempt η' i k = attempt η i k ∨ (attempt η i k = none ∧ attempt η' i k = some 1)
    unfold attempt
    rcases eq_or_ne k i with rfl | hk
    · exact Or.inl (by simp [hii])
    · simpa [Function.update_of_ne hk] using h k
  | some none => exact hl
  | some (some j) =>
    intro k
    show jump η' i j k = jump η i j k ∨ (jump η i j k = none ∧ jump η' i j k = some 1)
    unfold jump
    rcases eq_or_ne k j with rfl | hk
    · refine Or.inl ?_
      have e : arrive (leave η' i k) = arrive (leave η i k) := by
        rcases hl k with e | ⟨e1, e2⟩
        · rw [e]
        · rw [e1, e2]; rfl
      simpa using e
    · simpa [Function.update_of_ne hk] using hl k

omit [Fintype V] in
lemma mlegal_woken (l : List V) : ∀ (s : MStacks V) (η η' : Conf V), Woken η η' →
    MLegal s η l → MLegal s η' l := by
  induction l with
  | nil => intro s η η' _ _ k hk; simp at hk
  | cons a l ih =>
    intro s η η' h hl
    rw [mlegal_cons] at hl ⊢
    have ha : η' a = η a := (h a).resolve_right fun hc => by
      have := hl.1
      simp [hc.1, actives] at this
    exact ⟨by rw [ha]; exact hl.1, ih _ _ _ (woken_move h a hl.1 _) hl.2⟩

/-- At least `M` instructions are used in all. -/
noncomputable def manyUses (N : Data V) (M : ℕ) (η : Conf V) : ℝ :=
  (moveMeasure N).real {s | (M : ℕ∞) ≤ ∑ x, modo s η x}

lemma manyUses_woken (hN : Admissible N) (M : ℕ) {η η' : Conf V} (h : Woken η η') :
    manyUses N M η ≤ manyUses N M η' := by
  have := fun i => isProbabilityMeasure_moveLaw hN i
  have : IsProbabilityMeasure (moveMeasure N) := by unfold moveMeasure; infer_instance
  refine measureReal_mono fun s hs => ?_
  change (M : ℕ∞) ≤ ∑ x, modo s η x at hs
  change (M : ℕ∞) ≤ ∑ x, modo s η' x
  refine le_trans hs (Finset.sum_le_sum fun x _ => ?_)
  exact iSup₂_le fun l hl => le_iSup₂_of_le l (mlegal_woken l s η η' h hl) le_rfl

/-- The first instruction used at an active site. -/
lemma manyUses_succ (hN : Admissible N) (M : ℕ) (η : Conf V) (y : V) (hy : 0 < actives (η y)) :
    manyUses N (M + 1) η = topple N y (manyUses N M) η := by
  set F : Move V → Set (MStacks V) :=
    fun m => {s | (M : ℕ∞) ≤ ∑ x, modo s (move y m η) x} with hF
  have hmeas : ∀ m, MeasurableSet (F m) := fun m =>
    (Finset.measurable_sum _ fun x _ => odoMeas_holds V x (move y m η))
      (MeasurableSet.of_discrete (s := Set.Ici (M : ℕ∞)))
  have e : {s : MStacks V | ((M + 1 : ℕ) : ℕ∞) ≤ ∑ x, modo s η x}
      = {s | shiftAt y s ∈ F (s y 0)} := by
    ext s
    have hs : ∑ x, modo s η x = ∑ x, modo (shiftAt y s) (move y (s y 0) η) x + 1 := by
      simp only [fun x => odoExchange_holds V s η y x hy, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change ((M + 1 : ℕ) : ℕ∞) ≤ ∑ x, modo s η x ↔
      (M : ℕ∞) ≤ ∑ x, modo (shiftAt y s) (move y (s y 0) η) x
    rw [hs, Nat.cast_add_one]
    exact ENat.add_le_add_iff_right ENat.one_ne_top
  unfold manyUses
  rw [e, firstStep_holds V N hN y F hmeas, (moveLawSpec_holds V N hN y).2]

/-! ### Particles entering from outside -/

/-- `h i` particles arrive at each site `i`. -/
def addv (h : V → ℕ) (η : Conf V) : Conf V := fun i => arrive^[h i] (η i)

omit [Fintype V] in
lemma addv_add_single (h : V → ℕ) (x : V) (η : Conf V) :
    addv (h + Pi.single x 1) η = addv h (addParticle η x) := by
  funext i
  unfold addv addParticle
  rcases eq_or_ne i x with rfl | hi
  · simp [Function.iterate_succ_apply]
  · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]

omit [Fintype V] [DecidableEq V] in
lemma actives_addv (h : V → ℕ) (η : Conf V) (i : V) (hi : 0 < actives (η i)) :
    0 < actives (addv h η i) := by
  have : ∀ (k : ℕ) (o : Option ℕ), 0 < actives o → 0 < actives (arrive^[k] o) := by
    intro k
    induction k with
    | zero => exact fun _ h => h
    | succ k ih =>
      intro o _
      rw [Function.iterate_succ_apply]
      refine ih _ ?_
      cases o <;> simp [arrive, actives]
  exact this _ _ hi

/-- A stabilization on `W`, read after more particles have arrived, is again one. -/
lemma stab_addv (hN : Admissible N) (W : Finset V) (f : Conf V → ℝ) (h : V → ℕ) :
    ∃ f' : Conf V → ℝ, (fun η => stab N W f (addv h η)) = stab N W f' := by
  induction hn : ∑ i, h i using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    by_cases h0 : h = 0
    · exact ⟨f, by subst h0; rfl⟩
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
      rw [Pi.zero_apply] at hx
      set h' : V → ℕ := Function.update h x (h x - 1) with hh'
      have e : h = h' + Pi.single x 1 := by
        funext i
        rcases eq_or_ne i x with rfl | hi
        · simp [hh']; omega
        · simp [hh', Function.update_of_ne hi, Pi.single_eq_of_ne hi]
      have hlt : ∑ i, h' i < n := by
        rw [← hn]
        conv_rhs => rw [e]
        simp [Finset.sum_add_distrib]
      obtain ⟨f', hf'⟩ := ih _ hlt h' rfl
      refine ⟨fun ζ => stab N W f' (addParticle ζ x), funext fun η => ?_⟩
      rw [e, addv_add_single]
      exact (congrFun hf' (addParticle η x)).trans (heldInput V N hN W x f' η)

/-! ### The union bound over the incoming numbers -/

/-- The arrivals: at most `M` at each site of `B`, none elsewhere. -/
def boxVecs (B : Finset V) (M : ℕ) : Finset (V → ℕ) :=
  Fintype.piFinset fun i => if i ∈ B then Finset.range (M + 1) else {0}

lemma card_boxVecs (B : Finset V) (M : ℕ) : (boxVecs B M).card = (M + 1) ^ B.card := by
  unfold boxVecs
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_range, Finset.card_singleton,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma boxVecs_mono (B : Finset V) (M : ℕ) : boxVecs B M ⊆ boxVecs B (M + 1) := by
  refine Fintype.piFinset_subset _ _ fun i => ?_
  split
  · exact Finset.range_mono (by omega)
  · exact subset_rfl

lemma zero_mem_boxVecs (B : Finset V) (M : ℕ) : (0 : V → ℕ) ∈ boxVecs B M := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  split <;> simp

lemma add_single_mem_boxVecs {B : Finset V} {M : ℕ} {h : V → ℕ} (hh : h ∈ boxVecs B M)
    {x : V} (hx : x ∈ B) : h + Pi.single x 1 ∈ boxVecs B (M + 1) := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  have hi := Fintype.mem_piFinset.1 hh i
  rcases eq_or_ne i x with rfl | hix
  · simp only [ite_eq_left hx, Finset.mem_range] at hi ⊢
    simp only [Pi.add_apply, Pi.single_eq_same]
    omega
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hix, add_zero]
    split at hi
    · rename_i hB
      rw [ite_eq_left hB]
      exact Finset.range_mono (by omega) hi
    · rename_i hB
      rwa [ite_eq_right hB]

/-- The sum of `G` over the possible arrivals. -/
noncomputable def phi (G : Conf V → ℝ) (B : Finset V) (M : ℕ) (η : Conf V) : ℝ :=
  ∑ h ∈ boxVecs B M, G (addv h η)

lemma phi_mono {G : Conf V → ℝ} (hG : ∀ ζ, 0 ≤ G ζ) (B : Finset V) (M : ℕ) (η : Conf V) :
    phi G B M η ≤ phi G B (M + 1) η :=
  Finset.sum_le_sum_of_subset_of_nonneg (boxVecs_mono B M) fun _ _ _ => hG _

lemma phi_addParticle {G : Conf V → ℝ} (hG : ∀ ζ, 0 ≤ G ζ) {B : Finset V} {x : V} (hx : x ∈ B)
    (M : ℕ) (η : Conf V) : phi G B M (addParticle η x) ≤ phi G B (M + 1) η := by
  unfold phi
  simp only [← addv_add_single]
  rw [← Finset.sum_image (f := fun h => G (addv h η)) (g := fun h => h + Pi.single x 1)
    fun _ _ _ _ e => add_right_cancel e]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => hG _
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hk
  exact add_single_mem_boxVecs hh hx

/-- A use of an instruction outside `U` adds at most one arrival, at a site of `B`. -/
lemma topple_phi_outside (hN : Admissible N) {G : Conf V → ℝ} (hG : ∀ ζ, 0 ≤ G ζ)
    {U B : Finset V} (hU : ∀ ζ ζ' : Conf V, (∀ u ∈ U, ζ u = ζ' u) → G ζ = G ζ') {y : V}
    (hy : y ∉ U) (hB : ∀ j ∈ U, N.P y j ≠ 0 → j ∈ B) (M : ℕ) (η : Conf V) :
    topple N y (phi G B M) η ≤ phi G B (M + 1) η := by
  have agree : ∀ ζ ζ' : Conf V, (∀ u ∈ U, ζ u = ζ' u) → phi G B M ζ = phi G B M ζ' :=
    fun ζ ζ' h => Finset.sum_congr rfl fun k _ => hU _ _ fun u hu => by
      unfold addv; rw [h u hu]
  have hne : ∀ u ∈ U, u ≠ y := fun u hu e => hy (e ▸ hu)
  have h1 : phi G B M (attempt η y) = phi G B M η :=
    agree _ _ fun u hu => by simp [attempt, Function.update_of_ne (hne u hu)]
  have h2 : phi G B M (leave η y) = phi G B M η :=
    agree _ _ fun u hu => by simp [leave, Function.update_of_ne (hne u hu)]
  have h3 : ∀ j, N.P y j * phi G B M (jump η y j) ≤ N.P y j * phi G B (M + 1) η := by
    intro j
    by_cases hP : N.P y j = 0
    · simp [hP]
    refine mul_le_mul_of_nonneg_left ?_ (hN.nonneg _ _)
    have hjy : j ≠ y := fun e => hP (e ▸ hN.zero_diag y)
    by_cases hj : j ∈ U
    · have : phi G B M (jump η y j) = phi G B M (addParticle η j) :=
        agree _ _ fun u hu => by
          rcases eq_or_ne u j with rfl | huj
          · simp [jump, addParticle, leave, Function.update_of_ne hjy]
          · simp [jump, addParticle, leave, Function.update_of_ne huj,
              Function.update_of_ne (hne u hu)]
      rw [this]
      exact phi_addParticle hG (hB j hj hP) M η
    · have : phi G B M (jump η y j) = phi G B M η :=
        agree _ _ fun u hu => by
          have huj : u ≠ j := fun e => hj (e ▸ hu)
          simp [jump, leave, Function.update_of_ne huj, Function.update_of_ne (hne u hu)]
      rw [this]
      exact phi_mono hG B M η
  have h4 := phi_mono hG B M η
  have h5 : ∑ j, N.P y j * phi G B M (jump η y j) + (1 - ∑ j, N.P y j) * phi G B M η
      ≤ phi G B (M + 1) η := by
    refine (add_le_add (Finset.sum_le_sum fun j _ => h3 j)
      (mul_le_mul_of_nonneg_left h4 (sink_nonneg hN y))).trans_eq ?_
    rw [← Finset.sum_mul]; ring
  unfold topple
  rw [h1, h2]
  refine (add_le_add (mul_le_mul_of_nonneg_left h4 (sleepProb_pos hN y).le)
    (mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 (sleepProb_lt_one hN y).le))).trans_eq ?_
  ring

/-- **The union bound.** Stabilizing everything is bounded by stabilizing `U` alone, summed over
the arrivals, plus the chance that `M` instructions are used. -/
lemma stab_le_phi (hN : Admissible N) {f : Conf V → ℝ} (hf0 : ∀ ζ, 0 ≤ f ζ)
    (hf1 : ∀ ζ, f ζ ≤ 1) {U B : Finset V}
    (hfU : ∀ ζ ζ' : Conf V, (∀ u ∈ U, ζ u = ζ' u) → stab N U f ζ = stab N U f ζ')
    (hB : ∀ y ∉ U, ∀ j ∈ U, N.P y j ≠ 0 → j ∈ B) (M : ℕ) (η : Conf V) :
    stab N Finset.univ f η ≤ phi (stab N U f) B M η + manyUses N M η := by
  have hG : ∀ ζ, 0 ≤ stab N U f ζ := fun ζ => stab_nonneg hN (fun ξ _ => hf0 ξ) ζ
  have hphi : ∀ (M : ℕ) (η : Conf V), 0 ≤ phi (stab N U f) B M η :=
    fun _ _ => Finset.sum_nonneg fun _ _ => hG _
  induction M generalizing η with
  | zero =>
    have := fun i => isProbabilityMeasure_moveLaw hN i
    have : IsProbabilityMeasure (moveMeasure N) := by unfold moveMeasure; infer_instance
    have h1 : manyUses N 0 η = 1 := by
      unfold manyUses
      simp
    have h2 : stab N Finset.univ f η ≤ 1 :=
      (stab_mono hN (g := fun _ => 1) (fun ζ _ => hf1 ζ) η).trans_eq (stab_const hN 1 η)
    have h3 := hphi 0 η
    linarith
  | succ M ih =>
    by_cases hs : StableOn Finset.univ η
    · have h1 : stab N Finset.univ f η = stab N U f (addv 0 η) := by
        have : addv 0 η = η := rfl
        rw [this, stab_of_stable hs, stab_of_stable (fun i _ => hs i (Finset.mem_univ i))]
      have h2 : stab N U f (addv 0 η) ≤ phi (stab N U f) B (M + 1) η :=
        Finset.single_le_sum (f := fun h => stab N U f (addv h η)) (fun _ _ => hG _)
          (zero_mem_boxVecs B (M + 1))
      have h3 : 0 ≤ manyUses N (M + 1) η := measureReal_nonneg
      linarith
    · obtain ⟨y, hy⟩ : ∃ y, 0 < actives (η y) := by
        by_contra h
        push Not at h
        exact hs fun i _ => Nat.le_zero.1 (h i)
      have hF := harmonic_stab (W := Finset.univ) hN f η y (Finset.mem_univ y) hy
      have h1 : topple N y (stab N Finset.univ f) η
          ≤ topple N y (phi (stab N U f) B M) η + topple N y (manyUses N M) η :=
        (topple_mono hN y ih η).trans_eq (topple_add y _ _ η)
      have h2 : topple N y (phi (stab N U f) B M) η ≤ phi (stab N U f) B (M + 1) η := by
        by_cases hyU : y ∈ U
        · have e : topple N y (phi (stab N U f) B M) η = phi (stab N U f) B M η := by
            unfold phi
            rw [topple_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            obtain ⟨f', hf'⟩ := stab_addv hN U f h
            rw [hf']
            exact (harmonic_stab hN f' η y hyU hy).trans (congrFun hf' η).symm
          rw [e]
          exact phi_mono hG B M η
        · exact topple_phi_outside hN hG hfU hyU (hB y hyU) M η
      rw [← hF, manyUses_succ hN M η y hy]
      linarith

end General

/-! ### The cube -/

variable (d : ℕ) (lam : ℝ)

/-- On a cube with an active particle on every site the final state has the wired law. -/
lemma stab_cube_eq (hd : 1 ≤ d) (hlam : 0 < lam) (z : Site d) (r : ℕ)
    {W : Finset (Site d)} (U : Finset W) (e : cube d r ≃ U)
    (he : ∀ c : cube d r, (((e c : W)) : Site d) = c + z) (t : ℝ) (ζ : Conf W)
    (hζ : ∀ u ∈ U, 0 < actives (ζ u)) :
    stab (net d lam W) U
        (fun η => if ((Finset.univ.filter fun u : U => η u = none).card : ℝ) < t then 1 else 0) ζ
      = ∑ y ∈ Finset.univ.filter (fun y : cube d r → Bool => (occ y : ℝ) < t),
          wired d lam (cube d r) y := by
  have hN : Admissible (net d lam W) := gridAdmissible d hd lam hlam W
  have hNU := restrictAdmissible W (net d lam W) hN U
  have hC : Admissible (grid d lam (cube d r)) := gridAdmissible d hd lam hlam _
  set f0 : Conf U → ℝ :=
    fun ξ => if ((Finset.univ.filter fun u : U => ξ u = none).card : ℝ) < t then 1 else 0
    with hf0
  set fc : Conf (cube d r) → ℝ :=
    fun ξ => if ((Finset.univ.filter fun c => ξ c = none).card : ℝ) < t then 1 else 0 with hfc
  have h1 := restrictStab W (net d lam W) hN U f0 ζ
  have h2 : stab ((net d lam W).restrict U) Finset.univ f0 (fun u => ζ u)
      = stab ((net d lam W).restrict U) Finset.univ f0 (fun _ => some 1) :=
    allOccupied _ _ hNU _ (harmonic_stab hNU f0) _ fun u => hζ u u.2
  have hrel : ((net d lam W).restrict U).relabel e = grid d lam (cube d r) := by
    unfold net grid Data.restrict Data.relabel
    congr 1
    ext i j
    show (if Adj (((e i : W)) : Site d) (((e j : W)) : Site d) then (1 : ℝ) / (2 * d) else 0) = _
    rw [he, he]
    exact if_congr (adj_add_right _ _ z) rfl rfl
  have h3 := stab_relabel ((net d lam W).restrict U) hNU e Finset.univ f0 (fun _ => some 1)
  have hfe : (fun ξ : Conf (cube d r) => f0 (ξ ∘ e.symm)) = fc := by
    funext ξ
    have : (Finset.univ.filter fun u : U => (ξ ∘ e.symm) u = none).card
        = (Finset.univ.filter fun c => ξ c = none).card :=
      Finset.card_equiv e.symm fun u => by simp
    simp only [hf0, hfc, this]
  rw [hrel, Finset.map_univ_equiv, hfe] at h3
  have h4 := sum_lawFrom_mul hC fc (fun _ => some 1)
  have h5 : ∀ y : cube d r → Bool, fc (ofPattern y) = if (occ y : ℝ) < t then 1 else 0 := by
    intro y
    have : (Finset.univ.filter fun c => ofPattern y c = none).card = occ y := by
      unfold occ
      congr 1
      refine Finset.filter_congr fun c _ => ?_
      unfold ofPattern
      cases y c <;> simp
    simp only [hfc, this]
  refine h1.trans (h2.trans (h3.symm.trans (h4.symm.trans ?_)))
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h5]
  split
  · rw [mul_one]; rfl
  · rw [mul_zero]

/-- The sites of the cube with a neighbour outside it are at most `2 d r^(d-1)`. -/
lemma card_boundary_le (z : Site d) (r : ℕ) (hr : 1 ≤ r) {W : Finset (Site d)} (B : Finset W)
    (hB : ∀ v ∈ B, (v : Site d) ∈ cubeAt d z r ∧
      ∃ w : Site d, w ∉ cubeAt d z r ∧ Adj w (v : Site d)) :
    B.card ≤ 2 * d * r ^ (d - 1) := by
  have mem : ∀ x : Site d, x ∈ cubeAt d z r ↔ ∀ i, 0 ≤ x i - z i ∧ x i - z i < r := by
    intro x
    unfold cubeAt ArwDensity.shift cube
    rw [Finset.mem_map_equiv, Fintype.mem_piFinset]
    simp [sub_eq_add_neg]
  set T : Finset (Site d) := Finset.univ.biUnion fun i : Fin d =>
    ({0, (r : ℤ) - 1} : Finset ℤ).biUnion fun a => (cube d r).filter fun x => x i = a with hT
  have h1 : B.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun v => (v : Site d) - z) (fun v hv => ?_)
      (fun a _ b _ h => Subtype.ext (sub_left_injective h))
    obtain ⟨hv1, w, hw, hadj⟩ := hB v hv
    rw [mem] at hv1 hw
    obtain ⟨i, hi⟩ := not_forall.1 hw
    have hvi := hv1 i
    have hle : (w i - (v : Site d) i).natAbs ≤ 1 :=
      (Finset.single_le_sum (f := fun k => (w k - (v : Site d) k).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hadj
    have hcube : (v : Site d) - z ∈ cube d r :=
      Fintype.mem_piFinset.2 fun k => Finset.mem_Ico.2 (hv1 k)
    have hval : (v : Site d) i - z i = 0 ∨ (v : Site d) i - z i = (r : ℤ) - 1 := by omega
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2
      ⟨(v : Site d) i - z i, ?_, Finset.mem_filter.2 ⟨hcube, rfl⟩⟩⟩
    rcases hval with h | h <;> simp [h]
  have h2 : ∀ i : Fin d, ∀ a ∈ ({0, (r : ℤ) - 1} : Finset ℤ),
      ((cube d r).filter fun x => x i = a).card = r ^ (d - 1) := by
    intro i a ha
    have ha' : a ∈ Finset.Ico (0 : ℤ) r := by
      rw [Finset.mem_insert, Finset.mem_singleton] at ha
      rw [Finset.mem_Ico]; omega
    unfold cube
    rw [Fintype.card_filter_piFinset_const_eq_of_mem _ i ha', Int.card_Ico, Fintype.card_fin]
    simp
  have h3 : T.card ≤ ∑ _i : Fin d, 2 * r ^ (d - 1) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun a ha => (h2 i a ha).le).trans ?_
    exact Nat.mul_le_mul_right _ Finset.card_le_two
  refine h1.trans (h3.trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- A cube inside the box has side at most `2 N + 1`. -/
lemma side_le (hd : 1 ≤ d) (z : Site d) (r n : ℕ) (hr : 1 ≤ r) (h : cubeAt d z r ⊆ box d n) :
    r ≤ 2 * n + 1 := by
  set i : Fin d := ⟨0, hd⟩
  have key : ∀ k : ℕ, k < r → -(n : ℤ) ≤ z i + k ∧ z i + k ≤ n := by
    intro k hk
    have hc : (fun _ => (k : ℤ)) ∈ cube d r :=
      Fintype.mem_piFinset.2 fun _ => Finset.mem_Ico.2 ⟨by positivity, by exact_mod_cast hk⟩
    have := h (Finset.mem_map_of_mem (Equiv.addRight z).toEmbedding hc)
    have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 this i)
    simpa [add_comm] using this
  have h1 := key 0 (by omega)
  have h2 := key (r - 1) (by omega)
  omega

/-- The number of choices of the incoming numbers is beaten by the concentration. -/
lemma choices_le (d N r k : ℕ) (cD : ℝ) (hd : 1 ≤ d) (hN : 1 ≤ N) (hr : 1 ≤ r) (hcD : 0 < cD)
    (hk : k ≤ 2 * d * r ^ (d - 1))
    (hC : 4 * d * (3 * d + 4) / cD * Real.log (2 * N) ≤ r) :
    (((N ^ (3 * d + 4) + 1) ^ k : ℕ) : ℝ) * Real.exp (-cD * (r : ℝ) ^ d)
      ≤ Real.exp (-(cD / 2) * (r : ℝ) ^ d) := by
  set M := N ^ (3 * d + 4)
  have hM : 1 ≤ M := Nat.one_le_pow _ _ hN
  have hM2 : M + 1 ≤ (2 * N) ^ (3 * d + 4) := by
    have : 2 ≤ 2 ^ (3 * d + 4) := le_self_pow (by omega : (1 : ℕ) ≤ 2) (by omega)
    rw [mul_pow]
    calc M + 1 ≤ 2 * M := by omega
      _ ≤ 2 ^ (3 * d + 4) * M := Nat.mul_le_mul_right _ this
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have h1 : Real.log ((M + 1 : ℕ) : ℝ) ≤ (3 * d + 4) * Real.log (2 * N) := by
    have h : ((M + 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (3 * d + 4) := by exact_mod_cast hM2
    refine (Real.log_le_log (by positivity) h).trans_eq ?_
    rw [Real.log_pow]; push_cast; ring
  have h2 : (((M + 1) ^ k : ℕ) : ℝ) ≤ Real.exp (cD / 2 * (r : ℝ) ^ d) := by
    rw [Nat.cast_pow, ← Real.exp_log (show (0 : ℝ) < ((M + 1 : ℕ) : ℝ) by positivity),
      ← Real.exp_nat_mul, Real.exp_le_exp]
    have hk' : (k : ℝ) ≤ 2 * d * (r : ℝ) ^ (d - 1) := by exact_mod_cast hk
    have h3 : 4 * d * (3 * d + 4) * Real.log (2 * N) ≤ cD * r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hcD] at hC
      linarith
    have h4 : (r : ℝ) ^ d = (r : ℝ) ^ (d - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    calc (k : ℝ) * Real.log ((M + 1 : ℕ) : ℝ)
        ≤ (2 * d * (r : ℝ) ^ (d - 1)) * ((3 * d + 4) * Real.log (2 * N)) :=
          mul_le_mul hk' h1 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M + 1)))
            (by positivity)
      _ = (r : ℝ) ^ (d - 1) * (4 * d * (3 * d + 4) * Real.log (2 * N)) / 2 := by ring
      _ ≤ (r : ℝ) ^ (d - 1) * (cD * r) / 2 := by
          gcongr
      _ = cD / 2 * (r : ℝ) ^ d := by rw [h4]; ring
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  ring_nf

theorem After_holds : After := by
  intro hDT _ hTT d lam hd2 hlam δ hδ
  have hd : 1 ≤ d := by omega
  obtain ⟨_, _, hconc⟩ := hDT d lam hd2 hlam
  obtain ⟨cD, hcD, n0, hn0, hconc⟩ := hconc δ hδ
  obtain ⟨CT, cT, hcT, hT⟩ := hTT d lam hd2 hlam
  refine ⟨4 * d * (3 * d + 4) / cD, 1 + max CT 0, min (cD / 2) (cT / 3 ^ d),
    lt_min (by positivity) (by positivity), n0, ?_⟩
  intro N r hN hr hC z hD η0 hη0
  have hr1 : 1 ≤ r := le_trans hn0 hr
  set D := cubeAt d z r with hDdef
  set U : Finset (box d N) := Finset.univ.filter fun v => (v : Site d) ∈ D with hU
  set B : Finset (box d N) :=
    U.filter fun v => ∃ w : Site d, w ∉ D ∧ Adj w (v : Site d) with hBdef
  have hNet : Admissible (net d lam (box d N)) := gridAdmissible d hd lam hlam _
  set t : ℝ := ((rhoC d lam : ℝ) - δ) * (r : ℝ) ^ d with ht
  set f0 : Conf U → ℝ :=
    fun ξ => if ((Finset.univ.filter fun u : U => ξ u = none).card : ℝ) < t then 1 else 0
    with hf0
  -- the event is read on the cube
  have hf : (fun η => if occIn d (box d N) D η < t then (1 : ℝ) else 0)
      = fun η : Conf (box d N) => f0 (fun u => η u) := by
    funext η
    have : (Finset.univ.filter fun x : box d N => (x : Site d) ∈ D ∧ η x = none).card
        = (Finset.univ.filter fun u : U => η u = none).card := by
      refine Finset.card_bij (fun x hx => ⟨x, ?_⟩) (fun x hx => ?_) (fun a _ b _ h => ?_)
        (fun u hu => ?_)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.1⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.2⟩
      · exact congrArg Subtype.val h
      · refine ⟨u.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact ⟨(Finset.mem_filter.1 u.2).2, (Finset.mem_filter.1 hu).2⟩
    simp only [occIn, hf0, this]
  rw [hf]
  set f : Conf (box d N) → ℝ := fun η => f0 (fun u => η u) with hfdef
  set η := addOn d (box d N) D η0 with hη
  set M := N ^ (3 * d + 4) with hM
  have f01 : ∀ ζ, 0 ≤ f ζ ∧ f ζ ≤ 1 := fun ζ => by
    simp only [hfdef, hf0]; split <;> norm_num
  have hfU : ∀ ζ ζ' : Conf (box d N), (∀ u ∈ U, ζ u = ζ' u) →
      stab (net d lam (box d N)) U f ζ = stab (net d lam (box d N)) U f ζ' := by
    intro ζ ζ' h
    rw [restrictStab _ _ hNet U f0 ζ, restrictStab _ _ hNet U f0 ζ']
    congr 1
    funext u
    exact h u u.2
  have hBP : ∀ y ∉ U, ∀ j ∈ U, (net d lam (box d N)).P y j ≠ 0 → j ∈ B := by
    intro y hy j hj hP
    refine Finset.mem_filter.2 ⟨hj, y, fun h => hy ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    · by_contra h
      exact hP (ite_eq_right h)
  have key := stab_le_phi hNet (fun ζ => (f01 ζ).1) (fun ζ => (f01 ζ).2) hfU hBP M η
  -- the concentration on the cube
  set e : cube d r ≃ U :=
    { toFun := fun c => ⟨⟨c.1 + z, hD (Finset.mem_map_of_mem (Equiv.addRight z).toEmbedding c.2)⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Finset.mem_map_of_mem (Equiv.addRight z).toEmbedding c.2⟩⟩
      invFun := fun u => ⟨u.1.1 - z, by
        have := (Finset.mem_filter.1 u.2).2
        rw [hDdef, cubeAt, ArwDensity.shift, Finset.mem_map_equiv] at this
        simpa [sub_eq_add_neg] using this⟩
      left_inv := fun c => by simp
      right_inv := fun u => by simp } with he
  have hC' : Admissible (grid d lam (cube d r)) := gridAdmissible d hd lam hlam _
  have hne : (cube d r).Nonempty :=
    ⟨0, Fintype.mem_piFinset.2 fun _ => Finset.mem_Ico.2 ⟨le_rfl, by
      rw [Pi.zero_apply]; exact_mod_cast hr1⟩⟩
  have hw := lawIsProbability _ (grid d lam (cube d r)) hC' (fun _ => 1)
  have hstat : ArwThermodynamic.IsStationary d lam (cube d r) (wired d lam (cube d r)) :=
    ⟨hw.1, hw.2, (driven_stationary d lam hd hlam _ hne).1⟩
  have hrd : (0 : ℝ) < (r : ℝ) ^ d := pow_pos (by exact_mod_cast hr1) _
  have hconc' : ∑ y ∈ Finset.univ.filter (fun y : cube d r → Bool => (occ y : ℝ) < t),
      wired d lam (cube d r) y ≤ Real.exp (-cD * (r : ℝ) ^ d) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
      fun y _ _ => hw.1 y) (hconc r hr _ hstat)
    have h := (Finset.mem_filter.1 hy).2
    rw [ht, ← div_lt_iff₀ hrd] at h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_abs.2 (Or.inr (by linarith))⟩
  have hg : ∀ h : box d N → ℕ,
      stab (net d lam (box d N)) U f (addv h η) ≤ Real.exp (-cD * (r : ℝ) ^ d) := by
    intro h
    refine le_of_eq_of_le (stab_cube_eq d lam hd hlam z r U e (fun _ => rfl) t _
      fun u hu => actives_addv h η u ?_) hconc'
    have hu' : (u : Site d) ∈ D := (Finset.mem_filter.1 hu).2
    simp only [hη, addOn, ite_eq_left hu']
    cases η0 u <;> simp [arrive, actives]
  have hphi : phi (stab (net d lam (box d N)) U f) B M η
      ≤ (((M + 1) ^ B.card : ℕ) : ℝ) * Real.exp (-cD * (r : ℝ) ^ d) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun h _ => hg h).trans_eq ?_
    rw [card_boxVecs, nsmul_eq_mul]
  have hB : B.card ≤ 2 * d * r ^ (d - 1) :=
    card_boundary_le d z r hr1 B fun v hv =>
      ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).2, (Finset.mem_filter.1 hv).2⟩
  have h1 := hphi.trans (choices_le d N r B.card cD hd hN hr1 hcD hB hC)
  -- the number of instructions, after waking every sleeper
  set k : box d N → ℕ := fun v => (η v).getD 1 with hk
  have hwake : Woken η (fun v => some (k v)) := fun i => by
    cases h : η i with
    | none => exact Or.inr ⟨rfl, by simp [hk, h]⟩
    | some m => exact Or.inl (by simp [hk, h])
  have hk2 : ∑ v, k v ≤ 2 * (box d N).card := by
    refine (Finset.sum_le_card_nsmul _ _ 2 fun v _ => ?_).trans_eq ?_
    · have h0 := hη0 v
      simp only [hk, hη, addOn]
      cases h : η0 v with
      | none => split <;> simp [arrive]
      | some m =>
        rw [h] at h0
        have : m = 0 := h0
        subst this
        split <;> simp [arrive]
    · rw [Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  have h2 : manyUses (net d lam (box d N)) M η
      ≤ CT * Real.exp (-cT * (N : ℝ) ^ (2 * d)) :=
    (manyUses_woken hNet M hwake).trans (hT N hN (box d N) subset_rfl k hk2)
  have h3 : min (cD / 2) (cT / 3 ^ d) * (r : ℝ) ^ d ≤ cT * (N : ℝ) ^ (2 * d) := by
    have hr3 : r ≤ 3 * N := by
      have := side_le d hd z r N hr1 hD
      omega
    have hr3' : (r : ℝ) ≤ 3 * N := by exact_mod_cast hr3
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    calc min (cD / 2) (cT / 3 ^ d) * (r : ℝ) ^ d ≤ cT / 3 ^ d * (3 * (N : ℝ)) ^ d :=
          mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ (by positivity) hr3' _)
            (by positivity) (by positivity)
      _ = cT * (N : ℝ) ^ d := by rw [mul_pow]; field_simp
      _ ≤ cT * (N : ℝ) ^ (2 * d) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN' (by omega)) hcT.le
  have h4 : Real.exp (-(cD / 2) * (r : ℝ) ^ d)
      ≤ Real.exp (-min (cD / 2) (cT / 3 ^ d) * (r : ℝ) ^ d) := by
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hrd.le
  have h5 : CT * Real.exp (-cT * (N : ℝ) ^ (2 * d))
      ≤ max CT 0 * Real.exp (-min (cD / 2) (cT / 3 ^ d) * (r : ℝ) ^ d) := by
    refine mul_le_mul (le_max_left _ _) ?_ (Real.exp_pos _).le (le_max_right _ _)
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    exact h3
  rw [add_mul, one_mul]
  exact key.trans (add_le_add (h1.trans h4) (h2.trans h5))

end ArwLocalization
