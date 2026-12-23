/-
The minimiser with the smallest stream reaches the grid from every dual vertex.

The stream of a minimiser is taken relative to the given one and normalised to vanish on the grid. It is integer
valued and it changes by at most one along an edge, so its sum over a period is bounded below. At a minimiser
with the least sum, the faces from which the grid is not reached can be lowered by one if there are any.
Only the fact that the lifts of the cycles form a nonempty periodic set is used here: that two minimisers agree on
them is not needed for existence.
-/
import FinalRotors.C
import FinalRotors.X24a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace G1d1

/-- The field whose quarter-turn is minus the gradient of `P`. -/
private def curl (P : Z2 → ℝ) : Fin 2 → Z2 → ℝ :=
  fun i x => if i = 0 then P (x - unitStep 1) - P x else P x - P (x - unitStep 0)

private lemma dualRot_curl (P : Z2 → ℝ) (i : Fin 2) (f : Z2) :
    dualRot (curl P) i f = -(P (f + unitStep i) - P f) := by
  fin_cases i <;> simp [dualRot, curl]

private lemma dualRot_add (F G : Fin 2 → Z2 → ℝ) (i : Fin 2) (f : Z2) :
    dualRot (fun i x => F i x + G i x) i f = dualRot F i f + dualRot G i f := by
  fin_cases i <;> simp [dualRot] <;> ring

private lemma divg_curl (P : Z2 → ℝ) (x : Z2) : divg (curl P) x = 0 := by
  have e : x - unitStep 0 - unitStep 1 = x - unitStep 1 - unitStep 0 := by abel
  have c0 : ∀ y, curl P 0 y = P (y - unitStep 1) - P y := fun y => by simp [curl]
  have c1 : ∀ y, curl P 1 y = P y - P (y - unitStep 0) := fun y => by simp [curl]
  unfold divg
  rw [Fin.sum_univ_two, c0, c0, c1, c1, e]
  ring

private lemma per_curl {q : Z2} {P : Z2 → ℝ} (hP : ∀ x z, P (x + mulG q z) = P x) : Periodic q (curl P) := by
  intro i x z
  have e : ∀ j, x + mulG q z - unitStep j = x - unitStep j + mulG q z := fun j => by abel
  simp only [curl, e, hP]

/-- Adding the curl of a periodic integer function keeps the class. -/
private lemma inE_add_curl (hB : torusBasics) {q m : Z2} {c : ℂ} {k : Z2} {F : Fin 2 → Z2 → ℝ} (hq : q ≠ 0)
    (hF : InE q m c k F) {P : Z2 → ℝ} (hP : ∀ x z, P (x + mulG q z) = P x) (hZ : ∀ x, ∃ n : ℤ, P x = n) :
    InE q m c k (fun i x => F i x + curl P i x) := by
  obtain ⟨hfin, -, -, hshift, -⟩ := hB q hq
  refine ⟨fun i x z => ?_, ?_, fun x => ?_, fun x => ?_⟩
  · simp only [hF.per i x z, per_curl hP i x z]
  · have h0 : ∀ i : Fin 2, ∑ x ∈ hfin.toFinset, curl P i x = 0 := by
      intro i
      have h : ∀ j, ∑ x ∈ hfin.toFinset, P (x - unitStep j) = ∑ x ∈ hfin.toFinset, P x := by
        intro j
        have h := hshift P hP (-unitStep j)
        rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin] at h
        simpa only [← sub_eq_add_neg] using h
      fin_cases i
      · simp [curl, h]
      · simp [curl, h]
    have m0 := hF.mean_zero
    unfold mean at m0 ⊢
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at m0 ⊢
    have e : ∑ x ∈ hfin.toFinset, (((F 0 x + curl P 0 x : ℝ) : ℂ) + ((F 1 x + curl P 1 x : ℝ) : ℂ) * I)
        = ∑ x ∈ hfin.toFinset, ((F 0 x : ℂ) + (F 1 x : ℂ) * I) := by
      have s : ∀ x : Z2, ((F 0 x + curl P 0 x : ℝ) : ℂ) + ((F 1 x + curl P 1 x : ℝ) : ℂ) * I
          = ((F 0 x : ℂ) + (F 1 x : ℂ) * I) + ((curl P 0 x : ℂ) + (curl P 1 x : ℂ) * I) := by
        intro x
        push_cast
        ring
      have zero : ∑ x ∈ hfin.toFinset, ((curl P 0 x : ℂ) + (curl P 1 x : ℂ) * I) = 0 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, h0 0, h0 1]
        simp
      simp only [s]
      rw [Finset.sum_add_distrib, zero, add_zero]
    exact (congrArg (· / (NN q : ℂ)) e).trans m0
  · have e : divg (fun i x => F i x + curl P i x) x = divg F x + divg (curl P) x := by
      unfold divg
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hF.sol, divg_curl, add_zero]
  · have int : ∀ i, ∃ n : ℤ, curl P i x = n := by
      intro i
      obtain ⟨a, ha⟩ := hZ x
      obtain ⟨b0, hb0⟩ := hZ (x - unitStep 0)
      obtain ⟨b1, hb1⟩ := hZ (x - unitStep 1)
      fin_cases i
      · exact ⟨b1 - a, by simp [curl, ha, hb1]⟩
      · exact ⟨a - b0, by simp [curl, ha, hb0]⟩
    obtain ⟨⟨n0, h0⟩, ⟨n1, h1⟩⟩ := hF.cls x
    obtain ⟨d0, g0⟩ := int 0
    obtain ⟨d1, g1⟩ := int 1
    refine ⟨⟨n0 + d0, ?_⟩, ⟨n1 + d1, ?_⟩⟩
    · show F 0 x + curl P 0 x - _ = _
      rw [Int.cast_add, ← h0, ← g0]
      ring
    · show F 1 x + curl P 1 x - _ = _
      rw [Int.cast_add, ← h1, ← g1]
      ring

/-- An integer function that changes by at most one along every edge. -/
private lemma lip {H : Z2 → ℤ} (h : ∀ i f, |H (f + unitStep i) - H f| ≤ 1) (f g : Z2) :
    |H f - H g| ≤ |f 0 - g 0| + |f 1 - g 1| := by
  have line : ∀ (i : Fin 2) (n : ℤ) (x : Z2), |H (x + n • unitStep i) - H x| ≤ |n| := by
    intro i n x
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have e : x + ((n : ℤ) + 1) • unitStep i = x + (n : ℤ) • unitStep i + unitStep i := by
        rw [add_smul, one_smul, add_assoc]
      have s := h i (x + (n : ℤ) • unitStep i)
      rw [← e] at s
      have t := abs_sub_le (H (x + ((n : ℤ) + 1) • unitStep i)) (H (x + (n : ℤ) • unitStep i)) (H x)
      have u : |(n : ℤ) + 1| = |(n : ℤ)| + 1 := by
        rw [abs_of_nonneg (show (0 : ℤ) ≤ (n : ℤ) + 1 by positivity),
          abs_of_nonneg (show (0 : ℤ) ≤ (n : ℤ) by positivity)]
      omega
    | pred n ih =>
      have e : x + (-(n : ℤ) - 1) • unitStep i + unitStep i = x + (-(n : ℤ)) • unitStep i := by
        rw [sub_smul, one_smul]
        abel
      have s := h i (x + (-(n : ℤ) - 1) • unitStep i)
      rw [e, abs_sub_comm] at s
      have t := abs_sub_le (H (x + (-(n : ℤ) - 1) • unitStep i)) (H (x + (-(n : ℤ)) • unitStep i)) (H x)
      have u : |-(n : ℤ) - 1| = |-(n : ℤ)| + 1 := by
        rw [abs_of_nonpos (show -(n : ℤ) - 1 ≤ 0 by omega), abs_of_nonpos (show -(n : ℤ) ≤ 0 by omega)]
        ring
      omega
  set x : Z2 := g + (f 0 - g 0) • unitStep 0 with hx
  have e : f = x + (f 1 - g 1) • unitStep 1 := by
    funext t
    fin_cases t <;> simp [hx, unitStep]
  have a := line 0 (f 0 - g 0) g
  have b := line 1 (f 1 - g 1) x
  rw [← hx] at a
  rw [← e] at b
  have t := abs_sub_le (H f) (H x) (H g)
  omega

end G1d1

open G1d1 X24a in
theorem canonReach_of (hB : torusBasics) (hE : etaEnergy) : canonReach := by
  intro q m c hq _ k ℓ hk F a hF ha hη h cyc _
  have q0 := prim_ne hq
  obtain ⟨hfin, -, hcover, -, -⟩ := hB q q0
  obtain ⟨Pa, hPa, ea⟩ := ha.grad
  have aper : Periodic q a := ea ▸ per_grad hPa
  -- every minimiser gives values `±1/2`
  have minE : ∀ F', IsMinE q m c k F' → energy q F' = energy q F :=
    fun F' h' => le_antisymm (h'.2 F hF.1) (hF.2 F' h'.1)
  have total : energy q F + energy q a = (NN q - 1) / 2 := (hE q m c hq k ℓ hk F a hF.1 ha).2.2 hη
  have halfOf : ∀ F', IsMinE q m c k F' → Half (etaOf q k ℓ F' a) := by
    intro F' h'
    refine (hE q m c hq k ℓ hk F' a h'.1 ha).2.1 ?_
    rw [minE F' h', total]
  set V := onGrid q cyc with hV
  have Vper : ∀ v ∈ V, ∀ z, v + mulG q z ∈ V := by
    rintro v ⟨j, n, w, rfl⟩ z
    exact ⟨j, n, w + z, by rw [mulG_add, add_assoc]⟩
  have v0 : (cyc 0).x 0 ∈ V := ⟨0, 0, 0, by rw [mulG_zero, add_zero]⟩
  -- the streams
  set Stream : (Fin 2 → Z2 → ℝ) → (Z2 → ℤ) → Prop := fun F' H =>
    IsMinE q m c k F' ∧ (∀ f z, H (f + mulG q z) = H f) ∧ (∀ v ∈ V, H v = 0) ∧
      ∀ i f, (H (f + unitStep i) : ℝ) - H f = dualRot F' i f - dualRot F i f with hStream
  have small : ∀ F' H, Stream F' H → ∀ i f, |H (f + unitStep i) - H f| ≤ 1 := by
    intro F' H s i f
    have e : dualRot F' i f - dualRot F i f
        = dualRot (etaOf q k ℓ F' a) i f - dualRot (etaOf q k ℓ F a) i f := by
      fin_cases i <;> simp [dualRot, etaOf, constField] <;> ring
    have h1 := half_dualRot (halfOf F' s.1) i f
    have h2 := half_dualRot hη i f
    have le : |(H (f + unitStep i) : ℝ) - H f| ≤ 1 := by
      rw [s.2.2.2 i f, e, abs_le]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
    exact_mod_cast le
  set σ : (Z2 → ℤ) → ℤ := fun H => ∑ f ∈ hfin.toFinset, H f with hσ
  have bdd : ∃ b : ℤ, ∀ s, (∃ F' H, Stream F' H ∧ s = σ H) → b ≤ s := by
    refine ⟨∑ f ∈ hfin.toFinset, -(|f 0 - (cyc 0).x 0 0| + |f 1 - (cyc 0).x 0 1|), ?_⟩
    rintro s ⟨F', H, st, rfl⟩
    refine Finset.sum_le_sum fun f _ => ?_
    have l := lip (small F' H st) f ((cyc 0).x 0)
    rw [st.2.2.1 _ v0, sub_zero] at l
    have := neg_le_abs (H f)
    omega
  have start : Stream F (fun _ => 0) :=
    ⟨hF, fun _ _ => rfl, fun _ _ => rfl, fun i f => by simp⟩
  obtain ⟨s, ⟨F', H, st, rfl⟩, least⟩ :=
    Int.exists_least_of_bdd (P := fun s => ∃ F' H, Stream F' H ∧ s = σ H) bdd ⟨σ fun _ => 0, F, fun _ => 0, start, rfl⟩
  refine ⟨F', st.1, ?_⟩
  set β := dualRot (etaOf q k ℓ F' a) with hβ
  by_contra bad
  rw [not_forall] at bad
  obtain ⟨f0, hf0⟩ := bad
  classical
  set S : Set Z2 := {f | ¬ ∃ v ∈ V, Relation.ReflTransGen (DStep β) f v} with hS
  have f0S : f0 ∈ S := hf0
  have closed : ∀ f ∈ S, ∀ d, 0 < stepVal β f d → f + step d ∈ S := by
    intro f hf d hd
    rintro ⟨v, hv, path⟩
    exact hf ⟨v, hv, Relation.ReflTransGen.head ⟨d, rfl, hd⟩ path⟩
  have offV : ∀ v ∈ V, v ∉ S := fun v hv h => h ⟨v, hv, Relation.ReflTransGen.refl⟩
  have eper : Periodic q (etaOf q k ℓ F' a) := by
    intro i x z
    simp only [etaOf, st.1.1.per i x z, aper i x z, constField]
  have βper : Periodic q β := by
    intro i x z
    have e : ∀ j, x + mulG q z + unitStep j = x + unitStep j + mulG q z := fun j => by abel
    fin_cases i <;> simp [hβ, dualRot, e, eper _ _ z]
  have valper : ∀ x z d, stepVal β (x + mulG q z) d = stepVal β x d := by
    intro x z d
    have e : ∀ j, x + mulG q z - unitStep j = x - unitStep j + mulG q z := fun j => by abel
    fin_cases d <;> simp [stepVal, e, βper _ _ z]
  have shift : ∀ (z : Z2) (f v : Z2), Relation.ReflTransGen (DStep β) f v →
      Relation.ReflTransGen (DStep β) (f + mulG q z) (v + mulG q z) := by
    intro z f v p
    have one : ∀ x y, DStep β x y → DStep β (x + mulG q z) (y + mulG q z) := by
      rintro x y ⟨d, rfl, hd⟩
      refine ⟨d, add_right_comm _ _ _, ?_⟩
      rwa [valper]
    induction p with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ s ih => exact ih.tail (one _ _ s)
  have Sper : ∀ f z, f + mulG q z ∈ S ↔ f ∈ S := by
    have one : ∀ f z, f ∈ S → f + mulG q z ∈ S := by
      intro f z hf
      rintro ⟨v, hv, p⟩
      have p' := shift (-z) _ _ p
      rw [mulG_neg, add_neg_cancel_right] at p'
      refine hf ⟨v + -mulG q z, ?_, p'⟩
      rw [← mulG_neg]
      exact Vper v hv _
    intro f z
    refine ⟨fun h => ?_, one f z⟩
    have := one _ (-z) h
    rwa [mulG_neg, add_neg_cancel_right] at this
  set P : Z2 → ℝ := fun f => if f ∈ S then 1 else 0 with hP
  have Pper : ∀ x z, P (x + mulG q z) = P x := fun x z => by simp only [hP, Sper]
  have PZ : ∀ x, ∃ n : ℤ, P x = n := by
    intro x
    by_cases h : x ∈ S
    · exact ⟨1, by simp [hP, h]⟩
    · exact ⟨0, by simp [hP, h]⟩
  set G : Fin 2 → Z2 → ℝ := fun i x => F' i x + curl P i x with hG
  have GE : InE q m c k G := inE_add_curl hB q0 st.1.1 Pper PZ
  have etaG : ∀ i x, etaOf q k ℓ G a i x = etaOf q k ℓ F' a i x + curl P i x := by
    intro i x
    simp only [etaOf, hG]
    ring
  have Gh : Half (etaOf q k ℓ G a) := by
    intro i x
    set η' := etaOf q k ℓ F' a with hη'
    have h' : Half η' := halfOf F' st.1
    rw [etaG]
    -- an edge between a face of `S` and a face outside has the value that points into `S`
    have into : ∀ f d, f ∈ S → f + step d ∉ S → ¬ 0 < stepVal β f d :=
      fun f d hf hg pos => hg (closed f hf d pos)
    fin_cases i
    · change η' 0 x + curl P 0 x = 1 / 2 ∨ η' 0 x + curl P 0 x = -(1 / 2)
      have c0 : curl P 0 x = P (x - unitStep 1) - P x := by simp [curl]
      have val : β 1 (x - unitStep 1) = η' 0 x := by simp [hβ, ← hη', dualRot]
      rw [c0]
      by_cases hx : x ∈ S <;> by_cases hy : x - unitStep 1 ∈ S
      · simpa [hP, hx, hy] using h' 0 x
      · have n := into x 3 hx (by rwa [step_three])
        have v : stepVal β x 3 = -η' 0 x := by
          rw [← val]
          simp [stepVal]
        rw [v] at n
        rcases h' 0 x with e | e
        · right
          simp [hP, hx, hy, e] <;> norm_num
        · exact absurd (by rw [e]; norm_num) n
      · have n := into (x - unitStep 1) 1 hy (by rwa [step_unit1, sub_add_cancel])
        have v : stepVal β (x - unitStep 1) 1 = η' 0 x := by
          rw [← val]
          simp [stepVal]
        rw [v] at n
        rcases h' 0 x with e | e
        · exact absurd (by rw [e]; norm_num) n
        · left
          simp [hP, hx, hy, e] <;> norm_num
      · simpa [hP, hx, hy] using h' 0 x
    · change η' 1 x + curl P 1 x = 1 / 2 ∨ η' 1 x + curl P 1 x = -(1 / 2)
      have c1 : curl P 1 x = P x - P (x - unitStep 0) := by simp [curl]
      have val : β 0 (x - unitStep 0) = -η' 1 x := by simp [hβ, ← hη', dualRot]
      rw [c1]
      by_cases hx : x ∈ S <;> by_cases hy : x - unitStep 0 ∈ S
      · simpa [hP, hx, hy] using h' 1 x
      · have n := into x 2 hx (by rwa [step_two])
        have v : stepVal β x 2 = η' 1 x := by
          have : stepVal β x 2 = -β 0 (x - unitStep 0) := by simp [stepVal]
          rw [this, val, neg_neg]
        rw [v] at n
        rcases h' 1 x with e | e
        · exact absurd (by rw [e]; norm_num) n
        · left
          simp [hP, hx, hy, e] <;> norm_num
      · have n := into (x - unitStep 0) 0 hy (by rwa [step_unit0, sub_add_cancel])
        have v : stepVal β (x - unitStep 0) 0 = -η' 1 x := by
          rw [← val]
          simp [stepVal]
        rw [v] at n
        rcases h' 1 x with e | e
        · right
          simp [hP, hx, hy, e] <;> norm_num
        · exact absurd (by rw [e]; norm_num) n
      · simpa [hP, hx, hy] using h' 1 x
  have Gmin : IsMinE q m c k G := by
    have t := (hE q m c hq k ℓ hk G a GE ha).2.2 Gh
    have e : energy q G = energy q F := by linarith
    exact ⟨GE, fun F'' h'' => e ▸ hF.2 F'' h''⟩
  set H' : Z2 → ℤ := fun f => H f - (if f ∈ S then 1 else 0) with hH'
  have cast : ∀ f, (H' f : ℝ) = H f - P f := by
    intro f
    simp only [hH', hP]
    push_cast
    split_ifs <;> simp
  have st' : Stream G H' := by
    refine ⟨Gmin, fun f z => ?_, fun v hv => ?_, fun i f => ?_⟩
    · simp only [hH', st.2.1, Sper]
    · simp only [hH', st.2.2.1 v hv, if_neg (offV v hv), sub_zero]
    · rw [cast, cast, hG, dualRot_add, dualRot_curl]
      have := st.2.2.2 i f
      linarith
  have le := least _ ⟨G, H', st', rfl⟩
  have lt : σ H' < σ H := by
    obtain ⟨y, hy, z, e⟩ := hcover f0
    have yS : y ∈ S := (Sper y z).1 (e ▸ f0S)
    refine Finset.sum_lt_sum (fun f _ => ?_) ⟨y, hfin.mem_toFinset.2 hy, ?_⟩
    · simp only [hH']
      split_ifs <;> omega
    · simp only [hH', if_pos yS]
      omega
  omega

end FinalRotors

#print axioms FinalRotors.canonReach_of
