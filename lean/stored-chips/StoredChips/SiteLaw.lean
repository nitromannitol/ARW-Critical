import StoredChips.Defs
import StoredChips.FiniteExtension

/-!
The two-sided stationary chain of a rule.

The law of a window of `n + 1` consecutive letters is built letter by letter from an invariant
probability. Dropping the last letter of a window gives the window law back by construction, and
dropping the first one gives it back by invariance. So the laws on finite sets of indices are a
projective family, and its limit on `ℤ` lives on the sequences which rise by at most one.
-/

open MeasureTheory
open scoped ENNReal

namespace HeightStacks

open StoredChips (Rule)

variable (R : Rule) (mu : PMF (Fin (R.B + 1)))

local notation "A" => Fin (R.B + 1)

/-- The law of `n + 1` consecutive letters of the chain started from `mu`. -/
noncomputable def windowLaw : (n : ℕ) → PMF (Fin (n + 1) → Fin (R.B + 1))
  | 0 => mu.map fun x _ => x
  | n + 1 => (windowLaw n).bind fun g => (R.K (g (Fin.last n))).map (Fin.snoc g)

theorem windowLaw_init (n : ℕ) :
    (windowLaw R mu (n + 1)).map (Fin.init (α := fun _ => A)) = windowLaw R mu n := by
  rw [windowLaw.eq_2, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (windowLaw R mu n)]
  refine congrArg _ (funext fun g => ?_)
  rw [PMF.map_comp]
  have h : Fin.init (α := fun _ => A) ∘ Fin.snoc (α := fun _ => A) g = Function.const _ g :=
    funext fun x => Fin.init_snoc (α := fun _ => A) x g
  rw [h, PMF.map_const]

variable {R mu}

theorem windowLaw_tail (hmu : mu.bind R.K = mu) (n : ℕ) :
    (windowLaw R mu (n + 1)).map (Fin.tail (α := fun _ => A)) = windowLaw R mu n := by
  induction n with
  | zero =>
    have h : ∀ g : Fin 1 → Fin (R.B + 1),
        ((R.K (g (Fin.last 0))).map (Fin.snoc (α := fun _ => A) g)).map (Fin.tail (α := fun _ => A))
          = (R.K (g 0)).map fun x _ => x := by
      intro g
      rw [PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun x => funext fun i => ?_)
      rw [Subsingleton.elim i (Fin.last 0)]
      exact Fin.snoc_last (α := fun _ => A) x g
    rw [windowLaw.eq_2, PMF.map_bind, funext h]
    change (mu.map fun x _ => x).bind
      (fun g : Fin 1 → Fin (R.B + 1) => (R.K (g 0)).map fun x _ => x) = mu.map fun x _ => x
    rw [PMF.bind_map]
    change mu.bind (fun y => (R.K y).map fun x (_ : Fin 1) => x) = _
    rw [← PMF.map_bind, hmu]
  | succ n ih =>
    have h : ∀ g : Fin (n + 2) → Fin (R.B + 1),
        ((R.K (g (Fin.last (n + 1)))).map (Fin.snoc (α := fun _ => A) g)).map
            (Fin.tail (α := fun _ => A))
          = (R.K (Fin.tail (α := fun _ => A) g (Fin.last n))).map
            (Fin.snoc (α := fun _ => A) (Fin.tail (α := fun _ => A) g)) := by
      intro g
      rw [PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun x => funext fun i => ?_)
      induction i using Fin.lastCases with
      | last => simp only [Function.comp_apply, Fin.tail, Fin.succ_last, Fin.snoc_last]
      | cast i => simp only [Function.comp_apply, Fin.tail, Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [windowLaw.eq_2, PMF.map_bind, funext h]
    change (windowLaw R mu (n + 1)).bind
      ((fun g' => (R.K (g' (Fin.last n))).map (Fin.snoc (α := fun _ => A) g'))
        ∘ Fin.tail (α := fun _ => A)) = _
    rw [← PMF.bind_map, ih]
    rfl

theorem windowLaw_apply (n : ℕ) (h : Fin (n + 1) → Fin (R.B + 1)) :
    windowLaw R mu n h = mu (h 0) * ∏ i : Fin n, R.K (h i.castSucc) (h i.succ) := by
  induction n with
  | zero =>
    rw [windowLaw, PMF.map_apply, tsum_eq_single (h 0)]
    · have e : h = fun _ => h 0 := funext fun i => congrArg h (Fin.fin_one_eq_zero i)
      simp [← e]
    · intro x hx
      exact ite_eq_right fun e => hx (by rw [e])
  | succ n ih =>
    have hK : ((R.K (Fin.init h (Fin.last n))).map (Fin.snoc (Fin.init h))) h
        = R.K (h (Fin.last n).castSucc) (h (Fin.last (n + 1))) := by
      rw [PMF.map_apply, tsum_eq_single (h (Fin.last (n + 1)))]
      · rw [ite_eq_left (Fin.snoc_init_self h).symm]
        rfl
      · intro x hx
        refine ite_eq_right fun e => hx ?_
        have := congrFun e (Fin.last (n + 1))
        rw [Fin.snoc_last] at this
        exact this.symm
    rw [windowLaw.eq_2, PMF.bind_apply, tsum_eq_single (Fin.init h), ih, hK, Fin.prod_univ_castSucc,
      mul_assoc]
    · simp only [Fin.init, Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
    · intro g hg
      refine mul_eq_zero_of_right _ ((PMF.apply_eq_zero_iff _ _).2 fun hm => hg ?_)
      obtain ⟨x, -, hx⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
      rw [← hx, Fin.init_snoc]

/-- The place of the index `k` in the window from `a` to `a + n`. -/
def windowIndex (a : ℤ) (n : ℕ) (k : ℤ) : Fin (n + 1) := ⟨min (k - a).toNat n, by omega⟩

variable (R mu) in
/-- The law of the letters at the indices in `J`, read from the window from `a` to `a + n`. -/
noncomputable def readLaw (a : ℤ) (n : ℕ) (J : Finset ℤ) : PMF (J → Fin (R.B + 1)) :=
  (windowLaw R mu n).map fun g j => g (windowIndex a n j)

theorem readLaw_right {a : ℤ} {n : ℕ} {J : Finset ℤ}
    (hJ : ∀ j ∈ J, a ≤ j ∧ j ≤ a + n) : readLaw R mu a (n + 1) J = readLaw R mu a n J := by
  unfold readLaw
  conv_rhs => rw [← windowLaw_init, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun g => funext fun j => ?_)
  have := hJ j j.2
  exact congrArg g (Fin.ext (by simp [windowIndex]; omega))

theorem readLaw_left (hmu : mu.bind R.K = mu) {a : ℤ} {n : ℕ} {J : Finset ℤ}
    (hJ : ∀ j ∈ J, a ≤ j ∧ j ≤ a + n) : readLaw R mu (a - 1) (n + 1) J = readLaw R mu a n J := by
  unfold readLaw
  conv_rhs => rw [← windowLaw_tail hmu, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun g => funext fun j => ?_)
  have := hJ j j.2
  exact congrArg g (Fin.ext (by simp [windowIndex]; omega))

theorem readLaw_widen (hmu : mu.bind R.K = mu) {a : ℤ} {n : ℕ} {J : Finset ℤ}
    (hJ : ∀ j ∈ J, a ≤ j ∧ j ≤ a + n) (l r : ℕ) :
    readLaw R mu (a - l) (n + l + r) J = readLaw R mu a n J := by
  have hl : ∀ l : ℕ, readLaw R mu (a - l) (n + l) J = readLaw R mu a n J := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      have e : a - ((l + 1 : ℕ) : ℤ) = a - l - 1 := by omega
      rw [e, ← Nat.add_assoc, readLaw_left hmu, ih]
      intro j hj; have := hJ j hj; omega
  induction r with
  | zero => exact hl l
  | succ r ih =>
    rw [← Nat.add_assoc, readLaw_right, ih]
    intro j hj; have := hJ j hj; omega

variable (R mu) in
/-- The law of the letters at the indices in `J`. -/
noncomputable def siteFamily (J : Finset ℤ) : Measure (J → Fin (R.B + 1)) :=
  (readLaw R mu (-(J.sup Int.natAbs : ℕ)) (2 * J.sup Int.natAbs) J).toMeasure

instance (J : Finset ℤ) : IsProbabilityMeasure (siteFamily R mu J) := by
  unfold siteFamily; infer_instance

theorem siteFamily_eq (hmu : mu.bind R.K = mu) {a : ℤ} {n : ℕ} {J : Finset ℤ}
    (hJ : ∀ j ∈ J, a ≤ j ∧ j ≤ a + n) : siteFamily R mu J = (readLaw R mu a n J).toMeasure := by
  unfold siteFamily
  refine congrArg PMF.toMeasure ?_
  set N := J.sup Int.natAbs with hN
  have hJN : ∀ j ∈ J, -(N : ℤ) ≤ j ∧ j ≤ -(N : ℤ) + (2 * N : ℕ) := by
    intro j hj; have : j.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hj; omega
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = N + a.natAbs + (a + n).natAbs := ⟨_, rfl⟩
  have big : ∀ (b : ℤ) (m : ℕ), (∀ j ∈ J, b ≤ j ∧ j ≤ b + m) → -(M : ℤ) ≤ b → b + m ≤ M →
      readLaw R mu b m J = readLaw R mu (-M) (2 * M) J := by
    intro b m hb h1 h2
    have h := readLaw_widen hmu hb (b + M).toNat (M - (b + m)).toNat
    have e1 : b - ((b + M).toNat : ℤ) = -M := by omega
    have e2 : m + (b + M).toNat + (M - (b + m)).toNat = 2 * M := by omega
    rw [e1, e2] at h
    exact h.symm
  rw [big _ _ hJN (by omega) (by omega), big _ _ hJ (by omega) (by omega)]

theorem siteFamily_projective (hmu : mu.bind R.K = mu) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ => Fin (R.B + 1)) (siteFamily R mu) := by
  intro I J hJI
  have hI : ∀ j ∈ I, -((I.sup Int.natAbs : ℕ) : ℤ) ≤ j ∧
      j ≤ -((I.sup Int.natAbs : ℕ) : ℤ) + (2 * I.sup Int.natAbs : ℕ) := by
    intro j hj; have : j.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hj; omega
  rw [siteFamily_eq hmu (fun j hj => hI j (hJI hj)), siteFamily_eq hmu hI,
    PMF.toMeasure_map _ _ (measurable_of_finite _), readLaw, readLaw, PMF.map_comp]
  rfl

theorem measurable_seq_val :
    Measurable fun s : Seq (Fin (R.B + 1)) => (s.1 : ℤ → Fin (R.B + 1)) :=
  comap_measurable _

theorem measurableSet_rising :
    MeasurableSet {x : ℤ → Fin (R.B + 1) | ∀ k, (x (k + 1) : ℕ) ≤ x k + 1} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => ?_
  have hf : Measurable fun x : ℤ → Fin (R.B + 1) => (x k, x (k + 1)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  exact hf (Set.toFinite
    {p : Fin (R.B + 1) × Fin (R.B + 1) | (p.2 : ℕ) ≤ p.1 + 1}).measurableSet

theorem measurableEmbedding_seq_val :
    MeasurableEmbedding fun s : Seq (Fin (R.B + 1)) => (s.1 : ℤ → Fin (R.B + 1)) := by
  refine ⟨fun s t h => by cases s; cases t; cases h; rfl, measurable_seq_val, fun E hE => ?_⟩
  obtain ⟨E', hE', rfl⟩ := hE
  have e : Set.range (fun s : Seq (Fin (R.B + 1)) => (s.1 : ℤ → Fin (R.B + 1)))
      = {x : ℤ → Fin (R.B + 1) | ∀ k, (x (k + 1) : ℕ) ≤ x k + 1} :=
    Set.ext fun x => ⟨by rintro ⟨s, rfl⟩ k; exact s.rise k, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [Set.image_preimage_eq_inter_range, e]
  exact hE'.inter measurableSet_rising

theorem IsSiteLaw.window_map {κ : Measure (Seq (Fin (R.B + 1)))} (h : IsSiteLaw R mu κ)
    (a : ℤ) (n : ℕ) :
    κ.map (fun s (i : Fin (n + 1)) => s.1 (a + (i : ℕ))) = (windowLaw R mu n).toMeasure := by
  have hm : Measurable fun (s : Seq (Fin (R.B + 1))) (i : Fin (n + 1)) => s.1 (a + (i : ℕ)) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_seq_val
  refine Measure.ext_of_singleton fun g => ?_
  rw [Measure.map_apply hm (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), windowLaw_apply,
    ← h.window a n g]
  exact congrArg κ (Set.ext fun s => funext_iff)

theorem IsSiteLaw.isProjectiveLimit (hmu : mu.bind R.K = mu) {κ : Measure (Seq (Fin (R.B + 1)))}
    (h : IsSiteLaw R mu κ) :
    IsProjectiveLimit (κ.map fun s => (s.1 : ℤ → Fin (R.B + 1))) (siteFamily R mu) := by
  intro J
  set N := J.sup Int.natAbs with hN
  have hJ : ∀ j ∈ J, -(N : ℤ) ≤ j ∧ j ≤ -(N : ℤ) + (2 * N : ℕ) := by
    intro j hj; have : j.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hj; omega
  have hm : Measurable fun (s : Seq (Fin (R.B + 1))) (i : Fin (2 * N + 1)) =>
      s.1 (-(N : ℤ) + (i : ℕ)) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_seq_val
  rw [siteFamily_eq hmu hJ, readLaw, ← PMF.toMeasure_map _ _ (measurable_of_finite _),
    ← h.window_map,
    Measure.map_map (measurable_of_finite _) hm,
    Measure.map_map (Finset.measurable_restrict J) measurable_seq_val]
  refine congrArg (Measure.map · κ) (funext fun s => funext fun j => ?_)
  have := hJ j j.2
  exact congrArg s.1 (by simp [windowIndex]; omega)

/-- Two site laws with the same invariant probability are equal. -/
theorem IsSiteLaw.unique (hmu : mu.bind R.K = mu) {κ κ' : Measure (Seq (Fin (R.B + 1)))}
    (h : IsSiteLaw R mu κ) (h' : IsSiteLaw R mu κ') : κ = κ' := by
  have := h.prob; have := h'.prob
  have hE := measurableEmbedding_seq_val (R := R)
  have e := (IsSiteLaw.isProjectiveLimit hmu h).unique (IsSiteLaw.isProjectiveLimit hmu h')
  rw [← hE.comap_map κ, ← hE.comap_map κ', e]

theorem exists_isSiteLaw (hmu : mu.bind R.K = mu) : ∃ κ, IsSiteLaw R mu κ := by
  obtain ⟨L, hL⟩ := exists_isProjectiveLimit_of_finite _ (siteFamily_projective (R := R) hmu)
  have : IsProbabilityMeasure L := hL.isProbabilityMeasure
  have hw : ∀ (a : ℤ) (n : ℕ) (g : Fin (n + 1) → Fin (R.B + 1)),
      L {x | ∀ i : Fin (n + 1), x (a + (i : ℕ)) = g i} = windowLaw R mu n g := by
    intro a n g
    let J : Finset ℤ := Finset.univ.image fun i : Fin (n + 1) => a + (i : ℕ)
    have hmem : ∀ i : Fin (n + 1), a + (i : ℕ) ∈ J := fun i =>
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hJ : ∀ j ∈ J, a ≤ j ∧ j ≤ a + n := by
      intro j hj
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      have := i.isLt; omega
    have hidx : ∀ i : Fin (n + 1), windowIndex a n (a + (i : ℕ)) = i := by
      intro i; have := i.isLt
      exact Fin.ext (by simp [windowIndex]; omega)
    let S : Set (J → Fin (R.B + 1)) := {y | ∀ i, y ⟨_, hmem i⟩ = g i}
    have hS : MeasurableSet S := (Set.toFinite S).measurableSet
    have e : {x : ℤ → Fin (R.B + 1) | ∀ i : Fin (n + 1), x (a + (i : ℕ)) = g i}
        = J.restrict ⁻¹' S := rfl
    rw [e, ← Measure.map_apply (Finset.measurable_restrict J) hS, hL J, siteFamily_eq hmu hJ,
      readLaw, PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) hS]
    have e' : (fun (g' : Fin (n + 1) → Fin (R.B + 1)) (j : J) => g' (windowIndex a n j)) ⁻¹' S
        = {g} := by
      ext g'
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hidx, Set.mem_singleton_iff, funext_iff]
    rw [e', PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hG : L {x : ℤ → Fin (R.B + 1) | ∀ k, (x (k + 1) : ℕ) ≤ x k + 1}ᶜ = 0 := by
    have hsub : {x : ℤ → Fin (R.B + 1) | ∀ k, (x (k + 1) : ℕ) ≤ x k + 1}ᶜ
        ⊆ ⋃ (k : ℤ) (g : Fin 2 → Fin (R.B + 1)) (_ : (g 0 : ℕ) + 1 < g 1),
          {x | ∀ i : Fin 2, x (k + (i : ℕ)) = g i} := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
      obtain ⟨k, hk⟩ := hx
      simp only [Set.mem_iUnion]
      refine ⟨k, ![x k, x (k + 1)], hk, fun i => ?_⟩
      fin_cases i <;> simp
    refine measure_mono_null hsub (measure_iUnion_null fun k => measure_iUnion_null fun g =>
      measure_iUnion_null fun hg => ?_)
    have h0 : R.K (g 0) (g 1) = 0 := by
      by_contra hne; have := R.jump _ _ hne; omega
    rw [hw, windowLaw_apply, Fin.prod_univ_one]
    exact mul_eq_zero_of_right _ h0
  have hE := measurableEmbedding_seq_val (R := R)
  have hcomap : ∀ E, L.comap (fun s : Seq (Fin (R.B + 1)) => (s.1 : ℤ → Fin (R.B + 1)))
      ((fun s : Seq (Fin (R.B + 1)) => (s.1 : ℤ → Fin (R.B + 1))) ⁻¹' E) = L E := by
    intro E
    rw [hE.comap_apply, Set.image_preimage_eq_inter_range]
    exact measure_inter_conull
      (measure_mono_null (Set.compl_subset_compl.2 fun x hx => ⟨⟨x, hx⟩, rfl⟩) hG)
  refine ⟨L.comap fun s : Seq (Fin (R.B + 1)) => (s.1 : ℤ → Fin (R.B + 1)), hmu, ⟨?_⟩,
    fun a n g => ?_⟩
  · exact (hcomap Set.univ).trans measure_univ
  · exact (hcomap {x | ∀ i : Fin (n + 1), x (a + (i : ℕ)) = g i}).trans
      ((hw a n g).trans (windowLaw_apply n g))

end HeightStacks
