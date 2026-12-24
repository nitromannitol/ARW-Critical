/-
Nested cubes: a successful cube of level `n` holds a strongly connected set of open vertices, l.171.
-/
import LongRange.StageBSeed

open MeasureTheory ArwMonotonicity

namespace ArwLongrange
namespace StageB

namespace Connect

variable {d : ℕ}

lemma mem_cube {z v : Site d} {n : ℕ} : v ∈ cube z n ↔ ∀ i, z i ≤ v i ∧ v i < z i + n := by
  simp [cube]

/-- The subcube of side `M` at position `κ`. -/
abbrev corner (z : Site d) (M : ℕ) (κ : Fin d → Fin 8) : Site d :=
  z + (M : ℤ) • fun i => ((κ i : ℕ) : ℤ)

lemma corner_apply (z : Site d) (M : ℕ) (κ : Fin d → Fin 8) (i : Fin d) :
    corner z M κ i = z i + M * (κ i : ℕ) := by
  simp [corner]

lemma sub_cube (z : Site d) (M : ℕ) (κ : Fin d → Fin 8) :
    cube (corner z M κ) M ⊆ cube z (8 * M) := by
  intro v hv
  rw [mem_cube] at hv ⊢
  intro i
  have h := hv i
  rw [corner_apply] at h
  have h7 : (M : ℤ) * (κ i : ℕ) ≤ M * 7 :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ (κ i).isLt) (by positivity)
  have h0 : (0 : ℤ) ≤ M * (κ i : ℕ) := by positivity
  push_cast
  omega

/-- The subcubes are disjoint. -/
lemma cube_unique {z v : Site d} {M : ℕ} {κ κ' : Fin d → Fin 8} (h : v ∈ cube (corner z M κ) M)
    (h' : v ∈ cube (corner z M κ') M) : κ = κ' := by
  funext i
  have h1 := mem_cube.1 h i
  have h2 := mem_cube.1 h' i
  rw [corner_apply] at h1 h2
  have key : ∀ a b : ℕ, (M : ℤ) * a < M * b + M → a ≤ b := fun a b hab => by
    have : (M : ℤ) * a < M * ((b : ℤ) + 1) := by rwa [mul_add, mul_one]
    have := lt_of_mul_lt_mul_left this (by positivity)
    omega
  exact Fin.ext (le_antisymm (key _ _ (by omega)) (key _ _ (by omega)))

/-- **One level**: at least `8 ^ d - 1` good subcubes, joined by the long steps of the first
halves. -/
lemma glue (T : ℕ) (ω : Coarse d) (coin : Site d → Bool) (z : Site d) (M : ℕ) (a c : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (good : Finset (Fin d → Fin 8)) (hgood : 8 ^ d - 1 ≤ good.card)
    (sel av : (Fin d → Fin 8) → Finset (Site d))
    (ih : ∀ κ ∈ good, av κ ⊆ sel κ ∧ sel κ ⊆ cube (corner z M κ) M ∧
      (∀ v ∈ sel κ, ω.1 v = true) ∧ a ≤ (sel κ).card ∧ c ≤ (av κ).card ∧
      ∀ v ∈ sel κ, ∀ w ∈ sel κ, Relation.ReflTransGen (coarseEdge T ω) v w)
    (h : ∀ κ ∈ good, (av κ).card ≤ 3 * ((av κ).filter fun v => coin v = false).card ∧
      ∀ κ' ∈ good, κ' ≠ κ → ∃ v ∈ (av κ).filter fun v => coin v = true,
        ∃ j, T / 2 ≤ j ∧ j < T ∧ v + ω.2 v j ∈ sel κ') :
    let S := good.biUnion sel
    let W := good.biUnion fun κ => (av κ).filter fun v => coin v = false
    W ⊆ S ∧ S ⊆ cube z (8 * M) ∧ (∀ v ∈ S, ω.1 v = true) ∧
      ((8 : ℝ) ^ d - 1) * a ≤ (S.card : ℝ) ∧ ((8 : ℝ) ^ d - 1) / 3 * c ≤ (W.card : ℝ) ∧
      ∀ v ∈ S, ∀ w ∈ S, Relation.ReflTransGen (coarseEdge T ω) v w := by
  intro S W
  have hsub : ∀ κ ∈ good, (av κ).filter (fun v => coin v = false) ⊆ sel κ := fun κ hκ =>
    (Finset.filter_subset _ _).trans (ih κ hκ).1
  have hdis : (good : Set (Fin d → Fin 8)).PairwiseDisjoint sel := by
    intro κ hκ κ' hκ' hne
    exact Finset.disjoint_left.2 fun v hv hv' =>
      hne (cube_unique ((ih κ hκ).2.1 hv) ((ih κ' hκ').2.1 hv'))
  have hdis' : (good : Set (Fin d → Fin 8)).PairwiseDisjoint
      fun κ => (av κ).filter fun v => coin v = false := fun κ hκ κ' hκ' hne =>
    (hdis hκ hκ' hne).mono (hsub κ hκ) (hsub κ' hκ')
  have hD : (8 : ℝ) ^ d - 1 ≤ good.card := by
    have := (Nat.cast_le (α := ℝ)).2 hgood
    rwa [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.biUnion_subset.2 fun κ hκ =>
      (hsub κ hκ).trans (Finset.subset_biUnion_of_mem sel hκ)
  · exact Finset.biUnion_subset.2 fun κ hκ => (ih κ hκ).2.1.trans (sub_cube z M κ)
  · intro v hv
    obtain ⟨κ, hκ, hv⟩ := Finset.mem_biUnion.1 hv
    exact (ih κ hκ).2.2.1 v hv
  · change _ ≤ ((good.biUnion sel).card : ℝ)
    rw [Finset.card_biUnion hdis, Nat.cast_sum]
    refine (mul_le_mul_of_nonneg_right hD ha).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum good _ a fun κ hκ => (ih κ hκ).2.2.2.1
  · change _ ≤ ((good.biUnion fun κ => (av κ).filter fun v => coin v = false).card : ℝ)
    rw [Finset.card_biUnion hdis', Nat.cast_sum]
    refine le_trans (le_of_eq (div_mul_eq_mul_div _ _ _ |>.trans (mul_div_assoc _ _ _))) ?_
    refine (mul_le_mul_of_nonneg_right hD (div_nonneg hc (by norm_num))).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum good _ (c / 3) fun κ hκ => ?_
    have h3 : ((av κ).card : ℝ) ≤ 3 * (((av κ).filter fun v => coin v = false).card : ℝ) := by
      exact_mod_cast (h κ hκ).1
    have := (ih κ hκ).2.2.2.2.1
    linarith
  · intro v hv w hw
    obtain ⟨κ, hκ, hv⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨κ', hκ', hw⟩ := Finset.mem_biUnion.1 hw
    rcases eq_or_ne κ' κ with rfl | hne
    · exact (ih κ' hκ).2.2.2.2.2 v hv w hw
    obtain ⟨u, hu, j, _, hj, hx⟩ := (h κ hκ).2 κ' hκ' hne
    have huS : u ∈ sel κ := (ih κ hκ).1 (Finset.filter_subset _ _ hu)
    refine ((ih κ hκ).2.2.2.2.2 v hv u huS).trans (Relation.ReflTransGen.head ?_
      ((ih κ' hκ').2.2.2.2.2 _ hx w hw))
    exact ⟨(ih κ hκ).2.2.1 u huS, (ih κ' hκ').2.2.1 _ hx, j, hj, rfl⟩

end Connect

open Connect in
/-- **A successful cube has a strongly connected set of open vertices.** -/
theorem ConnectPiece_holds : ConnectPiece := by
  intro d _ m T A hA ω b n
  classical
  induction n with
  | zero =>
    intro z S W h
    rw [cubeData] at h
    split_ifs at h with hc
    all_goals simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ho : ∀ v ∈ (cube z m).filter fun v => ω.1 v = true, ω.1 v = true := fun v hv =>
      (Finset.mem_filter.1 hv).2
    refine ⟨Finset.Subset.refl _, ?_, ho, by simpa using hc.1, by simpa using hc.1,
      fun v hv w hw => ?_⟩
    · rw [pow_zero, one_mul]
      exact Finset.filter_subset _ _
    rcases eq_or_ne w v with rfl | hne
    · exact .refl
    obtain ⟨j, hj, hx⟩ := hc.2 v hv w hw hne
    exact .single ⟨ho v hv, ho w hw, j, lt_of_lt_of_le hj (Nat.div_le_self _ _), hx⟩
  | succ n ih =>
    intro z S W h
    rw [cubeData] at h
    dsimp only at h
    split_ifs at h with hc
    all_goals simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hD : (0 : ℝ) ≤ (8 : ℝ) ^ d - 1 := sub_nonneg.2 (one_le_pow₀ (by norm_num))
    have key := glue T ω (b n) z (8 ^ n * m) (A * ((8 : ℝ) ^ d - 1) ^ n)
      (A * (((8 : ℝ) ^ d - 1) / 3) ^ n) (mul_nonneg hA (pow_nonneg hD _))
      (mul_nonneg hA (pow_nonneg (div_nonneg hD (by norm_num)) _)) _ hc.1
      (fun κ => ((cubeData m T A ω b n (corner z (8 ^ n * m) κ)).map Prod.fst).getD ∅)
      (fun κ => ((cubeData m T A ω b n (corner z (8 ^ n * m) κ)).map Prod.snd).getD ∅)
      (fun κ hκ => by
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hκ).2
        change cubeData m T A ω b n (corner z (8 ^ n * m) κ) = some p at hp
        simp only [hp, Option.map_some, Option.getD_some]
        exact ih _ p.1 p.2 hp)
      (fun κ hκ => ⟨(hc.2 κ hκ).2.1, (hc.2 κ hκ).2.2⟩)
    dsimp only at key
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
    refine ⟨k1, ?_, k3, le_trans (le_of_eq (by ring)) k4, le_trans (le_of_eq (by ring)) k5, k6⟩
    rwa [pow_succ', mul_assoc]

end StageB
end ArwLongrange
