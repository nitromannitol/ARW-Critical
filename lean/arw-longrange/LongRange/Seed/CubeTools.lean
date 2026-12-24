/-
The nested cubes (lines 169-175): the geometry of the children, the recursion step of `cubeData`,
locality and measurability.
-/
import LongRange.Seed.CubeSplice

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Cube

variable {d : ℕ}

/-! ## The cubes -/

/-- The corner of the child cube `κ`. -/
def corner (m n : ℕ) (z : Site d) (κ : Fin d → Fin 8) : Site d :=
  z + ((8 ^ n * m : ℕ) : ℤ) • fun i => ((κ i : ℕ) : ℤ)

lemma mem_cube {v z : Site d} {s : ℕ} : v ∈ cube z s ↔ ∀ i, z i ≤ v i ∧ v i < z i + s := by
  simp [cube]

lemma child_sub (m n : ℕ) (z : Site d) (κ : Fin d → Fin 8) :
    cube (corner m n z κ) (8 ^ n * m) ⊆ cube z (8 ^ (n + 1) * m) := by
  intro v hv
  rw [mem_cube] at hv ⊢
  intro i
  have h := hv i
  have hk : ((κ i : ℕ) : ℤ) ≤ 7 := by have := (κ i).2; omega
  simp only [corner, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [show 8 ^ (n + 1) * m = 8 * (8 ^ n * m) by ring, Nat.cast_mul 8]
  generalize ((8 ^ n * m : ℕ) : ℤ) = L at h ⊢
  have hL : 0 ≤ L := by omega
  have h1 : 0 ≤ L * ((κ i : ℕ) : ℤ) := mul_nonneg hL (Int.natCast_nonneg _)
  have h2 : L * ((κ i : ℕ) : ℤ) ≤ L * 7 := mul_le_mul_of_nonneg_left hk hL
  push_cast at h h1 h2 ⊢
  omega

lemma child_eq {m n : ℕ} {z v : Site d} {κ κ' : Fin d → Fin 8}
    (h : v ∈ cube (corner m n z κ) (8 ^ n * m))
    (h' : v ∈ cube (corner m n z κ') (8 ^ n * m)) : κ = κ' := by
  funext i
  have a1 := mem_cube.1 h i
  have a2 := mem_cube.1 h' i
  simp only [corner, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a1 a2
  generalize ((8 ^ n * m : ℕ) : ℤ) = L at a1 a2
  have hL : 0 < L := by omega
  have key : ∀ p q : ℤ, z i + L * p ≤ v i → v i < z i + L * q + L → p ≤ q := by
    intro p q hp hq
    have : L * p < L * (q + 1) := by rw [mul_add, mul_one]; omega
    have := lt_of_mul_lt_mul_left this hL.le
    omega
  have e := le_antisymm (key _ _ a1.1 a2.2) (key _ _ a2.1 a1.2)
  exact Fin.ext (by exact_mod_cast e)

/-! ## The recursion step of `cubeData` -/

abbrev Data2 (d : ℕ) := Option (Finset (Site d) × Finset (Site d))

def selOf (o : Data2 d) : Finset (Site d) := (o.map Prod.fst).getD ∅

def avOf (o : Data2 d) : Finset (Site d) := (o.map Prod.snd).getD ∅

def good (child : (Fin d → Fin 8) → Data2 d) : Finset (Fin d → Fin 8) :=
  Finset.univ.filter fun κ => (child κ).isSome

def half (β : Site d → Bool) (W : Finset (Site d)) (c : Bool) : Finset (Site d) :=
  W.filter fun v => β v = c

/-- A second-half list of a vertex of `F` contains an edge into `S`. -/
def Edge (T : ℕ) (ω : Coarse d) (F S : Finset (Site d)) : Prop :=
  ∃ v ∈ F, ∃ j, T / 2 ≤ j ∧ j < T ∧ v + ω.2 v j ∈ S

def Cond (T : ℕ) (ω : Coarse d) (β : Site d → Bool) (child : (Fin d → Fin 8) → Data2 d) :
    Prop :=
  8 ^ d - 1 ≤ (good child).card ∧ ∀ κ ∈ good child,
    (avOf (child κ)).card ≤ 3 * (half β (avOf (child κ)) true).card ∧
    (avOf (child κ)).card ≤ 3 * (half β (avOf (child κ)) false).card ∧
    ∀ κ' ∈ good child, κ' ≠ κ → Edge T ω (half β (avOf (child κ)) true) (selOf (child κ'))

open Classical in
lemma cubeData_succ (m T : ℕ) (A : ℝ) (ω : Coarse d) (b : ℕ → Site d → Bool) (n : ℕ)
    (z : Site d) :
    cubeData m T A ω b (n + 1) z =
      if Cond T ω (b n) (fun κ => cubeData m T A ω b n (corner m n z κ)) then
        some ((good fun κ => cubeData m T A ω b n (corner m n z κ)).biUnion
            (fun κ => selOf (cubeData m T A ω b n (corner m n z κ))),
          (good fun κ => cubeData m T A ω b n (corner m n z κ)).biUnion
            (fun κ => half (b n) (avOf (cubeData m T A ω b n (corner m n z κ))) false))
      else none := by
  rw [cubeData]
  refine if_congr ?_ ?_ rfl
  · unfold Cond Edge good half selOf avOf
    exact Iff.of_eq (by congr!)
  · unfold good half selOf avOf
    congr!

/-! ## Locality -/

/-- The available vertices lie in the cube. -/
lemma avOf_sub (hC : ConnectPiece) (hd : 1 ≤ d) (m T : ℕ) {A : ℝ} (hA : 0 ≤ A) (ω : Coarse d)
    (b : ℕ → Site d → Bool) (n : ℕ) (z : Site d) :
    avOf (cubeData m T A ω b n z) ⊆ cube z (8 ^ n * m) := by
  cases h : cubeData m T A ω b n z with
  | none => simp [avOf]
  | some c =>
    obtain ⟨h1, h2, -⟩ := hC d hd m T A hA ω b n z c.1 c.2 h
    exact h1.trans h2

/-- `cubeData` reads only its cube, the first `T` steps and the lower coins, and not the second
half of the lists at the available vertices. -/
lemma cubeData_congr (hC : ConnectPiece) (hd : 1 ≤ d) (m T : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (ω ω' : Coarse d) (b b' : ℕ → Site d → Bool) (n : ℕ) : ∀ z : Site d,
    (∀ v ∈ cube z (8 ^ n * m), ω'.1 v = ω.1 v) →
    (∀ v ∈ cube z (8 ^ n * m), ∀ j < T,
      (v ∉ avOf (cubeData m T A ω b n z) ∨ j < T / 2) → ω'.2 v j = ω.2 v j) →
    (∀ l < n, ∀ v ∈ cube z (8 ^ n * m), b' l v = b l v) →
    cubeData m T A ω' b' n z = cubeData m T A ω b n z := by
  classical
  induction n with
  | zero =>
    intro z h1 h2 _
    simp only [pow_zero, one_mul] at h1 h2
    have hO : (cube z m).filter (fun v => ω'.1 v = true)
        = (cube z m).filter (fun v => ω.1 v = true) :=
      Finset.filter_congr fun v hv => by rw [h1 v hv]
    simp only [cubeData, hO]
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    refine forall₂_congr fun v hv => forall₂_congr fun w _ => imp_congr_right fun _ =>
      exists_congr fun j => and_congr_right fun hj => ?_
    rw [h2 v (Finset.mem_filter.1 hv).1 j (by omega) (Or.inr hj)]
  | succ n ih =>
    intro z h1 h2 h3
    set child := fun κ => cubeData m T A ω b n (corner m n z κ) with hchild
    have hsub : ∀ κ, avOf (child κ) ⊆ cube (corner m n z κ) (8 ^ n * m) := fun κ =>
      avOf_sub hC hd m T hA ω b n _
    have hav : ∀ v, v ∈ avOf (cubeData m T A ω b (n + 1) z) →
        ∃ κ, v ∈ avOf (child κ) ∧ b n v = false := by
      intro v hv
      rw [cubeData_succ] at hv
      split_ifs at hv
      · obtain ⟨κ, -, hκ⟩ := Finset.mem_biUnion.1 hv
        exact ⟨κ, (Finset.mem_filter.1 hκ).1, (Finset.mem_filter.1 hκ).2⟩
      · simp [avOf] at hv
    have hc : (fun κ => cubeData m T A ω' b' n (corner m n z κ)) = child := by
      funext κ
      refine ih _ (fun v hv => h1 v (child_sub m n z κ hv)) (fun v hv j hj h => ?_)
        (fun l hl v hv => h3 l (by omega) v (child_sub m n z κ hv))
      refine h2 v (child_sub m n z κ hv) j hj (h.imp_left fun hn hmem => hn ?_)
      obtain ⟨κ', hκ', -⟩ := hav v hmem
      obtain rfl := child_eq hv (hsub κ' hκ')
      exact hκ'
    have hb : ∀ κ, ∀ v ∈ avOf (child κ), b' n v = b n v := fun κ v hv =>
      h3 n (by omega) v (child_sub m n z κ (hsub κ hv))
    have hhalf : ∀ κ c, half (b' n) (avOf (child κ)) c = half (b n) (avOf (child κ)) c :=
      fun κ c => Finset.filter_congr fun v hv => by rw [hb κ v hv]
    have hedge : ∀ κ S, Edge T ω' (half (b n) (avOf (child κ)) true) S
        ↔ Edge T ω (half (b n) (avOf (child κ)) true) S := by
      intro κ S
      refine exists_congr fun v => and_congr_right fun hv => exists_congr fun j =>
        and_congr_right fun _ => and_congr_right fun hj => ?_
      obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
      rw [h2 v (child_sub m n z κ (hsub κ hv1)) j hj (Or.inl fun hmem => ?_)]
      obtain ⟨_, _, hf⟩ := hav v hmem
      rw [hv2] at hf
      exact Bool.noConfusion hf
    have hc' : ∀ κ, cubeData m T A ω' b' n (corner m n z κ) = child κ := fun κ => congrFun hc κ
    have hc'' : ∀ κ, cubeData m T A ω b n (corner m n z κ) = child κ := fun _ => rfl
    rw [cubeData_succ, cubeData_succ]
    simp only [hc', hc'']
    refine if_congr ?_ ?_ rfl
    · simp only [Cond, hhalf, hedge]
    · simp only [hhalf]

/-! ## Measurability -/

lemma measurableSet_cubeData (hC : ConnectPiece) (hd : 1 ≤ d) (m T : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (n : ℕ) (z : Site d) (c : Data2 d) :
    MeasurableSet {x : Om d | cubeData m T A x.1 x.2 n z = c} := by
  classical
  set Q := cube z (8 ^ n * m) with hQ
  let R : Om d → (Q → Bool) × (Q → Fin T → Site d) × (Fin n → Q → Bool) := fun x =>
    (fun v => x.1.1 v, fun v j => x.1.2 v j, fun l v => x.2 l v)
  let ext : (Q → Bool) × (Q → Fin T → Site d) × (Fin n → Q → Bool) → Om d := fun r =>
    ((fun v => if h : v ∈ Q then r.1 ⟨v, h⟩ else false,
      fun v j => if h : v ∈ Q ∧ j < T then r.2.1 ⟨v, h.1⟩ ⟨j, h.2⟩ else 0),
     fun l v => if h : l < n ∧ v ∈ Q then r.2.2 ⟨l, h.1⟩ ⟨v, h.2⟩ else false)
  have hR : Measurable R := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact measurable_pi_iff.2 fun v =>
        (measurable_pi_apply (v : Site d)).comp (measurable_fst.comp measurable_fst)
    · exact measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun j =>
        (measurable_pi_apply (j : ℕ)).comp
          ((measurable_pi_apply (v : Site d)).comp (measurable_snd.comp measurable_fst))
    · exact measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun v =>
        (measurable_pi_apply (v : Site d)).comp
          ((measurable_pi_apply (l : ℕ)).comp measurable_snd)
  have he : {x : Om d | cubeData m T A x.1 x.2 n z = c}
      = R ⁻¹' {r | cubeData m T A (ext r).1 (ext r).2 n z = c} := by
    ext x
    have : cubeData m T A (ext (R x)).1 (ext (R x)).2 n z = cubeData m T A x.1 x.2 n z := by
      refine cubeData_congr hC hd m T hA _ _ _ _ n z (fun v hv => ?_) (fun v hv j hj _ => ?_)
        (fun l hl v hv => ?_)
      · exact dite_eq_left (show v ∈ Q from hv)
      · exact dite_eq_left (show v ∈ Q ∧ j < T from ⟨hv, hj⟩)
      · exact dite_eq_left (show l < n ∧ v ∈ Q from ⟨hl, hv⟩)
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq, this]
  rw [he]
  exact hR (Set.to_countable _).measurableSet

end Cube
end StageB
end ArwLongrange
