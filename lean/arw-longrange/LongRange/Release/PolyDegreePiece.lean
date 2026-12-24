import LongRange.StageBReleasePoly
import LongRange.Release.CubeCoefPiece

/-!
**The coefficients of the release are polynomials of bounded degree** in `p` and in `r`.

A coefficient of one release is a mean over the drawn steps of coefficients of the release along
given positions, and each of those reads few sites, so that only few centres enter. The coefficient
measure is then a polynomial by induction on the number of releases, the sum running over the terms
which can occur, a set which depends neither on `p` nor on `r`.
-/

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release
namespace PolyRows

variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- A polynomial of degree at most `d` in each of the two variables. -/
def Poly2 (d : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ r, IsPoly d fun p => f p r) ∧ ∀ p, IsPoly d (f p)

section Closure

variable (hcl : PolyClosure)

include hcl

lemma const_poly (d : ℕ) (c : ℝ) : IsPoly d fun _ => c :=
  hcl.2.2.1 0 d _ (hcl.1 c) (Nat.zero_le d)

lemma const2 (d : ℕ) (c : ℝ) : Poly2 d fun _ _ => c :=
  ⟨fun _ => const_poly hcl d c, fun _ => const_poly hcl d c⟩

lemma add2 {d : ℕ} {f g : ℝ → ℝ → ℝ} (hf : Poly2 d f) (hg : Poly2 d g) :
    Poly2 d fun p r => f p r + g p r :=
  ⟨fun r => hcl.2.2.2.1 d _ _ (hf.1 r) (hg.1 r), fun p => hcl.2.2.2.1 d _ _ (hf.2 p) (hg.2 p)⟩

lemma sub2 {d : ℕ} {f g : ℝ → ℝ → ℝ} (hf : Poly2 d f) (hg : Poly2 d g) :
    Poly2 d fun p r => f p r - g p r :=
  ⟨fun r => hcl.2.2.2.2.1 d _ _ (hf.1 r) (hg.1 r),
    fun p => hcl.2.2.2.2.1 d _ _ (hf.2 p) (hg.2 p)⟩

lemma mul2 {d e : ℕ} {f g : ℝ → ℝ → ℝ} (hf : Poly2 d f) (hg : Poly2 e g) :
    Poly2 (d + e) fun p r => f p r * g p r :=
  ⟨fun r => hcl.2.2.2.2.2.1 d e _ _ (hf.1 r) (hg.1 r),
    fun p => hcl.2.2.2.2.2.1 d e _ _ (hf.2 p) (hg.2 p)⟩

lemma smul2 {d : ℕ} (c : ℝ) {f : ℝ → ℝ → ℝ} (hf : Poly2 d f) : Poly2 d fun p r => c * f p r := by
  simpa using mul2 hcl (const2 hcl 0 c) hf

lemma sum2 {ι : Type} (S : Finset ι) {d : ℕ} {f : ι → ℝ → ℝ → ℝ} (hf : ∀ i ∈ S, Poly2 d (f i)) :
    Poly2 d fun p r => ∑ i ∈ S, f i p r :=
  ⟨fun r => hcl.2.2.2.2.2.2.1 ι S d (fun i p => f i p r) fun i hi => (hf i hi).1 r,
    fun p => hcl.2.2.2.2.2.2.1 ι S d (fun i r => f i p r) fun i hi => (hf i hi).2 p⟩

end Closure

/-! ## Coefficients of functions on the cube -/

/-- The weights of the coordinates which the function does not read can be exchanged, if both have
mass one there. -/
lemma weights_swap (w w' : V → Bool → ℝ) (f : (V → Bool) → ℝ) (T : Finset V)
    (hf : ∀ z ∉ T, ∀ x b, f (Function.update x z b) = f x) (hT : ∀ i ∈ T, w' i = w i)
    (hw : ∀ i ∉ T, w' i = w i ∨ (w i true + w i false = 1 ∧ w' i true + w' i false = 1)) :
    ∑ x : V → Bool, f x * ∏ i, w i (x i) = ∑ x : V → Bool, f x * ∏ i, w' i (x i) := by
  have key : ∀ U : Finset V, Disjoint U T → ∑ x : V → Bool, f x * ∏ i, w i (x i) =
      ∑ x : V → Bool, f x * ∏ i, (if i ∈ U then w' i else w i) (x i) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert v U hv ih =>
      intro hd
      rw [Finset.disjoint_insert_left] at hd
      rw [ih hd.2]
      rcases hw v hd.1 with h | h
      · refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
        by_cases hi : i = v
        · subst hi
          simp [hv, h]
        · simp [hi]
      · rw [cube_split (fun i => if i ∈ U then w' i else w i)
          (fun i => if i ∈ insert v U then w' i else w i) f v (fun i hi => by simp [hi])
          (by simpa using h.2)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hf v hd.1, hf v hd.1, ite_eq_right hv, ← add_mul, h.1, one_mul]
  rw [key (Finset.univ \ T) Finset.sdiff_disjoint]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  by_cases hi : i ∈ T
  · simp [hi, hT i hi]
  · simp [hi]

/-- The centres of the sites which the function does not read can be put to zero. -/
lemma cf_restrict (ρ : V → ℝ) (f : (V → Bool) → ℝ) (T B : Finset V)
    (hf : ∀ z ∉ T, ∀ x b, f (Function.update x z b) = f x) :
    cf ρ f B = cf (fun i => if i ∈ T then ρ i else 0) f B := by
  refine weights_swap
    (fun i b => if i ∈ B then (if b then 1 else -1) else (if b then ρ i else 1 - ρ i))
    (fun i b => if i ∈ B then (if b then 1 else -1)
      else (if b then (if i ∈ T then ρ i else 0) else 1 - (if i ∈ T then ρ i else 0)))
    f T hf (fun i hi => by simp [hi]) fun i _ => ?_
  by_cases hB : i ∈ B
  · exact Or.inl (by simp [hB])
  · exact Or.inr (by simp [hB])

lemma cf_sum {ι : Type} (ρ : V → ℝ) (S : Finset ι) (c : ι → ℝ) (f : ι → (V → Bool) → ℝ)
    (B : Finset V) : cf ρ (fun x => ∑ k ∈ S, c k * f k x) B = ∑ k ∈ S, c k * cf ρ (f k) B := by
  unfold cf
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma cf_sub (ρ : V → ℝ) (f g : (V → Bool) → ℝ) (B : Finset V) :
    cf ρ (fun x => f x - g x) B = cf ρ f B - cf ρ g B := by
  unfold cf
  simp only [sub_mul, Finset.sum_sub_distrib]

/-- The degree in a parameter of the function, the centres being fixed. -/
lemma cf_poly_fun (hcl : PolyClosure) (ρ : V → ℝ) (B : Finset V) (f : ℝ → (V → Bool) → ℝ) (d : ℕ)
    (hf : ∀ x, IsPoly d fun t => f t x) : IsPoly d fun t => cf ρ (f t) B := by
  unfold cf
  refine hcl.2.2.2.2.2.2.1 _ _ d _ fun x _ => ?_
  exact hcl.2.2.2.2.2.1 d 0 _ _ (hf x) (const_poly hcl 0 _)

/-- The degree in `r`: one for each site which is read, on top of the degree of the function. -/
lemma cf_poly_rho (hcl : PolyClosure) (H T B : Finset V) (f : ℝ → (V → Bool) → ℝ) (d : ℕ)
    (hd : ∀ x, IsPoly d fun r => f r x)
    (hf : ∀ r, ∀ z ∉ T, ∀ x b, f r (Function.update x z b) = f r x) :
    IsPoly (d + T.card) fun r => cf (rho H r) (f r) B := by
  have e : (fun r => cf (rho H r) (f r) B) =
      fun r => cf (fun i => if i ∈ T then rho H r i else 0) (f r) B :=
    funext fun r => cf_restrict _ _ T B (hf r)
  rw [e]
  unfold cf
  refine hcl.2.2.2.2.2.2.1 _ _ _ _ fun x _ => hcl.2.2.2.2.2.1 d _ _ _ (hd x) ?_
  have hcard : T.card = ∑ i : V, if i ∈ T then 1 else 0 := by simp
  rw [hcard]
  refine hcl.2.2.2.2.2.2.2 _ _ _ _ fun i _ => ?_
  by_cases hB : i ∈ B
  · simp only [ite_eq_left hB]
    exact const_poly hcl _ _
  by_cases hT : i ∈ T
  swap
  · simp only [ite_eq_right hB, ite_eq_right hT]
    exact const_poly hcl _ _
  have hρ : IsPoly 1 fun r => rho H r i := by
    unfold rho
    by_cases hH : i ∈ H
    · simp only [ite_eq_left hH]
      exact const_poly hcl _ _
    · simp only [ite_eq_right hH]
      exact hcl.2.1
  simp only [ite_eq_right hB, ite_eq_left hT]
  cases x i
  · exact hcl.2.2.2.2.1 1 _ _ (const_poly hcl 1 1) hρ
  · exact hρ

/-! ## One release -/

variable [AddCommGroup V]

/-- The degree which one release adds. -/
def stepDeg (q D : ℕ) : ℕ := 2 ^ (D + 1) + 2 * (1 + q * 2 ^ D) + q

section Release

variable (hQ : TreeQueuePiece) (hF : TreeFubiniPiece) (hT : PolyTreePiece)
  (P : V → V → ℝ) (s : ℝ) (D q : ℕ) (hs : s ≠ 0)
  (hP : ∀ a b z, P (a + z) (b + z) = P a b) (hP1 : ∀ a, ∑ b, P a b = 1)

include hQ hF hT hs hP hP1

/-- The coefficients of the function of one release. -/
lemma cf_phi (H F C B : Finset V) (j : V) (hFH : F ⊆ H) (hj : j ∉ H) (hHC : Disjoint H C)
    (hFq : F.card ≤ q) (hCq : C.card ≤ 1 + q * 2 ^ D) :
    Poly2 (stepDeg q D) fun p r => cf (rho H r) (phiRel P s p r D H F j (bitsProd r C)) B := by
  obtain ⟨hcl, -, -, hvd, hvr⟩ := hT
  have e : ∀ p r : ℝ, cf (rho H r) (phiRel P s p r D H F j (bitsProd r C)) B =
      ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
        cf (rho H r) (fun x => treeVal s p r D H (posY D j Y) j x (endProd r F C)) B := by
    intro p r
    rw [← cf_sum]
    congr 1
    funext x
    rw [hQ V P s p r D H F C j hs hFH hj hHC x, hF V P s p r D H j x _ hP hP1]
  have h2D : 2 ^ (D + 1) = 2 ^ D + 2 ^ D := by rw [pow_succ, mul_two]
  simp only [e]
  refine sum2 hcl _ fun Y _ => smul2 hcl _ ⟨fun r => ?_, fun p => ?_⟩
  · refine hcl.2.2.1 (2 ^ (D + 1)) _ _ ?_ (by unfold stepDeg; omega)
    exact cf_poly_fun hcl _ _ _ _ fun x => (hvd V s r r D H F C (posY D j Y) j x).2
  · let T : Finset V := F ∪ C ∪ (Finset.Ico 1 (2 ^ D)).image (posY D j Y)
    have hTc : T.card ≤ q + (1 + q * 2 ^ D) + 2 ^ D := by
      refine (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hFq hCq)) ?_)
      refine Finset.card_image_le.trans ?_
      rw [Nat.card_Ico]
      exact Nat.sub_le _ _
    refine hcl.2.2.1 (2 ^ D + C.card + T.card) _ _ ?_ (by unfold stepDeg; omega)
    refine cf_poly_rho hcl H T B _ _
      (fun x => (hvd V s p p D H F C (posY D j Y) j x).1) fun r z hz x b => ?_
    exact hvr V s p r D H F C (posY D j Y) j _ _ fun i hi =>
      Function.update_of_ne (fun h : i = z => hz (h ▸ hi)) _ _

lemma put_phiOne (S F C : Finset V) (j : V) (hFS : F ⊆ S) (hj : j ∉ S) (hSC : Disjoint S C)
    (hFq : F.card ≤ q) (hCq : C.card ≤ 1 + q * 2 ^ D) (τ' : Term V) :
    Poly2 (stepDeg q D) fun p r => put r S j (phiOne P s p r D S F C j) τ' := by
  unfold put phiOne
  refine sum2 hT.1 _ fun B _ => ?_
  split_ifs
  · exact cf_phi hQ hF hT P s D q hs hP hP1 S F C B j hFS hj hSC hFq hCq
  · exact const2 hT.1 _ _

lemma gain_poly (E F : Finset V) (j : V) (hFE : F ⊆ E.erase j) (hFq : F.card ≤ q) (τ' : Term V) :
    Poly2 (stepDeg q D) fun p r => gain P s p r D E j F τ' := by
  have hcl : PolyClosure := hT.1
  unfold gain put
  refine sum2 hcl _ fun B _ => ?_
  split_ifs
  swap
  · exact const2 hcl _ _
  have h1 : ∀ r : ℝ, (fun _ : V → Bool => (1 : ℝ)) = bitsProd r (∅ : Finset V) := fun r => by
    funext b
    simp [bitsProd]
  have e : ∀ p r : ℝ, cf (rho (E.erase j) r) (phiGain P s p r D E j F) B =
      cf (rho (E.erase j) r) (phiRel P s p r D (E.erase j) F j (bitsProd r ∅)) B -
        cf (rho (E.erase j) r) (fun x => ∏ i ∈ F, if x i then (1 : ℝ) else 0) B := by
    intro p r
    rw [← cf_sub, ← h1 r]
    rfl
  simp only [e]
  refine sub2 hcl (cf_phi hQ hF hT P s D q hs hP hP1 _ F ∅ B j hFE (Finset.notMem_erase _ _)
    (Finset.disjoint_empty_right _) hFq (by simp))
    ⟨fun r => const_poly hcl _ _, fun _ => ?_⟩
  refine hcl.2.2.1 (0 + F.card) _ _ ?_
    (by rw [zero_add]; exact hFq.trans (Nat.le_add_left _ _))
  refine cf_poly_rho hcl (E.erase j) F B
    (fun _ x => ∏ i ∈ F, if x i then (1 : ℝ) else 0) 0
    (fun x => const_poly hcl _ _) fun _ z hz x b => ?_
  exact Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (fun h : i = z => hz (h ▸ hi))]

lemma gamma_poly (E F : Finset V) (hFE : F ⊆ E) (hFq : F.card ≤ q) (τ' : Term V) :
    Poly2 (stepDeg q D) fun p r => gamma P s p r D E F τ' := by
  have hcl : PolyClosure := hT.1
  have key : ∀ (n : ℕ) (E : Finset V), F ⊆ E →
      Poly2 (stepDeg q D) fun p r => gammaN P s p r D n E F τ' := by
    intro n
    induction n with
    | zero => exact fun _ _ => const2 hcl _ 0
    | succ n ih =>
      intro E hFE
      simp only [gammaN]
      refine smul2 hcl _ (sum2 hcl _ fun j hj => ?_)
      have hFj : F ⊆ E.erase j := fun i hi =>
        Finset.mem_erase.2 ⟨fun h => (Finset.mem_sdiff.1 hj).2 (h ▸ hi), hFE hi⟩
      exact add2 hcl (gain_poly hQ hF hT P s D q hs hP hP1 E F j hFj hFq τ') (ih _ hFj)
  exact key _ E hFE

/-- One release step from a term which can occur. -/
lemma step_poly (τ : Term V) (hτ : Valid q D τ) (τ' : Term V) :
    Poly2 (stepDeg q D) fun p r => step P s p r D τ τ' := by
  have hcl : PolyClosure := hT.1
  obtain ⟨hFS, hSC, hSq, hCq⟩ := hτ
  have hFq : τ.2.1.card ≤ q := (Finset.card_le_card hFS).trans hSq.le
  unfold step
  by_cases hC : τ.2.2 = ∅
  · simp only [ite_eq_left hC]
    refine add2 hcl ?_ (sum2 hcl _ fun E hE => sum2 hcl _ fun E' hE' => smul2 hcl _ ?_)
    · simpa using smul2 hcl (-1) (gamma_poly hQ hF hT P s D q hs hP hP1 _ _ hFS hFq τ')
    · have hEF : E ⊆ τ.2.1 := Finset.mem_powerset.1 hE
      have hE'E : E' ⊆ E := (Finset.mem_ssubsets.1 (Finset.mem_of_mem_erase hE')).subset
      exact gamma_poly hQ hF hT P s D q hs hP hP1 _ _ hE'E
        ((Finset.card_le_card (hE'E.trans hEF)).trans hFq) τ'
  · simp only [ite_eq_right hC]
    unfold stepOne
    exact smul2 hcl _ (sum2 hcl _ fun j hj => put_phiOne hQ hF hT P s D q hs hP hP1 _ _ _ j hFS
      (fun h => Finset.disjoint_left.1 hSC h hj) hSC hFq hCq τ')

/-- The coefficient measure after at most `q` releases. -/
lemma mu_poly (hS : SupportPiece) (a : ℕ) (ha : a ≤ q) :
    ∀ τ : Term V, Poly2 (a * stepDeg q D) fun p r => mu P s p r D a τ := by
  have hcl : PolyClosure := hT.1
  induction a with
  | zero =>
    intro τ
    simp only [mu]
    exact const2 hcl _ _
  | succ a ih =>
    intro τ'
    classical
    have e : ∀ p r : ℝ, mu P s p r D (a + 1) τ' =
        ∑ τ ∈ Finset.univ.filter (Valid q D), mu P s p r D a τ * step P s p r D τ τ' := by
      intro p r
      rw [mu]
      refine (Finset.sum_filter_of_ne fun τ _ h => ?_).symm
      obtain ⟨h1, h2, h3, -, h5⟩ := hS V P s p r D a τ (left_ne_zero_of_mul h)
      exact ⟨h1, h2, by omega, h5.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega)) _)⟩
    simp only [e, Nat.succ_mul]
    exact sum2 hcl _ fun τ hτ => mul2 hcl (ih (by omega) τ)
      (step_poly hQ hF hT P s D q hs hP hP1 τ (Finset.mem_filter.1 hτ).2 τ')

end Release

end PolyRows

open PolyRows in
theorem PolyDegreePiece_holds : PolyDegreePiece := by
  intro hT hQ hF _ hS q D
  refine ⟨q * stepDeg q D, ?_⟩
  intro V _ _ _ P s hs hP hP1 A
  have hcl : PolyClosure := hT.1
  show Poly2 (q * stepDeg q D) fun p r => coef q P s p r D A
  unfold coef
  refine sum2 hcl _ fun a ha => sum2 hcl _ fun S _ => ?_
  have haq : a ≤ q := (Finset.mem_Ico.1 ha).2.le
  have h := mu_poly hQ hF hT P s D q hs hP hP1 hS a haq (S, A, ∅)
  have hle : a * stepDeg q D ≤ q * stepDeg q D := Nat.mul_le_mul_right _ haq
  exact ⟨fun r => hcl.2.2.1 _ _ _ (h.1 r) hle, fun p => hcl.2.2.1 _ _ _ (h.2 p) hle⟩

end Release
end StageB
end ArwLongrange
