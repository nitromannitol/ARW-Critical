/-
One depth of the recursion (piece `DepthStep`).

The data of one instance are a finite set of sites, the family `G` to be avoided and the family `F`.
`Has Q z m f` says that the quantity `f` has, for every instance, an expansion whose terms satisfy
`Q`, whose remainders have at least `m` events, without terms if `z`, and with constants which do
not depend on the instance. These properties are closed under sums, products and finite sums
(from `ExpAlgebra`); the step is then assembled from `OneStep`.
-/
import HighDim.Pieces
import HighDim.Shared

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim
namespace DepthStepProof

/-! ### Connectivity -/

theorem conn_star {V : Type} [DecidableEq V] {U : Finset (Finset V)} {W : Finset V} (hW : W ∈ U)
    (h : ∀ A ∈ U, A ≠ W → ¬ Disjoint A W) : Conn U := by
  intro T hT hne
  obtain ⟨hsub, hnot⟩ := Finset.ssubset_iff_subset_ne.1 hT
  by_cases hWT : W ∈ T
  · have : (U \ T).Nonempty := by
      rw [Finset.sdiff_nonempty]
      exact fun hUT => hnot (Finset.Subset.antisymm hsub hUT)
    obtain ⟨B, hB⟩ := this
    rw [Finset.mem_sdiff] at hB
    refine ⟨W, hWT, B, Finset.mem_sdiff.2 hB, fun hd => ?_⟩
    exact h B hB.1 (fun e => hB.2 (e ▸ hWT)) hd.symm
  · obtain ⟨A, hA⟩ := hne
    exact ⟨A, hA, W, Finset.mem_sdiff.2 ⟨hW, hWT⟩, h A (hsub hA) fun e => hWT (e ▸ hA)⟩

section Events
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

theorem sverts_subset_fverts {F : Finset (Spec V ℓ)} {S : Spec V ℓ} (hS : S ∈ F) :
    sverts S.1 ⊆ fverts F := fun _ hv => mem_fverts.2 ⟨S, hS, hv⟩

theorem meets_of_mem {F : Finset (Spec V ℓ)} {S : Spec V ℓ} (hS : S ∈ F) :
    ¬ Disjoint (sverts S.1) (fverts F) := by
  obtain ⟨v, hv⟩ := sverts_nonempty S
  exact Finset.not_disjoint_iff.2 ⟨v, hv, sverts_subset_fverts hS hv⟩

theorem tunion_singleton (F : Finset (Spec V ℓ)) : tunion [F] = F := by
  simp [tunion]

theorem tunion_card_le {M : ℕ} {τ : List (Finset (Spec V ℓ))} (h1 : τ.length ≤ M)
    (h2 : ∀ G ∈ τ, G.card ≤ M) : (tunion τ).card ≤ M * M := by
  have : ∀ σ : List (Finset (Spec V ℓ)), (∀ G ∈ σ, G.card ≤ M) →
      (tunion σ).card ≤ σ.length * M := by
    intro σ
    induction σ with
    | nil => simp [tunion]
    | cons G σ ih =>
      intro h
      have hu : tunion (G :: σ) = G ∪ tunion σ := rfl
      have h3 := ih fun G' hG' => h G' (List.mem_cons_of_mem _ hG')
      have h4 := h G List.mem_cons_self
      rw [hu, List.length_cons, Nat.add_mul, one_mul]
      exact (Finset.card_union_le _ _).trans (by omega)
  exact (this τ h2).trans (Nat.mul_le_mul_right _ h1)

/-- A single family, seen from a family `F` which all its events meet. -/
theorem connTo_leaf {F F' : Finset (Spec V ℓ)}
    (h : ∀ S ∈ F', ¬ Disjoint (sverts S.1) (fverts F)) : ConnTo (fverts F) [F'] := by
  refine conn_star (W := fverts F) (Finset.mem_insert_self _ _) fun A hA hne => ?_
  rcases Finset.mem_insert.1 hA with e | hA
  · exact absurd e hne
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA
  rw [tunion_singleton] at hS
  exact h S hS

/-- A term connected to the support of `F ∪ I` is connected to the support of `F`, if it
contains `F` and `I` and every event of `I` meets the support of `F`. -/
theorem connTo_shrink {F I : Finset (Spec V ℓ)} {τ : List (Finset (Spec V ℓ))} (hF : F.Nonempty)
    (hsub : F ∪ I ⊆ tunion τ) (hI : ∀ S ∈ I, ¬ Disjoint (sverts S.1) (fverts F))
    (h : ConnTo (fverts (F ∪ I)) τ) : ConnTo (fverts F) τ := by
  unfold ConnTo at h ⊢
  set Sv := (tunion τ).image fun S => sverts S.1 with hSv
  set W := fverts F with hW
  set W' := fverts (F ∪ I) with hW'
  set U := insert W Sv with hU
  have hWne : W.Nonempty := by
    obtain ⟨S, hS⟩ := hF
    obtain ⟨v, hv⟩ := sverts_nonempty S
    exact ⟨v, sverts_subset_fverts hS hv⟩
  have hWW' : W ⊆ W' := fun v hv => by
    obtain ⟨S, hS, hvS⟩ := mem_fverts.1 hv
    exact mem_fverts.2 ⟨S, Finset.mem_union_left _ hS, hvS⟩
  have hmeet : ∀ S ∈ F ∪ I, ¬ Disjoint (sverts S.1) W := fun S hS => by
    rcases Finset.mem_union.1 hS with h | h
    exacts [meets_of_mem h, hI S h]
  -- it suffices to cut with `W` on the side of `T`
  have key : ∀ T ⊆ U, W ∈ T → (U \ T).Nonempty → ∃ A ∈ T, ∃ B ∈ U \ T, ¬ Disjoint A B := by
    intro T hTU hWT hD
    by_contra hno
    have hno' : ∀ A ∈ T, ∀ B ∈ U \ T, Disjoint A B := fun A hA B hB => by
      by_contra hc
      exact hno ⟨A, hA, B, hB, hc⟩
    have hin : ∀ S ∈ F ∪ I, sverts S.1 ∈ T := fun S hS => by
      by_contra hc
      have hSU : sverts S.1 ∈ U :=
        Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem (fun S : Spec V ℓ => sverts S.1) (hsub hS))
      exact hmeet S hS (hno' W hWT _ (Finset.mem_sdiff.2 ⟨hSU, hc⟩)).symm
    set D := U \ T with hDdef
    have hDS : D ⊆ Sv := fun B hB => by
      rw [hDdef, Finset.mem_sdiff, hU, Finset.mem_insert] at hB
      rcases hB.1 with e | h'
      · exact absurd (e ▸ hWT) hB.2
      · exact h'
    have hW'D : W' ∉ D := fun hc => by
      obtain ⟨v, hv⟩ := hWne
      exact Finset.disjoint_left.1 (hno' W hWT W' hc) hv (hWW' hv)
    have hDss : D ⊂ insert W' Sv := by
      refine Finset.ssubset_iff_subset_ne.2
        ⟨hDS.trans (Finset.subset_insert _ _), fun e => hW'D ?_⟩
      rw [e]
      exact Finset.mem_insert_self _ _
    obtain ⟨A, hA, B, hB, hAB⟩ := h D hDss hD
    rw [Finset.mem_sdiff, Finset.mem_insert] at hB
    rcases hB.1 with e | hBS
    · rw [e] at hAB
      obtain ⟨v, hvA, hvW⟩ := Finset.not_disjoint_iff.1 hAB
      obtain ⟨S, hS, hvS⟩ := mem_fverts.1 hvW
      exact Finset.disjoint_left.1 (hno' _ (hin S hS) A hA) hvS hvA
    · have hBT : B ∈ T := by
        by_contra hc
        exact hB.2 (Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hBS, hc⟩)
      exact hAB (hno' B hBT A hA).symm
  intro T hT hne
  obtain ⟨hTU, hTne⟩ := Finset.ssubset_iff_subset_ne.1 hT
  have hD : (U \ T).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun hc => hTne (Finset.Subset.antisymm hTU hc)
  by_cases hWT : W ∈ T
  · exact key T hTU hWT hD
  · have hWD : W ∈ U \ T := Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, hWT⟩
    have e : U \ (U \ T) = T := Finset.sdiff_sdiff_eq_self hTU
    obtain ⟨A, hA, B, hB, hAB⟩ := key (U \ T) Finset.sdiff_subset hWD (by rw [e]; exact hne)
    rw [e] at hB
    exact ⟨B, hB, A, hA, fun hd => hAB hd.symm⟩

end Events

/-! ### Uniform families of expansions -/

/-- One instance: sites, the family `G` to be avoided and the family `F`. -/
structure Dat (ℓ B : ℕ) where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  G : Finset (Spec V ℓ)
  F : Finset (Spec V ℓ)
  ne : F.Nonempty
  dis : Disjoint F G
  card : F.card ≤ B

attribute [instance] Dat.fin Dat.dec

variable {ℓ B : ℕ}

/-- A quantity which depends on the bit law, the matrix and the tilt. -/
abbrev Val (ℓ B : ℕ) :=
  ∀ d : Dat ℓ B, (ℝ → Measure (ℤ → Bool)) → Matrix d.V d.V ℝ → ℝ → ℝ

/-- A condition on the terms, with the bound `M` on their size. -/
abbrev Shape (ℓ B : ℕ) := ℕ → ∀ d : Dat ℓ B, List (Finset (Spec d.V ℓ)) → Prop

/-- The hypotheses under which the approximations are claimed. -/
def Hyp (M0 : ℕ) (d : Dat ℓ B) (β : ℝ → Measure (ℤ → Bool)) (x : Matrix d.V d.V ℝ) (t : ℝ) : Prop :=
  (∀ s, IsProbabilityMeasure (β s)) ∧ Sub x ∧ Small β ℓ M0 x t

def Has (M0 : ℕ) (Q : Shape ℓ B) (z : Prop) (m : Dat ℓ B → ℕ) (f : Val ℓ B) : Prop :=
  ∃ M : ℕ, ∃ C : ℝ, ∀ d : Dat ℓ B, ∃ E : Exp d.V ℓ,
    (∀ τ ∈ E.T ∪ E.R, Q M d τ) ∧ E.Coeffs C (m d) ∧ (z → E.T = ∅) ∧
    ∀ β x t, Hyp M0 d β x t → E.Approx β x t (f d β x t)

def QF : Shape ℓ B := fun M d τ =>
  τ.length ≤ M ∧ (∀ G ∈ τ, G.card ≤ M) ∧ d.F ⊆ tunion τ ∧ ConnTo (fverts d.F) τ

def QH : Shape ℓ B := fun M d τ =>
  τ.length ≤ M ∧ (∀ G ∈ τ, G.card ≤ M) ∧
    ∃ I ⊆ tunion τ, (∀ S ∈ I, ¬ Disjoint (sverts S.1) (fverts d.F)) ∧ ConnTo (fverts I) τ

theorem QF_mono {M M' : ℕ} (h : M ≤ M') {d : Dat ℓ B} {τ} (hq : QF M d τ) : QF M' d τ :=
  ⟨hq.1.trans h, fun G hG => (hq.2.1 G hG).trans h, hq.2.2⟩

theorem QH_mono {M M' : ℕ} (h : M ≤ M') {d : Dat ℓ B} {τ} (hq : QH M d τ) : QH M' d τ :=
  ⟨hq.1.trans h, fun G hG => (hq.2.1 G hG).trans h, hq.2.2⟩

theorem coeffs_mono {V : Type} [Fintype V] [DecidableEq V] {E : Exp V ℓ} {C C' : ℝ} {m m' : ℕ}
    (h : E.Coeffs C m) (hC : C ≤ C') (hm : m' ≤ m) : E.Coeffs C' m' :=
  ⟨fun τ => ⟨(h.1 τ).1.trans hC, (h.1 τ).2.1, (h.1 τ).2.2.trans hC⟩,
    fun τ hτ => hm.trans (h.2 τ hτ)⟩

variable {M0 : ℕ} {Q : Shape ℓ B} {z : Prop} {m m' : Dat ℓ B → ℕ} {f g : Val ℓ B}

theorem Has.mono (h : Has M0 Q z m f) (hm : ∀ d, m' d ≤ m d) : Has M0 Q z m' f := by
  obtain ⟨M, C, h⟩ := h
  refine ⟨M, C, fun d => ?_⟩
  obtain ⟨E, h1, h2, h3, h4⟩ := h d
  exact ⟨E, h1, coeffs_mono h2 le_rfl (hm d), h3, h4⟩

theorem Has.weak (h : Has M0 Q z m f) : Has M0 Q False m f := by
  obtain ⟨M, C, h⟩ := h
  refine ⟨M, C, fun d => ?_⟩
  obtain ⟨E, h1, h2, -, h4⟩ := h d
  exact ⟨E, h1, h2, False.elim, h4⟩

theorem Has.congr (h : Has M0 Q z m f) (e : ∀ d β x t, f d β x t = g d β x t) :
    Has M0 Q z m g := by
  have : f = g := by
    funext d β x t
    exact e d β x t
  exact this ▸ h

/-- Without terms, a majorant serves for everything below it. -/
theorem Has.dom (h : Has M0 Q True m f)
    (hg : ∀ d β x t, Hyp M0 d β x t → |g d β x t| ≤ f d β x t) : Has M0 Q True m g := by
  obtain ⟨M, C, h⟩ := h
  refine ⟨M, C, fun d => ?_⟩
  obtain ⟨E, h1, h2, h3, h4⟩ := h d
  refine ⟨E, h1, h2, h3, fun β x t hy => ?_⟩
  have h5 := h4 β x t hy
  unfold Exp.Approx at h5 ⊢
  rw [h3 trivial] at h5 ⊢
  simp only [Finset.sum_empty, sub_zero] at h5 ⊢
  exact ((hg d β x t hy).trans (le_abs_self _)).trans h5

def smulE {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) (E : Exp V ℓ) : Exp V ℓ :=
  ⟨E.T, E.R, fun τ => a * E.c τ, fun τ => |a| * E.r τ⟩

theorem smulE_coeffs {V : Type} [Fintype V] [DecidableEq V] {a : ℝ} {E : Exp V ℓ} {C : ℝ} {n : ℕ}
    (h : E.Coeffs C n) : (smulE a E).Coeffs (|a| * C) n := by
  refine ⟨fun τ => ⟨?_, ?_, ?_⟩, h.2⟩
  · simp only [smulE, abs_mul]
    exact mul_le_mul_of_nonneg_left (h.1 τ).1 (abs_nonneg _)
  · exact mul_nonneg (abs_nonneg _) (h.1 τ).2.1
  · exact mul_le_mul_of_nonneg_left (h.1 τ).2.2 (abs_nonneg _)

theorem smulE_approx {V : Type} [Fintype V] [DecidableEq V] (a : ℝ) {E : Exp V ℓ}
    {β : ℝ → Measure (ℤ → Bool)} {x : Matrix V V ℝ} {t v : ℝ} (h : E.Approx β x t v) :
    (smulE a E).Approx β x t (a * v) := by
  unfold Exp.Approx at h ⊢
  simp only [smulE, mul_assoc, ← Finset.mul_sum]
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem Has.smul (a : ℝ) (h : Has M0 Q z m f) :
    Has M0 Q z m (fun d β x t => a * f d β x t) := by
  obtain ⟨M, C, h⟩ := h
  refine ⟨M, |a| * C, fun d => ?_⟩
  obtain ⟨E, h1, h2, h3, h4⟩ := h d
  exact ⟨smulE a E, h1, smulE_coeffs h2, h3, fun β x t hy => smulE_approx a (h4 β x t hy)⟩

theorem Has.add (alg : ExpAlgebra) (hf : Has M0 QF z m f) (hg : Has M0 QF z m g) :
    Has M0 QF z m (fun d β x t => f d β x t + g d β x t) := by
  obtain ⟨M1, C1, hf⟩ := hf
  obtain ⟨M2, C2, hg⟩ := hg
  obtain ⟨M', C', H⟩ := alg.2.1 (max M1 M2) (max C1 C2)
  refine ⟨M', C', fun d => ?_⟩
  obtain ⟨E1, a1, a2, a3, a4⟩ := hf d
  obtain ⟨E2, b1, b2, b3, b4⟩ := hg d
  obtain ⟨E, hE, hT, happ⟩ := H d.V ℓ E1 E2 d.F (m d)
    ⟨fun τ hτ => QF_mono (le_max_left _ _) (a1 τ hτ), coeffs_mono a2 (le_max_left _ _) le_rfl⟩
    ⟨fun τ hτ => QF_mono (le_max_right _ _) (b1 τ hτ), coeffs_mono b2 (le_max_right _ _) le_rfl⟩
  exact ⟨E, hE.1, hE.2, fun hz => hT (a3 hz) (b3 hz),
    fun β x t hy => happ β x t _ _ (a4 β x t hy) (b4 β x t hy)⟩

/-- A product keeps the smaller count. -/
theorem Has.mul (alg : ExpAlgebra) {z' : Prop} {m1 m2 : Dat ℓ B → ℕ} (hf : Has M0 QF z m1 f)
    (hg : Has M0 QH z' m2 g) :
    Has M0 QF False (fun d => min (m1 d) (d.F.card + m2 d))
      (fun d β x t => f d β x t * g d β x t) := by
  obtain ⟨M1, C1, hf⟩ := hf
  obtain ⟨M2, C2, hg⟩ := hg
  obtain ⟨M', C', H⟩ := alg.1 (max M1 M2) (max C1 C2)
  refine ⟨M', C', fun d => ?_⟩
  obtain ⟨E1, a1, a2, -, a4⟩ := hf d
  obtain ⟨E2, b1, b2, -, b4⟩ := hg d
  obtain ⟨E, hE, -, happ⟩ := H d.V ℓ E1 E2 d.F (m1 d) (m2 d)
    ⟨fun τ hτ => QF_mono (le_max_left _ _) (a1 τ hτ), coeffs_mono a2 (le_max_left _ _) le_rfl⟩
    ⟨fun τ hτ => QH_mono (le_max_right _ _) (b1 τ hτ), coeffs_mono b2 (le_max_right _ _) le_rfl⟩
  exact ⟨E, hE.1, hE.2, False.elim,
    fun β x t hy => happ β x t _ _ (a4 β x t hy) (b4 β x t hy)⟩

/-- Without terms, the counts of a product add. -/
theorem Has.mulZ (alg : ExpAlgebra) {m1 m2 : Dat ℓ B → ℕ} (hf : Has M0 QF True m1 f)
    (hg : Has M0 QH True m2 g) :
    Has M0 QF True (fun d => m1 d + m2 d) (fun d β x t => f d β x t * g d β x t) := by
  obtain ⟨M1, C1, hf⟩ := hf
  obtain ⟨M2, C2, hg⟩ := hg
  obtain ⟨M', C', H⟩ := alg.1 (max M1 M2) (max C1 C2)
  refine ⟨M', C', fun d => ?_⟩
  obtain ⟨E1, a1, a2, a3, a4⟩ := hf d
  obtain ⟨E2, b1, b2, b3, b4⟩ := hg d
  obtain ⟨E, hE, hz, happ⟩ := H d.V ℓ E1 E2 d.F (m1 d) (m2 d)
    ⟨fun τ hτ => QF_mono (le_max_left _ _) (a1 τ hτ), coeffs_mono a2 (le_max_left _ _) le_rfl⟩
    ⟨fun τ hτ => QH_mono (le_max_right _ _) (b1 τ hτ), coeffs_mono b2 (le_max_right _ _) le_rfl⟩
  obtain ⟨hT, hC⟩ := hz (a3 trivial) (b3 trivial)
  exact ⟨E, hE.1, hC, fun _ => hT,
    fun β x t hy => happ β x t _ _ (a4 β x t hy) (b4 β x t hy)⟩

/-- A sum over small families `I`, each of which is read off the terms of its expansion. -/
theorem Has.sum (alg : ExpAlgebra) (n : ℕ)
    (hQ : ∀ M (d : Dat ℓ B) τ, Q M d τ → τ.length ≤ M ∧ ∀ G ∈ τ, G.card ≤ M)
    (J : ∀ d : Dat ℓ B, Finset (Finset (Spec d.V ℓ)))
    (σ : ∀ d : Dat ℓ B, Finset (Spec d.V ℓ) → ℝ) (hσ : ∀ d I, |σ d I| ≤ 1)
    (φ : ∀ d : Dat ℓ B, Finset (Spec d.V ℓ) → (ℝ → Measure (ℤ → Bool)) →
      Matrix d.V d.V ℝ → ℝ → ℝ)
    (h : ∃ M : ℕ, ∃ C : ℝ, ∀ d : Dat ℓ B, ∀ I ∈ J d, I.card ≤ n ∧ ∃ E : Exp d.V ℓ,
      (∀ τ ∈ E.T ∪ E.R, Q M d τ ∧ I ⊆ tunion τ) ∧ E.Coeffs C (m d) ∧ (z → E.T = ∅) ∧
      ∀ β x t, Hyp M0 d β x t → E.Approx β x t (φ d I β x t)) :
    Has M0 Q z m (fun d β x t => ∑ I ∈ J d, σ d I * φ d I β x t) := by
  obtain ⟨M, C, h⟩ := h
  set N : ℕ := 2 ^ (M * M) with hN
  refine ⟨M, N * max C 0, fun d => ?_⟩
  have h' : ∀ I, ∃ E : Exp d.V ℓ, I ∈ J d →
      (∀ τ ∈ E.T ∪ E.R, Q M d τ ∧ I ⊆ tunion τ) ∧ E.Coeffs C (m d) ∧ (z → E.T = ∅) ∧
      ∀ β x t, Hyp M0 d β x t → E.Approx β x t (φ d I β x t) := by
    intro I
    by_cases hI : I ∈ J d
    · obtain ⟨-, E, hE⟩ := h d I hI
      exact ⟨E, fun _ => hE⟩
    · exact ⟨⟨∅, ∅, fun _ => 0, fun _ => 0⟩, fun hc => absurd hc hI⟩
  choose E hE using h'
  have hco : ∀ I ∈ J d, (smulE (σ d I) (E I)).Coeffs (max C 0) (m d) := by
    intro I hI
    refine coeffs_mono (smulE_coeffs (hE I hI).2.1) ?_ le_rfl
    calc |σ d I| * C ≤ |σ d I| * max C 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
      _ ≤ 1 * max C 0 := mul_le_mul_of_nonneg_right (hσ d I) (le_max_right _ _)
      _ = max C 0 := one_mul _
  have hmult : ∀ τ, ((J d).filter fun I =>
      τ ∈ (smulE (σ d I) (E I)).T ∪ (smulE (σ d I) (E I)).R).card ≤ N := by
    intro τ
    set S := (J d).filter fun I =>
      τ ∈ (smulE (σ d I) (E I)).T ∪ (smulE (σ d I) (E I)).R with hS
    rcases S.eq_empty_or_nonempty with h0 | ⟨I0, hI0⟩
    · simp [h0]
    have hmem : ∀ I ∈ S, Q M d τ ∧ I ⊆ tunion τ := fun I hI => by
      rw [hS, Finset.mem_filter] at hI
      exact (hE I hI.1).1 τ hI.2
    have hsz := hQ M d τ (hmem I0 hI0).1
    have hsub : S ⊆ (tunion τ).powerset := fun I hI => Finset.mem_powerset.2 (hmem I hI).2
    calc S.card ≤ (tunion τ).powerset.card := Finset.card_le_card hsub
      _ = 2 ^ (tunion τ).card := Finset.card_powerset _
      _ ≤ N := Nat.pow_le_pow_right two_pos (tunion_card_le hsz.1 hsz.2)
  obtain ⟨E', hT, hR, hC, happ⟩ := alg.2.2 d.V ℓ _ (J d) (fun I => smulE (σ d I) (E I))
    (max C 0) (m d) N (le_max_right _ _) hco hmult
  refine ⟨E', fun τ hτ => ?_, hC, fun hz => ?_, fun β x t hy => ?_⟩
  · rcases Finset.mem_union.1 hτ with h1 | h1
    · obtain ⟨I, hI, h2⟩ := Finset.mem_biUnion.1 (hT h1)
      exact ((hE I hI).1 τ (Finset.mem_union_left _ h2)).1
    · obtain ⟨I, hI, h2⟩ := Finset.mem_biUnion.1 (hR h1)
      exact ((hE I hI).1 τ (Finset.mem_union_right _ h2)).1
  · refine Finset.eq_empty_of_forall_notMem fun τ hτ => ?_
    obtain ⟨I, hI, h2⟩ := Finset.mem_biUnion.1 (hT hτ)
    have h3 : (E I).T = ∅ := (hE I hI).2.2.1 hz
    change τ ∈ (E I).T at h2
    rw [h3] at h2
    exact Finset.notMem_empty _ h2
  · exact happ β x t _ fun I hI => smulE_approx _ ((hE I hI).2.2.2 β x t hy)

/-! ### Leaves -/

section Leaf
variable {V : Type} [Fintype V] [DecidableEq V]

def leafT (F : Finset (Spec V ℓ)) : Exp V ℓ := ⟨{[F]}, ∅, fun _ => 1, fun _ => 0⟩

def leafR (F : Finset (Spec V ℓ)) : Exp V ℓ := ⟨∅, {[F]}, fun _ => 0, fun _ => 2⟩

theorem leafT_coeffs (F : Finset (Spec V ℓ)) (n : ℕ) : (leafT F).Coeffs 2 n := by
  refine ⟨fun τ => ?_, fun τ hτ => by simp [leafT] at hτ⟩
  norm_num [leafT]

theorem leafR_coeffs (F : Finset (Spec V ℓ)) {n : ℕ} (h : n ≤ F.card) : (leafR F).Coeffs 2 n := by
  refine ⟨fun τ => ?_, fun τ hτ => ?_⟩
  · norm_num [leafR]
  · have : τ = [F] := Finset.mem_singleton.1 hτ
    simpa [this, tevents] using h

theorem leafT_approx (F : Finset (Spec V ℓ)) (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ)
    (t : ℝ) : (leafT F).Approx β x t (probI β x t F) := by
  simp [Exp.Approx, leafT, tval]

theorem leafR_approx (F : Finset (Spec V ℓ)) {β : ℝ → Measure (ℤ → Bool)} {x : Matrix V V ℝ}
    {t v : ℝ} (h0 : 0 ≤ v) (h : v ≤ 2 * probI β x t F) : (leafR F).Approx β x t v := by
  simpa [Exp.Approx, leafR, tval, abs_of_nonneg h0] using h

theorem leaf_mem {F : Finset (Spec V ℓ)} {τ} (h : τ ∈ (leafT F).T ∪ (leafT F).R) : τ = [F] := by
  simpa [leafT] using h

theorem leafR_mem {F : Finset (Spec V ℓ)} {τ} (h : τ ∈ (leafR F).T ∪ (leafR F).R) : τ = [F] := by
  simpa [leafR] using h

end Leaf

theorem probI_nonneg {V : Type} [Fintype V] [DecidableEq V] (β : ℝ → Measure (ℤ → Bool))
    (x : Matrix V V ℝ) (t : ℝ) (F : Finset (Spec V ℓ)) : 0 ≤ probI β x t F :=
  ENNReal.toReal_nonneg

theorem condP_nonneg {V : Type} [Fintype V] [DecidableEq V] (β : ℝ → Measure (ℤ → Bool))
    (x : Matrix V V ℝ) (t : ℝ) (G F : Finset (Spec V ℓ)) : 0 ≤ condP β x t G F :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem small_mono {V : Type} [Fintype V] [DecidableEq V] {β : ℝ → Measure (ℤ → Bool)}
    {x : Matrix V V ℝ} {t : ℝ} {M M' : ℕ} (h : M ≤ M') (hs : Small β ℓ M' x t) :
    Small β ℓ M x t := by
  refine ⟨fun G F hF => hs.1 G F (hF.trans h), fun v => (hs.2 v).trans ?_⟩
  have h' : (M : ℝ) ≤ M' := by exact_mod_cast h
  apply one_div_le_one_div_of_le
  · positivity
  · gcongr

/-! ### The step -/

/-- The events of `G` which meet the support of `F`. -/
noncomputable def Γ (d : Dat ℓ B) : Finset (Spec d.V ℓ) :=
  d.G.filter fun S => ¬ Disjoint (sverts S.1) (fverts d.F)

noncomputable def H (d : Dat ℓ B) : Finset (Spec d.V ℓ) := d.G \ Γ d

/-- The nonempty subfamilies of `Γ` with at most `K` events. -/
noncomputable def J (K : ℕ) (d : Dat ℓ B) : Finset (Finset (Spec d.V ℓ)) :=
  (Γ d).powerset.filter fun I => I.Nonempty ∧ I.card ≤ K

theorem mem_J {K : ℕ} {d : Dat ℓ B} {I} (h : I ∈ J K d) : I ⊆ Γ d ∧ I.Nonempty ∧ I.card ≤ K := by
  rw [J, Finset.mem_filter, Finset.mem_powerset] at h
  exact h

theorem mem_pow {n : ℕ} {d : Dat ℓ B} {I} (hn : 0 < n) (h : I ∈ (Γ d).powersetCard n) :
    I ⊆ Γ d ∧ I.Nonempty ∧ I.card = n := by
  rw [Finset.mem_powersetCard] at h
  exact ⟨h.1, Finset.card_pos.1 (h.2 ▸ hn), h.2⟩

section Sub
variable {d : Dat ℓ B} {I : Finset (Spec d.V ℓ)} (hI : I ⊆ Γ d)
include hI

theorem meets_of_sub : ∀ S ∈ I, ¬ Disjoint (sverts S.1) (fverts d.F) :=
  fun _ hS => (Finset.mem_filter.1 (hI hS)).2

theorem meets_union : ∀ S ∈ d.F ∪ I, ¬ Disjoint (sverts S.1) (fverts d.F) := fun S hS => by
  rcases Finset.mem_union.1 hS with h | h
  exacts [meets_of_mem h, meets_of_sub hI S h]

theorem disj_H : Disjoint I (H d) :=
  Finset.disjoint_left.2 fun _ hS hH => (Finset.mem_sdiff.1 hH).2 (hI hS)

theorem disj_union_H : Disjoint (d.F ∪ I) (H d) :=
  Finset.disjoint_union_left.2 ⟨d.dis.mono_right Finset.sdiff_subset, disj_H hI⟩

theorem card_F_union : (d.F ∪ I).card = d.F.card + I.card :=
  Finset.card_union_of_disjoint
    (d.dis.mono_right (hI.trans (Finset.filter_subset _ _)))

end Sub

/-- The majorant `2 · P(F')` of a conditional probability, as an expansion without terms. -/
theorem leafR_fits {d : Dat ℓ B} {F' : Finset (Spec d.V ℓ)} {M n : ℕ} (hsub : d.F ⊆ F')
    (hm : ∀ S ∈ F', ¬ Disjoint (sverts S.1) (fverts d.F)) (hM : 1 ≤ M) (hc : F'.card ≤ M)
    (hn : n ≤ F'.card) :
    (∀ τ ∈ (leafR F').T ∪ (leafR F').R, QF M d τ) ∧ (leafR F').Coeffs 2 n := by
  refine ⟨fun τ hτ => ?_, leafR_coeffs _ hn⟩
  rw [leafR_mem hτ]
  refine ⟨by simpa using hM, by simpa using hc, ?_, connTo_leaf hm⟩
  rw [tunion_singleton]
  exact hsub

theorem leafR_hangs {d : Dat ℓ B} {I : Finset (Spec d.V ℓ)} {M n : ℕ}
    (hm : ∀ S ∈ I, ¬ Disjoint (sverts S.1) (fverts d.F)) (hM : 1 ≤ M) (hc : I.card ≤ M)
    (hn : n ≤ I.card) :
    (∀ τ ∈ (leafR I).T ∪ (leafR I).R, QH M d τ ∧ I ⊆ tunion τ) ∧ (leafR I).Coeffs 2 n := by
  refine ⟨fun τ hτ => ?_, leafR_coeffs _ hn⟩
  rw [leafR_mem hτ]
  have h1 : I ⊆ tunion [I] := by rw [tunion_singleton]
  exact ⟨⟨by simpa using hM, by simpa using hc, I, h1, hm,
    connTo_leaf fun S hS => meets_of_mem hS⟩, h1⟩

theorem hQF : ∀ M (d : Dat ℓ B) τ, QF M d τ → τ.length ≤ M ∧ ∀ G ∈ τ, G.card ≤ M :=
  fun _ _ _ h => ⟨h.1, h.2.1⟩

theorem hQH : ∀ M (d : Dat ℓ B) τ, QH M d τ → τ.length ≤ M ∧ ∀ G ∈ τ, G.card ≤ M :=
  fun _ _ _ h => ⟨h.1, h.2.1⟩

/-- `P(F)` itself, exactly. -/
theorem has_probI (n : Dat ℓ B → ℕ) :
    Has M0 QF False n (fun d β x t => probI β x t d.F) := by
  refine ⟨B + 1, 2, fun d => ⟨leafT d.F, fun τ hτ => ?_, leafT_coeffs _ _, False.elim,
    fun β x t _ => leafT_approx _ β x t⟩⟩
  rw [leaf_mem hτ]
  have h1 : d.F ⊆ tunion [d.F] := by rw [tunion_singleton]
  exact ⟨by simp, by simpa using d.card.trans (Nat.le_succ _), h1,
    connTo_leaf fun S hS => meets_of_mem hS⟩

/-- `P(F)` as a majorant without terms. -/
theorem has_probI_maj :
    Has M0 QF True (fun d : Dat ℓ B => d.F.card) (fun d β x t => probI β x t d.F) := by
  refine ⟨B + 1, 2, fun d => ?_⟩
  obtain ⟨h1, h2⟩ := leafR_fits (d := d) (F' := d.F) (M := B + 1) (n := d.F.card)
    Finset.Subset.rfl (fun S hS => meets_of_mem hS) (by omega) (d.card.trans (Nat.le_succ _)) le_rfl
  refine ⟨leafR d.F, h1, h2, fun _ => rfl, fun β x t _ => leafR_approx _ (probI_nonneg _ _ _ _) ?_⟩
  linarith [probI_nonneg β x t d.F]

end DepthStepProof

open DepthStepProof in
theorem DepthStep_holds : DepthStep := by
  intro fac one bon alg ℓ _ k hk B M C ih
  set K : ℕ := 2 ^ ℓ with hK
  set M0 : ℕ := max M (B + 2 * K + 2) with hM0
  have hMM0 : M ≤ M0 := le_max_left _ _
  have hBM0 : B + 2 * K + 2 ≤ M0 := le_max_right _ _
  -- the expansions of the previous depth
  have ih' : ∀ (d : Dat ℓ B) (F' : Finset (Spec d.V ℓ)), F'.Nonempty → Disjoint F' (H d) →
      F'.card ≤ B + K → ∃ E : Exp d.V ℓ, E.Fits M C (F'.card + k) F' ∧
        ∀ β x t, Hyp M0 d β x t → E.Approx β x t (condP β x t (H d) F') := by
    intro d F' h1 h2 h3
    obtain ⟨E, hE, happ⟩ := ih d.V (H d) F' h1 h2 h3
    refine ⟨E, hE, fun β x t hy => ?_⟩
    obtain ⟨hp, hx, hs⟩ := hy
    have := hp
    exact happ β x t hx (small_mono hMM0 hs)
  -- the numerator
  have hN : Has M0 QF False (fun d : Dat ℓ B => d.F.card + (k + 1))
      (fun d β x t => probI β x t d.F
        + ∑ I ∈ J K d, (-1 : ℝ) ^ I.card * condP β x t (H d) (d.F ∪ I)) := by
    refine (has_probI _).add alg
      (Has.sum alg K hQF (J K) (fun _ I => (-1) ^ I.card) (fun _ I => by simp)
        (fun d I β x t => condP β x t (H d) (d.F ∪ I)) ⟨M, C, fun d I hI => ?_⟩)
    obtain ⟨hIΓ, hIne, hIK⟩ := mem_J hI
    have hcard := card_F_union hIΓ
    have hIpos := hIne.card_pos
    have hdc := d.card
    obtain ⟨E, hE, happ⟩ := ih' d (d.F ∪ I) (d.ne.mono Finset.subset_union_left)
      (disj_union_H hIΓ) (by omega)
    refine ⟨hIK, E, fun τ hτ => ?_, coeffs_mono hE.2 le_rfl (by omega), False.elim, happ⟩
    obtain ⟨h1, h2, h3, h4⟩ := hE.1 τ hτ
    exact ⟨⟨h1, h2, Finset.subset_union_left.trans h3,
      connTo_shrink d.ne h3 (meets_of_sub hIΓ) h4⟩, Finset.subset_union_right.trans h3⟩
  -- the denominator
  have hq : Has M0 QH False (fun _ : Dat ℓ B => k + 1)
      (fun d β x t => ∑ I ∈ J K d, (-1 : ℝ) ^ (I.card + 1) * condP β x t (H d) I) := by
    refine Has.sum alg K hQH (J K) (fun _ I => (-1) ^ (I.card + 1)) (fun _ I => by simp)
      (fun d I β x t => condP β x t (H d) I) ⟨M, C, fun d I hI => ?_⟩
    obtain ⟨hIΓ, hIne, hIK⟩ := mem_J hI
    have hIpos := hIne.card_pos
    obtain ⟨E, hE, happ⟩ := ih' d I hIne (disj_H hIΓ) (by omega)
    refine ⟨hIK, E, fun τ hτ => ?_, coeffs_mono hE.2 le_rfl (by omega), False.elim, happ⟩
    obtain ⟨h1, h2, h3, h4⟩ := hE.1 τ hτ
    exact ⟨⟨h1, h2, I, h3, meets_of_sub hIΓ, h4⟩, h3⟩
  -- numerator times the geometric series
  have hNq : ∀ j : ℕ, Has M0 QF False (fun d : Dat ℓ B => d.F.card + (k + 1))
      (fun d β x t => (probI β x t d.F
          + ∑ I ∈ J K d, (-1 : ℝ) ^ I.card * condP β x t (H d) (d.F ∪ I))
        * (∑ I ∈ J K d, (-1 : ℝ) ^ (I.card + 1) * condP β x t (H d) I) ^ j) := by
    intro j
    induction j with
    | zero => exact hN.congr fun d β x t => by simp
    | succ j ih =>
      exact ((ih.mul alg hq).mono fun d => by simp).congr fun d β x t => by ring
  have hS : ∀ n : ℕ, Has M0 QF False (fun d : Dat ℓ B => d.F.card + (k + 1))
      (fun d β x t => (probI β x t d.F
          + ∑ I ∈ J K d, (-1 : ℝ) ^ I.card * condP β x t (H d) (d.F ∪ I))
        * ∑ i ∈ Finset.range (n + 1),
            (∑ I ∈ J K d, (-1 : ℝ) ^ (I.card + 1) * condP β x t (H d) I) ^ i) := by
    intro n
    induction n with
    | zero => exact (hNq 0).congr fun d β x t => by simp
    | succ n ih =>
      exact (ih.add alg (hNq (n + 1))).congr fun d β x t => by
        rw [Finset.sum_range_succ _ (n + 1), mul_add]
  -- the error: all factors are leaves without terms
  have heN : Has M0 QF True (fun d : Dat ℓ B => d.F.card + (K + 1))
      (fun d β x t => ∑ I ∈ (Γ d).powersetCard (K + 1), condP β x t (H d) (d.F ∪ I)) := by
    refine (Has.sum alg (K + 1) hQF (fun d => (Γ d).powersetCard (K + 1)) (fun _ _ => 1)
      (fun _ _ => by simp) (fun d I β x t => condP β x t (H d) (d.F ∪ I))
      ⟨M0, 2, fun d I hI => ?_⟩).congr fun d β x t => by simp
    obtain ⟨hIΓ, -, hIc⟩ := mem_pow (Nat.succ_pos K) hI
    have hcard := card_F_union hIΓ
    have hdc := d.card
    have hle : (d.F ∪ I).card ≤ M0 := by omega
    obtain ⟨h1, h2⟩ := leafR_fits (d := d) (F' := d.F ∪ I) (M := M0) (n := d.F.card + (K + 1))
      Finset.subset_union_left (meets_union hIΓ) (by omega) hle (by omega)
    refine ⟨hIc.le, leafR (d.F ∪ I), fun τ hτ => ⟨h1 τ hτ, ?_⟩, h2, fun _ => rfl,
      fun β x t hy => leafR_approx _ (condP_nonneg _ _ _ _ _) (hy.2.2.1 _ _ hle).2⟩
    rw [leafR_mem hτ, tunion_singleton]
    exact Finset.subset_union_right
  have hNaS : Has M0 QF True (fun d : Dat ℓ B => d.F.card)
      (fun d β x t => ∑ I ∈ J K d, condP β x t (H d) (d.F ∪ I)) := by
    refine (Has.sum alg K hQF (J K) (fun _ _ => 1)
      (fun _ _ => by simp) (fun d I β x t => condP β x t (H d) (d.F ∪ I))
      ⟨M0, 2, fun d I hI => ?_⟩).congr fun d β x t => by simp
    obtain ⟨hIΓ, -, hIK⟩ := mem_J hI
    have hcard := card_F_union hIΓ
    have hdc := d.card
    have hle : (d.F ∪ I).card ≤ M0 := by omega
    obtain ⟨h1, h2⟩ := leafR_fits (d := d) (F' := d.F ∪ I) (M := M0) (n := d.F.card)
      Finset.subset_union_left (meets_union hIΓ) (by omega) hle (by omega)
    refine ⟨hIK, leafR (d.F ∪ I), fun τ hτ => ⟨h1 τ hτ, ?_⟩, h2, fun _ => rfl,
      fun β x t hy => leafR_approx _ (condP_nonneg _ _ _ _ _) (hy.2.2.1 _ _ hle).2⟩
    rw [leafR_mem hτ, tunion_singleton]
    exact Finset.subset_union_right
  have hNa := (has_probI_maj (ℓ := ℓ) (B := B) (M0 := M0)).add alg hNaS
  -- sums of the leaves `P(I)`, `I` nonempty
  have hleaf : ∀ (n c : ℕ) (Jf : ∀ d : Dat ℓ B, Finset (Finset (Spec d.V ℓ))), n ≤ M0 →
      (∀ d, ∀ I ∈ Jf d, I ⊆ Γ d ∧ I.Nonempty ∧ I.card ≤ n ∧ c ≤ I.card) →
      Has M0 QH True (fun _ => c) (fun d β x t => ∑ I ∈ Jf d, condP β x t (H d) I) := by
    intro n c Jf hn hJf
    refine (Has.sum alg n hQH Jf (fun _ _ => 1) (fun _ _ => by simp)
      (fun d I β x t => condP β x t (H d) I) ⟨M0, 2, fun d I hI => ?_⟩).congr
      fun d β x t => by simp
    obtain ⟨hIΓ, -, hIn, hIc⟩ := hJf d I hI
    have hle : I.card ≤ M0 := hIn.trans hn
    obtain ⟨h1, h2⟩ := leafR_hangs (d := d) (I := I) (M := M0) (n := c)
      (meets_of_sub hIΓ) (by omega) hle hIc
    exact ⟨hIn, leafR I, h1, h2, fun _ => rfl,
      fun β x t hy => leafR_approx _ (condP_nonneg _ _ _ _ _) (hy.2.2.1 _ _ hle).2⟩
  have hqa := hleaf K 1 (J K) (by omega) fun d I hI => by
    obtain ⟨h1, h2, h3⟩ := mem_J hI
    exact ⟨h1, h2, h3, h2.card_pos⟩
  have hq1 := hleaf 1 1 (fun d => (Γ d).powersetCard 1) (by omega) fun d I hI => by
    obtain ⟨h1, h2, h3⟩ := mem_pow Nat.one_pos hI
    exact ⟨h1, h2, h3.le, h3.ge⟩
  have heq := hleaf (K + 1) (K + 1) (fun d => (Γ d).powersetCard (K + 1)) (by omega)
    fun d I hI => by
      obtain ⟨h1, h2, h3⟩ := mem_pow (Nat.succ_pos K) hI
      exact ⟨h1, h2, h3.le, h3.ge⟩
  have hpow := fun j : ℕ => (show Has M0 QF True (fun d : Dat ℓ B => d.F.card + j)
      (fun d β x t => (probI β x t d.F + ∑ I ∈ J K d, condP β x t (H d) (d.F ∪ I))
        * (∑ I ∈ (Γ d).powersetCard 1, condP β x t (H d) I) ^ j) by
    induction j with
    | zero => exact hNa.congr fun d β x t => by simp
    | succ j ih =>
      exact ((ih.mulZ alg hq1).mono fun d => by omega).congr fun d β x t => by ring)
  have hpow1 := fun j : ℕ => (show Has M0 QF True (fun d : Dat ℓ B => d.F.card)
      (fun d β x t => (probI β x t d.F + ∑ I ∈ J K d, condP β x t (H d) (d.F ∪ I))
        * (1 + ∑ I ∈ J K d, condP β x t (H d) I) ^ j) by
    induction j with
    | zero => exact hNa.congr fun d β x t => by simp
    | succ j ih =>
      exact (ih.add alg ((ih.mulZ alg hqa).mono fun d => by omega)).congr
        fun d β x t => by ring)
  have herr := (heN.smul 2).add alg
    (((hpow (K + 1)).smul 2).add alg
      ((((hpow1 K).mulZ alg heq).mono fun d => le_rfl).smul ((K : ℝ) ^ 2)))
  -- the error of one step is bounded by this majorant
  have hδ := herr.dom (g := fun d β x t => condP β x t d.G d.F
      - (probI β x t d.F + ∑ I ∈ J K d, (-1 : ℝ) ^ I.card * condP β x t (H d) (d.F ∪ I))
        * ∑ i ∈ Finset.range (K + 1),
            (∑ I ∈ J K d, (-1 : ℝ) ^ (I.card + 1) * condP β x t (H d) I) ^ i)
    (fun d β x t hy => by
      obtain ⟨hp, hx, hs⟩ := hy
      have := hp
      have hdc := d.card
      have h := one fac bon β d.V x hx t ℓ M0 K d.G d.F hs d.ne (by omega)
      have e1 : ∑ S ∈ Γ d, condP β x t (H d) {S}
          = ∑ I ∈ (Γ d).powersetCard 1, condP β x t (H d) I := by
        rw [Finset.powersetCard_one, Finset.sum_map]
        rfl
      dsimp only at h
      refine h.trans (le_of_eq ?_)
      change 2 * (∑ I ∈ (Γ d).powersetCard (K + 1), condP β x t (H d) (d.F ∪ I))
          + (probI β x t d.F + ∑ I ∈ J K d, condP β x t (H d) (d.F ∪ I))
            * (2 * (∑ S ∈ Γ d, condP β x t (H d) {S}) ^ (K + 1)
              + (K : ℝ) ^ 2 * (1 + ∑ I ∈ J K d, condP β x t (H d) I) ^ K
                * ∑ I ∈ (Γ d).powersetCard (K + 1), condP β x t (H d) I) = _
      rw [e1]
      ring)
  have htot := (hS K).add alg ((hδ.weak).mono fun d => by omega)
  obtain ⟨M1, C1, h1⟩ := htot
  refine ⟨max M1 M0, C1, fun V _ _ G F hne hdis hcard => ?_⟩
  obtain ⟨E, hQ, hC, -, happ⟩ := h1 ⟨V, G, F, hne, hdis, hcard⟩
  refine ⟨E, ⟨fun τ hτ => QF_mono (le_max_left _ _) (hQ τ hτ), hC⟩, fun β _ x t hx hs => ?_⟩
  have h2 := happ β x t ⟨inferInstance, hx, small_mono (le_max_right _ _) hs⟩
  simpa using h2

end ArwHighDim
