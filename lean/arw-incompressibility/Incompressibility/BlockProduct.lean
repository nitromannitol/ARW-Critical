/-
On blocks with no edge between them the wired law is the product of the wired laws of the blocks,
and the product of the wired laws is below the wired law of a set containing the blocks.
-/
import Incompressibility.Pieces
import ArwDensity.Apart
import ArwDensity.FamilyWired

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d : ℕ} {lam : ℝ}

/-- No two points of different blocks are equal or adjacent. -/
private def Far {n : ℕ} (A : Fin n → Finset (Site d)) : Prop :=
  ∀ k l, k ≠ l → ∀ x ∈ A k, ∀ y ∈ A l, x ≠ y ∧ ¬ Adj x y

private lemma adj_symm {x y : Site d} (h : Adj x y) : Adj y x := by
  unfold Adj at h ⊢
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by omega

/-- A wired expectation on the union of two sets with no edge between them, of a function of the
two restrictions, is the expectation under the product. -/
private lemma peel (hd : 1 ≤ d) (hlam : 0 < lam) (U A B : Finset (Site d)) (hA : A ⊆ U)
    (hB : B ⊆ U) (hU : ∀ x ∈ U, x ∈ A ∨ x ∈ B) (far : ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ ¬ Adj x y)
    (G : (A → Bool) → (B → Bool) → ℝ) :
    ∑ y : U → Bool, wired d lam U y * G (fun a => y ⟨a, hA a.2⟩) (fun b => y ⟨b, hB b.2⟩)
      = ∑ a, ∑ b, wired d lam A a * wired d lam B b * G a b := by
  have hAB : Disjoint A B := Finset.disjoint_left.2 fun x hx hx' => (far x hx x hx').1 rfl
  have nA : ∀ x ∈ A, ∀ y ∈ U, y ∉ A → ¬ Adj x y := fun x hx y hy hn =>
    (far x hx y ((hU y hy).resolve_left hn)).2
  have nB : ∀ x ∈ B, ∀ y ∈ U, y ∉ B → ¬ Adj x y := fun x hx y hy hn h =>
    (far y ((hU y hy).resolve_right hn) x hx).2 (adj_symm h)
  have one : ∀ a b, ∑ y : U → Bool, wired d lam U y *
        ((if (fun a : A => y ⟨a, hA a.2⟩) = a then 1 else 0) *
          (if (fun b : B => y ⟨b, hB b.2⟩) = b then 1 else 0))
      = wired d lam A a * wired d lam B b := fun a b => by
    refine (wired_apart hd hlam U A B hA hB hAB nA nB (fun x => if x = a then 1 else 0)
      fun x => if x = b then 1 else 0).trans ?_
    simp
  have expand : ∀ y : U → Bool, wired d lam U y * G (fun a => y ⟨a, hA a.2⟩)
        (fun b => y ⟨b, hB b.2⟩)
      = ∑ a, ∑ b, wired d lam U y *
        ((if (fun a : A => y ⟨a, hA a.2⟩) = a then 1 else 0) *
          (if (fun b : B => y ⟨b, hB b.2⟩) = b then 1 else 0)) * G a b := fun y => by
    simp [ite_mul, mul_ite, Finset.sum_ite_eq]
  simp only [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, one]

private lemma product_law (hd : 1 ≤ d) (hlam : 0 < lam) :
    ∀ (n : ℕ) (A : Fin n → Finset (Site d)), Far A → ∀ (U : Finset (Site d))
      (hsub : ∀ k, A k ⊆ U), (∀ x ∈ U, ∃ k, x ∈ A k) →
      ∀ G : ((k : Fin n) → (A k → Bool)) → ℝ,
        ∑ y : U → Bool, wired d lam U y * G (fun k a => y ⟨a, hsub k a.2⟩)
          = ∑ x : (k : Fin n) → (A k → Bool), (∏ k, wired d lam (A k) (x k)) * G x := by
  have fam := family_wired (d := d) (lam := lam) hd hlam
  intro n
  induction n with
  | zero =>
    intro A _ U hsub hcov G
    have hU : ∀ x ∈ U, False := fun x hx => (hcov x hx).elim fun k _ => k.elim0
    have : IsEmpty U := ⟨fun x => hU x.1 x.2⟩
    have hG : ∀ y : U → Bool, G (fun k a => y ⟨a, hsub k a.2⟩) = G fun k => k.elim0 :=
      fun y => congrArg G (funext fun k => k.elim0)
    have hG' : ∀ x : (k : Fin 0) → (A k → Bool), G x = G fun k => k.elim0 :=
      fun x => congrArg G (funext fun k => k.elim0)
    simp only [hG, hG', Finset.univ_eq_empty, Finset.prod_empty, one_mul, ← Finset.sum_mul,
      fam.sum_one]
    simp
  | succ n ih =>
    intro A far U hsub hcov G
    set B := Finset.univ.biUnion fun k : Fin n => A k.succ with hB
    have hsubB : ∀ k : Fin n, A k.succ ⊆ B := fun k x hx =>
      Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hx⟩
    have hBU : B ⊆ U := Finset.biUnion_subset.2 fun k _ => hsub _
    set H : (A 0 → Bool) → (B → Bool) → ℝ :=
      fun a b => G (Fin.cons (α := fun k => A k → Bool) a fun k v => b ⟨v, hsubB k v.2⟩) with hH
    have h1 := peel hd hlam U (A 0) B (hsub 0) hBU (fun x hx => by
        obtain ⟨k, hk⟩ := hcov x hx
        cases k using Fin.cases with
        | zero => exact Or.inl hk
        | succ k => exact Or.inr (hsubB k hk))
      (fun x hx y hy => by
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 hy
        exact far 0 k.succ (Fin.succ_ne_zero k).symm x hx y hk) H
    have h2 : ∀ a, ∑ b : B → Bool, wired d lam B b * H a b
        = ∑ x : (k : Fin n) → (A k.succ → Bool),
          (∏ k, wired d lam (A k.succ) (x k)) * G (Fin.cons (α := fun k => A k → Bool) a x) :=
      fun a => ih (fun k => A k.succ) (fun k l hkl => far _ _ fun h => hkl (Fin.succ_injective _ h))
        B hsubB (fun x hx => by
          obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 hx
          exact ⟨k, hk⟩) fun x => G (Fin.cons (α := fun k => A k → Bool) a x)
    have h3 : ∀ y : U → Bool, H (fun a => y ⟨a, hsub 0 a.2⟩) (fun b => y ⟨b, hBU b.2⟩)
        = G (fun k a => y ⟨a, hsub k a.2⟩) := fun y => by
      refine congrArg G (funext fun k => ?_)
      cases k using Fin.cases <;> rfl
    simp only [h3] at h1
    rw [h1, ← (Fin.consEquiv fun k => A k → Bool).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

private lemma domination : BlockDomination := by
  intro d lam hd hlam n A U hsub far F hF
  have fam := family_wired (d := d) (lam := lam) hd hlam
  set W := Finset.univ.biUnion A with hW
  have hAW : ∀ k, A k ⊆ W := fun k x hx => Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hx⟩
  have hWU : W ⊆ U := Finset.biUnion_subset.2 fun k _ => hsub k
  set g : (W → Bool) → ℝ := fun z => F fun k a => z ⟨a, hAW k a.2⟩ with hg
  have hmono : Monotone g := fun z z' h => hF fun k a => h _
  have law := product_law hd hlam n A far W hAW (fun x hx => by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 hx
    exact ⟨k, hk⟩) F
  rw [← law]
  refine (Finset.sum_congr rfl fun z _ => mul_comm _ _).trans_le
    ((fam.mono W U hWU g hmono).trans_eq ?_)
  unfold marginal
  simp only [Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ
    (fun (y : U → Bool) => y ∘ fun u : W => (⟨u, hWU u.2⟩ : U))
    fun y => wired d lam U y * F fun k a => y ⟨a, hsub k a.2⟩)
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_filter] at hy
  rw [mul_comm, ← hy.2]
  rfl

theorem BlockProduct_holds : BlockProduct :=
  ⟨fun _ _ hd hlam n A far G => product_law hd hlam n A far _
    (fun k x hx => Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, hx⟩)
    (fun x hx => by
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 hx
      exact ⟨k, hk⟩) G, domination⟩

end ArwIncompressibility
