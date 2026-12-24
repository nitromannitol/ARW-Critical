/-
The truncated release as a tree is a polynomial in `p` and in `r` (lines 184-186), and it reads few
sites for all real parameters (line 215).
-/
import LongRange.StageBReleasePoly
import LongRange.Release.TreeReadsPiece

set_option autoImplicit false

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-! ## Closure of the polynomials of bounded degree -/

private lemma isPoly_const (c : ℝ) (d : ℕ) : IsPoly d fun _ => c :=
  ⟨Polynomial.C c, by simp, fun _ => by simp⟩

private lemma isPoly_X : IsPoly 1 fun t => t :=
  ⟨Polynomial.X, Polynomial.natDegree_X_le, fun _ => by simp⟩

private lemma isPoly_mono {d e : ℕ} {f : ℝ → ℝ} (hf : IsPoly d f) (h : d ≤ e) : IsPoly e f := by
  obtain ⟨Q, hQ, hf⟩ := hf
  exact ⟨Q, hQ.trans h, hf⟩

private lemma isPoly_add {d : ℕ} {f g : ℝ → ℝ} (hf : IsPoly d f) (hg : IsPoly d g) :
    IsPoly d fun t => f t + g t := by
  obtain ⟨Q, hQ, hf⟩ := hf
  obtain ⟨R, hR, hg⟩ := hg
  exact ⟨Q + R, (Polynomial.natDegree_add_le _ _).trans (max_le hQ hR), fun _ => by simp [hf, hg]⟩

private lemma isPoly_sub {d : ℕ} {f g : ℝ → ℝ} (hf : IsPoly d f) (hg : IsPoly d g) :
    IsPoly d fun t => f t - g t := by
  obtain ⟨Q, hQ, hf⟩ := hf
  obtain ⟨R, hR, hg⟩ := hg
  exact ⟨Q - R, (Polynomial.natDegree_sub_le _ _).trans (max_le hQ hR), fun _ => by simp [hf, hg]⟩

private lemma isPoly_mul {d e : ℕ} {f g : ℝ → ℝ} (hf : IsPoly d f) (hg : IsPoly e g) :
    IsPoly (d + e) fun t => f t * g t := by
  obtain ⟨Q, hQ, hf⟩ := hf
  obtain ⟨R, hR, hg⟩ := hg
  exact ⟨Q * R, Polynomial.natDegree_mul_le.trans (add_le_add hQ hR), fun _ => by simp [hf, hg]⟩

private lemma isPoly_sum {ι : Type} (S : Finset ι) (d : ℕ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, IsPoly d (f i)) : IsPoly d fun t => ∑ i ∈ S, f i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isPoly_const 0 d
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isPoly_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isPoly_prod {ι : Type} (S : Finset ι) (d : ι → ℕ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, IsPoly (d i) (f i)) : IsPoly (∑ i ∈ S, d i) fun t => ∏ i ∈ S, f i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isPoly_const 1 0
  | insert a S ha ih =>
    simp_rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isPoly_mul (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma polyClosure : PolyClosure :=
  ⟨fun c => isPoly_const c 0, isPoly_X, fun _ _ _ => isPoly_mono, fun _ _ _ => isPoly_add,
    fun _ _ _ => isPoly_sub, fun _ _ _ _ => isPoly_mul, fun _ => isPoly_sum, fun _ => isPoly_prod⟩

/-! ## The degrees of the tree mean -/

private lemma isPoly_bw (b : Bool) : IsPoly 1 fun t => bw t b := by
  cases b
  · exact isPoly_sub (isPoly_const 1 1) isPoly_X
  · exact isPoly_X

section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma runDegR (s p : ℝ) (H : Finset V) (X : ℕ → V) (g : ℝ → TrSt V → ℝ) (d : ℕ)
    (hg : ∀ σ, IsPoly d fun r => g r σ) (n : ℕ) : ∀ (k : ℕ) (σ : TrSt V),
    IsPoly (n + d) fun r => treeRun s p r H X (g r) n k σ := by
  induction n with
  | zero => exact fun _ σ => isPoly_mono (hg σ) (by omega)
  | succ n ih =>
    intro k σ
    by_cases hk : k ∈ σ.occ
    · have e : (fun r => treeRun s p r H X (g r) (n + 1) k σ) = fun r => ∑ b : Bool, ∑ z : Bool,
          ∑ r₁ : Bool, ∑ r₂ : Bool, bw s b * bw r z * bw p r₁ * bw p r₂ *
            treeRun s p r H X (g r) n (k + 1) (trNext H (X k) k b z r₁ r₂ σ) := by
        funext r
        rw [treeRun, ite_eq_left hk]
        rfl
      rw [e]
      refine isPoly_sum _ _ _ fun b _ => isPoly_sum _ _ _ fun z _ =>
        isPoly_sum _ _ _ fun r₁ _ => isPoly_sum _ _ _ fun r₂ _ => ?_
      exact isPoly_mono (isPoly_mul (isPoly_mul (isPoly_mul (isPoly_mul
        (isPoly_const (bw s b) 0) (isPoly_bw z)) (isPoly_const (bw p r₁) 0))
        (isPoly_const (bw p r₂) 0)) (ih _ _)) (by omega)
    · have e : (fun r => treeRun s p r H X (g r) (n + 1) k σ) =
          fun r => treeRun s p r H X (g r) n (k + 1) σ := by
        funext r
        rw [treeRun, ite_eq_right hk]
      rw [e]
      exact isPoly_mono (ih _ _) (by omega)

omit [Fintype V] in
private lemma runDegP (s r : ℝ) (H : Finset V) (X : ℕ → V) (g : TrSt V → ℝ) (n : ℕ) :
    ∀ (k : ℕ) (σ : TrSt V), IsPoly (2 * n) fun p => treeRun s p r H X g n k σ := by
  induction n with
  | zero => exact fun _ σ => isPoly_const (g σ) _
  | succ n ih =>
    intro k σ
    by_cases hk : k ∈ σ.occ
    · have e : (fun p => treeRun s p r H X g (n + 1) k σ) = fun p => ∑ b : Bool, ∑ z : Bool,
          ∑ r₁ : Bool, ∑ r₂ : Bool, bw s b * bw r z * bw p r₁ * bw p r₂ *
            treeRun s p r H X g n (k + 1) (trNext H (X k) k b z r₁ r₂ σ) := by
        funext p
        rw [treeRun, ite_eq_left hk]
        rfl
      rw [e]
      refine isPoly_sum _ _ _ fun b _ => isPoly_sum _ _ _ fun z _ =>
        isPoly_sum _ _ _ fun r₁ _ => isPoly_sum _ _ _ fun r₂ _ => ?_
      exact isPoly_mono (isPoly_mul (isPoly_mul (isPoly_mul (isPoly_mul
        (isPoly_const (bw s b) 0) (isPoly_const (bw r z) 0)) (isPoly_bw r₁))
        (isPoly_bw r₂)) (ih _ _)) (by omega)
    · have e : (fun p => treeRun s p r H X g (n + 1) k σ) =
          fun p => treeRun s p r H X g n (k + 1) σ := by
        funext p
        rw [treeRun, ite_eq_right hk]
      rw [e]
      exact isPoly_mono (ih _ _) (by omega)

/-! ## One release along given positions -/

omit [Fintype V] [DecidableEq V] in
private lemma isPoly_endProd (F C : Finset V) (σ : TrSt V) :
    IsPoly C.card fun r => endProd r F C σ := by
  have h := isPoly_prod C (fun _ => 1) (fun c r => (if σ.bit c then (1 : ℝ) else 0) - r)
    fun _ _ => isPoly_sub (isPoly_const _ 1) isPoly_X
  exact isPoly_mono (isPoly_mul (isPoly_const (∏ i ∈ F, if σ.flag i then (1 : ℝ) else 0) 0) h)
    (by simp)

omit [Fintype V] in
private lemma valDeg (s p r : ℝ) (D : ℕ) (H F C : Finset V) (X : ℕ → V) (j : V) (x : V → Bool) :
    (IsPoly (2 ^ D + C.card) fun r => treeVal s p r D H X j x (endProd r F C)) ∧
      IsPoly (2 ^ (D + 1)) fun p => treeVal s p r D H X j x (endProd r F C) := by
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have h2 : 2 ^ (D + 1) = 2 ^ D * 2 := pow_succ 2 D
  unfold treeVal
  simp only [TreeRows.trStart_eq]
  constructor
  · refine isPoly_sum _ _ _ fun b _ => isPoly_sum _ _ _ fun r₁ _ => ?_
    exact isPoly_mono (isPoly_mul (isPoly_const (bw s b * bw p r₁) 0)
      (runDegR s p H X (fun r => endProd r F C) C.card (isPoly_endProd F C) _ _ _)) (by omega)
  · refine isPoly_sum _ _ _ fun b _ => isPoly_sum _ _ _ fun r₁ _ => ?_
    exact isPoly_mono (isPoly_mul (isPoly_mul (isPoly_const (bw s b) 0) (isPoly_bw r₁))
      (runDegP s r H X (endProd r F C) _ _ _)) (by omega)

private lemma valReads (s p r : ℝ) (D : ℕ) (H F C : Finset V) (X : ℕ → V) (j : V)
    (x x' : V → Bool) (h : ∀ i ∈ F ∪ C ∪ (Finset.Ico 1 (2 ^ D)).image X, x i = x' i) :
    treeVal s p r D H X j x (endProd r F C) = treeVal s p r D H X j x' (endProd r F C) := by
  set T : Finset V := F ∪ C ∪ (Finset.Ico 1 (2 ^ D)).image X with hTdef
  have hg : TreeRows.Reads T (endProd r F C) := TreeRows.endProd_reads r F C T
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left)
  have hX : ∀ l ∈ Finset.Ico 1 (1 + (2 ^ D - 1)), X l ∈ T := by
    intro l hl
    have := Nat.one_le_two_pow (n := D)
    refine Finset.mem_union_right _ (Finset.mem_image_of_mem X ?_)
    rw [Finset.mem_Ico] at hl ⊢
    omega
  unfold treeVal
  rw [TreeRows.trStart_eq, TreeRows.trStart_eq]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r₁ _ => ?_
  rw [TreeRows.treeRun_agree s p r H X T _ hg _ _ _ _ hX
    (TreeRows.startAt_agree T j x x' b r₁ fun i hi _ => h i hi)]

end

theorem PolyTreePiece_holds : PolyTreePiece :=
  ⟨polyClosure, fun _ _ _ s p H X g d hg n => runDegR s p H X g d hg n,
    fun _ _ _ s r H X g n => runDegP s r H X g n,
    fun _ _ _ s p r D H F C X j x => valDeg s p r D H F C X j x,
    fun _ _ _ s p r D H F C X j x x' h => valReads s p r D H F C X j x x' h⟩

end Release
end StageB
end ArwLongrange
