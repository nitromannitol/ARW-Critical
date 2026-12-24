import LongRange.StageBReleaseBasic

/-!
**The truncated release as a tree reads few sites** (line 215): its value on an end product is at
most `1` in absolute value and depends on the start configuration only through the flags, the
centred bits other than that of the released site, and the sites which the addresses visit.
-/

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release
namespace TreeRows

variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- The state after the first bit of the released site. -/
def startAt (j : V) (x : V → Bool) (b r₁ : Bool) : TrSt V :=
  ⟨Function.update x j b, Function.update x j true, if !b && r₁ then {1} else ∅⟩

/-- Two states agree on the sites of `T` and have the same occupied addresses. -/
def AgreeOn (T : Finset V) (σ τ : TrSt V) : Prop :=
  (∀ u ∈ T, σ.bit u = τ.bit u) ∧ (∀ u ∈ T, σ.flag u = τ.flag u) ∧ σ.occ = τ.occ

/-- `g` reads the bits and flags of the sites of `T` only. -/
def Reads (T : Finset V) (g : TrSt V → ℝ) : Prop :=
  ∀ σ τ : TrSt V, (∀ u ∈ T, σ.bit u = τ.bit u) → (∀ u ∈ T, σ.flag u = τ.flag u) → g σ = g τ

lemma sum_bw (t : ℝ) : ∑ b : Bool, bw t b = 1 := by simp [bw]

lemma bw_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : 0 ≤ bw t b := by
  cases b <;> simp [bw, ht.1, ht.2]

/-- An average over one coin keeps a bound. -/
lemma mix_abs {t M : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) (hf : ∀ b, |f b| ≤ M) :
    |∑ b : Bool, bw t b * f b| ≤ M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∑ b : Bool, bw t b * M = M := by rw [← Finset.sum_mul, sum_bw, one_mul]
  refine le_trans (Finset.sum_le_sum fun b _ => ?_) h.le
  rw [abs_mul, abs_of_nonneg (bw_nonneg ht b)]
  exact mul_le_mul_of_nonneg_left (hf b) (bw_nonneg ht b)

lemma trStart_eq (s p : ℝ) (j : V) (x : V → Bool) (f : TrSt V → ℝ) :
    trStart s p j x f = ∑ b : Bool, ∑ r₁ : Bool, bw s b * bw p r₁ * f (startAt j x b r₁) :=
  rfl

lemma trStart_abs {s p M : ℝ} (j : V) (x : V → Bool) (f : TrSt V → ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hf : ∀ τ, |f τ| ≤ M) :
    |trStart s p j x f| ≤ M := by
  have e : trStart s p j x f =
      ∑ b : Bool, bw s b * ∑ r₁ : Bool, bw p r₁ * f (startAt j x b r₁) := by
    simp only [trStart_eq, Finset.mul_sum, mul_assoc]
  rw [e]
  exact mix_abs hs _ fun b => mix_abs hp _ fun r₁ => hf _

lemma endProd_abs {r : ℝ} (F C : Finset V) (σ : TrSt V) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |endProd r F C σ| ≤ 1 := by
  unfold endProd
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
  refine (mul_le_mul (b := 1) (d := 1) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun c _ => ?_)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · split_ifs <;> simp
  · have h0 := hr.1
    have h1 := hr.2
    rw [abs_le]
    split_ifs <;> constructor <;> linarith

lemma treeRun_abs {s p r : ℝ} (H : Finset V) (X : ℕ → V) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (g : TrSt V → ℝ)
    (hg : ∀ τ, |g τ| ≤ 1) (n : ℕ) : ∀ (k : ℕ) (σ : TrSt V), |treeRun s p r H X g n k σ| ≤ 1 := by
  induction n with
  | zero => exact fun _ σ => hg σ
  | succ n ih =>
    intro k σ
    rw [treeRun]
    split_ifs
    · have e : ∀ f : TrSt V → ℝ, trStep s p r H (X k) k f σ =
          ∑ b : Bool, bw s b * ∑ z : Bool, bw r z * ∑ r₁ : Bool, bw p r₁ *
            ∑ r₂ : Bool, bw p r₂ * f (trNext H (X k) k b z r₁ r₂ σ) := fun f => by
        simp only [trStep, Finset.mul_sum, mul_assoc]
      rw [e]
      exact mix_abs hs _ fun b => mix_abs hr _ fun z => mix_abs hp _ fun r₁ =>
        mix_abs hp _ fun r₂ => ih _ _
    · exact ih _ _

lemma agreeOn_next {T H : Finset V} {y : V} (hy : y ∈ T) (k : ℕ) (b z r₁ r₂ : Bool)
    {σ σ' : TrSt V} (h : AgreeOn T σ σ') :
    AgreeOn T (trNext H y k b z r₁ r₂ σ) (trNext H y k b z r₁ r₂ σ') := by
  obtain ⟨hb, hf, ho⟩ := h
  have he : trEmit H y b z σ = trEmit H y b z σ' := by
    unfold trEmit
    rw [hb y hy, hf y hy]
  refine ⟨fun u hu => ?_, fun u hu => ?_, ?_⟩
  · simp only [trNext]
    split_ifs
    · exact hb u hu
    · simp only [Function.update_apply, hb u hu]
  · simp only [trNext, Function.update_apply, hf u hu]
  · simp only [trNext, ho, he]

/-- The run reads the visited sites and what `g` reads. -/
lemma treeRun_agree (s p r : ℝ) (H : Finset V) (X : ℕ → V) (T : Finset V) (g : TrSt V → ℝ)
    (hg : Reads T g) (n : ℕ) : ∀ (k : ℕ) (σ σ' : TrSt V),
    (∀ l ∈ Finset.Ico k (k + n), X l ∈ T) → AgreeOn T σ σ' →
      treeRun s p r H X g n k σ = treeRun s p r H X g n k σ' := by
  induction n with
  | zero => exact fun _ σ σ' _ h => hg σ σ' h.1 h.2.1
  | succ n ih =>
    intro k σ σ' hX h
    have hk : X k ∈ T := hX k (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    have hX' : ∀ l ∈ Finset.Ico (k + 1) (k + 1 + n), X l ∈ T := fun l hl =>
      hX l (by rw [Finset.mem_Ico] at hl ⊢; omega)
    rw [treeRun, treeRun, h.2.2]
    split_ifs
    · unfold trStep
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ =>
        Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      rw [ih (k + 1) _ _ hX' (agreeOn_next hk k b z r₁ r₂ h)]
    · exact ih (k + 1) σ σ' hX' h

lemma endProd_reads (r : ℝ) (F C T : Finset V) (hF : F ⊆ T) (hC : C ⊆ T) :
    Reads T (endProd r F C) := by
  intro σ τ hb hf
  unfold endProd
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by rw [hf i (hF hi)]
  · exact Finset.prod_congr rfl fun c hc => by rw [hb c (hC hc)]

/-- The two starts agree, since the bit of `j` is overwritten. -/
lemma startAt_agree (T : Finset V) (j : V) (x x' : V → Bool) (b r₁ : Bool)
    (h : ∀ i ∈ T, i ≠ j → x i = x' i) : AgreeOn T (startAt j x b r₁) (startAt j x' b r₁) := by
  refine ⟨fun u hu => ?_, fun u hu => ?_, rfl⟩
  all_goals
    simp only [startAt, Function.update_apply]
    split_ifs with huj
    · rfl
    · exact h u hu huj

end TreeRows

open TreeRows in
theorem TreeReadsPiece_holds : TreeReadsPiece := by
  intro V _ _ s p r D H F C X j hs hp hr
  refine ⟨fun x => ?_, fun x x' h => ?_⟩
  · exact trStart_abs j x _ hs hp fun τ =>
      treeRun_abs H X hs hp hr _ (fun σ => endProd_abs F C σ hr) _ _ _
  · let T : Finset V := F ∪ C ∪ (Finset.Ico 1 (2 ^ D)).image X
    have hT : ∀ i ∈ T, i ≠ j → x i = x' i := by
      intro i hi hij
      refine h i ?_
      rcases Finset.mem_union.1 hi with hi | hi
      · rcases Finset.mem_union.1 hi with hi | hi
        · exact Or.inl hi
        · exact Or.inr (Or.inl ⟨hi, hij⟩)
      · exact Or.inr (Or.inr (Finset.mem_image.1 hi))
    have hg : Reads T (endProd r F C) := endProd_reads r F C T
      (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left)
    have hX : ∀ l ∈ Finset.Ico 1 (1 + (2 ^ D - 1)), X l ∈ T := by
      intro l hl
      have := Nat.one_le_two_pow (n := D)
      refine Finset.mem_union_right _ (Finset.mem_image_of_mem X ?_)
      rw [Finset.mem_Ico] at hl ⊢
      omega
    unfold treeVal
    rw [trStart_eq, trStart_eq]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r₁ _ => ?_
    rw [treeRun_agree s p r H X T _ hg _ _ _ _ hX (startAt_agree T j x x' b r₁ hT)]

end Release
end StageB
end ArwLongrange
