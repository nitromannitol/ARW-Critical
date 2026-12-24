/-
`SecondZeroAsmPiece` (line 235 of the text). A further centred bit at an unvisited site is fresh,
so the coefficient vanishes. One visit replaces the bit by `s - r` with the probability of the
visiting address and keeps the old centred bit otherwise; the latter has mean zero.
-/
import LongRange.Release.TreeOneVisit

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The state after the first bit of the released site `w`. -/
private def startSt (w : V) (x : V → Bool) (b r₁ : Bool) : TrSt V :=
  ⟨Function.update x w b, Function.update x w true, if !b && r₁ then {1} else ∅⟩

/-- A real bit. -/
private def bv (b : Bool) : ℝ := if b then 1 else 0
/-- The mean over the two coins of the released site. -/
private def coins (s p : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  ∑ b : Bool, ∑ r₁ : Bool, bw s b * bw p r₁ * f b r₁

omit [Fintype V] in
private lemma treeVal_eq (s p r : ℝ) (D : ℕ) (H : Finset V) (X : ℕ → V) (w : V) (x : V → Bool)
    (g : TrSt V → ℝ) :
    treeVal s p r D H X w x g =
      coins s p fun b r₁ => treeRun s p r H X g (2 ^ D - 1) 1 (startSt w x b r₁) := rfl

private lemma coins_add (s p : ℝ) (f g : Bool → Bool → ℝ) :
    coins s p (fun b r₁ => f b r₁ + g b r₁) = coins s p f + coins s p g := by
  simp only [coins, mul_add, Finset.sum_add_distrib]

private lemma coins_mul (s p c : ℝ) (f : Bool → Bool → ℝ) :
    coins s p (fun b r₁ => c * f b r₁) = c * coins s p f := by
  simp only [coins, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r₁ _ => by ring

private lemma coins_abs_le {s p M : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (f : Bool → Bool → ℝ) (hf : ∀ b r₁, |f b r₁| ≤ M) : |coins s p f| ≤ M := by
  have hw : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∀ b, 0 ≤ bw t b := fun t ht b => by
    unfold bw
    split
    exacts [ht.1, sub_nonneg.2 ht.2]
  have hsum : ∑ b : Bool, ∑ r₁ : Bool, bw s b * bw p r₁ * M = M := by
    simp [bw]
    ring
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ hsum.le)
  refine Finset.sum_le_sum fun b _ => le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun r₁ _ => ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hw s hs b) (hw p hp r₁))]
  exact mul_le_mul_of_nonneg_left (hf b r₁) (mul_nonneg (hw s hs b) (hw p hp r₁))

private lemma cmean_add (ρ : V → ℝ) (g h : (V → Bool) → ℝ) :
    cmean ρ (fun x => g x + h x) = cmean ρ g + cmean ρ h := by
  simp only [cmean, add_mul, Finset.sum_add_distrib]

/-- A centred bit of an unvisited site factors out of the value. -/
private lemma val_factor (ht : TreeCalcPiece) (s p r : ℝ) (D : ℕ) (H C : Finset V) (X : ℕ → V)
    (w y v : V) (hyC : y ∈ C) (hyv : y ≠ v) (hyw : y ≠ w) (hy : ¬Visits D X y)
    (x : V → Bool) (hH : H = {v}) :
    treeVal s p r D H X w x (endProd r H C) =
        (bv (x y) - r) * treeVal s p r D H X w x (endProd r H (C.erase y)) ∧
      ∀ c, treeVal s p r D H X w (Function.update x y c) (endProd r H (C.erase y)) =
        treeVal s p r D H X w x (endProd r H (C.erase y)) := by
  obtain ⟨-, -, -, -, hfac, hagr⟩ := ht
  have hyH : y ∉ H := by simpa [hH] using hyv
  have hfree : ∀ l ∈ Finset.Ico 1 (1 + (2 ^ D - 1)), X l ≠ y := fun l hl h => by
    refine hy ⟨l, ?_, h⟩
    have := Nat.one_le_two_pow (n := D)
    simp only [Finset.mem_Ico] at hl ⊢
    omega
  have hsplit : endProd r H C = fun τ => (bv (τ.bit y) - r) * endProd r H (C.erase y) τ := by
    funext τ
    unfold endProd bv
    rw [← Finset.mul_prod_erase C _ hyC]
    ring
  constructor
  · rw [treeVal_eq, treeVal_eq, ← coins_mul]
    refine congrArg (coins s p) (funext fun b => funext fun r₁ => ?_)
    rw [hsplit, hfac V s p r H X y (fun c _ => bv c - r) _ _ _ _ hfree]
    simp [startSt, Function.update_of_ne hyw]
  · intro c
    rw [treeVal_eq, treeVal_eq]
    refine congrArg (coins s p) (funext fun b => funext fun r₁ => ?_)
    refine hagr V s p r H X y _ ?_ _ _ _ _ hfree ⟨?_, ?_, rfl⟩
    · intro τ τ' h
      unfold endProd
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [h.2.1 i fun e => hyH (e ▸ hi)]
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [h.1 i (Finset.ne_of_mem_erase hi)]
    · intro u hu
      simp only [startSt, Function.update_apply, ite_eq_right hu]
    · intro u hu
      simp only [startSt, Function.update_apply, ite_eq_right hu]

/-- The first half: an unvisited centred bit gives zero. -/
private lemma zero_case (ht : TreeCalcPiece) (hc : CubeMeanPiece) (s p r : ℝ) (D : ℕ)
    (X : ℕ → V) (v w y : V) (C : Finset V) (hyC : y ∈ C) (hyv : y ≠ v) (hyw : y ≠ w)
    (hy : ¬Visits D X y) : tval2 s p r D v X w C = 0 := by
  obtain ⟨hsingle, hcent, -⟩ := hc
  unfold tval2
  rw [hsingle]
  set f' : (V → Bool) → ℝ := fun x => treeVal s p r D {v} X w x (endProd r {v} (C.erase y))
    with hf'
  have hfac := fun x => val_factor ht s p r D {v} C X w y v hyC hyv hyw hy x rfl
  have hρ : rho {v} r y = r := by simp [rho, hyv]
  have key : (fun x => treeVal s p r D {v} X w (Function.update x v true) (endProd r {v} C) -
        treeVal s p r D {v} X w (Function.update x v false) (endProd r {v} C)) =
      fun x => ((if x y then (1 : ℝ) else 0) - rho {v} r y) *
        (f' (Function.update x v true) - f' (Function.update x v false)) := by
    funext x
    rw [(hfac _).1, (hfac _).1, Function.update_of_ne hyv, Function.update_of_ne hyv, hρ, mul_sub]
    rfl
  rw [key]
  refine hcent V (rho {v} r) _ y fun x c => ?_
  have h : ∀ t, f' (Function.update (Function.update x y c) v t) =
      f' (Function.update x v t) := fun t => by
    rw [Function.update_comm hyv]
    exact (hfac _).2 c
  rw [h, h]

/-- The second half: one visit gives a second factor `s - r`. -/
private lemma one_case (ht : TreeCalcPiece) (hc : CubeMeanPiece) {s p r : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (D : ℕ) (X : ℕ → V) (v w y : V) (hvw : v ≠ w) (hyv : y ≠ v) (hyw : y ≠ w)
    (hv : ¬Visits D X v) (hw : ¬Visits D X w) (huniq : ∃! k, k ∈ Finset.Ico 1 (2 ^ D) ∧ X k = y) :
    |tval2 s p r D v X w {w, y}| ≤ |s - r| := by
  obtain ⟨hconst, -, hmono, -, hfac, hagr⟩ := ht
  obtain ⟨hsingle, hcent, hbound⟩ := hc
  obtain ⟨k₀, ⟨hk₀, hXk⟩, hk⟩ := huniq
  have hpow := Nat.one_le_two_pow (n := D)
  have hIco : 1 + (2 ^ D - 1) = 2 ^ D := by omega
  have hfree : ∀ z, ¬Visits D X z → ∀ l ∈ Finset.Ico 1 (1 + (2 ^ D - 1)), X l ≠ z :=
    fun z hz l hl h => hz ⟨l, hIco ▸ hl, h⟩
  have hk₀' : 1 ≤ k₀ ∧ k₀ < 2 ^ D := by simpa using hk₀
  have hbefore : ∀ l ∈ Finset.Ico 1 (1 + (k₀ - 1)), l ∈ Finset.Ico 1 (2 ^ D) ∧ l ≠ k₀ :=
    fun l hl => by
      simp only [Finset.mem_Ico] at hl ⊢
      omega
  -- the probability that the visiting address is occupied
  set q : (V → Bool) → Bool → Bool → ℝ := fun x b r₁ =>
    treeRun s p r {v} X (occInd k₀) (k₀ - 1) 1 (startSt w x b r₁) with hq
  have hq01 : ∀ x b r₁, 0 ≤ q x b r₁ ∧ q x b r₁ ≤ 1 := by
    intro x b r₁
    have h01 : ∀ τ : TrSt V, 0 ≤ occInd k₀ τ ∧ occInd k₀ τ ≤ 1 := fun τ => by
      unfold occInd
      split <;> norm_num
    constructor
    · have := hmono V s p r {v} X hs hp hr (fun _ => 0) (occInd k₀) (fun τ => (h01 τ).1)
        (k₀ - 1) 1 (startSt w x b r₁)
      rwa [hconst] at this
    · have := hmono V s p r {v} X hs hp hr (occInd k₀) (fun _ => 1) (fun τ => (h01 τ).2)
        (k₀ - 1) 1 (startSt w x b r₁)
      rwa [hconst] at this
  have hqind : ∀ z, (∀ l ∈ Finset.Ico 1 (1 + (k₀ - 1)), X l ≠ z) → ∀ x c b r₁,
      q (Function.update x z c) b r₁ = q x b r₁ := by
    intro z hz x c b r₁
    refine hagr V s p r {v} X z (occInd k₀) (fun τ τ' h => by simp only [occInd, h.2.2])
      _ _ _ _ hz ⟨fun u hu => ?_, fun u hu => ?_, rfl⟩ <;>
    simp only [startSt, Function.update_apply, ite_eq_right hu]
  have hqy : ∀ x c b r₁, q (Function.update x y c) b r₁ = q x b r₁ :=
    hqind y fun l hl h => (hbefore l hl).2 (hk l ⟨(hbefore l hl).1, h⟩)
  have hqv : ∀ x c b r₁, q (Function.update x v c) b r₁ = q x b r₁ :=
    hqind v fun l hl h => hv ⟨l, (hbefore l hl).1, h⟩
  -- the value of the release
  have hval : ∀ x, treeVal s p r D {v} X w x (endProd r {v} {w, y}) =
      bv (x v) * coins s p fun b r₁ =>
        (bv b - r) * ((s - r) * q x b r₁ + (bv (x y) - r) * (1 - q x b r₁)) := by
    intro x
    rw [treeVal_eq, ← coins_mul]
    refine congrArg (coins s p) (funext fun b => funext fun r₁ => ?_)
    have hsplit : endProd r {v} {w, y} = fun τ : TrSt V =>
        bv (τ.flag v) * ((bv (τ.bit w) - r) * (bv (τ.bit y) - r)) := by
      funext τ
      unfold endProd bv
      rw [Finset.prod_singleton, Finset.prod_pair hyw.symm]
    have hfl : (startSt w x b r₁).flag v = x v := by simp [startSt, Function.update_of_ne hvw]
    have hbw : (startSt w x b r₁).bit w = b := by simp [startSt]
    have hby : (startSt w x b r₁).bit y = x y := by simp [startSt, Function.update_of_ne hyw]
    rw [hsplit, hfac V s p r {v} X v (fun _ f => bv f) _ _ _ _ (hfree v hv),
      hfac V s p r {v} X w (fun c _ => bv c - r) _ _ _ _ (hfree w hw), hfl, hbw]
    have hone := TreeOneVisit_holds V s p r {v} X y (by simpa using hyv) (2 ^ D - 1) 1 k₀ (startSt w x b r₁)
      (hIco.symm ▸ hk₀) hXk fun l hl hne h => hne (hk l ⟨hIco ▸ hl, h⟩)
    rw [hby] at hone
    unfold bv
    rw [hone]
  -- the coefficient of the flag of `v`
  set g : (V → Bool) → ℝ := fun x => coins s p fun b r₁ => (bv b - r) * ((s - r) * q x b r₁)
    with hg
  set h : (V → Bool) → ℝ := fun x => coins s p fun b r₁ => (bv b - r) * (1 - q x b r₁) with hh
  have hρ : rho {v} r y = r := by simp [rho, hyv]
  have key : (fun x => treeVal s p r D {v} X w (Function.update x v true) (endProd r {v} {w, y}) -
        treeVal s p r D {v} X w (Function.update x v false) (endProd r {v} {w, y})) =
      fun x => g x + ((if x y then (1 : ℝ) else 0) - rho {v} r y) * h x := by
    funext x
    rw [hval, hval]
    simp only [Function.update_self, Function.update_of_ne hyv, hqv]
    rw [show bv true = 1 from rfl, show bv false = 0 from rfl, one_mul, zero_mul, sub_zero, hρ]
    change _ = g x + (bv (x y) - r) * h x
    rw [hg, hh]
    simp only
    rw [← coins_mul, ← coins_add]
    exact congrArg (coins s p) (funext fun b => funext fun r₁ => by ring)
  unfold tval2
  rw [hsingle, key, cmean_add, hcent V (rho {v} r) h y fun x c => by simp only [hh, hqy],
    add_zero]
  refine hbound V (rho {v} r) g |s - r| (fun i => ?_) fun x => ?_
  · unfold rho
    split
    exacts [⟨le_rfl, zero_le_one⟩, hr]
  refine coins_abs_le hs hp _ fun b r₁ => ?_
  have h1 : |bv b - r| ≤ 1 := by
    rw [abs_le]
    unfold bv
    constructor <;> split <;> linarith [hr.1, hr.2]
  rw [abs_mul, abs_mul, abs_of_nonneg (hq01 x b r₁).1]
  calc |bv b - r| * (|s - r| * q x b r₁) ≤ 1 * (|s - r| * 1) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left (hq01 x b r₁).2 (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (hq01 x b r₁).1) zero_le_one
    _ = |s - r| := by ring

theorem SecondZeroAsmPiece_holds : SecondZeroAsmPiece := by
  intro ht hc V _ _ s p r D hs hp hr X v w C hvw hwC hvC
  constructor
  · rintro ⟨y, hyC, hyw, hy⟩
    exact zero_case ht hc s p r D X v w y C hyC (fun e => hvC (e ▸ hyC)) hyw hy
  · rintro y rfl hyw hv hw huniq
    exact one_case ht hc hs hp hr D X v w y hvw
      (fun e => hvC (by simp [e])) hyw hv hw huniq

end Release
end StageB
end ArwLongrange
