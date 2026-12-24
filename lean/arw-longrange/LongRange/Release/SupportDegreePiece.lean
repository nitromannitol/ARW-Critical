/-
The degree of the truncated release (lines 213 and 215): a coefficient `cf ρ f B` vanishes when
`B` has too many sites outside those which `f` reads.
-/
import LongRange.Release.SupportDegreeCf

set_option autoImplicit false

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma lowSum {ι : Type} (t : Finset ι) (c : ι → ℝ) (f : ι → (V → Bool) → ℝ)
    (T : Finset V) (n : ℕ) (hf : ∀ k ∈ t, Low T n (f k)) :
    Low T n (fun x => ∑ k ∈ t, c k * f k x) := by
  intro ρ B hB
  have h : cf ρ (fun x => ∑ k ∈ t, c k * f k x) B = ∑ k ∈ t, c k * cf ρ (f k) B := by
    unfold cf
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
  rw [h]
  exact Finset.sum_eq_zero fun k hk => by rw [hf k hk ρ B hB, mul_zero]

private lemma lowAdd {T : Finset V} {n : ℕ} {f g : (V → Bool) → ℝ} (c d : ℝ)
    (hf : Low T n f) (hg : Low T n g) : Low T n (fun x => c * f x + d * g x) := by
  have h := lowSum (Finset.univ : Finset Bool) (fun i => if i then c else d)
    (fun i => if i then f else g) T n (fun i _ => by cases i <;> assumption)
  simpa using h

private lemma lowMono {T T' : Finset V} {n n' : ℕ} {f : (V → Bool) → ℝ} (hT : T ⊆ T')
    (hn : n ≤ n') (hf : Low T n f) : Low T' n' f := fun ρ B hB =>
  hf ρ B (lt_of_le_of_lt hn (hB.trans_le
    (Finset.card_le_card (Finset.sdiff_subset_sdiff subset_rfl hT))))

/-- Setting one bit removes it from the sites. -/
private lemma lowSet {T : Finset V} {n : ℕ} {G : (V → Bool) → ℝ} (y : V) (b : Bool)
    (hG : Low T n G) : Low (T.erase y) n (fun a => G (Function.update a y b)) := by
  intro ρ B hB
  have h := cf_update ρ G (fun _ => 1) y b B
  simp only [one_mul] at h
  rw [h]
  by_cases hy : y ∈ B
  · simp [hy]
  have hsub : B \ T.erase y = B \ T := by
    ext i
    have : i ∈ B → i ≠ y := fun hi h => hy (h ▸ hi)
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    tauto
  rw [hsub] at hB
  rw [Finset.erase_eq_of_notMem hy, hG ρ B hB,
    hG ρ (insert y B) (hB.trans_le (Finset.card_le_card
      (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) subset_rfl))),
    mul_zero, add_zero, mul_zero]

private lemma lowReads {T : Finset V} {f : (V → Bool) → ℝ} (hf : ReadsOn T f) : Low T 0 f := by
  intro ρ B hB
  obtain ⟨y, hy⟩ := Finset.card_pos.1 hB
  rw [Finset.mem_sdiff] at hy
  have h := cf_update ρ f (fun _ => 1) y true B
  have hf' : (fun a => (1 : ℝ) * f (Function.update a y true)) = f := by
    funext a
    rw [one_mul]
    exact hf _ _ fun i hi => Function.update_of_ne (fun h => hy.2 (by rwa [h] at hi)) _ _
  rw [hf'] at h
  rw [h]
  simp [hy.1]

/-- The number of sites outside `T` grows by at most one if the bit at `y` is read and then
overwritten. -/
private lemma lowStep {T : Finset V} {n : ℕ} {G : (V → Bool) → ℝ} (h : Bool → ℝ) (y : V)
    (b : Bool) (hG : Low T n G) :
    Low T (n + 1) (fun a => h (a y) * G (Function.update a y b)) := by
  intro ρ B hB
  have hsub : ∀ C : Finset V, B.erase y ⊆ C → n < (C \ T).card := by
    intro C hC
    have h1 : (B \ T).erase y ⊆ C \ T := by
      intro i hi
      rw [Finset.mem_erase, Finset.mem_sdiff] at hi
      exact Finset.mem_sdiff.2 ⟨hC (Finset.mem_erase.2 ⟨hi.1, hi.2.1⟩), hi.2.2⟩
    have h2 := Finset.card_le_card h1
    have h3 := Finset.pred_card_le_card_erase (s := B \ T) (a := y)
    omega
  rw [cf_update, hG ρ _ (hsub _ subset_rfl),
    hG ρ _ (hsub (insert y B) ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))),
    mul_zero, add_zero, mul_zero]

private lemma lowMul {T : Finset V} {n : ℕ} {G : (V → Bool) → ℝ} (h : Bool → ℝ) (y : V)
    (hG : Low T n G) : Low (insert y T) n (fun a => h (a y) * G a) := by
  intro ρ B hB
  have hz : ∀ C : Finset V, B.erase y ⊆ C → cf ρ G C = 0 := by
    intro C hC
    refine hG ρ C (hB.trans_le (Finset.card_le_card fun i hi => ?_))
    rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hi
    exact Finset.mem_sdiff.2 ⟨hC (Finset.mem_erase.2 ⟨hi.2.1, hi.1⟩), hi.2.2⟩
  have h0 : ∀ (k : Bool → ℝ) (b : Bool),
      cf ρ (fun a => k (a y) * G (Function.update a y b)) B = 0 := by
    intro k b
    rw [cf_update, hz _ subset_rfl,
      hz (insert y B) ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _)),
      mul_zero, add_zero, mul_zero]
  have hsplit : (fun a => h (a y) * G a) = fun a =>
      (if a y then h true else 0) * G (Function.update a y true) +
        (if a y then 0 else h false) * G (Function.update a y false) := by
    funext a
    have e : ∀ c, a y = c → Function.update a y c = a := fun c hc => by
      rw [← hc, Function.update_eq_self]
    cases hy : a y <;> simp [e _ hy]
  have hadd : ∀ f g : (V → Bool) → ℝ, cf ρ (fun a => f a + g a) B = cf ρ f B + cf ρ g B := by
    intro f g
    unfold cf
    simp_rw [add_mul]
    exact Finset.sum_add_distrib
  rw [hsplit, hadd, h0 (fun t => if t then h true else 0),
    h0 (fun t => if t then 0 else h false), add_zero]

private lemma lowHeld {T : Finset V} {n : ℕ} {G : (V → Bool) → ℝ} (H : Finset V) (z : V → Bool)
    (hG : Low T n G) : Low T n (fun x => G (heldBits H x z)) := by
  induction H using Finset.induction_on generalizing G with
  | empty =>
    have h : (fun x => G (heldBits ∅ x z)) = G :=
      funext fun x => congrArg G (funext fun i => by simp [heldBits])
    rw [h]
    exact hG
  | insert y H hy ih =>
    have h : ∀ x : V → Bool,
        heldBits (insert y H) x z = heldBits H (Function.update x y (x y || z y)) z := by
      intro x
      funext i
      by_cases hi : i = y
      · subst hi
        simp [heldBits, hy]
      · simp [heldBits, hi]
    simp_rw [h]
    have h' := ih hG
    cases hz : z y
    · simpa using h'
    · simpa using lowMono (Finset.erase_subset _ _) le_rfl (lowSet y true h')

/-- Each step of `val` reads and overwrites one bit. -/
private lemma lowVal (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (w : V → Bool → ℝ)
    (g : (V → Bool) → List (V × ℕ) → ℝ) (T : Finset V) (hg : ∀ q, ReadsOn T fun a => g a q) :
    ∀ (n : ℕ) (q : List (V × ℕ)), Low T n fun a => StepOne.val P s p D w g n a q := by
  intro n
  induction n with
  | zero => exact fun q => lowReads (hg q)
  | succ n ih =>
    intro q
    cases hq : q.find? (fun e => decide (e.2 ≤ D)) with
    | none =>
      simp only [StepOne.val, hq]
      exact lowMono subset_rfl (Nat.zero_le _) (lowReads (hg q))
    | some e =>
      obtain ⟨x, m⟩ := e
      simp only [StepOne.val, hq]
      have key : ∀ (y : V) (b : Bool) (i : ℕ), Low T (n + 1) (fun a =>
          P x y * (if b then s else 1 - s) * w y b *
            (((1 + (a y).toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
            (1 - p) ^ (1 + (a y).toNat - b.toNat - i) *
            StepOne.val P s p D w g n (Function.update a y b)
              (q.eraseP (fun e => decide (e.2 ≤ D)) ++ List.replicate i (y, m + 1))) := by
        intro y b i
        have h := lowStep (fun t => P x y * (if b then s else 1 - s) * w y b *
          (((1 + t.toNat - b.toNat).choose i : ℕ) : ℝ) * p ^ i *
          (1 - p) ^ (1 + t.toNat - b.toNat - i)) y b
          (ih (q.eraseP (fun e => decide (e.2 ≤ D)) ++ List.replicate i (y, m + 1)))
        exact h
      have hs : ∀ {ι : Type} (t : Finset ι) (f : ι → (V → Bool) → ℝ),
          (∀ k ∈ t, Low T (n + 1) (f k)) → Low T (n + 1) (fun a => ∑ k ∈ t, f k a) := by
        intro ι t f hf
        simpa using lowSum t (fun _ => 1) f T (n + 1) hf
      exact hs _ _ fun y _ => hs _ _ fun b _ => hs _ _ fun i _ => key y b i

private lemma lowTrunc (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (H E C : Finset V) (j : V)
    (g : (V → Bool) → ℝ) (hg : ReadsOn C g) :
    Low (C.erase j) (2 ^ D - 1) (relTrunc P s p D H E j g) := by
  have h0 : ∀ b, Low (C.erase j) (2 ^ D - 1) (fun a => g (Function.update a j b)) := fun b =>
    lowMono subset_rfl (Nat.zero_le _) (lowSet j b (lowReads hg))
  have hv := lowSet j false (lowVal P s p D (wKill s H E) (fun b _ => g b) C (fun _ => hg)
    (2 ^ D - 1) [(j, 1)])
  have h := lowAdd 1 1 (lowAdd s ((1 - s) * (1 - p)) (h0 true) (h0 false))
    (lowAdd ((1 - s) * p) 0 hv hv)
  simp only [one_mul, zero_mul, add_zero] at h
  exact h

theorem SupportDegreePiece_holds : SupportDegreePiece :=
  ⟨fun _ _ _ _ _ => lowReads, fun _ _ _ _ => lowSum, fun _ _ _ _ _ _ _ _ => lowMono,
    fun _ _ _ _ _ _ h y => lowMul h y, fun _ _ _ _ _ _ H z => lowHeld H z,
    fun _ _ _ => lowTrunc⟩

end Release
end StageB
end ArwLongrange
