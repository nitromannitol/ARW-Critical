import Sphere.Firing

/-!
# A cyclic send is a finite block of ordinary legal topplings
All neighbor sums in this file are evaluated using the ports of Sphere.Graph.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace Sphere
open Kind

lemma sumH (u : Field) (x : X) :
    traceSum u (x,H) = (∑ i, ∑ a, u (x,A i a)) + ∑ i, ∑ a, ∑ j, u (x,B i a j) := by
  change (∑ p : (I × Label) ⊕ (I × Label × I), u (nbr (x,H) p)) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type,
    nbr, shift, endpt, zero_add]

lemma sumA (u : Field) (x : X) (i : I) (a : Label) :
    traceSum u (x,A i a) =
      u (x,H) + ((∑ b, ∑ j, u (x,B i b j)) +
        ((∑ s, u (x,A i (fan i a s))) + ∑ s, u (x-dir s,B s a i))) := by
  change (∑ p : Unit ⊕ (Label × I) ⊕ Fin (idx i) ⊕ I, u (nbr (x,A i a) p)) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_unique, nbr, shift, endpt, zero_add, sub_eq_neg_add]

lemma sumB (u : Field) (x : X) (i : I) (a : Label) (j : I) :
    traceSum u (x,B i a j) =
      u (x,H) + ((∑ b, u (x,A i b)) + ((∑ b : Others a, ∑ l, u (x,B i b.val l)) +
      ∑ s, u (x+dir s, peer i a j s))) := by
  change (∑ p : Unit ⊕ Label ⊕ (Others a × I) ⊕ I, u (nbr (x,B i a j) p)) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_unique, nbr, shift, endpt, zero_add, add_comm (dir _) x]

def encode (n : ℕ) (F : Counts) : Field
  | (x,H) => input n x + turns F x
  | (x,A i _) => sent (F x) i
  | (x,B i _ _) => sent (F x) i

def detector (n : ℕ) (F : Counts) (x : X) (i : I) :=
  height n F x + F x % 8 - 9 * bit (F x) i

lemma hub_chips (n : ℕ) (F : Counts) (x : X) :
    chips (1728*n) (encode n F) (x,H) = 216 * (F x % 8) := by
  have e : initial (1728*n) (x,H) = 1728 * input n x := by
    by_cases h : x = 0 <;> simp [initial, origin, input, h]
  unfold chips graphLap
  rw [e, deg_H, sumH]
  simp only [encode, sum_const, card_univ, card_Label, card_I, nsmul_eq_mul, ← mul_sum,
    sent_total, turns]
  norm_num
  omega

lemma detector_chips (n : ℕ) (F : Counts) (x : X) (i : I) (a : Label) :
    chips (1728*n) (encode n F) (x,A i a) = detector n F x i := by
  unfold chips graphLap
  rw [sumA, deg_A]
  simp only [encode, sum_const, card_univ, card_Label, card_I, Fintype.card_fin, nsmul_eq_mul]
  simp only [initial, origin, Prod.mk.injEq, reduceCtorEq, and_false, if_false, zero_add]
  have eq : F x = 8 * (F x / 8) + (F x % 8) := by omega
  unfold detector height incoming turns
  rw [show sent (F x) i = F x/8 + bit (F x) i from rfl]
  push_cast
  linarith

private lemma peer_sum (n : ℕ) (F : Counts) (x : X) (i : I) (a : Label) (j : I) :
    incoming F x - 8 ≤ (∑ s, encode n F (x+dir s,peer i a j s)) ∧
      (∑ s, encode n F (x+dir s,peer i a j s)) ≤ incoming F x + 8 := by
  let f (s : I) := sent (F (x+dir s)) (opp s)
  let g (s : I) := encode n F (x+dir s,peer i a j s)
  have he : (∑ s, f s) = incoming F x := by
    apply Fintype.sum_equiv (⟨opp,opp,opp_opp,opp_opp⟩ : I ≃ I)
    intro s
    simp [f]
  have bd (s : I) : f s - 1 ≤ g s ∧ g s ≤ f s + 1 := by
    have := bit_bounds (F (x+dir s)) (opp s)
    have := bit_bounds (F (x+dir s)) j
    have := bit_bounds (F (x+dir s)) (opp i)
    unfold g peer f
    split <;> simp only [encode, sent] <;> omega
  have h₁ : (∑ s, (f s - 1)) ≤ ∑ s, g s := sum_le_sum fun s _ => (bd s).1
  have h₂ : (∑ s, g s) ≤ ∑ s, (f s + 1) := sum_le_sum fun s _ => (bd s).2
  simpa [sum_sub_distrib, sum_add_distrib, he, g] using And.intro h₁ h₂

lemma transmitter_chips (n : ℕ) (F : Counts) (x : X) (i : I) (a : Label) (j : I) :
    detector n F x i - 8 ≤ chips (1728*n) (encode n F) (x,B i a j) ∧
      chips (1728*n) (encode n F) (x,B i a j) ≤ detector n F x i + 8 := by
  have h := peer_sum n F x i a j
  unfold chips graphLap
  rw [sumB, deg_B]
  simp only [encode, sum_const, card_univ, card_Label, card_I, card_Others, nsmul_eq_mul]
  simp only [initial, origin, Prod.mk.injEq, reduceCtorEq, and_false, if_false, zero_add]
  have eq : F x = 8 * (F x / 8) + (F x % 8) := by omega
  unfold detector height turns
  rw [show sent (F x) i = F x/8 + bit (F x) i from rfl]
  push_cast
  simp only [encode,turns] at h
  omega

lemma encoded_stable {n : ℕ} {F : Counts} (d : Done n F) :
    ∀ v, chips (1728*n) (encode n F) v < degree v := by
  rintro ⟨x,k⟩
  have hu := d.stop x
  cases k with
  | H => rw [hub_chips, deg_H]; omega
  | A i a =>
    rw [detector_chips, deg_A]
    unfold detector bit
    split <;> omega
  | B i a j =>
    have h := (transmitter_chips n F x i a j).2
    have := bit_bounds (F x) i
    unfold detector at h
    rw [deg_B]
    omega

end Sphere
