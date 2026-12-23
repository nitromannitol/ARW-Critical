import Sphere.Simulation

/-! The legal schedule and the exact final count formula. -/

set_option autoImplicit false
noncomputable section
open Finset
namespace Sphere
open Kind

def sensors (x : X) (i : I) := univ.image (fun a : Label => (x,A i a))
def relays (x : X) (i : I) := univ.image (fun p : Label × I => (x,B i p.1 p.2))

variable {x y : X} {i j : I} {a : Label} {k : I}

@[simp] lemma in_A : (y,A j a) ∈ sensors x i ↔ y = x ∧ j = i := by
  simp [sensors, eq_comm]

@[simp] lemma in_B : (y,B j a k) ∈ relays x i ↔ y = x ∧ j = i := by
  simp [relays, eq_comm]

@[simp] lemma not_A : (y,B j a k) ∉ sensors x i := by simp [sensors]
@[simp] lemma not_B : (y,A j a) ∉ relays x i := by simp [relays]
@[simp] lemma H_not_A : (y,H) ∉ sensors x i := by simp [sensors]
@[simp] lemma H_not_B : (y,H) ∉ relays x i := by simp [relays]

lemma relay_gain (N : ℕ) (u : Field) (x : X) (i : I) (a : Label) (j : I) :
    chips N (boost u (sensors x i)) (x,B i a j) = chips N u (x,B i a j) + 24 := by
  have he (s : I) : (x+dir s,peer i a j s) ∉ sensors x i := by
    simp [sensors]
  unfold chips graphLap
  rw [sumB, sumB]
  simp [boost, he, sum_add_distrib]
  ring

def groups (u : Field) (x : X) (i : I) := boost (boost u (sensors x i)) (relays x i)

lemma hub_gain (N : ℕ) (u : Field) (x : X) (i : I) :
    chips N (groups u x i) (x,H) = chips N u (x,H) + 216 := by
  unfold chips graphLap groups
  rw [sumH, sumH]
  simp [boost, sum_add_distrib]
  ring

def block (u : Field) (x : X) (i : I) :=
  if idx i = 7 then boost (groups u x i) {(x,H)} else groups u x i

lemma block_A (u : Field) (x y : X) (i j : I) (a : Label) :
    block u x i (y,A j a) = u (y,A j a) + if y=x ∧ j=i then 1 else 0 := by
  unfold block
  split <;> simp [groups, boost]

lemma block_B (u : Field) (x y : X) (i j : I) (a : Label) (k : I) :
    block u x i (y,B j a k) = u (y,B j a k) + if y=x ∧ j=i then 1 else 0 := by
  unfold block
  split <;> simp [groups, boost]

lemma block_H (u : Field) (x y : X) (i : I) :
    block u x i (y,H) = u (y,H) + if y=x ∧ idx i=7 then 1 else 0 := by
  unfold block
  by_cases h : idx i = 7 <;> simp [h, groups, boost]

lemma block_update (n : ℕ) (F : Counts) (x : X) (i : I) (hi : (idx i : ℤ) = F x % 8) :
    block (encode n F) x i = encode n (inc F x) := by
  funext v
  obtain ⟨y,k⟩ := v
  cases k with
  | H =>
    rw [block_H]
    by_cases e : y=x
    · subst y
      simp only [encode, turns, inc_self, true_and]
      split <;> omega
    · simp [e, encode, turns, inc]
  | A j a =>
    rw [block_A]
    by_cases e : y=x
    · subst y
      simp [encode,sent_step hi]
    · simp [encode,inc,e]
  | B j a k =>
    rw [block_B]
    by_cases e : y=x
    · subst y
      simp [encode,sent_step hi]
    · simp [encode,inc,e]

def preload (m : ℕ) (v : V) : ℤ := if v = origin then m else 0

lemma preload_legal (n m : ℕ) (hm : m ≤ n) : Legal (1728*n) (preload m) := by
  induction m with
  | zero =>
    have h : preload 0 = 0 := by funext v; simp [preload]
    rw [h]
    exact Legal.zero
  | succ m ih =>
    have e : preload (m+1) = boost (preload m) {origin} := by
      funext v
      by_cases h : v = origin <;> simp [boost, preload, h]
    rw [e]
    apply (ih (by omega)).fire
    simp [origin, chips, initial, graphLap, sumH, preload]
    omega

lemma preload_eq (n : ℕ) : preload n = encode n 0 := by
  funext v
  obtain ⟨x,_|⟨i,a⟩|⟨i,a,j⟩⟩ := v <;>
    simp [encode, preload, origin, input, turns]

lemma block_legal {n : ℕ} {F : Counts} (l : Legal (1728*n) (encode n F))
    (x : X) (h : 200 < height n F x) : Legal (1728*n) (encode n (inc F x)) := by
  obtain ⟨i,hi⟩ := index_exists (F x)
  rw [← block_update n F x i hi]
  have hd : 201 + (idx i : ℤ) ≤ detector n F x i := by
    unfold detector bit
    split <;> omega
  have ready : Legal (1728*n) (boost (encode n F) (sensors x i)) := by
    apply l.batch
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    rw [deg_A, detector_chips]
    exact hd
  have next : Legal (1728*n) (groups (encode n F) x i) := by
    apply ready.batch
    intro v hv
    obtain ⟨⟨a,j⟩,_,rfl⟩ := mem_image.mp hv
    rw [deg_B, relay_gain]
    have := (transmitter_chips n F x i a j).1
    dsimp only
    omega
  unfold block
  split
  · apply next.fire
    rw [hub_gain, hub_chips, deg_H]
    omega
  · exact next

theorem Run.encode_legal {n : ℕ} {F : Counts} (h : Run n F) :
    Legal (1728*n) (encode n F) := by
  induction h with
  | zero =>
    rw [← preload_eq]
    exact preload_legal n n le_rfl
  | send _ x h ih => exact block_legal ih x h

theorem Done.pile {n : ℕ} {F : Counts} (d : Done n F) :
    Pile (1728*n) (encode n F) := ⟨d.run.encode_legal, encoded_stable d⟩

lemma fire_inner {n : ℕ} {F : Counts} (x : X) (k : Kind) (hx : 0 < turns F x) :
    0 < encode n F (x,k) := by
  cases k with
  | H =>
    have h : 0 ≤ input n x := by unfold input; split <;> omega
    rw [encode]
    omega
  | A i a | B i a j =>
    rw [encode]
    unfold turns at hx
    have := bit_bounds (F x) i
    unfold sent
    omega

lemma fire_outer {n : ℕ} {F : Counts} (d : Done n F) (x : X) (k : Kind)
    (hx : 0 < encode n F (x,k)) : x = 0 ∨ 0 < F x := by
  by_cases h : 0 < F x
  · exact Or.inr h
  have e := le_antisymm (le_of_not_gt h) (d.run.nn x)
  left
  by_contra he
  cases k <;> simp [encode, input, e, he, turns] at hx

theorem pile_exists (N : ℕ) : ∃ u, Pile N u := by
  obtain ⟨F,d⟩ := done_exists N
  exact d.pile.smaller (by omega)

end Sphere
