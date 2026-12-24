/-
The change of source by ordinary walks. A source with values `0` and `1` on `1, ..., n` is
the source of the walks; `R` is the shift of the stacks by their departure counts and `W` their
exit counts. The walkers are conserved, so the two exit counts add up to at most `n`, and each is
near its mean by Hoeffding's inequality.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Letters of all kinds: `count` with an arbitrary integer weight. -/
private lemma P1_SourceChange_count (s : ℤ → Bool) (S : Set Bool) (g : Bool → ℤ) (ℓ : ℤ)
    [∀ a, Decidable (a ∈ S)] (hg : ∀ a, g a = if a ∈ S then 1 else 0) :
    count s S ℓ = ∑ k ∈ Finset.Ioc 0 ℓ, g (s k) - ∑ k ∈ Finset.Ioc ℓ 0, g (s k) := by
  unfold count
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by rw [hg]; congr 1

private lemma P1_SourceChange_total (ℓ : ℤ) :
    ∑ _k ∈ Finset.Ioc (0 : ℤ) ℓ, (1 : ℤ) - ∑ _k ∈ Finset.Ioc ℓ 0, (1 : ℤ) = ℓ := by
  simp only [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one, sub_zero, zero_sub]
  omega

/-- A jump from `i` lands on an interior site, or leaves to the left or to the right. -/
private lemma P1_SourceChange_site (n : ℕ) (i : Fin n) (s : ℤ → Bool) (ℓ : ℤ) :
    (∑ j : Fin n, count s {a | (lineZ n).head i a = some j} ℓ)
      + (if i.1 = 0 then count s {false} ℓ else 0)
      + (if i.1 + 1 = n then count s {true} ℓ else 0) = ℓ := by
  classical
  set g : Fin n → Bool → ℤ := fun j a => if (lineZ n).head i a = some j then 1 else 0 with hg
  set gl : Bool → ℤ := fun a => if i.1 = 0 ∧ a = false then 1 else 0 with hgl
  set gr : Bool → ℤ := fun a => if i.1 + 1 = n ∧ a = true then 1 else 0 with hgr
  have hsum : ∀ a, (∑ j, g j a) + gl a + gr a = 1 := by
    intro a
    have hhead : (∑ j, g j a) = if ((lineZ n).head i a).isSome then 1 else 0 := by
      simp only [hg]
      cases h : (lineZ n).head i a with
      | none => simp
      | some j0 => simp [Finset.sum_ite_eq]
    rw [hhead]
    have hi := i.2
    cases a
    · have hr : gr false = 0 := by simp [hgr]
      rw [hr, add_zero]
      by_cases h0 : i.1 = 0
      · have h1 : (lineZ n).head i false = none := by simp [lineZ, h0]
        simp [h1, hgl, h0]
      · have h1 : ((lineZ n).head i false).isSome := by simp [lineZ, h0]
        simp [h1, hgl, h0]
    · have hl : gl true = 0 := by simp [hgl]
      rw [hl, add_zero]
      by_cases h0 : i.1 + 1 = n
      · have h1 : (lineZ n).head i true = none := by
          simp [lineZ, show ¬ i.1 + 1 < n by omega]
        simp [h1, hgr, h0]
      · have h1 : ((lineZ n).head i true).isSome := by
          simp [lineZ, show i.1 + 1 < n by omega]
        simp [h1, hgr, h0]
  have h1 : ∀ j, count s {a | (lineZ n).head i a = some j} ℓ
      = ∑ k ∈ Finset.Ioc 0 ℓ, g j (s k) - ∑ k ∈ Finset.Ioc ℓ 0, g j (s k) := fun j =>
    P1_SourceChange_count s _ (g j) ℓ fun a => by simp only [hg, Set.mem_ofPred_eq]
  have h2 : (if i.1 = 0 then count s {false} ℓ else 0)
      = ∑ k ∈ Finset.Ioc 0 ℓ, gl (s k) - ∑ k ∈ Finset.Ioc ℓ 0, gl (s k) := by
    by_cases h0 : i.1 = 0
    · rw [ite_eq_left h0]
      exact P1_SourceChange_count s _ gl ℓ fun a => by simp [hgl, h0]
    · rw [ite_eq_right h0]; simp [hgl, h0]
  have h3 : (if i.1 + 1 = n then count s {true} ℓ else 0)
      = ∑ k ∈ Finset.Ioc 0 ℓ, gr (s k) - ∑ k ∈ Finset.Ioc ℓ 0, gr (s k) := by
    by_cases h0 : i.1 + 1 = n
    · rw [ite_eq_left h0]
      exact P1_SourceChange_count s _ gr ℓ fun a => by simp [hgr, h0]
    · rw [ite_eq_right h0]; simp [hgr, h0]
  have hall : ∀ A : Finset ℤ, (∑ j, ∑ k ∈ A, g j (s k)) + (∑ k ∈ A, gl (s k))
      + (∑ k ∈ A, gr (s k)) = ∑ _k ∈ A, (1 : ℤ) := by
    intro A
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hsum (s k)
  have hP := hall (Finset.Ioc 0 ℓ)
  have hM := hall (Finset.Ioc ℓ 0)
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, h2, h3]
  have htot := P1_SourceChange_total ℓ
  linarith

private lemma P1_SourceChange_Icc (n : ℕ) (f : ℤ → ℤ) :
    ∑ i : Fin n, f (1 + (i.1 : ℤ)) = ∑ x ∈ Finset.Icc (1 : ℤ) n, f x := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => f (1 + (k : ℤ)))]
  refine Finset.sum_nbij' (fun k : ℕ => 1 + (k : ℤ)) (fun x : ℤ => (x - 1).toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
    omega
  · intro x hx
    simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢
    omega
  · intro k _
    omega
  · intro x hx
    rw [Finset.mem_Icc] at hx
    omega
  · intro k _
    rfl

/-- The walkers are conserved: the two exit counts add up to the total source, or both are zero
if there is no least solution. -/
private lemma P1_SourceChange_exits (𝓜 : Set Model) (hL : LeastOnLine 𝓜) {lam : Model} (hlam : lam ∈ 𝓜) {n : ℕ}
    (hn : 1 ≤ n) (v : ℤ → ℤ) (hv : ∀ x, 0 ≤ v x) (ω : LineEnv) :
    (exitsW n v ω).1 + (exitsW n v ω).2 ≤ ∑ x ∈ Finset.Icc (1 : ℤ) n, v x := by
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨n - 1, by omega⟩ with hi1
  have h0 : (exitsW n v ω).1 = count ((restr 0 n ω).1 i0) {false} (walkQ n v ω i0) := by
    have e1 : walkAt n v ω 1 = walkQ n v ω i0 := by
      unfold walkAt
      rw [dite_eq_left ⟨le_rfl, by exact_mod_cast hn⟩]
      congr 1
    have e2 : (restr 0 n ω).1 i0 = ω.1 1 := by
      funext k; simp [restr, hi0]
    unfold exitsW
    rw [e1, e2]
  have h1 : (exitsW n v ω).2 = count ((restr 0 n ω).1 i1) {true} (walkQ n v ω i1) := by
    have e1 : walkAt n v ω n = walkQ n v ω i1 := by
      unfold walkAt
      rw [dite_eq_left ⟨by exact_mod_cast hn, le_rfl⟩]
      congr 1
      exact Fin.ext (by simp only [hi1]; omega)
    have e2 : (restr 0 n ω).1 i1 = ω.1 n := by
      funext k
      have : (0 : ℤ) + 1 + ((n - 1 : ℕ) : ℤ) = n := by omega
      simp only [restr, hi1, this]
    unfold exitsW
    rw [e1, e2]
  by_cases hex : ∃ q, IsLeast {q | (lineZ n).Super0 (restr 0 n ω).1
      (fun i => v (1 + i.1)) q} q
  · obtain ⟨q, hq⟩ := hex
    have hQ : walkQ n v ω = q := by
      unfold walkQ Net.qsol least
      have hex' : ∃ z, IsLeast {q | (lineZ n).Super0 (restr 0 n ω).1
          (fun i => v (1 + i.1)) q} z := ⟨q, hq⟩
      rw [dite_eq_left hex']
      exact hex'.choose_spec.unique hq
    have heq := ((hL lam hlam n).2.1 (restr 0 n ω) (fun i => v (1 + i.1)) q).2.1 hq
    have hsum : ∑ i : Fin n, v (1 + (i.1 : ℤ)) + ∑ j, (lineZ n).arr (restr 0 n ω).1 q j = ∑ i, q i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => heq j
    have harr : ∑ j, (lineZ n).arr (restr 0 n ω).1 q j
        = ∑ i, ∑ j, count ((restr 0 n ω).1 i) {a | (lineZ n).head i a = some j} (q i) := by
      unfold Net.arr
      rw [Finset.sum_comm]
    have hsite := Finset.sum_congr rfl (s₁ := (Finset.univ : Finset (Fin n))) fun i _ =>
      P1_SourceChange_site n i ((restr 0 n ω).1 i) (q i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← harr] at hsite
    have hl : (∑ i : Fin n, if i.1 = 0 then count ((restr 0 n ω).1 i) {false} (q i) else 0)
        = count ((restr 0 n ω).1 i0) {false} (q i0) := by
      rw [Finset.sum_eq_single i0]
      · rw [ite_eq_left (by rw [hi0])]
      · intro b _ hb
        exact ite_eq_right fun h => hb (Fin.ext (by rw [h, hi0]))
      · exact fun h => absurd (Finset.mem_univ _) h
    have hr : (∑ i : Fin n, if i.1 + 1 = n then count ((restr 0 n ω).1 i) {true} (q i) else 0)
        = count ((restr 0 n ω).1 i1) {true} (q i1) := by
      rw [Finset.sum_eq_single i1]
      · rw [ite_eq_left (by simp only [hi1]; omega)]
      · intro b _ hb
        exact ite_eq_right fun h => hb (Fin.ext (by simp only [hi1]; omega))
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hl, hr] at hsite
    rw [h0, h1, hQ, ← P1_SourceChange_Icc n v]
    linarith
  · have hQ : walkQ n v ω = 0 := by
      unfold walkQ Net.qsol least
      rw [dite_eq_right hex]
    have hz : ∀ (s : ℤ → Bool) (S : Set Bool), count s S 0 = 0 := by
      intro s S; simp [count]
    rw [h0, h1, hQ]
    simp only [Pi.zero_apply, hz, add_zero]
    exact Finset.sum_nonneg fun x _ => hv x

theorem P1_SourceChange_holds (𝓜 : Set Model) : P1_SourceChange 𝓜 := by
  intro hL _ hP hA hC hH lam hlam n hn h hh
  set v : ℤ → ℤ := fun x => if 1 ≤ x ∧ x ≤ (n : ℤ) then h x else 0 with hvdef
  have hv : ∀ x, 0 ≤ v x := by
    intro x
    simp only [hvdef]
    split_ifs
    · exact (hh x).1
    · exact le_rfl
  have hvh : ∀ x ∈ Finset.Icc (1 : ℤ) n, v x = h x := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    simp only [hvdef, ite_eq_left hx]
  have htot : ∑ x ∈ Finset.Icc (1 : ℤ) n, v x ≤ n := by
    have h1 : ∀ x ∈ Finset.Icc (1 : ℤ) n, v x ≤ 1 := fun x hx => by
      rw [hvh x hx]; exact (hh x).2
    refine (Finset.sum_le_sum h1).trans ?_
    simp
  refine ⟨walkR n v, exitsW n v, (hP lam hlam n v).1, (hP lam hlam n v).2.2, ?_, ?_, ?_⟩
  · filter_upwards [hC lam hlam n hn] with ω hω a c
    have h1 := hω h 0 v a c a c fun i => by
      have hi := i.2
      have e : v (1 + (i.1 : ℤ)) = h (1 + (i.1 : ℤ)) :=
        hvh _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      simp only [srcAt, e, Pi.zero_apply, zero_add]
      ring
    rw [h1, sub_self, sub_self]
    simp [Prod.mk_zero_zero]
  · filter_upwards [hA lam hlam n hn] with ω hω
    have h1 := (hω v 0).2.2 hv
    have h2 := P1_SourceChange_exits 𝓜 hL hlam hn v hv ω
    exact ⟨h1.1, h1.2, h2.trans htot⟩
  · intro s hs
    have hvh' : ∀ i ∈ Finset.Icc 1 n, v (i : ℤ) = h (i : ℤ) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact hvh _ (Finset.mem_Icc.2 ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩)
    have hM : (∑ i ∈ Finset.Icc 1 n, (v (i : ℤ) : ℝ)) ≤ (n : ℝ) := by
      have h1 : ∀ i ∈ Finset.Icc 1 n, (v (i : ℤ) : ℝ) ≤ 1 := fun i hi => by
        rw [hvh' i hi]; exact_mod_cast (hh i).2
      refine (Finset.sum_le_sum h1).trans ?_
      simp
    have h1 := hH lam hlam n hn v hv n hM s hs
    have e1 : ∑ i ∈ Finset.Icc 1 n, (v (i : ℤ) : ℝ) * (1 - (i : ℝ) / (n + 1))
        = ∑ i ∈ Finset.Icc 1 n, (h (i : ℤ) : ℝ) * (1 - (i : ℝ) / (n + 1)) :=
      Finset.sum_congr rfl fun i hi => by rw [hvh' i hi]
    have e2 : ∑ i ∈ Finset.Icc 1 n, (v (i : ℤ) : ℝ) * ((i : ℝ) / (n + 1))
        = ∑ i ∈ Finset.Icc 1 n, (h (i : ℤ) : ℝ) * ((i : ℝ) / (n + 1)) :=
      Finset.sum_congr rfl fun i hi => by rw [hvh' i hi]
    rw [e1, e2] at h1
    exact h1

end ArwHyper

#print axioms ArwHyper.P1_SourceChange_holds
