/-
Activated random walk in dimension one: conservation at all inputs of the zero source (lines
405-407), and the resulting bound on the responses at nonnegative inputs.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import ArwStacks.LeastSolves
import ArwStacks.LeastMonotone
import ArwStacks.PopCompare

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal Classical

namespace ArwHyper

/-- The signed sum of a function of the letters, over the first `l` of them. -/
private noncomputable def Lib_RespBound_sig (s : ℤ → Bool) (l : ℤ) (f : Bool → ℤ) : ℤ :=
  (∑ k ∈ Finset.Ioc 0 l, f (s k)) - ∑ k ∈ Finset.Ioc l 0, f (s k)

private lemma Lib_RespBound_count (s : ℤ → Bool) (S : Set Bool) (l : ℤ) :
    ArwStacks.count s S l = Lib_RespBound_sig s l (fun a => if a ∈ S then 1 else 0) := by
  unfold ArwStacks.count Lib_RespBound_sig
  congr 1

/-- At one site every jump goes to a neighbour or leaves through one of the two ends. -/
private lemma Lib_RespBound_local (n : ℕ) (i : Fin n) (s : ℤ → Bool) (l : ℤ) :
    l = (∑ j, ArwStacks.count s {a | (lineZ n).head i a = some j} l)
      + (if i.1 = 0 then ArwStacks.count s {false} l else 0)
      + (if i.1 + 1 = n then ArwStacks.count s {true} l else 0) := by
  have hsum : ∀ g : Fin n → Bool → ℤ,
      ∑ j, Lib_RespBound_sig s l (g j) = Lib_RespBound_sig s l (fun a => ∑ j, g j a) := by
    intro g
    unfold Lib_RespBound_sig
    rw [Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_comm
  have hadd : ∀ f g : Bool → ℤ,
      Lib_RespBound_sig s l f + Lib_RespBound_sig s l g
        = Lib_RespBound_sig s l (fun a => f a + g a) := by
    intro f g
    unfold Lib_RespBound_sig
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hif : ∀ (c : Prop) [Decidable c] (f : Bool → ℤ),
      (if c then Lib_RespBound_sig s l f else 0)
        = Lib_RespBound_sig s l (fun a => if c then f a else 0) := by
    intro c _ f
    split_ifs <;> simp [Lib_RespBound_sig]
  have hone : Lib_RespBound_sig s l (fun _ => 1) = l := by
    simp [Lib_RespBound_sig]
  simp only [Lib_RespBound_count, hsum, hif, hadd]
  refine hone.symm.trans (congrArg _ (funext fun a => ?_))
  cases a
  · by_cases h : i.1 = 0
    · have h' : ∀ j : Fin n, (lineZ n).head i false ≠ some j := fun j => by simp [lineZ, h]
      simp [h', h]
    · have h' : (lineZ n).head i false
          = some ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by simp [lineZ, h]
      simp [h', h]
  · by_cases h : i.1 + 1 < n
    · have h' : (lineZ n).head i true = some ⟨i.1 + 1, h⟩ := by simp [lineZ, h]
      simp [h', show i.1 + 1 ≠ n by omega]
    · have h' : ∀ j : Fin n, (lineZ n).head i true ≠ some j := fun j => by simp [lineZ, h]
      simp [h', show i.1 + 1 = n by have := i.2; omega]

/-- The least supersolution of a system on an interval, from `SolEnv`. -/
private lemma Lib_RespBound_least (ω : LineEnv) (hω : SolEnv ω) (u : ℤ) (n : ℕ) (t : Fin n → ℤ) :
    IsLeast {z | (lineZ n).Super (restr u n ω) t z} ((lineZ n).zsol (restr u n ω) t) := by
  have hex : ∃ z, IsLeast {z | (lineZ n).Super (restr u n ω) t z} z := hω u n t
  unfold Net.zsol least
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- The two outputs on a nonempty interval, as counts of the least solution. -/
private lemma Lib_RespBound_out (ω : LineEnv) (u : ℤ) (n : ℕ) (hn : 0 < n) (a c : ℤ) :
    outS 0 ω u n a c
      = (ArwStacks.count ((restr u n ω).1 ⟨0, hn⟩) {false} (ysolS 0 ω u n a c ⟨0, hn⟩),
        ArwStacks.count ((restr u n ω).1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) {true}
          (ysolS 0 ω u n a c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) := by
  have hs0 : (restr u n ω).1 ⟨0, hn⟩ = ω.1 (u + 1) := by
    funext k
    change ω.1 (u + 1 + ((0 : ℕ) : ℤ)) k = _
    rw [Nat.cast_zero, add_zero]
  have hs1 : (restr u n ω).1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = ω.1 (u + n) := by
    funext k
    change ω.1 (u + 1 + ((n - 1 : ℕ) : ℤ)) k = _
    rw [show u + 1 + ((n - 1 : ℕ) : ℤ) = u + n by omega]
  unfold outS
  rw [dite_eq_left hn, hs0, hs1]

/-- Conservation (lines 406-407): the two responses add up to the number of sleepers left. -/
theorem Lib_RespBound_cons (ω : LineEnv) (hω : SolEnv ω) (u : ℤ) (n : ℕ) (a c : ℤ) :
    ∃ N : ℕ, N ≤ n ∧ (a - (outS 0 ω u n a c).1) + (c - (outS 0 ω u n a c).2) = N := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, le_rfl, ?_⟩
    have h : outS 0 ω u 0 a c = (c, a) := by simp [outS]
    rw [h]
    simp only [Nat.cast_zero]
    ring
  set σ := restr u n ω with hσ
  set t := srcAt 0 u n a c with ht
  set z := (lineZ n).zsol σ t with hzdef
  have hz : IsLeast {z | (lineZ n).Super σ t z} z := Lib_RespBound_least ω hω u n t
  set y : Fin n → ℤ := dep σ.2 z with hy
  have hysol : ysolS 0 ω u n a c = y := rfl
  set l0 : Fin n := ⟨0, hn⟩ with hl0
  set l1 : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ with hl1
  set o1 : ℤ := ArwStacks.count (σ.1 l0) {false} (y l0) with ho1
  set o2 : ℤ := ArwStacks.count (σ.1 l1) {true} (y l1) with ho2
  have hout : outS 0 ω u n a c = (o1, o2) := by
    rw [Lib_RespBound_out ω u n hn a c, hysol]
  have hsolves : LeastSolves (lineZ n) := LeastSolves_holds (lineZ n)
  have heq : ∀ j, t j + (lineZ n).arr σ.1 y j = z j := (hsolves σ t z).1 hz
  have h0 : ∀ i : Fin n, i.1 = 0 ↔ i = l0 := fun i => by rw [Fin.ext_iff]
  have h1 : ∀ i : Fin n, i.1 + 1 = n ↔ i = l1 := fun i => by
    rw [Fin.ext_iff]
    change i.1 + 1 = n ↔ i.1 = n - 1
    omega
  have htsum : ∑ j, t j = a + c := by
    have h : ∀ j, t j = (if j = l0 then a else 0) + (if j = l1 then c else 0) := by
      intro j
      rw [ht]
      simp only [srcAt, Pi.zero_apply, zero_add, h0, h1]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum : ∑ i, y i = (∑ j, z j) - (a + c) + o1 + o2 := by
    refine (Finset.sum_congr rfl fun i _ => Lib_RespBound_local n i (σ.1 i) (y i)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    congr 1
    · have harr : ∑ j, (lineZ n).arr σ.1 y j = (∑ j, z j) - (a + c) := by
        rw [← htsum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := heq j
        omega
      exact Finset.sum_comm.trans harr
    · simp only [h0, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    · simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
  set N : ℕ := (Finset.univ.filter fun i => σ.2 i (z i) = true).card with hN
  have hbit : ∑ i, y i = (∑ j, z j) - (N : ℤ) := by
    have h : ∑ i, bit σ.2 z i = (N : ℤ) := by
      unfold bit
      rw [Finset.sum_boole]
    rw [← h, ← Finset.sum_sub_distrib]
    rfl
  refine ⟨N, (Finset.card_le_univ _).trans_eq (Fintype.card_fin n), ?_⟩
  rw [hout]
  change (a - o1) + (c - o2) = (N : ℤ)
  omega

/-- At nonnegative inputs no output is below the one at zero inputs. -/
theorem Lib_RespBound_outs (hZ : ZeroSol) (ω : LineEnv) (hω : SolEnv ω) (u : ℤ) (n : ℕ)
    (a c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    -(n : ℤ) ≤ (outS 0 ω u n a c).1 ∧ -(n : ℤ) ≤ (outS 0 ω u n a c).2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : outS 0 ω u 0 a c = (c, a) := by simp [outS]
    rw [h]
    simpa using ⟨hc, ha⟩
  have hle : srcAt 0 u n 0 0 ≤ srcAt 0 u n a c := by
    intro i
    simp only [srcAt, Pi.zero_apply, zero_add, ite_self]
    split_ifs <;> omega
  have hmono : LeastMonotone (lineZ n) := LeastMonotone_holds (lineZ n)
  have hdep := ((hmono (restr u n ω) _ _ _ _ hle).1 (Lib_RespBound_least ω hω u n _)
    (Lib_RespBound_least ω hω u n _)).2
  have hy : ysolS 0 ω u n 0 0 ≤ ysolS 0 ω u n a c := hdep
  obtain ⟨hF, hG, hFG, -⟩ := hZ ω hω u n
  have hz1 : -(n : ℤ) ≤ (outS 0 ω u n 0 0).1 ∧ -(n : ℤ) ≤ (outS 0 ω u n 0 0).2 := by
    unfold respS at hF hG hFG
    simp only [zero_sub] at hF hG hFG
    have e1 : (outS 0 ω u n 0 0).1 ≤ 0 := by
      have : (0 : ℤ) ≤ -(outS 0 ω u n 0 0).1 := by exact_mod_cast hF
      omega
    have e2 : (outS 0 ω u n 0 0).2 ≤ 0 := by
      have : (0 : ℤ) ≤ -(outS 0 ω u n 0 0).2 := by exact_mod_cast hG
      omega
    have e3 : -(outS 0 ω u n 0 0).1 + -(outS 0 ω u n 0 0).2 ≤ (n : ℤ) := by exact_mod_cast hFG
    omega
  rw [Lib_RespBound_out ω u n hn 0 0] at hz1
  rw [Lib_RespBound_out ω u n hn a c]
  exact ⟨hz1.1.trans (ArwStacks.Least.count_mono _ _ (hy _)),
    hz1.2.trans (ArwStacks.Least.count_mono _ _ (hy _))⟩

/-- At nonnegative inputs both responses are bounded by the inputs and the length. -/
theorem Lib_RespBound_abs (hZ : ZeroSol) (ω : LineEnv) (hω : SolEnv ω) (u : ℤ) (n : ℕ)
    (a c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |(respS 0 ω u n a c).1| ≤ (a : ℝ) + c + n ∧ |(respS 0 ω u n a c).2| ≤ (a : ℝ) + c + n := by
  obtain ⟨N, -, hN⟩ := Lib_RespBound_cons ω hω u n a c
  obtain ⟨h1, h2⟩ := Lib_RespBound_outs hZ ω hω u n a c ha hc
  unfold respS
  have e1 : |a - (outS 0 ω u n a c).1| ≤ a + c + (n : ℤ) := abs_le.2 ⟨by omega, by omega⟩
  have e2 : |c - (outS 0 ω u n a c).2| ≤ a + c + (n : ℤ) := abs_le.2 ⟨by omega, by omega⟩
  dsimp only
  exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩

end ArwHyper
