/-
Lines 494-500: the one-sided comparison. Raising both inputs raises
the cut input, so the change of a response of the whole interval is at most the change of the
response of the first, or the last, portion with the inside input held at either end.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics

open MeasureTheory

namespace ArwHyper

namespace L2bAux

lemma cast_fst (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    ((respI lam θ ω u m a c).1 : ℝ) = (resp lam θ ω u m a c).1 := by
  unfold respI resp
  split_ifs <;> simp only [Int.floor_intCast]

lemma cast_snd (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    ((respI lam θ ω u m a c).2 : ℝ) = (resp lam θ ω u m a c).2 := by
  unfold respI resp
  split_ifs <;> simp only [Int.floor_intCast]

end L2bAux

open L2bAux in
theorem L2b_holds (𝓜 : Set Model) : L2b 𝓜 := by
  intro hS hC lam hlam
  filter_upwards [hS lam hlam, hC lam hlam] with ω hS hC θ u r m hr hrm a c a' c' ha hc
  -- the two monotonicities of the responses, in integers
  have out : ∀ (u : ℤ) (n : ℕ) (a c a' c' : ℤ), a ≤ a' → c ≤ c' →
      a - (respI lam θ ω u n a c).1 ≤ a' - (respI lam θ ω u n a' c').1 ∧
      c - (respI lam θ ω u n a c).2 ≤ c' - (respI lam θ ω u n a' c').2 := by
    intro u n a c a' c' ha hc
    have h := (hS θ u n).1 a c a' c' ha hc
    rw [← cast_fst, ← cast_fst, ← cast_snd, ← cast_snd] at h
    exact_mod_cast h
  have antiF : ∀ (u : ℤ) (n : ℕ) (a c c' : ℤ), c ≤ c' →
      (resp lam θ ω u n a c').1 ≤ (resp lam θ ω u n a c).1 :=
    fun u n a c c' h => (hS θ u n).2.1 a h
  have antiG : ∀ (u : ℤ) (n : ℕ) (a a' c : ℤ), a ≤ a' →
      (resp lam θ ω u n a' c).2 ≤ (resp lam θ ω u n a c).2 :=
    fun u n a a' c h => (hS θ u n).2.2.1 c h
  -- the cut input is nondecreasing in both inputs
  have mono : ∀ k, 0 < k → k < m →
      (cutInt lam θ ω u k m a c).1 ≤ (cutInt lam θ ω u k m a' c').1 := by
    intro k hk hkm
    obtain ⟨hl, -⟩ := hC θ u k m hk hkm a c
    obtain ⟨hl', -⟩ := hC θ u k m hk hkm a' c'
    refine hl.2 ?_
    have h' := hl'.1
    simp only [Set.mem_ofPred_eq] at h' ⊢
    set v := (cutInt lam θ ω u k m a' c').1
    have h1 := (out u k a v a' v ha le_rfl).2
    have h2 := (out (u + k) (m - k) _ c _ c' h1 hc).1
    omega
  refine ⟨mono r hr hrm, ?_, ?_⟩
  · intro v hv
    have e := (hC θ u r m hr hrm a c).2.2.2
    have e' := (hC θ u r m hr hrm a' c').2.2.2
    have hs := mono r hr hrm
    rw [e, e']
    dsimp only
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact sub_le_sub_right (antiF _ _ _ _ _ hs) _
    · exact sub_le_sub_left (antiF _ _ _ _ _ hs) _
  · intro w hw
    have hk : 0 < m - r := by omega
    have hkm : m - r < m := by omega
    have e := (hC θ u (m - r) m hk hkm a c).2.2.2
    have e' := (hC θ u (m - r) m hk hkm a' c').2.2.2
    have eH := (hC θ u (m - r) m hk hkm a c).2.1
    have eH' := (hC θ u (m - r) m hk hkm a' c').2.1
    have hs := mono (m - r) hk hkm
    have hr' : m - (m - r) = r := by omega
    rw [hr'] at e e'
    have hw' : (cutInt lam θ ω u (m - r) m a c).1 - (cutInt lam θ ω u (m - r) m a c).2
        ≤ (cutInt lam θ ω u (m - r) m a' c').1 - (cutInt lam θ ω u (m - r) m a' c').2 := by
      rw [← eH, ← eH']
      exact (out u (m - r) a _ a' _ ha hs).2
    rw [e, e']
    dsimp only
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact sub_le_sub_right (antiG _ _ _ _ _ hw') _
    · exact sub_le_sub_left (antiG _ _ _ _ _ hw') _

end ArwHyper

#print axioms ArwHyper.L2b_holds
