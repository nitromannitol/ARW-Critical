/-
The change of input in the response under a walk translation (lines 355-362 of the text), from
`OrdinaryTranslate` of the shared library.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.FirstBound.WalkTranslation
import ArwStacks.OrdinaryTranslate
import ArwStacks.CountCocycle

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

theorem P1_WalkChange_holds (𝓜 : Set Model) : P1_WalkChange 𝓜 := by
  intro _ _ _ lam _ n hn
  have hae : ∀ᵐ η ∂Lib_Walk_law lam n,
      (∀ t : Fin n → ℤ, ∃ q, IsLeast {q | (lineZ n).Super0 η.1 t q} q) ∧
      ∀ s t : Fin n → ℤ, ∃ z, IsLeast {z | (lineZ n).Super ((lineZ n).R s η) t z} z := by
    have h1 := Lib_Walk_ae_exists lam n
    have h2 : ∀ᵐ η ∂Lib_Walk_law lam n, ∀ s t : Fin n → ℤ,
        ∃ z, IsLeast {z | (lineZ n).Super ((lineZ n).R s η) t z} z := by
      refine ae_all_iff.2 fun s => ?_
      have hS := Lib_Walk_preserve lam n s
      refine ae_of_ae_map (p := fun η' => ∀ t : Fin n → ℤ,
        ∃ z, IsLeast {z | (lineZ n).Super η' t z} z) hS.measurable.aemeasurable ?_
      rw [hS.map_eq]
      exact h1.mono fun η h t => (h t).1
    filter_upwards [h1, h2] with η h1 h2
    exact ⟨fun t => (h1 t).2, h2⟩
  filter_upwards [Lib_Walk_ae_tree lam n hae] with ω h h1 h' v a c a' c' hsrc
  set η := restr 0 n ω with hη
  set s := Lib_Walk_src n v with hs
  set t := srcAt h' 0 n a' c' with ht
  obtain ⟨q, hq⟩ := h.1 s
  obtain ⟨z, hz⟩ := h.2 s t
  have hT := (OrdinaryTranslate_holds (net := lineZ n) η s t q z hq hz).2
  have hts : t + s = srcAt h1 0 n a c := by
    funext i
    rw [Pi.add_apply, hsrc i, add_comm]
    rfl
  have hqs : (lineZ n).qsol η.1 s = q := Ord.qsol_eq _ hq
  have hQ : walkQ n v ω = q := hqs
  have hR : restr 0 n (walkR n v ω) = (lineZ n).R s η := Lib_Walk_restr n v ω
  have hy : ysolS h1 ω 0 n a c = q + ysolS h' (walkR n v ω) 0 n a' c' := by
    unfold ysolS
    rw [← hη, ← hts, hR]
    exact hT
  have hpos : 0 < n := hn
  have hfirst : walkAt n v ω 1 = q ⟨0, hpos⟩ := by
    have e : (1 : ℤ) = 0 + 1 + ((⟨0, hpos⟩ : Fin n).1 : ℤ) := by simp
    rw [e, Lib_Walk_walkAt, hQ]
  have hlast : walkAt n v ω n = q ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
    have e : (n : ℤ) = 0 + 1 + ((⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin n).1 : ℤ) := by
      simp only []
      omega
    conv_lhs => arg 4; rw [e]
    rw [Lib_Walk_walkAt, hQ]
  have h1' : (outS h1 ω 0 n a c).1
      = (exitsW n v ω).1 + (outS h' (walkR n v ω) 0 n a' c').1 := by
    simp only [outS, dite_eq_left hpos, exitsW, hy, Pi.add_apply, zero_add]
    rw [CountCocycle_holds, hfirst]
    congr 2
    funext k
    change ω.1 1 (q ⟨0, hpos⟩ + k) = ω.1 1 (walkAt n v ω 1 + k)
    rw [hfirst]
  have h2' : (outS h1 ω 0 n a c).2
      = (exitsW n v ω).2 + (outS h' (walkR n v ω) 0 n a' c').2 := by
    simp only [outS, dite_eq_left hpos, exitsW, hy, Pi.add_apply, zero_add]
    rw [CountCocycle_holds, hlast]
    congr 2
    funext k
    change ω.1 n (q ⟨n - 1, _⟩ + k) = ω.1 n (walkAt n v ω n + k)
    rw [hlast]
  refine Prod.ext ?_ ?_
  · simp only [respS, Prod.fst_add, Prod.fst_sub, h1', Int.cast_sub, Int.cast_add]
    ring
  · simp only [respS, Prod.snd_add, Prod.snd_sub, h2', Int.cast_sub, Int.cast_add]
    ring

end ArwHyper
