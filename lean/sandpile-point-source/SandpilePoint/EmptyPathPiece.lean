/-
A long empty path has exponentially small probability for the woven lists (l.1025-1062): the path is
covered by local events at dyadic scales, a disjoint chain is taken from the cover, and the chains
are summed.

Copied from `arw-point-source/ArwPoint/EmptyAsm.lean` (commit ad3ed2e), with
`wovenModel` in place of `arwModel`.
-/
import SandpilePoint.Pieces

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

/-- Proposition `empty_path` (l.1025-1062) for the woven lists. -/
theorem EmptyPathPiece_holds : EmptyPathPiece := by
  intro hcover hvitali hpeierls d _ hd hgrow ρ hρ hρ0 hconc
  obtain ⟨A, hA, c8, hc8, C8, R0min, hcov⟩ := hcover d hd hgrow ρ hρ hρ0 hconc
  obtain ⟨R0, hR0min, hR0, c, hc, C, hsum⟩ := hpeierls d hd A hA c8 hc8 C8 R0min
  set b : ℕ → ℕ := fun j => 4 * (R0 ^ 4 + 2 + A * (2 ^ j * R0)) with hb
  obtain ⟨Kev, hdep, hprob, hpath⟩ := hcov R0 hR0min
  have hbmono : StrictMono b := by
    intro i j hij
    have h : 2 ^ i * R0 < 2 ^ j * R0 :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right one_lt_two hij) (by omega)
    have := Nat.mul_lt_mul_of_pos_left h (show 0 < A by omega)
    simp only [hb]
    omega
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  refine ⟨1 / (16 * (A : ℝ) ^ 2), by positivity, c, hc, 4 * (R0 ^ 4 + 2), by omega, C,
    fun H hH l hl x0 => le_trans ?_ (hsum Kev hdep hprob l x0 hl)⟩
  refine measure_mono_ae ?_
  change ∀ᵐ ins ∂wovenMeasure d, _
  filter_upwards [hpath H l x0 hH] with ins hins hlong
  obtain ⟨Γ, hΓ, hhead, ⟨xe, hlast, hfar⟩, hcovered⟩ := hins hlong
  choose j z hmem hK using hcovered
  set F : Finset (Site d × ℕ) :=
    Γ.attach.toFinset.image fun x => (z x.1 x.2, b (j x.1 x.2)) with hF
  have hFmem : ∀ q ∈ F, b (Function.invFun b q.2) = q.2 ∧
      ins ∈ Kev (Function.invFun b q.2) q.1 := by
    intro q hq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    have h := Function.leftInverse_invFun hbmono.injective (j x.1 x.2)
    simp only [h, true_and]
    exact hK x.1 x.2
  obtain ⟨ch, hne, hchF, hpair, hstart, hchain, hlen⟩ :=
    hvitali d Γ x0 xe l hl hΓ hhead hlast hfar F
      (fun x hx => ⟨(z x hx, b (j x hx)),
        Finset.mem_image.2 ⟨⟨x, hx⟩, List.mem_toFinset.2 (List.mem_attach _ _), rfl⟩, hmem x hx⟩)
      (fun q hq => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
        simp only [hb]
        omega)
  set g : Site d × ℕ → Site d × ℕ := fun q => (q.1, Function.invFun b q.2) with hg
  have hrad : ∀ q ∈ ch, b (g q).2 = q.2 := fun q hq => (hFmem q (hchF q hq)).1
  refine ⟨ch.map g, by simpa using hne, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact (hFmem p (hchF p hp)).2
  · refine List.pairwise_map.2 (hpair.imp_of_mem fun {p q} hp hq h => ?_)
    change Disjoint (nbox p.1 (b (g p).2)) (nbox q.1 (b (g q).2))
    rwa [hrad p hp, hrad q hq]
  · intro q hq
    rw [List.head?_map] at hq
    obtain ⟨p, hp, rfl⟩ := Option.mem_map.1 hq
    change x0 ∈ nbox p.1 (3 * b (g p).2)
    rw [hrad p (List.mem_of_mem_head? hp)]
    exact hstart p hp
  · refine (List.isChain_map g).2 (hchain.imp_of_mem_imp fun p q hp hq h => ?_)
    change supNorm (p.1 - q.1) ≤ 3 * b (g p).2 + 3 * b (g q).2 + 1
    rwa [hrad p hp, hrad q hq]
  · have : (ch.map g).map (fun q => b q.2) = ch.map Prod.snd := by
      rw [List.map_map]
      exact List.map_congr_left hrad
    change l ≤ 7 * ((ch.map g).map fun q => b q.2).sum
    rwa [this]

end SandpilePoint
