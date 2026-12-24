import HyperuniformD1.FirstBound.Steps
import ArwDensity.FamilyWired

/-!
The restriction bound on every finite interval, for increasing and for decreasing events.

Increasing events have a larger probability on a larger domain, so they are below their limit, where
the bound is `RestrictLimit`. Decreasing events have a larger probability on a smaller domain, so
they are below their probability on the block alone.
-/

open Filter MeasureTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

namespace P1RestrictFiniteAux

/-- The site `a + k` of `seg a m`. -/
def site (a : ℤ) (m : ℕ) (k : Fin m) : seg a m :=
  ⟨fun _ => a + (k.1 : ℤ), Finset.mem_map.2 ⟨a + (k.1 : ℤ), Finset.mem_Ico.2
    ⟨by omega, by have := k.2; omega⟩, rfl⟩⟩

lemma mem_seg {a : ℤ} {m : ℕ} {v : Site 1} : v ∈ seg a m ↔ a ≤ v 0 ∧ v 0 < a + m := by
  simp only [seg, Finset.mem_map, Finset.mem_Ico]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro h
    exact ⟨v 0, h, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩

/-- Summing a function of the restriction against a law is summing it against the marginal. -/
lemma sum_marginal {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ι : β → α) (μ : (α → Bool) → ℝ) (g : (β → Bool) → ℝ) :
    ∑ y, g y * marginal ι μ y = ∑ x, g (x ∘ ι) * μ x := by
  simp only [marginal, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun x : α → Bool => x ∘ ι)
    (fun x => g (x ∘ ι) * μ x)]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.1 hx).2]

lemma sum_mono {lam : ℝ} (hlam : 0 < lam) {U V : Finset (Site 1)} (h : U ⊆ V)
    {g : (U → Bool) → ℝ} (hg : Monotone g) :
    ∑ y, g y * wired 1 lam U y ≤
      ∑ x, g (x ∘ fun u : U => (⟨u, h u.2⟩ : V)) * wired 1 lam V x :=
  ((family_wired le_rfl hlam).mono U V h g hg).trans (sum_marginal _ _ _).le

/-- The wired law of an interval does not change under translation. -/
lemma sum_translate {lam : ℝ} (hlam : 0 < lam) (a b : ℤ) (m : ℕ)
    (g : (Fin m → Bool) → ℝ) :
    ∑ y, g (y ∘ site a m) * wired 1 lam (seg a m) y
      = ∑ y, g (y ∘ site b m) * wired 1 lam (seg b m) y := by
  have key : ∀ (c : ℤ) (V : Finset (Site 1)) (w : Fin m → V),
      V = ArwDensity.shift 1 (fun _ => c) (seg a m) →
      (∀ k, (w k : Site 1) = (site a m k : Site 1) + fun _ => c) →
      ∑ y, g (y ∘ w) * wired 1 lam V y = ∑ y, g (y ∘ site a m) * wired 1 lam (seg a m) y := by
    rintro c V w rfl hw
    let e : seg a m ≃ ArwDensity.shift 1 (fun _ => c) (seg a m) :=
      (Equiv.addRight (fun _ => c : Site 1)).subtypeEquiv fun v => (Finset.mem_map' _).symm
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)).symm _ _ fun y => ?_
    have hy : (e.arrowCongr (Equiv.refl Bool)).symm y = y ∘ e := rfl
    have hwe : w = e ∘ site a m := funext fun k => Subtype.ext (hw k)
    rw [hy, hwe, ← Function.comp_assoc,
      (family_wired le_rfl hlam).cov (fun _ => c) (seg a m) y]
    rfl
  refine (key (b - a) (seg b m) (site b m) ?_ fun k => ?_).symm
  · ext v
    simp only [ArwDensity.shift, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.coe_addRight]
    constructor
    · intro hv
      refine ⟨v - fun _ => b - a, ?_, sub_add_cancel _ _⟩
      rw [mem_seg] at hv ⊢
      simp only [Pi.sub_apply]
      omega
    · rintro ⟨u, hu, rfl⟩
      rw [mem_seg] at hu ⊢
      simp only [Pi.add_apply]
      omega
  · funext i
    simp only [site, Pi.add_apply]
    ring

lemma piFin_eq (lam : ℝ) (n : ℕ) (A : Set (Fin n → Bool)) [DecidablePred (· ∈ A)] :
    piFin lam n A = ∑ y : seg 1 n → Bool,
      (if y ∘ site 1 n ∈ A then (1 : ℝ) else 0) * wired 1 lam (seg 1 n) y := by
  unfold piFin
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : (fun i => y (segSite n i)) = y ∘ site 1 n := rfl
  rw [e]
  split_ifs <;> simp

lemma piFin_nonneg {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (A : Set (Fin n → Bool)) :
    0 ≤ piFin lam n A :=
  Finset.sum_nonneg fun y _ => (family_wired le_rfl hlam).nonneg _ y

lemma piFin_le_one {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (A : Set (Fin n → Bool)) :
    piFin lam n A ≤ 1 := by
  classical
  rw [piFin_eq]
  refine (Finset.sum_le_sum fun y _ => ?_).trans_eq ((family_wired le_rfl hlam).sum_one (seg 1 n))
  have h0 := (family_wired le_rfl hlam).nonneg (seg 1 n) y
  split_ifs <;> simp [h0]

/-- The sites of `W`, seen in a larger set `V`, carry the pattern `z` as a cylinder of `V`. -/
lemma cylP_eq {U V : Finset (Site 1)} (h : U ⊆ V) (p : (V → Bool) → ℝ) (z : U → Bool) :
    cylP 1 V U p z
      = ∑ x ∈ Finset.univ.filter (fun x : V → Bool =>
          (x ∘ fun u : U => (⟨u, h u.2⟩ : V)) = z), p x := by
  unfold cylP
  refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
  rw [funext_iff]
  refine forall_congr' fun w => ?_
  rw [dite_eq_left (h w.2)]
  rfl

/-- An increasing event on a finite set is at most its probability under the limit. -/
lemma sum_le_limit {lam : ℝ} (hlam : 0 < lam) {μ : Measure (Site 1 → Bool)}
    (hμ : IsWiredLimit 1 lam μ) {W U : Finset (Site 1)} (hWU : W ⊆ U) (B : Set (W → Bool))
    [DecidablePred (· ∈ B)] (hB : IsUpperSet B) :
    ∑ y : U → Bool, (if (y ∘ fun w : W => (⟨w, hWU w.2⟩ : U)) ∈ B then (1 : ℝ) else 0)
        * wired 1 lam U y
      ≤ μ.real {ω | (fun w : W => ω w) ∈ B} := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hmeas : ∀ z : W → Bool, MeasurableSet {ω : Site 1 → Bool | ∀ w : W, ω w = z w} := by
    intro z
    have : {ω : Site 1 → Bool | ∀ w : W, ω w = z w}
        = ⋂ w : W, (fun ω : Site 1 → Bool => ω w) ⁻¹' {z w} := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.iInter fun w => measurable_pi_apply _ (measurableSet_singleton _)
  set F : Finset (W → Bool) := Finset.univ.filter (· ∈ B) with hF
  have hsum : μ.real {ω | (fun w : W => ω w) ∈ B}
      = ∑ z ∈ F, μ.real {ω | ∀ w : W, ω w = z w} := by
    have : {ω : Site 1 → Bool | (fun w : W => ω w) ∈ B}
        = ⋃ z ∈ F, {ω | ∀ w : W, ω w = z w} := by
      ext ω
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
        Set.mem_ofPred_eq, exists_prop]
      constructor
      · exact fun h => ⟨_, h, fun _ => rfl⟩
      · rintro ⟨z, hz, h⟩
        rwa [funext h]
    rw [this, measureReal_biUnion_finset _ fun z _ => hmeas z]
    intro z _ z' _ hzz
    refine Set.disjoint_left.2 fun ω h h' => hzz (funext fun w => ?_)
    rw [← h w, ← h' w]
  rw [hsum]
  have hlim : Tendsto (fun V => ∑ z ∈ F, cylP 1 V W (wired 1 lam V) z) atTop
      (𝓝 (∑ z ∈ F, μ.real {ω | ∀ w : W, ω w = z w})) :=
    tendsto_finsetSum _ fun z _ => hμ.2.2 W z
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop U] with V hV
  have hUV : U ⊆ V := hV
  have hg : Monotone fun y : U → Bool =>
      if (y ∘ fun w : W => (⟨w, hWU w.2⟩ : U)) ∈ B then (1 : ℝ) else 0 := by
    intro y y' h
    dsimp only
    split_ifs with h1 h2 <;> norm_num
    exact h2 (hB (fun w => h _) h1)
  refine (sum_mono hlam hUV hg).trans_eq ?_
  simp only [cylP_eq (hWU.trans hUV), Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, ite_mul, one_mul, zero_mul]
  rfl

end P1RestrictFiniteAux

open P1RestrictFiniteAux in
/-- The restriction bound on finite intervals follows from the one for the limit. -/
theorem P1_RestrictFinite_holds : P1_RestrictFinite := by
  classical
  rintro ⟨C, hC, hlimit⟩
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun lam hlam n s m hm hsm A hA => ?_⟩
  set a : ℤ := 1 + (s : ℤ) with ha
  have hWU : seg a m ⊆ seg 1 n := by
    intro v hv
    rw [mem_seg] at hv ⊢
    omega
  set B : Set (seg a m → Bool) := {z | z ∘ site a m ∈ A} with hBdef
  have hblock : piFin lam n {x | block s m x ∈ A}
      = ∑ y : seg 1 n → Bool,
          (if (y ∘ fun w : seg a m => (⟨w, hWU w.2⟩ : seg 1 n)) ∈ B then (1 : ℝ) else 0)
            * wired 1 lam (seg 1 n) y := by
    rw [piFin_eq]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : block s m (y ∘ site 1 n)
        = (y ∘ fun w : seg a m => (⟨w, hWU w.2⟩ : seg 1 n)) ∘ site a m := by
      funext k
      have hk : s + k.1 < n := by have := k.2; omega
      rw [block, dite_eq_left hk]
      refine congrArg y (Subtype.ext (funext fun _ => ?_))
      change (1 : ℤ) + ((s + k.1 : ℕ) : ℤ) = a + (k.1 : ℤ)
      push_cast
      omega
    refine congrArg (· * _) ?_
    simp only [Set.mem_ofPred_eq, hBdef, e]
  have h0 := piFin_nonneg hlam m A
  have hsq : piFin lam m A ≤ Real.sqrt (piFin lam m A) :=
    Real.le_sqrt_of_sq_le (by nlinarith [piFin_le_one hlam m A])
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [hblock]
  rcases hA with hA | hA
  · have hB : IsUpperSet B := fun z z' h hz => hA (fun k => h _) hz
    obtain ⟨μ, hμ⟩ : ∃ μ, IsWiredLimit 1 lam μ := wiredLimit 1 le_rfl lam hlam
    refine (sum_le_limit hlam hμ hWU B hB).trans ?_
    have h := hlimit lam hlam μ hμ a m hm A
    have e : {ω : Site 1 → Bool | (fun w : seg a m => ω w) ∈ B}
        = {ω | (fun i : Fin m => ω fun _ => a + (i.1 : ℤ)) ∈ A} := rfl
    rw [e]
    refine h.trans ?_
    gcongr
    exact le_max_left _ _
  · set f : (seg a m → Bool) → ℝ := fun z => if z ∈ B then 1 else 0 with hf
    have hneg : Monotone fun z => -f z := by
      intro z z' h
      simp only [hf, neg_le_neg_iff]
      split_ifs with h1 h2 <;> norm_num
      exact h2 (hA (fun k => h _) h1)
    have hmono := sum_mono hlam hWU hneg
    simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hmono
    refine hmono.trans ?_
    have htr : ∑ z, f z * wired 1 lam (seg a m) z = piFin lam m A := by
      rw [piFin_eq]
      exact sum_translate hlam a 1 m fun x => if x ∈ A then 1 else 0
    rw [htr]
    refine hsq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) ?_)
    exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) hm1

end ArwHyper
