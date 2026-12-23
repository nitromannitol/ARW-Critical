import ArwDensity.PoissonInput
import ArwDensity.FamilyWired
import ArwDensity.StabRelabel
/-
Activated random walk: the probability that a site receives no particle. It is in `[0, 1]`, it
decreases with the number of particles and with the set, and a site with a large box around it is
missed at most as often as the origin of that box.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

/-- The indicator that there is no particle at `x`. -/
noncomputable def missInd {V : Type} [DecidableEq V] (x : V) (ζ : Conf V) : ℝ :=
  if ζ x = some 0 then 1 else 0

lemma arrive_ne_zero (o : Option ℕ) : arrive o ≠ some 0 := by
  cases o <;> simp [arrive]

section Network

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V} {W U : Finset V} {x : V}

/-- A set which does not contain `x` cannot take the last particle away from `x`. -/
lemma stab_missInd_le (hN : Admissible N) (hx : x ∉ W) (ζ : Conf V) :
    stab N W (missInd x) ζ ≤ missInd x ζ := by
  by_cases h : ζ x = some 0
  · have h1 : stab N W (missInd x) ζ ≤ stab N W (fun _ => 1) ζ :=
      stab_mono hN (fun ξ _ => by unfold missInd; split <;> norm_num) ζ
    rw [stab_const hN] at h1
    simpa [missInd, h] using h1
  · have h0 : stab N W (missInd x) ζ = stab N W (fun _ => 0) ζ := by
      refine stab_congr_on (fun ξ => ξ x ≠ some 0) (fun ξ hξ k hk _ m => ?_)
        (fun ξ hξ _ => ?_) h
      · have hne : x ≠ k := fun c => hx (c ▸ hk)
        rcases move_apply_of_ne m hne ξ with e | e <;> rw [e]
        exacts [hξ, arrive_ne_zero _]
      · simp [missInd, hξ]
    rw [h0, stab_const hN]
    simp [missInd, h]

/-- A larger set, fewer misses. -/
lemma stab_missInd_mono_set (hN : Admissible N) (h : U ⊆ W) (hx : x ∉ W) (η : Conf V) :
    stab N W (missInd x) η ≤ stab N U (missInd x) η := by
  rw [congrFun (stab_stab_of_subset hN h (missInd x)) η]
  exact stab_mono hN (fun ζ _ => stab_missInd_le hN hx ζ) η

/-- One more particle anywhere, fewer misses. -/
lemma stab_missInd_addParticle_le (hN : Admissible N) (hx : x ∉ W) (i : V) (η : Conf V) :
    stab N W (missInd x) (addParticle η i) ≤ stab N W (missInd x) η := by
  rw [congrFun (stab_addParticle (W := W) hN i (missInd x)) η]
  refine stab_mono hN (fun ζ _ => (stab_missInd_le hN hx _).trans ?_) η
  by_cases h : ζ x = some 0
  · have h1 : missInd x (addParticle ζ i) ≤ 1 := by unfold missInd; split <;> norm_num
    simpa [missInd, h] using h1
  · have h1 : addParticle ζ i x ≠ some 0 := by
      unfold addParticle
      by_cases e : x = i
      · subst e
        rw [Function.update_self]
        exact arrive_ne_zero _
      · rwa [Function.update_of_ne e]
    simp [missInd, h, h1]

/-- Renaming the sites. -/
lemma stab_missInd_relabel {V' : Type} [Fintype V'] [DecidableEq V'] (hN : Admissible N)
    (e : V' ≃ V) (y : V') (η : Conf V) :
    stab (N.relabel e) (Finset.univ.erase y) (missInd y) (η ∘ e)
      = stab N (Finset.univ.erase (e y)) (missInd (e y)) η := by
  have h := stab_relabel N hN e (Finset.univ.erase (e y)) (missInd (e y)) η
  have h1 : (Finset.univ.erase (e y)).map e.symm.toEmbedding = Finset.univ.erase y := by
    ext v
    simp
  have h2 : (fun ζ : Conf V' => missInd (e y) (ζ ∘ e.symm)) = missInd y := by
    funext ζ
    simp [missInd]
  rw [h1, h2] at h
  exact h

end Network

lemma missAt_mem (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (x : V) (h : V → ℕ) :
    0 ≤ missAt d lam V x h ∧ missAt d lam V x h ≤ 1 := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  change 0 ≤ stab (grid d lam V) (Finset.univ.erase x) (missInd x) (fun v => some (h v))
    ∧ stab (grid d lam V) (Finset.univ.erase x) (missInd x) (fun v => some (h v)) ≤ 1
  refine ⟨stab_nonneg hN (fun ζ _ => by unfold missInd; split <;> norm_num) _, ?_⟩
  refine (stab_missInd_le hN (Finset.notMem_erase x _) _).trans ?_
  unfold missInd
  split <;> norm_num

/-- More particles, fewer misses. -/
lemma missAt_add_le (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (x : V)
    (h a : V → ℕ) : missAt d lam V x (h + a) ≤ missAt d lam V x h := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  have one : ∀ (g : V → ℕ) (i : V),
      missAt d lam V x (g + Pi.single i 1) ≤ missAt d lam V x g := by
    intro g i
    have e : (fun v => some ((g + Pi.single i 1 : V → ℕ) v))
        = addParticle (fun v => some (g v)) i := by
      funext v
      unfold addParticle
      by_cases hv : v = i
      · subst hv
        simp [arrive]
      · simp [hv]
    unfold missAt
    rw [e]
    exact stab_missInd_addParticle_le hN (Finset.notMem_erase x _) i _
  have single : ∀ (i : V) (n : ℕ) (g : V → ℕ),
      missAt d lam V x (g + Pi.single i n) ≤ missAt d lam V x g := by
    intro i n
    induction n with
    | zero => intro g; rw [Pi.single_zero, add_zero]
    | succ n ih =>
      intro g
      rw [Pi.single_add, ← add_assoc]
      exact (one _ i).trans (ih g)
  have many : ∀ (s : Finset V) (g : V → ℕ),
      missAt d lam V x (g + ∑ i ∈ s, Pi.single i (a i)) ≤ missAt d lam V x g := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro g; rw [Finset.sum_empty, add_zero]
    | insert i s hi ih =>
      intro g
      rw [Finset.sum_insert hi, ← add_assoc, add_right_comm]
      exact (single i (a i) _).trans (ih g)
  have := many Finset.univ h
  rwa [Finset.univ_sum_single] at this

/-- A larger set, fewer misses. -/
lemma missAt_le_sub (hd : 1 ≤ d) (hlam : 0 < lam) (V B : Finset (Site d)) (hB : B ⊆ V)
    (x : B) (h : V → ℕ) :
    missAt d lam V ⟨x, hB x.2⟩ h ≤ missAt d lam B x (fun b => h ⟨b, hB b.2⟩) := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  set B' := Finset.univ.filter (fun v : V => (v : Site d) ∈ B) with hB'
  let e : B ≃ B' :=
    { toFun := fun u => ⟨⟨u, hB u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
      invFun := fun w => ⟨w.1.1, (Finset.mem_filter.mp w.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hgrid := grid_relabel_restrict (lam := lam) B V e (fun _ => rfl)
  have hN' : Admissible ((grid d lam V).restrict B') := restrictAdmissible _ _ hN B'
  have hsub : (Finset.univ.erase (e x)).map (Function.Embedding.subtype _)
      ⊆ Finset.univ.erase (⟨x, hB x.2⟩ : V) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    refine Finset.mem_erase.mpr ⟨fun c => ?_, Finset.mem_univ _⟩
    exact (Finset.mem_erase.mp hw).1 (Subtype.ext c)
  have h1 := stab_missInd_mono_set hN hsub (Finset.notMem_erase _ _) (fun v => some (h v))
  have h2 := stab_box (grid d lam V) hN B' (Finset.univ.erase (e x)) (missInd (e x))
    (fun v => some (h v))
  have h3 := stab_missInd_relabel (N := (grid d lam V).restrict B') hN' e x
    (fun b => some (h b.1))
  rw [hgrid] at h3
  exact h1.trans (h2.trans h3.symm).le

/-- A site with the box of radius `k` around it inside `V` is missed with probability at most
that of the origin in the box of radius `k`. -/
lemma missProb_le_missBox (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (x : V) (r : ℝ≥0)
    (k : ℕ) (hx : ∀ y ∈ box d k, (x : Site d) + y ∈ V) :
    missProb d lam V x r ≤ missBox d lam r k := by
  set B := shift d (x : Site d) (box d k) with hBdef
  have hB : B ⊆ V := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    show z + (x : Site d) ∈ V
    rw [add_comm]
    exact hx z hz
  let e : box d k ≃ B :=
    (Equiv.addRight (x : Site d)).subtypeEquiv fun a => (Finset.mem_map' _).symm
  let ι : box d k → V := fun y => ⟨e y, hB (e y).2⟩
  have hι : Function.Injective ι := fun a b c =>
    e.injective (Subtype.ext (congrArg (fun z : V => (z : Site d)) c))
  have hx0 : (x : Site d) ∈ B :=
    Finset.mem_map.mpr ⟨0, (origin d k).2, zero_add _⟩
  have he0 : e (origin d k) = ⟨x, hx0⟩ := Subtype.ext (zero_add _)
  have pt : ∀ h : V → ℕ,
      missAt d lam V x h ≤ missAt d lam (box d k) (origin d k) (fun y => h (ι y)) := by
    intro h
    have h1 := missAt_le_sub hd hlam V B hB ⟨x, hx0⟩ h
    have h2 := stab_missInd_relabel (N := grid d lam B) (gridAdmissible d hd lam hlam B) e
      (origin d k) (fun b => some (h ⟨b, hB b.2⟩))
    rw [grid_relabel_shift (lam := lam) (x : Site d) (box d k) e (fun _ => rfl), he0] at h2
    exact h1.trans h2.symm.le
  have bound : ∀ (U : Finset (Site d)) (u : U) (g : U → ℕ), |missAt d lam U u g| ≤ 1 := by
    intro U u g
    have := missAt_mem hd hlam U u g
    rw [abs_of_nonneg this.1]
    exact this.2
  unfold missBox missProb
  calc ∫ h, missAt d lam V x h ∂input r
      ≤ ∫ h : V → ℕ, missAt d lam (box d k) (origin d k) (fun y => h (ι y)) ∂input r :=
        integral_mono (integrable_input r _ 1 (bound V x))
          (integrable_input r _ 1 (fun h => bound _ _ _)) pt
    _ = ∫ g, missAt d lam (box d k) (origin d k) g ∂input r := by
        rw [← input_restrict r ι hι, integral_map (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]

end ArwDensity
