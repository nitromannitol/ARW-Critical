/-
The second release with `w` next to `v` (o.355-358, o.366): the terminal coefficient.
-/
import HighDimSeeded.Lower.Proofs.Shared.AdjRun
import HighDimSeeded.Lower.Proofs.Shared.TruncErr

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

open TreeLaw

/-! ## The run when no long path returns -/

section Run
variable {V : Type} [DecidableEq V] (π : List (Fin 2) → V) (D : List (Fin 2) → NodeDatum)

private lemma levels_of_nil (H : Finset V) (st : Conf V) (h : (runLevels π H D st 0).2 = [])
    (k : ℕ) : runLevels π H D st k = runLevels π H D st 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (runLevels π H D st k).2.foldl (runDeliver π H D) ((runLevels π H D st k).1, []) = _
    rw [ih]
    simp [h, Prod.ext_iff]

private lemma kids0 (c : NodeDatum) (w : List (Fin 2)) : runKids w c 0 = [] := by
  simp [runKids]

private lemma kids1 (c : NodeDatum) (w : List (Fin 2)) :
    runKids w c 1 = if c.2 0 then [w ++ [0]] else [] := by
  cases h : c.2 0 <;> simp [runKids, List.finRange_succ, h]

private lemma mem_kids (c : NodeDatum) (w : List (Fin 2)) (m : ℕ) (i : Fin 2) :
    w ++ [i] ∈ runKids w c m ↔ i.val < m ∧ c.2 i = true := by
  simp [runKids]

/-- What is asked of the sites: nothing comes back after two steps, and two branches do not both
come back. -/
private structure Good (v w : V) (b₀ : ℕ) : Prop where
  root : π [] = w
  one : π [0] ≠ w
  two : ∀ x y : Fin 2, π [x, y] ≠ v
  far : ∀ u : List (Fin 2), 3 ≤ u.length → u.length ≤ b₀ → π u ≠ w ∧ π u ≠ v
  both : ¬(π [0, 0] = w ∧ π [0, 1] = w)
  back : π [0] = v → ∀ i : Fin 2, π [0, i] ≠ w

variable {π D} {v w : V} {b₀ : ℕ} {E : Finset V} {a : V → Bool}

private lemma dlv_iff (hg : Good π v w b₀) (hb : 2 ≤ b₀) :
    (∃ k : Fin (b₀ + 1), k.val < b₀ ∧ v ∈ (runSeen π {v} D (hitV E a) b₀ k).2)
      ↔ (D []).1 = false ∧ (D []).2 0 = true ∧ π [0] = v := by
  have h0 : v ∈ ((runLevels π {v} D (hitV E a) 0).2.map π)
      ↔ (D []).1 = false ∧ (D []).2 0 = true ∧ π [0] = v := by
    simp only [runLevels]
    cases h1 : (D []).1
    · cases h2 : (D []).2 0 <;> simp [kids1, h2, eq_comm]
    · simp [kids0]
  rw [← h0]
  constructor
  · rintro ⟨k, hk, hv⟩
    simp only [runSeen] at hv
    obtain ⟨u, hu, huv⟩ := List.mem_map.1 hv
    have hl := runLevels_length π {v} D _ _ u hu
    rcases Nat.eq_zero_or_pos k.val with h | h
    · rw [h] at hu
      exact List.mem_map.2 ⟨u, hu, huv⟩
    · rcases eq_or_lt_of_le (show 2 ≤ u.length by omega) with h2 | h2
      · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h2.symm
        exact absurd huv (hg.two x y)
      · exact absurd huv (hg.far u (by omega) (by omega)).2
  · intro h
    exact ⟨0, by simp; omega, h⟩

private lemma occ_iff (hg : Good π v w b₀) (hb : 2 ≤ b₀) (hwv : w ≠ v) (hE : E ⊆ {v, w}) :
    occW (runSeen π {v} D (hitV E a) b₀ (Fin.last b₀)).1 w = true
      ↔ (D []).1 = true ∨ ((D []).1 = false ∧ (D []).2 0 = true ∧ π [0] ≠ v ∧
          ∃ i : Fin 2, π [0, i] = w ∧
            i.val < 1 + (if a (π [0]) then 1 else 0) - (if (D [0]).1 then 1 else 0) ∧
            (D [0]).2 i = true ∧ (D [0, i]).1 = true) := by
  change decide ((runLevels π {v} D (hitV E a) b₀).1 w ≠ some 0) = true ↔ _
  rw [decide_eq_true_iff]
  have hs0 : (runLevels π {v} D (hitV E a) 0).1 w = if (D []).1 then none else some 0 := by
    simp [runLevels, hg.root]
  by_cases h1 : (D []).1 = true
  · have hn : (runLevels π {v} D (hitV E a) 0).2 = [] := by simp [runLevels, h1, kids0]
    rw [levels_of_nil π D _ _ hn, hs0]
    simp [h1]
  rw [Bool.not_eq_true] at h1
  by_cases h2 : (D []).2 0 = true
  swap
  · have hn : (runLevels π {v} D (hitV E a) 0).2 = [] := by
      rw [Bool.not_eq_true] at h2
      simp [runLevels, h1, kids1, h2]
    rw [levels_of_nil π D _ _ hn, hs0]
    simp [h1, h2]
  have hp0 : (runLevels π {v} D (hitV E a) 0).2 = [[0]] := by simp [runLevels, h1, h2, kids1]
  -- nothing reaches `w` after the second depth
  have hlate : ∀ k, 2 ≤ k → k ≤ b₀ →
      (runLevels π {v} D (hitV E a) k).1 w = (runLevels π {v} D (hitV E a) 2).1 w := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro; rfl
    | succ k hk ih =>
      intro hkb
      rw [runLevels_state_succ, ih (by omega)]
      intro u hu
      have hl := runLevels_length π {v} D _ _ u hu
      exact (hg.far u (by omega) (by omega)).1
  rw [hlate b₀ hb le_rfl]
  set q := runLevels π {v} D (hitV E a) 0 with hq
  have h1s : runLevels π {v} D (hitV E a) 1 = runDeliver π {v} D (q.1, []) [0] := by
    rw [runLevels]
    simp only [← hq, hp0, List.foldl_cons, List.foldl_nil]
  have hw1 : (runLevels π {v} D (hitV E a) 1).1 w = some 0 := by
    have := foldl_runDeliver_state π {v} D [[0]] (q.1, []) (x := w) (by simpa using hg.one)
    rw [List.foldl_cons, List.foldl_nil, ← h1s] at this
    rw [this, hs0, h1]
    rfl
  have h2s : runLevels π {v} D (hitV E a) 2
      = (runLevels π {v} D (hitV E a) 1).2.foldl (runDeliver π {v} D)
          ((runLevels π {v} D (hitV E a) 1).1, []) := rfl
  set m := if π [0] = v then (if q.1 (π [0]) = some 0 then 0 else 1)
      else 1 + (if q.1 (π [0]) = none then 1 else 0) - if (D [0]).1 then 1 else 0 with hm
  have hp1 : (runLevels π {v} D (hitV E a) 1).2 = runKids [0] (D [0]) m := by
    rw [h1s, hm]
    unfold runDeliver
    by_cases h : π [0] = v
    · rw [ite_eq_left (Finset.mem_singleton.2 h), ite_eq_left h]
      rfl
    · rw [ite_eq_right (Finset.mem_singleton.not.2 h), ite_eq_right h]
      rfl
  have hhit : (runLevels π {v} D (hitV E a) 2).1 w ≠ some 0
      ↔ ∃ i : Fin 2, π [0, i] = w ∧ i.val < m ∧ (D [0]).2 i = true ∧ (D [0, i]).1 = true := by
    have hmem (u : List (Fin 2)) (hu : u ∈ runKids [0] (D [0]) m) (huw : π u = w) :
        ∃ i : Fin 2, u = [0, i] := by
      simp only [runKids, List.mem_map] at hu
      obtain ⟨i, _, rfl⟩ := hu
      exact ⟨i, rfl⟩
    have huniq (i j : Fin 2) (hi : π [0, i] = w) (hj : π [0, j] = w) : i = j := by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rfl
      · exact absurd ⟨hi, hj⟩ hg.both
      · exact absurd ⟨hj, hi⟩ hg.both
      · rfl
    by_cases hex : ∃ i : Fin 2, π [0, i] = w ∧ i.val < m ∧ (D [0]).2 i = true
    · obtain ⟨i, hiw, hi⟩ := hex
      have hbit : (runLevels π {v} D (hitV E a) 2).1 w
          = if (D [0, i]).1 then none else some 0 := by
        rw [h2s, hp1]
        refine foldl_runDeliver_bit π {v} D (by simpa using hwv) hiw _ _ (fun u hu huw => ?_)
          (Or.inl ((mem_kids _ [0] _ _).2 hi))
        obtain ⟨j, rfl⟩ := hmem u hu huw
        rw [huniq j i huw hiw]
      rw [hbit]
      constructor
      · intro h
        exact ⟨i, hiw, hi.1, hi.2, by by_contra hc; simp [hc] at h⟩
      · rintro ⟨j, hjw, _, _, hj⟩
        rw [huniq j i hjw hiw] at hj
        simp [hj]
    · have hsame : (runLevels π {v} D (hitV E a) 2).1 w = some 0 := by
        rw [h2s, hp1, foldl_runDeliver_state π {v} D, hw1]
        intro u hu huw
        obtain ⟨j, rfl⟩ := hmem u hu huw
        exact hex ⟨j, huw, (mem_kids _ [0] _ _).1 hu⟩
      rw [hsame]
      simp only [ne_eq, not_true_eq_false, false_iff]
      rintro ⟨j, hjw, hj1, hj2, _⟩
      exact hex ⟨j, hjw, hj1, hj2⟩
  rw [hhit]
  simp only [h1, h2, Bool.false_eq_true, false_or, true_and]
  by_cases h : π [0] = v
  · simp only [h, ne_eq, not_true_eq_false, false_and, iff_false, not_exists, not_and]
    exact fun i hi => absurd hi (hg.back h i)
  · have hy : q.1 (π [0]) = if a (π [0]) then none else some 0 := by
      have hyw : π [0] ≠ w := hg.one
      have hyE : π [0] ∉ E := fun hc => by
        have := hE hc
        rw [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim h hyw
      rw [hq]
      simp [runLevels, hg.root, hyw, hitV, hyE]
    have hm' : m = 1 + (if a (π [0]) then 1 else 0) - if (D [0]).1 then 1 else 0 := by
      rw [hm, ite_eq_right h, hy]
      cases a (π [0]) <;> simp
    rw [hm']
    simp [h]

end Run

/-! ## The probabilities of the events of the data -/

section Prob
variable {d n b : ℕ} {lam r p : ℝ}

private lemma node_real (hlam : 0 < lam) (A : Set Bool) (B : Set (Fin 2 → Bool)) :
    (nodeLaw lam p).real (A ×ˢ B)
      = (coin01 (sOf lam)).real A * (Measure.pi fun _ : Fin 2 => coin01 p).real B := by
  have hs := Set.Ioo_subset_Icc_self (sOf_mem hlam)
  have h : coin (sOf lam) = coin01 (sOf lam) := by
    rw [coin01, min_eq_left hs.2, max_eq_right hs.1]
  unfold nodeLaw
  rw [h, measureReal_prod_prod]

private lemma ret_real (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    (Measure.pi fun _ : Fin 2 => coin01 p).real {f | f i = true} = p := by
  have h := (measurePreserving_eval (fun _ : Fin 2 => coin01 p) i).measureReal_preimage
    (s := {true}) (measurableSet_singleton _).nullMeasurableSet
  exact h.trans (coin01_real hp true)

private lemma node_bit (hlam : 0 < lam) (β : Bool) :
    (nodeLaw lam p).real {c | c.1 = β} = if β then sOf lam else 1 - sOf lam := by
  have e : {c : NodeDatum | c.1 = β} = {β} ×ˢ Set.univ := by
    ext c
    simp
  rw [e, node_real hlam, coin01_real (Set.Ioo_subset_Icc_self (sOf_mem hlam)), probReal_univ,
    mul_one]

private lemma node_ret (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    (nodeLaw lam p).real {c | c.2 i = true} = p := by
  have e : {c : NodeDatum | c.2 i = true} = Set.univ ×ˢ {f | f i = true} := by
    ext c
    simp
  rw [e, node_real hlam, probReal_univ, one_mul, ret_real hp]

private lemma node_bit_ret (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    (nodeLaw lam p).real {c | c.1 = false ∧ c.2 i = true} = (1 - sOf lam) * p := by
  have e : {c : NodeDatum | c.1 = false ∧ c.2 i = true} = {false} ×ˢ {f | f i = true} := by
    ext c
    simp
  rw [e, node_real hlam, coin01_real (Set.Ioo_subset_Icc_self (sOf_mem hlam)), ret_real hp]
  simp

private lemma le_one_mul' {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb hb0 zero_le_one).trans_eq (one_mul 1)

private lemma treeBits_prob (hlam : 0 < lam) : IsProbabilityMeasure (treeBits d n b lam r p) :=
  isProbabilityMeasure_treeBits d n b r p hlam

/-- Three addresses are independent of each other and of the initial bits. -/
private lemma cyl (hlam : 0 < lam) (S : Set (Torus d n → Bool)) {n₀ n₁ n₂ : Node b}
    (h01 : n₀ ≠ n₁) (h02 : n₀ ≠ n₂) (h12 : n₁ ≠ n₂) (A B C : Set NodeDatum) :
    (treeBits d n b lam r p).real
        {z | z.1 ∈ S ∧ z.2 n₀ ∈ A ∧ z.2 n₁ ∈ B ∧ z.2 n₂ ∈ C}
      = (bitLaw d n r).real S * ((nodeLaw lam p).real A * (nodeLaw lam p).real B
          * (nodeLaw lam p).real C) := by
  classical
  obtain ⟨f, f0, f1, f2⟩ : ∃ f : Node b → Set NodeDatum, f n₀ = A ∧ f n₁ = B ∧ f n₂ = C :=
    ⟨fun k => if k = n₀ then A else if k = n₁ then B else C, by simp, by simp [h01.symm],
      by simp [h02.symm, h12.symm]⟩
  have e : {z : (Torus d n → Bool) × (Node b → NodeDatum) |
        z.1 ∈ S ∧ z.2 n₀ ∈ A ∧ z.2 n₁ ∈ B ∧ z.2 n₂ ∈ C}
      = {z | z.1 ∈ S ∧ ∀ k ∈ ({n₀, n₁, n₂} : Finset (Node b)), z.2 k ∈ f k} := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      f0, f1, f2]
  rw [e, addr_nodes_real hlam, Finset.prod_insert (by simp [h01, h02]), Finset.prod_pair h12,
    f0, f1, f2, mul_assoc ((nodeLaw lam p).real A)]

private lemma bit_real (hr : r ∈ Set.Icc (0 : ℝ) 1) (y : Torus d n) (β : Bool) :
    (bitLaw d n r).real {a | a y = β} = if β then r else 1 - r := by
  have h := (measurePreserving_eval (fun _ : Torus d n => coin01 r) y).measureReal_preimage
    (s := {β}) (measurableSet_singleton _).nullMeasurableSet
  exact h.trans (coin01_real hr β)

/-- One address. -/
private lemma one_real (hlam : 0 < lam) (n₀ : Node b) (A : Set NodeDatum) :
    (treeBits d n b lam r p).real {z | z.2 n₀ ∈ A} = (nodeLaw lam p).real A := by
  have := isProbabilityMeasure_nodeLaw (p := p) hlam
  have e : {z : (Torus d n → Bool) × (Node b → NodeDatum) | z.2 n₀ ∈ A}
      = Set.univ ×ˢ (Function.eval n₀ ⁻¹' A) := by
    ext z
    simp
  rw [e]
  unfold treeBits
  rw [measureReal_prod_prod, probReal_univ, one_mul]
  exact (measurePreserving_eval (fun _ : Node b => nodeLaw lam p) n₀).measureReal_preimage
    (Set.toFinite A).measurableSet.nullMeasurableSet

end Prob

/-! ## The coefficient -/

section Main
variable {d n b₀ : ℕ} {lam r p : ℝ} {v w : Torus d n}

private noncomputable def site (b₀ : ℕ) (w : Torus d n) (σ : Steps d (b₀ + 1)) :
    List (Fin 2) → Torus d n :=
  addrSite tstep σ w

private def nd (b₀ : ℕ) (u : List (Fin 2)) (h : u.length ≤ b₀ + 1) : Node (b₀ + 1) := ⟨u, h⟩

open scoped Classical in
private noncomputable def chi (v w : Torus d n) (σ : Steps d (b₀ + 1)) (i : Fin 2) : ℝ :=
  if site b₀ w σ [0] ≠ v ∧ site b₀ w σ [0, i] = w then 1 else 0

/-- The data for which `w` ends occupied. -/
private def occE (v w : Torus d n) (b₀ : ℕ) (σ : Steps d (b₀ + 1)) (E : Finset (Torus d n)) :
    Set ((Torus d n → Bool) × (Node (b₀ + 1) → NodeDatum)) :=
  {z | occW (runSeen (site b₀ w σ) {v} (extD z.2) (hitV E z.1) b₀ (Fin.last b₀)).1 w = true}

/-- The data for which `v` gets a delivery. -/
private def dlvE (v w : Torus d n) (b₀ : ℕ) (σ : Steps d (b₀ + 1)) (E : Finset (Torus d n)) :
    Set ((Torus d n → Bool) × (Node (b₀ + 1) → NodeDatum)) :=
  {z | ∃ k : Fin (b₀ + 1), k.val < b₀ ∧
    v ∈ (runSeen (site b₀ w σ) {v} (extD z.2) (hitV E z.1) b₀ k).2}

private lemma extD_of {b : ℕ} (D : Node b → NodeDatum) (u : List (Fin 2)) (h : u.length ≤ b) :
    extD D u = D ⟨u, h⟩ := by
  simp [extD, h]

open scoped Classical in
private lemma dlv_real (hb : 2 ≤ b₀) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (σ : Steps d (b₀ + 1)) (hg : Good (site b₀ w σ) v w b₀) (E : Finset (Torus d n)) :
    (treeBits d n (b₀ + 1) lam r p).real (dlvE v w b₀ σ E)
      = if site b₀ w σ [0] = v then (1 - sOf lam) * p else 0 := by
  have e : dlvE v w b₀ σ E = {z | z.2 (nd b₀ [] (by simp)) ∈
      {c : NodeDatum | c.1 = false ∧ c.2 0 = true} ∧ site b₀ w σ [0] = v} := by
    ext z
    simp only [dlvE, Set.mem_ofPred_eq]
    rw [dlv_iff hg hb, extD_of z.2 [] (by simp), and_assoc]
    rfl
  rw [e]
  split_ifs with h
  · simp only [h, and_true]
    rw [one_real hlam, node_bit_ret hlam hp]
  · simp [h]

open scoped Classical in
private lemma occ_real (hb : 2 ≤ b₀) (hwv : w ≠ v) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (σ : Steps d (b₀ + 1)) (hg : Good (site b₀ w σ) v w b₀) :
    (treeBits d n (b₀ + 1) lam r p).real (occE v w b₀ σ {v, w})
      = sOf lam
        + chi v w σ 0 * ((1 - sOf lam) * p ^ 2 * sOf lam * (1 - sOf lam + r * sOf lam))
        + chi v w σ 1 * ((1 - sOf lam) * p ^ 2 * sOf lam * (r * (1 - sOf lam))) := by
  have := treeBits_prob (d := d) (n := n) (b := b₀ + 1) (r := r) (p := p) hlam
  obtain ⟨n0, hn0⟩ : ∃ k : Node (b₀ + 1), k = nd b₀ [] (by simp) := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ k : Node (b₀ + 1), k = nd b₀ [0] (by simp) := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ k : Fin 2 → Node (b₀ + 1), ∀ i, (k i).1 = [0, i] :=
    ⟨fun i => nd b₀ [0, i] (by simp; omega), fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = site b₀ w σ [0] := ⟨_, rfl⟩
  have d01 : n0 ≠ n1 := fun h => by simpa [hn0, hn1, nd] using congrArg Subtype.val h
  have d02 (i : Fin 2) : n0 ≠ n2 i := fun h => by
    simpa [hn0, hn2, nd] using congrArg Subtype.val h
  have d12 (i : Fin 2) : n1 ≠ n2 i := fun h => by
    simpa [hn1, hn2, nd] using congrArg Subtype.val h
  obtain ⟨R, hR⟩ : ∃ R : Set NodeDatum, R = {c | c.1 = false ∧ c.2 0 = true} := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ S : Set NodeDatum, S = {c | c.1 = true} := ⟨_, rfl⟩
  obtain ⟨cy, hcy⟩ : ∃ cy : Bool → Set NodeDatum → Fin 2 →
      Set ((Torus d n → Bool) × (Node (b₀ + 1) → NodeDatum)), ∀ β B i, cy β B i
        = {z | z.1 ∈ {a : Torus d n → Bool | a y = β} ∧ z.2 n0 ∈ R ∧ z.2 n1 ∈ B
            ∧ z.2 (n2 i) ∈ S1} := ⟨_, fun _ _ _ => rfl⟩
  have hcyl (β : Bool) (B : Set NodeDatum) (i : Fin 2) :
      (treeBits d n (b₀ + 1) lam r p).real (cy β B i)
        = (if β then r else 1 - r) * ((1 - sOf lam) * p * (nodeLaw lam p).real B * sOf lam) := by
    rw [hcy, cyl hlam _ d01 (d02 i) (d12 i), bit_real hr, hR, hS1, node_bit_ret hlam hp,
      node_bit hlam]
    simp
  obtain ⟨T0, hT0⟩ : ∃ T, T = cy true {c | c.2 0 = true} 0 ∪ cy false R 0 := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T, T = cy true {c | c.1 = false ∧ c.2 1 = true} 1 := ⟨_, rfl⟩
  have m0 : (treeBits d n (b₀ + 1) lam r p).real T0
      = (1 - sOf lam) * p ^ 2 * sOf lam * (1 - sOf lam + r * sOf lam) := by
    rw [hT0, measureReal_union _ (Set.toFinite _).measurableSet, hcyl, hcyl, node_ret hlam hp,
      hR, node_bit_ret hlam hp]
    · simp
      ring
    · rw [Set.disjoint_left]
      intro z h h'
      rw [hcy] at h h'
      exact Bool.false_ne_true (h'.1.symm.trans h.1)
  have m1 : (treeBits d n (b₀ + 1) lam r p).real T1
      = (1 - sOf lam) * p ^ 2 * sOf lam * (r * (1 - sOf lam)) := by
    rw [hT1, hcyl, node_bit_ret hlam hp]
    simp
    ring
  have e : occE v w b₀ σ {v, w} = {z | z.2 n0 ∈ S1}
      ∪ ((if y ≠ v ∧ site b₀ w σ [0, 0] = w then T0 else ∅)
        ∪ (if y ≠ v ∧ site b₀ w σ [0, 1] = w then T1 else ∅)) := by
    ext z
    have z0 : extD z.2 [] = z.2 n0 := by
      rw [hn0]
      exact extD_of z.2 [] (by simp)
    have z1 : extD z.2 [0] = z.2 n1 := by
      rw [hn1]
      exact extD_of z.2 [0] (by simp)
    have z2 (i : Fin 2) : extD z.2 [0, i] = z.2 (n2 i) := by
      rw [extD_of z.2 [0, i] (by simp; omega)]
      exact congrArg z.2 (Subtype.ext (hn2 i).symm)
    simp only [occE, Set.mem_ofPred_eq, Set.mem_union]
    rw [occ_iff hg hb hwv subset_rfl, z0, z1, Fin.exists_fin_two, z2, z2, ← hy]
    refine or_congr (by rw [hS1]; rfl) ?_
    have i0 : z ∈ T0 ↔ z.2 n0 ∈ R ∧ (0 : ℕ) < 1 + (if z.1 y then 1 else 0)
        - (if (z.2 n1).1 then 1 else 0) ∧ (z.2 n1).2 0 = true ∧ (z.2 (n2 0)).1 = true := by
      simp only [hT0, hcy, hR, hS1, Set.mem_union, Set.mem_ofPred_eq]
      cases z.1 y <;> cases (z.2 n1).1 <;> simp [and_assoc]
    have i1 : z ∈ T1 ↔ z.2 n0 ∈ R ∧ (1 : ℕ) < 1 + (if z.1 y then 1 else 0)
        - (if (z.2 n1).1 then 1 else 0) ∧ (z.2 n1).2 1 = true ∧ (z.2 (n2 1)).1 = true := by
      simp only [hT1, hcy, hR, hS1, Set.mem_ofPred_eq]
      cases z.1 y <;> cases (z.2 n1).1 <;> simp [and_assoc]
    have k0 : z ∈ (if y ≠ v ∧ site b₀ w σ [0, 0] = w then T0 else ∅)
        ↔ (y ≠ v ∧ site b₀ w σ [0, 0] = w) ∧ z ∈ T0 := by
      split_ifs with h <;> simp [h]
    have k1 : z ∈ (if y ≠ v ∧ site b₀ w σ [0, 1] = w then T1 else ∅)
        ↔ (y ≠ v ∧ site b₀ w σ [0, 1] = w) ∧ z ∈ T1 := by
      split_ifs with h <;> simp [h]
    rw [k0, k1, i0, i1]
    simp only [hR, Set.mem_ofPred_eq, Fin.val_zero, Fin.val_one]
    constructor
    · rintro ⟨a1, a2, c, ⟨c0, r0⟩ | ⟨c1, r1⟩⟩
      · exact Or.inl ⟨⟨c, c0⟩, ⟨a1, a2⟩, r0⟩
      · exact Or.inr ⟨⟨c, c1⟩, ⟨a1, a2⟩, r1⟩
    · rintro (⟨⟨c, c0⟩, ⟨a1, a2⟩, r0⟩ | ⟨⟨c, c1⟩, ⟨a1, a2⟩, r1⟩)
      · exact ⟨a1, a2, c, Or.inl ⟨c0, r0⟩⟩
      · exact ⟨a1, a2, c, Or.inr ⟨c1, r1⟩⟩
  have hdisj : Disjoint {z : (Torus d n → Bool) × (Node (b₀ + 1) → NodeDatum) | z.2 n0 ∈ S1}
      ((if y ≠ v ∧ site b₀ w σ [0, 0] = w then T0 else ∅)
        ∪ (if y ≠ v ∧ site b₀ w σ [0, 1] = w then T1 else ∅)) := by
    have key : ∀ z ∈ T0 ∪ T1, z.2 n0 ∈ R := by
      intro z hz
      simp only [hT0, hT1, hcy, Set.mem_union] at hz
      rcases hz with (h | h) | h <;> exact h.2.1
    rw [Set.disjoint_left]
    intro z hz hc
    have : z ∈ T0 ∪ T1 := by
      refine Set.union_subset_union ?_ ?_ hc <;> split_ifs <;> simp
    have h' := key z this
    rw [hR] at h'
    rw [Set.mem_ofPred_eq, hS1] at hz
    exact Bool.false_ne_true (h'.1.symm.trans hz)
  rw [e, measureReal_union hdisj (Set.toFinite _).measurableSet, one_real hlam, hS1,
    node_bit hlam]
  have hboth : ¬((y ≠ v ∧ site b₀ w σ [0, 0] = w) ∧ (y ≠ v ∧ site b₀ w σ [0, 1] = w)) :=
    fun h => hg.both ⟨h.1.2, h.2.2⟩
  unfold chi
  rw [← hy]
  by_cases h0 : y ≠ v ∧ site b₀ w σ [0, 0] = w
  · have h1 : ¬(y ≠ v ∧ site b₀ w σ [0, 1] = w) := fun h => hboth ⟨h0, h⟩
    rw [ite_eq_left h0, ite_eq_right h1, ite_eq_left h0, ite_eq_right h1, Set.union_empty, m0]
    simp
  · by_cases h1 : y ≠ v ∧ site b₀ w σ [0, 1] = w
    · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1, Set.empty_union, m1]
      simp
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1, Set.union_empty]
      simp

/-! ## The directions -/

private lemma site_one (σ : Steps d (b₀ + 1)) :
    site b₀ w σ [0] = tstep w (σ (nd b₀ [0] (by simp))) := by
  have h := addrSite_snoc tstep w σ [] 0 (b := b₀ + 1) (by simp)
  simpa [site, nd] using h

private lemma site_two (hb : 2 ≤ b₀) (σ : Steps d (b₀ + 1)) (x y : Fin 2) :
    site b₀ w σ [x, y]
      = tstep (tstep w (σ (nd b₀ [x] (by simp)))) (σ (nd b₀ [x, y] (by simp; omega))) := by
  have h1 := addrSite_snoc tstep w σ [] x (b := b₀ + 1) (by simp)
  have h2 := addrSite_snoc tstep w σ [x] y (b := b₀ + 1) (by simp; omega)
  simp only [List.nil_append, addrSite_nil] at h1
  rw [h1] at h2
  exact h2

/-- Exactly one direction leads back from a neighbour, and exactly one from `w` to `v`. -/
private lemma one_dir (hn : 1 ≤ n) (x : Torus d n) (e : Fin d × Bool) :
    ∑ e' : Fin d × Bool, (if tstep x e' = tstep x e then (1 : ℝ) else 0) = 1 := by
  have h (e' : Fin d × Bool) : tstep x e' = tstep x e ↔ e = e' := by
    rw [tstep_eq_add, tstep_eq_add, add_right_inj, (tvec_injective hn).eq_iff, eq_comm]
  simp only [h]
  simp

/-- Draw the direction into `u ++ [i]` again, when one direction leads from the site of `u` to
`z`. -/
private lemma avg_step (hd : 0 < d) (hn : 1 ≤ n) (u : List (Fin 2)) (i : Fin 2)
    (h : (u ++ [i]).length ≤ b₀ + 1) (z : Torus d n) (F : Steps d (b₀ + 1) → ℝ)
    (hF : ∀ σ e, F (Function.update σ ⟨u ++ [i], h⟩ e) = F σ)
    (hz : ∀ σ, F σ ≠ 0 → ∃ e, tstep (site b₀ w σ u) e = z) :
    avg (fun σ => (if site b₀ w σ (u ++ [i]) = z then (1 : ℝ) else 0) * F σ)
      = avg F / (2 * d) := by
  have e := avg_last (b := b₀ + 1) hd u i h w
    (fun y σ => (if y = z then (1 : ℝ) else 0) * F σ) (fun y σ e => by simp only [hF])
  unfold site
  rw [e, div_eq_inv_mul (avg F), ← avg_const_mul]
  refine congrArg avg (funext fun σ => ?_)
  rw [← Finset.sum_mul, inv_mul_eq_div]
  refine congrArg (· / (2 * (d : ℝ))) ?_
  by_cases h0 : F σ = 0
  · rw [h0, mul_zero]
  · obtain ⟨e₀, he⟩ := hz σ h0
    unfold site at he
    rw [← he, one_dir hn, one_mul]

private lemma avg_first (hd : 0 < d) (hn : 1 ≤ n) (e : Fin d × Bool) :
    avg (fun σ : Steps d (b₀ + 1) => if site b₀ w σ [0] = tstep w e then (1 : ℝ) else 0)
      = 1 / (2 * d) := by
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, hd⟩, true)⟩
  have h := avg_step (b₀ := b₀) (w := w) hd hn [] 0 (by simp) (tstep w e) (fun _ => 1)
    (fun _ _ => rfl) (fun σ _ => ⟨e, by simp [site]⟩)
  simpa [avg_const] using h

private lemma avg_return (hd : 0 < d) (hn : 1 ≤ n) (hb : 2 ≤ b₀) (i : Fin 2) :
    avg (fun σ : Steps d (b₀ + 1) => if site b₀ w σ [0, i] = w then (1 : ℝ) else 0)
      = 1 / (2 * d) := by
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, hd⟩, true)⟩
  have h := avg_step (b₀ := b₀) (w := w) hd hn [0] i (by simp; omega) w (fun _ => 1)
    (fun _ _ => rfl) (fun σ _ => ⟨_, by rw [site_one]; exact tstep_back _ _⟩)
  simpa [avg_const] using h

private lemma update_one (_hb : 2 ≤ b₀) (σ : Steps d (b₀ + 1)) (u : List (Fin 2))
    (h : u.length ≤ b₀ + 1) (e : Fin d × Bool) (t : List (Fin 2)) (ht : t.length < u.length) :
    site b₀ w (Function.update σ ⟨u, h⟩ e) t = site b₀ w σ t :=
  addrSite_update _ _ _ _ _ _ ht

private lemma avg_both (hd : 0 < d) (hn : 1 ≤ n) (hb : 2 ≤ b₀) :
    avg (fun σ : Steps d (b₀ + 1) => (if site b₀ w σ [0, 1] = w then (1 : ℝ) else 0)
        * if site b₀ w σ [0, 0] = w then (1 : ℝ) else 0)
      = 1 / (2 * d) / (2 * d) := by
  have h := avg_step (b₀ := b₀) (w := w) hd hn [0] 1 (by simp; omega) w
    (fun σ => if site b₀ w σ [0, 0] = w then (1 : ℝ) else 0) (fun σ e => ?_)
    (fun σ _ => ⟨_, by rw [site_one]; exact tstep_back _ _⟩)
  · rw [avg_return hd hn hb] at h
    exact h
  · have h2 : site b₀ w (Function.update σ ⟨[0] ++ [1], by simp; omega⟩ e) [0, 0]
        = site b₀ w σ [0, 0] := by
      rw [site_two hb, site_two hb, Function.update_of_ne, Function.update_of_ne]
      · exact fun hc => by simpa [nd] using congrArg Subtype.val hc
      · exact fun hc => by simpa [nd] using congrArg Subtype.val hc
    simp only [h2]

private lemma avg_back (hd : 0 < d) (hn : 1 ≤ n) (hb : 2 ≤ b₀) (e : Fin d × Bool) (i : Fin 2) :
    avg (fun σ : Steps d (b₀ + 1) => (if site b₀ w σ [0, i] = w then (1 : ℝ) else 0)
        * if site b₀ w σ [0] = tstep w e then (1 : ℝ) else 0)
      = 1 / (2 * d) / (2 * d) := by
  have h := avg_step (b₀ := b₀) (w := w) hd hn [0] i (by simp; omega) w
    (fun σ => if site b₀ w σ [0] = tstep w e then (1 : ℝ) else 0)
    (fun σ e' => by simp only [update_one hb σ ([0] ++ [i]) _ e' [0] (by simp)])
    (fun σ _ => ⟨_, by rw [site_one]; exact tstep_back _ _⟩)
  rw [avg_first hd hn] at h
  exact h

/-- The addresses whose site spoils the simple description, with their weights. -/
private noncomputable def bad (v w : Torus d n) (b₀ : ℕ) (σ : Steps d (b₀ + 1)) : ℝ :=
  (∑ u : Node b₀, if 3 ≤ u.1.length then
      (if site b₀ w σ u.1 = w then (1 : ℝ) else 0) + (if site b₀ w σ u.1 = v then 1 else 0)
    else 0)
  + (if site b₀ w σ [0, 1] = w then (1 : ℝ) else 0) * (if site b₀ w σ [0, 0] = w then 1 else 0)
  + (if site b₀ w σ [0, 0] = w then (1 : ℝ) else 0) * (if site b₀ w σ [0] = v then 1 else 0)
  + (if site b₀ w σ [0, 1] = w then (1 : ℝ) else 0) * (if site b₀ w σ [0] = v then 1 else 0)

private lemma ite01 (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by
  split_ifs <;> norm_num

private lemma bad_nonneg (σ : Steps d (b₀ + 1)) : 0 ≤ bad v w b₀ σ := by
  unfold bad
  refine add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun u _ => ?_) ?_) ?_) ?_
  · split_ifs <;> norm_num
  all_goals exact mul_nonneg (ite01 _) (ite01 _)

private lemma good_of_bad (hb : 2 ≤ b₀) (e : Fin d × Bool) (hw : w = tstep v e)
    (σ : Steps d (b₀ + 1)) (h : bad v w b₀ σ < 1) : Good (site b₀ w σ) v w b₀ := by
  have hA : 0 ≤ ∑ u : Node b₀, if 3 ≤ u.1.length then
      (if site b₀ w σ u.1 = w then (1 : ℝ) else 0) + (if site b₀ w σ u.1 = v then 1 else 0)
      else 0 :=
    Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num
  have h1 := mul_nonneg (ite01 (site b₀ w σ [0, 1] = w)) (ite01 (site b₀ w σ [0, 0] = w))
  have h2 := mul_nonneg (ite01 (site b₀ w σ [0, 0] = w)) (ite01 (site b₀ w σ [0] = v))
  have h3 := mul_nonneg (ite01 (site b₀ w σ [0, 1] = w)) (ite01 (site b₀ w σ [0] = v))
  unfold bad at h
  refine ⟨by simp [site], ?_, ?_, ?_, ?_, ?_⟩
  · intro hc
    have := congrArg tparity hc
    rw [site_one, tparity_tstep] at this
    exact one_ne_zero (add_left_cancel (this.trans (add_zero _).symm))
  · intro x y hc
    have := congrArg tparity hc
    rw [site_two hb, tparity_tstep, tparity_tstep, hw, tparity_tstep] at this
    have h4 : (1 : ZMod 2) + 1 + 1 = 0 := by
      have e2 : tparity v + (1 + 1 + 1) = tparity v + 0 := by
        rw [add_zero]
        calc tparity v + (1 + 1 + 1) = tparity v + 1 + 1 + 1 := by ring
          _ = tparity v := this
      exact add_left_cancel e2
    exact absurd h4 (by decide)
  · intro u h3u hu
    have key : (if site b₀ w σ u = w then (1 : ℝ) else 0) + (if site b₀ w σ u = v then 1 else 0)
        < 1 := by
      have hs := Finset.single_le_sum (s := Finset.univ) (f := fun u : Node b₀ =>
        if 3 ≤ u.1.length then (if site b₀ w σ u.1 = w then (1 : ℝ) else 0)
          + (if site b₀ w σ u.1 = v then 1 else 0) else 0)
        (fun u _ => by split_ifs <;> norm_num) (Finset.mem_univ ⟨u, hu⟩)
      simp only [ite_eq_left h3u] at hs
      linarith
    constructor <;> intro hc <;> rw [ite_eq_left hc] at key
    · linarith [ite01 (site b₀ w σ u = v)]
    · linarith [ite01 (site b₀ w σ u = w)]
  · rintro ⟨h00, h01⟩
    have n0 := ite01 (site b₀ w σ [0] = v)
    simp only [ite_eq_left h00, ite_eq_left h01, mul_one, one_mul] at h
    linarith
  · intro hv i hc
    have n00 := ite01 (site b₀ w σ [0, 0] = w)
    have n01 := ite01 (site b₀ w σ [0, 1] = w)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [ite_eq_left hc, ite_eq_left hv, mul_one] at h
      linarith [mul_nonneg n01 zero_le_one]
    · simp only [ite_eq_left hc, ite_eq_left hv, mul_one, one_mul] at h
      linarith

private lemma avg_bad (hd : 0 < d) (hn : 1 ≤ n) (hb : 2 ≤ b₀) (e : Fin d × Bool)
    (hv : v = tstep w e) :
    avg (bad v w b₀) ≤ (10 * Fintype.card (Node b₀) + 3) * (1 / (2 * (d : ℝ))) ^ 2 := by
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, hd⟩, true)⟩
  have hfar : avg (fun σ : Steps d (b₀ + 1) => ∑ u : Node b₀, if 3 ≤ u.1.length then
      (if site b₀ w σ u.1 = w then (1 : ℝ) else 0) + (if site b₀ w σ u.1 = v then 1 else 0)
      else 0) ≤ Fintype.card (Node b₀) * (10 * (1 / (2 * (d : ℝ))) ^ 2) := by
    rw [avg_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h : 3 ≤ u.1.length
    · simp only [ite_eq_left h]
      rw [avg_add]
      have h5 (x : Torus d n) := avg_addrSite_le (b := b₀ + 1) hd hn w u.1 h
        (u.2.trans (Nat.le_succ _)) x
      refine (add_le_add (h5 w) (h5 v)).trans (le_of_eq ?_)
      ring
    · simp only [ite_eq_right h]
      rw [avg_const]
      positivity
  have h1 := avg_both (w := w) hd hn hb
  have h2 := avg_back (w := w) hd hn hb e 0
  have h3 := avg_back (w := w) hd hn hb e 1
  rw [← hv] at h2 h3
  unfold bad
  rw [avg_add, avg_add, avg_add, h1, h2, h3]
  refine (add_le_add (add_le_add (add_le_add hfar le_rfl) le_rfl) le_rfl).trans (le_of_eq ?_)
  ring

open scoped Classical in
private lemma avg_chi (hd : 0 < d) (hn : 1 ≤ n) (hb : 2 ≤ b₀) (e : Fin d × Bool)
    (hv : v = tstep w e) (i : Fin 2) :
    avg (fun σ : Steps d (b₀ + 1) => chi v w σ i) = 1 / (2 * d) - 1 / (2 * d) / (2 * d) := by
  have h : (fun σ : Steps d (b₀ + 1) => chi v w σ i)
      = fun σ => (if site b₀ w σ [0, i] = w then (1 : ℝ) else 0)
        - (if site b₀ w σ [0, i] = w then (1 : ℝ) else 0)
          * if site b₀ w σ [0] = v then (1 : ℝ) else 0 := by
    funext σ
    unfold chi
    by_cases h1 : site b₀ w σ [0] = v <;> by_cases h2 : site b₀ w σ [0, i] = w <;> simp [h1, h2]
  rw [h, avg_sub, avg_return hd hn hb, hv, avg_back hd hn hb]

end Main

/-- The terminal coefficient of the second release, `w` next to `v`. -/
theorem AdjSecondPiece_holds : AdjSecondPiece := by
  intro held lam hlam b₀ hb p₀ hp₀
  classical
  have hs := sOf_mem hlam
  set K : ℝ := 10 * Fintype.card (Node b₀) + 3 with hK
  set m := min (sOf lam) (1 - sOf lam) with hm
  have hm0 : 0 < m := lt_min hs.1 (by linarith [hs.2])
  refine ⟨7 + 6 * K, ⌈1 / m⌉₊ + 1, fun d hd => ⟨1, fun n hn z p hz hp v e => ?_⟩⟩
  dsimp only
  have hd0 : 0 < d := by omega
  have hb2 : 2 ≤ b₀ := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set τ := tauOf d with hτ
  have hτ' : τ = 1 / (2 * (d : ℝ)) := rfl
  have hτ0 : 0 < τ := by rw [hτ']; positivity
  have hτ1 : τ ≤ 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    rw [hτ', div_le_one (by positivity)]
    linarith
  have h2τ : 2 * τ ≤ m := by
    have h1 : 1 / m ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1 / m⌉₊ ≤ d by omega))
    rw [div_le_iff₀ hm0] at h1
    have h2 : 2 * τ = 1 / (d : ℝ) := by rw [hτ']; field_simp
    rw [h2, div_le_iff₀ hdR, mul_comm]
    exact h1
  set s := sOf lam with hsd
  set r := s + z * τ with hrd
  have hz' := abs_le.1 hz
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : |z * τ| ≤ m := by
      rw [abs_mul, abs_of_pos hτ0]
      exact (mul_le_mul_of_nonneg_right hz hτ0.le).trans h2τ
    have h2 := abs_le.1 h1
    have h3 : m ≤ s := min_le_left _ _
    have h4 : m ≤ 1 - s := min_le_right _ _
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hp0 : 0 ≤ p := hp₀.le.trans hp.1
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp0, hp.2⟩
  have hpc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp.2.le⟩
  set w := tstep v e with hw
  have hwv : w ≠ v := by
    intro h
    have := congrArg tparity h
    rw [hw, tparity_tstep] at this
    exact one_ne_zero (add_left_cancel (this.trans (add_zero _).symm))
  have hvw : v = tstep w (e.1, !e.2) := by rw [hw, tstep_back]
  have : IsProbabilityMeasure (lawT d n lam r p) :=
    TruncErr.isProbabilityMeasure_lawT hd0 hlam hr
  -- the two integrals as averages over the directions
  set Occ : (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → Prop :=
    fun q => occW (q (Fin.last b₀)).1 w = true with hOcc
  set Dlv : (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → Prop :=
    fun q => ∃ k : Fin (b₀ + 1), k.val < b₀ ∧ v ∈ (q k).2 with hDlv
  set μ := lawT d n lam r p with hμ
  have hdlv (κ : KEnvV (Torus d n) d) (E : Finset (Torus d n)) :
      dlv κ {v} w E b₀ v ↔ Dlv (relSeen b₀ κ {v} E w) := by
    simp only [hDlv, dlv, relSeen]
    constructor
    · rintro ⟨k, hk, h⟩
      exact ⟨⟨k, by omega⟩, hk, h⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨k.val, hk, h⟩
  have hmeas (E : Finset (Torus d n))
      (Q : (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → Prop) :
      MeasurableSet {κ : KEnvV (Torus d n) d | Q (relSeen b₀ κ {v} E w)} :=
    measurableSet_relSeen b₀ {v} E w fun _ q => Q q
  have hint (A : Set (KEnvV (Torus d n) d)) (hA : MeasurableSet A) :
      Integrable (A.indicator (1 : KEnvV (Torus d n) d → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have I1 : ∫ κ, G1 r b₀ {v} {v} {w} w {v, w} κ ∂μ
      = μ.real {κ | Occ (relSeen b₀ κ {v} {v, w} w)} - r := by
    have h (κ : KEnvV (Torus d n) d) : G1 r b₀ {v} {v} {w} w {v, w} κ
        = {κ | Occ (relSeen b₀ κ {v} {v, w} w)}.indicator (1 : KEnvV (Torus d n) d → ℝ) κ - r := by
      unfold G1
      rw [ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)),
        Finset.prod_singleton, Finset.prod_singleton,
        ite_eq_left (Or.inl (Finset.mem_insert_self _ _)), one_mul]
      refine congrArg (· - r) ?_
      rw [Set.indicator_apply]
      rfl
    simp only [h]
    rw [integral_sub (hint _ (hmeas _ _)) (integrable_const r),
      integral_indicator_one (hmeas _ _), integral_const, probReal_univ, one_smul]
  have I2 : ∫ κ, G1 r b₀ {v} {v} {w} w {w} κ ∂μ
      = μ.real {κ | Dlv (relSeen b₀ κ {v} {w} w) ∧ Occ (relSeen b₀ κ {v} {w} w)}
        - r * μ.real {κ | Dlv (relSeen b₀ κ {v} {w} w)} := by
    have h (κ : KEnvV (Torus d n) d) : G1 r b₀ {v} {v} {w} w {w} κ
        = {κ | Dlv (relSeen b₀ κ {v} {w} w) ∧ Occ (relSeen b₀ κ {v} {w} w)}.indicator
              (1 : KEnvV (Torus d n) d → ℝ) κ
          - r * {κ | Dlv (relSeen b₀ κ {v} {w} w)}.indicator (1 : KEnvV (Torus d n) d → ℝ) κ := by
      have hv : v ∉ ({w} : Finset (Torus d n)) := by simpa using hwv.symm
      unfold G1
      rw [ite_eq_left (Finset.mem_singleton_self w), Finset.prod_singleton, Finset.prod_singleton]
      simp only [hv, false_or, hdlv, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      have ho : occW (relE κ {v} w {w} b₀).1.1 w = true ↔ Occ (relSeen b₀ κ {v} {w} w) := Iff.rfl
      simp only [ho]
      by_cases h1 : Dlv (relSeen b₀ κ {v} {w} w) <;>
        by_cases h2 : Occ (relSeen b₀ κ {v} {w} w) <;> simp [h1, h2]
    simp only [h]
    have hA := hmeas {w} fun q => Dlv q ∧ Occ q
    have hB := hmeas {w} Dlv
    rw [integral_sub (hint _ hA) ((hint _ hB).const_mul r), integral_const_mul,
      integral_indicator_one hA, integral_indicator_one hB]
  have T1 := measureReal_relSeen held b₀ hd0 hlam hr hp' {v} {v, w} w (by simpa using hwv)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    (by rw [Finset.pair_comm]) (fun _ q => Occ q)
  have T3 := measureReal_relSeen held b₀ hd0 hlam hr hp' {v} {w} w (by simpa using hwv)
    (Finset.mem_singleton_self w) (by simp) (fun _ q => Dlv q)
  have T4 := measureReal_relSeen held b₀ hd0 hlam hr hp' {v} {w} w (by simpa using hwv)
    (Finset.mem_singleton_self w) (by simp) (fun _ q => Dlv q ∧ Occ q)
  set P1 : Steps d (b₀ + 1) → ℝ := fun σ =>
    (treeBits d n (b₀ + 1) lam r p).real (occE v w b₀ σ {v, w}) with hP1
  set P3 : Steps d (b₀ + 1) → ℝ := fun σ =>
    (treeBits d n (b₀ + 1) lam r p).real (dlvE v w b₀ σ {w}) with hP3
  set P4 : Steps d (b₀ + 1) → ℝ := fun σ =>
    (treeBits d n (b₀ + 1) lam r p).real (dlvE v w b₀ σ {w} ∩ occE v w b₀ σ {w}) with hP4
  have key : adj2 lam r p b₀ v w {w} = (avg P1 - r) - (avg P4 - r * avg P3) := by
    rw [adj2_eq lam r p b₀ v w hwv, ← hμ, I1, I2]
    exact congrArg₂ (· - ·) (congrArg (· - r) T1)
      (congrArg₂ (· - ·) T4 (congrArg (r * ·) T3))
  -- the model values
  set A0 := (1 - s) * p ^ 2 * s * (1 - s + r * s) with hA0
  set A1 := (1 - s) * p ^ 2 * s * (r * (1 - s)) with hA1
  set M1 : Steps d (b₀ + 1) → ℝ := fun σ => s + chi v w σ 0 * A0 + chi v w σ 1 * A1 with hM1
  set M3 : Steps d (b₀ + 1) → ℝ := fun σ =>
    if site b₀ w σ [0] = v then (1 - s) * p else 0 with hM3
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, hd0⟩, true)⟩
  have aM1 : avg M1 = s + (τ - τ * τ) * (A0 + A1) := by
    rw [hM1]
    have h : (fun σ : Steps d (b₀ + 1) => s + chi v w σ 0 * A0 + chi v w σ 1 * A1)
        = fun σ => s + A0 * chi v w σ 0 + A1 * chi v w σ 1 := by
      funext σ
      ring
    rw [h, avg_add, avg_add, avg_const, avg_const_mul, avg_const_mul,
      avg_chi hd0 hn hb2 _ hvw, avg_chi hd0 hn hb2 _ hvw, hτ']
    ring
  have aM3 : avg M3 = τ * ((1 - s) * p) := by
    have h : M3 = fun σ => (1 - s) * p * if site b₀ w σ [0] = v then (1 : ℝ) else 0 := by
      funext σ
      rw [hM3]
      dsimp only
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]
    have h1 := avg_first (b₀ := b₀) (w := w) hd0 hn (e.1, !e.2)
    rw [← hvw] at h1
    rw [h, avg_const_mul, h1, hτ', mul_comm]
  -- the errors come from the bad directions
  have hτ2 : (1 / (2 * (d : ℝ))) ^ 2 = τ ^ 2 := by rw [hτ']
  have abad : avg (bad v w b₀) ≤ K * τ ^ 2 := by
    rw [← hτ2, hK]
    exact avg_bad hd0 hn hb2 _ hvw
  have err (F G : Steps d (b₀ + 1) → ℝ) (c : ℝ) (hc : 0 ≤ c) (h1 : ∀ σ, |F σ - G σ| ≤ c)
      (h2 : ∀ σ, Good (site b₀ w σ) v w b₀ → F σ = G σ) :
      |avg F - avg G| ≤ c * (K * τ ^ 2) := by
    rw [← avg_sub]
    refine (abs_avg_le _).trans ((avg_mono (G := fun σ => c * bad v w b₀ σ) fun σ => ?_).trans ?_)
    · rcases lt_or_ge (bad v w b₀ σ) 1 with h | h
      · rw [h2 σ (good_of_bad hb2 e hw σ h), sub_self, abs_zero]
        exact mul_nonneg hc (bad_nonneg σ)
      · exact (h1 σ).trans (le_mul_of_one_le_right hc h)
    · rw [avg_const_mul]
      exact mul_le_mul_of_nonneg_left abad hc
  have hprob := treeBits_prob (d := d) (n := n) (b := b₀ + 1) (r := r) (p := p) hlam
  have h01 (S : Set ((Torus d n → Bool) × (Node (b₀ + 1) → NodeDatum))) :
      0 ≤ (treeBits d n (b₀ + 1) lam r p).real S ∧ (treeBits d n (b₀ + 1) lam r p).real S ≤ 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hs01 : 0 ≤ s ∧ s ≤ 1 := ⟨hs.1.le, hs.2.le⟩
  have hu01 : 0 ≤ 1 - s ∧ 1 - s ≤ 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0 hpc.2
  have hsup : (1 - s) * p ^ 2 * s ≤ 1 :=
    le_one_mul' (le_one_mul' hu01.2 (sq_nonneg p) hp2) hs01.1 hs01.2
  have hsup0 : 0 ≤ (1 - s) * p ^ 2 * s :=
    mul_nonneg (mul_nonneg hu01.1 (sq_nonneg p)) hs01.1
  have hA0' : 0 ≤ A0 ∧ A0 ≤ 1 := by
    have h1 : 0 ≤ 1 - s + r * s := add_nonneg hu01.1 (mul_nonneg hr.1 hs01.1)
    have h2 : 1 - s + r * s ≤ 1 := by
      have := mul_le_of_le_one_left hs01.1 hr.2
      linarith
    exact ⟨mul_nonneg hsup0 h1, le_one_mul' hsup h1 h2⟩
  have hA1' : 0 ≤ A1 ∧ A1 ≤ 1 := by
    have h1 : 0 ≤ r * (1 - s) := mul_nonneg hr.1 hu01.1
    have h2 : r * (1 - s) ≤ 1 := le_one_mul' hr.2 hu01.1 hu01.2
    exact ⟨mul_nonneg hsup0 h1, le_one_mul' hsup h1 h2⟩
  have hchi (σ : Steps d (b₀ + 1)) (i : Fin 2) : 0 ≤ chi v w σ i ∧ chi v w σ i ≤ 1 := by
    unfold chi
    split_ifs <;> norm_num
  have e1 : |avg P1 - avg M1| ≤ 3 * (K * τ ^ 2) := by
    refine err P1 M1 3 (by norm_num) (fun σ => ?_) (fun σ hg => ?_)
    · have h1 := h01 (occE v w b₀ σ {v, w})
      have h2 : 0 ≤ M1 σ ∧ M1 σ ≤ 3 := by
        have a := mul_nonneg (hchi σ 0).1 hA0'.1
        have b := mul_nonneg (hchi σ 1).1 hA1'.1
        have c := le_one_mul' (hchi σ 0).2 hA0'.1 hA0'.2
        have d := le_one_mul' (hchi σ 1).2 hA1'.1 hA1'.2
        rw [hM1]
        exact ⟨by linarith [hs01.1], by linarith [hs01.2]⟩
      rw [abs_le]
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    · exact occ_real hb2 hwv hlam hpc hr σ hg
  have e3 : |avg P3 - avg M3| ≤ 2 * (K * τ ^ 2) := by
    refine err P3 M3 2 (by norm_num) (fun σ => ?_) (fun σ hg => ?_)
    · have h1 := h01 (dlvE v w b₀ σ {w})
      have h2 : 0 ≤ M3 σ ∧ M3 σ ≤ 1 := by
        rw [hM3]
        dsimp only
        split_ifs
        · exact ⟨mul_nonneg hu01.1 hp0, le_one_mul' hu01.2 hp0 hpc.2⟩
        · norm_num
      rw [abs_le]
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    · exact dlv_real hb2 hlam hpc σ hg {w}
  have e4 : |avg P4| ≤ 1 * (K * τ ^ 2) := by
    have h := err P4 (fun _ => 0) 1 zero_le_one (fun σ => ?_) (fun σ hg => ?_)
    · simpa [avg_const] using h
    · have h1 := h01 (dlvE v w b₀ σ {w} ∩ occE v w b₀ σ {w})
      rw [sub_zero, abs_of_nonneg h1.1]
      exact h1.2
    · have h : dlvE v w b₀ σ {w} ∩ occE v w b₀ σ {w} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z hz => ?_
        obtain ⟨hD, hO⟩ := hz
        have h1 := (dlv_iff hg hb2).1 hD
        have h2 := (occ_iff hg hb2 hwv (by simp)).1 hO
        rcases h2 with h2 | h2
        · exact Bool.false_ne_true (h1.1.symm.trans h2)
        · exact h2.2.2.1 h1.2.2
      rw [hP4]
      simp [h]
  -- assembly
  set E1 := avg P1 - avg M1 with hE1
  set E3 := avg P3 - avg M3 with hE3
  have hfin : adj2 lam r p b₀ v w {w}
        - τ * (-z + s * uOf lam * p + s * uOf lam * p ^ 2)
      = s * (1 - s) * p ^ 2 * ((z - 1) * τ ^ 2 - z * τ ^ 3) + z * ((1 - s) * p) * τ ^ 2
        + E1 - avg P4 + r * E3 := by
    have h1 : avg P1 = avg M1 + E1 := by rw [hE1]; ring
    have h3 : avg P3 = avg M3 + E3 := by rw [hE3]; ring
    have hu : uOf lam = 1 - s := rfl
    rw [key, h1, h3, aM1, aM3, hu, hA0, hA1, hrd]
    ring
  rw [hfin]
  have t1 : |s * (1 - s) * p ^ 2 * ((z - 1) * τ ^ 2 - z * τ ^ 3)| ≤ 5 * τ ^ 2 := by
    have h1 : |s * (1 - s) * p ^ 2| ≤ 1 := by
      have e : s * (1 - s) * p ^ 2 = (1 - s) * p ^ 2 * s := by ring
      rw [e, abs_of_nonneg hsup0]
      exact hsup
    have h2 : |(z - 1) * τ ^ 2 - z * τ ^ 3| ≤ 5 * τ ^ 2 := by
      have h3 : |z - 1| ≤ 3 := abs_le.2 ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
      have h4 : τ ^ 3 ≤ τ ^ 2 := pow_le_pow_of_le_one hτ0.le hτ1 (by norm_num)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg τ), abs_of_nonneg (pow_nonneg hτ0.le 3)]
      have := mul_le_mul_of_nonneg_right h3 (sq_nonneg τ)
      have := mul_le_mul hz h4 (pow_nonneg hτ0.le 3) zero_le_two
      linarith
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have t2 : |z * ((1 - s) * p) * τ ^ 2| ≤ 2 * τ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hu01.1 hp0), abs_of_nonneg (sq_nonneg τ)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg τ)
    exact (mul_le_of_le_one_right (abs_nonneg z) (le_one_mul' hu01.2 hp0 hpc.2)).trans hz
  have t3 : |r * E3| ≤ 2 * (K * τ ^ 2) := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans e3
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) e1)) le_rfl)) t3).trans ?_
  linarith [e4]

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.AdjSecondPiece_holds
