/-
An input which visits neither endpoint and loses at most the sites lost by the sweep from the left and
by the sweep from the right (l.476-545 of the text).
-/
import ExtremalInterval.Pieces
import ArwDensity.Conservation

namespace ArwExtremal

open ArwDensity ArwMonotonicity

/-! ### Reflected stacks -/

private lemma flip_none (a : Instr 1) : flipI a = none ↔ a = none := by
  cases a <;> simp [flipI]

private lemma flip_left (a : Instr 1) : flipI a = some (0, false) ↔ a = some (0, true) := by
  rcases a with _ | ⟨i, b⟩
  · simp [flipI]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    cases b <;> simp [flipI]

private lemma flip_right (a : Instr 1) : flipI a = some (0, true) ↔ a = some (0, false) := by
  rcases a with _ | ⟨i, b⟩
  · simp [flipI]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    cases b <;> simp [flipI]

private lemma lefts_flip (σ : ℕ → Instr 1) (k : ℕ) : lefts (flipI ∘ σ) k = rights σ k := by
  simp only [lefts, rights, Function.comp_apply, flip_left]

private lemma rights_flip (σ : ℕ → Instr 1) (k : ℕ) : rights (flipI ∘ σ) k = lefts σ k := by
  simp only [lefts, rights, Function.comp_apply, flip_right]

private lemma sl_flip (σ : ℕ → Instr 1) (k : ℕ) : sl (flipI ∘ σ) k = sl σ k := by
  simp only [sl, Function.comp_apply, flip_none]

private lemma rich_flip {σ : ℕ → Instr 1} (h : Rich σ) : Rich (flipI ∘ σ) :=
  ⟨fun m => by simpa only [lefts_flip] using h.2 m,
    fun m => by simpa only [rights_flip] using h.1 m⟩

private lemma inner_refl (n : ℕ) (I : Instrs) (j k : ℕ) (h : j + k + 3 = n) :
    innerStacks (reflI n I) k = flipI ∘ innerStacks I j := by
  funext i
  have h0 : (n : ℤ) - 1 - site ((k : ℤ) + 1) 0 = (j : ℤ) + 1 := by
    simp only [site]
    omega
  simp only [innerStacks, reflI, Function.comp_apply, h0]

/-! ### One sweep -/

/-- The quota of the sweep at the site `j` of the stacks `τ`. -/
private noncomputable def qu (τ : ℕ → ℕ → Instr 1) (j : ℕ) : ℕ :=
  pickH (τ j) (sweep τ j).1 (sweep τ j).2

private lemma rights_mono (σ : ℕ → Instr 1) : Monotone (rights σ) := fun _ _ h =>
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma lefts_mono (σ : ℕ → Instr 1) : Monotone (lefts σ) := fun _ _ h =>
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma sweep_first (hspec : SweepSpecClaim) (τ : ℕ → ℕ → Instr 1) (hτ : ∀ j, Rich (τ j)) :
    lefts (τ 0) (qu τ 0) = 0 := by
  have h := (hspec τ hτ 0).2.1
  simpa [sweep, qu] using h

/-- The particles which come from the two neighbours are at most those which leave or stay. -/
private lemma sweep_ineq (hspec : SweepSpecClaim) (τ : ℕ → ℕ → Instr 1) (hτ : ∀ j, Rich (τ j))
    (j : ℕ) : (sweep τ j).1 + lefts (τ (j + 1)) (qu τ (j + 1))
      ≤ lefts (τ j) (qu τ j) + rights (τ j) (qu τ j) + sl (τ j) (qu τ j) := by
  have h1 : (sweep τ (j + 1)).2 + (sweep τ j).1 = lefts (τ j) (qu τ j) + sl (τ j) (qu τ j) :=
    (hspec τ hτ j).2.2.1
  have h2 : lefts (τ (j + 1)) (qu τ (j + 1)) ≤ (sweep τ (j + 1)).1 + (sweep τ (j + 1)).2 :=
    (hspec τ hτ (j + 1)).2.1
  have h3 : (sweep τ (j + 1)).1 = rights (τ j) (qu τ j) := rfl
  omega

/-! ### Sites of the interval -/

private lemma eq_site (x : Site 1) : x = site (x 0) := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

private lemma mem_cube_iff (n : ℕ) (x : Site 1) : x ∈ cube 1 n ↔ 0 ≤ x 0 ∧ x 0 < n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico]
  exact ⟨fun h => h 0, fun h i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h⟩

private lemma nbr_site (x : Site 1) (p : Fin 1 × Bool) :
    nbr x p = site (x 0 + if p.2 then 1 else -1) := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨k, b⟩ := p
  obtain rfl : k = 0 := Subsingleton.elim _ _
  simp [nbr, site]

private lemma arrivals_eq (I : Instrs) (H : Site 1 → ℕ) (x : Site 1) :
    arrivals I H x = lefts (I (site (x 0 + 1))) (H (site (x 0 + 1)))
      + rights (I (site (x 0 - 1))) (H (site (x 0 - 1))) := by
  have himg : Finset.univ.image (nbr x) = {site (x 0 + 1), site (x 0 - 1)} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, nbr_site]
    constructor
    · rintro ⟨⟨i, b⟩, rfl⟩
      cases b <;> simp [sub_eq_add_neg]
    · rintro (rfl | rfl)
      · exact ⟨(0, true), by simp⟩
      · exact ⟨(0, false), by simp [sub_eq_add_neg]⟩
  have hne : site (x 0 + 1) ≠ site (x 0 - 1) := fun h => by
    have := congrFun h 0
    simp only [site] at this
    omega
  have hL : ∀ k, jumpsTo 1 (0, I) (site (x 0 + 1)) x k = lefts (I (site (x 0 + 1))) k := by
    intro k
    unfold jumpsTo lefts
    congr 1
    apply Finset.filter_congr
    intro j _
    constructor
    · rintro ⟨⟨i, b⟩, h1, h2⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      cases b
      · exact h1
      · have := congrFun h2 0
        rw [nbr_site] at this
        simp only [site, ite_true] at this
        omega
    · intro h1
      refine ⟨(0, false), h1, ?_⟩
      rw [nbr_site]
      refine (congrArg site ?_).trans (eq_site x).symm
      simp [site]
  have hR : ∀ k, jumpsTo 1 (0, I) (site (x 0 - 1)) x k = rights (I (site (x 0 - 1))) k := by
    intro k
    unfold jumpsTo rights
    congr 1
    apply Finset.filter_congr
    intro j _
    constructor
    · rintro ⟨⟨i, b⟩, h1, h2⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      cases b
      · have := congrFun h2 0
        rw [nbr_site] at this
        simp only [site, Bool.false_eq_true, ite_false] at this
        omega
      · exact h1
    · intro h1
      refine ⟨(0, true), h1, ?_⟩
      rw [nbr_site]
      refine (congrArg site ?_).trans (eq_site x).symm
      simp [site]
  rw [arrivals, himg, Finset.sum_pair hne, hL, hR]

private lemma jumpsOut_split (I : Instrs) (z : Site 1 → ℕ) (x : Site 1) (k : ℕ) :
    jumpsOut 1 (z, I) x k = lefts (I x) k + rights (I x) k := by
  unfold jumpsOut lefts rights
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1
    apply Finset.filter_congr
    intro j _
    show I x j ≠ none ↔ _
    rcases I x j with _ | ⟨i, b⟩
    · simp
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      cases b <;> simp
  · apply Finset.disjoint_filter.2
    intro j _ h1 h2
    rw [h1] at h2
    simp at h2

/-! ### The input -/

/-- With no particle no site is visited. -/
private lemma not_visits_zero (V : Finset (Site 1)) (I : Instrs) (x : Site 1) :
    ¬ Visits V I 0 x := by
  rintro ⟨l, hl, ha⟩
  cases l with
  | nil => exact absurd ha (by simp [runList, actives])
  | cons a l => exact absurd (hl 0 (by simp)).2 (by simp [runList, actives])

theorem pDesign_holds : pDesign := by
  intro hquota hspec n I hrich
  classical
  rcases Nat.lt_or_ge n 3 with hn | hn
  · exact ⟨0, fun _ _ => rfl, ⟨not_visits_zero _ _ _, not_visits_zero _ _ _⟩, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  -- the two sweeps
  set S : ℕ → ℕ → Instr 1 := innerStacks I with hS
  set T : ℕ → ℕ → Instr 1 := innerStacks (reflI (m + 2) I) with hT
  have hSr : ∀ j, Rich (S j) := fun j => hrich _
  have hTr : ∀ k, Rich (T k) := fun k => rich_flip (hrich _)
  have hTS : ∀ j k, j + k + 1 = m → T k = flipI ∘ S j := fun j k h =>
    inner_refl (m + 2) I j k (by omega)
  -- the smaller of the two quotas
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ,
      g = fun j => if j < m then min (qu S j) (qu T (m - 1 - j)) else 0 := ⟨_, rfl⟩
  have hg0 : ∀ j, m ≤ j → g j = 0 := fun j hj => by rw [hg]; exact ite_eq_right (by omega)
  have hgS : ∀ j, g j ≤ qu S j := fun j => by
    rw [hg]
    dsimp only
    split_ifs
    · exact min_le_left _ _
    · exact Nat.zero_le _
  have hgT : ∀ j k, j + k + 1 = m → g j ≤ qu T k := fun j k h => by
    have hk : m - 1 - j = k := by omega
    rw [hg]
    dsimp only
    rw [ite_eq_left (by omega), hk]
    exact min_le_right _ _
  have hgc : ∀ j, j < m → g j = qu S j ∨ g j = qu T (m - 1 - j) := fun j hj => by
    rw [hg]
    dsimp only
    rw [ite_eq_left hj]
    rcases le_total (qu S j) (qu T (m - 1 - j)) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℕ → ℕ, Lc = fun j => lefts (S j) (g j) := ⟨_, rfl⟩
  obtain ⟨Rc, hRc⟩ : ∃ Rc : ℕ → ℕ, Rc = fun j => rights (S j) (g j) := ⟨_, rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ Ec : ℕ → ℕ, Ec = fun j => sl (S j) (g j) := ⟨_, rfl⟩
  obtain ⟨Ac, hAc⟩ : ∃ Ac : ℕ → ℕ,
      Ac = fun j => (if j = 0 then 0 else Rc (j - 1)) + Lc (j + 1) := ⟨_, rfl⟩
  have hLg : ∀ j, lefts (S j) (g j) = Lc j := fun j => by rw [hLc]
  have hRg : ∀ j, rights (S j) (g j) = Rc j := fun j => by rw [hRc]
  have hLc0 : Lc 0 = 0 := by
    have h := lefts_mono (S 0) (hgS 0)
    rw [sweep_first hspec S hSr, hLg] at h
    omega
  have hLcm : Lc m = 0 := by rw [← hLg, hg0 m le_rfl]; simp [lefts]
  have hLcm1 : Lc (m + 1) = 0 := by rw [← hLg, hg0 (m + 1) (by omega)]; simp [lefts]
  have hRcm : Rc (m - 1) = 0 := by
    have h := rights_mono (S (m - 1)) (hgT (m - 1) 0 (by omega))
    rw [← lefts_flip (S (m - 1)) (qu T 0), ← hTS (m - 1) 0 (by omega), sweep_first hspec T hTr,
      hRg] at h
    omega
  have hineq : ∀ j, j < m → Ac j ≤ Lc j + Rc j + Ec j := by
    intro j hj
    rw [hAc, hLc, hRc, hEc]
    dsimp only
    rcases hgc j hj with h | h
    · have h1 : (if j = 0 then 0 else rights (S (j - 1)) (g (j - 1))) ≤ (sweep S j).1 := by
        cases j with
        | zero => simp
        | succ i => simpa [sweep, qu] using rights_mono (S i) (hgS i)
      have h2 := lefts_mono (S (j + 1)) (hgS (j + 1))
      have h3 := sweep_ineq hspec S hSr j
      rw [← h] at h3
      omega
    · obtain ⟨k, hk⟩ : ∃ k, k = m - 1 - j := ⟨_, rfl⟩
      rw [← hk] at h
      have hjk : j + k + 1 = m := by omega
      have h3 := sweep_ineq hspec T hTr k
      rw [← h, hTS j k hjk, lefts_flip, rights_flip, sl_flip] at h3
      have h1 : lefts (S (j + 1)) (g (j + 1)) ≤ (sweep T k).1 := by
        cases k with
        | zero =>
          rw [hg0 (j + 1) (by omega)]
          simp [lefts]
        | succ i =>
          have e : rights (T i) (g (j + 1)) = lefts (S (j + 1)) (g (j + 1)) := by
            rw [hTS (j + 1) i (by omega), rights_flip]
          rw [← e]
          exact rights_mono (T i) (hgT (j + 1) i (by omega))
      have h2 : (if j = 0 then 0 else rights (S (j - 1)) (g (j - 1)))
          ≤ lefts (T (k + 1)) (qu T (k + 1)) := by
        cases j with
        | zero => simp
        | succ i =>
          have := lefts_mono (T (k + 1)) (hgT i (k + 1) (by omega))
          rw [hTS i (k + 1) (by omega), lefts_flip] at this
          rw [hTS i (k + 1) (by omega)]
          simpa using this
      omega
  -- the input
  obtain ⟨H, hH⟩ : ∃ H : Site 1 → ℕ,
      H = fun x => if 0 < x 0 then g ((x 0).toNat - 1) else 0 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Site 1 → ℕ, z = fun x =>
      if 0 < x 0 ∧ x 0 ≤ (m : ℤ) then
        Lc ((x 0).toNat - 1) + Rc ((x 0).toNat - 1) + Ec ((x 0).toNat - 1) - Ac ((x 0).toNat - 1)
      else 0 := ⟨_, rfl⟩
  have hHs : ∀ (t : ℤ) (k : ℕ), t = k + 1 → H (site t) = g k := by
    intro t k ht
    rw [hH]
    show (if 0 < t then g (t.toNat - 1) else 0) = g k
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  have hH0 : ∀ t : ℤ, t ≤ 0 → H (site t) = 0 := by
    intro t ht
    rw [hH]
    show (if 0 < t then g (t.toNat - 1) else 0) = 0
    exact ite_eq_right (by omega)
  have hsite : ∀ (k : ℕ) (t : ℤ), t = k + 1 → I (site t) = S k := by
    intro k t ht
    rw [ht, hS]
    rfl
  have hL' : ∀ (t : ℤ) (k : ℕ), t = k + 1 → lefts (I (site t)) (H (site t)) = Lc k := by
    intro t k ht
    rw [hHs t k ht, hsite k t ht, hLg]
  have hR' : ∀ (t : ℤ) (k : ℕ), t = k + 1 → rights (I (site t)) (H (site t)) = Rc k := by
    intro t k ht
    rw [hHs t k ht, hsite k t ht, hRg]
  have hin : ∀ j, j < m → z (site ((j : ℤ) + 1)) + Ac j = Lc j + Rc j + Ec j := by
    intro j hj
    have h := hineq j hj
    have e : ((j : ℤ) + 1).toNat - 1 = j := by omega
    rw [hz]
    show (if 0 < (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ (m : ℤ) then
        Lc (((j : ℤ) + 1).toNat - 1) + Rc (((j : ℤ) + 1).toNat - 1) + Ec (((j : ℤ) + 1).toNat - 1)
          - Ac (((j : ℤ) + 1).toNat - 1) else 0) + Ac j = Lc j + Rc j + Ec j
    rw [ite_eq_left (by omega), e]
    omega
  have hquo : ∀ x ∈ cube 1 (m + 2),
      z x + arrivals I H x ≤ jumpsOut 1 (z, I) x (H x) + asleep I H x := by
    intro x hx
    rw [mem_cube_iff] at hx
    rw [eq_site x, arrivals_eq, jumpsOut_split]
    change _ ≤ _ + sl (I (site (x 0))) (H (site (x 0)))
    have hx0 : (site (x 0)) 0 = x 0 := rfl
    rw [hx0]
    obtain ⟨t, ht⟩ : ∃ t, x 0 = t := ⟨_, rfl⟩
    rw [ht] at hx ⊢
    have hzt : ¬ (0 < t ∧ t ≤ (m : ℤ)) → z (site t) = 0 := fun h => by
      rw [hz]
      exact ite_eq_right h
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · rw [hzt (by omega), hL' (t + 1) 0 (by omega), hLc0, hH0 (t - 1) (by omega)]
      simp [rights]
    rcases lt_or_ge (m : ℤ) t with htm | htm
    · rw [hzt (by omega), hL' (t + 1) (m + 1) (by omega), hLcm1,
        hR' (t - 1) (m - 1) (by omega), hRcm]
      omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, t = j + 1 := ⟨(t - 1).toNat, by omega⟩
    have hjm : j < m := by omega
    have h1 : z (site t) + Ac j = Lc j + Rc j + Ec j := by rw [hj]; exact hin j hjm
    have h2 : lefts (I (site (t + 1))) (H (site (t + 1))) = Lc (j + 1) :=
      hL' _ _ (by omega)
    have h3 : rights (I (site (t - 1))) (H (site (t - 1))) = if j = 0 then 0 else Rc (j - 1) := by
      split_ifs with h
      · rw [hH0 (t - 1) (by omega)]
        simp [rights]
      · exact hR' (t - 1) (j - 1) (by omega)
    have h4 : sl (I (site t)) (H (site t)) = Ec j := by
      rw [hHs t j hj, hsite j t hj, hEc]
    have h5 : Ac j = (if j = 0 then 0 else Rc (j - 1)) + Lc (j + 1) := by rw [hAc]
    rw [h2, h3, h4, hL' t j hj, hR' t j hj]
    omega
  -- the endpoints are not visited
  have hav : ∀ e ∈ cube 1 (m + 2), H e = 0 → ¬ Visits (cube 1 (m + 2)) I z e := by
    rintro e he h0 ⟨l, hl, ha⟩
    have hl' : Legal 1 (cube 1 (m + 2)) (z, I) (l ++ [e]) :=
      (legal_snoc _ _ _ _).2 ⟨hl, he, ha⟩
    have := hquota _ I z H hquo _ hl' e
    rw [h0, List.count_append, List.count_singleton_self] at this
    omega
  have hz_in : ∀ x, (0 < x 0 ∧ x 0 ≤ (m : ℤ) → False) → z x = 0 := fun x h => by
    rw [hz]
    exact ite_eq_right h
  refine ⟨z, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · refine hz_in x fun h => hx ?_
    rw [mem_cube_iff]
    omega
  · refine hav _ ?_ (hH0 0 le_rfl)
    rw [mem_cube_iff]
    simp only [site]
    omega
  · refine hav _ ?_ ?_
    · rw [mem_cube_iff]
      simp only [site]
      omega
    · rw [hHs _ m (by omega), hg0 m le_rfl]
  · -- the mass is the number of sites which keep a particle
    have hmass : mass (cube 1 (m + 2)) z = ∑ j ∈ Finset.range m, z (site ((j : ℤ) + 1)) := by
      have hinj : Set.InjOn (fun j : ℕ => site ((j : ℤ) + 1)) (Finset.range m) := by
        intro a _ b _ h
        have := congrFun h 0
        simp only [site] at this
        omega
      rw [mass, ← Finset.sum_image (f := z) hinj]
      symm
      apply Finset.sum_subset
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_range] at hj
        rw [mem_cube_iff]
        simp only [site]
        omega
      · intro x _ hx
        refine hz_in x fun h => hx (Finset.mem_image.2 ⟨(x 0 - 1).toNat, ?_, ?_⟩)
        · rw [Finset.mem_range]
          omega
        · refine (congrArg site ?_).trans (eq_site x).symm
          omega
    have hsum : ∑ j ∈ Finset.range m, z (site ((j : ℤ) + 1)) = ∑ j ∈ Finset.range m, Ec j := by
      have h1 : ∑ j ∈ Finset.range m, (z (site ((j : ℤ) + 1)) + Ac j)
          = ∑ j ∈ Finset.range m, (Lc j + Rc j + Ec j) :=
        Finset.sum_congr rfl fun j hj => hin j (Finset.mem_range.1 hj)
      have h2 : ∑ j ∈ Finset.range m, Lc (j + 1) = ∑ j ∈ Finset.range m, Lc j := by
        have a := Finset.sum_range_succ' Lc m
        have b := Finset.sum_range_succ Lc m
        omega
      have h3 : ∑ j ∈ Finset.range m, (if j = 0 then 0 else Rc (j - 1))
          = ∑ j ∈ Finset.range m, Rc j := by
        obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hk0 : Rc k = 0 := by
          have : m - 1 = k := by omega
          rw [this] at hRcm
          exact hRcm
        rw [hk, Finset.sum_range_succ' (fun j => if j = 0 then 0 else Rc (j - 1)),
          Finset.sum_range_succ Rc, hk0]
        simp
      have h4 : ∑ j ∈ Finset.range m, Ac j
          = ∑ j ∈ Finset.range m, Rc j + ∑ j ∈ Finset.range m, Lc j := by
        rw [hAc, Finset.sum_add_distrib, h2, h3]
      simp only [Finset.sum_add_distrib] at h1
      omega
    have hcount : m ≤ ∑ j ∈ Finset.range m, Ec j
        + ((Finset.range m).filter fun j => Ec j = 0).card := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      calc m = ∑ _j ∈ Finset.range m, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    have hzero : ((Finset.range m).filter fun j => Ec j = 0).card
        ≤ ((Finset.range m).filter (Lost I)).card
          + ((Finset.range m).filter (Lost (reflI (m + 2) I))).card := by
      have hsub : ((Finset.range m).filter fun j => Ec j = 0)
          ⊆ (Finset.range m).filter (Lost I)
            ∪ ((Finset.range m).filter (Lost (reflI (m + 2) I))).image (fun k => m - 1 - k) := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨hjm, h0⟩ := hj
        have h0' : sl (S j) (g j) = 0 := by rw [hEc] at h0; exact h0
        rw [Finset.mem_union]
        rcases hgc j hjm with h | h
        · left
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨hjm, ?_⟩
          rw [h] at h0'
          exact h0'
        · right
          refine Finset.mem_image.2 ⟨m - 1 - j, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          rw [h, ← sl_flip, ← hTS j (m - 1 - j) (by omega)] at h0'
          exact h0'
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      exact Nat.add_le_add_left Finset.card_image_le _
    have hm2 : m + 2 - 2 = m := by omega
    rw [hm2, hmass, hsum]
    omega

end ArwExtremal
