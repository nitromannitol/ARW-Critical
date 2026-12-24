/-
The walk read as a tree, in one environment whose tree is finite and has no repeated axis.

A vertex of the tree which comes later than another one has a coordinate in which only it is
moved, so the positions are distinct. The walk then reads at each position new stacks. Toppling
the positions one after the other, in the order of the vertices, gives a legal list which
stabilizes the lattice, so that least action shows that nothing else is visited.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.WalkMatch
import HighDimSeeded.Proofs.Shared.Stacks

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

namespace TreeWalk

variable {d : ℕ}

/-! ## The marks of the children of a processed vertex -/

section Walk

variable (κ : KEnv d) (ω' : Marks d)

/-- A step which processes the vertex `K`, as seen from its entry. -/
private lemma step_of_node (K : ℕ) (y : Site d) (l : List (Site d × Bool))
    (h : (walkAfter false κ ω' (K + 1)).node K = some (y, l)) :
    l = listW false κ (walkAfter false κ ω' K) y K := by
  have h0 : (walkAfter false κ ω' K).node K = none := walkAfter_node_none false κ ω' le_rfl
  rw [walkAfter_succ] at h
  rcases hi : intoW ω' (walkAfter false κ ω' K) K with _ | ⟨z, e, keep⟩
  · rw [walkStep_none false κ ω' _ _ hi] at h
    simp [h0] at h
  · by_cases hk : K = 0 ∨ keep = true
    · rw [walkStep_proc false κ ω' _ _ z e keep hi hk] at h
      simp only [procW, Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, h.1]
    · rw [walkStep_kill false κ ω' _ _ z e keep hi hk] at h
      simp [h0] at h

/-- At a site without a stored bit no jump has been used. -/
private lemma used_of_bit (K : ℕ) (y : Site d) :
    (walkAfter false κ ω' K).bit y = none → (walkAfter false κ ω' K).used y = 0 := by
  induction K with
  | zero => exact fun _ => rfl
  | succ K ih =>
    rw [walkAfter_succ]
    rcases hi : intoW ω' (walkAfter false κ ω' K) K with _ | ⟨z, e, keep⟩
    · rw [walkStep_none false κ ω' _ _ hi]
      exact ih
    · by_cases hk : K = 0 ∨ keep = true
      · rw [walkStep_proc false κ ω' _ _ z e keep hi hk]
        by_cases hy : y = z
        · subst hy
          simp [procW]
        · simpa [procW, Function.update_of_ne hy] using ih
      · rw [walkStep_kill false κ ω' _ _ z e keep hi hk]
        exact ih

/-- The mark of a child of a processed vertex has the step and the retention of its jump. -/
private lemma mark_child (K c : ℕ) (hc : c < 2) (y : Site d) (l : List (Site d × Bool))
    (hn : (walkAfter false κ ω' (K + 1)).node K = some (y, l)) (hl : c < l.length) :
    (walkMarks false κ ω' (2 * K + 1 + c)).1 = l[c].1 ∧
      (walkMarks false κ ω' (2 * K + 1 + c)).2.2.2 = l[c].2 := by
  set k := 2 * K + 1 + c with hk
  have hk0 : k ≠ 0 := by omega
  have hpar : parent k = K := by unfold parent; omega
  have hch : childNo k = c := by unfold childNo; omega
  have hn' : (walkAfter false κ ω' k).node K = some (y, l) := by
    rw [(walkAfter_stable false κ ω' (show K < k by omega)).1]
    exact hn
  have hinto : intoW ω' (walkAfter false κ ω' k) k = some (y + l[c].1, l[c].1, l[c].2) := by
    simp [intoW, hk0, hpar, hch, hn', List.getElem?_eq_getElem hl]
  rw [walkMarks_eq false κ ω' (Nat.lt_succ_self k), walkAfter_succ]
  by_cases h : k = 0 ∨ l[c].2 = true
  · rw [walkStep_proc false κ ω' _ _ _ _ _ hinto h]
    simp [procW, hk0]
  · rw [walkStep_kill false κ ω' _ _ _ _ _ hinto h]
    have h2 : l[c].2 = false := by simpa using fun h2 => h (Or.inr h2)
    simp [h2]

/-- The entries of a processed vertex are jumps of its site. -/
private lemma entry (K : ℕ) (y : Site d) (l : List (Site d × Bool))
    (hn : (walkAfter false κ ω' (K + 1)).node K = some (y, l)) :
    ∀ q ∈ l, ∃ m, q = outW κ y m := by
  intro q hq
  rw [step_of_node κ ω' K y l hn] at hq
  unfold listW at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq <;> split_ifs at hq <;> simp at hq <;> exact ⟨_, hq⟩

/-- A vertex of the tree is processed, and it emits as many jumps as its entry has. -/
private lemma node_of_alive (K : ℕ) (ha : Alive false ⊤ (walkMarks false κ ω') K) :
    ∃ y l, (walkAfter false κ ω' (K + 1)).node K = some (y, l) ∧
      pos (walkMarks false κ ω') K = y ∧
      emitted false ⊤ (walkMarks false κ ω') K = l.length := by
  have I := matchInv false κ ω' (K + 1)
  obtain ⟨⟨y, l⟩, hn⟩ :=
    Option.isSome_iff_exists.1 ((I.alive K (Nat.lt_succ_self K)).1 ha)
  exact ⟨y, l, hn, I.node K (Nat.lt_succ_self K) y l hn⟩

/-- Every step of the tree goes to a neighbour. -/
private lemma step_unit (hκ : ∀ x : Site d, {i | κ.1.2 x i ≠ none}.Infinite) (k : ℕ) (hk : k ≠ 0)
    (ha : Alive false ⊤ (walkMarks false κ ω') k) :
    ∃ e : Fin d × Bool, (walkMarks false κ ω' k).1 = nbr 0 e := by
  obtain ⟨hp, -, hlt⟩ := (alive_iff false _ hk).1 ha
  obtain ⟨y, l, hn, -, hem⟩ := node_of_alive κ ω' _ hp
  have hc : childNo k < l.length := by
    rw [← hem]
    unfold emitted
    omega
  have hk' : 2 * parent k + 1 + childNo k = k := by
    unfold parent childNo
    omega
  have h1 := (mark_child κ ω' (parent k) (childNo k) (by unfold childNo; omega) y l hn hc).1
  rw [hk'] at h1
  obtain ⟨m, hm⟩ := entry κ ω' _ y l hn _ (List.getElem_mem hc)
  have hj : κ.1.2 y (jumpAt (κ.1.2 y) m) ≠ none := Nat.nth_mem_of_infinite (hκ y) m
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hj
  refine ⟨e, ?_⟩
  rw [h1, hm]
  simp [outW, jumpDir, he]

/-- The number of jumps of a site which is used once. -/
private noncomputable def kidsAt (κ : KEnv d) (y : Site d) : ℕ :=
  (κ.1.1 y).toNat + (!gapBit (κ.1.2 y) (κ.1.1 y).toNat).toNat

/-- A vertex whose position is new reads new stacks. -/
private lemma node_new (K : ℕ) (ha : Alive false ⊤ (walkMarks false κ ω') K)
    (hnew : ∀ j < K, Alive false ⊤ (walkMarks false κ ω') j →
      pos (walkMarks false κ ω') j ≠ pos (walkMarks false κ ω') K) :
    (walkAfter false κ ω' (K + 1)).node K = some (pos (walkMarks false κ ω') K,
        (List.range (kidsAt κ (pos (walkMarks false κ ω') K))).map
          (outW κ (pos (walkMarks false κ ω') K))) ∧
      emitted false ⊤ (walkMarks false κ ω') K = kidsAt κ (pos (walkMarks false κ ω') K) := by
  obtain ⟨y, l, hn, hy, hem⟩ := node_of_alive κ ω' K ha
  rw [hy] at hnew ⊢
  have hbit : (walkAfter false κ ω' K).bit y = none := by
    rcases h : (walkAfter false κ ω' K).bit y with _ | b
    · rfl
    obtain ⟨j, hj, h1, h2, -⟩ := (matchInv false κ ω' K).visited y b h
    exact absurd h2 (hnew j hj h1)
  have hl : l = (List.range (kidsAt κ y)).map (outW κ y) := by
    rw [step_of_node κ ω' K y l hn]
    have hu := used_of_bit κ ω' K y hbit
    have ho : oldW false κ (walkAfter false κ ω' K) y K = κ.1.1 y := by simp [oldW, hbit]
    unfold listW freshW kidsAt
    rw [ho, hu, Nat.zero_add]
    cases κ.1.1 y
    · cases h : gapBit (κ.1.2 y) 0 <;> simp [h]
    · cases h : gapBit (κ.1.2 y) 1 <;> simp [h, List.range_succ]
  refine ⟨hl ▸ hn, ?_⟩
  rw [hem, hl, List.length_map, List.length_range]

end Walk

/-! ## Toppling one site -/

section Topple

variable (κ : KEnv d)

/-- A jump instruction moves one particle, and the neighbour receives it if it is retained. -/
private lemma conf_jump (l : List (Site d)) (y : Site d) (n t : ℕ) (e : Fin d × Bool)
    (ht : l.count y = t) (hI : κ.1.2 y t = some e) (hy : confL (δ₀ d) κ l y = some (n + 1)) :
    confL (δ₀ d) κ (l ++ [y]) y = some n ∧
      ∀ x, x ≠ y → confL (δ₀ d) κ (l ++ [y]) x =
        if κ.2 y t = true ∧ x = nbr y e then arrive (confL (δ₀ d) κ l x)
        else confL (δ₀ d) κ l x := by
  have hne : nbr y e ≠ y := by
    intro h
    have h1 := congrFun h e.1
    simp only [nbr, Function.update_self] at h1
    split_ifs at h1 <;> omega
  rw [confL_snoc, ht, hI]
  have ha : actives (confL (δ₀ d) κ l y) - 1 = n := by simp [hy, actives]
  unfold useK
  simp only [ha]
  cases κ.2 y t
  · refine ⟨by simp, fun x hx => by simp [Function.update_of_ne hx]⟩
  · simp only [ite_true, true_and]
    refine ⟨by rw [Function.update_of_ne hne.symm, Function.update_self], fun x hx => ?_⟩
    by_cases h : x = nbr y e
    · subst h
      simp [Function.update_of_ne hne]
    · simp [Function.update_of_ne hx, h]

/-- A sleep instruction at a site with one particle. -/
private lemma conf_sleep (l : List (Site d)) (y : Site d) (t : ℕ)
    (ht : l.count y = t) (hI : κ.1.2 y t = none) (hy : confL (δ₀ d) κ l y = some 1) :
    confL (δ₀ d) κ (l ++ [y]) y = none ∧
      ∀ x, x ≠ y → confL (δ₀ d) κ (l ++ [y]) x = confL (δ₀ d) κ l x := by
  rw [confL_snoc, ht, hI]
  unfold useK
  refine ⟨by simp [hy, sleepTry], fun x hx => Function.update_of_ne hx _ _⟩

/-- Sleep instructions do nothing at a site with two particles. -/
private lemma conf_wait (l : List (Site d)) (y : Site d) (h0 : l.count y = 0)
    (hy : confL (δ₀ d) κ l y = some 2) (hl : LegalK nbr (δ₀ d) κ l) (m : ℕ)
    (hm : ∀ i < m, κ.1.2 y i = none) :
    confL (δ₀ d) κ (l ++ List.replicate m y) = confL (δ₀ d) κ l ∧
      LegalK nbr (δ₀ d) κ (l ++ List.replicate m y) := by
  induction m with
  | zero => simpa using hl
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hm i (by omega)
    rw [List.replicate_succ', ← List.append_assoc, legalK_snoc, confL_snoc, h1]
    have hc : (l ++ List.replicate m y).count y = m := by simp [h0]
    refine ⟨?_, h2, by simp [hy, actives]⟩
    rw [hc, hm m (Nat.lt_succ_self m)]
    unfold useK
    rw [hy]
    exact Function.update_eq_self_iff.2 (by rw [hy]; rfl)

/-- The number of topplings of a site which is used once, less one. -/
private noncomputable def extra (κ : KEnv d) (y : Site d) : ℕ :=
  if κ.1.1 y = true then jumpAt (κ.1.2 y) 0 + 1 else 0

/-- Toppling a new site at which one particle has arrived until it is stable: every jump is
made, and the retained ones arrive. -/
private lemma topple (hκ : ∀ x : Site d, {i | κ.1.2 x i ≠ none}.Infinite) (l : List (Site d))
    (y : Site d) (h0 : l.count y = 0) (hl : LegalK nbr (δ₀ d) κ l)
    (hy : confL (δ₀ d) κ l y = arrive (if κ.1.1 y = true then none else some 0))
    (hdist : ∀ c < kidsAt κ y, ∀ c' < kidsAt κ y, κ.2 y (jumpAt (κ.1.2 y) c) = true →
      κ.2 y (jumpAt (κ.1.2 y) c') = true →
      y + jumpDir (κ.1.2 y) c = y + jumpDir (κ.1.2 y) c' → c = c') :
    LegalK nbr (δ₀ d) κ (l ++ List.replicate (extra κ y + 1) y) ∧
      actives (confL (δ₀ d) κ (l ++ List.replicate (extra κ y + 1) y) y) = 0 ∧
      ∀ x, x ≠ y →
        ((∃ c < kidsAt κ y, κ.2 y (jumpAt (κ.1.2 y) c) = true ∧
            y + jumpDir (κ.1.2 y) c = x) →
          confL (δ₀ d) κ (l ++ List.replicate (extra κ y + 1) y) x
            = arrive (confL (δ₀ d) κ l x)) ∧
        ((¬ ∃ c < kidsAt κ y, κ.2 y (jumpAt (κ.1.2 y) c) = true ∧
            y + jumpDir (κ.1.2 y) c = x) →
          confL (δ₀ d) κ (l ++ List.replicate (extra κ y + 1) y) x = confL (δ₀ d) κ l x) := by
  set I := κ.1.2 y with hI
  have hmono : StrictMono (jumpAt I) := Nat.nth_strictMono (hκ y)
  have hjump : ∀ m, ∃ e, I (jumpAt I m) = some e ∧ y + jumpDir I m = nbr y e := by
    intro m
    have hj : I (jumpAt I m) ≠ none := Nat.nth_mem_of_infinite (hκ y) m
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hj
    exact ⟨e, he, by simp [jumpDir, he, add_nbr_zero]⟩
  have hfirst : ∀ i < jumpAt I 0, I i = none := by
    intro i hi
    by_contra h
    have h1 : jumpAt I 0 ≤ i := by
      unfold jumpAt
      rw [Nat.nth_zero]
      exact Nat.sInf_le h
    omega
  obtain ⟨e0, he0, hn0⟩ := hjump 0
  cases ha : κ.1.1 y
  · rw [ha] at hy
    have hy1 : confL (δ₀ d) κ l y = some 1 := hy
    have hx : extra κ y = 0 := by simp [extra, ha]
    rw [hx]
    simp only [zero_add, List.replicate_one]
    have hleg : LegalK nbr (δ₀ d) κ (l ++ [y]) :=
      (legalK_snoc ..).2 ⟨hl, by simp [hy1, actives]⟩
    by_cases hb : 0 < jumpAt I 0
    · have hk : kidsAt κ y = 0 := by simp [kidsAt, ha, gapBit, ← hI, hb]
      obtain ⟨h1, h2⟩ := conf_sleep κ l y 0 h0 (hfirst 0 hb) hy1
      refine ⟨hleg, by rw [h1]; rfl, fun x hxy => ⟨?_, fun _ => h2 x hxy⟩⟩
      rintro ⟨c, hc, -⟩
      omega
    · have ht : jumpAt I 0 = 0 := by omega
      have hk : kidsAt κ y = 1 := by simp [kidsAt, ha, gapBit, ← hI, ht]
      rw [ht] at he0
      obtain ⟨h1, h2⟩ := conf_jump κ l y 0 0 e0 h0 he0 hy1
      refine ⟨hleg, by rw [h1]; rfl, fun x hxy => ?_⟩
      have hiff : (∃ c < kidsAt κ y, κ.2 y (jumpAt I c) = true ∧ y + jumpDir I c = x) ↔
          κ.2 y 0 = true ∧ x = nbr y e0 := by
        rw [hk]
        constructor
        · rintro ⟨c, hc, hr, hcx⟩
          obtain rfl : c = 0 := by omega
          exact ⟨by rwa [ht] at hr, by rw [← hcx, hn0]⟩
        · rintro ⟨hr, hcx⟩
          exact ⟨0, Nat.one_pos, by rwa [ht], by rw [hcx, hn0]⟩
      rw [hiff, h2 x hxy]
      exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · rw [ha] at hy
    have hy2 : confL (δ₀ d) κ l y = some 2 := hy
    set t := jumpAt I 0 with ht
    have hx : extra κ y = t + 1 := by simp [extra, ha, ← hI, ← ht]
    have hsplit : l ++ List.replicate (extra κ y + 1) y
        = (l ++ List.replicate t y ++ [y]) ++ [y] := by
      rw [hx, List.replicate_succ', List.replicate_succ', List.append_assoc,
        List.append_assoc, List.append_assoc]
    rw [hsplit]
    obtain ⟨hw, hwl⟩ := conf_wait κ l y h0 hy2 hl t hfirst
    have hct : (l ++ List.replicate t y).count y = t := by simp [h0]
    have hyw : confL (δ₀ d) κ (l ++ List.replicate t y) y = some 2 := by rw [hw]; exact hy2
    obtain ⟨h1, h2⟩ := conf_jump κ _ y 1 t e0 hct he0 hyw
    rw [hw] at h2
    have hleg1 : LegalK nbr (δ₀ d) κ (l ++ List.replicate t y ++ [y]) :=
      (legalK_snoc ..).2 ⟨hwl, by simp [hyw, actives]⟩
    have hleg2 : LegalK nbr (δ₀ d) κ (l ++ List.replicate t y ++ [y] ++ [y]) :=
      (legalK_snoc ..).2 ⟨hleg1, by rw [h1]; exact Nat.one_pos⟩
    have hct1 : (l ++ List.replicate t y ++ [y]).count y = t + 1 := by
      rw [List.count_append, hct]
      simp
    have h01 : t < jumpAt I 1 := hmono Nat.zero_lt_one
    by_cases hb : t + 1 < jumpAt I 1
    · have hk : kidsAt κ y = 1 := by simp [kidsAt, ha, gapBit, ← hI, ← ht, hb]
      have hnone : I (t + 1) = none := by
        by_contra h
        have h3 := jumpAt_jc h
        have h4 : 0 < jc I (t + 1) := hmono.lt_iff_lt.1 (by omega)
        have h5 : jc I (t + 1) < 1 := hmono.lt_iff_lt.1 (by omega)
        omega
      obtain ⟨h3, h4⟩ := conf_sleep κ _ y (t + 1) hct1 hnone h1
      refine ⟨hleg2, by rw [h3]; rfl, fun x hxy => ?_⟩
      have hiff : (∃ c < kidsAt κ y, κ.2 y (jumpAt I c) = true ∧ y + jumpDir I c = x) ↔
          κ.2 y t = true ∧ x = nbr y e0 := by
        rw [hk]
        constructor
        · rintro ⟨c, hc, hr, hcx⟩
          obtain rfl : c = 0 := by omega
          exact ⟨by rwa [← ht] at hr, by rw [← hcx, hn0]⟩
        · rintro ⟨hr, hcx⟩
          exact ⟨0, Nat.one_pos, by rwa [← ht], by rw [hcx, hn0]⟩
      rw [hiff, h4 x hxy, h2 x hxy]
      exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
    · have ht1 : jumpAt I 1 = t + 1 := by omega
      have hk : kidsAt κ y = 2 := by simp [kidsAt, ha, gapBit, ← hI, ← ht, hb]
      obtain ⟨e1, he1, hn1⟩ := hjump 1
      have he1' : I (t + 1) = some e1 := ht1 ▸ he1
      obtain ⟨h3, h4⟩ := conf_jump κ _ y 0 (t + 1) e1 hct1 he1' h1
      refine ⟨hleg2, by rw [h3]; rfl, fun x hxy => ?_⟩
      have hiff : (∃ c < kidsAt κ y, κ.2 y (jumpAt I c) = true ∧ y + jumpDir I c = x) ↔
          (κ.2 y t = true ∧ x = nbr y e0) ∨ (κ.2 y (t + 1) = true ∧ x = nbr y e1) := by
        rw [hk]
        constructor
        · rintro ⟨c, hc, hr, hcx⟩
          obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
          · exact Or.inl ⟨by rwa [← ht] at hr, by rw [← hcx, hn0]⟩
          · exact Or.inr ⟨by rwa [ht1] at hr, by rw [← hcx, hn1]⟩
        · rintro (⟨hr, hcx⟩ | ⟨hr, hcx⟩)
          · exact ⟨0, by omega, by rwa [← ht], by rw [hcx, hn0]⟩
          · exact ⟨1, by omega, by rwa [ht1], by rw [hcx, hn1]⟩
      have hboth : ¬ ((κ.2 y t = true ∧ x = nbr y e0) ∧
          (κ.2 y (t + 1) = true ∧ x = nbr y e1)) := by
        rintro ⟨⟨hr0, hx0⟩, hr1, hx1⟩
        refine zero_ne_one (hdist 0 (by omega) 1 (by omega) (by rwa [← ht]) (by rwa [ht1]) ?_)
        rw [hn0, hn1, ← hx0, hx1]
      rw [hiff, h4 x hxy, h2 x hxy]
      constructor
      · rintro (h | h)
        · rw [ite_eq_right fun h' => hboth ⟨h, h'⟩, ite_eq_left h]
        · rw [ite_eq_left h, ite_eq_right fun h' => hboth ⟨h', h⟩]
      · intro h
        rw [ite_eq_right fun h' => h (Or.inr h'), ite_eq_right fun h' => h (Or.inl h')]

/-- Particles leave a site only when it is toppled. -/
private lemma actives_le (l m : List (Site d)) (x : Site d) (hx : x ∉ m) :
    actives (confL (δ₀ d) κ l x) ≤ actives (confL (δ₀ d) κ (l ++ m) x) := by
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m a ih =>
    rw [List.mem_append, List.mem_singleton, not_or] at hx
    refine (ih hx.1).trans ?_
    rw [← List.append_assoc, confL_snoc]
    have harr : ∀ o : Option ℕ, actives o ≤ actives (arrive o) := by
      intro o
      cases o <;> simp [arrive, actives]
    unfold useK
    cases κ.1.2 a ((l ++ m).count a) with
    | none =>
      simp only
      rw [Function.update_of_ne hx.2]
    | some e =>
      simp only
      split_ifs
      · by_cases h1 : x = nbr a e
        · subst h1
          rw [Function.update_self, Function.update_of_ne hx.2]
          exact harr _
        · rw [Function.update_of_ne h1, Function.update_of_ne hx.2]
      · rw [Function.update_of_ne hx.2]

end Topple

/-! ## The list of topplings -/

section Main

variable (κ : KEnv d) (ω' : Marks d)

open scoped Classical in
/-- The topplings for the vertex `K`. -/
private noncomputable def block (K : ℕ) : List (Site d) :=
  if Alive false ⊤ (walkMarks false κ ω') K then
    List.replicate (extra κ (pos (walkMarks false κ ω') K) + 1) (pos (walkMarks false κ ω') K)
  else []

/-- The topplings for the vertices before `K`. -/
private noncomputable def upto (K : ℕ) : List (Site d) :=
  (List.range K).flatMap (block κ ω')

private lemma upto_succ (K : ℕ) : upto κ ω' (K + 1) = upto κ ω' K ++ block κ ω' K := by
  simp [upto, List.range_succ]

private lemma mem_upto (K : ℕ) (x : Site d) (hx : x ∈ upto κ ω' K) :
    ∃ j < K, Alive false ⊤ (walkMarks false κ ω') j ∧ pos (walkMarks false κ ω') j = x := by
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
  unfold block at hx
  split_ifs at hx with ha
  · exact ⟨j, List.mem_range.1 hj, ha, (List.eq_of_mem_replicate hx).symm⟩
  · simp at hx

/-- The state after the vertices before `K` have been toppled. -/
private structure Inv (K : ℕ) : Prop where
  legal : LegalK nbr (δ₀ d) κ (upto κ ω' K)
  done : ∀ j < K, Alive false ⊤ (walkMarks false κ ω') j →
    actives (confL (δ₀ d) κ (upto κ ω' K) (pos (walkMarks false κ ω') j)) = 0
  wait : ∀ j, K ≤ j → Alive false ⊤ (walkMarks false κ ω') j → j = 0 ∨ parent j < K →
    confL (δ₀ d) κ (upto κ ω' K) (pos (walkMarks false κ ω') j)
      = arrive (if κ.1.1 (pos (walkMarks false κ ω') j) = true then none else some 0)
  rest : ∀ x, (∀ j, Alive false ⊤ (walkMarks false κ ω') j → j = 0 ∨ parent j < K →
      pos (walkMarks false κ ω') j ≠ x) →
    confL (δ₀ d) κ (upto κ ω' K) x = if κ.1.1 x = true then none else some 0

private lemma inv (hκ : ∀ x : Site d, {i | κ.1.2 x i ≠ none}.Infinite)
    (hinj : Set.InjOn (pos (walkMarks false κ ω'))
      {k | Alive false ⊤ (walkMarks false κ ω') k}) (K : ℕ) : Inv κ ω' K := by
  set ω := walkMarks false κ ω' with hω
  have hne : ∀ j k, Alive false ⊤ ω j → Alive false ⊤ ω k → j ≠ k → pos ω j ≠ pos ω k :=
    fun j k hj hk h e => h (hinj hj hk e)
  have hpar : ∀ j, parent j ≤ j := fun j => by unfold parent; omega
  have hinit : ∀ x : Site d, confL (δ₀ d) κ [] x
      = arrive^[if x = 0 then 1 else 0] (if κ.1.1 x = true then none else some 0) := by
    intro x
    have h : δ₀ d x = if x = 0 then 1 else 0 := by
      simp [δ₀, Finsupp.single_apply, eq_comm]
    rw [← h]
    rfl
  induction K with
  | zero =>
    have h0 : upto κ ω' 0 = [] := rfl
    refine ⟨h0 ▸ legalK_nil _ _, fun j hj => by omega, fun j _ _ hj => ?_, fun x hx => ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [h0, hinit, show pos ω 0 = 0 by rw [pos], ite_eq_left rfl]
      rfl
    · have h1 := hx 0 (alive_root_top false ω) (Or.inl rfl)
      rw [show pos ω 0 = 0 by rw [pos]] at h1
      rw [h0, hinit, ite_eq_right h1.symm]
      rfl
  | succ K ih =>
    have hsucc := upto_succ κ ω' K
    by_cases ha : Alive false ⊤ ω K
    swap
    · have hb : block κ ω' K = [] := by
        unfold block
        exact ite_eq_right (hω ▸ ha)
      rw [hb, List.append_nil] at hsucc
      have hpk : ∀ j, Alive false ⊤ ω j → j = 0 ∨ parent j < K + 1 → j = 0 ∨ parent j < K := by
        intro j hj h
        by_cases hj0 : j = 0
        · exact Or.inl hj0
        have h1 := ((alive_iff false ω hj0).1 hj).1
        have h2 : parent j ≠ K := fun h2 => ha (h2 ▸ h1)
        omega
      refine ⟨hsucc ▸ ih.legal, fun j hj haj => ?_, fun j hj haj hp => ?_, fun x hx => ?_⟩
      · rw [hsucc]
        have : j ≠ K := fun h => ha (h ▸ haj)
        exact ih.done j (by omega) haj
      · rw [hsucc]
        exact ih.wait j (by omega) haj (hpk j haj hp)
      · rw [hsucc]
        exact ih.rest x fun j haj hp => hx j haj (by omega)
    have hb : block κ ω' K = List.replicate (extra κ (pos ω K) + 1) (pos ω K) := by
      unfold block
      exact ite_eq_left (hω ▸ ha)
    rw [hb] at hsucc
    set y := pos ω K with hy
    have hKp : K = 0 ∨ parent K < K := by
      unfold parent
      omega
    obtain ⟨hn, hem⟩ := node_new κ ω' K (hω ▸ ha) fun j hj haj =>
      hne j K haj ha (Nat.ne_of_lt hj)
    rw [← hω, ← hy] at hn hem
    -- the children of `K`
    have hchild : ∀ c < 2, (Alive false ⊤ ω (2 * K + 1 + c) ↔
        c < kidsAt κ y ∧ κ.2 y (jumpAt (κ.1.2 y) c) = true) ∧
        (c < kidsAt κ y → pos ω (2 * K + 1 + c) = y + jumpDir (κ.1.2 y) c) := by
      intro c hc
      have hk0 : 2 * K + 1 + c ≠ 0 := by omega
      have hp : parent (2 * K + 1 + c) = K := by unfold parent; omega
      have hch : childNo (2 * K + 1 + c) = c := by unfold childNo; omega
      have hlen : ((List.range (kidsAt κ y)).map (outW κ y)).length = kidsAt κ y := by simp
      have hmk : c < kidsAt κ y →
          (ω (2 * K + 1 + c)).1 = jumpDir (κ.1.2 y) c ∧
            (ω (2 * K + 1 + c)).2.2.2 = κ.2 y (jumpAt (κ.1.2 y) c) := by
        intro h
        have := mark_child κ ω' K c hc y _ hn (hlen.symm ▸ h)
        simpa [outW, ← hω] using this
      have hlt : (childNo (2 * K + 1 + c) + (ω (parent (2 * K + 1 + c))).2.1.toNat
          < 1 + (data false ⊤ ω (parent (2 * K + 1 + c))).2.toNat) ↔ c < kidsAt κ y := by
        rw [hp, hch, ← hem]
        unfold emitted
        omega
      refine ⟨?_, fun h => ?_⟩
      · rw [alive_iff false ω hk0, hlt, hp]
        constructor
        · rintro ⟨-, h1, h2⟩
          exact ⟨h2, by rw [← (hmk h2).2]; exact h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨ha, by rw [(hmk h1).2]; exact h2, h1⟩
      · have h1 : 2 * K + 1 + c = (2 * K + c) + 1 := by omega
        have h2 := (hmk h).1
        rw [h1] at hp h2 ⊢
        rw [pos, hp, h2]
    have hkids : kidsAt κ y ≤ 2 := by
      have h1 := Bool.toNat_le (κ.1.1 y)
      have h2 := Bool.toNat_le (!gapBit (κ.1.2 y) (κ.1.1 y).toNat)
      unfold kidsAt
      omega
    have hat : ∀ c < kidsAt κ y, κ.2 y (jumpAt (κ.1.2 y) c) = true →
        Alive false ⊤ ω (2 * K + 1 + c) ∧ pos ω (2 * K + 1 + c) = y + jumpDir (κ.1.2 y) c :=
      fun c hc hr => ⟨(hchild c (by omega)).1.2 ⟨hc, hr⟩, (hchild c (by omega)).2 hc⟩
    have h0 : (upto κ ω' K).count y = 0 := by
      refine List.count_eq_zero.2 fun h => ?_
      obtain ⟨j, hj, haj, hjy⟩ := mem_upto κ ω' K y h
      exact hne j K haj ha (Nat.ne_of_lt hj) hjy
    obtain ⟨hleg, hzero, hother⟩ := topple κ hκ (upto κ ω' K) y h0 ih.legal
      (ih.wait K le_rfl ha hKp) (by
        intro c hc c' hc' hr hr' he
        obtain ⟨h1, h2⟩ := hat c hc hr
        obtain ⟨h1', h2'⟩ := hat c' hc' hr'
        have := hinj h1 h1' (by rw [h2, h2', he])
        omega)
    rw [← hsucc] at hleg hzero hother
    -- a position which is not that of a child keeps its state
    have hkeep : ∀ j, Alive false ⊤ ω j → j ≠ K → j = 0 ∨ parent j ≠ K →
        confL (δ₀ d) κ (upto κ ω' (K + 1)) (pos ω j)
          = confL (δ₀ d) κ (upto κ ω' K) (pos ω j) := by
      intro j haj hjK hp
      refine (hother _ (hne j K haj ha hjK)).2 ?_
      rintro ⟨c, hc, hr, he⟩
      obtain ⟨h1, h2⟩ := hat c hc hr
      have h3 := hinj h1 haj (by rw [h2, he])
      have h4 : parent (2 * K + 1 + c) = K := by unfold parent; omega
      rw [h3] at h4
      rcases hp with rfl | hp
      · omega
      · exact hp h4
    refine ⟨hleg, fun j hj haj => ?_, fun j hj haj hp => ?_, fun x hx => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · have h1 := hpar j
        rw [hkeep j haj (Nat.ne_of_lt hj') (Or.inr (by omega))]
        exact ih.done j hj' haj
      · exact hzero
    · have hj0 : j ≠ 0 := by omega
      by_cases hp' : parent j < K
      · rw [hkeep j haj (by omega) (Or.inr (Nat.ne_of_lt hp'))]
        exact ih.wait j (by omega) haj (Or.inr hp')
      · have hpj : parent j = K := by omega
        set c := childNo j with hc
        have hc2 : c < 2 := by rw [hc]; unfold childNo; omega
        have hjc : 2 * K + 1 + c = j := by
          rw [hc, ← hpj]
          unfold parent childNo
          omega
        have hkid := (hchild c hc2).1.1 (hjc.symm ▸ haj)
        have hpos := (hchild c hc2).2 hkid.1
        rw [hjc] at hpos
        rw [(hother _ (hne j K haj ha (by omega))).1 ⟨c, hkid.1, hkid.2, hpos.symm⟩]
        rw [ih.rest (pos ω j) fun i hai hi => hne i j hai haj (by
          rintro rfl
          omega)]
    · have hxy : x ≠ y := (hx K ha (by omega)).symm
      rw [(hother x hxy).2]
      · exact ih.rest x fun j haj hp => hx j haj (by omega)
      rintro ⟨c, hc, hr, he⟩
      obtain ⟨h1, h2⟩ := hat c hc hr
      have h3 : parent (2 * K + 1 + c) = K := by unfold parent; omega
      exact hx _ h1 (by omega) (h2.trans he)

/-- Without a repeated axis the positions are distinct. -/
private lemma injOn (hκ : ∀ x : Site d, {i | κ.1.2 x i ≠ none}.Infinite)
    (hax : axisReps (walkMarks false κ ω') = 0) :
    Set.InjOn (pos (walkMarks false κ ω'))
      {k | Alive false ⊤ (walkMarks false κ ω') k} := by
  set ω := walkMarks false κ ω' with hω
  have hret : ∀ k, Alive false ⊤ ω k → Retained ω k := by
    intro k hk m
    have h1 : ∀ m, Alive false ⊤ ω (parent^[m] k) := by
      intro m
      induction m with
      | zero => exact hk
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        by_cases h : parent^[m] k = 0
        · rw [h]
          exact alive_root_top false ω
        · exact ((alive_iff false ω h).1 ih).1
    intro h
    exact ((alive_iff false ω h).1 (h1 m)).2.1
  have hlt : ∀ j m, j < m → Alive false ⊤ ω j → Alive false ⊤ ω m → pos ω j ≠ pos ω m := by
    intro j m hjm hj hm
    have hm0 : m ≠ 0 := by omega
    obtain ⟨e, he⟩ := step_unit κ ω' hκ m hm0 (hω ▸ hm)
    rw [← hω] at he
    have hmi : (ω m).1 e.1 ≠ 0 := by
      rw [he]
      simp only [nbr, Function.update_self, Pi.zero_apply, zero_add]
      split_ifs <;> omega
    have hzero : ∀ j, j < m → Alive false ⊤ ω j → pos ω j e.1 = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj haj
        cases j with
        | zero => simp [pos]
        | succ j =>
          have hp : parent (j + 1) < j + 1 := by unfold parent; omega
          have h1 := ih _ hp (by omega) ((alive_iff false ω (by omega)).1 haj).1
          have h2 : (ω (j + 1)).1 e.1 = 0 := by
            by_contra h
            have hmem : m ∈ {k | k ≠ 0 ∧ Retained ω k ∧ ∃ i < k, i ≠ 0 ∧ Retained ω i ∧
                ∃ c : Fin d, (ω i).1 c ≠ 0 ∧ (ω k).1 c ≠ 0} :=
              ⟨hm0, hret m hm, j + 1, hj, by omega, hret _ haj, e.1, h, hmi⟩
            rw [Set.encard_eq_zero.1 hax] at hmem
            exact hmem
          rw [pos, Pi.add_apply, h1, h2, add_zero]
    intro h
    have hp : parent m < m := by unfold parent; omega
    have h1 := hzero _ hp ((alive_iff false ω hm0).1 hm).1
    have h2 : pos ω m e.1 = (ω m).1 e.1 := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [pos, Pi.add_apply, h1, zero_add]
    exact hmi (h2 ▸ h ▸ hzero j hjm hj)
  intro j hj k hk h
  rcases lt_trichotomy j k with h1 | h1 | h1
  · exact absurd h (hlt j k h1 hj hk)
  · exact h1
  · exact absurd h.symm (hlt k j h1 hk hj)

end Main

end TreeWalk

open TreeWalk in
theorem TreeWalkStmt_holds : TreeWalkStmt := by
  intro hLW d κ ω' _ hκ ω hfin hax
  have hinj := injOn κ ω' hκ hax
  refine ⟨hinj, ?_⟩
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have I := inv κ ω' hκ hinj (N + 1)
  have hW : ∀ l, LegalW nbr Set.univ ∅ (δ₀ d) κ l ↔ LegalK nbr (δ₀ d) κ l := by
    intro l
    simp [LegalW, LegalK, keepsW]
  have hstab : ∀ x, actives (confL (δ₀ d) κ (upto κ ω' (N + 1)) x) = 0 := by
    intro x
    by_cases h : ∃ j, Alive false ⊤ ω j ∧ pos ω j = x
    · obtain ⟨j, hj, rfl⟩ := h
      exact I.done j (Nat.lt_succ_of_le (hN hj)) hj
    · rw [I.rest x fun j hj _ hx => h ⟨j, hj, hx⟩]
      split_ifs <;> rfl
  have hleast := (hLW (Site d) d nbr Set.univ ∅ (δ₀ d) κ (upto κ ω' (N + 1))
    ((hW _).2 I.legal) fun x _ => (hstab x).le.trans (Nat.zero_le _)).2.2
  ext x
  constructor
  · intro hx
    have hx' : x ∈ VisitedW nbr Set.univ ∅ (δ₀ d) κ := by
      obtain ⟨l, hl, ha⟩ := hx
      exact ⟨Set.mem_univ _, l, (hW _).2 hl, ha⟩
    obtain ⟨-, k, -, hk⟩ := (hleast x).1 hx'
    by_contra hc
    have hxl : x ∉ upto κ ω' (N + 1) := by
      intro h
      obtain ⟨j, -, hj, hjx⟩ := mem_upto κ ω' _ x h
      exact hc ⟨j, hj, hjx⟩
    have h1 := actives_le κ ((upto κ ω' (N + 1)).take k) ((upto κ ω' (N + 1)).drop k) x
      fun h => hxl (List.mem_of_mem_drop h)
    rw [List.take_append_drop, hstab x] at h1
    exact absurd (lt_of_lt_of_le hk h1) (Nat.lt_irrefl 0)
  · rintro ⟨j, hj, rfl⟩
    have Ij := inv κ ω' hκ hinj j
    refine ⟨upto κ ω' j, Ij.legal, ?_⟩
    have h := Ij.wait j le_rfl hj (by unfold parent; omega)
    change 0 < actives (confL (δ₀ d) κ (upto κ ω' j) (pos (walkMarks false κ ω') j))
    rw [h]
    split_ifs <;> simp [arrive, actives]

end ArwHighDim.Seeded
