/-
A first return of the walk to the origin gives a return in the stacks, through the sites of the
ancestors: the sites of the ancestors are toppled along the path, each time up to the last jump
which the walk emits there.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.OdoTree

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded
namespace ReturnVia

variable {d : ℕ}

/-! ## The stack of one site -/

/-- The first index of the stack after the first `n` jumps. -/
noncomputable def ptr (I : ℕ → Instr d) (n : ℕ) : ℕ :=
  if n = 0 then 0 else jumpAt I (n - 1) + 1

lemma gapBit_eq (I : ℕ → Instr d) (n : ℕ) : gapBit I n = decide (ptr I n < jumpAt I n) := rfl

lemma ptr_succ (I : ℕ → Instr d) (n : ℕ) : ptr I (n + 1) = jumpAt I n + 1 := by
  simp [ptr]

lemma ptr_le {I : ℕ → Instr d} (hI : {i | I i ≠ none}.Infinite) (n : ℕ) :
    ptr I n ≤ jumpAt I n := by
  unfold ptr
  split_ifs with h
  · exact Nat.zero_le _
  · exact Nat.nth_strictMono hI (by omega : n - 1 < n)

/-- Between two jumps of a stack there are only sleep instructions. -/
lemma sleep_between {I : ℕ → Instr d} (hI : {i | I i ≠ none}.Infinite) {n t : ℕ}
    (h1 : ptr I n ≤ t) (h2 : t < jumpAt I n) : I t = none := by
  by_contra h
  obtain ⟨m, hm⟩ : t ∈ Set.range (Nat.nth fun i => I i ≠ none) := by
    rw [Nat.range_nth_of_infinite hI]
    exact h
  have hmono := Nat.nth_strictMono hI
  have hmn : m < n := hmono.lt_iff_lt.1 (hm.trans_lt h2)
  unfold ptr at h1
  split_ifs at h1 with hn
  · omega
  · have : n - 1 < m := hmono.lt_iff_lt.1 (hm ▸ (h1 : jumpAt I (n - 1) < t))
    omega

/-! ## Topplings -/

/-- Every toppling of the list is legal. -/
def Legal (η : Site d → Option ℕ)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length), 0 < actives ((runFrom η ξ (l.take k)).1 l[k])

variable {η : Site d → Option ℕ} {ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)}

lemma runFrom_snoc (l : List (Site d)) (x : Site d) :
    runFrom η ξ (l ++ [x])
      = toppleK nbr ((fun _ => false, ξ.1), ξ.2) (runFrom η ξ l) x := by
  simp [runFrom, List.foldl_append]

lemma legal_snoc {l : List (Site d)} {x : Site d} (hl : Legal η ξ l)
    (hx : 0 < actives ((runFrom η ξ l).1 x)) : Legal η ξ (l ++ [x]) := by
  intro k hk
  rcases lt_or_ge k l.length with h | h
  · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]
    exact hl k h
  · obtain rfl : k = l.length := by
      simp only [List.length_append, List.length_singleton] at hk
      omega
    simpa using hx

/-- The number of particles at a site; a sleeping particle counts. -/
def cnt (o : Option ℕ) : ℕ := o.elim 1 id

/-- The site has got a particle. -/
def Gain (o o' : Option ℕ) : Prop := ∃ m, o' = some m ∧ cnt o < m

/-- The site has lost nothing. -/
def Grows (o o' : Option ℕ) : Prop := o' = o ∨ Gain o o'

lemma gain_arrive (o : Option ℕ) : Gain o (arrive o) := by
  cases o with
  | none => exact ⟨2, rfl, by simp [cnt]⟩
  | some k => exact ⟨k + 1, rfl, by simp [cnt]⟩

lemma Grows.le {o o' : Option ℕ} (h : Grows o o') : cnt o ≤ cnt o' := by
  rcases h with rfl | ⟨m, rfl, hm⟩
  · exact le_rfl
  · exact hm.le

lemma Gain.grows_left {o o' o'' : Option ℕ} (h : Grows o o') (h' : Gain o' o'') : Gain o o'' := by
  obtain ⟨m, hm, hlt⟩ := h'
  exact ⟨m, hm, h.le.trans_lt hlt⟩

lemma Gain.grows_right {o o' o'' : Option ℕ} (h : Gain o o') (h' : Grows o' o'') :
    Gain o o'' := by
  rcases h' with rfl | ⟨m, rfl, hm⟩
  · exact h
  · obtain ⟨k, rfl, hk⟩ := h
    exact ⟨m, rfl, hk.trans hm⟩

lemma Grows.trans {o o' o'' : Option ℕ} (h : Grows o o') (h' : Grows o' o'') : Grows o o'' := by
  rcases h' with rfl | h'
  · exact h
  · exact Or.inr (h'.grows_left h)

/-- Sleep instructions change nothing at a site with two particles. -/
lemma sleeps {l : List (Site d)} (hl : Legal η ξ l) (x : Site d) {j : ℕ} (hj : 2 ≤ j)
    (hx : (runFrom η ξ l).1 x = some j) (r : ℕ)
    (hr : ∀ t, (runFrom η ξ l).2 x ≤ t → t < (runFrom η ξ l).2 x + r → ξ.1 x t = none) :
    Legal η ξ (l ++ List.replicate r x) ∧
      (runFrom η ξ (l ++ List.replicate r x)).1 = (runFrom η ξ l).1 ∧
      (runFrom η ξ (l ++ List.replicate r x)).2
        = Function.update (runFrom η ξ l).2 x ((runFrom η ξ l).2 x + r) := by
  induction r with
  | zero => simpa using hl
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun t ht ht' => hr t ht (by omega)
    have hnone : ξ.1 x ((runFrom η ξ l).2 x + r) = none := hr _ (by omega) (by omega)
    have hs : sleepTry (some j) = some j := by
      match j, hj with
      | k + 2, _ => rfl
    have happ : l ++ List.replicate (r + 1) x = (l ++ List.replicate r x) ++ [x] := by
      rw [List.replicate_succ', List.append_assoc]
    rw [happ]
    refine ⟨legal_snoc h1 ?_, ?_, ?_⟩
    · rw [h2, hx]
      simp [actives]
      omega
    · rw [runFrom_snoc]
      simp only [toppleK, h3, Function.update_self, hnone, useK, h2, hx, hs]
      rw [← hx, Function.update_eq_self]
    · rw [runFrom_snoc]
      simp only [toppleK, h3, Function.update_self, Function.update_idem, add_assoc]

/-- The topplings at `x` up to its next jump. -/
lemma one_jump {l : List (Site d)} (hl : Legal η ξ l) (x : Site d)
    (hI : {i | ξ.1 x i ≠ none}.Infinite) {n j : ℕ}
    (hp : (runFrom η ξ l).2 x = ptr (ξ.1 x) n) (hx : (runFrom η ξ l).1 x = some j)
    (hj : 1 ≤ j) (hj2 : ptr (ξ.1 x) n < jumpAt (ξ.1 x) n → 2 ≤ j) :
    ∃ r, (ptr (ξ.1 x) n = jumpAt (ξ.1 x) n → r = 1) ∧
      Legal η ξ (l ++ List.replicate r x) ∧
      (runFrom η ξ (l ++ List.replicate r x)).2
        = Function.update (runFrom η ξ l).2 x (ptr (ξ.1 x) (n + 1)) ∧
      (runFrom η ξ (l ++ List.replicate r x)).1 x = some (j - 1) ∧
      (∀ z, z ≠ x → Grows ((runFrom η ξ l).1 z)
        ((runFrom η ξ (l ++ List.replicate r x)).1 z)) ∧
      (ξ.2 x (jumpAt (ξ.1 x) n) = true →
        Gain ((runFrom η ξ l).1 (x + jumpDir (ξ.1 x) n))
          ((runFrom η ξ (l ++ List.replicate r x)).1 (x + jumpDir (ξ.1 x) n))) := by
  set p := ptr (ξ.1 x) n with hpdef
  set q := jumpAt (ξ.1 x) n with hqdef
  have hpq : p ≤ q := ptr_le hI n
  have hq : ξ.1 x q ≠ none := Nat.nth_mem_of_infinite hI n
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hq
  have hdir : x + jumpDir (ξ.1 x) n = nbr x e := by
    unfold jumpDir
    rw [← hqdef, he]
    exact add_nbr_zero x e
  have hsl : Legal η ξ (l ++ List.replicate (q - p) x) ∧
      (runFrom η ξ (l ++ List.replicate (q - p) x)).1 = (runFrom η ξ l).1 ∧
      (runFrom η ξ (l ++ List.replicate (q - p) x)).2
        = Function.update (runFrom η ξ l).2 x q := by
    rcases Nat.eq_or_lt_of_le hpq with h | h
    · rw [← h, Nat.sub_self, ← hp]
      simpa using hl
    · have := sleeps hl x (hj2 h) hx (q - p) fun t ht ht' => by
        rw [hp] at ht ht'
        exact sleep_between hI ht (by omega)
      rwa [hp, Nat.add_sub_cancel' hpq] at this
  obtain ⟨h1, h2, h3⟩ := hsl
  have happ : l ++ List.replicate (q - p + 1) x = (l ++ List.replicate (q - p) x) ++ [x] := by
    rw [List.replicate_succ', List.append_assoc]
  have hne : nbr x e ≠ x := nbr_ne x e
  have hstate : (runFrom η ξ (l ++ List.replicate (q - p + 1) x)).1
      = if ξ.2 x q = true then
          Function.update (Function.update (runFrom η ξ l).1 x (some (j - 1))) (nbr x e)
            (arrive ((runFrom η ξ l).1 (nbr x e)))
        else Function.update (runFrom η ξ l).1 x (some (j - 1)) := by
    rw [happ, runFrom_snoc]
    simp only [toppleK, h3, Function.update_self, he, useK, h2, hx,
      Function.update_of_ne hne]
    simp [actives]
  refine ⟨q - p + 1, fun h => by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [happ]
    refine legal_snoc h1 ?_
    rw [h2, hx]
    simp [actives]
    omega
  · rw [happ, runFrom_snoc]
    simp only [toppleK, h3, Function.update_self, Function.update_idem, ptr_succ, ← hqdef]
  · rw [hstate]
    split_ifs
    · rw [Function.update_of_ne hne.symm, Function.update_self]
    · rw [Function.update_self]
  · intro z hz
    rw [hstate]
    split_ifs
    · by_cases h : z = nbr x e
      · subst h
        rw [Function.update_self]
        exact Or.inr (gain_arrive _)
      · rw [Function.update_of_ne h, Function.update_of_ne hz]
        exact Or.inl rfl
    · rw [Function.update_of_ne hz]
      exact Or.inl rfl
  · intro hk
    rw [hstate, ite_eq_left hk, hdir, Function.update_self]
    exact gain_arrive _

/-- The topplings at `x` which perform the jumps of one visit of the walk. -/
lemma one_visit {l : List (Site d)} (hl : Legal η ξ l) (x : Site d)
    (hI : {i | ξ.1 x i ≠ none}.Infinite) {n j : ℕ} (a b : Bool)
    (hb : b = gapBit (ξ.1 x) (n + a.toNat))
    (hp : (runFrom η ξ l).2 x = ptr (ξ.1 x) n) (hx : (runFrom η ξ l).1 x = some j)
    (hj : 1 + a.toNat ≤ j) :
    ∃ r, (a = false → b = false → r = 1) ∧
      Legal η ξ (l ++ List.replicate r x) ∧
      (runFrom η ξ (l ++ List.replicate r x)).2
        = Function.update (runFrom η ξ l).2 x (ptr (ξ.1 x) (n + a.toNat + (!b).toNat)) ∧
      (∃ j', (runFrom η ξ (l ++ List.replicate r x)).1 x = some j' ∧ b.toNat ≤ j') ∧
      (∀ z, z ≠ x → Grows ((runFrom η ξ l).1 z)
        ((runFrom η ξ (l ++ List.replicate r x)).1 z)) ∧
      (∀ c, c < a.toNat + (!b).toNat → ξ.2 x (jumpAt (ξ.1 x) (n + c)) = true →
        Gain ((runFrom η ξ l).1 (x + jumpDir (ξ.1 x) (n + c)))
          ((runFrom η ξ (l ++ List.replicate r x)).1 (x + jumpDir (ξ.1 x) (n + c)))) := by
  have hne : ∀ m, x + jumpDir (ξ.1 x) m ≠ x := by
    intro m h
    have hm : ξ.1 x (jumpAt (ξ.1 x) m) ≠ none := Nat.nth_mem_of_infinite hI m
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hm
    unfold jumpDir at h
    rw [he] at h
    exact nbr_ne x e ((add_nbr_zero x e).symm.trans h)
  have hnogap : ∀ m, gapBit (ξ.1 x) m = false → ptr (ξ.1 x) m = jumpAt (ξ.1 x) m := by
    intro m h
    have h1 := ptr_le hI m
    rw [gapBit_eq, decide_eq_false_iff_not] at h
    omega
  cases a
  · simp only [Bool.toNat_false, add_zero, zero_add] at hb hj ⊢
    cases b
    · have h0 := hnogap n hb.symm
      obtain ⟨r, hr, h1, h2, h3, h4, h5⟩ :=
        one_jump hl x hI hp hx hj fun h => absurd h0 (Nat.ne_of_lt h)
      refine ⟨r, fun _ _ => hr h0, h1, h2, ⟨_, h3, Nat.zero_le _⟩, h4, fun c hc hk => ?_⟩
      obtain rfl : c = 0 := by simpa using hc
      exact h5 hk
    · refine ⟨0, fun _ h => by simp at h, ?_⟩
      simp only [List.replicate_zero, List.append_nil, Bool.not_true, Bool.toNat_false, add_zero,
        Bool.toNat_true]
      refine ⟨hl, ?_, ⟨j, hx, hj⟩, fun z _ => Or.inl rfl, fun c hc => by omega⟩
      rw [← hp, Function.update_eq_self]
  · simp only [Bool.toNat_true] at hb hj ⊢
    obtain ⟨r, -, h1, h2, h3, h4, h5⟩ := one_jump hl x hI hp hx (by omega) fun _ => by omega
    cases b
    · have h0 := hnogap (n + 1) hb.symm
      obtain ⟨r', -, h1', h2', h3', h4', h5'⟩ := one_jump h1 x hI (n := n + 1) (j := j - 1)
        (by rw [h2, Function.update_self]) h3 (by omega) fun h => absurd h0 (Nat.ne_of_lt h)
      have happ : l ++ List.replicate (r + r') x
          = (l ++ List.replicate r x) ++ List.replicate r' x := by
        rw [List.replicate_add, List.append_assoc]
      refine ⟨r + r', fun h => by simp at h, ?_⟩
      rw [happ]
      refine ⟨h1', ?_, ⟨_, h3', Nat.zero_le _⟩, fun z hz => (h4 z hz).trans (h4' z hz),
        fun c hc hk => ?_⟩
      · rw [h2', h2, Function.update_idem]
        rfl
      · simp only [Bool.not_false, Bool.toNat_true] at hc
        obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
        · exact (h5 hk).grows_right (h4' _ (hne _))
        · exact (h5' hk).grows_left (h4 _ (hne _))
    · refine ⟨r, fun h => by simp at h, h1, h2, ⟨_, h3, by simp; omega⟩, h4, fun c hc hk => ?_⟩
      simp only [Bool.not_true, Bool.toNat_false, add_zero] at hc
      obtain rfl : c = 0 := by omega
      exact h5 hk

/-! ## The walk and the ancestors -/

lemma gen_mono : Monotone gen := fun _ _ h => Index.gen_mono h

lemma iterate_parent_le (m c : ℕ) : parent^[m] c ≤ c := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    unfold parent
    omega

lemma below_zero (k : ℕ) : Below 0 k := by
  have h0 : gen 0 = 0 := by simp [gen, Nat.log2_def]
  exact ⟨by omega, by rw [h0, Nat.sub_zero]; exact parent_iterate_gen k⟩

lemma below_parent {c k : ℕ} (h : Below c k) (hc : c ≠ 0) : Below (parent c) k := by
  have hg := gen_eq_gen_parent_add_one hc
  have h1 := h.1
  refine ⟨by omega, ?_⟩
  rw [show gen k - gen (parent c) = (gen k - gen c) + 1 by omega,
    Function.iterate_succ_apply', h.2]

lemma le_parent {K c k : ℕ} (hK : Below K k) (hc : Below c k) (h : K < c) : K ≤ parent c := by
  have hc0 : c ≠ 0 := by omega
  have hg := gen_eq_gen_parent_add_one hc0
  have hle := gen_mono h.le
  have hne : gen K ≠ gen c := by
    intro he
    have h2 := hK.2
    rw [he, hc.2] at h2
    omega
  have hp := below_parent hc hc0
  have h2 : parent^[gen (parent c) - gen K] (parent^[gen k - gen (parent c)] k) = K := by
    rw [← Function.iterate_add_apply,
      show gen (parent c) - gen K + (gen k - gen (parent c)) = gen k - gen K from by
        have := hp.1
        omega]
    exact hK.2
  rw [hp.2] at h2
  exact h2 ▸ iterate_parent_le _ _

lemma alive_below {κ : KEnv d} {ω' : Marks d} {i k : ℕ}
    (hk : Alive false ⊤ (walkMarks false κ ω') k) (h : Below i k) :
    Alive false ⊤ (walkMarks false κ ω') i := by
  have key : ∀ m, Alive false ⊤ (walkMarks false κ ω') (parent^[m] k) := by
    intro m
    induction m with
    | zero => exact hk
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      by_cases h0 : parent^[m] k = 0
      · rw [h0] at ih ⊢
        exact ih
      · exact ((alive_iff false _ h0).1 ih).1
  have := key (gen k - gen i)
  rwa [h.2] at this

lemma node_of_alive {κ : KEnv d} {ω' : Marks d} {i : ℕ}
    (h : Alive false ⊤ (walkMarks false κ ω') i) :
    ∃ l, nodeW false κ ω' i = some (pos (walkMarks false κ ω') i, l) := by
  have I := matchInv false κ ω' (i + 1)
  obtain ⟨⟨y, l⟩, hn⟩ := Option.isSome_iff_exists.1 ((I.alive i (Nat.lt_succ_self i)).1 h)
  have hy := (I.node i (Nat.lt_succ_self i) y l hn).1
  exact ⟨l, by rw [hy]; exact hn⟩

/-- A vertex which is not at `y` changes nothing at `y`. -/
lemma frame (κ : KEnv d) (ω' : Marks d) (K : ℕ) (y : Site d)
    (h : ∀ l, nodeW false κ ω' K ≠ some (y, l)) :
    (walkAfter false κ ω' (K + 1)).used y = (walkAfter false κ ω' K).used y ∧
      (walkAfter false κ ω' (K + 1)).bit y = (walkAfter false κ ω' K).bit y := by
  rcases step_cases false κ ω' K with ⟨-, h1, h2⟩ | ⟨z, e, keep, -, -, hS, hn⟩
  · rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · have hyz : y ≠ z := fun he => h _ (he ▸ hn)
    rw [hS]
    exact ⟨Function.update_of_ne hyz _ _, Function.update_of_ne hyz _ _⟩

end ReturnVia

open ReturnVia in
theorem ReturnViaStmt_holds : ReturnViaStmt := by
  intro d v η ξ ω' _ hheld hinf ω k hk0 halive hpos hfirst
  set κ := envFrom η v ξ with hκ
  set S : Set (Site d) := (fun i => v + pos ω i) '' {i | Below i k ∧ i ≠ k ∧ i ≠ 0} with hS
  set W := walkAfter false κ ω' with hW
  set Y : Set (Site d) := {y | ∃ i, Below i k ∧ i ≠ k ∧ pos ω i = y} with hY
  let old : ℕ → Site d → Bool := fun i y => ((W i).bit y).getD (κ.1.1 y)
  let Inv : ℕ → (Site d → Option ℕ) × (Site d → ℕ) → Prop := fun i s =>
    (∀ y ∈ Y, s.2 (v + y) = ptr (ξ.1 (v + y)) ((W i).used y)) ∧
    (∀ y ∈ Y, (old i y).toNat ≤ cnt (s.1 (v + y))) ∧
    ∃ j, s.1 (v + pos ω i) = some j ∧ 1 + (old i (pos ω i)).toNat ≤ j
  have h0Y : (0 : Site d) ∈ Y := ⟨0, below_zero k, Ne.symm hk0, by simp [pos]⟩
  have reach : ∀ i, Below i k → ∃ L : List (Site d), Legal η ξ L ∧
      (i = 0 ∧ L = [] ∨ i ≠ 0 ∧ ∃ l, L = v :: l ∧ ∀ x ∈ l, x ∈ S) ∧
      Inv i (runFrom η ξ L) := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hc
      by_cases hc0 : c = 0
      · subst hc0
        have hW0 : W 0 = ⟨fun _ => 0, fun _ => none, fun _ => none, ω'⟩ := rfl
        refine ⟨[], fun _ h => absurd h (Nat.not_lt_zero _), Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
        · intro y _
          rw [hW0]
          rfl
        · intro y _
          have : old 0 y = decide (η (v + y) = none) := by
            show ((W 0).bit y).getD (κ.1.1 y) = _
            rw [hW0]
            rfl
          rw [this]
          show _ ≤ cnt (η (v + y))
          rcases η (v + y) with _ | m <;> simp [cnt]
        · have hv : η v = some 1 := hheld.1
          have : old 0 (0 : Site d) = false := by
            show ((W 0).bit 0).getD (κ.1.1 0) = _
            rw [hW0]
            show decide (η (v + 0) = none) = false
            simp [hv]
          have hp0 : pos ω 0 = 0 := by simp [pos]
          refine ⟨1, ?_, ?_⟩
          · rw [hp0, add_zero]
            exact hv
          · rw [hp0, this]
            rfl
      set i := parent c with hi
      have hic : i < c := by
        simp only [hi, parent]
        omega
      have hib : Below i k := below_parent hc hc0
      have hck : c ≤ k := by
        rw [← hc.2]
        exact iterate_parent_le _ _
      have hik : i ≠ k := by omega
      obtain ⟨L, hL, hshape, hptr, hcnt, j, hj, hj1⟩ := ih i hic hib
      have hai := alive_below halive hib
      have hac := alive_below halive hc
      obtain ⟨li, hni⟩ := node_of_alive hai
      obtain ⟨lc, hnc⟩ := node_of_alive hac
      change nodeW false κ ω' i = some (pos ω i, li) at hni
      change nodeW false κ ω' c = some (pos ω c, lc) at hnc
      have hiY : pos ω i ∈ Y := ⟨i, hib, hik, rfl⟩
      have hcY : pos ω c ∈ Y := by
        by_cases h : c = k
        · rw [h, hpos]
          exact h0Y
        · exact ⟨c, hc, h, rfl⟩
      set y := pos ω i with hy
      set x := v + y with hx
      set n := (W i).used y with hn
      set a := old i y with ha
      set b := gapBit (ξ.1 x) (n + a.toNat) with hb
      -- what the walk does at the parent
      have hstep : W (i + 1) = procW false κ ω' (W i) i y (ω' i).1 true ∨
          ∃ e keep, W (i + 1) = procW false κ ω' (W i) i y e keep := by
        rcases step_cases false κ ω' i with ⟨h, -⟩ | ⟨z, e, keep, -, -, hSt, hnz⟩
        · rw [h] at hni
          exact absurd hni (by simp)
        · rw [hni] at hnz
          obtain ⟨hz, -⟩ := Prod.mk.inj (Option.some.inj hnz)
          exact Or.inr ⟨e, keep, hz ▸ hSt⟩
      obtain ⟨e, keep, hproc⟩ : ∃ e keep, W (i + 1) = procW false κ ω' (W i) i y e keep := by
        rcases hstep with h | h
        · exact ⟨_, _, h⟩
        · exact h
      have hold : oldW false κ (W i) y i = a := by simp [oldW, ha, old]
      have hfresh : freshW false κ (W i) y i = b := by
        unfold freshW
        rw [hold]
        rfl
      have hused' : (W (i + 1)).used y = n + a.toNat + (!b).toNat := by
        rw [hproc]
        simp only [procW, Function.update_self, hold, hfresh, ← hn]
      have hbit' : (W (i + 1)).bit y = some b := by
        rw [hproc]
        simp only [procW, Function.update_self, hfresh]
      -- the child
      obtain ⟨z, lz, hz, hlt, hjump, hkeep⟩ := node_source false κ ω' hc0 hnc
      rw [← hi] at hz hjump hkeep
      rw [hni] at hz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hz)
      change y + jumpDir (ξ.1 x) (n + childNo c) = pos ω c at hjump
      change ξ.2 x (jumpAt (ξ.1 x) (n + childNo c)) = true at hkeep
      have hlen : li.length = a.toNat + (!b).toNat := by
        have h := (node_list false κ ω' hni).1
        change (W (i + 1)).used y = n + li.length at h
        omega
      rw [hlen] at hlt
      -- the topplings
      obtain ⟨r, hr1, hL', hptr', ⟨j', hj', hbj'⟩, hgrow, hgain⟩ :=
        one_visit hL x (hinf x) a b hb (hptr y hiY) hj hj1
      -- the sites of the ancestors do not change between the parent and the child
      have hframe : ∀ y' ∈ Y, (W c).used y' = (W (i + 1)).used y' ∧
          (W c).bit y' = (W (i + 1)).bit y' := by
        rintro y' ⟨i', hi'b, hi'k, hi'y⟩
        have : ∀ K, i + 1 ≤ K → K ≤ c → (W K).used y' = (W (i + 1)).used y' ∧
            (W K).bit y' = (W (i + 1)).bit y' := by
          intro K hK
          induction K, hK using Nat.le_induction with
          | base => exact fun _ => ⟨rfl, rfl⟩
          | succ K hK ihK =>
            intro hKc
            have hnot : ∀ l, nodeW false κ ω' K ≠ some (y', l) := by
              intro l hl
              have hsome : ((walkAfter false κ ω' (K + 1)).node K).isSome = true := by
                change (nodeW false κ ω' K).isSome = true
                rw [hl]
                rfl
              have I := matchInv false κ ω' (K + 1)
              have haK := (I.alive K (Nat.lt_succ_self K)).2 hsome
              have hpK : pos ω K = y' := (I.node K (Nat.lt_succ_self K) y' l hl).1
              have hKk : Below K k :=
                hfirst i' K hi'b hi'k (by omega) haK (hpK.trans hi'y.symm)
              have := le_parent hKk hc (by omega : K < c)
              omega
            have h1 := frame κ ω' K y' hnot
            have h2 := ihK (by omega)
            exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        exact this c (by omega) le_rfl
      have hother : ∀ y' ∈ Y, y' ≠ y → (W c).used y' = (W i).used y' ∧
          (W c).bit y' = (W i).bit y' := by
        intro y' hy' hne
        have h1 := hframe y' hy'
        have h2 := frame κ ω' i y' fun l hl => by
          rw [hni] at hl
          exact hne (Prod.mk.inj (Option.some.inj hl)).1.symm
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      have hvne : ∀ y', y' ≠ y → v + y' ≠ x := fun y' h h' => h (add_left_cancel h')
      refine ⟨L ++ List.replicate r x, hL', Or.inr ⟨hc0, ?_⟩, ?_, ?_, ?_⟩
      · rcases hshape with ⟨h0, rfl⟩ | ⟨h0, l, rfl, hl⟩
        · have hy0 : y = 0 := by rw [hy, h0]; simp [pos]
          have ha0 : a = false := by
            have hW0 : W 0 = ⟨fun _ => 0, fun _ => none, fun _ => none, ω'⟩ := rfl
            have hv : η v = some 1 := hheld.1
            show ((W i).bit y).getD (κ.1.1 y) = false
            rw [h0, hy0, hW0]
            show decide (η (v + 0) = none) = false
            simp [hv]
          have hb0 : b = false := by
            rw [ha0] at hlt
            cases h : b
            · rfl
            · rw [h] at hlt
              simp at hlt
          refine ⟨[], ?_, by simp⟩
          rw [hr1 ha0 hb0]
          simp [hx, hy0]
        · refine ⟨l ++ List.replicate r x, rfl, fun x' hx' => ?_⟩
          rcases List.mem_append.1 hx' with h | h
          · exact hl x' h
          · rw [List.eq_of_mem_replicate h]
            exact ⟨i, ⟨hib, hik, h0⟩, rfl⟩
      · intro y' hy'
        rw [hptr']
        by_cases h : y' = y
        · subst h
          rw [← hx, Function.update_self, (hframe _ hy').1, hused']
        · rw [Function.update_of_ne (hvne y' h), (hother y' hy' h).1]
          exact hptr y' hy'
      · intro y' hy'
        by_cases h : y' = y
        · subst h
          have : old c y = b := by
            show ((W c).bit y).getD (κ.1.1 y) = b
            rw [(hframe _ hy').2, hbit']
            rfl
          rw [this, ← hx, hj']
          exact hbj'
        · have : old c y' = old i y' := by
            show ((W c).bit y').getD (κ.1.1 y') = ((W i).bit y').getD (κ.1.1 y')
            rw [(hother y' hy' h).2]
          rw [this]
          exact (hcnt y' hy').trans (hgrow _ (hvne y' h)).le
      · have htarget : x + jumpDir (ξ.1 x) (n + childNo c) = v + pos ω c := by
          rw [hx, add_assoc, hjump]
        have hcy : pos ω c ≠ y := by
          intro h
          have hm : ξ.1 x (jumpAt (ξ.1 x) (n + childNo c)) ≠ none :=
            Nat.nth_mem_of_infinite (hinf x) _
          obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 hm
          have h1 : x + jumpDir (ξ.1 x) (n + childNo c) = x := by rw [htarget, h]
          unfold jumpDir at h1
          rw [he'] at h1
          exact nbr_ne x e' ((add_nbr_zero x e').symm.trans h1)
        obtain ⟨m, hm, hlt'⟩ := hgain (childNo c) hlt hkeep
        rw [htarget] at hm hlt'
        refine ⟨m, hm, ?_⟩
        have : old c (pos ω c) = old i (pos ω c) := by
          show ((W c).bit (pos ω c)).getD (κ.1.1 (pos ω c))
            = ((W i).bit (pos ω c)).getD (κ.1.1 (pos ω c))
          rw [(hother _ hcY hcy).2]
        rw [this]
        have := hcnt _ hcY
        omega
  obtain ⟨L, hL, hshape, -, -, j, hj, hj1⟩ :=
    reach k ⟨le_rfl, by rw [Nat.sub_self]; rfl⟩
  rcases hshape with ⟨h, -⟩ | ⟨-, l, rfl, hl⟩
  · exact absurd h hk0
  · refine ⟨l, hl, hL, ?_⟩
    rw [hpos, add_zero] at hj
    rw [hj]
    show 0 < j
    omega

end ArwHighDim.Seeded
