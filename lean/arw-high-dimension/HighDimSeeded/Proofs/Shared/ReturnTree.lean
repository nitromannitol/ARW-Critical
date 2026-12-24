/-
The walk with marks read as a tree, compared with legal lists of topplings from a state on the
lattice. The file records which vertices of the tree stand at a site and which jumps of the site
they have used, that every used and retained jump is a child in the tree, the conservation of
particles along a legal list, and that a legal list from a state with one held particle uses at
each site only jumps which the walk uses.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.WalkMatch
import HighDimSeeded.Proofs.Shared.Stacks

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

namespace ReturnTree

variable {d : ℕ}

/-! ## The walk: jumps emitted and vertices processed at a site -/

section Walk

variable (κ : KEnv d) (ω' : Marks d)

/-- The state of the walk after the vertices before `K`. -/
noncomputable abbrev W (K : ℕ) : WalkSt d := walkAfter false κ ω' K

/-- The processed vertices before `K` which stand at `y`. -/
noncomputable def ell (K : ℕ) (y : Site d) : Finset ℕ :=
  (Finset.range K).filter fun j => ((W κ ω' K).node j).map Prod.fst = some y

/-- The position and the children of a vertex do not change at later steps. -/
lemma node_stable {j K K' : ℕ} {a : Site d × List (Site d × Bool)}
    (h : (W κ ω' K).node j = some a) (hK : K ≤ K') : (W κ ω' K').node j = some a := by
  have hj : j < K := by
    by_contra hc
    rw [walkAfter_node_none false κ ω' (not_lt.1 hc)] at h
    exact absurd h (by simp)
  rw [(walkAfter_stable false κ ω' (lt_of_lt_of_le hj hK)).1,
    ← (walkAfter_stable false κ ω' hj).1]
  exact h

/-- One step of the walk changes nothing, or processes the vertex `K`. -/
lemma step_cases (K : ℕ) :
    ((W κ ω' (K + 1)).used = (W κ ω' K).used ∧ (W κ ω' (K + 1)).bit = (W κ ω' K).bit ∧
      (W κ ω' (K + 1)).node = (W κ ω' K).node) ∨
    ∃ y e keep, W κ ω' (K + 1) = procW false κ ω' (W κ ω' K) K y e keep := by
  have hs : W κ ω' (K + 1) = walkStep false κ ω' (W κ ω' K) K := walkAfter_succ false κ ω' K
  cases h : intoW ω' (W κ ω' K) K with
  | none =>
    rw [walkStep_none false κ ω' _ _ h] at hs
    exact Or.inl (by rw [hs]; exact ⟨rfl, rfl, rfl⟩)
  | some t =>
    obtain ⟨y, e, keep⟩ := t
    by_cases hk : K = 0 ∨ keep = true
    · rw [walkStep_proc false κ ω' _ _ y e keep h hk] at hs
      exact Or.inr ⟨y, e, keep, hs⟩
    · rw [walkStep_kill false κ ω' _ _ y e keep h hk] at hs
      exact Or.inl (by rw [hs]; exact ⟨rfl, rfl, rfl⟩)

/-- The number of jumps used at a site increases with the number of steps. -/
lemma used_mono (y : Site d) : Monotone fun K => (W κ ω' K).used y := by
  refine monotone_nat_of_le_succ fun K => ?_
  rcases step_cases κ ω' K with ⟨h, -, -⟩ | ⟨z, e, keep, h⟩
  · exact le_of_eq (by rw [h])
  · show _ ≤ (W κ ω' (K + 1)).used y
    rw [h]
    simp only [procW, Function.update_apply]
    split_ifs with hy
    · subst hy
      omega
    · exact le_rfl

/-- The jumps used at a site are one for each vertex there, the sleeper, less the last jump if a
sleep comes before it. -/
def Count (K : ℕ) : Prop :=
  ∀ y, ((W κ ω' K).bit y = none → (W κ ω' K).used y = 0 ∧ (ell κ ω' K y).card = 0) ∧
    ∀ b, (W κ ω' K).bit y = some b →
      (W κ ω' K).used y + b.toNat = (ell κ ω' K y).card + (κ.1.1 y).toNat ∧
        (b = true → gapBit (κ.1.2 y) ((W κ ω' K).used y) = true)

/-- Every used jump of a site is a child of a vertex there, by an injective choice. -/
def Kids (K : ℕ) : Prop :=
  ∃ f : Site d × ℕ → ℕ,
    (∀ p : Site d × ℕ, p.2 < (W κ ω' K).used p.1 → f p ≠ 0 ∧ parent (f p) < K ∧
      ∃ l, (W κ ω' K).node (parent (f p)) = some (p.1, l) ∧
        l[childNo (f p)]? = some (outW κ p.1 p.2)) ∧
    Set.InjOn f {p | p.2 < (W κ ω' K).used p.1}

/-- A step which processes nothing keeps the vertices at every site. -/
lemma ell_of_node_eq (K : ℕ) (h : (W κ ω' (K + 1)).node = (W κ ω' K).node) (y : Site d) :
    ell κ ω' (K + 1) y = ell κ ω' K y := by
  have h0 : (W κ ω' K).node K = none := walkAfter_node_none false κ ω' le_rfl
  unfold ell
  rw [h, Finset.range_add_one, Finset.filter_insert, ite_eq_right]
  rw [h0]
  simp

/-- A step which processes a vertex at `y` adds one vertex at `y`. -/
lemma ell_card_proc (K : ℕ) (y : Site d) (l : List (Site d × Bool))
    (h : (W κ ω' (K + 1)).node = Function.update (W κ ω' K).node K (some (y, l)))
    (z : Site d) :
    (ell κ ω' (K + 1) z).card = (ell κ ω' K z).card + if z = y then 1 else 0 := by
  have h1 : (Finset.range K).filter
      (fun j => ((W κ ω' (K + 1)).node j).map Prod.fst = some z) = ell κ ω' K z := by
    refine Finset.filter_congr fun j hj => ?_
    rw [h, Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.1 hj))]
  have h2 : ((W κ ω' (K + 1)).node K).map Prod.fst = some y := by
    rw [h, Function.update_self]
    rfl
  have h3 : K ∉ ell κ ω' K z := fun hc =>
    absurd (Finset.mem_range.1 (Finset.mem_filter.1 hc).1) (lt_irrefl K)
  have h4 : ell κ ω' (K + 1) z =
      if z = y then insert K (ell κ ω' K z) else ell κ ω' K z := by
    conv_lhs => unfold ell
    rw [Finset.range_add_one, Finset.filter_insert, h1, h2]
    by_cases hz : z = y
    · rw [ite_eq_left (by rw [hz]), ite_eq_left hz]
    · rw [ite_eq_right (fun hc => hz (Option.some.inj hc).symm), ite_eq_right hz]
  rw [h4]
  split_ifs
  · rw [Finset.card_insert_of_notMem h3]
  · rfl

/-- The relation `Count` holds after any number of steps. -/
lemma count (K : ℕ) : Count κ ω' K := by
  induction K with
  | zero =>
    intro y
    refine ⟨fun _ => ⟨rfl, rfl⟩, fun b hb => ?_⟩
    exact absurd (show (none : Option Bool) = some b from hb) (by simp)
  | succ K ih =>
    intro z
    rcases step_cases κ ω' K with ⟨hu, hb, hn⟩ | ⟨y, e, keep, h⟩
    · rw [hu, hb, ell_of_node_eq κ ω' K hn z]
      exact ih z
    have hn : (W κ ω' (K + 1)).node = Function.update (W κ ω' K).node K
        (some (y, listW false κ (W κ ω' K) y K)) := by rw [h]; rfl
    have hc := ell_card_proc κ ω' K y _ hn z
    have hu : (W κ ω' (K + 1)).used z =
        if z = y then (W κ ω' K).used y + (oldW false κ (W κ ω' K) y K).toNat +
          (!freshW false κ (W κ ω' K) y K).toNat else (W κ ω' K).used z := by
      rw [h]
      simp only [procW, Function.update_apply]
    have hb : (W κ ω' (K + 1)).bit z =
        if z = y then some (freshW false κ (W κ ω' K) y K) else (W κ ω' K).bit z := by
      rw [h]
      simp only [procW, Function.update_apply]
    by_cases hz : z = y
    swap
    · rw [ite_eq_right hz] at hu hb
      rw [ite_eq_right hz, add_zero] at hc
      rw [hu, hb, hc]
      exact ih z
    subst z
    rw [ite_eq_left rfl] at hu hb hc
    refine ⟨fun h0 => absurd (hb.symm.trans h0) (by simp), fun b hbb => ?_⟩
    have hbf : freshW false κ (W κ ω' K) y K = b := Option.some.inj (hb.symm.trans hbb)
    have hfr : freshW false κ (W κ ω' K) y K = gapBit (κ.1.2 y)
        ((W κ ω' K).used y + (oldW false κ (W κ ω' K) y K).toNat) := rfl
    have hsum : (W κ ω' K).used y + (oldW false κ (W κ ω' K) y K).toNat
        = (ell κ ω' K y).card + (κ.1.1 y).toNat := by
      have hold : oldW false κ (W κ ω' K) y K = ((W κ ω' K).bit y).getD (κ.1.1 y) := by
        simp [oldW]
      rw [hold]
      cases hbit : (W κ ω' K).bit y with
      | none =>
        have := (ih y).1 hbit
        rw [this.1, this.2]
        rfl
      | some b0 => exact ((ih y).2 b0 hbit).1
    rw [hu, hc, hbf]
    refine ⟨?_, fun hbt => ?_⟩
    · rw [hsum]
      cases b <;> simp <;> omega
    · rw [hbt] at hbf ⊢
      rw [hfr] at hbf
      simpa using hbf

/-- The children of a processed vertex are the jumps which it adds to `used`. -/
lemma listW_get (s : WalkSt d) (y : Site d) (k c : ℕ)
    (hc : c < (oldW false κ s y k).toNat + (!freshW false κ s y k).toNat) :
    c < 2 ∧ (listW false κ s y k)[c]? = some (outW κ y (s.used y + c)) := by
  unfold listW
  revert hc
  cases oldW false κ s y k <;> cases freshW false κ s y k <;> intro hc <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true] at hc
  · obtain rfl : c = 0 := by omega
    simp
  · omega
  · obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp
    · simp
  · obtain rfl : c = 0 := by omega
    simp

/-- The relation `Kids` holds after any number of steps. -/
lemma kids (K : ℕ) : Kids κ ω' K := by
  induction K with
  | zero => exact ⟨fun _ => 0, fun p hp => absurd hp (Nat.not_lt_zero _), fun p hp =>
      absurd hp (Nat.not_lt_zero _)⟩
  | succ K ih =>
    obtain ⟨f, hf, hinj⟩ := ih
    rcases step_cases κ ω' K with ⟨hu, -, hn⟩ | ⟨y, e, keep, h⟩
    · refine ⟨f, ?_, ?_⟩
      · rw [hu, hn]
        intro p hp
        obtain ⟨h1, h2, h3⟩ := hf p hp
        exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
      · rw [hu]
        exact hinj
    set n := (W κ ω' K).used y with hndef
    set t := (oldW false κ (W κ ω' K) y K).toNat +
      (!freshW false κ (W κ ω' K) y K).toNat with htdef
    have hn : (W κ ω' (K + 1)).node = Function.update (W κ ω' K).node K
        (some (y, listW false κ (W κ ω' K) y K)) := by rw [h]; rfl
    have hu : ∀ z, (W κ ω' (K + 1)).used z = if z = y then n + t else (W κ ω' K).used z := by
      intro z
      rw [h, htdef, ← add_assoc]
      simp only [procW, Function.update_apply, hndef]
    let New : Site d × ℕ → Prop := fun p => p.1 = y ∧ n ≤ p.2 ∧ p.2 < n + t
    classical
    let g : Site d × ℕ → ℕ := fun p => if New p then 2 * K + 1 + (p.2 - n) else f p
    have hnew : ∀ p, New p → g p ≠ 0 ∧ parent (g p) = K ∧ childNo (g p) = p.2 - n ∧
        (listW false κ (W κ ω' K) y K)[p.2 - n]? = some (outW κ p.1 p.2) := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hp
      obtain ⟨hc2, hget⟩ := listW_get κ (W κ ω' K) y K (p.2 - n) (by omega)
      have hg : g p = 2 * K + 1 + (p.2 - n) := ite_eq_left ⟨h1, h2, h3⟩
      refine ⟨by omega, by rw [hg]; unfold parent; omega, by rw [hg]; unfold childNo; omega, ?_⟩
      rw [hget, h1, ← hndef]
      congr 2
      omega
    have hold : ∀ p : Site d × ℕ, p.2 < (W κ ω' (K + 1)).used p.1 → ¬ New p →
        p.2 < (W κ ω' K).used p.1 := by
      intro p hp hpn
      rw [hu] at hp
      split_ifs at hp with h1
      · rw [h1, ← hndef]
        by_contra hc
        exact hpn ⟨h1, not_lt.1 hc, hp⟩
      · exact hp
    refine ⟨g, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
    · by_cases hpn : New p
      · obtain ⟨h1, h2, h3, h4⟩ := hnew p hpn
        refine ⟨h1, by omega, listW false κ (W κ ω' K) y K, ?_, by rw [h3]; exact h4⟩
        rw [h2, hn, Function.update_self, hpn.1]
      · have hg : g p = f p := ite_eq_right hpn
        obtain ⟨h1, h2, l, h3, h4⟩ := hf p (hold p hp hpn)
        rw [hg]
        refine ⟨h1, Nat.lt_succ_of_lt h2, l, ?_, h4⟩
        rw [hn, Function.update_of_ne (Nat.ne_of_lt h2), h3]
    · by_cases hpn : New p <;> by_cases hqn : New q
      · have h1 : g p = 2 * K + 1 + (p.2 - n) := ite_eq_left hpn
        have h2 : g q = 2 * K + 1 + (q.2 - n) := ite_eq_left hqn
        have := hpn.2.1
        have := hqn.2.1
        exact Prod.ext (hpn.1.trans hqn.1.symm) (by omega)
      · have h2 := (hf q (hold q hq hqn)).2.1
        rw [← show g q = f q from ite_eq_right hqn, ← hpq, (hnew p hpn).2.1] at h2
        exact absurd h2 (lt_irrefl K)
      · have h2 := (hf p (hold p hp hpn)).2.1
        rw [← show g p = f p from ite_eq_right hpn, hpq, (hnew q hqn).2.1] at h2
        exact absurd h2 (lt_irrefl K)
      · rw [show g p = f p from ite_eq_right hpn, show g q = f q from ite_eq_right hqn] at hpq
        exact hinj (hold p hp hpn) (hold q hq hqn) hpq

/-- A retained jump which is used before `K` is a processed vertex before `2K + 1`. -/
lemma child_node (K : ℕ) (f : Site d × ℕ → ℕ)
    (hf : ∀ p : Site d × ℕ, p.2 < (W κ ω' K).used p.1 → f p ≠ 0 ∧ parent (f p) < K ∧
      ∃ l, (W κ ω' K).node (parent (f p)) = some (p.1, l) ∧
        l[childNo (f p)]? = some (outW κ p.1 p.2))
    (p : Site d × ℕ) (hp : p.2 < (W κ ω' K).used p.1)
    (hret : κ.2 p.1 (jumpAt (κ.1.2 p.1) p.2) = true) :
    f p < 2 * K + 1 ∧ ∃ l, (W κ ω' (2 * K + 1)).node (f p) =
      some (p.1 + jumpDir (κ.1.2 p.1) p.2, l) := by
  obtain ⟨h0, hpar, l, hl, hget⟩ := hf p hp
  have hlt : f p < 2 * K + 1 := by
    unfold parent at hpar
    omega
  have hle : parent (f p) < f p := by
    unfold parent
    omega
  have hl' : (W κ ω' (f p)).node (parent (f p)) = some (p.1, l) := by
    rw [(walkAfter_stable false κ ω' hle).1, ← (walkAfter_stable false κ ω' hpar).1]
    exact hl
  have hinto : intoW ω' (W κ ω' (f p)) (f p) = some (p.1 + jumpDir (κ.1.2 p.1) p.2,
      jumpDir (κ.1.2 p.1) p.2, true) := by
    unfold intoW
    rw [ite_eq_right h0, hl', Option.bind_some, hget]
    simp [outW, hret]
  have hs : W κ ω' (f p + 1) = walkStep false κ ω' (W κ ω' (f p)) (f p) :=
    walkAfter_succ false κ ω' (f p)
  rw [walkStep_proc false κ ω' _ _ _ _ _ hinto (Or.inr rfl)] at hs
  have hnode : (W κ ω' (f p + 1)).node (f p) = some (p.1 + jumpDir (κ.1.2 p.1) p.2,
      listW false κ (W κ ω' (f p)) (p.1 + jumpDir (κ.1.2 p.1) p.2) (f p)) := by
    rw [hs]
    exact Function.update_self ..
  exact ⟨hlt, _, node_stable κ ω' hnode hlt⟩

/-- The root is processed at the origin. -/
lemma root_node (K : ℕ) : ∃ l, (W κ ω' (K + 1)).node 0 = some (0, l) := by
  have hinto : intoW ω' (W κ ω' 0) 0 = some (0, (ω' 0).1, (ω' 0).2.2.2) := by
    unfold intoW
    rw [ite_eq_left rfl]
  have hs : W κ ω' (0 + 1) = walkStep false κ ω' (W κ ω' 0) 0 := walkAfter_succ false κ ω' 0
  rw [walkStep_proc false κ ω' _ _ _ _ _ hinto (Or.inl rfl)] at hs
  have h1 : (W κ ω' 1).node 0 = some (0, listW false κ (W κ ω' 0) 0 0) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hs]
    simp only [procW, Function.update_self]
  exact ⟨_, node_stable κ ω' h1 (Nat.le_add_left 1 K)⟩

end Walk

/-! ## Legal lists: conservation of particles and the sleeper -/

section Lists

variable (η : Site d → Option ℕ) (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool))

/-- The number of particles; a sleeper counts as one. -/
def mass (o : Option ℕ) : ℕ := o.getD 1

/-- The last used instruction at `z` is a sleep, or none is used and `z` starts asleep. -/
def Slept (z : Site d) (c : ℕ) : Prop :=
  (c = 0 ∧ η z = none) ∨ ∃ k, c = k + 1 ∧ ξ.1 z k = none

/-- A sleeper only under `p`, and under `p` an active site has two particles. -/
def Good (p : Prop) (o : Option ℕ) : Prop := (o = none → p) ∧ (p → ∀ n, o = some n → 2 ≤ n)

/-- The retained jumps into `z` among the first `J w` jumps of the sites `w` of `S`. -/
noncomputable def arr (S : Finset (Site d)) (J : Site d → ℕ) (z : Site d) : ℕ :=
  ∑ w ∈ S, ((Finset.range (J w)).filter fun m =>
    ξ.2 w (jumpAt (ξ.1 w) m) = true ∧ w + jumpDir (ξ.1 w) m = z).card

/-- The numbers of jumps used by the list `l`. -/
noncomputable def used (l : List (Site d)) (w : Site d) : ℕ := jc (ξ.1 w) (l.count w)

/-- Every site of `l` has an active particle when its turn comes. -/
def Legal (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length), 0 < actives ((runFrom η ξ (l.take k)).1 l[k])

/-- One more toppling at the end of a list. -/
lemma runFrom_snoc (l : List (Site d)) (x : Site d) :
    runFrom η ξ (l ++ [x]) = toppleK nbr ((fun _ => false, ξ.1), ξ.2) (runFrom η ξ l) x := by
  simp [runFrom, List.foldl_append]

/-- One more jump used at `x` adds at most one arrival. -/
lemma arr_succ (S : Finset (Site d)) (J J' : Site d → ℕ) (x : Site d) (hx : x ∈ S)
    (h : ∀ w, J' w = J w + if w = x then 1 else 0) (z : Site d) :
    arr ξ S J' z = arr ξ S J z +
      if ξ.2 x (jumpAt (ξ.1 x) (J x)) = true ∧ x + jumpDir (ξ.1 x) (J x) = z then 1 else 0 := by
  unfold arr
  rw [← Finset.add_sum_erase S _ hx, ← Finset.add_sum_erase S _ hx]
  have h1 : ∀ w ∈ S.erase x, J' w = J w := fun w hw => by
    rw [h w, ite_eq_right (Finset.ne_of_mem_erase hw), add_zero]
  rw [Finset.sum_congr rfl fun w hw => by rw [h1 w hw], h x, ite_eq_left rfl,
    Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
    omega
  · omega

/-- The number of topplings of a site after one more toppling. -/
lemma count_snoc (l : List (Site d)) (x w : Site d) :
    (l ++ [x]).count w = l.count w + if w = x then 1 else 0 := by
  by_cases h : w = x
  · subst h
    simp
  · simp [List.count_append, h, Ne.symm h]

/-- A legal list is legal before its last toppling, which has an active particle. -/
lemma legal_snoc {l : List (Site d)} {x : Site d} (h : Legal η ξ (l ++ [x])) :
    Legal η ξ l ∧ 0 < actives ((runFrom η ξ l).1 x) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have := h k (by simp; omega)
    rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at this
  · have := h l.length (by simp)
    rw [List.take_left] at this
    simpa using this

/-- The counters, the particles and the sleepers after a legal list. -/
structure Book (S : Finset (Site d)) (l : List (Site d)) : Prop where
  counter : ∀ z, (runFrom η ξ l).2 z = l.count z
  mass : ∀ z, mass ((runFrom η ξ l).1 z) + used ξ l z = mass (η z) + arr ξ S (used ξ l) z
  good : ∀ z, Good (Slept η ξ z (l.count z)) ((runFrom η ξ l).1 z)

/-- The empty list. -/
lemma book_nil (S : Finset (Site d)) : Book η ξ S [] := by
  have hu : ∀ z, used ξ [] z = 0 := fun z => by simp [used, jc]
  refine ⟨fun z => rfl, fun z => ?_, fun z => ?_⟩
  · have : arr ξ S (used ξ []) z = 0 :=
      Finset.sum_eq_zero fun w _ => by simp [hu]
    rw [this, hu]
    rfl
  · refine ⟨fun h => Or.inl ⟨rfl, h⟩, ?_⟩
    rintro (⟨-, h⟩ | ⟨k, h, -⟩) n hn
    · exact absurd (h.symm.trans hn) (by simp)
    · exact absurd h (by simp)

/-- An arrival keeps `Good`. -/
lemma good_arrive {p : Prop} {o : Option ℕ} (h : Good p o) : Good p (arrive o) := by
  cases o with
  | none => exact ⟨fun hc => absurd hc (by simp [arrive]), fun _ n hn => by
      simp [arrive] at hn; omega⟩
  | some k =>
    refine ⟨fun hc => absurd hc (by simp [arrive]), fun hp n hn => ?_⟩
    have := h.2 hp k rfl
    simp [arrive] at hn
    omega

/-- An arrival adds one particle. -/
lemma mass_arrive (o : Option ℕ) : mass (arrive o) = mass o + 1 := by
  cases o <;> rfl

/-- Conservation of particles and the sleepers, along every legal list. -/
lemma book (S : Finset (Site d)) (l : List (Site d)) (hS : ∀ x ∈ l, x ∈ S)
    (hl : Legal η ξ l) : Book η ξ S l := by
  induction l using List.reverseRecOn with
  | nil => exact book_nil η ξ S
  | append_singleton l x ih =>
    obtain ⟨hl', hact⟩ := legal_snoc η ξ hl
    have I := ih (fun y hy => hS y (List.mem_append_left _ hy)) hl'
    have hxS : x ∈ S := hS x (by simp)
    obtain ⟨n, hn, hn0⟩ : ∃ n, (runFrom η ξ l).1 x = some n ∧ 0 < n := by
      cases h : (runFrom η ξ l).1 x with
      | none => rw [h] at hact; exact absurd hact (by simp [actives])
      | some n => rw [h] at hact; exact ⟨n, rfl, by simpa [actives] using hact⟩
    have hrun : runFrom η ξ (l ++ [x]) =
        (useK nbr x (ξ.1 x (l.count x)) (ξ.2 x (l.count x)) (runFrom η ξ l).1,
          Function.update (runFrom η ξ l).2 x (l.count x + 1)) := by
      rw [runFrom_snoc, toppleK, I.counter x]
    have hcount : ∀ z, (runFrom η ξ (l ++ [x])).2 z = (l ++ [x]).count z := by
      intro z
      rw [hrun, count_snoc]
      simp only [Function.update_apply]
      split_ifs with hz
      · rw [hz]
      · rw [I.counter z, add_zero]
    have hslx : Slept η ξ x (l.count x + 1) ↔ ξ.1 x (l.count x) = none := by
      constructor
      · rintro (⟨h, -⟩ | ⟨k, hk, h⟩)
        · omega
        · obtain rfl : l.count x = k := by omega
          exact h
      · exact fun h => Or.inr ⟨_, rfl, h⟩
    cases hi : ξ.1 x (l.count x) with
    | none =>
      have hused : used ξ (l ++ [x]) = used ξ l := by
        funext w
        unfold used
        rw [count_snoc]
        split_ifs with hw
        · rw [hw, jc_succ_none hi]
        · rw [add_zero]
      have hst : (runFrom η ξ (l ++ [x])).1 =
          Function.update (runFrom η ξ l).1 x (sleepTry (some n)) := by
        rw [hrun, hi, ← hn]
        rfl
      have hm : mass (sleepTry (some n)) = n := by
        by_cases h1 : n = 1
        · subst h1; rfl
        · rw [show sleepTry (some n) = some n by
            rcases n with _ | _ | k
            · rfl
            · exact absurd rfl h1
            · rfl]
          rfl
      refine ⟨hcount, fun z => ?_, fun z => ?_⟩
      · rw [hused, hst]
        by_cases hz : z = x
        · subst hz
          rw [Function.update_self, hm]
          have := I.mass z
          rw [hn] at this
          exact this
        · rw [Function.update_of_ne hz]
          exact I.mass z
      · rw [hst, count_snoc]
        by_cases hz : z = x
        · subst hz
          rw [Function.update_self, ite_eq_left rfl]
          refine ⟨fun _ => hslx.2 hi, fun _ m hm' => ?_⟩
          rcases n with _ | _ | k
          · exact absurd hn0 (lt_irrefl 0)
          · exact absurd hm' (by simp [sleepTry])
          · have hm2 : some (k + 2) = some m := hm'
            have := Option.some.inj hm2
            omega
        · rw [Function.update_of_ne hz, ite_eq_right hz, add_zero]
          exact I.good z
    | some e =>
      have hused : ∀ w, used ξ (l ++ [x]) w = used ξ l w + if w = x then 1 else 0 := by
        intro w
        unfold used
        rw [count_snoc]
        split_ifs with hw
        · rw [hw, jc_succ_some hi]
        · rw [add_zero, add_zero]
      have hat : jumpAt (ξ.1 x) (used ξ l x) = l.count x := jumpAt_jc (by rw [hi]; simp)
      have hdir : x + jumpDir (ξ.1 x) (used ξ l x) = nbr x e := by
        rw [show jumpDir (ξ.1 x) (used ξ l x) = nbr 0 e by
          unfold jumpDir; rw [hat, hi], add_nbr_zero]
      have harr : ∀ z, arr ξ S (used ξ (l ++ [x])) z = arr ξ S (used ξ l) z +
          if ξ.2 x (l.count x) = true ∧ nbr x e = z then 1 else 0 := by
        intro z
        rw [arr_succ ξ S _ _ x hxS hused z, hat, hdir]
      set η1 := Function.update (runFrom η ξ l).1 x (some (n - 1)) with hη1
      have hst : (runFrom η ξ (l ++ [x])).1 = if ξ.2 x (l.count x) = true then
          Function.update η1 (nbr x e) (arrive (η1 (nbr x e))) else η1 := by
        rw [hrun, hi, hη1]
        simp only [useK, hn, actives, Option.getD_some]
      have hm1 : ∀ z, mass (η1 z) + used ξ (l ++ [x]) z
          = mass (η z) + arr ξ S (used ξ l) z := by
        intro z
        rw [hused z, hη1]
        by_cases hz : z = x
        · subst hz
          rw [Function.update_self, ite_eq_left rfl]
          have := I.mass z
          rw [hn] at this
          simp only [mass, Option.getD_some] at this ⊢
          omega
        · rw [Function.update_of_ne hz, ite_eq_right hz, add_zero]
          exact I.mass z
      have hg1 : ∀ z, Good (Slept η ξ z ((l ++ [x]).count z)) (η1 z) := by
        intro z
        rw [count_snoc, hη1]
        by_cases hz : z = x
        · subst hz
          rw [Function.update_self, ite_eq_left rfl]
          refine ⟨fun h => absurd h (by simp), fun h => ?_⟩
          rw [hslx, hi] at h
          exact absurd h (by simp)
        · rw [Function.update_of_ne hz, ite_eq_right hz, add_zero]
          exact I.good z
      refine ⟨hcount, fun z => ?_, fun z => ?_⟩
      · rw [hst, harr z]
        by_cases hk : ξ.2 x (l.count x) = true
        swap
        · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.1), add_zero]
          exact hm1 z
        rw [ite_eq_left hk]
        by_cases hz : z = nbr x e
        · subst hz
          rw [Function.update_self, ite_eq_left ⟨hk, rfl⟩, mass_arrive]
          have := hm1 (nbr x e)
          omega
        · rw [Function.update_of_ne hz, ite_eq_right (fun h => hz h.2.symm), add_zero]
          exact hm1 z
      · rw [hst]
        split_ifs with hk
        · by_cases hz : z = nbr x e
          · subst hz
            rw [Function.update_self]
            exact good_arrive (hg1 _)
          · rw [Function.update_of_ne hz]
            exact hg1 z
        · exact hg1 z

end Lists

/-! ## Comparison of a legal list with the walk -/

section Compare

variable (v : Site d) (η : Site d → Option ℕ)
  (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (ω' : Marks d)

/-- The walk from `η` seen from `v`. -/
noncomputable abbrev V (K : ℕ) : WalkSt d := W (envFrom η v ξ) ω' K

/-- The stacks of the walk seen from `v`. -/
lemma env_stack (w : Site d) : (envFrom η v ξ).1.2 (w - v) = ξ.1 w := by
  funext i
  simp [envFrom]

/-- The retention bits of the walk seen from `v`. -/
lemma env_keep (w : Site d) : (envFrom η v ξ).2 (w - v) = ξ.2 w := by
  funext i
  simp [envFrom]

/-- The sleepers of the walk seen from `v`. -/
lemma env_sleep (w : Site d) : (envFrom η v ξ).1.1 (w - v) = decide (η w = none) := by
  simp [envFrom]

/-- The retained jumps into `z` are different vertices of the tree at `z - v`. -/
lemma arrivals (S : Finset (Site d)) (J : Site d → ℕ) (K : ℕ)
    (hJ : ∀ w, J w ≤ (V v η ξ ω' K).used (w - v)) (z : Site d) :
    ∃ T : Finset ℕ, T.card = arr ξ S J z ∧ 0 ∉ T ∧
      T ⊆ ell (envFrom η v ξ) ω' (2 * K + 1) (z - v) := by
  classical
  obtain ⟨f, hf, hinj⟩ := kids (envFrom η v ξ) ω' K
  let A : Finset (Σ _ : Site d, ℕ) := S.sigma fun w => (Finset.range (J w)).filter fun m =>
    ξ.2 w (jumpAt (ξ.1 w) m) = true ∧ w + jumpDir (ξ.1 w) m = z
  let g : (Σ _ : Site d, ℕ) → ℕ := fun q => f (q.1 - v, q.2)
  have hdom : ∀ q ∈ A, q.2 < (V v η ξ ω' K).used (q.1 - v) ∧
      ξ.2 q.1 (jumpAt (ξ.1 q.1) q.2) = true ∧ q.1 + jumpDir (ξ.1 q.1) q.2 = z := by
    intro q hq
    obtain ⟨-, h2⟩ := Finset.mem_sigma.1 hq
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h2
    exact ⟨lt_of_lt_of_le (Finset.mem_range.1 h3) (hJ _), h4⟩
  have hgi : Set.InjOn g A := by
    intro a ha b hb hab
    have h := hinj (x₁ := (a.1 - v, a.2)) (hdom a ha).1 (x₂ := (b.1 - v, b.2))
      (hdom b hb).1 hab
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at h1 h2
    rw [sub_left_inj] at h1
    subst h1 h2
    rfl
  refine ⟨A.image g, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hgi]
    exact Finset.card_sigma ..
  · intro h
    obtain ⟨q, hq, h0⟩ := Finset.mem_image.1 h
    exact (hf (q.1 - v, q.2) (hdom q hq).1).1 h0
  · intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨h1, h2, h3⟩ := hdom q hq
    have hret : (envFrom η v ξ).2 (q.1 - v)
        (jumpAt ((envFrom η v ξ).1.2 (q.1 - v)) q.2) = true := by
      rw [env_stack, env_keep]
      exact h2
    obtain ⟨hlt, l, hl⟩ := child_node (envFrom η v ξ) ω' K f hf (q.1 - v, q.2) h1 hret
    have hpos : q.1 - v + jumpDir ((envFrom η v ξ).1.2 (q.1 - v)) q.2 = z - v := by
      rw [env_stack, ← h3]
      abel
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, ?_⟩
    change ((W (envFrom η v ξ) ω' (2 * K + 1)).node (f (q.1 - v, q.2))).map Prod.fst = _
    rw [hl, Option.map_some]
    exact congrArg some hpos

/-- Every jump which a legal list uses is used by the walk. -/
lemma dominated (hη : HeldState v η) (l : List (Site d)) (hl : Legal η ξ l) :
    ∃ K, ∀ w, used ξ l w ≤ (V v η ξ ω' K).used (w - v) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0, fun w => by simp [used, jc]⟩
  | append_singleton l x ih =>
    obtain ⟨hl', hact⟩ := legal_snoc η ξ hl
    obtain ⟨K, hK⟩ := ih hl'
    cases hi : ξ.1 x (l.count x) with
    | none =>
      refine ⟨K, fun w => ?_⟩
      have : used ξ (l ++ [x]) w = used ξ l w := by
        unfold used
        rw [count_snoc]
        split_ifs with hw
        · rw [hw, jc_succ_none hi]
        · rw [add_zero]
      rw [this]
      exact hK w
    | some e =>
      have I := book η ξ l.toFinset l (fun y hy => List.mem_toFinset.2 hy) hl'
      have hmono : ∀ w, used ξ l w ≤ (V v η ξ ω' (2 * K + 1)).used (w - v) := fun w =>
        (hK w).trans (used_mono _ _ _ (by omega : K ≤ 2 * K + 1))
      suffices h : used ξ l x + 1 ≤ (V v η ξ ω' (2 * K + 1)).used (x - v) by
        refine ⟨2 * K + 1, fun w => ?_⟩
        unfold used
        rw [count_snoc]
        split_ifs with hw
        · rw [hw, jc_succ_some hi]
          exact h
        · rw [add_zero]
          exact hmono w
      obtain ⟨n, hn, hn0⟩ : ∃ n, (runFrom η ξ l).1 x = some n ∧ 0 < n := by
        cases h : (runFrom η ξ l).1 x with
        | none => rw [h] at hact; exact absurd hact (by simp [actives])
        | some n => rw [h] at hact; exact ⟨n, rfl, by simpa [actives] using hact⟩
      obtain ⟨T, hT, hT0, hTs⟩ := arrivals v η ξ ω' l.toFinset (used ξ l) K hK x
      have hm := I.mass x
      rw [hn] at hm
      change n + used ξ l x = _ at hm
      -- the particles of `η` at `x` are the sleeper and, at `v`, the root
      have hstart : mass (η x) + arr ξ l.toFinset (used ξ l) x ≤
          ((envFrom η v ξ).1.1 (x - v)).toNat +
            (ell (envFrom η v ξ) ω' (2 * K + 1) (x - v)).card := by
        rw [env_sleep]
        by_cases hx : x = v
        · subst hx
          obtain ⟨l0, hl0⟩ := root_node (envFrom η x ξ) ω' (2 * K)
          have h0 : 0 ∈ ell (envFrom η x ξ) ω' (2 * K + 1) (x - x) := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
            rw [hl0, sub_self]
            rfl
          have := Finset.card_le_card (Finset.insert_subset h0 hTs)
          rw [Finset.card_insert_of_notMem hT0, hT] at this
          rw [hη.1]
          simpa [mass, add_comm] using this
        · have := Finset.card_le_card hTs
          rw [hT] at this
          have h0 := hη.2 x hx
          cases h : η x with
          | none => simp [mass]; omega
          | some k =>
            rw [h] at h0
            simp only [actives, Option.getD_some] at h0
            simp [mass, h0, this]
      have hsl : n = 1 → ¬ Slept η ξ x (l.count x) := fun h1 hs => by
        have := (I.good x).2 hs n hn
        omega
      have hC := count (envFrom η v ξ) ω' (2 * K + 1) (x - v)
      cases hb : (V v η ξ ω' (2 * K + 1)).bit (x - v) with
      | none =>
        obtain ⟨-, h2⟩ := hC.1 hb
        rw [h2] at hstart
        have hσ := Bool.toNat_le ((envFrom η v ξ).1.1 (x - v))
        have hu0 : used ξ l x = 0 := by omega
        refine absurd ?_ (hsl (by omega))
        cases hc : l.count x with
        | zero =>
          refine Or.inl ⟨rfl, ?_⟩
          have : (envFrom η v ξ).1.1 (x - v) = true := by
            cases h : (envFrom η v ξ).1.1 (x - v)
            · rw [h] at hstart
              simp at hstart
              omega
            · rfl
          rw [env_sleep] at this
          simpa using this
        | succ k =>
          refine Or.inr ⟨k, rfl, ?_⟩
          by_contra hk
          obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 hk
          unfold used at hu0
          rw [hc, jc_succ_some he'] at hu0
          omega
      | some b =>
        obtain ⟨h1, h2⟩ := hC.2 b hb
        cases b with
        | false =>
          simp only [Bool.toNat_false, add_zero] at h1
          change (V v η ξ ω' (2 * K + 1)).used (x - v) = _ at h1
          omega
        | true =>
          simp only [Bool.toNat_true] at h1
          change (V v η ξ ω' (2 * K + 1)).used (x - v) + 1 = _ at h1
          by_contra hc
          have heq : (V v η ξ ω' (2 * K + 1)).used (x - v) = used ξ l x := by
            have := hmono x
            omega
          have hgap := h2 rfl
          rw [env_stack] at hgap
          change gapBit (ξ.1 x) ((V v η ξ ω' (2 * K + 1)).used (x - v)) = true at hgap
          rw [heq] at hgap
          have hat : jumpAt (ξ.1 x) (used ξ l x) = l.count x := jumpAt_jc (by rw [hi]; simp)
          unfold gapBit at hgap
          rw [decide_eq_true_eq, hat] at hgap
          refine hsl (by omega) ?_
          cases hc' : l.count x with
          | zero => rw [hc'] at hgap; exact absurd hgap (Nat.not_lt_zero _)
          | succ k =>
            refine Or.inr ⟨k, rfl, ?_⟩
            by_contra hk
            obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 hk
            have hu : used ξ l x = jc (ξ.1 x) k + 1 := by
              unfold used
              rw [hc', jc_succ_some he']
            have hk' : jumpAt (ξ.1 x) (jc (ξ.1 x) k) = k := jumpAt_jc hk
            rw [hu, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, hk', hc'] at hgap
            exact lt_irrefl _ hgap

end Compare

end ReturnTree

end ArwHighDim.Seeded
