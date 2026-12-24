/-
States of the vertices of the tree (l.122-139): a state exists exactly at an existing vertex, and
the states of the two children are read from the pattern of depth one more, after the axes are
numbered again in the order of first appearance.
-/
import HighDimSeeded.TailPieces
import HighDimSeeded.Proofs.Shared.Index

set_option autoImplicit false

open ArwMonotonicity ArwThreshold

namespace ArwHighDim.Seeded

namespace VStep

export Index (gen_lt_iff gen_bounds gen_eq gen_child gen_subIx subIx_lt_iff sub sub_zero
  sub_subIx)

/-! ## Heap indices -/

theorem sub_child (v p c : ℕ) (hc : c < 2) : sub v (2 * p + 1 + c) = 2 * sub v p + 1 + c :=
  Index.sub_child v p hc

theorem eq_child (k : ℕ) (hk : k ≠ 0) :
    ∃ p c, c < 2 ∧ k = 2 * p + 1 + c ∧ parent k = p ∧ childNo k = c :=
  ⟨parent k, childNo k, Nat.mod_lt _ two_pos, by unfold parent childNo; omega, rfl, rfl⟩

theorem alive_parent {d : ℕ} (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) (_hk : k ≠ 0)
    (ha : Alive seed h ω k) : Alive seed h ω (parent k) :=
  Index.alive_parent seed h ω k ha

/-! ## Numbering the classes of a list in the order of first appearance -/

section Classes

variable (P : ℕ → Prop) (R : ℕ → ℕ → Prop)

/-- `l` is the first member of its class. -/
def Lead (l : ℕ) : Prop := P l ∧ ∀ i < l, P i → ¬ R i l

open scoped Classical in
/-- The number of classes which appear before `n`. -/
noncomputable def numb (n : ℕ) : ℕ := ((Finset.range n).filter (Lead P R)).card

open scoped Classical in
/-- The members of the class of `j` up to `j`. -/
noncomputable def mates (j : ℕ) : Finset ℕ :=
  (Finset.range (j + 1)).filter fun i => P i ∧ R i j

open scoped Classical in
/-- The first member of the class of `j`. -/
noncomputable def fst (j : ℕ) : ℕ := if h : (mates P R j).Nonempty then (mates P R j).min' h else j

variable {P R}

theorem mem_mates {i j : ℕ} : i ∈ mates P R j ↔ i ≤ j ∧ P i ∧ R i j := by
  simp [mates]

variable (hR : Equivalence R)
include hR

theorem fst_spec {j : ℕ} (hj : P j) :
    fst P R j ≤ j ∧ Lead P R (fst P R j) ∧ R (fst P R j) j := by
  have hne : (mates P R j).Nonempty := ⟨j, mem_mates.2 ⟨le_rfl, hj, hR.refl j⟩⟩
  have hf : fst P R j = (mates P R j).min' hne := by rw [fst, dite_eq_left hne]
  have hm := mem_mates.1 ((mates P R j).min'_mem hne)
  rw [← hf] at hm
  refine ⟨hm.1, ⟨hm.2.1, fun i hi hPi hRi => ?_⟩, hm.2.2⟩
  have : fst P R j ≤ i := by
    rw [hf]
    refine Finset.min'_le _ _ (mem_mates.2 ⟨?_, hPi, hR.trans hRi hm.2.2⟩)
    omega
  omega

theorem lead_eq {a b : ℕ} (ha : Lead P R a) (hb : Lead P R b) (hab : R a b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (hb.2 a h ha.1)
  · exact h
  · exact absurd (hR.symm hab) (ha.2 b h hb.1)

omit hR in
theorem numb_lt {a b : ℕ} (ha : Lead P R a) (hab : a < b) : numb P R a < numb P R b := by
  classical
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨a, ?_, ?_⟩)
  · exact Finset.filter_subset_filter _ (Finset.range_mono hab.le)
  · simp [ha, hab]
  · simp

theorem numb_fst_eq_iff {j k : ℕ} (hj : P j) (hk : P k) :
    numb P R (fst P R j) = numb P R (fst P R k) ↔ R j k := by
  obtain ⟨-, hlj, hrj⟩ := fst_spec hR hj
  obtain ⟨-, hlk, hrk⟩ := fst_spec hR hk
  constructor
  · intro h
    have e : fst P R j = fst P R k := by
      rcases lt_trichotomy (fst P R j) (fst P R k) with h' | h' | h'
      · exact absurd h (numb_lt hlj h').ne
      · exact h'
      · exact absurd h (numb_lt hlk h').ne'
    exact hR.trans (hR.symm hrj) (e ▸ hrk)
  · intro h
    rw [lead_eq hR hlj hlk (hR.trans hrj (hR.trans h (hR.symm hrk)))]

theorem numb_fst_le {j : ℕ} (hj : P j) : numb P R (fst P R j) ≤ j := by
  classical
  refine le_trans ?_ (fst_spec hR hj).1
  exact le_trans (Finset.card_filter_le _ _) (Finset.card_range _).le

/-- A function which separates exactly the classes takes `numb n` values before `n`. -/
theorem card_image_eq_numb {α : Type} [DecidableEq α] (f : ℕ → α) (n : ℕ) (s : Finset ℕ)
    (hs : ∀ i, i ∈ s ↔ i < n ∧ P i)
    (hf : ∀ a b, a < n → b < n → P a → P b → (f a = f b ↔ R a b)) :
    (s.image f).card = numb P R n := by
  classical
  have e : s.image f = ((Finset.range n).filter (Lead P R)).image f := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hin, hPi⟩ := (hs i).1 hi
      obtain ⟨hle, hl, hr⟩ := fst_spec hR hPi
      have hfn : fst P R i < n := lt_of_le_of_lt hle hin
      exact Finset.mem_image.2 ⟨fst P R i,
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hfn, hl⟩, (hf _ _ hfn hin hl.1 hPi).2 hr⟩
    · refine Finset.image_subset_image fun l hl => ?_
      rw [Finset.mem_filter, Finset.mem_range] at hl
      exact (hs l).2 ⟨hl.1, hl.2.1⟩
  rw [e, Finset.card_image_of_injOn, numb]
  intro a ha b hb hab
  rw [Finset.coe_filter] at ha hb
  simp only [Finset.mem_range, Set.mem_ofPred_eq] at ha hb
  exact lead_eq hR ha.2 hb.2 ((hf a b ha.1 hb.1 ha.2.1 hb.2.1).1 hab)

end Classes

/-! ## The pattern of a subtree -/

variable {d : ℕ} (seed : Bool) (h : ℕ) (ω : Marks d)

/-- The vertex `i` of the subtree of `v` is a vertex other than `v`. -/
def Present (v i : ℕ) : Prop := i ≠ 0 ∧ Alive seed h ω (sub v i)

/-- The step of the vertex `i` of the subtree of `v`. -/
def stp (v i : ℕ) : Site d := (ω (sub v i)).1

/-- Two vertices of the subtree of `v` step along the same axis. -/
def Same (v i j : ℕ) : Prop := stp ω v i = stp ω v j ∨ stp ω v i = -stp ω v j

theorem same_equiv (v : ℕ) : Equivalence (Same ω v) where
  refl _ := Or.inl rfl
  symm {a b} hab := by
    rcases hab with e | e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, neg_neg])
  trans {a b c} hab hbc := by
    rcases hab with e | e <;> rcases hbc with e' | e'
    · exact Or.inl (e.trans e')
    · exact Or.inr (e.trans e')
    · exact Or.inr (by rw [e, e'])
    · exact Or.inl (by rw [e, e', neg_neg])

/-- The number of the axis of the vertex `j`. -/
noncomputable def axno (v j : ℕ) : ℕ :=
  numb (Present seed h ω v) (Same ω v) (fst (Present seed h ω v) (Same ω v) j)

open scoped Classical in
/-- The sign of the step of the vertex `j`. -/
noncomputable def sgn (v j : ℕ) : Bool :=
  decide (stp ω v j = stp ω v (fst (Present seed h ω v) (Same ω v) j))

open scoped Classical in
/-- The bits of the vertex `k` of the whole tree. -/
noncomputable def bits (k : ℕ) : Bool × Bool × Bool × Bool × Bool :=
  ((data seed h ω k).2, (ω k).2.1, decide (IsNew seed h ω k),
    decide (Alive seed h ω (2 * k + 1)), decide (Alive seed h ω (2 * k + 2)))

open scoped Classical in
theorem vraw_of_not (m v j : ℕ) (hj : ¬ (j < 2 ^ m - 1 ∧ Alive seed h ω (sub v j))) :
    vraw m seed h ω v j = none := by
  unfold sub at hj
  simp only [vraw]
  rw [ite_eq_right hj]

open scoped Classical in
theorem vraw_root (m v : ℕ) (hm : 0 < 2 ^ m - 1) (ha : Alive seed h ω v) :
    vraw m seed h ω v 0 = some ((0, true), bits seed h ω v) := by
  have e : 0 + v * 2 ^ gen 0 = v := by simpa [sub] using sub_zero v
  simp only [vraw]
  rw [ite_eq_left ⟨hm, by rw [e]; exact ha⟩, ite_eq_left trivial]
  show some (((0 : Fin (2 ^ (h + 1))), true), bits seed h ω (0 + v * 2 ^ gen 0)) = _
  rw [e]

open scoped Classical in
theorem vraw_of_pos (m v j : ℕ) (hj0 : j ≠ 0) (hj : j < 2 ^ m - 1)
    (ha : Alive seed h ω (sub v j)) :
    vraw m seed h ω v j = some ((Fin.ofNat (2 ^ (h + 1)) (axno seed h ω v j),
      sgn seed h ω v j), bits seed h ω (sub v j)) := by
  unfold sub at ha
  simp only [vraw]
  rw [ite_eq_left ⟨hj, ha⟩, ite_eq_right hj0]
  unfold axno sgn numb fst mates Lead Present Same stp bits sub
  simp only [ne_eq, and_assoc, and_imp]

theorem isSome_vraw (m v j : ℕ) (hj : j < 2 ^ m - 1) :
    (vraw m seed h ω v j).isSome = true ↔ Alive seed h ω (sub v j) := by
  by_cases ha : Alive seed h ω (sub v j)
  · refine ⟨fun _ => ha, fun _ => ?_⟩
    by_cases hj0 : j = 0
    · subst hj0
      rw [sub_zero] at ha
      rw [vraw_root seed h ω m v hj ha]
      rfl
    · rw [vraw_of_pos seed h ω m v j hj0 hj ha]
      rfl
  · rw [vraw_of_not seed h ω m v j (fun hh => ha hh.2)]
    simp [ha]

/-! ## The state of a vertex -/

theorem isState_of_alive (v : ℕ) (ha : Alive seed h ω v) :
    IsState (h := h) (fun j => vraw h seed h ω v j.val) := by
  constructor
  · rintro ⟨k, hk⟩
    dsimp only
    split
    · next hk0 =>
      subst hk0
      rw [isSome_vraw seed h ω h v 0 hk, sub_zero]
      exact ha
    · next hk0 =>
      obtain ⟨p, c, hc, rfl, hp, hcn⟩ := eq_child k hk0
      have hpk : p < 2 ^ h - 1 := by omega
      rw [hp, hcn, Bool.eq_iff_iff, isSome_vraw seed h ω h v _ hk, sub_child v p c hc]
      have hbit : ∀ st : Step h, (Node.kid (h := h) (st, bits seed h ω (sub v p)) c = true ↔
          Alive seed h ω (2 * sub v p + 1 + c)) := by
        intro st
        interval_cases c <;> simp [Node.kid, bits]
      by_cases hap : Alive seed h ω (sub v p)
      · by_cases hp0 : p = 0
        · subst hp0
          rw [sub_zero] at hap hbit ⊢
          rw [vraw_root seed h ω h v hpk hap]
          exact (hbit _).symm
        · rw [vraw_of_pos seed h ω h v p hp0 hpk hap]
          exact (hbit _).symm
      · rw [vraw_of_not seed h ω h v p (fun hh => hap hh.2)]
        simp only [Option.elim_none, Bool.false_eq_true, iff_false]
        intro hac
        have := alive_parent seed h ω (2 * sub v p + 1 + c) (by omega) hac
        have e : parent (2 * sub v p + 1 + c) = sub v p := by unfold parent; omega
        exact hap (e ▸ this)
  · rintro ⟨j, hj⟩ n hn
    dsimp only at hn
    have hs : (vraw h seed h ω v j).isSome = true := by rw [hn]; rfl
    rw [isSome_vraw seed h ω h v j hj] at hs
    by_cases hj0 : j = 0
    · subst hj0
      rw [sub_zero] at hs
      rw [vraw_root seed h ω h v hj hs] at hn
      obtain rfl := Option.some.inj hn
      exact Nat.two_pow_pos h
    · rw [vraw_of_pos seed h ω h v j hj0 hj hs] at hn
      obtain rfl := Option.some.inj hn
      have hle : axno seed h ω v j ≤ j :=
        numb_fst_le (same_equiv ω v) (P := Present seed h ω v) ⟨hj0, hs⟩
      show axno seed h ω v j % 2 ^ (h + 1) < 2 ^ h
      exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- Renumbering the subtree of a child inside the deeper pattern gives the pattern of the child. -/
theorem canon_vraw (v w : ℕ) (hw : w < 2) :
    canon (h := h) (vraw (h + 1) seed h ω v) (subIx w)
      = fun j => vraw h seed h ω (2 * v + 1 + w) j.val := by
  classical
  funext ⟨j, hj⟩
  set u := 2 * v + 1 + w with hu
  set F := vraw (h + 1) seed h ω v with hF
  have hsub : ∀ i, sub v (subIx w i) = sub u i := fun i => sub_subIx v w i hw
  have hne : ∀ i, subIx w i ≠ 0 := by
    intro i
    have : 0 < 2 ^ gen i := Nat.two_pow_pos _
    have : 0 < (w + 1) * 2 ^ gen i := Nat.mul_pos (Nat.succ_pos w) this
    unfold subIx
    omega
  have hlt : ∀ i, i < 2 ^ h - 1 → subIx w i < 2 ^ (h + 1) - 1 := fun i hi =>
    (subIx_lt_iff w i h hw).2 hi
  have hstp : ∀ i, stp ω v (subIx w i) = stp ω u i := fun i => by unfold stp; rw [hsub]
  have hsame : ∀ a b, Same ω v (subIx w a) (subIx w b) ↔ Same ω u a b := fun a b => by
    unfold Same; rw [hstp, hstp]
  have hFsome : ∀ i, i < 2 ^ h - 1 → Alive seed h ω (sub u i) →
      F (subIx w i) = some ((Fin.ofNat (2 ^ (h + 1)) (axno seed h ω v (subIx w i)),
        sgn seed h ω v (subIx w i)), bits seed h ω (sub u i)) := by
    intro i hi ha
    rw [hF, vraw_of_pos seed h ω (h + 1) v _ (hne i) (hlt i hi) (by rw [hsub]; exact ha), hsub]
  have hFnone : ∀ i, ¬ Alive seed h ω (sub u i) → F (subIx w i) = none := by
    intro i ha
    exact vraw_of_not seed h ω _ _ _ (fun hh => ha (hsub i ▸ hh.2))
  have hPv : ∀ i, i < 2 ^ h - 1 → Alive seed h ω (sub u i) →
      Present seed h ω v (subIx w i) := fun i _ ha => ⟨hne i, by rw [hsub]; exact ha⟩
  -- the axis numbers of the deeper pattern separate exactly the axes
  have hax : ∀ a b, a < 2 ^ h - 1 → b < 2 ^ h - 1 → Alive seed h ω (sub u a) →
      Alive seed h ω (sub u b) →
      (Fin.ofNat (2 ^ (h + 1)) (axno seed h ω v (subIx w a))
          = Fin.ofNat (2 ^ (h + 1)) (axno seed h ω v (subIx w b)) ↔ Same ω u a b) := by
    intro a b ha hb haa hab
    have hsmall : ∀ i, i < 2 ^ h - 1 → Alive seed h ω (sub u i) →
        axno seed h ω v (subIx w i) < 2 ^ (h + 1) := by
      intro i hi hai
      have h1 : axno seed h ω v (subIx w i) ≤ subIx w i :=
        numb_fst_le (same_equiv ω v) (hPv i hi hai)
      have h2 := hlt i hi
      omega
    rw [← hsame, ← numb_fst_eq_iff (same_equiv ω v) (hPv a ha haa) (hPv b hb hab), Fin.ext_iff]
    simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_eq_of_lt (hsmall a ha haa),
      Nat.mod_eq_of_lt (hsmall b hb hab)]
    rfl
  show canon F (subIx w) ⟨j, hj⟩ = vraw h seed h ω u j
  unfold canon
  dsimp only
  by_cases haj : Alive seed h ω (sub u j)
  swap
  · rw [hFnone j haj, vraw_of_not seed h ω h u j (fun hh => haj hh.2)]
    rfl
  obtain ⟨n, hn⟩ : ∃ n : Node h, n = ((Fin.ofNat (2 ^ (h + 1)) (axno seed h ω v (subIx w j)),
      sgn seed h ω v (subIx w j)), bits seed h ω (sub u j)) := ⟨_, rfl⟩
  have hFj : F (subIx w j) = some n := by rw [hn]; exact hFsome j hj haj
  have hn1 : n.step.1 = Fin.ofNat (2 ^ (h + 1)) (axno seed h ω v (subIx w j)) := by rw [hn]; rfl
  have hn2 : n.step.2 = sgn seed h ω v (subIx w j) := by rw [hn]; rfl
  have hn3 : n.2 = bits seed h ω (sub u j) := by rw [hn]
  rw [hFj, Option.map_some]
  by_cases hj0 : j = 0
  · subst hj0
    rw [sub_zero] at haj
    rw [ite_eq_left rfl, vraw_root seed h ω h u hj haj, hn3, sub_zero]
  rw [ite_eq_right hj0, vraw_of_pos seed h ω h u j hj0 hj haj]
  have hPu : Present seed h ω u j := ⟨hj0, haj⟩
  obtain ⟨hle, hlead, hr⟩ := fst_spec (same_equiv ω u) hPu
  set i₀ := fst (Present seed h ω u) (Same ω u) j with hi₀
  have hi₀h : i₀ < 2 ^ h - 1 := lt_of_le_of_lt hle hj
  have hmates : ((Finset.range (j + 1)).filter fun i => i ≠ 0 ∧
        (F (subIx w i)).elim false (fun m => decide (m.step.1 = n.step.1)) = true)
      = mates (Present seed h ω u) (Same ω u) j := by
    ext i
    rw [Finset.mem_filter, mem_mates, Finset.mem_range, Nat.lt_succ_iff]
    refine and_congr_right fun hij => ?_
    have hi : i < 2 ^ h - 1 := lt_of_le_of_lt hij hj
    unfold Present
    by_cases hai : Alive seed h ω (sub u i)
    · rw [hFsome i hi hai]
      have e1 : Node.step (h := h) ((Fin.ofNat (2 ^ (h + 1)) (axno seed h ω v (subIx w i)),
          sgn seed h ω v (subIx w i)), bits seed h ω (sub u i))
          = (Fin.ofNat (2 ^ (h + 1)) (axno seed h ω v (subIx w i)), sgn seed h ω v (subIx w i)) :=
        rfl
      simp only [Option.elim_some, e1, hn1, decide_eq_true_eq, hax i j hi hj hai haj, hai,
        and_true]
    · rw [hFnone i hai]
      simp [hai]
  have hmin : (if hs : (mates (Present seed h ω u) (Same ω u) j).Nonempty
      then (mates (Present seed h ω u) (Same ω u) j).min' hs else j) = i₀ := by
    rw [hi₀, fst]
  have hcard : (((Finset.range i₀).filter fun i => i ≠ 0).biUnion fun i =>
        (F (subIx w i)).elim ∅ (fun m => {m.step.1})).card = axno seed h ω u j := by
    have hb : (((Finset.range i₀).filter fun i => i ≠ 0).biUnion fun i =>
          (F (subIx w i)).elim ∅ (fun m => {m.step.1}))
        = ((Finset.range i₀).filter (Present seed h ω u)).image
            (fun i => Fin.ofNat (2 ^ (h + 1)) (axno seed h ω v (subIx w i))) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
        Present]
      constructor
      · rintro ⟨i, ⟨hi, hi0⟩, hx⟩
        by_cases hai : Alive seed h ω (sub u i)
        · rw [hFsome i (hi.trans hi₀h) hai] at hx
          simp only [Option.elim_some, Node.step, Finset.mem_singleton] at hx
          exact ⟨i, ⟨hi, hi0, hai⟩, hx.symm⟩
        · rw [hFnone i hai] at hx
          simp at hx
      · rintro ⟨i, ⟨hi, hi0, hai⟩, rfl⟩
        refine ⟨i, ⟨hi, hi0⟩, ?_⟩
        rw [hFsome i (hi.trans hi₀h) hai]
        simp [Node.step]
    rw [hb]
    exact card_image_eq_numb (same_equiv ω u) _ i₀ _ (fun i => by simp)
      (fun a b ha hb' hPa hPb => hax a b (ha.trans hi₀h) (hb'.trans hi₀h) hPa.2 hPb.2)
  have hsign : decide ((F (subIx w i₀)).elim true (fun m => m.step.2)
        = n.step.2) = sgn seed h ω u j := by
    rw [hn2]
    have hai : Alive seed h ω (sub u i₀) := hlead.1.2
    rw [hFsome i₀ hi₀h hai]
    have hfst : fst (Present seed h ω v) (Same ω v) (subIx w i₀)
        = fst (Present seed h ω v) (Same ω v) (subIx w j) := by
      have h1 := fst_spec (same_equiv ω v) (hPv i₀ hi₀h hai)
      have h2 := fst_spec (same_equiv ω v) (hPv j hj haj)
      exact lead_eq (same_equiv ω v) h1.2.1 h2.2.1 ((same_equiv ω v).trans h1.2.2
        ((same_equiv ω v).trans ((hsame _ _).2 hr) ((same_equiv ω v).symm h2.2.2)))
    have h2 := (fst_spec (same_equiv ω v) (hPv j hj haj)).2.2
    unfold sgn
    simp only [Option.elim_some, Node.step]
    rw [← hi₀, hfst, hstp, hstp]
    set f := stp ω v (fst (Present seed h ω v) (Same ω v) (subIx w j)) with hf
    have hy : stp ω u j = f ∨ stp ω u j = -f := by
      rcases (same_equiv ω v).symm h2 with e | e
      · exact Or.inl (by rw [← hstp]; exact e)
      · exact Or.inr (by rw [← hstp]; exact e)
    have hx : stp ω u i₀ = f ∨ stp ω u i₀ = -f := by
      rcases hr with e | e <;> rcases hy with e' | e'
      · exact Or.inl (e.trans e')
      · exact Or.inr (e.trans e')
      · exact Or.inr (by rw [e, e'])
      · exact Or.inl (by rw [e, e', neg_neg])
    show decide (decide (stp ω u i₀ = f) = decide (stp ω u j = f))
      = decide (stp ω u j = stp ω u i₀)
    rw [decide_eq_decide, decide_eq_decide]
    rcases hx with ex | ex <;> rcases hy with ey | ey <;> rw [ex, ey]
    · simp
    · exact ⟨fun hh => (hh.1 rfl).symm ▸ rfl, fun hh => ⟨fun _ => hh, fun _ => rfl⟩⟩
    · exact ⟨fun hh => (hh.2 rfl).symm ▸ rfl, fun hh => ⟨fun _ => rfl, fun _ => hh.symm⟩⟩
    · simp
  refine congrArg some (Prod.ext (Prod.ext ?_ ?_) hn3)
  · simp only [hmates, hmin]
    exact congrArg _ hcard
  · simp only [hmates, hmin]
    exact hsign

end VStep

open scoped Classical in
theorem VStepStmt_holds : VStepStmt := by
  intro d seed h ω v _ _
  have key : ∀ u (hu : Alive seed h ω u),
      vstate seed h ω u = some ⟨_, VStep.isState_of_alive seed h ω u hu⟩ := by
    intro u hu
    unfold vstate
    rw [ite_eq_left hu, dite_eq_left (VStep.isState_of_alive seed h ω u hu)]
  have dead : ∀ u, ¬ Alive seed h ω u → vstate seed h ω u = none := by
    intro u hu
    unfold vstate
    rw [ite_eq_right hu]
  refine ⟨⟨fun hs => ?_, fun ha => by rw [key v ha]; rfl⟩, fun _ w => ?_⟩
  · by_contra ha
    rw [dead v ha] at hs
    cases hs
  have hw : w.val < 2 := w.isLt
  have h3 : w.val + 1 < 2 ^ (h + 1) - 1 := by
    have : 2 ^ 2 ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hsub : VStep.sub v (w.val + 1) = 2 * v + 1 + w.val := by
    have := VStep.sub_child v 0 w.val hw
    rw [VStep.sub_zero] at this
    rw [← this]
    congr 1
    omega
  have hs := VStep.isSome_vraw seed h ω (h + 1) v (w.val + 1) h3
  rw [hsub] at hs
  unfold childSt
  by_cases ha : Alive seed h ω (2 * v + 1 + w.val)
  · have hc := VStep.canon_vraw seed h ω v w.val hw
    have hst := VStep.isState_of_alive seed h ω _ ha
    rw [ite_eq_left (hs.2 ha), dite_eq_left (hc ▸ hst), key _ ha]
    exact congrArg some (Subtype.ext hc)
  · rw [ite_eq_right (fun hh => ha (hs.1 hh)), dead _ ha]

end ArwHighDim.Seeded
