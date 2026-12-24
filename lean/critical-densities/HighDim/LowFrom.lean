/-
The piece `LowFrom` (l.343-393 of driven.tex): the limits of the Taylor coefficients of degree at
most four.

Only three digraphs contribute up to degree four: the two opposite edges, two such pairs with a
common site, and the oriented square. Their copies in a large cube are counted through the copies
which send a fixed vertex to the origin.
-/
import HighDim.Pieces
import HighDim.Shared

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology

namespace ArwHighDim

namespace Low

/-! ### Unit vectors -/

variable {d : ℕ}

def unit (p : Fin d × Bool) : Site d := Pi.single p.1 (if p.2 then 1 else -1)

def units (d : ℕ) : Finset (Site d) := Finset.univ.image unit

lemma unit_injective : Function.Injective (unit (d := d)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := congrFun h i
  simp only [unit, Pi.single_apply, ite_true] at hi
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl] at hi
    cases a <;> cases b <;> simp at hi ⊢
  · rw [ite_eq_right hij] at hi
    cases a <;> simp at hi

lemma card_units : (units d).card = 2 * d := by
  rw [units, Finset.card_image_of_injective _ unit_injective]
  simp [mul_comm]

lemma eq_single_of_units {v : Site d} (hv : v ∈ units d) {i : Fin d} (hi : v i ≠ 0) :
    v = Pi.single i (v i) ∧ (v i = 1 ∨ v i = -1) := by
  obtain ⟨⟨j, b⟩, _, rfl⟩ := Finset.mem_image.mp hv
  by_cases hij : i = j
  · subst hij
    cases b <;> simp [unit]
  · simp [unit, hij] at hi

lemma abs_le_of_units {v : Site d} (hv : v ∈ units d) (i : Fin d) : |v i| ≤ 1 := by
  by_cases hi : v i = 0
  · simp [hi]
  · rcases (eq_single_of_units hv hi).2 with h | h <;> simp [h]

lemma neg_units {v : Site d} (hv : v ∈ units d) : -v ∈ units d := by
  obtain ⟨⟨j, b⟩, _, rfl⟩ := Finset.mem_image.mp hv
  refine Finset.mem_image.mpr ⟨(j, !b), Finset.mem_univ _, ?_⟩
  cases b <;> simp [unit, Pi.single_neg]

lemma sum_units {v : Site d} (hv : v ∈ units d) : ∑ k, v k = 1 ∨ ∑ k, v k = -1 := by
  obtain ⟨⟨j, b⟩, _, rfl⟩ := Finset.mem_image.mp hv
  cases b <;> simp [unit]

lemma ne_zero_of_units {v : Site d} (hv : v ∈ units d) : v ≠ 0 := by
  rintro rfl
  have h := sum_units hv
  simp at h

lemma ne_neg_of_units {v : Site d} (hv : v ∈ units d) : v ≠ -v := by
  intro h
  refine ne_zero_of_units hv (funext fun k => ?_)
  have := congrFun h k
  simp only [Pi.neg_apply] at this
  simp only [Pi.zero_apply]
  omega

lemma adj_iff (x y : Site d) : Adj x y ↔ y - x ∈ units d := by
  have hsum : ∑ k, (x k - y k).natAbs = ∑ k, ((y - x) k).natAbs :=
    Finset.sum_congr rfl fun k _ => by rw [Pi.sub_apply]; omega
  rw [Adj, hsum]
  generalize y - x = v
  constructor
  · intro h
    have hne : ∃ i, v i ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at h
    obtain ⟨i, hi⟩ := hne
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => (v k).natAbs) (Finset.mem_univ i)
    have h1 : (v i).natAbs = 1 := by omega
    have h0 : ∑ k ∈ Finset.univ.erase i, (v k).natAbs = 0 := by omega
    have hother : ∀ k, k ≠ i → v k = 0 := fun k hk => by
      have := Finset.sum_eq_zero_iff.mp h0 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
      omega
    refine Finset.mem_image.mpr ⟨(i, decide (v i = 1)), Finset.mem_univ _, funext fun k => ?_⟩
    by_cases hk : k = i
    · subst hk
      rcases Int.natAbs_eq_iff.mp h1 with h2 | h2 <;> simp [unit, h2]
    · simp [unit, hk, hother k hk]
  · intro hv
    obtain ⟨⟨j, b⟩, _, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.sum_eq_single j]
    · cases b <;> simp [unit]
    · intro k _ hk; simp [unit, hk]
    · simp

lemma adj_symm {x y : Site d} (h : Adj x y) : Adj y x := by
  rw [adj_iff] at h ⊢
  simpa using neg_units h

lemma adj_ne {x y : Site d} (h : Adj x y) : x ≠ y := by
  rintro rfl
  exact ne_zero_of_units ((adj_iff _ _).mp h) (sub_self x)

lemma adj_add_right (x y z : Site d) : Adj (x - z) (y - z) ↔ Adj x y := by
  rw [adj_iff, adj_iff, sub_sub_sub_cancel_right]

lemma no_triangle {a b c : Site d} (h1 : Adj a b) (h2 : Adj b c) (h3 : Adj c a) : False := by
  have key : ∑ k, (b - a) k + ∑ k, (c - b) k + ∑ k, (a - c) k = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Pi.sub_apply]
    ring
  have s1 := sum_units ((adj_iff _ _).mp h1)
  have s2 := sum_units ((adj_iff _ _).mp h2)
  have s3 := sum_units ((adj_iff _ _).mp h3)
  omega

/-- Two sums of two unit vectors agree only termwise, unless they vanish. -/
lemma unit_pair {a b c e : Site d} (ha : a ∈ units d) (hb : b ∈ units d) (hc : c ∈ units d)
    (he : e ∈ units d) (h : a + b = c + e) (h0 : a + b ≠ 0) : a = c ∨ a = e := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (ne_zero_of_units ha)
  rw [Pi.zero_apply] at hi
  obtain ⟨hae, hav⟩ := eq_single_of_units ha hi
  have hbne : a i + b i ≠ 0 := by
    intro hz
    have hbi : b i ≠ 0 := by omega
    obtain ⟨hbe, _⟩ := eq_single_of_units hb hbi
    refine h0 ?_
    rw [hae, hbe, ← Pi.single_add, hz, Pi.single_zero]
  have hi' := congrFun h i
  simp only [Pi.add_apply] at hi'
  have hb1 := abs_le.mp (abs_le_of_units hb i)
  have hc1 := abs_le.mp (abs_le_of_units hc i)
  have he1 := abs_le.mp (abs_le_of_units he i)
  have hor : c i = a i ∨ e i = a i := by omega
  have key : ∀ v ∈ units d, v i = a i → a = v := fun v hv hvi => by
    rw [hae, (eq_single_of_units hv (hvi ▸ hi)).1, hvi]
  rcases hor with h' | h'
  · exact Or.inl (key c hc h')
  · exact Or.inr (key e he h')

/-! ### The three patterns and their copies -/

def P2 : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
def P3 : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 0), (1, 2), (2, 1)}
def P4 : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (2, 3), (3, 0)}

variable {k : ℕ}

def copies (P : Finset (Fin k × Fin k)) (V : Finset (Site d)) : Finset (Fin k → V) :=
  Finset.univ.filter fun f => Function.Injective f ∧ ∀ e ∈ P, Adj (f e.1 : Site d) (f e.2)

def images (P : Finset (Fin k × Fin k)) (V : Finset (Site d)) : Finset (Finset (V × V)) :=
  (copies P V).image fun f => P.image (Prod.map f f)

def auts (P : Finset (Fin k × Fin k)) : Finset (Fin k → Fin k) :=
  Finset.univ.filter fun σ => Function.Injective σ ∧ P.image (Prod.map σ σ) = P

lemma mem_copies {P : Finset (Fin k × Fin k)} {V : Finset (Site d)} {f : Fin k → V} :
    f ∈ copies P V ↔ Function.Injective f ∧ ∀ e ∈ P, Adj (f e.1 : Site d) (f e.2) := by
  simp [copies]

lemma card_copies_images (P : Finset (Fin k × Fin k)) (V : Finset (Site d))
    (hv : verts P = Finset.univ) : (copies P V).card = (images P V).card * (auts P).card := by
  rw [Finset.card_eq_sum_card_image (fun f => P.image (Prod.map f f)) (copies P V), images,
    ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun E hE => ?_
  obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨hinj, hadj⟩ := mem_copies.mp hf0
  have hfib : (copies P V).filter (fun f => P.image (Prod.map f f) = P.image (Prod.map f0 f0))
      = (auts P).image fun σ => f0 ∘ σ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_image, auts, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hg, himg⟩
      obtain ⟨hginj, _⟩ := mem_copies.mp hg
      have hran : ∀ i, ∃ j, f0 j = g i := by
        intro i
        have hi : i ∈ verts P := by rw [hv]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hi with h | h
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
          have : Prod.map g g e ∈ P.image (Prod.map f0 f0) :=
            himg ▸ Finset.mem_image_of_mem _ he
          obtain ⟨e', _, h'⟩ := Finset.mem_image.mp this
          exact ⟨e'.1, congrArg Prod.fst h'⟩
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
          have : Prod.map g g e ∈ P.image (Prod.map f0 f0) :=
            himg ▸ Finset.mem_image_of_mem _ he
          obtain ⟨e', _, h'⟩ := Finset.mem_image.mp this
          exact ⟨e'.2, congrArg Prod.snd h'⟩
      choose σ hσ using hran
      have hg' : f0 ∘ σ = g := funext hσ
      refine ⟨σ, ⟨fun a b hab => hginj (by rw [← hσ a, ← hσ b, hab]), ?_⟩, hg'⟩
      apply Finset.image_injective (hinj.prodMap hinj)
      rw [Finset.image_image, Prod.map_comp_map, hg', himg]
    · rintro ⟨σ, ⟨hσ, himg⟩, rfl⟩
      refine ⟨mem_copies.mpr ⟨hinj.comp hσ, fun e he => ?_⟩, ?_⟩
      · exact hadj (Prod.map σ σ e) (himg ▸ Finset.mem_image_of_mem _ he)
      · rw [← Prod.map_comp_map, ← Finset.image_image, himg]
  rw [hfib, Finset.card_image_of_injective _ hinj.comp_left]

lemma kappa_images (h5 : Invariance) (lam : ℝ) (hlam : 0 < lam) (n : ℕ)
    {P : Finset (Fin k × Fin k)} (hP : OffDiag P) (hne : P.Nonempty) {V : Finset (Site d)}
    {E : Finset (V × V)} (hE : E ∈ images P V) : kappa lam n E = kappa lam n P := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hE
  have h := h5 lam hlam (Fin k) V ⟨f, (mem_copies.mp hf).1⟩ n P hP hne
  rw [Finset.map_eq_image] at h
  exact h

lemma card_of_images {P : Finset (Fin k × Fin k)} {V : Finset (Site d)} {E : Finset (V × V)}
    (hE : E ∈ images P V) : E.card = P.card := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hE
  have hinj := (mem_copies.mp hf).1
  exact Finset.card_image_of_injective _ (hinj.prodMap hinj)

lemma adj_of_images {P : Finset (Fin k × Fin k)} {V : Finset (Site d)} {E : Finset (V × V)}
    (hE : E ∈ images P V) : ∀ e ∈ E, Adj (e.1 : Site d) e.2 := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hE
  intro e he
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
  exact (mem_copies.mp hf).2 e' he'

/-! ### The classification -/

section Classify

variable {V : Finset (Site d)} {E : Finset (V × V)}

lemma exit_edge (S : V → Prop) {x y : V} (h : Relation.ReflTransGen (fun u v => (u, v) ∈ E) x y)
    (hx : S x) (hy : ¬S y) : ∃ p q, (p, q) ∈ E ∧ S p ∧ ¬S q := by
  induction h with
  | refl => exact absurd hx hy
  | @tail b c _ hbc ih =>
    by_cases hb : S b
    · exact ⟨b, c, hbc, hb, hy⟩
    · exact ih hb

lemma mem_verts_left {a b : V} (h : (a, b) ∈ E) : a ∈ verts E :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst h)

lemma mem_verts_right {a b : V} (h : (a, b) ∈ E) : b ∈ verts E :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd h)

lemma image_mem_images {P : Finset (Fin k × Fin k)} (f : Fin k → V) (hf : Function.Injective f)
    (hsub : P.image (Prod.map f f) ⊆ E) (hcard : E.card ≤ P.card)
    (hadj : ∀ e ∈ E, Adj (e.1 : Site d) e.2) : E ∈ images P V := by
  have heq : P.image (Prod.map f f) = E := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ (hf.prodMap hf)]
    exact hcard
  exact Finset.mem_image.mpr ⟨f, mem_copies.mpr ⟨hf, fun e he =>
    hadj _ (hsub (Finset.mem_image_of_mem _ he))⟩, heq⟩

lemma two_cycle_case (hadj : ∀ e ∈ E, Adj (e.1 : Site d) e.2) (hs : StrongE E)
    (hcard : E.card ≤ 4) {a b : V} (hab : (a, b) ∈ E) (hba : (b, a) ∈ E) :
    E ∈ images P2 V ∨ E ∈ images P3 V := by
  have hne : ∀ {p q : V}, (p, q) ∈ E → p ≠ q := fun h hpq =>
    adj_ne (hadj _ h) (congrArg Subtype.val hpq)
  by_cases hF : ∀ e ∈ E, (e.1 = a ∨ e.1 = b) ∧ (e.2 = a ∨ e.2 = b)
  · left
    have hinj : Function.Injective ![a, b] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [hne hab, (hne hab).symm] at h ⊢
    refine image_mem_images _ hinj ?_ ?_ hadj
    · simp [P2, Finset.image_insert, Finset.insert_subset_iff, hab, hba]
    · have hsub : E ⊆ {(a, b), (b, a)} := by
        intro e he
        obtain ⟨p, q⟩ := e
        obtain ⟨h1, h2⟩ := hF _ he
        have h3 := hne he
        simp only at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp at h3 ⊢
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by decide))
  right
  push Not at hF
  obtain ⟨e, he, hout⟩ := hF
  have hc : ∃ c ∈ verts E, c ≠ a ∧ c ≠ b := by
    by_cases h1 : e.1 = a ∨ e.1 = b
    · have h2 := hout h1
      exact ⟨e.2, mem_verts_right (a := e.1) he, h2⟩
    · push Not at h1
      exact ⟨e.1, mem_verts_left (b := e.2) he, h1⟩
  obtain ⟨c, hcv, hca, hcb⟩ := hc
  have hav := mem_verts_left hab
  obtain ⟨p, c', hpc, hp, hc'⟩ := exit_edge (fun v => v = a ∨ v = b) (hs a hav c hcv)
    (Or.inl rfl) (not_or.mpr ⟨hca, hcb⟩)
  -- name the two ends of the two-cycle so that the exit starts at the second
  obtain ⟨a, b, hab, hba, hav, hbc, hset⟩ : ∃ a' b' : V, (a', b') ∈ E ∧ (b', a') ∈ E ∧
      a' ∈ verts E ∧ (b', c') ∈ E ∧ ∀ v, (v = a ∨ v = b) ↔ (v = a' ∨ v = b') := by
    rcases hp with rfl | rfl
    · exact ⟨b, p, hba, hab, mem_verts_left hba, hpc, fun v => or_comm⟩
    · exact ⟨a, p, hab, hba, hav, hpc, fun v => Iff.rfl⟩
  rw [hset, not_or] at hc'
  obtain ⟨hca, hcb⟩ := hc'
  have hcv : c' ∈ verts E := mem_verts_right hbc
  obtain ⟨r, hr⟩ : ∃ r, (c', r) ∈ E := by
    rcases (hs c' hcv a hav).cases_head with h | ⟨r, hr, _⟩
    · exact absurd h hca
    · exact ⟨r, hr⟩
  have hra : r ≠ a := by
    rintro rfl
    exact no_triangle (hadj _ hab) (hadj _ hbc) (hadj _ hr)
  by_cases hrb : r = b
  · subst hrb
    have hinj : Function.Injective ![a, r, c'] := by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        simp [hne hab, (hne hab).symm, hca, Ne.symm hca, hcb, Ne.symm hcb] at h ⊢
    refine image_mem_images _ hinj ?_ (hcard.trans (by decide)) hadj
    simp [P3, Finset.image_insert, Finset.insert_subset_iff, hab, hba, hbc, hr]
  exfalso
  obtain ⟨q, t, hqt, hq, ht⟩ := exit_edge (fun v => v ≠ a ∧ v ≠ b) (hs c' hcv a hav)
    ⟨hca, hcb⟩ (fun h => h.1 rfl)
  have ht' : t = a ∨ t = b := by
    by_contra h
    exact ht (not_or.mp h)
  have h5 : ({(a, b), (b, a), (b, c'), (c', r), (q, t)} : Finset (V × V)).card = 5 := by
    have hab' := hne hab
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq]
      rintro ⟨_, h⟩
      rcases ht' with h' | h'
      · exact hra (h.trans h')
      · exact hrb (h.trans h')
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hcb h.1.symm, fun h => hq.2 h.1.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hca h.2.symm, fun h => hcb h.1.symm, fun h => hq.2 h.1.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hab' h.1, fun h => hab' h.1, fun h => hca h.1.symm,
        fun h => hq.1 h.1.symm⟩
  have hsub : ({(a, b), (b, a), (b, c'), (c', r), (q, t)} : Finset (V × V)) ⊆ E := by
    simp [Finset.insert_subset_iff, hab, hba, hbc, hr, hqt]
  have := Finset.card_le_card hsub
  omega

lemma square_case (hadj : ∀ e ∈ E, Adj (e.1 : Site d) e.2) (hs : StrongE E) (hcard : E.card ≤ 4)
    (hno : ∀ p q : V, (p, q) ∈ E → (q, p) ∉ E) (hnonempty : E.Nonempty) : E ∈ images P4 V := by
  have hne : ∀ {p q : V}, (p, q) ∈ E → p ≠ q := fun h hpq =>
    adj_ne (hadj _ h) (congrArg Subtype.val hpq)
  have hnext : ∀ p q : V, (p, q) ∈ E → ∃ r, (q, r) ∈ E := by
    intro p q h
    rcases (hs q (mem_verts_right h) p (mem_verts_left h)).cases_head with h' | ⟨r, hr, _⟩
    · exact absurd h'.symm (hne h)
    · exact ⟨r, hr⟩
  obtain ⟨⟨a, b⟩, hab⟩ := hnonempty
  obtain ⟨c, hbc⟩ := hnext _ _ hab
  obtain ⟨c4, hcd⟩ := hnext _ _ hbc
  obtain ⟨e, hde⟩ := hnext _ _ hcd
  have hca : c ≠ a := fun h => hno _ _ hab (h ▸ hbc)
  have hcb : c4 ≠ b := fun h => hno _ _ hbc (h ▸ hcd)
  have hda : c4 ≠ a := fun h => no_triangle (hadj _ hab) (hadj _ hbc) (h ▸ hadj _ hcd)
  have hec : e ≠ c := fun h => hno _ _ hcd (h ▸ hde)
  have heb : e ≠ b := fun h => no_triangle (hadj _ hbc) (hadj _ hcd) (h ▸ hadj _ hde)
  have hinj : Function.Injective ![a, b, c, c4] := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [hne hab, (hne hab).symm, hne hbc, (hne hbc).symm, hne hcd, (hne hcd).symm,
        hca, Ne.symm hca, hcb, Ne.symm hcb, hda, Ne.symm hda] at h ⊢
  have hfour : ({(a, b), (b, c), (c, c4), (c4, e)} : Finset (V × V)) = E := by
    refine Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hab, hbc, hcd, hde]) (hcard.trans (le_of_eq ?_))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq]
      exact fun h => hne hcd h.1
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hne hbc h.1, fun h => hcb h.1.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hne hab h.1, fun h => hca h.1.symm, fun h => hda h.1.symm⟩
  have hea : e = a := by
    have hav := mem_verts_left hab
    have hbv := mem_verts_right hab
    rcases (hs b hbv a hav).cases_tail with h | ⟨x, _, hx⟩
    · exact absurd h (hne hab)
    · rw [← hfour] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
      rcases hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact absurd h (hne hab)
      · exact absurd h.symm hca
      · exact absurd h.symm hda
      · exact h.symm
  subst hea
  refine image_mem_images _ hinj ?_ (hcard.trans (by decide)) hadj
  simp [P4, Finset.image_insert, Finset.insert_subset_iff, hab, hbc, hcd, hde]

lemma classify (hadj : ∀ e ∈ E, Adj (e.1 : Site d) e.2) (hs : StrongE E) (hcard : E.card ≤ 4)
    (hne : E.Nonempty) : E ∈ images P2 V ∨ E ∈ images P3 V ∨ E ∈ images P4 V := by
  by_cases h : ∃ p q : V, (p, q) ∈ E ∧ (q, p) ∈ E
  · obtain ⟨a, b, hab, hba⟩ := h
    rcases two_cycle_case hadj hs hcard hab hba with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · push Not at h
    exact Or.inr (Or.inr (square_case hadj hs hcard h hne))

end Classify

lemma disjoint_three_four (V : Finset (Site d)) : Disjoint (images P3 V) (images P4 V) := by
  rw [Finset.disjoint_left]
  intro E h3 h4
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp h3
  obtain ⟨g, hg, hg'⟩ := Finset.mem_image.mp h4
  have hinj := (mem_copies.mp hg).1
  have m1 : (f 0, f 1) ∈ P4.image (Prod.map g g) := by
    rw [hg', ← hf]
    exact Finset.mem_image.mpr ⟨(0, 1), by decide, rfl⟩
  have m2 : (f 1, f 0) ∈ P4.image (Prod.map g g) := by
    rw [hg', ← hf]
    exact Finset.mem_image.mpr ⟨(1, 0), by decide, rfl⟩
  obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp m1
  obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp m2
  have h1 : y.1 = x.2 := hinj ((congrArg Prod.fst hy').trans (congrArg Prod.snd hx').symm)
  have h2 : y.2 = x.1 := hinj ((congrArg Prod.snd hy').trans (congrArg Prod.fst hx').symm)
  have key : ∀ x ∈ P4, ∀ y ∈ P4, ¬(y.1 = x.2 ∧ y.2 = x.1) := by decide
  exact key x hx y hy ⟨h1, h2⟩

/-! ### Limits of the counts -/

/-- The count of copies per site tends to the number of copies with `v0` at the origin. -/
lemma tendsto_copies (P : Finset (Fin k × Fin k)) (v0 : Fin k) (R : Finset (Fin k → Site d))
    (hR : ∀ g, g ∈ R ↔
      g v0 = 0 ∧ Function.Injective g ∧ ∀ e ∈ P, Adj (g e.1) (g e.2))
    (hb : ∀ g ∈ R, ∀ i j, |g i j| ≤ 2) :
    Tendsto (fun w : ℕ => ((copies P (cube d w)).card : ℝ) / (w : ℝ) ^ d) atTop
      (𝓝 (R.card : ℝ)) := by
  have hcount : ∀ V : Finset (Site d), (copies P V).card
      = ∑ g ∈ R, (V.filter fun x => ∀ i, x + g i ∈ V).card := by
    intro V
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun f _ => ⟨fun i => (f i : Site d) - f v0, f v0⟩) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hinj, hadj⟩ := mem_copies.mp hf
      refine Finset.mem_sigma.mpr ⟨(hR _).mpr ⟨sub_self _, ?_, ?_⟩,
        Finset.mem_filter.mpr ⟨(f v0).2, fun i => ?_⟩⟩
      · exact fun i j h => hinj (Subtype.ext (sub_left_injective h))
      · exact fun e he => (adj_add_right _ _ _).mpr (hadj e he)
      · rw [add_sub_cancel]; exact (f i).2
    · intro f _ f' _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨h1, h2⟩ := h
      funext i
      have h3 := congrFun h1 i
      rw [h2] at h3
      exact Subtype.ext (sub_left_injective h3)
    · rintro ⟨g, x⟩ hgx
      obtain ⟨hg, hx⟩ := Finset.mem_sigma.mp hgx
      obtain ⟨_, hx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hg0, hginj, hgadj⟩ := (hR _).mp hg
      refine ⟨fun i => ⟨x + g i, hx i⟩, mem_copies.mpr ⟨?_, ?_⟩, ?_⟩
      · exact fun i j h => hginj (add_left_cancel (congrArg Subtype.val h))
      · intro e he
        have h := hgadj e he
        rw [adj_iff] at h ⊢
        simpa only [add_sub_add_left_eq_sub] using h
      · have hg0' : g v0 = 0 := hg0
        refine Sigma.ext (funext fun i => ?_) (heq_of_eq ?_)
        · change x + g i - (x + g v0) = g i
          rw [hg0', add_zero, add_sub_cancel_left]
        · change x + g v0 = x
          rw [hg0', add_zero]
  have hsum : Tendsto (fun w : ℕ => ∑ g ∈ R,
        (((cube d w).filter fun x => ∀ i, x + g i ∈ cube d w).card : ℝ) / (w : ℝ) ^ d)
      atTop (𝓝 (∑ _g ∈ R, (1 : ℝ))) :=
    tendsto_finsetSum _ fun g hg => by convert tendsto_translates g 2 (hb g hg)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  refine hsum.congr fun w => ?_
  rw [hcount, Nat.cast_sum, Finset.sum_div]

lemma tendsto_images (P : Finset (Fin k × Fin k)) (v0 : Fin k) (R : Finset (Fin k → Site d))
    (hR : ∀ g, g ∈ R ↔
      g v0 = 0 ∧ Function.Injective g ∧ ∀ e ∈ P, Adj (g e.1) (g e.2))
    (hb : ∀ g ∈ R, ∀ i j, |g i j| ≤ 2) (hv : verts P = Finset.univ) (m : ℕ) (hm : 0 < m)
    (haut : (auts P).card = m) (v : ℝ) (hcard : (R.card : ℝ) = v * m) :
    Tendsto (fun w : ℕ => ((images P (cube d w)).card : ℝ) / (w : ℝ) ^ d) atTop (𝓝 v) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h := (tendsto_copies P v0 R hR hb).div_const (m : ℝ)
  rw [hcard, mul_div_cancel_right₀ _ hm'] at h
  refine h.congr fun w => ?_
  rw [card_copies_images P _ hv, haut, Nat.cast_mul, mul_div_right_comm,
    mul_div_cancel_right₀ _ hm']

lemma abs_two_of_units {v : Site d} (hv : v ∈ units d) (j : Fin d) : |v j| ≤ 2 :=
  (abs_le_of_units hv j).trans one_le_two

lemma tendsto_two :
    Tendsto (fun w : ℕ => ((images P2 (cube d w)).card : ℝ) / (w : ℝ) ^ d) atTop (𝓝 d) := by
  set R : Finset (Fin 2 → Site d) := (units d).image fun u => ![0, u] with hRdef
  have hR : ∀ g, g ∈ R ↔
      g 0 = 0 ∧ Function.Injective g ∧ ∀ e ∈ P2, Adj (g e.1) (g e.2) := by
    intro g
    constructor
    · intro hg
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
      have h0 := ne_zero_of_units hu
      have ha : Adj (0 : Site d) u := (adj_iff _ _).mpr (by simpa using hu)
      refine ⟨rfl, fun i j h => ?_, fun e he => ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [h0, h0.symm] at h ⊢
      · simp only [P2, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact ha
        · exact adj_symm ha
    · rintro ⟨h0, _, hadj⟩
      have ha := (adj_iff _ _).mp (hadj (0, 1) (by decide))
      rw [h0, sub_zero] at ha
      refine Finset.mem_image.mpr ⟨g 1, ha, funext fun i => ?_⟩
      fin_cases i <;> simp [h0]
  refine tendsto_images P2 0 R hR ?_ (by decide) 2 two_pos (by decide) d ?_
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    intro i j
    fin_cases i
    · simp
    · exact abs_two_of_units hu j
  · rw [hRdef, Finset.card_image_of_injective, card_units]
    · push_cast; ring
    · intro u v h
      exact congrFun h 1

lemma tendsto_three : Tendsto (fun w : ℕ => ((images P3 (cube d w)).card : ℝ) / (w : ℝ) ^ d)
    atTop (𝓝 ((d : ℝ) * (2 * d - 1))) := by
  set R : Finset (Fin 3 → Site d) := (units d).offDiag.image fun p => ![p.1, 0, p.2] with hRdef
  have hR : ∀ g, g ∈ R ↔
      g 1 = 0 ∧ Function.Injective g ∧ ∀ e ∈ P3, Adj (g e.1) (g e.2) := by
    intro g
    constructor
    · intro hg
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hp
      have hu0 := ne_zero_of_units hu
      have hv0 := ne_zero_of_units hv
      have ha : Adj (0 : Site d) u := (adj_iff _ _).mpr (by simpa using hu)
      have hb : Adj (0 : Site d) v := (adj_iff _ _).mpr (by simpa using hv)
      refine ⟨rfl, fun i j h => ?_, fun e he => ?_⟩
      · fin_cases i <;> fin_cases j <;>
          simp [hu0, hu0.symm, hv0, hv0.symm, huv, Ne.symm huv] at h ⊢
      · simp only [P3, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact adj_symm ha
        · exact ha
        · exact hb
        · exact adj_symm hb
    · rintro ⟨h1, hinj, hadj⟩
      have ha := (adj_iff _ _).mp (hadj (1, 0) (by decide))
      have hb := (adj_iff _ _).mp (hadj (1, 2) (by decide))
      rw [h1, sub_zero] at ha hb
      refine Finset.mem_image.mpr ⟨(g 0, g 2), Finset.mem_offDiag.mpr ⟨ha, hb, fun h => ?_⟩,
        funext fun i => ?_⟩
      · exact absurd (hinj h) (by decide)
      · fin_cases i <;> simp [h1]
  refine tendsto_images P3 1 R hR ?_ (by decide) 2 two_pos (by decide) _ ?_
  · intro g hg
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hu, hv, _⟩ := Finset.mem_offDiag.mp hp
    intro i j
    fin_cases i
    · exact abs_two_of_units hu j
    · simp
    · exact abs_two_of_units hv j
  · rw [hRdef, Finset.card_image_of_injective, Finset.offDiag_card, card_units,
      Nat.cast_sub (Nat.le_mul_self _)]
    · push_cast; ring
    · intro p q h
      exact Prod.ext (congrFun h 0) (congrFun h 2)

lemma tendsto_four (hd : 1 ≤ d) :
    Tendsto (fun w : ℕ => ((images P4 (cube d w)).card : ℝ) / (w : ℝ) ^ d)
      atTop (𝓝 ((d : ℝ) * (d - 1))) := by
  set Q : Finset (Site d × Site d) :=
    (units d ×ˢ units d).filter fun p => p.2 ≠ p.1 ∧ p.2 ≠ -p.1 with hQ
  set R : Finset (Fin 4 → Site d) := Q.image fun p => ![0, p.1, p.1 + p.2, p.2] with hRdef
  have hmemQ : ∀ u v, (u, v) ∈ Q ↔ (u ∈ units d ∧ v ∈ units d) ∧ v ≠ u ∧ v ≠ -u := by
    intro u v
    rw [hQ, Finset.mem_filter, Finset.mem_product]
  have hR : ∀ g, g ∈ R ↔
      g 0 = 0 ∧ Function.Injective g ∧ ∀ e ∈ P4, Adj (g e.1) (g e.2) := by
    intro g
    constructor
    · intro hg
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨⟨hu, hv⟩, hvu, hvn⟩ := (hmemQ _ _).mp hp
      have hu0 := ne_zero_of_units hu
      have hv0 := ne_zero_of_units hv
      have hs : u + v ≠ 0 := fun h => hvn (eq_neg_of_add_eq_zero_right h)
      have h1 : u + v ≠ u := fun h => hv0 (add_eq_left.mp h)
      have h2 : u + v ≠ v := fun h => hu0 (add_eq_right.mp h)
      refine ⟨rfl, fun i j h => ?_, fun e he => ?_⟩
      · fin_cases i <;> fin_cases j <;>
          simp [hu0, hu0.symm, hv0, hv0.symm, hvu, Ne.symm hvu, hs, Ne.symm hs, h1,
            Ne.symm h1, h2, Ne.symm h2] at h ⊢
      · simp only [P4, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact (adj_iff _ _).mpr (show u - 0 ∈ units d by simpa using hu)
        · exact (adj_iff _ _).mpr (show u + v - u ∈ units d by simpa using hv)
        · exact (adj_iff _ _).mpr (show v - (u + v) ∈ units d by
            rw [sub_add_cancel_right]; exact neg_units hu)
        · exact (adj_iff _ _).mpr (show 0 - v ∈ units d by
            rw [zero_sub]; exact neg_units hv)
    · rintro ⟨h0, hinj, hadj⟩
      have hu := (adj_iff _ _).mp (hadj (0, 1) (by decide))
      have hw := (adj_iff _ _).mp (hadj (1, 2) (by decide))
      have hz := neg_units ((adj_iff _ _).mp (hadj (2, 3) (by decide)))
      have hv := neg_units ((adj_iff _ _).mp (hadj (3, 0) (by decide)))
      simp only [h0, sub_zero, zero_sub, neg_neg, neg_sub] at hu hw hz hv
      have h20 : g 2 ≠ 0 := fun h => absurd (hinj (h.trans h0.symm)) (by decide)
      have hvu : g 3 ≠ g 1 := fun h => absurd (hinj h) (by decide)
      have hsum : g 2 = g 1 + g 3 := by
        have h := unit_pair hu hw hv hz (by rw [add_sub_cancel, add_sub_cancel])
          (by rwa [add_sub_cancel])
        rcases h with h | h
        · exact absurd h.symm hvu
        · exact eq_add_of_sub_eq h.symm
      refine Finset.mem_image.mpr ⟨(g 1, g 3),
        (hmemQ _ _).mpr ⟨⟨hu, hv⟩, hvu, fun h => h20 ?_⟩, funext fun i => ?_⟩
      · rw [hsum, h, add_neg_cancel]
      · fin_cases i <;> simp [h0, hsum]
  refine tendsto_images P4 0 R hR ?_ (by decide) 4 four_pos (by decide) _ ?_
  · intro g hg
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨⟨hu, hv⟩, _⟩ := (hmemQ _ _).mp hp
    intro i j
    fin_cases i
    · simp
    · exact abs_two_of_units hu j
    · exact (abs_add_le (u j) (v j)).trans
        (add_le_add (abs_le_of_units hu j) (abs_le_of_units hv j))
    · exact abs_two_of_units hv j
  · have hQcard : Q.card = 2 * d * (2 * d - 2) := by
      have h : Q.card = ∑ u ∈ units d, ((units d).filter fun v => v ≠ u ∧ v ≠ -u).card := by
        rw [hQ, Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
      have hf : ∀ u ∈ units d, ((units d).filter fun v => v ≠ u ∧ v ≠ -u).card = 2 * d - 2 := by
        intro u hu
        have he : ((units d).filter fun v => v ≠ u ∧ v ≠ -u) = units d \ {u, -u} := by
          ext v
          simp [not_or]
        rw [he, Finset.card_sdiff_of_subset
          (by simp [Finset.insert_subset_iff, hu, neg_units hu]),
          Finset.card_pair (ne_neg_of_units hu), card_units]
      rw [h, Finset.sum_congr rfl hf, Finset.sum_const, card_units, smul_eq_mul]
    rw [hRdef, Finset.card_image_of_injective, hQcard]
    · rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; ring
    · intro p q h
      exact Prod.ext (congrFun h 1) (congrFun h 3)

end Low

open Low in
theorem LowFrom_holds : LowFrom := by
  intro hedge hpath hcyc hsupp hinv hdec htilt h8 h9 h10 h11 h12 h13 h14 h15 h16 lam hlam
  have hS := hsupp htilt h8 h9 h10 h11 h12 h13 h14 h15 h16 lam hlam
  dsimp only
  set s := lam / (1 + lam) with hs
  refine ⟨kappa lam 4 P2, fun d hd => ?_⟩
  -- the value of the three patterns
  have hvanish : ∀ (k : ℕ) (P : Finset (Fin k × Fin k)) (n : ℕ), OffDiag P → P.Nonempty →
      n < P.card → kappa lam n P = 0 :=
    fun k P n hP hne hn => hS (Fin k) n P hP hne (Or.inr hn)
  have o2 : OffDiag P2 := by unfold OffDiag; decide
  have o3 : OffDiag P3 := by unfold OffDiag; decide
  have o4 : OffDiag P4 := by unfold OffDiag; decide
  have n2 : P2.Nonempty := by decide
  have n3 : P3.Nonempty := by decide
  have n4 : P4.Nonempty := by decide
  -- the limit of degree between one and four
  have main : ∀ n, 1 ≤ n → n ≤ 4 →
      Tendsto (fun w => mcoef d lam (cube d w) n / (w : ℝ) ^ d) atTop
        (𝓝 (((d : ℝ) * kappa lam n P2 + (d : ℝ) * (2 * d - 1) * kappa lam n P3
          + (d : ℝ) * (d - 1) * kappa lam n P4) / (2 * (d : ℝ)) ^ n)) := by
    intro n hn1 hn4
    have hsum : ∀ w, mcoef d lam (cube d w) n
        = (((images P2 (cube d w)).card : ℝ) * kappa lam n P2
          + ((images P3 (cube d w)).card : ℝ) * kappa lam n P3
          + ((images P4 (cube d w)).card : ℝ) * kappa lam n P4) / (2 * (d : ℝ)) ^ n := by
      intro w
      rw [hdec lam hlam d hd (cube d w) n hn1]
      congr 1
      set V := cube d w with hV
      have h23 : Disjoint (images P2 V) (images P3 V) := by
        rw [Finset.disjoint_left]
        intro E h2 h3
        exact absurd ((card_of_images h2).symm.trans (card_of_images h3)) (by decide)
      have h24 : Disjoint (images P2 V) (images P4 V) := by
        rw [Finset.disjoint_left]
        intro E h2 h4
        exact absurd ((card_of_images h2).symm.trans (card_of_images h4)) (by decide)
      have h234 : Disjoint (images P2 V ∪ images P3 V) (images P4 V) :=
        Finset.disjoint_union_left.mpr ⟨h24, disjoint_three_four V⟩
      have hsub : images P2 V ∪ images P3 V ∪ images P4 V ⊆
          (Finset.univ.filter fun e : V × V => Adj (e.1 : Site d) e.2).powerset := by
        intro E hE
        have hadj : ∀ e ∈ E, Adj (e.1 : Site d) e.2 := by
          rcases Finset.mem_union.mp hE with h | h
          · rcases Finset.mem_union.mp h with h | h
            · exact adj_of_images h
            · exact adj_of_images h
          · exact adj_of_images h
        exact Finset.mem_powerset.mpr fun e he =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj e he⟩
      rw [← Finset.sum_subset hsub, Finset.sum_union h234, Finset.sum_union h23,
        Finset.sum_congr rfl fun E hE => kappa_images hinv lam hlam n o2 n2 hE,
        Finset.sum_congr rfl fun E hE => kappa_images hinv lam hlam n o3 n3 hE,
        Finset.sum_congr rfl fun E hE => kappa_images hinv lam hlam n o4 n4 hE]
      · simp only [Finset.sum_const, nsmul_eq_mul]
      intro E hE hnot
      by_contra hk
      have hadj : ∀ e ∈ E, Adj (e.1 : Site d) e.2 := fun e he =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hE he)).2
      have hne : E.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        exact hk (kappa_empty lam hn1)
      have hoff : OffDiag E := fun e he h =>
        adj_ne (hadj e he) (congrArg Subtype.val h)
      have hstrong : StrongE E := by
        by_contra h
        exact hk (hS V n E hoff hne (Or.inl h))
      have hcard : E.card ≤ 4 := by
        by_contra h
        exact hk (hS V n E hoff hne (Or.inr (by omega)))
      refine hnot ?_
      rcases classify hadj hstrong hcard hne with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
    have h := ((((tendsto_two (d := d)).mul_const (kappa lam n P2)).add
      ((tendsto_three (d := d)).mul_const (kappa lam n P3))).add
      ((tendsto_four hd).mul_const (kappa lam n P4))).div_const ((2 * (d : ℝ)) ^ n)
    refine h.congr fun w => ?_
    rw [hsum w]
    ring
  have e2 := hedge lam hlam
  dsimp only at e2
  rw [← hs] at e2
  have e3 := hpath lam hlam
  dsimp only at e3
  rw [← hs] at e3
  have e4 := hcyc lam hlam
  dsimp only at e4
  rw [← hs] at e4
  change kappa lam 2 P2 = _ ∧ kappa lam 3 P2 = _ at e2
  change kappa lam 4 P3 = _ at e3
  change kappa lam 4 P4 = _ at e4
  have z3 : ∀ n, n < 4 → kappa lam n P3 = 0 := fun n hn =>
    hvanish 3 P3 n o3 n3 (lt_of_lt_of_le hn (by decide))
  have z4 : ∀ n, n < 4 → kappa lam n P4 = 0 := fun n hn =>
    hvanish 4 P4 n o4 n4 (lt_of_lt_of_le hn (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hw0 : (w : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
    have h0 : mcoef d lam (cube d w) 0 = s * (w : ℝ) ^ d := by
      have hc : Fintype.card (cube d w) = w ^ d := by
        rw [Fintype.card_coe]
        simp [cube, Fintype.card_piFinset]
      unfold mcoef coef
      rw [iteratedDerivWithin_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_smul,
        meanW_zero htilt hlam, hc, Nat.cast_pow]
    rw [h0, mul_div_cancel_right₀ _ hw0]
  · have h := main 1 le_rfl (by omega)
    rw [hvanish 2 P2 1 o2 n2 (by decide), z3 1 (by omega), z4 1 (by omega)] at h
    simpa using h
  · have h := main 2 (by omega) (by omega)
    rw [e2.1, z3 2 (by omega), z4 2 (by omega)] at h
    convert h using 2
    ring
  · have h := main 3 (by omega) (by omega)
    rw [e2.2, z3 3 (by omega), z4 3 (by omega)] at h
    convert h using 2
    ring
  · have h := main 4 (by omega) le_rfl
    rw [e3, e4] at h
    convert h using 2
    ring

end ArwHighDim
