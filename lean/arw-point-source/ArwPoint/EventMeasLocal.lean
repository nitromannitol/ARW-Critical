/-
The bad event of the proposition on the absence of a bounded quadratic odometer is measurable
and depends only on the data in a box: the odometer and the final occupation of a tuple may be
cut to the box, which leaves countably many tuples.
-/
import ArwPoint.EventMeas
import ArwPoint.StabCongr

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ} [NeZero d] {lam : ℝ}

omit [NeZero d] in
private lemma mem_nbox_zero {L : ℕ} {x : Site d} :
    x ∈ nbox (0 : Site d) L ↔ ∀ i, -(L : ℤ) ≤ x i ∧ x i ≤ L := by
  simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub, zero_add]

omit [NeZero d] in
private lemma nbox_mono {L L' : ℕ} (h : L ≤ L') {x : Site d} (hx : x ∈ nbox (0 : Site d) L) :
    x ∈ nbox (0 : Site d) L' := by
  rw [mem_nbox_zero] at hx ⊢
  intro i
  have := hx i
  omega

omit [NeZero d] in
private lemma nbr_mem_nbox {L : ℕ} {x : Site d} (hx : x ∈ nbox (0 : Site d) L)
    (e : Fin d × Bool) : nbr x e ∈ nbox (0 : Site d) (L + 1) := by
  rw [mem_nbox_zero] at hx ⊢
  intro i
  have h := hx i
  simp only [nbr, Function.update_apply]
  split_ifs with h1 h2
  all_goals try subst i
  all_goals omega

private lemma arrow_eq (ins : Site d → ℕ → Instr d) (y : Site d) (k : ℕ) :
    (arwModel d lam).arrow ins y k
      = (ins y (Nat.nth (fun j => ins y j ≠ none) k)).getD (0, true) := rfl

/-! ### Locality -/

/-- The conditions (L1)-(L3) on `B_N` read the particles and the instructions in `B_N` only. -/
theorem stabilizes_congr (N : ℕ) (hN : 1 ≤ N) (M : ℝ) (R : ℕ) (ν ν' : Site d → ℕ)
    (ins ins' : Site d → ℕ → Instr d)
    (hag : ∀ y ∈ nbox (0 : Site d) N, ν y = ν' y ∧ ins y = ins' y) (t : Tuple d)
    (hs : Stabilizes (arwModel d lam) N M R ν ins t) :
    Stabilizes (arwModel d lam) N M R ν' ins' t := by
  have hN1 : N - 1 + 1 = N := by omega
  have hsub : ∀ w ∈ nbox (0 : Site d) (N - 1), w ∈ nbox (0 : Site d) N := fun w hw =>
    nbox_mono (Nat.sub_le _ _) hw
  have hnb : ∀ w ∈ nbox (0 : Site d) (N - 1), ∀ e, nbr w e ∈ nbox (0 : Site d) N :=
    fun w hw e => hN1 ▸ nbr_mem_nbox hw e
  have harr : ∀ y ∈ nbox (0 : Site d) N, ∀ k,
      (arwModel d lam).arrow ins y k = (arwModel d lam).arrow ins' y k := by
    intro y hy k
    rw [arrow_eq, arrow_eq, (hag y hy).2]
  have hin : ∀ w ∈ nbox (0 : Site d) N, input ν t.S w = input ν' t.S w := by
    intro w hw
    simp only [input, (hag w hw).1]
  refine ⟨hs.domain, hs.seed, hs.vanish, hs.cap, fun x hx hxV => ?_, fun Q hQ hQV hQB x hx => ?_⟩
  · have hdiv : divE ((arwModel d lam).arrow ins) t.u x
        = divE ((arwModel d lam).arrow ins') t.u x := by
      unfold divE disc
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.filter_congr fun k _ => by rw [harr _ (hnb x hx _) k]]
    rw [← hin x (hsub x hx), ← hdiv]
    exact hs.balance x hx hxV
  · have hag' : ∀ y ∈ Q,
        (fun z => input ν t.S z + arrivals ((arwModel d lam).arrow ins) t.u
            ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z) y
          = (fun z => input ν' t.S z + arrivals ((arwModel d lam).arrow ins') t.u
            ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z) y
        ∧ ins y = ins' y := by
      intro y hy
      refine ⟨?_, (hag y (hsub y (hQB hy))).2⟩
      have ha : arrivals ((arwModel d lam).arrow ins) t.u
            ((Finset.univ.image (nbr y)).filter fun w => w ∉ Q) y
          = arrivals ((arwModel d lam).arrow ins') t.u
            ((Finset.univ.image (nbr y)).filter fun w => w ∉ Q) y := by
        unfold arrivals
        refine Finset.sum_congr rfl fun w hw => ?_
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hw).1
        rw [Finset.filter_congr fun k _ => by rw [harr _ (hnb y (hQB hy) e) k]]
      simp only [hin y (hsub y (hQB hy)), ha]
    have h := hs.stab Q hQ hQV hQB x hx
    exact ⟨h.1.trans (jumps_congr_on lam Q _ _ _ _ hag' x),
      h.2.trans (occ_congr_on lam Q _ _ _ _ hag' x)⟩

/-! ### Cutting a tuple to the box -/

/-- The tuple with `u` and `η` given on a finite set and zero outside. -/
private noncomputable def tupleOf (B : Finset (Site d))
    (p : Option (Finset (Site d)) × Finset (Site d) × (B → ℕ) × (B → Bool)) : Tuple d where
  V := p.1.elim Set.univ fun Q => ↑Q
  S := p.2.1
  u x := if h : x ∈ B then p.2.2.1 ⟨x, h⟩ else 0
  η x := if h : x ∈ B then p.2.2.2 ⟨x, h⟩ else false

private lemma stabilizes_cut (N : ℕ) (hN : 1 ≤ N) (M : ℝ) (R : ℕ) (ν : Site d → ℕ)
    (ins : Site d → ℕ → Instr d) (t : Tuple d)
    (hs : Stabilizes (arwModel d lam) N M R ν ins t) :
    ∃ p : Option (Finset (Site d)) × Finset (Site d) × (nbox (0 : Site d) (N + 1) → ℕ)
        × (nbox (0 : Site d) (N + 1) → Bool),
      Stabilizes (arwModel d lam) N M R ν ins (tupleOf _ p) ∧ (tupleOf _ p).V = t.V ∧
        (tupleOf _ p).S = t.S ∧ (tupleOf _ p).u 0 = t.u 0 := by
  obtain ⟨o, ho⟩ : ∃ o : Option (Finset (Site d)), (o.elim Set.univ fun Q => ↑Q) = t.V := by
    rcases hs.domain with ⟨Q, _, hQ⟩ | h
    · exact ⟨some Q, hQ.symm⟩
    · exact ⟨none, h.symm⟩
  refine ⟨(o, t.S, fun x => t.u x, fun x => t.η x), ?_⟩
  set t' := tupleOf (nbox (0 : Site d) (N + 1)) (o, t.S, fun x => t.u x, fun x => t.η x) with ht'
  have hV : t'.V = t.V := ho
  have hS : t'.S = t.S := rfl
  have hu : ∀ x ∈ nbox (0 : Site d) (N + 1), t'.u x = t.u x := fun x hx => dite_eq_left hx
  have hη : ∀ x ∈ nbox (0 : Site d) (N + 1), t'.η x = t.η x := fun x hx => dite_eq_left hx
  have h0 : (0 : Site d) ∈ nbox (0 : Site d) (N + 1) := by
    rw [mem_nbox_zero]
    intro i
    simp only [Pi.zero_apply]
    omega
  have hN1 : N - 1 + 1 = N := by omega
  have hsub : ∀ w ∈ nbox (0 : Site d) (N - 1), w ∈ nbox (0 : Site d) (N + 1) := fun w hw =>
    nbox_mono (by omega) hw
  have hnb : ∀ w ∈ nbox (0 : Site d) (N - 1), ∀ e, nbr w e ∈ nbox (0 : Site d) (N + 1) :=
    fun w hw e => nbox_mono (Nat.le_succ N) (hN1 ▸ nbr_mem_nbox hw e)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hV, hS, hu 0 h0⟩
  · rw [hV]; exact hs.domain
  · exact hs.seed
  · intro x hx
    rw [hV] at hx
    by_cases hxB : x ∈ nbox (0 : Site d) (N + 1)
    · rw [hu x hxB]; exact hs.vanish x hx
    · exact dite_eq_right hxB
  · intro x hx
    rw [hu x hx]; exact hs.cap x hx
  · intro x hx hxV
    rw [hV] at hxV
    have hlap : lap t'.u x = lap t.u x := by
      unfold lap
      rw [hu x (hsub x hx), Finset.sum_congr rfl fun e _ => by rw [hu _ (hnb x hx e)]]
    have hdiv : divE ((arwModel d lam).arrow ins) t'.u x
        = divE ((arwModel d lam).arrow ins) t.u x := by
      unfold divE
      exact Finset.sum_congr rfl fun e _ => by rw [hu _ (hnb x hx _)]
    rw [hlap, hdiv, hη x (hsub x hx)]
    exact hs.balance x hx hxV
  · intro Q hQ hQV hQB x hx
    rw [hV] at hQV
    have ha : (fun z => input ν t'.S z + arrivals ((arwModel d lam).arrow ins) t'.u
          ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z)
        = fun z => input ν t.S z + arrivals ((arwModel d lam).arrow ins) t'.u
          ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z := by rw [hS]
    have hag : ∀ y ∈ Q,
        (fun z => input ν t.S z + arrivals ((arwModel d lam).arrow ins) t'.u
            ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z) y
          = (fun z => input ν t.S z + arrivals ((arwModel d lam).arrow ins) t.u
            ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z) y
        ∧ ins y = ins y := by
      intro y hy
      refine ⟨?_, rfl⟩
      have : arrivals ((arwModel d lam).arrow ins) t'.u
            ((Finset.univ.image (nbr y)).filter fun w => w ∉ Q) y
          = arrivals ((arwModel d lam).arrow ins) t.u
            ((Finset.univ.image (nbr y)).filter fun w => w ∉ Q) y := by
        unfold arrivals
        refine Finset.sum_congr rfl fun w hw => ?_
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hw).1
        rw [hu _ (hnb y (hQB hy) e)]
      simp only [this]
    have h := hs.stab Q hQ hQV hQB x hx
    show (t'.u x : ℕ∞) = _ ∧ t'.η x = _
    rw [hu x (hsub x (hQB hx)), hη x (hsub x (hQB hx))]
    have j := jumps_congr_on lam Q _ _ _ _ hag x
    have o' := occ_congr_on lam Q _ _ _ _ hag x
    rw [← hS] at j o' h
    exact ⟨h.1.trans j.symm, h.2.trans o'.symm⟩

theorem EventMeasLocal_holds : EventMeasLocal := by
  intro d _ _ lam _ M _ A R hA hR p ρ
  have hN : 1 ≤ A * R := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · have e : growEvent d lam M A R p ρ
        = ⋃ q : Option (Finset (Site d)) × Finset (Site d) × (nbox (0 : Site d) (A * R + 1) → ℕ)
              × (nbox (0 : Site d) (A * R + 1) → Bool),
            {ω : Stacks d | Stabilizes (arwModel d lam) (A * R) M R ω.1 ω.2 (tupleOf _ q)}
              ∩ {_ω | (R : ℝ) ^ 2 ≤ (tupleOf _ q).u 0 ∧ (((p : ℝ) < ρ ∧ (tupleOf _ q).S = ∅) ∨
                  (ρ < p ∧ ↑(nbox (0 : Site d) (A * R)) ⊆ (tupleOf _ q).V))} := by
      ext ω
      refine Iff.trans ?_ Set.mem_iUnion.symm
      constructor
      · rintro ⟨t, hs, h0, hc⟩
        obtain ⟨q, hs', hV, hS, hu⟩ := stabilizes_cut (A * R) hN M R ω.1 ω.2 t hs
        refine ⟨q, hs', ?_⟩
        show _ ∧ _
        rw [hu, hS, hV]
        exact ⟨h0, hc⟩
      · rintro ⟨q, hs, h⟩
        exact ⟨_, hs, h⟩
    rw [e]
    exact MeasurableSet.iUnion fun q =>
      (measurableSet_stabilizes (lam := lam) _ _ _ _).inter (.const _)
  · intro ω ω' hag
    have hag1 : ∀ y ∈ nbox (0 : Site d) (A * R), ω.1 y = ω'.1 y ∧ ω.2 y = ω'.2 y := fun y hy =>
      hag y (nbox_mono (Nat.le_succ _) hy)
    constructor
    · rintro ⟨t, hs, h⟩
      exact ⟨t, stabilizes_congr _ hN M R _ _ _ _ hag1 t hs, h⟩
    · rintro ⟨t, hs, h⟩
      exact ⟨t, stabilizes_congr _ hN M R _ _ _ _
        (fun y hy => ⟨(hag1 y hy).1.symm, (hag1 y hy).2.symm⟩) t hs, h⟩

end ArwPoint
