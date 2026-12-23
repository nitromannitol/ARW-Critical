/-
Symmetry in final rotors, `j4_diskGood`: the fields of a third system, the unit change and the
two reference orientations satisfy the hypotheses of the disk lemma on a placed disk.

The data `J4Third`, `diskOf` and the statement `j4_diskGood` are the ones used for the bad-site bound. The proof
uses `j1_unit`, `j1_edge`, `disk_inside` and `disk_arc`, which are proved, so no hypothesis is left.
-/
import FinalRotors.J3
import FinalRotors.J1b
import FinalRotors.J1e
import FinalRotors.J20
import FinalRotors.J2P

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

/-- A third system on `S`: the true one or another reference. `A k` is its field minus `E_k`,
and `h` its orientation. -/
structure J4Third {q m : Z2} (T : TorusFields q m) (S : Set Z2) (A : Z2 → Fin 2 → Z2 → ℤ)
    (h : Fin 2 → Z2 → ℝ) : Prop where
  half : ∀ i x, x ∈ S → h i x = 1 / 2 ∨ h i x = -(1 / 2)
  change : ∀ k k' i x, x ∈ S → x + unitStep i ∈ S → A k i x - A k' i x = CtOf T k k' i x
  sol : ∀ k, ∀ v ∈ S, ∑ d : Fin 4, flowZ (A k) v d = 0
  acyc : ∀ k, ¬ HasDirIn S (A k)

/-- The data of the disk lemma for the disk `P`, the third system `(A, h)` and the unit change from `k0` to `k1`. -/
noncomputable def diskOf {q m : Z2} (P : Placed) (T : TorusFields q m) (A : Z2 → Fin 2 → Z2 → ℤ)
    (h : Fin 2 → Z2 → ℝ) (k0 k1 ℓ : Z2) : DiskData :=
  { P.data with
    A := A k0
    Ct := CtOf T k0 k1
    η0 := etaRef T k0 ℓ
    η1 := etaRef T k1 ℓ
    d0 := dOf (A k0) h (etaRef T k0 ℓ)
    d1 := dOf (A k1) h (etaRef T k1 ℓ) }

/-- The fields satisfy the hypotheses of the disk lemma on a placed disk. -/
def j4_diskGood : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), 0 < ‖toC q‖ → ∀ (A : Z2 → Fin 2 → Z2 → ℤ) (h : Fin 2 → Z2 → ℝ)
    (P : Placed) (k0 k1 ℓ : Z2), Nbr k0 k1 → Compatible k0 ℓ → Compatible k1 ℓ → P.Geom (CtOf T k0 k1) →
    J4Third T (Set.Icc P.p P.q) A h → (diskOf P T A h k0 k1 ℓ).Good

namespace J4Good

/-- The flow out of `x` in direction `d` is the value on the edge, up to a sign that does not depend on the
field. -/
private lemma flowZ_sign (x : Z2) (d : Fin 4) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    ∀ F : Fin 2 → Z2 → ℤ, flowZ F x d = s * F (edgeOf x d).2 (edgeOf x d).1 := by
  have hd4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases hd4 d with rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, fun F => (one_mul _).symm⟩
  · exact ⟨1, Or.inl rfl, fun F => (one_mul _).symm⟩
  · exact ⟨-1, Or.inr rfl, fun F => (neg_one_mul _).symm⟩
  · exact ⟨-1, Or.inr rfl, fun F => (neg_one_mul _).symm⟩

/-- A circuit in `S` sees only the edges with both ends in `S`. -/
private lemma hasDirIn_congr {S : Set Z2} {F G : Fin 2 → Z2 → ℤ}
    (h : ∀ i x, x ∈ S → x + unitStep i ∈ S → F i x = G i x) : HasDirIn S F → HasDirIn S G := by
  rintro ⟨k, l, hS, hF⟩
  have e : ∀ i, flowZ F (l.x i) (l.d i) = flowZ G (l.x i) (l.d i) := by
    intro i
    obtain ⟨s, -, hs⟩ := flowZ_sign (l.x i) (l.d i)
    have h1 : l.x i + step (l.d i) ∈ S := by
      rw [← l.next i]
      exact hS _
    rw [hs F, hs G]
    congr 1
    rcases edgeOf_ends (l.x i) (l.d i) with ⟨a, b⟩ | ⟨a, b⟩
    · refine h _ _ ?_ ?_
      · rw [a]; exact hS i
      · rw [b]; exact h1
    · refine h _ _ ?_ ?_
      · rw [a]; exact h1
      · rw [b]; exact hS i
  refine ⟨k, l, hS, ?_⟩
  simpa only [e] using hF

private lemma dOf_eq {A : Fin 2 → Z2 → ℤ} {η3 η : Fin 2 → Z2 → ℝ} {e : Z2 × Fin 2} {n : ℕ} {a : ℤ} {h h0 : ℝ}
    (ha : A e.2 e.1 = a) (h3 : η3 e.2 e.1 = h) (h4 : η e.2 e.1 = h0) (hn : (n : ℝ) = a * (a - (h - h0))) :
    dOf A η3 η e = n := by
  unfold dOf
  rw [ha, h3, h4, ← hn, round_natCast, Int.toNat_natCast]

end J4Good

/-- The fields of a placed disk satisfy the hypotheses of the disk lemma. -/
theorem j4_diskGood_holds : j4_diskGood := by
  intro q m T hq A h P k0 k1 ℓ hn h0 h1 G J
  have hn' : Nbr k1 k0 := by
    obtain ⟨j, e | e⟩ := hn
    · exact ⟨j, Or.inr e⟩
    · exact ⟨j, Or.inl e⟩
  obtain ⟨-, hC1, hCsol, hη, hhalf0, hccw0⟩ := j1_unit_holds q m T hq k0 k1 ℓ hn h0 h1
  obtain ⟨-, -, -, -, hhalf1, hccw1⟩ := j1_unit_holds q m T hq k1 k0 ℓ hn' h1 h0
  -- the unit change carries `A k0` to `A k1` on the box
  have hch : ∀ i x, x ∈ Set.Icc P.p P.q → x + unitStep i ∈ Set.Icc P.p P.q →
      A k0 i x - CtOf T k0 k1 i x = A k1 i x := by
    intro i x hx hy
    have := J.change k0 k1 i x hx hy
    omega
  have hnoCt : ¬ HasDirIn (Set.Icc P.p P.q) (fun i x => A k0 i x - CtOf T k0 k1 i x) := fun c =>
    J.acyc k1 (J4Good.hasDirIn_congr hch c)
  have hccwIn : ∀ {S : Set Z2} {η : Fin 2 → Z2 → ℝ}, HasCcwIn S η → HasCcwIn Set.univ η := by
    rintro S η ⟨k, l, -, hl⟩
    exact ⟨k, l, fun _ => Set.mem_univ _, hl⟩
  -- every field but `off` and `charge`, for any tests that are large enough
  have good : ∀ d0 d1 : Z2 × Fin 2 → ℕ,
      (∀ e, P.data.meets e → P.data.C e.2 e.1 = 0 → 0 < (A k0 e.2 e.1 : ℝ) * etaRef T k0 ℓ e.2 e.1 →
        |A k0 e.2 e.1| ≤ d0 e) →
      (∀ j < P.n, max (-flowZ (A k0) (P.c j) (P.d j)) 0 + max (flowZ (A k0) (P.c j) (P.d j) - 1) 0
        ≤ (d0 (edgeOf (P.c j) (P.d j)) : ℤ) + d1 (edgeOf (P.c j) (P.d j))) →
      DiskData.Good { P.data with
        A := A k0, Ct := CtOf T k0 k1, η0 := etaRef T k0 ℓ, η1 := etaRef T k1 ℓ, d0 := d0, d1 := d1 } := by
    intro d0 d1 hoff hcharge
    exact
      { two := G.two
        next := G.next
        inj := G.inj
        box := G.box
        ends := G.ends
        cut := G.cut
        sol := J.sol k0
        solCt := fun v _ => hCsol v
        ctEq := G.ctEq
        noA := J.acyc k0
        noACt := hnoCt
        half := fun e _ => hhalf0 e.2 e.1
        half1 := fun e _ => hhalf1 e.2 e.1
        diff := fun e he => by
          show etaRef T k1 ℓ e.2 e.1 = etaRef T k0 ℓ e.2 e.1 + (P.data.C e.2 e.1 : ℝ)
          rw [hη e.2 e.1, G.ctEq e he]
        ccw0 := fun c => hccw0 (hccwIn c)
        ccw1 := fun c => hccw1 (hccwIn c)
        off := hoff
        charge := hcharge }
  -- the facts on the disk, from large tests
  have hY := good (fun e => (A k0 e.2 e.1).natAbs) 0
    (fun e _ _ _ => (Int.natCast_natAbs _).symm.le)
    (fun j _ => by
      obtain ⟨s, hs1, hs⟩ := J4Good.flowZ_sign (P.c j) (P.d j)
      have : |flowZ (A k0) (P.c j) (P.d j)|
          = ((A k0 (edgeOf (P.c j) (P.d j)).2 (edgeOf (P.c j) (P.d j)).1).natAbs : ℤ) := by
        rw [hs, Int.natCast_natAbs, abs_mul]
        rcases hs1 with rfl | rfl <;> simp
      simp only [Pi.zero_apply, Nat.cast_zero, add_zero]
      rcases abs_cases (flowZ (A k0) (P.c j) (P.d j)) with ⟨a, _⟩ | ⟨a, _⟩ <;> omega)
  have hin := disk_inside_holds _ hY
  have harc := disk_arc_holds _ hY
  -- both ends of a meeting edge are in the box
  have hends : ∀ e, P.data.meets e → e.1 ∈ Set.Icc P.p P.q ∧ e.1 + unitStep e.2 ∈ Set.Icc P.p P.q := by
    intro e he
    have key : ∀ i : Fin 2, (e.1 ∈ Set.Icc (P.p + unitStep 0 + unitStep 1) (P.q - unitStep 0 - unitStep 1) ∨
          e.1 + unitStep e.2 ∈ Set.Icc (P.p + unitStep 0 + unitStep 1) (P.q - unitStep 0 - unitStep 1)) →
        (P.p i ≤ e.1 i ∧ e.1 i ≤ P.q i) ∧ P.p i ≤ (e.1 + unitStep e.2) i ∧ (e.1 + unitStep e.2) i ≤ P.q i := by
      intro i hm
      have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      have u : ∀ a b : Fin 2, 0 ≤ unitStep a b ∧ unitStep a b ≤ 1 := by
        intro a b
        unfold unitStep
        rw [Pi.single_apply]
        split_ifs <;> omega
      have w : unitStep 0 i + unitStep 1 i = 1 := by
        unfold unitStep
        rcases h2 i with rfl | rfl <;> simp
      have := u e.2 i
      rcases hm with ⟨a, b⟩ | ⟨a, b⟩ <;>
        · have a' := a i
          have b' := b i
          simp only [Pi.add_apply, Pi.sub_apply] at a' b' ⊢
          omega
    have hm : e.1 ∈ Set.Icc (P.p + unitStep 0 + unitStep 1) (P.q - unitStep 0 - unitStep 1) ∨
        e.1 + unitStep e.2 ∈ Set.Icc (P.p + unitStep 0 + unitStep 1) (P.q - unitStep 0 - unitStep 1) :=
      he.imp (fun a => hin a) fun a => hin a
    exact ⟨⟨fun i => (key i hm).1.1, fun i => (key i hm).1.2⟩, fun i => (key i hm).2.1, fun i => (key i hm).2.2⟩
  -- the two tests of a meeting edge
  have tests : ∀ e, P.data.meets e → ∃ n0 n1 : ℕ,
      dOf (A k0) h (etaRef T k0 ℓ) e = n0 ∧ dOf (A k1) h (etaRef T k1 ℓ) e = n1 ∧
      (CtOf T k0 k1 e.2 e.1 = 0 → 0 < (A k0 e.2 e.1 : ℝ) * etaRef T k0 ℓ e.2 e.1 → |A k0 e.2 e.1| ≤ n0) ∧
      (CtOf T k0 k1 e.2 e.1 ≠ 0 → max (-(A k0 e.2 e.1 * CtOf T k0 k1 e.2 e.1)) 0
        + max (A k0 e.2 e.1 * CtOf T k0 k1 e.2 e.1 - 1) 0 ≤ (n0 : ℤ) + n1) := by
    intro e he
    obtain ⟨hx, hy⟩ := hends e he
    have hc : CtOf T k0 k1 e.2 e.1 = 0 ∨ CtOf T k0 k1 e.2 e.1 = 1 ∨ CtOf T k0 k1 e.2 e.1 = -1 := by
      have := abs_le.1 (hC1 e.2 e.1)
      omega
    obtain ⟨n0, n1, e0, e1, hoff, hch'⟩ := j1_edge_holds (A k0 e.2 e.1) (CtOf T k0 k1 e.2 e.1) (h e.2 e.1)
      (etaRef T k0 ℓ e.2 e.1) (etaRef T k1 ℓ e.2 e.1) hc (J.half e.2 e.1 hx) (hhalf0 _ _) (hhalf1 _ _)
      (hη e.2 e.1)
    have hA1 : A k1 e.2 e.1 = A k0 e.2 e.1 - CtOf T k0 k1 e.2 e.1 := (hch _ _ hx hy).symm
    refine ⟨n0, n1, J4Good.dOf_eq rfl rfl rfl e0, J4Good.dOf_eq hA1 rfl rfl ?_, hoff, hch'⟩
    rw [e1]
    push_cast
    ring
  -- the tests of the disk
  refine good (dOf (A k0) h (etaRef T k0 ℓ)) (dOf (A k1) h (etaRef T k1 ℓ)) (fun e he hc hp => ?_)
    (fun j hj => ?_)
  · obtain ⟨n0, n1, e0, -, hoff, -⟩ := tests e he
    rw [e0]
    exact hoff ((G.ctEq e he).trans hc) hp
  · have hflow : flowZ P.data.C (P.c j) (P.d j) = 1 := harc.1 j hj
    obtain ⟨s, hs1, hs⟩ := J4Good.flowZ_sign (P.c j) (P.d j)
    set e := edgeOf (P.c j) (P.d j) with he'
    have hm : P.data.meets e := by
      rcases Nat.eq_zero_or_pos j with z | z
      · have h2 := G.two
        have h1' : P.c 1 ∈ P.data.inside := G.ends.2.2 1 Nat.one_pos (by omega)
        have h3 : P.c 1 = P.c 0 + step (P.d 0) := G.next 0 (by omega)
        have := meets_of_inside P.data h1' (P.d 0 + 2)
        rw [h3, edgeOf_rev] at this
        rw [he', z]
        exact this
      · exact meets_of_inside P.data (G.ends.2.2 j z hj) _
    obtain ⟨n0, n1, e0, e1, -, hch'⟩ := tests e hm
    have hsc : s * CtOf T k0 k1 e.2 e.1 = 1 := by rw [G.ctEq e hm, ← hs]; exact hflow
    have hcs : CtOf T k0 k1 e.2 e.1 = s := by
      rcases hs1 with rfl | rfl <;> omega
    have hA : flowZ (A k0) (P.c j) (P.d j) = A k0 e.2 e.1 * CtOf T k0 k1 e.2 e.1 := by
      rw [hs, hcs, mul_comm]
    have hc0 : CtOf T k0 k1 e.2 e.1 ≠ 0 := by
      rw [hcs]
      rcases hs1 with rfl | rfl <;> decide
    rw [hA, e0, e1]
    exact hch' hc0

#print axioms j4_diskGood_holds

end FinalRotors
