/-
Following the two flows: from an interior exception to a site of the boundary inside the exceptional set, and the strong
form of Proposition `prop:cardinal`. The other steps enter as hypotheses.
-/
import FinalRotorPaths.RowsSwitch
import FinalRotors.S4
import FinalRotors.S5
import AlignedRotor.Process

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-! ### Small facts -/

private lemma cardinalMain_finite {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) : A.Finite := by
  obtain ⟨l, -, -, hA, -⟩ := h
  refine (support_moveList_finite alignedStack (support_init_single_finite n) l).subset fun x hx => ?_
  rw [hA] at hx
  rw [Function.mem_support, show (moveList alignedStack (StackState.init (Pi.single 0 (n : ℤ))) l).σ x = 1 from hx]
  exact one_ne_zero

private lemma cardinalMain_anti (A : Set Z2) (u : Z2 → ℕ) (x : Z2) (d : Fin 4) :
    diffF A u (x + step d) (d + 2) = - diffF A u x d := by
  have h1 : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
  have h2 : ∀ d : Fin 4, d + 2 + 2 = d := by decide
  unfold diffF
  rw [add_assoc, h1, add_zero, h2, neg_sub]

private lemma cardinalMain_adj (x : Z2) (d : Fin 4) : (zd 2).Adj x (x + step d) := by
  rw [zd_adj_iff, Fin.sum_univ_two]
  fin_cases d <;> simp [step]

private lemma cardinalMain_king (x : Z2) (d : Fin 4) : KingStep x (x + step d) := by
  intro i
  fin_cases d <;> fin_cases i <;> simp [step]

private lemma cardinalMain_cornerKing (f : Z2) (q r : Fin 4) : KingStep (faceCorner f q) (faceCorner f r) := by
  intro i
  fin_cases q <;> fin_cases r <;> fin_cases i <;> simp [faceCorner]

private lemma cardinalMain_cornerFace (x : Z2) (q : Fin 4) : faceCorner (Loop.face x q) q = x := by
  unfold faceCorner Loop.face
  exact sub_add_cancel _ _

private lemma cardinalMain_faceCorner (f : Z2) (q : Fin 4) : Loop.face (faceCorner f q) q = f := by
  unfold faceCorner Loop.face
  exact add_sub_cancel_right _ _

private lemma cardinalMain_cornerStep (f : Z2) (q : Fin 4) : faceCorner f (q + 1) = faceCorner f q + step q := by
  have h : ∀ q : Fin 4, (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (q + 1)
      = (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) q + step q := by decide
  unfold faceCorner
  rw [h, add_assoc]

private lemma cardinalMain_topDir {a b : ℤ} (h : a % 4 = b % 4) : topDir a = topDir b := by
  unfold topDir
  exact congrArg _ (Fin.ext (by simp [h]))

/-- A site of `A` whose two top arrows differ is exceptional. -/
private lemma cardinalMain_exc {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) {z : Z2} (hz : z ∈ A)
    (ht : topDir (u z) ≠ topDir (rotCount A u z)) : z ∈ exceptionalSet A u := by
  rw [mem_exceptional_iff_holds n A u h z hz]
  by_cases hi : mulI z ∈ A
  · refine Or.inr fun h0 => ht (cardinalMain_topDir ?_)
    have h1 : rotCount A u z = u (mulI z) + 1 := by
      change u (mulI z) + A.indicator 1 (mulI z) = _
      rw [Set.indicator_of_mem hi]; rfl
    rw [h1]
    push_cast
    omega
  · exact Or.inl hi

private lemma cardinalMain_boundary {A : Set Z2} {x : Z2} (hx : x ∈ A) (h : x ∉ inner4 A) :
    x ∈ nearestBoundary A := by
  have h' : ∃ d, x + step d ∉ A := by
    by_contra hc
    push Not at hc
    exact h ⟨hx, hc⟩
  obtain ⟨d, hd⟩ := h'
  exact ⟨hx, _, hd, cardinalMain_adj x d⟩

/-- A walk in a finite set which has no circuit ends where the wanted property holds. -/
private lemma cardinalMain_walk {B : Set Z2} (hB : B.Finite) {R : Z2 → Z2 → Prop} (hR : ∀ a b, R a b → b ∈ B)
    (hac : ∀ x, ¬ Relation.TransGen R x x) {Q : Z2 → Prop} (hstep : ∀ a ∈ B, Q a ∨ ∃ b, R a b) :
    ∀ a ∈ B, ∃ b, Relation.ReflTransGen R a b ∧ Q b := by
  have hfin : ∀ a, {y | Relation.TransGen R a y}.Finite := fun a => by
    refine hB.subset fun y (hy : Relation.TransGen R a y) => ?_
    cases hy with
    | single h => exact hR _ _ h
    | tail _ h => exact hR _ _ h
  have key : ∀ k a, a ∈ B → {y | Relation.TransGen R a y}.ncard = k →
      ∃ b, Relation.ReflTransGen R a b ∧ Q b := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro a ha hk
      rcases hstep a ha with hQ | ⟨b, hb⟩
      · exact ⟨a, Relation.ReflTransGen.refl, hQ⟩
      have hlt : {y | Relation.TransGen R b y}.ncard < {y | Relation.TransGen R a y}.ncard := by
        refine Set.ncard_lt_ncard ⟨fun y hy => Relation.TransGen.head hb hy, fun hsub => ?_⟩ (hfin a)
        exact hac b (hsub (Relation.TransGen.single hb))
      obtain ⟨c, hbc, hc⟩ := ih _ (hk ▸ hlt) b (hR _ _ hb) rfl
      exact ⟨c, Relation.ReflTransGen.head hb hbc, hc⟩
  exact fun a ha => key _ a ha rfl

/-! ### The first flow -/

/-- One sign of the first flow, followed from an interior site to the boundary. -/
private lemma cardinalMain_first (hK3 : rowK3) (hK4 : rowK4) {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (hagg : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (a : Z2) (ha : a ∈ inner4 A) (hd : ∃ d, 0 < s * diffF A u a d) :
    ∃ b ∈ nearestBoundary A, Relation.ReflTransGen
      (fun a b => a ∈ inner4 A ∧ b ∈ exceptionalSet A u ∧ ∃ d : Fin 4, b = a + step d ∧ 0 < s * diffF A u a d) a b := by
  obtain ⟨h31, -, h33⟩ := hK3 n A u hagg
  set F : Z2 → Z2 → Prop := fun a b =>
    a ∈ inner4 A ∧ b ∈ exceptionalSet A u ∧ ∃ d : Fin 4, b = a + step d ∧ 0 < s * diffF A u a d with hF
  set P : Set Z2 := {x | x ∈ inner4 A ∧ ∃ d, 0 < s * diffF A u x d} with hP
  -- from a site with an outgoing edge, the next site
  have hnext : ∀ x ∈ P, ∃ b, F x b ∧ (b ∈ nearestBoundary A ∨ b ∈ P) := by
    rintro x ⟨hx, d, hd⟩
    have hbA : x + step d ∈ A := hx.2 d
    have hback : s * diffF A u (x + step d) (d + 2) < 0 := by
      rw [cardinalMain_anti, mul_neg]
      omega
    have hb : x + step d ∈ exceptionalSet A u := by
      refine h33 _ hbA (d + 2) fun h0 => ?_
      rw [h0, mul_zero] at hback
      exact lt_irrefl _ hback
    refine ⟨x + step d, ⟨hx, hb, d, rfl, hd⟩, ?_⟩
    by_cases hbi : x + step d ∈ inner4 A
    · refine Or.inr ⟨hbi, ?_⟩
      by_contra hc
      push Not at hc
      have hsum : ∑ e, s * diffF A u (x + step d) e = 0 := by
        rw [← Finset.mul_sum, (h31 _ hbi).2, mul_zero]
      have hlt : ∑ e, s * diffF A u (x + step d) e < ∑ _e : Fin 4, (0 : ℤ) :=
        Finset.sum_lt_sum (fun e _ => hc e) ⟨d + 2, Finset.mem_univ _, hback⟩
      rw [hsum, Finset.sum_const_zero] at hlt
      exact lt_irrefl _ hlt
    · exact Or.inl (cardinalMain_boundary hbA hbi)
  have hac : ∀ x, ¬ Relation.TransGen (fun a b => F a b ∧ b ∈ P) x x := by
    intro x hx
    have hmem : ∀ a b, (F a b ∧ b ∈ P) → a ∈ inner4 A ∧ b ∈ inner4 A ∧ ∃ d, b = a + step d ∧ 0 < s * diffF A u a d :=
      fun a b h => ⟨h.1.1, h.2.1, h.1.2.2⟩
    rcases hs with rfl | rfl
    · refine hK4 n A u hagg x (Relation.TransGen.mono (fun a b h => ?_) x x hx)
      obtain ⟨h1, h2, d, h3, h4⟩ := hmem a b h
      exact ⟨h1, h2, d, h3, by simpa using h4⟩
    · have hswap : Relation.TransGen (Function.swap
          (fun a b => a ∈ inner4 A ∧ b ∈ inner4 A ∧ ∃ d, b = a + step d ∧ 0 < diffF A u a d)) x x := by
        refine Relation.TransGen.mono (fun a b h => ?_) x x hx
        obtain ⟨h1, h2, d, h3, h4⟩ := hmem a b h
        have h5 : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
        refine ⟨h2, h1, d + 2, by rw [h3, add_assoc, h5, add_zero], ?_⟩
        rw [h3, cardinalMain_anti]
        omega
      exact hK4 n A u hagg x (Relation.transGen_swap.1 hswap)
  have hPfin : P.Finite := (cardinalMain_finite hagg).subset fun x hx => hx.1.1
  obtain ⟨b, hab, c, hbc, hc⟩ := cardinalMain_walk (B := P) hPfin (R := fun a b => F a b ∧ b ∈ P)
    (fun _ _ h => h.2) hac (Q := fun x => ∃ c, F x c ∧ c ∈ nearestBoundary A)
    (fun x hx => by
      obtain ⟨b, hb, h | h⟩ := hnext x hx
      · exact Or.inl ⟨b, hb, h⟩
      · exact Or.inr ⟨b, hb, h⟩) a ⟨ha, hd⟩
  exact ⟨c, hc, (Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ hab).tail hbc⟩

theorem rowK5s_of (hK3 : rowK3) (hK4 : rowK4) : rowK5s := by
  intro n A u hagg x hx ⟨d, hd⟩
  have h0 : ∑ d, diffF A u x d = 0 := ((hK3 n A u hagg).1 x hx).2
  have hsign : ∀ s : ℤ, s = 1 ∨ s = -1 → ∃ e, 0 < s * diffF A u x e := by
    intro s hs
    by_contra hc
    push Not at hc
    have hne : s * diffF A u x d < 0 := by
      refine lt_of_le_of_ne (hc d) fun h => hd ?_
      rcases hs with rfl | rfl <;> omega
    have hsum : ∑ e, s * diffF A u x e = 0 := by rw [← Finset.mul_sum, h0, mul_zero]
    have hlt : ∑ e, s * diffF A u x e < ∑ _e : Fin 4, (0 : ℤ) :=
      Finset.sum_lt_sum (fun e _ => hc e) ⟨d, Finset.mem_univ _, hne⟩
    rw [hsum, Finset.sum_const_zero] at hlt
    exact lt_irrefl _ hlt
  constructor
  · obtain ⟨b, hb, h⟩ := cardinalMain_first hK3 hK4 hagg 1 (Or.inl rfl) x hx (hsign 1 (Or.inl rfl))
    refine ⟨b, hb, Relation.ReflTransGen.mono (fun a b h => ?_) _ _ h⟩
    obtain ⟨h1, h2, e, h3, h4⟩ := h
    exact ⟨h1, h2, e, h3, by omega⟩
  · obtain ⟨b, hb, h⟩ := cardinalMain_first hK3 hK4 hagg (-1) (Or.inr rfl) x hx (hsign (-1) (Or.inr rfl))
    refine ⟨b, hb, Relation.ReflTransGen.mono (fun a b h => ?_) _ _ h⟩
    obtain ⟨h1, h2, e, h3, h4⟩ := h
    exact ⟨h1, h2, e, h3, by omega⟩

/-! ### One step back along the second flow -/

theorem rowK7s_of (hK1 : rowK1) (hK3 : rowK3) (hP3 : rowP3) (hK6 : rowK6) : rowK7s := by
  intro n A u hagg x hx hxX
  obtain ⟨-, -, h33⟩ := hK3 n A u hagg
  obtain ⟨-, hface, hT⟩ := hP3 n A u hagg
  set q0 : Fin 4 := topDir (rotCount A u x) - 1 with hq0
  set f : Z2 := Loop.face x q0 with hf
  have hentry : entryFace A u x = f := rfl
  have hxc : faceCorner f q0 = x := cardinalMain_cornerFace x q0
  rw [hentry]
  refine or_iff_not_imp_left.2 fun hleft => ?_
  -- an exceptional corner is neither on the boundary nor on an edge with a difference of the flows
  have hcorner : ∀ q, faceCorner f q ∈ exceptionalSet A u →
      faceCorner f q ∈ inner4 A ∧ ∀ d, diffF A u (faceCorner f q) d = 0 := by
    intro q hq
    have hin : faceCorner f q ∈ inner4 A := by
      by_contra hc
      exact hleft ⟨_, hq, ⟨q, rfl⟩, Or.inl (cardinalMain_boundary hq.1 hc)⟩
    refine ⟨hin, fun d => ?_⟩
    by_contra hd
    exact hleft ⟨_, hq, ⟨q, rfl⟩, Or.inr ⟨hin, d, hd⟩⟩
  -- three corners are occupied
  have hnbr : ∀ q, q ≠ q0 + 2 → faceCorner f q ∈ A := by
    intro q hq
    have h : ∀ q q0 : Fin 4, q ≠ q0 + 2 → q = q0 ∨ q = q0 + 1 ∨ q0 = q + 1 := by decide
    rcases h q q0 hq with h | h | h
    · rw [h, hxc]; exact hx.1
    · rw [h, cardinalMain_cornerStep, hxc]; exact hx.2 _
    · have h1 : faceCorner f q0 = faceCorner f q + step q := by rw [h, cardinalMain_cornerStep]
      have h2 : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
      have h3 : faceCorner f q = x + step (q + 2) := by
        rw [← hxc, h1, add_assoc, h2, add_zero]
      rw [h3]; exact hx.2 _
  have hedge : ∀ q, diffF A u (faceCorner f q) q = 0 := by
    intro q
    by_contra hd
    have h : ∀ q q0 : Fin 4, q ≠ q0 + 2 ∨ q + 1 ≠ q0 + 2 := by decide
    rcases h q q0 with h | h
    · have hA := hnbr q h
      exact hd ((hcorner q (h33 _ hA q hd)).2 q)
    · have hA := hnbr (q + 1) h
      have hd' : diffF A u (faceCorner f (q + 1)) (q + 2) ≠ 0 := by
        rw [cardinalMain_cornerStep, cardinalMain_anti]
        exact neg_ne_zero.2 hd
      exact hd' ((hcorner (q + 1) (h33 _ hA _ hd')).2 _)
  -- the face balances in the second flow
  have hzero : ∑ q : Fin 4, secondArrow (fun y => (u y : ℤ)) (fun y => (rotCount A u y : ℤ)) (faceCorner f q) q = 0 := by
    rw [hface f]
    exact Finset.sum_eq_zero fun q _ => hedge q
  have htx : topDir (u x) ≠ topDir (rotCount A u x) := (hT x (hK1 n A u hagg x hx)).1 hxX
  have hax : secondArrow (fun y => (u y : ℤ)) (fun y => (rotCount A u y : ℤ)) (faceCorner f q0) q0 = -1 := by
    rw [hxc]
    unfold secondArrow
    rw [if_neg, if_pos hq0.symm]
    · rfl
    · intro h
      exact htx (sub_left_injective (h.trans hq0))
  obtain ⟨q, hq⟩ : ∃ q : Fin 4,
      0 < secondArrow (fun y => (u y : ℤ)) (fun y => (rotCount A u y : ℤ)) (faceCorner f q) q := by
    by_contra hc
    push Not at hc
    have hlt : ∑ q : Fin 4, secondArrow (fun y => (u y : ℤ)) (fun y => (rotCount A u y : ℤ)) (faceCorner f q) q
        < ∑ _q : Fin 4, (0 : ℤ) :=
      Finset.sum_lt_sum (fun q _ => hc q) ⟨q0, Finset.mem_univ _, by rw [hax]; norm_num⟩
    rw [hzero, Finset.sum_const_zero] at hlt
    exact lt_irrefl _ hlt
  set z : Z2 := faceCorner f q with hz
  have hz1 : topDir (u z) - 1 = q ∧ topDir (rotCount A u z) - 1 ≠ q := by
    unfold secondArrow at hq
    by_cases h1 : topDir (u z) - 1 = q
    · refine ⟨h1, fun h2 => ?_⟩
      rw [if_pos h1, if_pos h2] at hq
      exact lt_irrefl _ hq
    · rw [if_neg h1] at hq
      split_ifs at hq <;> omega
  have htz : topDir (u z) ≠ topDir (rotCount A u z) := fun h => hz1.2 (h ▸ hz1.1)
  have hstep : SecondStep (fun y => (u y : ℤ)) (fun y => (rotCount A u y : ℤ)) z x := by
    refine ⟨htz, htx, ?_⟩
    change Loop.face z (topDir (u z) - 1) = Loop.face x (topDir (rotCount A u x) - 1)
    rw [hz1.1, ← hq0, ← hf, hz, cardinalMain_faceCorner]
  by_cases hzA : z ∈ A
  · have hzX := cardinalMain_exc hagg hzA htz
    exact ⟨z, (hcorner q hzX).1, hzX, hstep⟩
  -- the vacant corner
  exfalso
  have huz : u z = 0 := Nat.eq_zero_of_not_pos fun h => hzA (used_mem hagg _ h)
  have hq' : q = 0 := by
    rw [← hz1.1, huz]
    decide
  have hzf : z = f := by
    rw [hz, hq']
    have h : (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) 0 = 0 := by decide
    rw [faceCorner, h, add_zero]
  have hq02 : q0 = 2 := by
    have h : q = q0 + 2 := by
      by_contra h
      exact hzA (hnbr q h)
    have h' : ∀ q0 : Fin 4, (0 : Fin 4) = q0 + 2 → q0 = 2 := by decide
    exact h' q0 (hq' ▸ h)
  have hc : ∀ q, faceCorner z q = faceCorner f q := fun q => by rw [hzf]
  have h11 : z + ![1, 1] = x := by
    rw [← hxc, hq02, ← hc]
    rfl
  have hn : ∀ q : Fin 4, q ≠ 0 → q ≠ 2 → faceCorner f q ∉ exceptionalSet A u := by
    intro r hr0 hr2 hX
    have hin := (hcorner r hX).1
    have h : ∀ r : Fin 4, r ≠ 0 → r ≠ 2 → r + 1 = 0 ∨ r = 0 + 1 := by decide
    -- such a corner is next to the vacant one
    have hadj : (zd 2).Adj (faceCorner f r) z := by
      rcases h r hr0 hr2 with h1 | h1
      · have : z = faceCorner f r + step r := by rw [← cardinalMain_cornerStep, h1, hz, hq']
        rw [this]; exact cardinalMain_adj _ _
      · have h5 : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
        have h2 : faceCorner f r = z + step 0 := by rw [h1, cardinalMain_cornerStep, hz, hq']
        have : z = faceCorner f r + step (0 + 2) := by rw [h2, add_assoc, h5, add_zero]
        rw [this]; exact cardinalMain_adj _ _
    exact hleft ⟨_, hX, ⟨r, rfl⟩, Or.inl ⟨hX.1, z, hzA, hadj⟩⟩
  have e1 : z + step 0 = faceCorner f 1 := by
    rw [hzf]
    have h : (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) 1 = step 0 := by decide
    rw [faceCorner, h]
  have e3 : z + step 1 = faceCorner f 3 := by
    rw [hzf]
    have h : (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) 3 = step 1 := by decide
    rw [faceCorner, h]
  have d0 : diffF A u z 0 = 0 := by
    have h := hedge 0
    rwa [show faceCorner f 0 = z from (congrArg (faceCorner f) hq').symm.trans hz.symm] at h
  have d1 : diffF A u z 1 = 0 := by
    have h := cardinalMain_anti A u (faceCorner f 3) 3
    have h2 : faceCorner f 3 + step 3 = z := by
      rw [← e3, add_assoc, show step 1 + step 3 = (0 : Z2) by decide, add_zero]
    rw [h2, hedge 3, neg_zero] at h
    exact h
  exact hK6 n A u hagg z hzA (h11 ▸ hx) (e1 ▸ hn 1 (by decide) (by decide)) (e3 ▸ hn 3 (by decide) (by decide))
    htz d0 d1

/-! ### The proposition -/

/-- A point which is a combination of two points of a lattice convex set, with its mirror under `mulI`. -/
private lemma cardinalMain_between {S : Set Z2} (hS : LatticeConvex S) {a b y : Z2} (ha : a ∈ S) (hb : b ∈ S)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h : ∀ i, (y i : ℝ) = s * a i + t * b i) : y ∈ S := by
  apply hS
  have e : toC y = s • toC a + t • toC b := by
    apply Complex.ext <;> simp [toC, h]
  rw [e]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_image_of_mem toC ha))
    (subset_convexHull ℝ _ (Set.mem_image_of_mem toC hb)) hs ht hst

private lemma cardinalMain_row {a y b : Z2} (h : RowBetween a y b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ (∀ i, (y i : ℝ) = s * a i + t * b i) ∧
      ∀ i, (mulI y i : ℝ) = s * mulI a i + t * mulI b i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨s, t, hs, ht, hst, h0⟩ : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ (y 0 : ℝ) = s * a 0 + t * b 0 := by
    rcases (h3.trans h4).lt_or_eq with hab | hab
    · have hw : (0 : ℝ) < (b 0 : ℝ) - a 0 := by
        have : (a 0 : ℝ) < b 0 := by exact_mod_cast hab
        linarith
      have hy : (a 0 : ℝ) ≤ y 0 := by exact_mod_cast h3
      have hy' : (y 0 : ℝ) ≤ b 0 := by exact_mod_cast h4
      refine ⟨((b 0 : ℝ) - y 0) / ((b 0 : ℝ) - a 0), ((y 0 : ℝ) - a 0) / ((b 0 : ℝ) - a 0),
        div_nonneg (by linarith) hw.le, div_nonneg (by linarith) hw.le, ?_, ?_⟩
      · rw [← add_div, div_eq_one_iff_eq hw.ne']; ring
      · field_simp
        ring
    · have hy : y 0 = a 0 := by omega
      exact ⟨1, 0, zero_le_one, le_rfl, add_zero 1, by rw [hy]; ring⟩
  have h1' : (y 1 : ℝ) = s * a 1 + t * b 1 := by
    rw [h1, h2, ← add_mul, hst, one_mul]
  refine ⟨s, t, hs, ht, hst, fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact h0
    · exact h1'
  · fin_cases i
    · change ((-(y 1) : ℤ) : ℝ) = s * ((-(a 1) : ℤ) : ℝ) + t * ((-(b 1) : ℤ) : ℝ)
      push_cast
      rw [h1']; ring
    · exact h0

theorem rowK8s_of (hK1 : rowK1) (hK3 : rowK3) (hK5 : rowK5s) (hK7 : rowK7s) (hP5 : rowP5) (hF4 : rowF4) :
    rowK8s := by
  have hflow : ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ),
      IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
      ∀ x ∈ inner4 A, x ∈ exceptionalSet A u → FlowsToBoundary A u x := by
    intro n A u hagg x hx hxX
    obtain ⟨-, h32, -⟩ := hK3 n A u hagg
    set B : Set Z2 := {x | x ∈ inner4 A ∧ x ∈ exceptionalSet A u} with hB
    have hBfin : B.Finite := (cardinalMain_finite hagg).subset fun x hx => hx.1.1
    set R : Z2 → Z2 → Prop := fun a b => a ∈ B ∧ SecondBack A u a b with hR
    have hac : ∀ y, ¬ Relation.TransGen R y y := by
      intro y hy
      have hF := hF4 n A u hagg
      have hrow : ∀ a ∈ B, ∀ b ∈ B, ∀ y, RowBetween a y b → y ∈ {x | 0 < u x} ∩ {x | 0 < u (mulI x)} := by
        intro a ha b hb y hy
        obtain ⟨s, t, hs, ht, hst, h1, h2⟩ := cardinalMain_row hy
        exact ⟨cardinalMain_between hF (S := {x | 0 < u x}) (hK1 n A u hagg a ha.1) (hK1 n A u hagg b hb.1)
            hs ht hst h1,
          cardinalMain_between hF (S := {x | 0 < u x}) (h32 a ha.1 ha.2) (h32 b hb.1 hb.2) hs ht hst h2⟩
      have h1 : AcyclicOn (fun z => (u z : ℤ)) ({x | 0 < u x} ∩ {x | 0 < u (mulI x)}) := fun y hy =>
        AggregateAcyclic_holds n A u hagg y
          (Relation.TransGen.mono (fun _ _ h => ⟨h.1.1, h.2.1.1, h.2.2⟩) y y hy)
      have h2 : AcyclicOn (fun z => (rotCount A u z : ℤ)) ({x | 0 < u x} ∩ {x | 0 < u (mulI x)}) := fun y hy =>
        acyclicOn_rotCount_holds n A u hagg y
          (Relation.TransGen.mono (fun _ _ h => ⟨h.1.2, h.2.1.2, h.2.2⟩) y y hy)
      refine hP5 (fun z => (u z : ℤ)) (fun z => (rotCount A u z : ℤ)) B _ hrow h1 h2 y
        (Relation.transGen_swap.1 (Relation.TransGen.mono (fun a b h => ?_) y y hy))
      exact ⟨⟨h.2.1, h.2.2.1⟩, h.1, h.2.2.2⟩
    obtain ⟨y, hxy, c, hc, hcor, hend⟩ := cardinalMain_walk hBfin (R := R)
      (fun _ _ h => ⟨h.2.1, h.2.2.1⟩) hac
      (Q := fun x => ∃ c ∈ exceptionalSet A u, IsCorner (entryFace A u x) c ∧
        (c ∈ nearestBoundary A ∨ (c ∈ inner4 A ∧ ∃ d, diffF A u c d ≠ 0)))
      (fun a ha => by
        rcases hK7 n A u hagg a ha.1 ha.2 with h | ⟨b, hb⟩
        · exact Or.inl h
        · exact Or.inr ⟨b, ha, hb⟩) x ⟨hx, hxX⟩
    refine ⟨y, Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _ hxy, c, hc, hcor, ?_⟩
    rcases hend with h | ⟨hci, hd⟩
    · exact Or.inl h
    · exact Or.inr ⟨hci, hK5 n A u hagg c hci hd⟩
  refine ⟨fun n => ⟨?_, fun A u hagg x hxX => ?_⟩, fun n A u hagg =>
    ⟨hK1 n A u hagg, hflow n A u hagg⟩⟩
  · exact IsRotorStack.exists_isStackAggregate alignedStack_isRotorStack_holds
      (init_single_nonneg n) (support_init_single_finite n)
  by_cases hx : x ∈ inner4 A
  swap
  · exact ⟨x, cardinalMain_boundary hxX.1 hx, Relation.ReflTransGen.refl⟩
  obtain ⟨y, hxy, c, hc, ⟨r, hr⟩, hend⟩ := hflow n A u hagg x hx hxX
  set J : Z2 → Z2 → Prop := fun p q => q ∈ exceptionalSet A u ∧ KingStep p q with hJ
  -- along the second flow
  have h1 : Relation.ReflTransGen J x y := by
    refine Relation.ReflTransGen.mono (fun a b h => ⟨h.2.1, ?_⟩) _ _ hxy
    have h3 : Loop.face b (topDir (u b) - 1) = entryFace A u a := h.2.2.2.2
    have hb : faceCorner (entryFace A u a) (topDir (u b) - 1) = b := by
      rw [← h3]; exact cardinalMain_cornerFace _ _
    have ha : faceCorner (entryFace A u a) (topDir (rotCount A u a) - 1) = a := cardinalMain_cornerFace _ _
    have := cardinalMain_cornerKing (entryFace A u a) (topDir (rotCount A u a) - 1) (topDir (u b) - 1)
    rwa [ha, hb] at this
  -- one step across the face
  have h2 : J y c := by
    refine ⟨hc, ?_⟩
    have hy : faceCorner (entryFace A u y) (topDir (rotCount A u y) - 1) = y := cardinalMain_cornerFace _ _
    have := cardinalMain_cornerKing (entryFace A u y) (topDir (rotCount A u y) - 1) r
    rwa [hy, ← hr] at this
  have h3 := h1.tail h2
  rcases hend with h | ⟨-, ⟨b, hb, hcb⟩, -⟩
  · exact ⟨c, h, h3⟩
  refine ⟨b, hb, h3.trans (Relation.ReflTransGen.mono (fun p q h => ?_) _ _ hcb)⟩
  obtain ⟨-, hq, d, hd, -⟩ := h
  exact ⟨hq, hd ▸ cardinalMain_king p d⟩

end FinalRotors

#print axioms FinalRotors.rowK5s_of
#print axioms FinalRotors.rowK7s_of
#print axioms FinalRotors.rowK8s_of
