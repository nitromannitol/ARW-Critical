/-
The quadratic term of the tree of states at the critical point: over the initial law, the mean
product of the widths of the two children of the root equals `s u`. When the vertices are
processed in order, the product of the numbers of pending frontier vertices on the two sides of
the root keeps its mean; at the start it is the indicator that the root has both children.
-/
import HighDimSeeded.TailPieces
import HighDimSeeded.Proofs.StateRank

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

/-- `1` if the vertex `v` is a child which its parent has. -/
private noncomputable def pendR {h : ℕ} (G : Forest h) (v : ℕ) : ℝ := ((pending G v).toNat : ℝ)

/-- Whether a vertex `v ≥ 1` lies below the first child of the root. -/
private def side (v : ℕ) : Bool := decide (v + 1 < 3 * 2 ^ (gen v - 1))

/-- The pending vertices of `[a, b)` on one side of the root. -/
private noncomputable def half {h : ℕ} (w : Bool) (a b : ℕ) (G : Forest h) : ℝ :=
  ∑ v ∈ Finset.Ico a b, if side v = w then pendR G v else 0

/-- The product of the two counts on the frontier `[a, 2a + 1)`. -/
private noncomputable def T {h : ℕ} (a : ℕ) (G : Forest h) : ℝ :=
  half true a (2 * a + 1) G * half false a (2 * a + 1) G

/-- Below `N`, a vertex exists iff it is processed and pending (or the root); axes stay small. -/
private def Inv {h : ℕ} (a N : ℕ) (G : Forest h) : Prop :=
  (∀ v < N, ((G v).isSome = true ↔ v < a ∧ (v = 0 ∨ pending G v = true))) ∧
  ∀ j nd, G j = some nd → nd.step.1.val ≤ a

private lemma side_kid (a : ℕ) (ha : 1 ≤ a) :
    side (2 * a + 1) = side a ∧ side (2 * a + 2) = side a := by
  obtain ⟨h1, h2⟩ := (Index.gen_eq_iff a _).1 rfl
  obtain ⟨g, hg⟩ : ∃ g, gen a = g + 1 := ⟨gen a - 1, by
    rcases hz : gen a with _ | g
    · rw [hz] at h2; norm_num at h2; omega
    · simp⟩
  rw [hg] at h1 h2
  have e1 : 2 ^ (g + 1) = 2 ^ g * 2 := pow_succ _ _
  have e2 : 2 ^ (g + 2) = 2 ^ (g + 1) * 2 := pow_succ _ _
  have e3 : 2 ^ (g + 2 + 1) = 2 ^ (g + 2) * 2 := pow_succ _ _
  have g1 : gen (2 * a + 1) = g + 2 := (Index.gen_eq_iff _ _).2 ⟨by omega, by omega⟩
  have g2 : gen (2 * a + 2) = g + 2 := (Index.gen_eq_iff _ _).2 ⟨by omega, by omega⟩
  simp only [side, g1, g2, hg, show g + 2 - 1 = g + 1 from rfl, show g + 1 - 1 = g from rfl,
    decide_eq_decide]
  omega

private lemma ev_sum_mul {ι : Type} (s : Finset ι) (P Q : ι → MvPolynomial (Fin 3) ℝ)
    (r p τ : ℝ) : ev (∑ i ∈ s, P i * Q i) r p τ = ∑ i ∈ s, ev (P i) r p τ * ev (Q i) r p τ := by
  simp [ev]

private lemma explore_sum {h : ℕ} {ι : Type} (s : Finset ι) (lam : ℝ) (a : ι → ℝ)
    (Ψ : ι → Forest h → MvPolynomial (Fin 3) ℝ) (ks : List ℕ) (F : Forest h) :
    explore lam (fun G => ∑ i ∈ s, MvPolynomial.C (a i) * Ψ i G) ks F =
      ∑ i ∈ s, MvPolynomial.C (a i) * explore lam (Ψ i) ks F := by
  induction ks generalizing F with
  | nil => simp only [explore]
  | cons k ks ih =>
    simp only [explore]
    split_ifs
    · simp only [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact ih F

private lemma ev_explore_sum {h : ℕ} {ι : Type} (s : Finset ι) (lam : ℝ) (a : ι → ℝ)
    (Ψ : ι → Forest h → MvPolynomial (Fin 3) ℝ) (ks : List ℕ) (F : Forest h) (r p τ : ℝ) :
    ∑ i ∈ s, ev (explore lam (Ψ i) ks F) r p τ * a i =
      ev (explore lam (fun G => ∑ i ∈ s, MvPolynomial.C (a i) * Ψ i G) ks F) r p τ := by
  rw [explore_sum]
  simp only [ev, map_sum, map_mul, MvPolynomial.eval_C]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- At `τ = 0` and `p = 1` a draw takes the first unused axis and keeps both children. -/
private lemma draw_sum {h : ℕ} (lam : ℝ) (l : ℕ) (hl : l < 2 ^ (h + 1)) (f : Draw h → ℝ) :
    ∑ c : Draw h, ev (drawWeight lam l c) (sOf lam) 1 0 * f c =
      ∑ b : Bool, ∑ o : Bool, (if b then sOf lam else 1 - sOf lam) *
        (if o then sOf lam else 1 - sOf lam) * f ((⟨l, hl⟩, true), b, o, true, true) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨l, hl⟩, true)]
  · simp [Fintype.sum_prod_type, drawWeight, bitWeight, stepWeight, ev]
  · rintro ⟨⟨i, hi⟩, d⟩ _ he
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [drawWeight, stepWeight]
    split_ifs with h1 h2 <;> simp_all [ev]
  · simp

private lemma fpos_coord {h : ℕ} (F : Forest h) (i : Fin (2 ^ (h + 1))) (j : ℕ)
    (H : ∀ k, 0 < k → k ≤ j → ∀ nd, F k = some nd → nd.step.1 ≠ i) : fpos F j i = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · simp [fpos]
    · have hp : parent (j + 1) < j + 1 := by unfold parent; omega
      simp only [fpos, Pi.add_apply]
      rw [ih _ hp fun k hk hkj => H k hk (by unfold parent at hkj; omega)]
      rcases hF : F (j + 1) with _ | nd
      · simp
      · simp [unit, (H _ (by omega) le_rfl nd hF).symm]

/-- The vertex `a` takes the first unused axis; its position is new, so its old bit is the
proposed one. -/
private lemma addNode_at {h : ℕ} (F : Forest h) (a : ℕ) (ha : 1 ≤ a)
    (hl : axesBefore F a < 2 ^ (h + 1)) (b o k0 k1 : Bool) :
    addNode F a ((⟨axesBefore F a, hl⟩, true), b, o, k0, k1) a =
      some ((⟨axesBefore F a, hl⟩, true), o, b, true, k0 && !(b && !o), k1 && (o && !b)) := by
  have key : ∀ j < a, fpos F j ⟨axesBefore F a, hl⟩ = 0 := fun j hj =>
    fpos_coord F _ j fun k hk hkj nd hnd heq => by
      have := Finset.le_sup (f := fun j => if j = 0 then 0 else
        (F j).elim 0 (fun n => n.step.1.val + 1)) (Finset.mem_range.2 (show k < a by omega))
      simp only [hk.ne', ite_false, hnd, Option.elim, heq] at this
      exact absurd this (Nat.not_succ_le_self _)
  have hE : ((Finset.range a).filter fun j => (F j).isSome = true ∧
      fpos F j = fpos F (parent a) + unit ((⟨axesBefore F a, hl⟩, true) : Step h)) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun j hj ⟨_, he⟩ => ?_
    have := congrFun he ⟨axesBefore F a, hl⟩
    simp [key j (Finset.mem_range.1 hj), key (parent a) (by unfold parent; omega), unit] at this
  simp [addNode, hE]

private lemma addNode_ne {h : ℕ} (F : Forest h) (a v : ℕ) (c : Draw h) (hv : v ≠ a) :
    addNode F a c v = F v := Function.update_of_ne hv _ _

private lemma pend_ne {h : ℕ} (F : Forest h) (a v : ℕ) (c : Draw h) (hv : parent v ≠ a) :
    pending (addNode F a c) v = pending F v := by
  simp only [pending, addNode_ne F a _ c hv]

private lemma ax_le {h : ℕ} (F : Forest h) (a : ℕ)
    (H : ∀ j nd, F j = some nd → nd.step.1.val ≤ a) : axesBefore F a ≤ a + 1 :=
  Finset.sup_le fun j _ => by
    split_ifs
    · omega
    rcases hj : F j with _ | nd
    · simp
    · simpa using H j nd hj

private lemma inv_add {h : ℕ} (F : Forest h) (a N : ℕ) (ha : 1 ≤ a) (hF : Inv a N F)
    (hp : pending F a = true) (hl : axesBefore F a < 2 ^ (h + 1)) (b o : Bool) :
    Inv (a + 1) N (addNode F a ((⟨axesBefore F a, hl⟩, true), b, o, true, true)) := by
  refine ⟨fun v hv => ?_, fun j nd hj => ?_⟩
  · rcases lt_trichotomy v a with hva | hva | hva
    · rw [addNode_ne _ _ _ _ hva.ne, pend_ne _ _ _ _ (by unfold parent; omega), hF.1 v hv]
      exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨hva, h.2⟩⟩
    · subst v
      simp [addNode_at F a ha hl, pend_ne F a a _ (by unfold parent; omega), hp]
    · rw [addNode_ne _ _ _ _ hva.ne', hF.1 v hv]
      exact ⟨fun h => absurd h.1 (by omega), fun h => absurd h.1 (by omega)⟩
  · by_cases hja : j = a
    · subst j
      rw [addNode_at F a ha hl, Option.some.injEq] at hj
      subst hj
      exact ax_le F a hF.2
    · rw [addNode_ne _ _ _ _ hja] at hj
      exact (hF.2 j nd hj).trans (by omega)

private lemma inv_skip {h : ℕ} (F : Forest h) (a N : ℕ) (ha : 1 ≤ a) (hF : Inv a N F)
    (hp : ¬pending F a = true) : Inv (a + 1) N F := by
  refine ⟨fun v hv => ?_, fun j nd hj => (hF.2 j nd hj).trans (by omega)⟩
  rw [hF.1 v hv]
  rcases lt_trichotomy v a with hva | rfl | hva
  · exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨hva, h.2⟩⟩
  · exact ⟨fun h => absurd h.1 (lt_irrefl _), fun h => (h.2.elim (fun e => by omega) hp).elim⟩
  · exact ⟨fun h => absurd h.1 (by omega), fun h => absurd h.1 (by omega)⟩

private lemma half_bot {h : ℕ} (w : Bool) (a : ℕ) (G : Forest h) :
    half w a (2 * a + 1) G =
      (if side a = w then pendR G a else 0) + half w (a + 1) (2 * a + 1) G :=
  Finset.sum_eq_sum_Ico_succ_bot (by omega) _

private lemma half_top {h : ℕ} (w : Bool) (a : ℕ) (ha : 1 ≤ a) (G : Forest h) :
    half w (a + 1) (2 * (a + 1) + 1) G = half w (a + 1) (2 * a + 1) G +
      if side a = w then pendR G (2 * a + 1) + pendR G (2 * a + 2) else 0 := by
  obtain ⟨s1, s2⟩ := side_kid a ha
  rw [half, show 2 * (a + 1) + 1 = 2 * a + 1 + 1 + 1 by ring,
    Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), s1,
    show 2 * a + 1 + 1 = 2 * a + 2 by ring, s2, half]
  split_ifs <;> ring

private lemma kid_pend {h : ℕ} (G : Forest h) (a : ℕ) :
    pendR G (2 * a + 1) = (G a).elim 0 (fun n => ((n.kid 0).toNat : ℝ)) ∧
      pendR G (2 * a + 2) = (G a).elim 0 (fun n => ((n.kid 1).toNat : ℝ)) := by
  have p1 : parent (2 * a + 1) = a := by unfold parent; omega
  have p2 : parent (2 * a + 2) = a := by unfold parent; omega
  have c1 : childNo (2 * a + 1) = 0 := by unfold childNo; omega
  have c2 : childNo (2 * a + 2) = 1 := by unfold childNo; omega
  rcases hG : G a with _ | n <;> simp [pendR, pending, p1, p2, c1, c2, hG]

/-- The frontier counts after the vertex `a` is processed with the draw of positive weight. -/
private lemma T_add {h : ℕ} (F : Forest h) (a : ℕ) (ha : 1 ≤ a)
    (hl : axesBefore F a < 2 ^ (h + 1)) (b o : Bool) :
    T (a + 1) (addNode F a ((⟨axesBefore F a, hl⟩, true), b, o, true, true)) =
      (half true (a + 1) (2 * a + 1) F +
        if side a = true then ((!(b && !o)).toNat : ℝ) + (o && !b).toNat else 0) *
      (half false (a + 1) (2 * a + 1) F +
        if side a = false then ((!(b && !o)).toNat : ℝ) + (o && !b).toNat else 0) := by
  have hw : ∀ w, half w (a + 1) (2 * (a + 1) + 1)
      (addNode F a ((⟨axesBefore F a, hl⟩, true), b, o, true, true)) =
      half w (a + 1) (2 * a + 1) F +
        if side a = w then ((!(b && !o)).toNat : ℝ) + (o && !b).toNat else 0 := fun w => by
    rw [half_top w a ha, (kid_pend _ a).1, (kid_pend _ a).2, addNode_at F a ha hl]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_Ico] at hv
      simp only [pendR, pend_ne F a v _ (by unfold parent; omega)]
  simp only [T, hw]

/-- One processed vertex keeps the mean of the product of the two frontier counts. -/
private lemma mart {h : ℕ} (lam : ℝ) (N : ℕ) (hN : N < 2 ^ (h + 1))
    (Φ : Forest h → MvPolynomial (Fin 3) ℝ)
    (hΦ : ∀ G, Inv N N G → ev (Φ G) (sOf lam) 1 0 = T N G) :
    ∀ n a (F : Forest h), a + n = N → 1 ≤ a → Inv a N F →
      ev (explore lam Φ (List.range' a n) F) (sOf lam) 1 0 = T a F := by
  intro n
  induction n with
  | zero => intro a F haN _ hF; subst haN; exact hΦ F hF
  | succ n ih =>
    intro a F haN ha hF
    have hl : axesBefore F a < 2 ^ (h + 1) := lt_of_le_of_lt (ax_le F a hF.2) (by omega)
    rw [show List.range' a (n + 1) = a :: List.range' (a + 1) n from rfl, explore]
    split_ifs with hp
    · rw [ev_sum_mul, draw_sum lam _ hl]
      have hT := fun b o => ih (a + 1) _ (by omega) (by omega) (inv_add F a N ha hF hp hl b o)
      simp only [hT, T_add F a ha hl]
      rw [T, half_bot, half_bot]
      cases side a <;> simp [pendR, hp] <;> ring
    · rw [ih (a + 1) F (by omega) (by omega) (inv_skip F a N ha hF hp)]
      have hnone : F a = none := by
        rcases hFa : F a with _ | nd
        · rfl
        · exact absurd ((hF.1 a (by omega)).1 (by simp [hFa])).1 (lt_irrefl _)
      simp only [T, half_top _ _ ha, half_bot, (kid_pend F a).1, (kid_pend F a).2, hnone]
      simp [pendR, hp]

private lemma canon_elim {h : ℕ} {β : Type} (G : Forest h) (ix : ℕ → ℕ) (j : Fin (2 ^ h - 1))
    (d : β) (f : Node h → β) (hf : ∀ n m : Node h, n.2 = m.2 → f n = f m) :
    (canon G ix j).elim d f = (G (ix j.val)).elim d f := by
  unfold canon
  rcases G (ix j.val) with _ | n
  · rfl
  · exact hf _ _ (by split_ifs <;> rfl)

/-- The number of children of a vertex, zero if there is no vertex. -/
private def kids {h : ℕ} (o : Option (Node h)) : ℝ :=
  o.elim 0 (fun n => ((n.kid 0).toNat : ℝ) + (n.kid 1).toNat)

private lemma sum_pairs (f : ℕ → ℝ) (b c : ℕ) (hc : b ≤ c) :
    ∑ v ∈ Finset.Ico (2 * b + 1) (2 * c + 1), f v
      = ∑ u ∈ Finset.Ico b c, (f (2 * u + 1) + f (2 * u + 2)) := by
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    rw [show 2 * (c + 1) + 1 = 2 * c + 1 + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top hc, ih,
      show 2 * c + 1 + 1 = 2 * c + 2 by ring, add_assoc]

/-- The pending vertices on one side of the new frontier are the children of the last generation
of the subtree of that child of the root. -/
private lemma half_eq_sum {m : ℕ} (G : Forest (m + 1)) (w : ℕ) (hw : w ≤ 1) :
    half (decide (w = 0)) (2 ^ (m + 1 + 1) - 1) (2 * (2 ^ (m + 1 + 1) - 1) + 1) G
      = ∑ k : Fin (2 ^ (m + 1) - 1),
          if gen k.val = m + 1 - 1 then kids (G (subIx w k.val)) else 0 := by
  have e1 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have e2 : (2 : ℕ) ^ (m + 1 + 1) = 4 * 2 ^ m := by rw [pow_succ, e1]; ring
  have h0 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlast : (Finset.range (2 ^ (m + 1) - 1)).filter (fun k => gen k = m)
      = Finset.Ico (2 ^ m - 1) (2 * 2 ^ m - 1) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Index.gen_eq_iff, e1]
    omega
  have hR : (∑ k : Fin (2 ^ (m + 1) - 1),
        if gen k.val = m + 1 - 1 then kids (G (subIx w k.val)) else 0)
      = ∑ u ∈ Finset.Ico (2 ^ m - 1 + (w + 1) * 2 ^ m) (2 * 2 ^ m - 1 + (w + 1) * 2 ^ m),
          kids (G u) := by
    rw [Fin.sum_univ_eq_sum_range
        (fun k => if gen k = m + 1 - 1 then kids (G (subIx w k)) else 0),
      Nat.add_sub_cancel, ← Finset.sum_filter, hlast, ← Finset.sum_Ico_add']
    refine Finset.sum_congr rfl fun k hk => ?_
    have hg : gen k = m := by
      rw [← hlast, Finset.mem_filter] at hk
      exact hk.2
    rw [subIx, hg]
  have ha : 2 ^ (m + 1 + 1) - 1 = 2 * (2 * 2 ^ m - 1) + 1 := by omega
  rw [hR, half, ha, sum_pairs _ _ _ (by omega)]
  have hstep : ∀ u ∈ Finset.Ico (2 * 2 ^ m - 1) (2 * (2 * 2 ^ m - 1) + 1),
      ((if side (2 * u + 1) = decide (w = 0) then pendR G (2 * u + 1) else 0)
        + if side (2 * u + 2) = decide (w = 0) then pendR G (2 * u + 2) else 0)
      = if side u = decide (w = 0) then kids (G u) else 0 := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    obtain ⟨s1, s2⟩ := side_kid u (by omega)
    have hk : pendR G (2 * u + 1) + pendR G (2 * u + 2) = kids (G u) := by
      rw [(kid_pend G u).1, (kid_pend G u).2, kids]
      rcases G u with _ | n <;> simp
    rw [s1, s2, ← hk]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]
  have hside : 2 * 2 ^ m - 1 ≤ u → u < 2 * (2 * 2 ^ m - 1) + 1 →
      side u = decide (u + 1 < 3 * 2 ^ m) := by
    intro h1 h2
    have hg : gen u = m + 1 := (Index.gen_eq_iff _ _).2 ⟨by omega, by omega⟩
    rw [side, hg, Nat.add_sub_cancel]
  have hw' : w = 0 ∨ w = 1 := by omega
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [hside h1 h2, decide_eq_decide] at h3
    rcases hw' with rfl | rfl <;> omega
  · rintro ⟨h1, h2⟩
    have h3 : 2 * 2 ^ m - 1 ≤ u ∧ u < 2 * (2 * 2 ^ m - 1) + 1 := by
      rcases hw' with rfl | rfl <;> omega
    refine ⟨h3, ?_⟩
    rw [hside h3.1 h3.2, decide_eq_decide]
    rcases hw' with rfl | rfl <;> omega

/-- The width of the child `w` of the root, after the last generation is explored. -/
private lemma width_child {m : ℕ} (G : Forest (m + 1)) (w : ℕ) (hw : w ≤ 1)
    (hG : Inv (2 ^ (m + 1 + 1) - 1) (2 ^ (m + 1 + 1) - 1) G) :
    (childSt G w).elim 0 stateWidth =
      half (decide (w = 0)) (2 ^ (m + 1 + 1) - 1) (2 * (2 ^ (m + 1 + 1) - 1) + 1) G := by
  rw [half_eq_sum G w hw]
  have hcl : ∀ k, 0 < k → k < 2 ^ (m + 1) - 1 →
      (G (subIx w k)).isSome
        = (G (subIx w (parent k))).elim false (fun n => n.kid (childNo k)) := by
    intro k hk hk'
    obtain ⟨g1, g2⟩ := (Index.gen_eq_iff k _).1 rfl
    obtain ⟨j, hj⟩ : ∃ j, gen k = j + 1 := by
      refine ⟨gen k - 1, ?_⟩
      rcases Nat.eq_zero_or_pos (gen k) with h | h
      · rw [h] at g2
        omega
      · omega
    rw [hj] at g1 g2
    have hjm : j + 1 < m + 1 :=
      (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by omega)
    have p1 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have p2 : (2 : ℕ) ^ (j + 1 + 1) = 4 * 2 ^ j := by rw [pow_succ, p1]; ring
    have p3 : (2 : ℕ) ^ (j + 3) = 8 * 2 ^ j := by rw [pow_add]; ring
    have p4 : (2 : ℕ) ^ (j + 3) ≤ 2 ^ (m + 1 + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hgp : gen (parent k) = j := (Index.gen_eq_iff _ _).2 (by unfold parent; omega)
    have ht : (w + 1) * 2 ^ j ≤ 2 * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
    have hs : subIx w k = k + 2 * ((w + 1) * 2 ^ j) := by
      rw [subIx, hj, p1]
      ring
    have hp : subIx w (parent k) = parent k + (w + 1) * 2 ^ j := by rw [subIx, hgp]
    have hpar : parent (subIx w k) = subIx w (parent k) := by
      rw [hs, hp]
      unfold parent
      omega
    have hno : childNo (subIx w k) = childNo k := by
      rw [hs]
      unfold childNo
      omega
    have hlt : subIx w k < 2 ^ (m + 1 + 1) - 1 := by omega
    have h0 : subIx w k ≠ 0 := by omega
    rw [Bool.eq_iff_iff, hG.1 _ hlt, ← hpar, ← hno]
    simp only [hlt, h0, true_and, false_or, pending]
  cases hs : childSt G w with
  | some s =>
    have e : canon G (subIx w) = s.1 := by
      unfold childSt at hs
      split_ifs at hs with h1 h2
      exact congrArg Subtype.val (Option.some.inj hs)
    simp only [Option.elim_some, stateWidth]
    rw [← e]
    refine Finset.sum_congr rfl fun k _ => if_congr Iff.rfl ?_ rfl
    change kids (canon G (subIx w) k) = kids (G (subIx w k.val))
    unfold canon kids
    cases G (subIx w k.val) with
    | none => rfl
    | some n =>
      simp only [Option.map_some, Option.elim_some]
      split_ifs <;> rfl
  | none =>
    have hz : subIx w 0 = w + 1 := by
      have : gen 0 = 0 := (Index.gen_eq_iff _ _).2 (by norm_num)
      rw [subIx, this]
      ring
    have hnone : (G (w + 1)).isSome = false := by
      rw [Bool.eq_false_iff]
      intro h1
      have hS : IsState (canon G (subIx w)) := isState_canon G (subIx w) (hz.symm ▸ h1)
        (fun j hj hj' => hcl j (Nat.pos_of_ne_zero hj) hj')
      unfold childSt at hs
      rw [ite_eq_left h1, dite_eq_left hS] at hs
      cases hs
    have hall : ∀ k, k < 2 ^ (m + 1) - 1 → (G (subIx w k)).isSome = false := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases Nat.eq_zero_or_pos k with rfl | h
        · rw [hz]
          exact hnone
        · have hp : parent k < k := by unfold parent; omega
          have h1 := ih _ hp (by omega)
          rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h1
          rw [hcl k h hk, h1]
          rfl
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    have h1 := hall k.val k.isLt
    rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h1
    rw [h1]
    exact ite_self _

private lemma inv_ofState {h : ℕ} (t : State h) :
    Inv (2 ^ h - 1) (2 ^ (h + 1) - 1) (ofState t.1) := by
  refine ⟨fun v _ => ?_, fun j nd hj => ?_⟩
  · by_cases hv : v < 2 ^ h - 1
    · have hc := t.2.1 ⟨v, hv⟩
      simp only [ofState, dite_eq_left hv, pending] at hc ⊢
      rw [hc]
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · have hh : h ≠ 0 := by rintro rfl; simp at hv
        simp [h0, hh]
      · have hp : parent v < 2 ^ h - 1 := by unfold parent; omega
        simp [h0.ne', hv, dite_eq_left hp]
    · simp [ofState, hv]
  · by_cases hjl : j < 2 ^ h - 1
    · rw [ofState, dite_eq_left hjl] at hj
      have := t.2.2 ⟨j, hjl⟩ nd hj
      omega
    · simp [ofState, hjl] at hj

private lemma T_one {h : ℕ} (G : Forest h) : T 1 G = pendR G 1 * pendR G 2 := by
  have s1 : side 1 = true := by simp [side, (Index.gen_eq_iff 1 1).2 (by norm_num)]
  have s2 : side 2 = false := by simp [side, (Index.gen_eq_iff 2 1).2 (by norm_num)]
  simp [T, half, show Finset.Ico 1 (2 * 1 + 1) = {1, 2} by decide, s1, s2]

private lemma T_canon {h : ℕ} (hh : 1 ≤ h) (G : Forest h) :
    T (2 ^ h - 1) (ofState (canon G id)) = T (2 ^ h - 1) G := by
  have key : ∀ w, half w (2 ^ h - 1) (2 * (2 ^ h - 1) + 1) (ofState (canon G id)) =
      half w (2 ^ h - 1) (2 * (2 ^ h - 1) + 1) G := fun w => by
    unfold half
    refine Finset.sum_congr rfl fun v hv => ?_
    have hp : parent v < 2 ^ h - 1 := by
      have h2 : 1 < 2 ^ h := Nat.one_lt_two_pow (by omega)
      have h3 := Finset.mem_Ico.1 hv
      show (v - 1) / 2 < 2 ^ h - 1
      omega
    simp only [pendR, pending, ofState, dite_eq_left hp]
    rw [canon_elim G id ⟨parent v, hp⟩ _ _ (fun n m e => by simp [Node.kid, e])]
    rfl
  simp only [T, key]

/-- The quadratic term `ν B(W, W) = s u`. -/
theorem QuadIdStmt_holds : QuadIdStmt := by
  intro lam _ h hh
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have e1 := pow_succ 2 m
  have e2 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 := pow_succ _ _
  have e0 : 0 < 2 ^ m := by positivity
  have hin : ∀ t : State (m + 1), ∑ c, offAt lam (m + 1) (sOf lam) 1 0 t c *
      (c.1.elim 0 stateWidth * c.2.elim 0 stateWidth) = T (2 ^ (m + 1) - 1) (ofState t.1) := by
    intro t
    simp only [offAt]
    rw [ev_explore_sum]
    refine mart lam (2 ^ (m + 1 + 1) - 1) (by omega) _ (fun G hG => ?_) _ _ _ (by omega)
      (by omega) (inv_ofState t)
    rw [Finset.sum_eq_single (childSt G 0, childSt G 1)
      (fun c _ hc => by rw [ite_eq_right (Ne.symm hc), mul_zero]) (by simp), ite_eq_left rfl, mul_one]
    simp only [ev, MvPolynomial.eval_C]
    rw [width_child G 0 (by omega) hG, width_child G 1 (by omega) hG]
    rfl
  have hR : ∀ c : Bool × Bool × Bool × Bool, Inv 1 (2 ^ (m + 1) - 1) (fun k =>
      if k = 0 then some (rootNode (h := m + 1) false c.1 c.2.1 c.2.2.1 c.2.2.2) else none) :=
    fun c => ⟨fun v _ => by by_cases hv : v = 0 <;> simp [hv],
      fun j nd hj => by
        dsimp only at hj
        split_ifs at hj
        rw [Option.some.injEq] at hj
        subst hj
        simp [rootNode, Node.step]⟩
  have hfin : ∀ G : Forest (m + 1), Inv (2 ^ (m + 1) - 1) (2 ^ (m + 1) - 1) G →
      ev (∑ t : State (m + 1), MvPolynomial.C (T (2 ^ (m + 1) - 1) (ofState t.1)) *
        if canon G id = t.1 then 1 else 0) (sOf lam) 1 0 = T (2 ^ (m + 1) - 1) G := by
    intro G hG
    have hS : IsState (canon G id) := isState_canon G id
      ((hG.1 0 (by omega)).2 ⟨by omega, Or.inl rfl⟩) fun k hk0 hk => by
        have := hG.1 k hk
        simp only [pending] at this
        rw [Bool.eq_iff_iff, id, this]
        simp [hk, hk0]
    rw [Finset.sum_eq_single ⟨canon G id, hS⟩
      (fun t _ ht => by rw [ite_eq_right (fun e => ht (Subtype.ext e.symm)), mul_zero]) (by simp),
      ite_eq_left rfl, mul_one]
    simp only [ev, MvPolynomial.eval_C]
    exact T_canon (by omega) G
  have hroot := fun c => mart lam (2 ^ (m + 1) - 1) (by omega) _ hfin (2 ^ (m + 1) - 2) 1 _
    (by omega) le_rfl (hR c)
  simp only [hin, initAt, stateInit, ev_sum_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, ev_explore_sum, hroot, T_one]
  simp [Fintype.sum_prod_type, bitWeight, ev, pendR, pending, parent, childNo,
    rootNode, Node.kid, uOf]
  ring

end ArwHighDim.Seeded
