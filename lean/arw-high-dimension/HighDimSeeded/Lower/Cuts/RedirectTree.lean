/-
Cut of the row `RedirectTreeStmt` (o.294-303) into four pieces:
  `MarkStmt`         if the final bit at `j` is 1, some delivery to `j` is the marked one
  `RedirectDetStmt`  a redirected tree has bit 0 at `j`, the same other bits and no fewer
                     pending deliveries
  `WeightStmt`       the weights: the redirected trees cost at most `C * tau`
  `FiniteStmt`       the integral over the tree law is a finite sum over the addresses `≤ b₀`
`redirectTreePiece_of_cut` proves `RedirectTreePiece` from them.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Pieces2

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-! ## Objects -/

/-- Addresses of length at most `b`. -/
abbrev Addr (b : ℕ) := {v : List (Fin 2) // v.length ≤ b}

noncomputable instance (b : ℕ) : Fintype (Addr b) := (List.finite_length_le (Fin 2) b).fintype

/-- The data at one address. -/
noncomputable def oneLaw (d : ℕ) (lam p : ℝ) : Measure (TreeDatum d) :=
  (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 =>
    (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e).prod (coin01 p))

/-- A tree given on the addresses of length at most `b`, and by `t₀` beyond them. -/
def extT {d b : ℕ} (t₀ : List (Fin 2) → TreeDatum d) (σ : Addr b → TreeDatum d) :
    List (Fin 2) → TreeDatum d :=
  fun v => if h : v.length ≤ b then σ ⟨v, h⟩ else t₀ v

/-- The weight of the data on the addresses of length at most `b`. -/
noncomputable def wtT {d b : ℕ} (lam p : ℝ) (σ : Addr b → TreeDatum d) : ℝ :=
  ∏ v, (oneLaw d lam p).real {σ v}

section
variable {d n : ℕ}

/-- The stored bits after the depth `b`. -/
def endConf (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n) (b : ℕ) :
    Conf (Torus d n) :=
  (treeLevels t st j b).1

/-- The sites of the pending deliveries after the depth `b`. -/
def endPend (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n) (b : ℕ) :
    List (Torus d n) :=
  (treeLevels t st j b).2.map Prod.fst

/-- The deliveries of the depths `1, …, k`, in the order in which they are made. -/
def trace (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n) (k : ℕ) :
    List (Torus d n × List (Fin 2)) :=
  (List.range k).flatMap fun i => (treeLevels t st j i).2

/-- The stored bits after the deliveries of the list `l`. -/
def bitsRun (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n))
    (l : List (Torus d n × List (Fin 2))) : Conf (Torus d n) :=
  l.foldl (fun c v => Function.update c v.1 (if (t v.2).1 then none else some 0)) c

/-- `w` is the delivery to `j` which starts the last run of bits `1` at `j` (o.300). The release
jumps, so the bit at `j` is `0` after it. -/
def Marked (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n) (b : ℕ)
    (w : List (Fin 2)) : Prop :=
  (t []).1 = false ∧ ∃ pre post, trace t st j b = pre ++ (j, w) :: post ∧ (t w).1 = true ∧
    bitsRun t (treeLevels t st j 0).1 pre j = some 0 ∧ ∀ v ∈ post, v.1 = j → (t v.2).1 = true

/-- The addresses of the later deliveries to `j`. -/
def runAt (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n) (b : ℕ)
    (w : List (Fin 2)) : Set (List (Fin 2)) :=
  {a | ∃ pre post, trace t st j b = pre ++ (j, w) :: post ∧ (j, a) ∈ post}

/-- The `l`-th vertex of the line starting at `w`. -/
def lineAdr (w : List (Fin 2)) (l : ℕ) : List (Fin 2) := w ++ List.replicate l 0

/-- The site of the `l`-th vertex of the line of `t'`, the first one being reached from `y` by the
step `e`. -/
def lineSite (t' : List (Fin 2) → TreeDatum d) (w : List (Fin 2)) (y : Torus d n)
    (e : Fin d × Bool) : ℕ → Torus d n
  | 0 => tstep y e
  | l + 1 => tstep (lineSite t' w y e l) ((t' (lineAdr w l)).2 0).1

/-- The stored bits of `t` just before the `l`-th vertex of the line is processed. -/
def seenBy (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (w : List (Fin 2)) (l : ℕ) : Conf (Torus d n) :=
  bitsRun t (treeLevels t st j 0).1
    (trace t st j (w.length + l - 1) ++
      (treeLevels t st j (w.length + l - 1)).2.filter fun v => decide (v.2.take w.length < w))

/-- The step, in `t`, from the parent of `w` to `w`. -/
def parentDir (t : List (Fin 2) → TreeDatum d) (w : List (Fin 2)) : Fin d × Bool :=
  ((t w.dropLast).2 (w.getLastD 0)).1

/-- `t'` is obtained from `t` by the surgery of o.300 at the delivery `w`: the edge into `w` is
redirected away from `j`; a line avoiding `j` continues through depth `b`, keeping every bit which
it meets; the later new bits at `j` become `0`; nothing else changes. -/
def Redirect (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n) (b : ℕ)
    (w : List (Fin 2)) (t' : List (Fin 2) → TreeDatum d) : Prop :=
  let u := w.dropLast
  let i := w.getLastD 0
  let y := tstep j ((parentDir t w).1, !(parentDir t w).2)
  let L := b - w.length
  (∀ v, v ≠ u → (∀ l ≤ L, v ≠ lineAdr w l) → v ∉ runAt t st j b w → t' v = t v) ∧
  (t' u).1 = (t u).1 ∧ (∀ k, k ≠ i → (t' u).2 k = (t u).2 k) ∧ ((t' u).2 i).2 = true ∧
  (∀ l ≤ L, lineSite t' w y ((t' u).2 i).1 l ≠ j ∧
    (t' (lineAdr w l)).1 = decide (seenBy t st j w l (lineSite t' w y ((t' u).2 i).1 l) = none) ∧
    ((t' (lineAdr w l)).2 0).2 = true) ∧
  (∀ v ∈ runAt t st j b w, (t' v).1 = false ∧ (t' v).2 = (t v).2)

/-- The state before the release: the particle held at `j`, every other site empty or asleep. -/
def HeldAt (st : Conf (Torus d n)) (j : Torus d n) : Prop :=
  st j = some 1 ∧ ∀ x, x ≠ j → st x = some 0 ∨ st x = none

end

/-! ## Pieces -/

/-- The bits are stable; a release which sleeps leaves nothing pending; if the release jumps and
the final bit at `j` is `1`, there is a marked delivery. -/
def MarkStmt : Prop :=
  ∀ (d n : ℕ) (st : Conf (Torus d n)) (j : Torus d n), HeldAt st j →
    ∀ (b : ℕ) (t : List (Fin 2) → TreeDatum d),
      (∀ x, endConf t st j b x = some 0 ∨ endConf t st j b x = none) ∧
      ((t []).1 = true → (treeLevels t st j b).2 = []) ∧
      ((t []).1 = false → endConf t st j b j = none →
        ∃ w : List (Fin 2), 1 ≤ w.length ∧ w.length ≤ b ∧ Marked t st j b w)

/-- The redirected tree (o.302): at the depth `b` only the bit at `j` has changed, to `0`, and the
pending deliveries contain the old ones. -/
def RedirectDetStmt : Prop :=
  ∀ (d n : ℕ) (st : Conf (Torus d n)) (j : Torus d n), HeldAt st j →
    ∀ (b : ℕ) (t t' : List (Fin 2) → TreeDatum d) (w : List (Fin 2)), 1 ≤ w.length →
      w.length ≤ b → Marked t st j b w → Redirect t st j b w t' →
        endConf t st j b j = none ∧
        endConf t' st j b = Function.update (endConf t st j b) j (some 0) ∧
        (endPend t st j b).Subperm (endPend t' st j b)

open scoped Classical in
/-- o.302-303: each tree with mark `w` has redirected trees of weight bounded below, and a
redirected tree determines the original one outside the new line, up to the direction into `j`, of
probability `tau`. Stated as the resulting inequality for any weight `g` which does not decrease
under the surgery. -/
def WeightStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ : ℕ, 2 ≤ b₀ → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ,
    Large d₀ fun d n =>
      ∀ p : ℝ, p ∈ Set.Ico p₀ 1 → ∀ (st : Conf (Torus d n)) (j : Torus d n), HeldAt st j →
        ∀ (t₀ : List (Fin 2) → TreeDatum d) (w : List (Fin 2)), 1 ≤ w.length → w.length ≤ b₀ →
          ∀ g : (Addr b₀ → TreeDatum d) → ℝ, (∀ σ, 0 ≤ g σ) →
            (∀ σ σ', Marked (extT t₀ σ) st j b₀ w →
              Redirect (extT t₀ σ) st j b₀ w (extT t₀ σ') → g σ ≤ g σ') →
            (∑ σ : Addr b₀ → TreeDatum d,
                if Marked (extT t₀ σ) st j b₀ w then wtT lam p σ * g σ else 0)
              ≤ C * tauOf d * ∑ σ' : Addr b₀ → TreeDatum d,
                  if ∃ σ : Addr b₀ → TreeDatum d, Marked (extT t₀ σ) st j b₀ w ∧
                      Redirect (extT t₀ σ) st j b₀ w (extT t₀ σ')
                  then wtT lam p σ' * g σ' else 0

/-- The depth `b` uses only the data at addresses of length at most `b`. -/
def FiniteStmt : Prop :=
  ∀ (d n : ℕ) (lam p : ℝ), 0 < d → 0 < lam → p ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (st : Conf (Torus d n)) (j : Torus d n) (b : ℕ) (t₀ : List (Fin 2) → TreeDatum d)
      (F : Conf (Torus d n) → List (Torus d n) → ℝ) (x : Option ℕ),
      ∫ t in {t | endConf t st j b j = x}, F (endConf t st j b) (endPend t st j b) ∂treeLaw d lam p
        = ∑ σ : Addr b → TreeDatum d,
            if endConf (extT t₀ σ) st j b j = x then
              wtT lam p σ * F (endConf (extT t₀ σ) st j b) (endPend (extT t₀ σ) st j b)
            else 0

/-! ## Assembly -/

private lemma hitProb_nil {d n : ℕ} (lam r p : ℝ) (j : Torus d n) (st : Conf (Torus d n)) :
    hitProb lam r p j st [] = 0 := by
  have h : ∀ (κ : KEnvV (Torus d n) d) (k : ℕ), (contW κ st [] k).2 = [] := by
    intro κ k
    induction k with
    | zero => rfl
    | succ k ih => simp only [contW, ih, List.foldl_nil]
  have he : {κ : KEnvV (Torus d n) d | ∃ k, j ∈ (contW κ st [] k).2} = ∅ := by
    ext κ
    simp [h]
  unfold hitProb
  rw [he, measureReal_empty]

theorem redirectTreePiece_of_cut (mark : MarkStmt) (det : RedirectDetStmt) (weight : WeightStmt)
    (fin : FiniteStmt) : RedirectTreePiece := by
  classical
  intro mono lam hlam b₀ hb p₀ hp₀
  obtain ⟨C, hC, d₀, hW⟩ := weight lam hlam b₀ hb p₀ hp₀
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  set δ := min (sOf lam) (1 - sOf lam) with hδ
  have hδ0 : 0 < δ := lt_min hs0 (by linarith)
  refine ⟨C * Fintype.card (Addr b₀), max (max d₀ 1) ⌈1 / δ⌉₊, fun d hd => ?_⟩
  have hd1 : 0 < d := lt_of_lt_of_le one_pos
    ((le_max_right d₀ 1).trans ((le_max_left _ _).trans hd))
  obtain ⟨n₀, hn₀⟩ := hW d ((le_max_left d₀ 1).trans ((le_max_left _ _).trans hd))
  refine ⟨n₀, fun n hn z p hz hp st j hj hst => ?_⟩
  intro r h
  have hτ : 0 ≤ tauOf d := by
    unfold tauOf
    positivity
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    have hdδ : 1 / δ ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hd)
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
    have h1 : 1 / (d : ℝ) ≤ δ := by
      rw [div_le_iff₀ hd']
      rw [div_le_iff₀ hδ0] at hdδ
      linarith [mul_comm δ (d : ℝ)]
    have h2 : |z * tauOf d| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hτ]
      refine (mul_le_mul_of_nonneg_right hz hτ).trans (le_trans (le_of_eq ?_) h1)
      unfold tauOf
      field_simp
    have h3 := abs_le.1 h2
    have h4 : δ ≤ sOf lam := min_le_left _ _
    have h5 : δ ≤ 1 - sOf lam := min_le_right _ _
    change sOf lam + z * tauOf d ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have hheld : HeldAt st j := ⟨hj, hst⟩
  have hfin := fin d n lam p hd1 hlam ⟨hp'.1, hp'.2.le⟩ st j b₀
    (fun _ => (true, fun _ => ((⟨0, hd1⟩, true), true)))
  set t₀ : List (Fin 2) → TreeDatum d := fun _ => (true, fun _ => ((⟨0, hd1⟩, true), true)) with ht₀
  set F : Conf (Torus d n) → List (Torus d n) → ℝ := fun c l => hitProb lam r p j c l with hF
  change ∫ t in {t | endConf t st j b₀ j = none}, F (endConf t st j b₀) (endPend t st j b₀)
      ∂treeLaw d lam p
    ≤ C * Fintype.card (Addr b₀) * tauOf d *
      ∫ t in {t | endConf t st j b₀ j = some 0}, F (endConf t st j b₀) (endPend t st j b₀)
        ∂treeLaw d lam p
  rw [hfin F none, hfin F (some 0)]
  set g : (Addr b₀ → TreeDatum d) → ℝ := fun σ =>
    F (endConf (extT t₀ σ) st j b₀) (endPend (extT t₀ σ) st j b₀) with hg
  have hg0 : ∀ σ, 0 ≤ g σ := fun σ => measureReal_nonneg
  have hwt : ∀ σ : Addr b₀ → TreeDatum d, 0 ≤ wtT lam p σ := fun σ =>
    Finset.prod_nonneg fun _ _ => measureReal_nonneg
  have hterm : ∀ σ, 0 ≤ wtT lam p σ * g σ := fun σ => mul_nonneg (hwt σ) (hg0 σ)
  change (∑ σ, if endConf (extT t₀ σ) st j b₀ j = none then wtT lam p σ * g σ else 0)
    ≤ C * Fintype.card (Addr b₀) * tauOf d *
      ∑ σ, if endConf (extT t₀ σ) st j b₀ j = some 0 then wtT lam p σ * g σ else 0
  set R := ∑ σ, if endConf (extT t₀ σ) st j b₀ j = some 0 then wtT lam p σ * g σ else 0 with hR
  -- every tree with final bit `1` and a positive weight has a mark
  have hcover : ∀ σ, (if endConf (extT t₀ σ) st j b₀ j = none then wtT lam p σ * g σ else 0)
      ≤ ∑ w : Addr b₀, if 1 ≤ w.1.length ∧ Marked (extT t₀ σ) st j b₀ w.1
          then wtT lam p σ * g σ else 0 := by
    intro σ
    have hnn : ∀ w ∈ (Finset.univ : Finset (Addr b₀)),
        0 ≤ (if 1 ≤ w.1.length ∧ Marked (extT t₀ σ) st j b₀ w.1 then wtT lam p σ * g σ else 0) := by
      intro w _
      split
      · exact hterm σ
      · exact le_rfl
    split
    case isFalse => exact Finset.sum_nonneg hnn
    case isTrue hnone =>
      obtain ⟨_, hsleep, hmark⟩ := mark d n st j hheld b₀ (extT t₀ σ)
      cases hroot : (extT t₀ σ []).1 with
      | true =>
        have : g σ = 0 := by
          simp only [hg, hF, endPend, hsleep hroot, List.map_nil]
          exact hitProb_nil _ _ _ _ _
        rw [this, mul_zero]
        exact Finset.sum_nonneg fun w _ => by split <;> exact le_rfl
      | false =>
        obtain ⟨w, hw1, hw2, hm⟩ := hmark hroot hnone
        refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ ⟨w, hw2⟩))
        rw [ite_eq_left ⟨hw1, hm⟩]
  -- the surgery at one mark
  have hone : ∀ w : Addr b₀,
      (∑ σ, if 1 ≤ w.1.length ∧ Marked (extT t₀ σ) st j b₀ w.1 then wtT lam p σ * g σ else 0)
        ≤ C * tauOf d * R := by
    intro w
    have hR0 : 0 ≤ R := by
      refine Finset.sum_nonneg fun σ _ => ?_
      split
      · exact hterm σ
      · exact le_rfl
    by_cases hw1 : 1 ≤ w.1.length
    swap
    · simp only [hw1, false_and, ite_false, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg hC hτ) hR0
    simp only [hw1, true_and]
    have hgmono : ∀ σ σ', Marked (extT t₀ σ) st j b₀ w.1 →
        Redirect (extT t₀ σ) st j b₀ w.1 (extT t₀ σ') → g σ ≤ g σ' := by
      intro σ σ' hm hred
      obtain ⟨hnone, hconf, hsub⟩ := det d n st j hheld b₀ _ _ _ hw1 w.2 hm hred
      have hstable := (mark d n st j hheld b₀ (extT t₀ σ)).1
      set c := endConf (extT t₀ σ) st j b₀ with hc
      set c' := Function.update c j (some 0) with hc'
      have hc's : ∀ x, c' x = some 0 ∨ c' x = none := by
        intro x
        by_cases hx : x = j
        · subst hx
          simp [hc']
        · rw [hc', Function.update_of_ne hx]
          exact hstable x
      have hcc : Function.update c' j none = c := by
        rw [hc', Function.update_idem, ← hnone, Function.update_eq_self]
      have hupd : Function.update c' j (some 0) = c' := by
        rw [hc', Function.update_idem]
      obtain ⟨hle, heq⟩ := mono d n lam r p hd1 hlam hr hp' c' j _ _ hc's hsub
      change hitProb lam r p j c (endPend (extT t₀ σ) st j b₀)
        ≤ hitProb lam r p j (endConf (extT t₀ σ') st j b₀) (endPend (extT t₀ σ') st j b₀)
      rw [hconf]
      refine le_trans (le_of_eq ?_) hle
      have h2 := (mono d n lam r p hd1 hlam hr hp' c' j (endPend (extT t₀ σ) st j b₀) _ hc's
        (List.Subperm.refl _)).2
      rw [hcc, hupd] at h2
      exact h2
    refine le_trans (hn₀ n hn p hp st j hheld t₀ w.1 hw1 w.2 g hg0 hgmono) ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ' _ => ?_) (mul_nonneg hC hτ)
    split
    case isTrue hex =>
      obtain ⟨σ, hm, hred⟩ := hex
      have hconf := (det d n st j hheld b₀ _ _ _ hw1 w.2 hm hred).2.1
      rw [ite_eq_left (by rw [hconf, Function.update_self])]
    case isFalse =>
      split
      · exact hterm σ'
      · exact le_rfl
  refine le_trans (Finset.sum_le_sum fun σ _ => hcover σ) ?_
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun w _ => hone w) (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.redirectTreePiece_of_cut
