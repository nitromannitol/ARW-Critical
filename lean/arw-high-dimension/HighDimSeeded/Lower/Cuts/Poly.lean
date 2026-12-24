/-
Cut of the row `PolyStmt` (o.390-393).
  (`HeldReadStmt`, in `Pieces3`, is the premise of `CoefStmt`.)
  `CoefStmt`       `K1` and `K2` are direction averages of explicit polynomials of the tree run
  `HistStmt`       `Phi` is the average over histories of directions of `phiW`
  `TransportStmt`  `phiW` commutes with maps which respect the steps and are injective on the
                   sites within reach
  `CountStmt`      a coherent family of polynomials averaged over all words is a polynomial in
                   `1 / (2 d)`
  `BaseStmt`       the assembly for one placed finite set
`polyStmt_of_cut` proves `PolyStmt` from `BaseStmt` and `SymInvStmt`; `polyStmt_of_pieces` has all
the pieces as hypotheses.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.TreeStep

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

section Run
variable {V : Type} [DecidableEq V] {m b : ℕ}

/-! ### The coefficients of one release, as polynomials in `(r, p)` -/

/-- The weight of the data of the addresses. -/
noncomputable def nodeWt (lam : ℝ) (D : Node b → NodeDatum) : MvPolynomial (Fin 3) ℝ :=
  ∏ w, (bitWeight (MvPolynomial.C (sOf lam)) (D w).1 *
    ∏ i, bitWeight (MvPolynomial.X 1) ((D w).2 i))

/-- The sites whose initial bits can matter. -/
noncomputable def siteSet (π : List (Fin 2) → V) (b : ℕ) (H C C' : Finset V) : Finset V :=
  (Finset.univ.image fun w : Node b => π w.1) ∪ H ∪ C ∪ C'

/-- The bits integrated against `∏_{C'} (bit - r)`, divided by `(r (1 - r)) ^ #C'`: the divided
difference at the sites of `C'`. -/
noncomputable def nodePoly (lam : ℝ) (b₀ : ℕ) (π : List (Fin 2) → V) (H C C' E : Finset V)
    (G : (Fin (b₀ + 1) → Conf V × List V) → MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ A ∈ (siteSet π (b₀ + 1) H C C').powerset,
    (∏ x ∈ siteSet π (b₀ + 1) H C C' \ C', bitWeight (MvPolynomial.X 0) (decide (x ∈ A))) *
    (∏ x ∈ C', if x ∈ A then 1 else -1) *
    ∑ D : Node (b₀ + 1) → NodeDatum,
      nodeWt lam D * G (runSeen π H (extD D) (hitV E fun x => decide (x ∈ A)) b₀)

open scoped Classical in
/-- `G1` as a polynomial in `r`. -/
noncomputable def gG1 (b₀ : ℕ) (F C E : Finset V) (j : V)
    (R : Fin (b₀ + 1) → Conf V × List V) : MvPolynomial (Fin 3) ℝ :=
  if j ∈ E then
    (∏ i ∈ F, if i ∈ E ∨ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧ i ∈ (R k).2 then 1 else 0) *
      ∏ x ∈ C, ((if occW (R (Fin.last b₀)).1 x then 1 else 0) - MvPolynomial.X 0)
  else 0

open scoped Classical in
/-- `G2`. -/
noncomputable def gG2 (b₀ : ℕ) (F E : Finset V) (j : V)
    (R : Fin (b₀ + 1) → Conf V × List V) : MvPolynomial (Fin 3) ℝ :=
  if j ∈ E then
    (∏ i ∈ F, if i ∈ E ∨ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧ i ∈ (R k).2 then 1 else 0)
      - ∏ i ∈ F, if i ∈ E then 1 else 0
  else 0

/-- Terms `(S, F, C)` on an arbitrary vertex set. -/
abbrev TermV (V : Type) := Finset V × Finset V × Finset V

/-- `K1` as a polynomial. -/
noncomputable def nodeK1 (lam : ℝ) (b₀ : ℕ) (π : List (Fin 2) → V) (t : TermV V) (j : V)
    (t' : TermV V) : MvPolynomial (Fin 3) ℝ :=
  if t'.1 = insert j t.1 ∧ t'.2.1 ⊆ t'.1 ∧ Disjoint t'.2.2 t'.1 then
    ∑ E ∈ t'.2.1.powerset, MvPolynomial.C ((-1 : ℝ) ^ (t'.2.1.card - E.card)) *
      nodePoly lam b₀ π t.1 t.2.2 t'.2.2 E (gG1 b₀ t.2.1 t.2.2 E j)
  else 0

/-- `K2` as a polynomial. -/
noncomputable def nodeK2 (lam : ℝ) (b₀ : ℕ) (π : List (Fin 2) → V) (t : TermV V) (j : V)
    (t' : TermV V) : MvPolynomial (Fin 3) ℝ :=
  if t'.1 = t.1 ∧ t'.2.1 ⊆ t'.1 ∧ Disjoint t'.2.2 t'.1 then
    ∑ E ∈ t'.2.1.powerset, MvPolynomial.C ((-1 : ℝ) ^ (t'.2.1.card - E.card)) *
      nodePoly lam b₀ π (t.1.erase j) ∅ t'.2.2 E (gG2 b₀ t.2.1 E j)
  else 0

/-! ### The free releases and the recursion -/

/-- `pathC` on an arbitrary vertex set. -/
noncomputable def pathV (S E : Finset V) (x : Finset V × Finset V × V) : ℝ :=
  (∑ j ∈ (S \ E).attach,
      ((if x = (S, E, j.val) then (1 : ℝ) else 0) + pathV (S.erase j.val) E x)) / (S \ E).card
  termination_by S.card
  decreasing_by exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mp j.2).1

/-- `convC` on an arbitrary vertex set. -/
noncomputable def convV (F : Finset V) (x : Finset V × Finset V × V) : ℝ :=
  -∑ E ∈ (F.ssubsets.filter fun E => E.Nonempty).attach,
      (-1 : ℝ) ^ (F.card - E.val.card) * (convV E.val x - pathV F E.val x)
  termination_by F.card
  decreasing_by
    exact Finset.card_lt_card (Finset.mem_ssubsets.mp (Finset.mem_filter.mp E.2).1)

/-- `freeC` on an arbitrary vertex set. -/
noncomputable def freeV (S F : Finset V) (x : Finset V × Finset V × V) : ℝ :=
  convV F x - pathV S F x

/-- `Next` as a polynomial, for one choice of directions. -/
noncomputable def nextW (lam : ℝ) (nxt : V → Fin m × Bool → V) (b₀ : ℕ) (σ : Steps m (b₀ + 1))
    (t t' : TermV V) : MvPolynomial (Fin 3) ℝ :=
  if t.2.2.Nonempty then
    MvPolynomial.C ((t.2.2.card : ℝ)⁻¹) *
      ∑ j ∈ t.2.2, nodeK1 lam b₀ (addrSite nxt σ j) t j t'
  else ∑ x ∈ (t.1 ∪ t.2.1).powerset ×ˢ (t.1 ∪ t.2.1).powerset ×ˢ (t.1 ∪ t.2.1),
    MvPolynomial.C (freeV t.1 t.2.1 x) *
      nodeK2 lam b₀ (addrSite nxt σ x.2.2) (x.1, x.2.1, ∅) x.2.2 t'

/-- The terms which one release from `t` can produce. -/
noncomputable def candV (nxt : V → Fin m × Bool → V) (b₀ : ℕ) (σ : Steps m (b₀ + 1)) (t : TermV V) :
    Finset (TermV V) :=
  let Z := t.1 ∪ t.2.1 ∪ t.2.2
  let W := Z ∪ Z.biUnion fun j => Finset.univ.image fun w : Node (b₀ + 1) => addrSite nxt σ j w.1
  W.powerset ×ˢ W.powerset ×ˢ W.powerset

/-- `Phi` for one history of directions, from the root `v`. -/
noncomputable def phiW (lam : ℝ) (nxt : V → Fin m × Bool → V) (b₀ : ℕ) (v : V) :
    (k : ℕ) → (Fin k → Steps m (b₀ + 1)) → (TermV V →₀ MvPolynomial (Fin 3) ℝ)
  | 0, _ => Finsupp.single (∅, ∅, {v}) 1
  | k + 1, σ => (phiW lam nxt b₀ v k (Fin.init σ)).sum fun t c =>
      ∑ t' ∈ candV nxt b₀ (σ (Fin.last k)) t,
        Finsupp.single t' (c * nextW lam nxt b₀ (σ (Fin.last k)) t t')

/-- The sites within `R` steps of `v`. -/
def reachV (nxt : V → Fin m × Bool → V) (v : V) (R : ℕ) : Set V :=
  {x | ∃ l : List (Fin m × Bool), l.length ≤ R ∧ l.foldl nxt v = x}

/-- The image of a term. -/
def mapT {W : Type} [DecidableEq W] (φ : V → W) (t : TermV V) : TermV W :=
  (t.1.image φ, t.2.1.image φ, t.2.2.image φ)

end Run

/-- A set in the first `m` coordinates, placed in the torus at the origin. -/
def place0 {m : ℕ} (d n : ℕ) (B : Finset (Fin m → ℤ)) : Finset (Torus d n) :=
  B.image fun y i => if h : i.val < m then (y ⟨i.val, h⟩ : ZMod (2 * n + 2)) else 0

/-- The words with their axes renamed and some signs reversed. -/
def relab {I : Type} {m' d : ℕ} (ι : Fin m' ↪ Fin d) (flip : Fin m' → Bool)
    (w : I → Fin m' × Bool) : I → Fin d × Bool :=
  fun i => (ι (w i).1, xor (flip (w i).1) (w i).2)

/-! ## Pieces -/

/-- The coefficients of one release are direction averages of the node polynomials. -/
def CoefStmt : Prop :=
  ∀ (b₀ d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    (∀ (t : Term d n) (j : Torus d n) (t' : Term d n), j ∉ t.1 →
      K1 lam r p b₀ t j t' = stepAvg fun σ : Steps d (b₀ + 1) =>
        ev (nodeK1 lam b₀ (addrSite tstep σ j) t j t') r p 0) ∧
    ∀ (t : Term d n) (j : Torus d n) (t' : Term d n),
      K2 lam r p b₀ t j t' = stepAvg fun σ : Steps d (b₀ + 1) =>
        ev (nodeK2 lam b₀ (addrSite tstep σ j) t j t') r p 0

def CoefPiece : Prop := HeldReadStmt → CoefStmt

/-- `Phi` is the average of `phiW` over independent choices of directions. -/
def HistStmt : Prop :=
  ∀ (b₀ d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (v : Torus d n) (k : ℕ) (t : Term d n),
      Phi lam r p b₀ v k t
        = (∑ σ : Fin k → Steps d (b₀ + 1), ev (phiW lam tstep b₀ v k σ t) r p 0)
            / Fintype.card (Fin k → Steps d (b₀ + 1))

def HistPiece : Prop := CoefStmt → HistStmt

/-- The recursion only sees which addresses and marked sites coincide. -/
def TransportStmt : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (m m' : ℕ) (nxt : V → Fin m × Bool → V)
    (nxt' : W → Fin m' × Bool → W) (g : Fin m × Bool → Fin m' × Bool) (φ : V → W) (lam : ℝ)
    (b₀ k : ℕ) (v : V), Set.InjOn φ (reachV nxt v (k * (b₀ + 1))) →
    (∀ x e, φ (nxt x e) = nxt' (φ x) (g e)) →
    ∀ σ : Fin k → Steps m (b₀ + 1),
      phiW lam nxt' b₀ (φ v) k (fun i w => g (σ i w))
        = Finsupp.mapDomain (mapT φ) (phiW lam nxt b₀ v k σ)

/-- Words are grouped by their form up to renaming the unmarked axes: a form with `M` of them
occurs `∏ 2 (d - m - i)`, `i < M`, times. -/
def CountStmt : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (m : ℕ)
    (f : (d : ℕ) → (I → Fin d × Bool) → MvPolynomial (Fin 3) ℝ),
    (∀ (d : ℕ) (ι : Fin (m + Fintype.card I) ↪ Fin d) (flip : Fin (m + Fintype.card I) → Bool),
      (∀ a : Fin (m + Fintype.card I), a.val < m → (ι a).val = a.val ∧ flip a = false) →
      ∀ w, f d (relab ι flip w) = f (m + Fintype.card I) w) →
    ∃ P : MvPolynomial (Fin 3) ℝ, ∀ d : ℕ, m + Fintype.card I ≤ d → 0 < d → ∀ r p : ℝ,
      (∑ w, ev (f d w) r p 0) / (2 * d : ℝ) ^ Fintype.card I = ev P r p (tauOf d)

/-- o.390-393 for one finite set placed at the origin. -/
def BaseStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∀ (m : ℕ) (B : Finset (Fin m → ℤ)), B.Nonempty →
    ∃ c : MvPolynomial (Fin 3) ℝ, ∀ p₀ : ℝ, 0 < p₀ → ∃ d₀ : ℕ, Large d₀ fun d n =>
      ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 →
        cT lam (sOf lam + z * tauOf d) p q (place0 d n B)
          = ev c (sOf lam + z * tauOf d) p (tauOf d)

def BasePiece : Prop := HistStmt → TransportStmt → CountStmt → BaseStmt

/-! ## Assembly -/

/-- No term has an empty set `F` after a release, and none before has `C` empty. -/
private lemma cT_empty (d n q : ℕ) (lam r p : ℝ) : cT lam r p q (∅ : Finset (Torus d n)) = 0 := by
  have hc : ∀ (G : Finset (Torus d n) → KEnvV (Torus d n) d → ℝ), (∀ κ, G ∅ κ = 0) →
      coefM lam r p G ∅ ∅ = 0 := by
    intro G hG
    simp [coefM, hG]
  have hnext : ∀ (b₀ : ℕ) (t t' : Term d n), t'.2.1 = ∅ → t'.2.2 = ∅ →
      Next lam r p b₀ t t' = 0 := by
    intro b₀ t t' hF hC
    have h1 : ∀ j, K1 lam r p b₀ t j t' = 0 := by
      intro j
      unfold K1
      split
      · rw [hF, hC]; exact hc _ fun κ => by simp [G1]
      · rfl
    have h2 : ∀ (s : Term d n) j, K2 lam r p b₀ s j t' = 0 := by
      intro s j
      unfold K2
      split
      · rw [hF, hC]; exact hc _ fun κ => by simp [G2]
      · rfl
    unfold Next
    split
    · simp [h1]
    · simp [h2]
  unfold cT
  refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun k _ => ?_
  unfold aC
  refine Finset.sum_eq_zero fun t _ => ?_
  split
  · rename_i h
    cases k with
    | zero =>
      have : t ≠ (∅, ∅, {v}) := by
        intro ht
        rw [ht] at h
        exact Finset.singleton_ne_empty v h.1
      simp [Phi, this]
    | succ k =>
      simp [Phi, hnext _ _ t h.2 h.1]
  · rfl

theorem polyStmt_of_cut (inv : SymInvStmt) (base : BaseStmt) : PolyStmt := by
  intro lam hlam q hq
  refine ⟨fun d n r p _ _ _ => cT_empty d n q lam r p, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := base lam hlam q hq 0 {fun i => i.elim0} (Finset.singleton_nonempty _)
    refine ⟨c, fun p₀ hp₀ => ?_⟩
    obtain ⟨d₀, h₀⟩ := hc p₀ hp₀
    obtain ⟨d₁, h₁⟩ := shift_mem hlam
    refine ⟨max d₀ d₁, fun d hd => ?_⟩
    obtain ⟨n₀, hn⟩ := h₀ d (le_trans (le_max_left _ _) hd)
    obtain ⟨hd0, hr⟩ := h₁ d (le_trans (le_max_right _ _) hd)
    refine ⟨n₀, fun n hnn z p hz hp v => ?_⟩
    have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
    have himg : ({v} : Finset (Torus d n))
        = (place0 d n ({fun i => i.elim0} : Finset (Fin 0 → ℤ))).image
            (autT 1 (fun _ => true) v) := by
      have : autT (d := d) (n := n) 1 (fun _ => true) v (fun _ => 0) = v := by
        funext i; simp [autT]
      simp [place0, this]
    rw [himg, inv d n q lam _ p hd0 hlam (hr z hz) hp']
    exact hn n hnn z p hz hp
  · intro P
    have hne : P.pts.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le two_pos P.two)
    obtain ⟨c, hc⟩ := base lam hlam q hq P.m P.pts hne
    refine ⟨c, fun p₀ hp₀ => ?_⟩
    obtain ⟨d₀, h₀⟩ := hc p₀ hp₀
    obtain ⟨d₁, h₁⟩ := shift_mem hlam
    refine ⟨max d₀ d₁, fun d hd => ?_⟩
    obtain ⟨n₀, hn⟩ := h₀ d (le_trans (le_max_left _ _) hd)
    obtain ⟨hd0, hr⟩ := h₁ d (le_trans (le_max_right _ _) hd)
    refine ⟨n₀, fun n hnn z p hz hp e => ?_⟩
    have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
    have hmd : P.m ≤ d := by simpa using Fintype.card_le_of_embedding e.1
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hmd) e.1
      (Fin.castLE_injective hmd) e.1.injective
    have himg : P.img e = (place0 d n P.pts).image
        (autT τ.symm (fun i => decide (∀ k, e.1 k = i → e.2.1 k = true)) e.2.2) := by
      unfold Pattern.img place0
      rw [Finset.image_image]
      refine Finset.image_congr fun y _ => ?_
      funext i
      simp only [Function.comp_apply, autT]
      by_cases hi : ∃ k, e.1 k = i
      · obtain ⟨k, hk⟩ := hi
        have hs : τ.symm i = Fin.castLE hmd k := by
          rw [Equiv.symm_apply_eq, hτ, hk]
        have huniq : ∀ k', e.1 k' = i ↔ k' = k := fun k' =>
          ⟨fun h => e.1.injective (h.trans hk.symm), fun h => h ▸ hk⟩
        rw [hs]
        simp only [huniq, forall_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Fin.val_castLE, k.isLt, dite_eq_left, Fin.eta, decide_eq_true_eq]
        split <;> simp
      · have hs : ¬ (τ.symm i).val < P.m := by
          intro h
          refine hi ⟨⟨_, h⟩, ?_⟩
          rw [← hτ]
          have : Fin.castLE hmd ⟨(τ.symm i).val, h⟩ = τ.symm i := Fin.ext rfl
          rw [this, Equiv.apply_symm_apply]
        have h0 : ∀ k, ¬ e.1 k = i := fun k h => hi ⟨k, h⟩
        simp only [h0, ite_false, Finset.sum_const_zero, add_zero, dite_eq_right hs, neg_zero,
            ite_self]
    rw [himg, inv d n q lam _ p hd0 hlam (hr z hz) hp']
    exact hn n hnn z p hz hp

theorem polyStmt_of_pieces (held : HeldReadStmt) (coef : CoefPiece) (hist : HistPiece)
    (tr : TransportStmt) (cnt : CountStmt) (base : BasePiece) (inv : SymInvStmt) : PolyStmt :=
  polyStmt_of_cut inv (base (hist (coef held)) tr cnt)

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.polyStmt_of_cut
#print axioms ArwHighDim.Seeded.Lower.LowerCut.polyStmt_of_pieces
