/-
Cuts of the rows `AdjStmt` and `PathStmt` (o.345-367, o.394-406). Both are about two release steps,
and both start from the same identity: the coefficient of `Q({v, w})` is a sum over the sets of
centred bits left by the first release.
  `AdjAlgStmt`        that identity
  `AdjFirstStmt`      first release, `w` adjacent: `su p^2 tau^2`, the rest `O(tau^3)`
  `AdjSecondStmt`     second release, `w` adjacent: the terminal coefficient
  `SecondBoundStmt`   second release, any `w`: `O(tau)`
  `PathDetStmt`       a bit at `w` which matters at `v` needs a path to `w` and other
                      edges back
  `PathProbStmt`      the probability of these
  `PathTransferStmt`  from the interpolation coefficients to that probability
`AdjFirstPiece`, `AdjSecondPiece`, `SecondBoundPiece` give the three middle statements their
hypotheses (`Pieces3`). `adjStmt_of_cut` and `pathStmt_of_cut` prove the two rows.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Pieces3

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

section
variable {d n : ℕ}

/-- The coefficient of `Π_{x ∈ Cs} (η_x - r)` after the release of the root `v`. -/
noncomputable def adj1 (lam r p : ℝ) (b₀ : ℕ) (v : Torus d n) (Cs : Finset (Torus d n)) : ℝ :=
  coefM lam r p (G1 r b₀ ∅ ∅ {v} v) {v} Cs

/-- The coefficient of `I_v I_w` without centred bits after the release of `w` from the term with
centred bits `Cs`. -/
noncomputable def adj2 (lam r p : ℝ) (b₀ : ℕ) (v w : Torus d n) (Cs : Finset (Torus d n)) : ℝ :=
  coefM lam r p (G1 r b₀ {v} {v} Cs w) {v, w} ∅

/-- The site of the proposal at the address `x` of the tree rooted at `v`. -/
def propSite (t : List (Fin 2) → TreeDatum d) (v : Torus d n) (x : List (Fin 2)) : Torus d n :=
  (x.foldl (fun (q : Torus d n × List (Fin 2)) i => (tstep q.1 ((t q.2).2 i).1, q.2 ++ [i]))
    (v, [])).1

/-- A proposal path from `v` to `w`, and distinct proposal edges off that path whose steps add up
to `v - w` (o.400-402). -/
def TwoPaths (t : List (Fin 2) → TreeDatum d) (v w : Torus d n) (b : ℕ) : Prop :=
  ∃ x : List (Fin 2), x.length ≤ b ∧ propSite t v x = w ∧
    ∃ es : List (List (Fin 2) × Fin 2), es.Nodup ∧
      (∀ e ∈ es, e.1.length < b ∧ ¬(e.1 ++ [e.2]) <+: x) ∧
      es.foldl (fun y e => tstep y ((t e.1).2 e.2).1) w = v

/-- The bit at `w` changes the bit at `v` at the depth `b` of the release of `v`. -/
def Matters (t : List (Fin 2) → TreeDatum d) (v w : Torus d n) (a : Torus d n → Bool) (b : ℕ) :
    Prop :=
  (treeLevels t (hitState {v} a) v b).1 v ≠
    (treeLevels t (hitState {v} (Function.update a w (!a w))) v b).1 v

end

/-! ## Pieces -/

/-- Two release steps from `v` reach `Q({v, w})` only through `(R1)` at `v` and then `(R1)` at `w`
(o.394). -/
def AdjAlgStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ) (b₀ : ℕ) (v w : Torus d n), w ≠ v →
    aC lam r p b₀ v 2 {v, w}
      = ∑ Cs ∈ Finset.univ.filter (fun Cs : Finset (Torus d n) => w ∈ Cs ∧ v ∉ Cs),
          adj1 lam r p b₀ v Cs * adj2 lam r p b₀ v w Cs / (Cs.card : ℝ)

/-- o.350-354, o.363-364. -/
def AdjFirstStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ : ℕ, 8 ≤ b₀ → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (v : Torus d n) (e : Fin d × Bool),
      let r := sOf lam + z * tauOf d
      let w := tstep v e
      |adj1 lam r p b₀ v {w} - sOf lam * uOf lam * p ^ 2 * tauOf d ^ 2| ≤ C * tauOf d ^ 3 ∧
      (∑ Cs ∈ Finset.univ.filter
          (fun Cs : Finset (Torus d n) => w ∈ Cs ∧ v ∉ Cs ∧ Cs ≠ {w}),
        |adj1 lam r p b₀ v Cs|) ≤ C * tauOf d ^ 3

def AdjFirstPiece : Prop := HeldReadStmt → TreeReadStmt → AdjFirstStmt

/-- o.355-358, o.366, o.396-398. -/
def AdjSecondStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ : ℕ, 8 ≤ b₀ → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (v : Torus d n) (e : Fin d × Bool),
      let r := sOf lam + z * tauOf d
      let w := tstep v e
      |adj2 lam r p b₀ v w {w}
          - tauOf d * (-z + sOf lam * uOf lam * p + sOf lam * uOf lam * p ^ 2)|
        ≤ C * tauOf d ^ 2

def AdjSecondPiece : Prop := HeldReadStmt → AdjSecondStmt

/-- A centred bit which is left, or a later delivery to `v`, costs `tau`. -/
def SecondBoundStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ b₀ : ℕ, 8 ≤ b₀ → ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ (v w : Torus d n) (Cs : Finset (Torus d n)),
      w ≠ v → w ∈ Cs → v ∉ Cs →
        |adj2 lam (sOf lam + z * tauOf d) p b₀ v w Cs| ≤ C * tauOf d

def SecondBoundPiece : Prop := HeldReadStmt → SecondBoundStmt

/-- o.400-401. -/
def PathDetStmt : Prop :=
  ∀ (d n : ℕ) (t : List (Fin 2) → TreeDatum d) (v w : Torus d n) (a : Torus d n → Bool) (b : ℕ),
    w ≠ v → Matters t v w a b → TwoPaths t v w b

/-- o.402-403: independent displacements. -/
def PathProbStmt : Prop :=
  ∀ b₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (d n : ℕ) (lam p : ℝ), 0 < d → 0 < lam → p ∈ Set.Icc (0 : ℝ) 1 →
    ∀ v w : Torus d n, w ≠ v →
      (treeLaw d lam p).real {t | TwoPaths t v w b₀}
        ≤ K * ∑ ℓ ∈ Finset.Icc 1 (2 ^ (b₀ + 1)), ∑ m ∈ Finset.Icc 1 (2 ^ (b₀ + 1)),
            (walkT d n ^ ℓ) v w * (walkT d n ^ m) w v

/-- o.402: bounded multilinear interpolation. -/
def PathTransferStmt : Prop :=
  TreeReadStmt → ∀ b₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam →
    r ∈ Set.Ioo (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 → ∀ v w : Torus d n, w ≠ v →
      (∑ Cs ∈ Finset.univ.filter (fun Cs : Finset (Torus d n) => w ∈ Cs ∧ v ∉ Cs),
          |adj1 lam r p b₀ v Cs|)
        ≤ K * (treeLaw d lam p).real {t | ∃ a, Matters t v w a b₀}

/-! ## Assembly -/

private lemma tau_pos {d : ℕ} (hd : 0 < d) : 0 < tauOf d := by
  unfold tauOf
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

private lemma tau_le_one {d : ℕ} (hd : 0 < d) : tauOf d ≤ 1 := by
  unfold tauOf
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_one (by positivity)]
  linarith

private lemma tstep_ne {d n : ℕ} (hn : 1 ≤ n) (v : Torus d n) (e : Fin d × Bool) :
    tstep v e ≠ v := by
  intro h
  have h1 := congrFun h e.1
  unfold tstep at h1
  rw [Function.update_self] at h1
  have h2 : ((if e.2 then 1 else -1 : ZMod (2 * n + 2))) = 0 := by
    simpa using h1
  have : Fact (1 < 2 * n + 2) := ⟨by omega⟩
  have h3 : (1 : ZMod (2 * n + 2)) ≠ 0 := one_ne_zero
  split_ifs at h2
  · exact h3 h2
  · exact h3 (neg_eq_zero.1 h2)

private lemma su_bounds {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ sOf lam * uOf lam ∧ sOf lam * uOf lam ≤ 1 := by
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  unfold uOf
  exact ⟨mul_nonneg hs0.le (by linarith),
    le_of_le_of_eq (mul_le_mul hs1.le (by linarith) (by linarith) zero_le_one) (one_mul 1)⟩

theorem adjStmt_of_cut (held : HeldReadStmt) (read : TreeReadStmt) (alg : AdjAlgStmt)
    (firstP : AdjFirstPiece) (secondP : AdjSecondPiece) (boundP : SecondBoundPiece) : AdjStmt := by
  have first := firstP held read
  have second := secondP held
  have bound := boundP held
  intro lam hlam b₀ hb p₀ hp₀
  obtain ⟨C₁, d₁, h₁⟩ := first lam hlam b₀ hb p₀ hp₀
  obtain ⟨C₂, d₂, h₂⟩ := second lam hlam b₀ hb p₀ hp₀
  obtain ⟨C₃, d₃, h₃⟩ := bound lam hlam b₀ hb p₀ hp₀
  set K₁ := max C₁ 0 with hK₁
  set K₂ := max C₂ 0 with hK₂
  set K₃ := max C₃ 0 with hK₃
  have k₁ : 0 ≤ K₁ := le_max_right _ _
  have k₂ : 0 ≤ K₂ := le_max_right _ _
  have k₃ : 0 ≤ K₃ := le_max_right _ _
  refine ⟨K₂ + K₁ * 4 + K₁ * K₂ + K₃ * K₁, max (max (max d₁ d₂) d₃) 1, fun d hd => ?_⟩
  have hd1 : 0 < d := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hd)
  have hdd : max (max d₁ d₂) d₃ ≤ d := (le_max_left _ _).trans hd
  obtain ⟨n₁, H₁⟩ := h₁ d ((le_max_left _ _).trans ((le_max_left _ _).trans hdd))
  obtain ⟨n₂, H₂⟩ := h₂ d ((le_max_right _ _).trans ((le_max_left _ _).trans hdd))
  obtain ⟨n₃, H₃⟩ := h₃ d ((le_max_right _ _).trans hdd)
  refine ⟨max (max (max n₁ n₂) n₃) 1, fun n hn z p hz hp v e => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnn : max (max n₁ n₂) n₃ ≤ n := (le_max_left _ _).trans hn
  have A := H₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hnn)) z p hz hp v e
  have B := H₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hnn)) z p hz hp v e
  have Cc := H₃ n ((le_max_right _ _).trans hnn) z p hz hp
  dsimp only at A B
  set τ := tauOf d with hτ
  set r := sOf lam + z * τ with hr
  set w := tstep v e with hw
  have hτ0 : 0 < τ := tau_pos hd1
  have hτ1 : τ ≤ 1 := tau_le_one hd1
  have hwv : w ≠ v := tstep_ne hn1 v e
  rw [alg d n lam r p b₀ v w hwv]
  set S := Finset.univ.filter (fun Cs : Finset (Torus d n) => w ∈ Cs ∧ v ∉ Cs) with hS
  set f := fun Cs : Finset (Torus d n) =>
    adj1 lam r p b₀ v Cs * adj2 lam r p b₀ v w Cs / (Cs.card : ℝ) with hf
  have hmem : ({w} : Finset (Torus d n)) ∈ S := by
    simp [hS, hwv.symm]
  rw [← Finset.sum_erase_add S f hmem]
  -- the other sets
  have hrest : |∑ Cs ∈ S.erase {w}, f Cs| ≤ K₃ * K₁ * τ ^ 4 := by
    have h1 : ∀ Cs ∈ S.erase {w}, |f Cs| ≤ K₃ * τ * |adj1 lam r p b₀ v Cs| := by
      intro Cs hCs
      obtain ⟨_, hCs⟩ := Finset.mem_erase.1 hCs
      obtain ⟨hwC, hvC⟩ := (Finset.mem_filter.1 hCs).2
      have h2 : |adj2 lam r p b₀ v w Cs| ≤ K₃ * τ :=
        (Cc v w Cs hwv hwC hvC).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ0.le)
      have h3 : (1 : ℝ) ≤ Cs.card := by
        exact_mod_cast Finset.card_pos.2 ⟨w, hwC⟩
      simp only [hf]
      rw [abs_div, abs_mul, Nat.abs_cast]
      refine (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h3).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [← Finset.mul_sum]
    have h4 : S.erase {w} = Finset.univ.filter
        (fun Cs : Finset (Torus d n) => w ∈ Cs ∧ v ∉ Cs ∧ Cs ≠ {w}) := by
      ext Cs
      simp only [hS, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have h5 : (∑ Cs ∈ S.erase {w}, |adj1 lam r p b₀ v Cs|) ≤ K₁ * τ ^ 3 := by
      rw [h4]
      exact A.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    refine (mul_le_mul_of_nonneg_left h5 (mul_nonneg k₃ hτ0.le)).trans (le_of_eq ?_)
    ring
  -- the set `{w}`
  have hmain : |f {w} - bCoef lam p z * τ ^ 3| ≤ (K₂ + K₁ * 4 + K₁ * K₂) * τ ^ 4 := by
    have hfw : f {w} = adj1 lam r p b₀ v {w} * adj2 lam r p b₀ v w {w} := by
      simp [hf]
    set c := -z + sOf lam * uOf lam * p + sOf lam * uOf lam * p ^ 2 with hc
    set a := sOf lam * uOf lam * p ^ 2 * τ ^ 2 with ha
    have hb : bCoef lam p z * τ ^ 3 = a * (τ * c) := by
      unfold bCoef
      rw [ha, hc]
      ring
    obtain ⟨hsu0, hsu1⟩ := su_bounds hlam
    have hp0 : 0 ≤ p := hp₀.le.trans hp.1
    have hp1 : p ≤ 1 := hp.2.le
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0 hp1
    have hsup : sOf lam * uOf lam * p ≤ 1 :=
      le_of_le_of_eq (mul_le_mul hsu1 hp1 hp0 zero_le_one) (one_mul 1)
    have hsup2 : sOf lam * uOf lam * p ^ 2 ≤ 1 :=
      le_of_le_of_eq (mul_le_mul hsu1 hp2 (by positivity) zero_le_one) (one_mul 1)
    have hsup0 : 0 ≤ sOf lam * uOf lam * p := mul_nonneg hsu0 hp0
    have hsup20 : 0 ≤ sOf lam * uOf lam * p ^ 2 := mul_nonneg hsu0 (by positivity)
    have hc4 : |c| ≤ 4 := by
      have hz' := abs_le.1 hz
      rw [abs_le, hc]
      exact ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
    have ha1 : |a| ≤ τ ^ 2 := by
      rw [ha, abs_of_nonneg (mul_nonneg hsup20 (by positivity))]
      exact mul_le_of_le_one_left (by positivity) hsup2
    have hA : |adj1 lam r p b₀ v {w} - a| ≤ K₁ * τ ^ 3 :=
      A.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hB : |adj2 lam r p b₀ v w {w} - τ * c| ≤ K₂ * τ ^ 2 :=
      B.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    set x := adj1 lam r p b₀ v {w}
    set y := adj2 lam r p b₀ v w {w}
    have hsplit : x * y - a * (τ * c)
        = a * (y - τ * c) + (x - a) * (τ * c) + (x - a) * (y - τ * c) := by ring
    have t1 : |a * (y - τ * c)| ≤ K₂ * τ ^ 4 := by
      rw [abs_mul]
      refine (mul_le_mul ha1 hB (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    have t2 : |(x - a) * (τ * c)| ≤ K₁ * 4 * τ ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hτ0]
      refine (mul_le_mul hA (mul_le_mul_of_nonneg_left hc4 hτ0.le)
        (mul_nonneg hτ0.le (abs_nonneg _)) (by positivity)).trans (le_of_eq ?_)
      ring
    have t3 : |(x - a) * (y - τ * c)| ≤ K₁ * K₂ * τ ^ 4 := by
      rw [abs_mul]
      refine (mul_le_mul hA hB (abs_nonneg _) (by positivity)).trans ?_
      have h6 : τ ^ 5 ≤ τ ^ 4 := pow_le_pow_of_le_one hτ0.le hτ1 (by norm_num)
      calc K₁ * τ ^ 3 * (K₂ * τ ^ 2) = K₁ * K₂ * τ ^ 5 := by ring
        _ ≤ K₁ * K₂ * τ ^ 4 := mul_le_mul_of_nonneg_left h6 (mul_nonneg k₁ k₂)
    rw [hfw, hb, hsplit]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  have hfin : (∑ Cs ∈ S.erase {w}, f Cs) + f {w} - bCoef lam p z * τ ^ 3
      = (∑ Cs ∈ S.erase {w}, f Cs) + (f {w} - bCoef lam p z * τ ^ 3) := by ring
  rw [hfin]
  refine (abs_add_le _ _).trans ((add_le_add hrest hmain).trans (le_of_eq ?_))
  ring

theorem pathStmt_of_cut (held : HeldReadStmt) (read : TreeReadStmt) (alg : AdjAlgStmt)
    (boundP : SecondBoundPiece) (det : PathDetStmt) (prob : PathProbStmt)
    (trans : PathTransferStmt) : PathStmt := by
  have bound := boundP held
  intro lam hlam b₀ hb
  obtain ⟨K₁, k₁, h₁⟩ := trans read b₀
  obtain ⟨K₂, k₂, h₂⟩ := prob b₀
  refine ⟨2 ^ (b₀ + 1), fun p₀ hp₀ => ?_⟩
  obtain ⟨C₃, d₃, h₃⟩ := bound lam hlam b₀ hb p₀ hp₀
  set K₃ := max C₃ 0 with hK₃
  have k₃ : 0 ≤ K₃ := le_max_right _ _
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  set δ := min (sOf lam) (1 - sOf lam) with hδ
  have hδ0 : 0 < δ := lt_min hs0 (by linarith)
  refine ⟨K₃ * K₁ * K₂, max (max d₃ 1) (⌈1 / δ⌉₊ + 1), fun d hd => ?_⟩
  have hd1 : 0 < d := lt_of_lt_of_le one_pos
    ((le_max_right d₃ 1).trans ((le_max_left _ _).trans hd))
  obtain ⟨n₃, H₃⟩ := h₃ d ((le_max_left d₃ 1).trans ((le_max_left _ _).trans hd))
  refine ⟨n₃, fun n hn z p hz hp v w hvw => ?_⟩
  set τ := tauOf d with hτ
  set r := sOf lam + z * τ with hr
  have hτ0 : 0 < τ := tau_pos hd1
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
    have hdδ : 1 / δ < (d : ℝ) := by
      refine lt_of_le_of_lt (Nat.le_ceil _) ?_
      exact_mod_cast Nat.lt_of_succ_le ((le_max_right _ _).trans hd)
    have h1 : 1 / (d : ℝ) < δ := by
      rw [div_lt_iff₀ hd']
      rw [div_lt_iff₀ hδ0] at hdδ
      linarith [mul_comm δ (d : ℝ)]
    have h2 : |z * τ| < δ := by
      rw [abs_mul, abs_of_pos hτ0]
      refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hz hτ0.le).trans (le_of_eq ?_)) h1
      rw [hτ]
      unfold tauOf
      field_simp
    have h3 := abs_lt.1 h2
    have h4 : δ ≤ sOf lam := min_le_left _ _
    have h5 : δ ≤ 1 - sOf lam := min_le_right _ _
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have hwv : w ≠ v := by
    rintro rfl
    simp [tdist] at hvw
  rw [alg d n lam r p b₀ v w hwv]
  set S := Finset.univ.filter (fun Cs : Finset (Torus d n) => w ∈ Cs ∧ v ∉ Cs) with hS
  set P := ∑ ℓ ∈ Finset.Icc 1 (2 ^ (b₀ + 1)), ∑ m ∈ Finset.Icc 1 (2 ^ (b₀ + 1)),
    (walkT d n ^ ℓ) v w * (walkT d n ^ m) w v with hP
  have h6 : ∀ Cs ∈ S, |adj1 lam r p b₀ v Cs * adj2 lam r p b₀ v w Cs / (Cs.card : ℝ)|
      ≤ K₃ * τ * |adj1 lam r p b₀ v Cs| := by
    intro Cs hCs
    obtain ⟨hwC, hvC⟩ := (Finset.mem_filter.1 hCs).2
    have h2 : |adj2 lam r p b₀ v w Cs| ≤ K₃ * τ :=
      (H₃ n hn z p hz hp v w Cs hwv hwC hvC).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ0.le)
    have h3 : (1 : ℝ) ≤ Cs.card := by
      exact_mod_cast Finset.card_pos.2 ⟨w, hwC⟩
    rw [abs_div, abs_mul, Nat.abs_cast]
    refine (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h3).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h7 : (treeLaw d lam p).real {t | ∃ a, Matters t v w a b₀}
      ≤ (treeLaw d lam p).real {t | TwoPaths t v w b₀} := by
    have : IsProbabilityMeasure (treeLaw d lam p) := by
      have hc : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → IsProbabilityMeasure (coin x) := by
        intro x hx
        have : coin x = coin01 x := by
          unfold coin01
          rw [min_eq_left hx.2, max_eq_right hx.1]
        rw [this]
        infer_instance
      have := hc (sOf lam) ⟨hs0.le, hs1.le⟩
      have : IsProbabilityMeasure
          (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e) := by
        constructor
        simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
          Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, mul_one, smul_eq_mul]
        rw [mul_comm d 2]
        refine ENNReal.inv_mul_cancel ?_ (ENNReal.natCast_ne_top _)
        exact_mod_cast (by omega : 2 * d ≠ 0)
      unfold treeLaw
      infer_instance
    refine measureReal_mono (fun t ht => ?_)
    obtain ⟨a, ha⟩ := ht
    exact det d n t v w a b₀ hwv ha
  have h8 := h₂ d n lam p hd1 hlam ⟨hp'.1, hp'.2.le⟩ v w hwv
  have h9 := h₁ d n lam r p hd1 hlam hr01 hp' v w hwv
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h6).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (h9.trans (mul_le_mul_of_nonneg_left (h7.trans h8) k₁))
    (mul_nonneg k₃ hτ0.le)).trans (le_of_eq ?_)
  ring

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.adjStmt_of_cut
#print axioms ArwHighDim.Seeded.Lower.LowerCut.pathStmt_of_cut
