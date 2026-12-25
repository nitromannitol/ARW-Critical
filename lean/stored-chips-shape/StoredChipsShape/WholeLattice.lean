import StoredChipsShape.VisitedInsideBall
import StoredChipsThreshold.Claims

/-!
`WholeLattice` (S l.63, 420): for all large numbers of particles nothing leaves the killing box, so
the jump counts there are those of the whole lattice. By comparison every smaller number of
particles has finite range too, and this passes to any coupling of the piles.

If every visited site of the process in `V` lies in `V`, its jump counts solve the inequality of
every larger finite set; they are the least solution there. No list of jumps is used.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d B : ℕ}

/-! ### A set that no particle leaves -/

/-- If every site visited by the process in `V` lies in `V`, a larger set gives the same counts. -/
theorem jumps_eq_of_visited {V W : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
    {b : Site d → ℕ → Fin (B + 1)} (hVW : V ⊆ W) (hle : jumps V t e b ≤ jumps W t e b)
    (hV : ∀ x ∈ visited t e (jumps V t e b), x ∈ V) : jumps W t e b = jumps V t e b := by
  refine le_antisymm (jumps_le W t e b fun x => ?_) hle
  obtain ⟨U, hU⟩ : ∃ U : Site d → ℕ∞, U = jumps V t e b := ⟨_, rfl⟩
  have hoff : ∀ y ∉ V, U y = 0 := fun y hy => by
    rw [hU]
    exact jumps_of_notMem V t e b hy
  have hfix : required V t e b U = U := by
    rw [hU]
    exact required_jumps V t e b
  rw [← hU] at hV ⊢
  by_cases hx : x ∈ V
  · have hsum : ∑ y ∈ W, upto (sentTo e y x) (U y) = ∑ y ∈ V, upto (sentTo e y x) (U y) := by
      refine (Finset.sum_subset hVW fun y _ hy => ?_).symm
      rw [hoff y hy]
      exact upto_sentTo_eq_zero fun k hk => absurd hk not_lt_zero
    have h1 : required W t e b U x = required V t e b U x := by
      change (if x ∈ W then
          upto (needed (b x)) ((t x : ℕ∞) + ∑ y ∈ W, upto (sentTo e y x) (U y)) else 0)
        = if x ∈ V then
          upto (needed (b x)) ((t x : ℕ∞) + ∑ y ∈ V, upto (sentTo e y x) (U y)) else 0
      rw [ite_eq_left (hVW hx), ite_eq_left hx, hsum]
    rw [h1]
    exact (congrFun hfix x).le
  · have hnv : ¬ (0 < t x ∨ ∃ (y : Site d) (k : ℕ), (k : ℕ∞) < U y ∧ nbr y (e y k) = x) :=
      fun h => hx (hV x (mem_visited.2 h))
    have h0 : required W t e b U x = 0 :=
      required_eq_zero (Nat.eq_zero_of_not_pos fun h => hnv (Or.inl h))
        fun y _ k hk hz => hnv (Or.inr ⟨y, k, hk, hz⟩)
    rw [h0]
    exact zero_le

/-! ### The ball, the box and the source -/

private theorem radius_pos [NeZero d] {ρ : ℝ} (hρ : 0 < ρ) : 0 < radius d ρ := by
  have h : 0 < ballVol d :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Pt d) one_pos).ne'
      measure_ball_lt_top.ne
  exact Real.rpow_pos_of_pos (mul_pos h hρ) _

/-- A Euclidean ball lies in the cube of the same radius. -/
theorem mem_centred_of_latBall {s : ℝ} {k : ℕ} (h : s ≤ k) {x : Site d} (hx : x ∈ latBall d s) :
    x ∈ centred 0 k := by
  have hx' : ‖toPt x‖ < k := lt_of_lt_of_le hx h
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ioo.2 ?_
  have h1 : |(x i : ℝ)| ≤ ‖toPt x‖ := PiLp.norm_apply_le (toPt x) i
  have h2 := abs_lt.1 (h1.trans_lt hx')
  have h3 : -(k : ℤ) < x i := by exact_mod_cast h2.1
  have h4 : x i < (k : ℤ) := by exact_mod_cast h2.2
  have h5 : (0 : Site d) i = 0 := rfl
  rw [h5]
  constructor <;> omega

theorem source_mono {n n' : ℕ} (h : n ≤ n') : source d n ≤ source d n' := fun x => by
  change (Pi.single (0 : Site d) n : Site d → ℕ) x ≤ (Pi.single (0 : Site d) n' : Site d → ℕ) x
  by_cases hx : x = 0
  · rw [hx, Pi.single_eq_same, Pi.single_eq_same]
    exact h
  · rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hx]

/-- More particles at the start and more jumps give more visited sites. -/
theorem visited_mono {t t' : Site d → ℕ} {e : DirSt d} {u u' : Site d → ℕ∞} (ht : t ≤ t')
    (hu : u ≤ u') : visited t e u ⊆ visited t' e u' := fun x hx => by
  rcases mem_visited.1 hx with h | ⟨y, k, hk, hy⟩
  · exact mem_visited.2 (Or.inl (h.trans_le (ht x)))
  · exact mem_visited.2 (Or.inr ⟨y, k, hk.trans_le (hu y), hy⟩)

/-! ### The proof -/

/-- **`WholeLattice`.** The premises `LegalListSupremum` and `JumpCountSuprema` in
`ShapeFromClaims.lean` are not used. -/
theorem wholeLattice_holds : JumpCountEquation → VisitedInsideBall → WholeLattice := by
  intro hJump h17 R d _ ρ J hS Fine
  obtain ⟨-, -, hmono, hmean, -⟩ := hJump R d
  have hr : 0 < radius d ρ := radius_pos hS.1
  have hm : 0 < min 1 (radius d ρ) := lt_min one_pos hr
  have hm1 : min 1 (radius d ρ) ≤ 1 := min_le_left _ _
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min 1 (radius d ρ) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by linarith
  have hε1 : ε < min 1 (radius d ρ) := by linarith
  have hbox : ∀ n : ℕ, (radius d ρ + ε) * scale d n ≤ (⌈(J : ℝ) * scale d n⌉₊ : ℕ) := fun n => by
    have hR : 0 ≤ scale d n := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hJ : radius d ρ + ε ≤ J := by linarith [hS.2.2]
    exact (mul_le_mul_of_nonneg_right hJ hR).trans (Nat.le_ceil _)
  have hgood : ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ᶠ n in atTop,
      freeJumps n ω = boxJumps J n ω ∧
        (visited (source d n) ω.1 (boxJumps J n ω)).Finite := by
    filter_upwards [(h17 R d).2 ρ J hS ε hε0 hε1] with ω hω
    filter_upwards [hω] with n hn
    have hsub : ∀ x ∈ visited (source d n) ω.1 (boxJumps J n ω), x ∈ killBox d J n :=
      fun x hx => mem_centred_of_latBall (hbox n) (hn hx)
    refine ⟨funext fun x => le_antisymm (iSup_le fun W => ?_) ?_,
      (killBox d J n).finite_toSet.subset hsub⟩
    · have h1 : jumps W (source d n) ω.1 ω.2 x
          ≤ jumps (W ∪ killBox d J n) (source d n) ω.1 ω.2 x :=
        hmono W (W ∪ killBox d J n) _ _ ω.1 ω.2 Finset.subset_union_left le_rfl x
      have h2 : jumps (W ∪ killBox d J n) (source d n) ω.1 ω.2
          = jumps (killBox d J n) (source d n) ω.1 ω.2 :=
        jumps_eq_of_visited Finset.subset_union_right
          (hmono (killBox d J n) (W ∪ killBox d J n) _ _ ω.1 ω.2 Finset.subset_union_right le_rfl)
          hsub
      exact h1.trans (congrFun h2 x).le
    · exact le_iSup (fun W : Finset (Site d) => jumps W (source d n) ω.1 ω.2 x) (killBox d J n)
  have hfin : ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ (n : ℕ) (x : Site d), boxJumps J n ω x ≠ ⊤ :=
    ae_all_iff.2 fun n => (hmean (killBox d J n) (source d n) fun _ => 0).2.1
  have hall : ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ n : ℕ, Fine n ω := by
    filter_upwards [hgood, hfin] with ω hω hf n
    obtain ⟨n', ⟨heq, hv⟩, hn⟩ := (hω.and (eventually_ge_atTop n)).exists
    have hu : freeJumps n ω ≤ boxJumps J n' ω := fun x => by
      rw [← heq]
      change (⨆ V : Finset (Site d), jumps V (source d n) ω.1 ω.2 x)
        ≤ ⨆ V : Finset (Site d), jumps V (source d n') ω.1 ω.2 x
      exact iSup_mono fun V => hmono V V (source d n) (source d n') ω.1 ω.2
        (Finset.Subset.refl V) (source_mono hn) x
    change (visited (source d n) ω.1 (freeJumps n ω)).Finite ∧ ∀ x, freeJumps n ω x ≠ ⊤
    refine ⟨hv.subset (visited_mono (source_mono hn) hu), fun x hx => ?_⟩
    have h1 : freeJumps n ω x ≤ boxJumps J n' ω x := hu x
    rw [hx] at h1
    exact hf n' x (top_le_iff.1 h1)
  refine ⟨hgood.mono fun ω hω => hω.mono fun n hn => hn.1, hall, fun Ω _ P X hX n => ?_⟩
  have h2 : ∀ᵐ ω ∂P.map (X n), Fine n ω := by
    rw [(hX n).2]
    exact hall.mono fun ω hω => hω n
  exact ae_of_ae_map (hX n).1 h2

end HeightStacks.Shape
