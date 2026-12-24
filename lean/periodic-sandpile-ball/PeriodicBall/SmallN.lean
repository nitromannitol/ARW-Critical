/- Row 26: for the finitely many small numbers of chips, one constant gives the cell bounds. -/
import PeriodicBall.Root

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

/-- A count of topplings reached by legal topplings is nonzero at finitely many vertices. -/
private lemma legal_support_finite {d : ℕ} {Γ : DetectorGraphs d} {σ u : Vertex d → ℤ}
    (h : Legal Γ σ u) : (Function.support u).Finite := by
  induction h with
  | zero => simp
  | topple _ v _ ih =>
    refine (ih.union (Set.finite_singleton v)).subset ?_
    intro w hw
    by_cases hwv : w = v
    · exact Or.inr hwv
    · left
      intro hu
      apply hw
      simp [hwv, hu]

/-- The toppled vertices of a finished sandpile lie in a bounded set of cells. -/
private lemma pile_bounded {d : ℕ} {Γ : DetectorGraphs d} {σ u : Vertex d → ℤ}
    (hu : Pile Γ σ u) : ∃ M : ℝ, ∀ v ∈ toppled u, ‖cellPoint v.1‖ ≤ M := by
  have hfin : (toppled u).Finite :=
    (legal_support_finite hu.legal).subset fun v hv => (show 0 < u v from hv).ne'
  obtain ⟨M, hM⟩ := (hfin.image fun v => ‖cellPoint v.1‖).bddAbove
  exact ⟨M, fun v hv => hM ⟨v, hv, rfl⟩⟩

/-- There are only finitely many choices of the graphs on the detectors. -/
private lemma finite_graphs (d : ℕ) : Finite (DetectorGraphs d) := by
  refine Finite.of_injective (fun Γ : DetectorGraphs d => fun i => (Γ.G i).Adj) ?_
  intro Γ₁ Γ₂ h
  cases Γ₁
  cases Γ₂
  simp only [DetectorGraphs.mk.injEq]
  funext i
  exact SimpleGraph.ext (congrFun h i)

open Classical in
/-- The radius of the cells and a bound of the toppled cells of the pile, if there is one. -/
private noncomputable def smallBound (d : ℕ) (Γ : DetectorGraphs d) (k : Kind d) (N : ℕ) : ℝ :=
  max (cellRad d N)
    (if h : ∃ u, Pile Γ (source (0, k) N) u then (pile_bounded h.choose_spec).choose else 0)

/-- One bound serves for every graph, kind and number of chips below `N₀`. -/
private lemma exists_bound (h11 : Row11) (d : ℕ) (hd : 2 ≤ d) (N₀ : ℕ) :
    ∃ B : ℝ, ∀ (Γ : DetectorGraphs d) (k : Kind d), ∀ N < N₀, ∀ u : Vertex d → ℤ,
      Pile Γ (source (0, k) N) u → cellRad d N ≤ B ∧ ∀ v ∈ toppled u, ‖cellPoint v.1‖ ≤ B := by
  haveI := finite_graphs d
  obtain ⟨B, hB⟩ := (Set.finite_range
    fun p : DetectorGraphs d × Kind d × Fin N₀ => smallBound d p.1 p.2.1 p.2.2).bddAbove
  refine ⟨B, fun Γ k N hN u hu => ?_⟩
  have hex : ∃ u, Pile Γ (source (0, k) N) u := ⟨u, hu⟩
  have h1 : smallBound d Γ k N ≤ B := hB ⟨(Γ, k, ⟨N, hN⟩), rfl⟩
  unfold smallBound at h1
  rw [dif_pos hex] at h1
  have huq : hex.choose = u := (h11 d hd Γ).2.2.2.1 _ _ _ hex.choose_spec hu
  have hM := (pile_bounded hex.choose_spec).choose_spec
  refine ⟨(le_max_left _ _).trans h1, fun v hv => ?_⟩
  exact (hM v (by rw [huq]; exact hv)).trans ((le_max_right _ _).trans h1)

/-- **Row 26.** For a bound `N₀`, one constant gives the cell bounds of every finished sandpile
with fewer than `N₀` chips at one vertex of the cell zero, for every choice of the graphs. -/
theorem row26_of (h11 : Row11) : Row26 := by
  intro d hd N₀
  obtain ⟨B, hB⟩ := exists_bound h11 d hd N₀
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max B 0 / Real.log 2, ?_⟩
  intro Γ k N hN u hu x k'
  obtain ⟨hR, hT⟩ := hB Γ k N hN u hu
  have hR0 : 0 ≤ cellRad d N := by unfold cellRad unitBallVolume; positivity
  have hlog : Real.log 2 ≤ Real.log (2 + cellRad d N) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hC : max B 0 ≤ max B 0 / Real.log 2 * Real.log (2 + cellRad d N) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    exact mul_le_mul_of_nonneg_left hlog (le_max_right _ _)
  have hBm := le_max_left B 0
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · exfalso
    have := norm_nonneg (cellPoint x)
    linarith
  · have : ‖cellPoint x‖ ≤ B := hT (x, k') hx
    linarith

end LaplacianGrowth.PeriodicBall
