/-
Close to recurrent, counted in sites near the boundary. In the case of quadratic growth every site
at depth `ε n` passes the burning test, and few sites of `n W` lie within `ρ n` of its boundary.
-/
import OdometerGrowth.MainTheorems
import RandomSandpile.Proofs.Sec3.Burning
import RandomSandpile.Proofs.Sec3.RecurrentOfToppled

noncomputable section

open MeasureTheory Metric Filter
open scoped Pointwise

namespace OdometerGrowth

variable {d : ℕ}

/-- Close to recurrent, counted in sites near the boundary, with grains lost at the boundary: for
every `κ > 0` and all large `n`, the stabilized `W_n` passes the burning test after at most
`κ n^d` sites are removed, all of them within distance `κ n` of the boundary of `nW`. The removed
sites may depend on `n` and on `η`. For `d = 2` these are `o(n^2)` sites; for `d ≥ 3` the
condition allows `o(n^d)` sites, which is more than `o(n^2)`. -/
def CloseCount (W : Set (Rd d)) (η : Site d → ℤ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ᶠ n : ℕ in atTop, ∃ R : Finset (Site d), (R.card : ℝ) ≤ κ * (n : ℝ) ^ d ∧
    (∀ x ∈ R, x ∈ discretize (cthickening κ (frontier W)) n) ∧
    BurnTest (sSink η (discretize W n)) {x | x ∈ discretize W n ∧ x ∉ R}

/-- The same for the open odometer: topplings in all of `ℤ^d` (the paper of 2021 calls this the
free boundary). -/
def CloseCountOpen (W : Set (Rd d)) (η : Site d → ℤ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ᶠ n : ℕ in atTop, ∃ R : Finset (Site d), (R.card : ℝ) ≤ κ * (n : ℝ) ^ d ∧
    (∀ x ∈ R, x ∈ discretize (cthickening κ (frontier W)) n) ∧
    BurnTest (sOpen η (discretize W n)) {x | x ∈ discretize W n ∧ x ∉ R}

/-- Under quadratic growth both conditions hold for every bounded `W` whose boundary has volume
zero. -/
def CloseCountOfQuad : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (η : Config d) (c : ℝ), 0 < c → Quad c η →
    ∀ W : Set (Rd d), Bornology.IsBounded W → volume (frontier W) = 0 →
      CloseCount W η ∧ CloseCountOpen W η

/-- If the conclusion of `CloseCountOfQuad` fails with positive probability, the growth is almost
surely subquadratic. -/
def SubqOfNotCloseCount : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (P : Measure (Config d)) (M : ℤ), IsErgodicField P M →
    ¬ (∀ᵐ η ∂P, ∀ W : Set (Rd d), Bornology.IsBounded W → volume (frontier W) = 0 →
      CloseCount W η ∧ CloseCountOpen W η) → ∀ᵐ η ∂P, Subq η

/-- A ball around a point of `W` which is not contained in `W` contains a boundary point. -/
private lemma closeCount_exists_mem_frontier {W : Set (Rd d)} {y : Rd d} {ρ : ℝ}
    (hρ : 0 < ρ) (hy : y ∈ W) (h : ¬ ball y ρ ⊆ W) : ∃ f ∈ frontier W, dist y f ≤ ρ := by
  by_contra hcon
  have hfr : ∀ f ∈ ball y ρ, f ∉ frontier W := fun f hf hff =>
    hcon ⟨f, hff, by rw [dist_comm]; exact (mem_ball.mp hf).le⟩
  have hsub : ball y ρ ⊆ interior W ∪ (closure W)ᶜ := by
    intro f hf
    by_cases hc : f ∈ closure W
    · exact Or.inl (by_contra fun hi => hfr f hf ⟨hc, hi⟩)
    · exact Or.inr hc
  have hyi : y ∈ interior W :=
    by_contra fun hi => hfr y (mem_ball_self hρ) ⟨subset_closure hy, hi⟩
  have := (convex_ball y ρ).isPreconnected.subset_left_of_subset_union isOpen_interior
    isClosed_closure.isOpen_compl
    (Set.disjoint_compl_right_iff_subset.mpr (interior_subset.trans subset_closure)) hsub
    ⟨y, mem_ball_self hρ, hyi⟩
  exact h (this.trans interior_subset)

/-- Few sites near the boundary of `n W`, off which every site of `n W` is deep. -/
private lemma closeCount_sites (hd : 2 ≤ d) {W : Set (Rd d)} (hW : Bornology.IsBounded W)
    (hf : volume (frontier W) = 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∃ R : Finset (Site d),
      (R.card : ℝ) ≤ κ * (n : ℝ) ^ d ∧
      (∀ x ∈ R, x ∈ discretize (cthickening κ (frontier W)) n) ∧
      discretize W n ⊆ boxZ (L * n) ∧
      {x | x ∈ discretize W n ∧ x ∉ R} ⊆ deep (discretize W n) (ε * n) := by
  obtain ⟨ρ, hρ, hF⟩ := frontierCount d (by omega) W hW hf κ hκ
  obtain ⟨K, κ₀, hK, -, hbox⟩ := manyHighContacts d hd 0 W hW
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set r : ℝ := min ρ κ with hr
  have hr0 : 0 < r := lt_min hρ hκ
  refine ⟨K, r / d, hK, div_pos hr0 hd0, ?_⟩
  filter_upwards [hF, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have hmono : discretize (cthickening r (frontier W)) n ⊆
      discretize (cthickening ρ (frontier W)) n :=
    fun x hx => Set.smul_set_mono (cthickening_mono (min_le_left _ _) _) hx
  have hfin : (discretize (cthickening r (frontier W)) n).Finite := hn.1.subset hmono
  refine ⟨hfin.toFinset, ?_, ?_, (hbox (fun _ => 0) (fun _ => by simp) n hn1).1, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact le_trans (by exact_mod_cast Set.ncard_le_ncard hmono hn.1) hn.2
  · intro x hx
    exact Set.smul_set_mono (cthickening_mono (min_le_right _ _) _) (hfin.mem_toFinset.1 hx)
  · rintro x ⟨hx, hxR⟩
    refine ⟨hx, fun z hz => ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    refine hxR (hfin.mem_toFinset.2 ?_)
    have hx' : (n : ℝ)⁻¹ • toE x ∈ W := (Set.mem_smul_set_iff_inv_smul_mem₀ hn0' _ _).1 hx
    have hz' : (n : ℝ)⁻¹ • toE z ∉ W := fun h =>
      hz ((Set.mem_smul_set_iff_inv_smul_mem₀ hn0' _ _).2 h)
    have hnorm : ‖toE x - toE z‖ ≤ d * dist x z := by
      have hsub : toE x - toE z = toE (x - z) := by
        ext i
        simp [toE]
      rw [hsub]
      refine norm_toE_le_of_mem_boxZ (by omega) dist_nonneg fun i => ?_
      have h := dist_le_pi_dist x z i
      rw [Int.dist_eq] at h
      simpa using h
    have hball : ¬ ball ((n : ℝ)⁻¹ • toE x) r ⊆ W := by
      refine fun h => hz' (h ?_)
      rw [mem_ball, dist_comm, dist_eq_norm, ← smul_sub, norm_smul, norm_inv, Real.norm_natCast,
        inv_mul_lt_iff₀ hn0]
      refine hnorm.trans_lt ?_
      have h := mul_lt_mul_of_pos_left hcon hd0
      have he : (d : ℝ) * (r / d * n) = n * r := by field_simp
      linarith
    obtain ⟨f, hff, hfd⟩ := closeCount_exists_mem_frontier hr0 hx' hball
    exact (Set.mem_smul_set_iff_inv_smul_mem₀ hn0' _ _).2
      (mem_cthickening_of_dist_le _ f _ _ hff hfd)

theorem closeCount_of_quad : CloseCountOfQuad := by
  intro d hd η c hc hq W hW hf
  have mono : ∀ (s : Site d → ℤ) (A B : Set (Site d)), B ⊆ A → BurnTest s A → BurnTest s B :=
    fun _ _ _ hBA h D hD hDB => h D hD fun y hy => hBA (hDB y hy)
  have deepTest := (interiorRecurrent d hd η c hc hq).2.2
  refine ⟨fun κ hκ => ?_, fun κ hκ => ?_⟩
  · obtain ⟨L, ε, hL, hε, h⟩ := closeCount_sites hd hW hf hκ
    filter_upwards [h, deepTest L ε hL hε] with n hn hb
    obtain ⟨R, hcard, hnear, hbox, hdeep⟩ := hn
    exact ⟨R, hcard, hnear, mono _ _ _ hdeep (hb _ hbox).1⟩
  · obtain ⟨L, ε, hL, hε, h⟩ := closeCount_sites hd hW hf hκ
    filter_upwards [h, deepTest L ε hL hε] with n hn hb
    obtain ⟨R, hcard, hnear, hbox, hdeep⟩ := hn
    exact ⟨R, hcard, hnear, mono _ _ _ hdeep (hb _ hbox).2⟩

theorem subq_of_not_closeCount : SubqOfNotCloseCount := by
  intro d hd P M hP h
  rcases theoremTwo d hd P M hP with ⟨h', -⟩ | ⟨⟨c, hc, hq⟩, -⟩
  · exact h'
  · exact (h (hq.mono fun η hη W hW hf => closeCount_of_quad d hd η c hc hη W hW hf)).elim

/-- The burning test on a finite set is recurrence in the sense of `RandomSandpile.IsRecurrentOn`,
the library's reading of the definition of 2021: `s` is reached on `A` from `2d - 1` grains at each
site by adding grains in `A` and then toppling legally in `A`. -/
theorem burnTest_iff_recurrent (hd : 0 < d) {A : Set (Site d)} (hA : A.Finite) (s : Site d → ℤ) :
    BurnTest s A ↔ RandomSandpile.IsRecurrentOn s A :=
  (burnTest_iff s A).trans ⟨RandomSandpile.noForbiddenRecurrent d hd A hA s,
    RandomSandpile.recurrentNoForbidden d hd A s⟩

end OdometerGrowth

#print axioms OdometerGrowth.closeCount_of_quad
#print axioms OdometerGrowth.subq_of_not_closeCount
#print axioms OdometerGrowth.burnTest_iff_recurrent
