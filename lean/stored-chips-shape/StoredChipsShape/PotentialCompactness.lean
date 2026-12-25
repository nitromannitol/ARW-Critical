import StoredChipsShape.PotentialNearFaces

/-!
Compactness of the scaled potentials of bounded fields on cubes (S l.293). Near the faces they are
small, and away from the faces they vary slowly by `PotentialOscillation` in a small cube. So a
subsequence converges uniformly by the first clause of `CompactnessAndLine`, and the limit is
continuous.
-/

open MeasureTheory Filter
open scoped Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

/-! ### The scaled potentials vary slowly -/

private lemma small_bound {A ℓ L N S δ η ε : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hN : 0 < N)
    (hℓ : 0 < ℓ) (hNL : N ≤ (ℓ + 1) * L) (hS : S ≤ 2 * η * L) (hη : 0 ≤ η)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : A * (ℓ + 1) ^ 2 * δ ≤ ε / 4)
    (h2 : A * (ℓ + 1) * (2 * η) ≤ ε / 4 * δ) :
    A * N ^ 2 * (δ ^ 2 + S / (δ * N)) / L ^ 2 ≤ ε / 2 := by
  have e : A * N ^ 2 * (δ ^ 2 + S / (δ * N)) / L ^ 2
      = A * (N / L) ^ 2 * δ ^ 2 + A * (N / L) * (S / L) / δ := by
    field_simp
  have hp : N / L ≤ ℓ + 1 := (div_le_iff₀ hL).2 hNL
  have hp0 : 0 ≤ N / L := (div_pos hN hL).le
  have hq : S / L ≤ 2 * η := (div_le_iff₀ hL).2 hS
  have h3 : A * (N / L) ^ 2 * δ ^ 2 ≤ A * (ℓ + 1) ^ 2 * δ := by
    have h4 : δ ^ 2 ≤ δ := by nlinarith
    gcongr
  have h5 : A * (N / L) * (S / L) / δ ≤ ε / 4 := by
    rw [div_le_iff₀ hδ]
    refine le_trans ?_ h2
    calc A * (N / L) * (S / L) ≤ A * (N / L) * (2 * η) :=
          mul_le_mul_of_nonneg_left hq (mul_nonneg hA hp0)
      _ ≤ A * (ℓ + 1) * (2 * η) := by gcongr
  rw [e]
  linarith

private lemma coord_le (x y : Pt d) (i : Fin d) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (x - y) i

/-- The choice of the small cube around the cell `p`: if `p` is far from the faces and `q` is near
`p`, both lie in the concentric half of a cube of side `m` inside the large one. -/
private lemma small_cube {z p q : Site d} {n m : ℕ} (h1 : ∀ i, z i + m ≤ p i ∧ p i + m < z i + n)
    (h2 : ∀ i, 4 * |p i - q i| + 2 ≤ m) (h3 : 2 ≤ m) :
    ∃ x0 : Site d, shift d x0 (cube d m) ⊆ shift d z (cube d n) ∧
      p ∈ innerCube x0 m 1 ∧ q ∈ innerCube x0 m 1 := by
  refine ⟨fun i => p i - (m / 2 : ℕ), fun w hw => NetExt.mem_V.2 fun i => ?_,
    ⟨NetExt.mem_V.2 fun i => ?_, fun i => ?_⟩, ⟨NetExt.mem_V.2 fun i => ?_, fun i => ?_⟩⟩
  · have a1 : 0 ≤ w i - (p i - (m / 2 : ℕ)) ∧ w i - (p i - (m / 2 : ℕ)) < m :=
      NetExt.mem_V.1 hw i
    have a2 := h1 i
    omega
  · omega
  · change 2 ^ 1 * |2 * (p i - (p i - (m / 2 : ℕ))) - ((m : ℤ) - 1)| ≤ (m : ℤ)
    rw [pow_one]
    rcases abs_cases (2 * (p i - (p i - (m / 2 : ℕ))) - ((m : ℤ) - 1)) with a | a <;> omega
  · have a2 := h2 i
    rcases abs_cases (p i - q i) with b | b <;> omega
  · change 2 ^ 1 * |2 * (q i - (p i - (m / 2 : ℕ))) - ((m : ℤ) - 1)| ≤ (m : ℤ)
    rw [pow_one]
    have a2 := h2 i
    rcases abs_cases (2 * (q i - (p i - (m / 2 : ℕ))) - ((m : ℤ) - 1)) with a | a <;>
      rcases abs_cases (p i - q i) with b | b <;> omega

/-- The largest coordinate of a difference of two cells. -/
private lemma supNorm_le [NeZero d] {p q : Site d} {S : ℝ} (h : ∀ i, |(p i : ℝ) - q i| ≤ S) :
    (supNorm (p - q) : ℝ) ≤ S := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin d))
    ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩ fun k => ((p - q) k).natAbs
  have e : supNorm (p - q) = ((p - q) i).natAbs := hi
  rw [e, Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub]
  exact h i

private lemma cell_diff {L η : ℝ} (hL : 0 < L) (h1 : 1 ≤ η * L) {x y : Pt d} (h : dist x y ≤ η)
    (i : Fin d) : |(cellOf L x i : ℝ) - cellOf L y i| ≤ 2 * η * L := by
  have a1 : (cellOf L x i : ℝ) ≤ L * x i := Int.floor_le _
  have a2 : L * x i < cellOf L x i + 1 := Int.lt_floor_add_one _
  have a3 : (cellOf L y i : ℝ) ≤ L * y i := Int.floor_le _
  have a4 : L * y i < cellOf L y i + 1 := Int.lt_floor_add_one _
  have a5 := abs_le.1 ((coord_le x y i).trans h)
  have a6 := mul_le_mul_of_nonneg_left a5.1 hL.le
  have a7 := mul_le_mul_of_nonneg_left a5.2 hL.le
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Two points at distance at most `η`, the first one at distance at least `s / 2` from every
face. -/
private lemma osc_inside [NeZero d] {CT M : ℝ} (hCT : 0 < CT) (hM : 0 ≤ M)
    (hT : ∀ (M : ℝ) (L : ℕ), 1 ≤ L → ∀ (z : Site d) (V : Finset (Site d)),
      V ⊆ shift d z (cube d L) → ∀ f : Site d → ℝ, (∀ x ∈ V, |f x| ≤ M) →
      ∀ δ : ℝ, 0 < δ → ∀ x0 : Site d, shift d x0 (cube d ⌊δ * L⌋₊) ⊆ V →
      ∀ x ∈ innerCube x0 ⌊δ * L⌋₊ 1, ∀ y ∈ innerCube x0 ⌊δ * L⌋₊ 1,
        |gpot V f x - gpot V f y|
          ≤ CT * M * (L : ℝ) ^ 2 * (δ ^ 2 + (supNorm (x - y) : ℝ) / (δ * L)))
    {L : ℝ} (hL : 0 < L) {n : ℕ} {z : Site d} {f : Site d → ℝ} {a : Fin d → ℝ} {ℓ s δ η θ ε : ℝ}
    (hℓ : 0 < ℓ) (hf : ∀ x ∈ shift d z (cube d n), |f x| ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδs : δ * (ℓ + 1) ≤ s / 8) (hδε : CT * M * (ℓ + 1) ^ 2 * δ ≤ ε / 4)
    (hηs : η ≤ s / 16) (hηδ : η ≤ δ * ℓ / 32)
    (hηε : CT * M * (ℓ + 1) * (2 * η) ≤ ε / 4 * δ) (hθη : θ ≤ η) (hθℓ : θ ≤ ℓ / 2) (hθ1 : θ ≤ 1)
    (h1 : 1 ≤ θ * L) (hz : ∀ i, |(z i : ℝ) - a i * L| ≤ θ * L) (hn : |(n : ℝ) - ℓ * L| ≤ θ * L)
    {x y : Pt d} (hx : ∀ i, a i + s / 2 < x i ∧ x i < a i + ℓ - s / 2) (hxy : dist x y ≤ η) :
    |scaledPot L (shift d z (cube d n)) f x - scaledPot L (shift d z (cube d n)) f y|
      ≤ ε / 2 := by
  have b1 : θ * L ≤ η * L := mul_le_mul_of_nonneg_right hθη hL.le
  have b2 : θ * L ≤ ℓ / 2 * L := mul_le_mul_of_nonneg_right hθℓ hL.le
  have b3 : θ * L ≤ 1 * L := mul_le_mul_of_nonneg_right hθ1 hL.le
  have b4 : η * L ≤ s / 16 * L := mul_le_mul_of_nonneg_right hηs hL.le
  have b5 : η * L ≤ δ * ℓ / 32 * L := mul_le_mul_of_nonneg_right hηδ hL.le
  have b6 : δ * (ℓ + 1) * L ≤ s / 8 * L := mul_le_mul_of_nonneg_right hδs hL.le
  have hn' := abs_le.1 hn
  have hη0 : 0 ≤ η := dist_nonneg.trans hxy
  have hnL : (n : ℝ) ≤ (ℓ + 1) * L := by linarith
  have hnL' : ℓ / 2 * L ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnL'
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊δ * (n : ℝ)⌋₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) ≤ s / 8 * L := by
    have c1 : (m : ℝ) ≤ δ * n := by
      rw [hm]
      exact Nat.floor_le (by positivity)
    linarith [mul_le_mul_of_nonneg_left hnL hδ.le]
  have hm2 : 15 * (η * L) ≤ m := by
    have c1 : δ * (n : ℝ) < m + 1 := by
      rw [hm]
      exact Nat.lt_floor_add_one _
    linarith [mul_le_mul_of_nonneg_left hnL' hδ.le]
  have hcell := cell_diff hL (h1.trans b1) hxy
  obtain ⟨x0, hx0, hp, hq⟩ := small_cube (z := z) (p := cellOf L x) (q := cellOf L y) (n := n)
    (m := m) (fun i => by
      have a1 : (cellOf L x i : ℝ) ≤ L * x i := Int.floor_le _
      have a2 : L * x i < cellOf L x i + 1 := Int.lt_floor_add_one _
      have a3 := mul_lt_mul_of_pos_left (hx i).1 hL
      have a4 := mul_lt_mul_of_pos_left (hx i).2 hL
      have a5 := abs_le.1 (hz i)
      have a6 : (z i : ℝ) + m ≤ cellOf L x i := by linarith
      have a7 : (cellOf L x i : ℝ) + m < z i + n := by linarith
      exact ⟨by exact_mod_cast a6, by exact_mod_cast a7⟩)
    (fun i => by
      have a1 : 4 * |(cellOf L x i : ℝ) - cellOf L y i| + 2 ≤ m := by linarith [hcell i]
      exact_mod_cast a1)
    (by
      have a1 : (2 : ℝ) ≤ m := by linarith
      exact_mod_cast a1)
  rw [hm] at hx0 hp hq
  have h2 := hT M n hn1 z _ Finset.Subset.rfl f hf δ hδ x0 hx0 _ hp _ hq
  have h3 := small_bound (A := CT * M) (ε := ε) (mul_nonneg hCT.le hM) hL hn0 hℓ hnL
    (supNorm_le hcell) hη0 hδ hδ1 hδε hηε
  unfold scaledPot
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hL 2)]
  exact (div_le_div_of_nonneg_right h2 (pow_pos hL 2).le).trans h3

/-- The scaled potentials are equicontinuous for large `k`, on the whole space. -/
private lemma equi [NeZero d] (h2a : PotentialOscillation) {L : ℕ → ℝ} {n : ℕ → ℕ} {z : ℕ → Site d}
    {a : Fin d → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) (h : ScaledCubes L n z a ℓ) {f : ℕ → Site d → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ k, ∀ x ∈ shift d (z k) (cube d (n k)), |f k x| ≤ M) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ x y : Pt d, dist x y < η →
      |scaledPot (L k) (shift d (z k) (cube d (n k))) (f k) x
        - scaledPot (L k) (shift d (z k) (cube d (n k))) (f k) y| < ε := by
  obtain ⟨CT, hCT, hT⟩ := h2a d
  obtain ⟨s, hs, hface⟩ := potCube_near_face hℓ h hM hf (half_pos hε)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = CT * M * (ℓ + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = CT * M * (ℓ + 1) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  obtain ⟨δ, hδ, hδ1, hδs, hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ s / 8 / (ℓ + 1) ∧
      δ ≤ ε / 4 / (A + 1) :=
    ⟨min 1 (min (s / 8 / (ℓ + 1)) (ε / 4 / (A + 1))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  rw [le_div_iff₀ (by positivity)] at hδs hδA
  obtain ⟨η, hη, hηs, hηδ, hηB⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ s / 16 ∧ η ≤ δ * ℓ / 32 ∧
      η ≤ ε / 8 * δ / (B + 1) :=
    ⟨min (s / 16) (min (δ * ℓ / 32) (ε / 8 * δ / (B + 1))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  rw [le_div_iff₀ (by positivity)] at hηB
  refine ⟨η, hη, ?_⟩
  have hθ : 0 < min η (min (ℓ / 2) 1) := by positivity
  filter_upwards [hface, potCube_scales h hθ] with k hk ⟨hL, h1, hz, hn⟩ x y hxy
  by_cases hx : ∀ i, a i + s / 2 < x i ∧ x i < a i + ℓ - s / 2
  · refine (osc_inside hCT hM hT hL hℓ (hf k) hδ hδ1 hδs ?_ hηs hηδ ?_ (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
      h1 hz hn hx hxy.le).trans_lt (half_lt_self hε)
    · rw [← hA]
      linarith
    · rw [← hB]
      linarith
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    have h2 := abs_lt.1 ((coord_le x y i).trans_lt hxy)
    have h3 : (x i ≤ a i + s ∨ a i + ℓ - s ≤ x i) ∧ (y i ≤ a i + s ∨ a i + ℓ - s ≤ y i) := by
      rw [not_and_or, not_lt, not_lt] at hi
      rcases hi with hi | hi
      · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
    have h4 := abs_sub (scaledPot (L k) (shift d (z k) (cube d (n k))) (f k) x)
      (scaledPot (L k) (shift d (z k) (cube d (n k))) (f k) y)
    linarith [hk x i h3.1, hk y i h3.2]

/-! ### The proof -/

private lemma bounded [NeZero d] {L : ℕ → ℝ} {n : ℕ → ℕ} {z : ℕ → Site d} {a : Fin d → ℝ} {ℓ : ℝ}
    (hℓ : 0 < ℓ) (h : ScaledCubes L n z a ℓ) {f : ℕ → Site d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ k, ∀ x ∈ shift d (z k) (cube d (n k)), |f k x| ≤ M) :
    ∀ᶠ k in atTop, ∀ x : Pt d, |scaledPot (L k) (shift d (z k) (cube d (n k))) (f k) x|
      ≤ d * M * (ℓ + 1) * (ℓ + 3) := by
  filter_upwards [potCube_scales h one_pos] with k ⟨hL, h1, _, hn⟩ x
  have hn' := abs_le.1 hn
  have hnL : (n k : ℝ) / L k ≤ ℓ + 1 := by
    rw [div_le_iff₀ hL]
    linarith
  refine (potCube_scaled_face hL (f k) hM (hf k) x ⟨0, NeZero.pos d⟩ (t := ℓ + 3)
    (by positivity) ?_).trans (by gcongr)
  rcases le_total (L k * x ⟨0, NeZero.pos d⟩ - z k ⟨0, NeZero.pos d⟩ + 1) (n k + 2) with h2 | h2
  · left
    linarith
  · right
    have h3 : (0 : ℝ) ≤ n k := Nat.cast_nonneg _
    linarith

/-- A compact set that contains the open cube. -/
private lemma closed_cube (a : Fin d → ℝ) (ℓ : ℝ) :
    ∃ K : Set (Pt d), IsCompact K ∧ openCube a ℓ ⊆ K :=
  ⟨WithLp.toLp 2 '' Set.univ.pi fun i => Set.Icc (a i) (a i + ℓ),
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _),
    fun x hx => ⟨WithLp.ofLp x, fun i _ => ⟨(hx i).1.le, (hx i).2.le⟩, rfl⟩⟩

/-- Proof of `PotentialCompactness`. -/
theorem potentialCompactness_holds : PotentialOscillation → CompactnessAndLine →
    PotentialCompactness := by
  intro h2a h0b d _
  refine ⟨⟨d, Nat.cast_pos.2 (NeZero.pos d), fun M n z V hV f hf x hx i =>
    potCube_boundary_le hV f hf hx i⟩, fun M L n z a ℓ hℓ h f hf => ?_⟩
  have hf' : ∀ k, ∀ x ∈ shift d (z k) (cube d (n k)), |f k x| ≤ |M| := fun k x hx =>
    (hf k x hx).trans (le_abs_self M)
  obtain ⟨K, hK, hOK⟩ := closed_cube a ℓ
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Pt d → ℝ,
      g = fun k => scaledPot (L k) (shift d (z k) (cube d (n k))) (f k) := ⟨_, rfl⟩
  have hequi : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ x y : Pt d, dist x y < η →
      |g k x - g k y| < ε := fun ε hε => by
    rw [hg]
    exact equi h2a hℓ h (abs_nonneg M) hf' hε
  have hbd : ∀ᶠ k in atTop, ∀ x, |g k x| ≤ d * |M| * (ℓ + 1) * (ℓ + 3) := by
    rw [hg]
    exact bounded hℓ h (abs_nonneg M) hf'
  have hface : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∉ openCube a ℓ, |g k x| < ε := by
    intro ε hε
    obtain ⟨s, hs, h1⟩ := potCube_near_face hℓ h (abs_nonneg M) hf' hε
    rw [hg]
    filter_upwards [h1] with k hk x hx
    obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [not_and_or, not_lt, not_lt] at hi
    exact hk x i (hi.imp (fun h2 => by linarith) fun h2 => by linarith)
  obtain ⟨ψ, hψ, G, -, hG⟩ := h0b.1 d K hK g ⟨⟨_, hbd.mono fun k hk x _ => hk x⟩, fun ε hε => by
    obtain ⟨η, hη, h1⟩ := hequi ε hε
    exact ⟨η, hη, h1.mono fun k hk x _ y _ => hk x y⟩⟩
  have hU : TendstoUniformly (fun k => g (ψ k)) ((openCube a ℓ).indicator G) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hG ε hε,
      hψ.tendsto_atTop.eventually (hface ε hε)] with k h1 h2 x
    by_cases hx : x ∈ openCube a ℓ
    · rw [Set.indicator_of_mem hx]
      exact h1 x (hOK hx)
    · rw [Set.indicator_of_notMem hx, dist_comm, Real.dist_eq, sub_zero]
      exact h2 x hx
  refine ⟨ψ, hψ, (openCube a ℓ).indicator G, ?_, fun x hx => Set.indicator_of_notMem hx G, ?_⟩
  · refine Metric.continuous_iff.2 fun y ε hε => ?_
    obtain ⟨η, hη, h1⟩ := hequi (ε / 2) (half_pos hε)
    refine ⟨η, hη, fun x hxy => ?_⟩
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    exact le_of_tendsto ((hU.tendsto_at x).sub (hU.tendsto_at y)).abs
      ((hψ.tendsto_atTop.eventually h1).mono fun k hk => (hk x y hxy).le)
  · rw [hg] at hU
    exact hU

end HeightStacks.Shape
