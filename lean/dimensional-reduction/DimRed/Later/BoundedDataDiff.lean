/-
The logarithmic lower and upper bounds for the two pure second differences at the centre.
-/
module

public import DimRed.Later.CornerStabilizes

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem boundedDataDiff_holds (hR : ReflectInvariant) (hS : CornerStabilizes)
    (hB : BarrierLap) (hM : MinPrinciple) : BoundedDataDiff := by
  intro L hL b
  obtain ⟨T, hT, hσ⟩ := hS L b hL
  set N := 2 * L - 1 with hN
  set s₀ := cornerData b with hs₀
  have hstat : odo 2 N s₀ (T + 1) = odo 2 N s₀ T := hT (T + 1) (by omega)
  refine ⟨fun p => by rw [odoInf_eq_of_stable 2 N s₀ T hstat p]; exact ENat.natCast_ne_top _, ?_⟩
  rw [termOdo_eq_of_stable N s₀ T hstat]
  set U := odo 2 N s₀ T with hU
  have hlo : loCoord N = 2 - (L : ℤ) := by
    unfold loCoord
    have : N / 2 = L - 1 := by omega
    rw [this]; omega
  have hhi : hiCoord N = (L : ℤ) := by
    unfold hiCoord sideHalf
    have : (N + 1) / 2 = L := by omega
    rw [this]
  -- centred coordinates
  set u : ℤ → ℤ → ℤ := fun a c => U ![a + 1, c + 1] with hu
  have hUu : ∀ p : Site 2, U p = u (p 0 - 1) (p 1 - 1) := by
    intro p
    simp only [hu, sub_add_cancel]
    congr 1
    funext i
    fin_cases i <;> rfl
  have heven : ∀ a c : ℤ, u (-a) c = u a c ∧ u a (-c) = u a c := by
    have hinv : ∀ (i : Fin 2) (p : Site 2),
        U (Function.update p i (loCoord N + hiCoord N - p i)) = U p := by
      intro i p
      refine hR 2 N s₀ i (fun q => ?_) T p
      have e : ∀ k : Fin 2, |Function.update q i (loCoord N + hiCoord N - q i) k - 1|
          = |q k - 1| := by
        intro k
        by_cases hk : k = i
        · subst hk
          rw [Function.update_self, hlo, hhi, abs_sub_comm (q k)]
          congr 1
          ring
        · rw [Function.update_of_ne hk]
      simp only [hs₀, cornerData, e]
    have h2 : loCoord N + hiCoord N = 2 := by rw [hlo, hhi]; ring
    intro a c
    constructor
    · have h := hinv 0 ![a + 1, c + 1]
      have e : Function.update ![a + 1, c + 1] 0
          (loCoord N + hiCoord N - ![a + 1, c + 1] 0) = ![-a + 1, c + 1] := by
        funext k
        fin_cases k
        · simp [h2]; ring
        · simp
      rwa [e] at h
    · have h := hinv 1 ![a + 1, c + 1]
      have e : Function.update ![a + 1, c + 1] 1
          (loCoord N + hiCoord N - ![a + 1, c + 1] 1) = ![a + 1, -c + 1] := by
        funext k
        fin_cases k
        · simp
        · simp [h2]; ring
      rwa [e] at h
  have houtside : ∀ a c : ℤ, a = L ∨ c = L → u a c = 0 := by
    intro a c h
    refine odo_eq_zero_outside 2 N s₀ T _ (fun hc => ?_)
    rcases h with h | h
    · have := (hc 0).2
      rw [hhi] at this
      simp at this
      omega
    · have := (hc 1).2
      rw [hhi] at this
      simp at this
      omega
  -- the Laplacian in centred coordinates
  have hsand : ∀ a c : ℤ, -(L : ℤ) < a → a < L → -(L : ℤ) < c → c < L →
      0 ≤ s₀ ![a + 1, c + 1] + (u (a + 1) c + u (a - 1) c + u a (c + 1) + u a (c - 1)
          - 4 * u a c) ∧
      s₀ ![a + 1, c + 1] + (u (a + 1) c + u (a - 1) c + u a (c + 1) + u a (c - 1)
          - 4 * u a c) ≤ 3 := by
    intro a c h1 h2 h3 h4
    have hc : inCube 2 N ![a + 1, c + 1] := by
      intro i
      rw [hlo, hhi]
      fin_cases i <;> simp <;> omega
    have h := hσ _ hc
    have e : sandp 2 N s₀ T ![a + 1, c + 1]
        = s₀ ![a + 1, c + 1] + (u (a + 1) c + u (a - 1) c + u a (c + 1) + u a (c - 1)
          - 4 * u a c) := by
      simp only [sandp, lap, nbrSum, Fin.sum_univ_two, ← hU]
      rw [hUu (![a + 1, c + 1] + unit 0), hUu (![a + 1, c + 1] - unit 0),
        hUu (![a + 1, c + 1] + unit 1), hUu (![a + 1, c + 1] - unit 1), hUu ![a + 1, c + 1]]
      simp [unit]
      ring_nf
    rwa [e] at h
  have hdata : ∀ a c : ℤ, s₀ ![a + 1, c + 1] = (b : ℤ) + if |c| < |a| then 4 else 0 := by
    intro a c
    simp [hs₀, cornerData]
  -- the comparison on the sector
  set V : Finset (Site 2) :=
    (Fintype.piFinset fun _ => Finset.Ioo (-(L : ℤ)) (L : ℤ)).filter (fun z => |z 1| < z 0) with hV
  have hmemV : ∀ z : Site 2, z ∈ V ↔ |z 1| < z 0 ∧ z 0 < L := by
    intro z
    simp only [hV, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo]
    constructor
    · exact fun h => ⟨h.2, (h.1 0).2⟩
    · intro h
      have h1 := abs_lt.mp h.1
      have h2 := h.2
      have h3 := abs_nonneg (z 1)
      refine ⟨fun i => ?_, h.1⟩
      fin_cases i
      · change -(L : ℤ) < z 0 ∧ z 0 < L
        omega
      · change -(L : ℤ) < z 1 ∧ z 1 < L
        omega
  set g : Site 2 → ℝ := fun z => ((u (z 0) (z 1) : ℝ) - (u (z 1) (z 0) : ℝ)) - barF L z / 16
    with hg
  have hsuper : ∀ z ∈ V, nbrSumR g z ≤ 2 * ((2 : ℕ) : ℝ) * g z := by
    intro z hz
    obtain ⟨h1, h2⟩ := (hmemV z).1 hz
    have h3 := abs_lt.mp h1
    have hbar := hB L (by omega) z h1
    have hA := hsand (z 0) (z 1) (by omega) h2 (by omega) (by omega)
    have hC := hsand (z 1) (z 0) (by omega) (by omega) (by omega) h2
    have hz0 : |z 0| = z 0 := abs_of_nonneg (by have := abs_nonneg (z 1); omega)
    rw [hdata, hz0, ite_eq_left h1] at hA
    rw [hdata, hz0, ite_eq_right (not_lt.mpr h1.le)] at hC
    have hw : (u (z 0 + 1) (z 1) + u (z 0 - 1) (z 1) + u (z 0) (z 1 + 1) + u (z 0) (z 1 - 1)
          - 4 * u (z 0) (z 1))
        - (u (z 1 + 1) (z 0) + u (z 1 - 1) (z 0) + u (z 1) (z 0 + 1) + u (z 1) (z 0 - 1)
          - 4 * u (z 1) (z 0)) ≤ -1 := by
      omega
    have hwR := (Int.cast_le (R := ℝ)).mpr hw
    push_cast at hwR
    have e : nbrSumR g z
        = (((u (z 0 + 1) (z 1) : ℝ) - u (z 1) (z 0 + 1))
            + ((u (z 0 - 1) (z 1) : ℝ) - u (z 1) (z 0 - 1))
            + ((u (z 0) (z 1 + 1) : ℝ) - u (z 1 + 1) (z 0))
            + ((u (z 0) (z 1 - 1) : ℝ) - u (z 1 - 1) (z 0)))
          - nbrSumR (barF L) z / 16 := by
      unfold nbrSumR
      simp only [Fin.sum_univ_two, hg]
      simp [unit]
      ring
    rw [e]
    simp only [hg]
    push_cast
    linarith
  have hedge : ∀ y : Site 2, |y 1| ≤ y 0 → y 0 ≤ L → y ∉ V → 0 ≤ g y := by
    intro y h1 h2 h3
    rw [hmemV] at h3
    rcases lt_or_eq_of_le h1 with hlt | heq
    · have hyL : y 0 = L := by
        by_contra h
        exact h3 ⟨hlt, lt_of_le_of_ne h2 h⟩
      have hu1 : u (y 0) (y 1) = 0 := houtside _ _ (Or.inl hyL)
      have hu2 : u (y 1) (y 0) = 0 := houtside _ _ (Or.inr hyL)
      have hF : barF L y ≤ 0 := by
        unfold barF
        have hsq : (y 1) ^ 2 ≤ (y 0) ^ 2 :=
          sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
        refine mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast sub_nonneg.mpr hsq) ?_
        refine Real.log_nonpos (by positivity) (div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _))
        refine Real.le_sqrt_of_sq_le ?_
        have : (L : ℤ) ^ 2 ≤ (y 0) ^ 2 + (y 1) ^ 2 := by
          rw [hyL]; nlinarith [sq_nonneg (y 1)]
        exact_mod_cast this
      simp only [hg, hu1, hu2]
      push_cast
      linarith
    · have hsq : (y 0) ^ 2 - (y 1) ^ 2 = 0 := by rw [← heq, sq_abs]; ring
      have hF : barF L y = 0 := by
        unfold barF
        rw [hsq]
        simp
      have hsame : u (y 1) (y 0) = u (y 0) (y 1) := by
        rcases abs_cases (y 1) with ⟨h4, _⟩ | ⟨h4, _⟩
        · have : y 1 = y 0 := by omega
          rw [this]
        · have : y 1 = -y 0 := by omega
          rw [this, (heven (y 0) (y 0)).1, (heven (y 0) (y 0)).2]
      simp only [hg, hF, hsame]
      simp
  have hbdry : ∀ z ∈ V, ∀ i : Fin 2,
      (z + unit i ∉ V → 0 ≤ g (z + unit i)) ∧ (z - unit i ∉ V → 0 ≤ g (z - unit i)) := by
    intro z hz i
    obtain ⟨h1, h2⟩ := (hmemV z).1 hz
    have h3 := abs_lt.mp h1
    constructor <;> intro h <;> refine hedge _ (abs_le.mpr ?_) ?_ h <;>
      fin_cases i <;> simp [unit] <;> omega
  have h10 : ![1, 0] ∈ V := by
    rw [hmemV]
    simp
    omega
  have hmin := hM 2 (by norm_num) V g hsuper hbdry _ h10
  have hF10 : barF L ![1, 0] = Real.log L := by
    unfold barF
    norm_num
  have hkey : Real.log L / 16 ≤ (u 1 0 : ℝ) - (u 0 1 : ℝ) := by
    simp only [hg, hF10] at hmin
    simp at hmin
    linarith
  -- the two second differences at the centre
  have hD1 : secondDiff U mid 0 = 2 * u 1 0 - 2 * u 0 0 := by
    unfold secondDiff
    rw [hUu (mid + unit 0), hUu (mid - unit 0), hUu mid]
    simp [mid, unit]
    rw [(heven 1 0).1]
    ring
  have hD2 : secondDiff U mid 1 = 2 * u 0 1 - 2 * u 0 0 := by
    unfold secondDiff
    rw [hUu (mid + unit 1), hUu (mid - unit 1), hUu mid]
    simp [mid, unit]
    rw [(heven 0 1).2]
    ring
  have h0 := hsand 0 0 (by omega) (by omega) (by omega) (by omega)
  rw [hdata] at h0
  simp only [abs_zero, lt_self_iff_false, ite_false, add_zero, zero_add, zero_sub] at h0
  rw [(heven 1 0).1, (heven 0 1).2] at h0
  have h0a := (Int.cast_le (R := ℝ)).mpr h0.1
  have h0b := (Int.cast_le (R := ℝ)).mpr h0.2
  push_cast at h0a h0b
  rw [hD1, hD2]
  push_cast
  constructor <;> linarith

end DimRed.Later
