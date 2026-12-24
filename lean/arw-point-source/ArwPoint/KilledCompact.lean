/-
Compactness of the rescaled odometers away from the source: a diagonal extraction over the
countably many rational boxes which do not contain the origin, and the passage to the limit of the
occupation sums near the origin.
-/
import ArwPoint.KilledCompactSums
import ArwPoint.Toppling

open Filter MeasureTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology

namespace ArwPoint

variable {d : ℕ}

/-- One sequence which is eventually a subsequence of a good sequence for every property. -/
private lemma exists_diagonal (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ j (f : ℕ → ℕ), StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧ P j (f ∘ g)) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧ ∀ j, ∃ f τ : ℕ → ℕ,
      P j f ∧ Tendsto τ atTop atTop ∧ ∀ᶠ k in atTop, δ k = f (τ k) := by
  choose σ hσm hσP using hstep
  let Φ : ℕ → {f : ℕ → ℕ // StrictMono f} :=
    Nat.rec ⟨id, strictMono_id⟩ fun j f => ⟨f.1 ∘ σ j f.1 f.2, f.2.comp (hσm j f.1 f.2)⟩
  have hsub : ∀ j m, j ≤ m → ∃ h : ℕ → ℕ, StrictMono h ∧ (Φ m).1 = (Φ j).1 ∘ h := by
    intro j m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ m _ ih =>
      obtain ⟨h, hh, e⟩ := ih
      refine ⟨h ∘ σ m (Φ m).1 (Φ m).2, hh.comp (hσm _ _ _), ?_⟩
      change (Φ m).1 ∘ σ m (Φ m).1 (Φ m).2 = _
      conv_lhs => arg 1; rw [e]
      rfl
  refine ⟨fun k => (Φ (k + 1)).1 k, strictMono_nat_of_lt_succ fun k => ?_, fun j => ?_⟩
  · exact (Φ (k + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self k) ((hσm (k + 1) _ _).id_le (k + 1)))
  have h : ∀ k, ∃ m, k ≥ j → k ≤ m ∧ (Φ (k + 1)).1 k = (Φ (j + 1)).1 m := by
    intro k
    by_cases hk : k ≥ j
    · obtain ⟨h, hh, e⟩ := hsub (j + 1) (k + 1) (Nat.succ_le_succ hk)
      exact ⟨h k, fun _ => ⟨hh.id_le k, congrFun e k⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose τ hτ using h
  refine ⟨(Φ (j + 1)).1, τ, hσP j (Φ j).1 (Φ j).2,
    tendsto_atTop_mono' atTop ?_ tendsto_id, ?_⟩
  · filter_upwards [eventually_ge_atTop j] with k hk using (hτ k hk).1
  · filter_upwards [eventually_ge_atTop j] with k hk using (hτ k hk).2

private lemma isOpen_boxE (x0 : E d) (A : ℝ) : IsOpen (boxE x0 A) := by
  have h : boxE x0 A = ⋂ i, {x : E d | |x i - x0 i| < A} := by
    ext x
    simp [boxE]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- The rational boxes away from the origin. -/
private lemma exists_boxes (hd : 2 ≤ d) : ∃ (x0 : ℕ → E d) (A : ℕ → ℝ),
    (∀ j, 0 < A j) ∧ (∀ j, ∃ i, 2 * A j < |x0 j i|) ∧ ∀ x : E d, x ≠ 0 → ∃ j, x ∈ boxE (x0 j) (A j) := by
  let I := {p : (Fin d → ℚ) × ℚ // 0 < p.2 ∧ ∃ i, 2 * p.2 < |p.1 i|}
  have : Nonempty I := ⟨⟨(fun _ => 1, 1 / 4), by norm_num, ⟨0, by omega⟩, by norm_num⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat I
  refine ⟨fun j => WithLp.toLp 2 fun i => ((e j).1.1 i : ℝ), fun j => ((e j).1.2 : ℝ),
    fun j => Rat.cast_pos.2 (e j).2.1, fun j => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := (e j).2.2
    exact ⟨i, by simpa using (Rat.cast_lt (K := ℝ)).2 hi⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (PiLp.ext fun i => by simpa using h i)
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < |x i| / 4 by
    have := abs_pos.2 hi
    positivity)
  have hq : ∀ k, ∃ q : ℚ, |x k - q| < r := by
    intro k
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x k - r < x k + r by linarith)
    exact ⟨q, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using hq
  have h2 : 2 * r < |q i| := by
    have h3 := abs_sub_abs_le_abs_sub (x i) (q i : ℝ)
    have h4 := hq i
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    linarith
  obtain ⟨j, hj⟩ := he ⟨(q, r), Rat.cast_pos.1 hr0, i, h2⟩
  refine ⟨j, fun k => ?_⟩
  simp only [hj]
  exact hq k

theorem KilledCompact_holds : KilledCompact := by
  intro hbox hgb hgs hbf d _ hd lam hlam K hK ρ hρ hρ0 hconc
  obtain ⟨x0, A, hA, hfar, hcov⟩ := exists_boxes hd
  have hG := hgs d hd K hK
  -- the bound on each box
  have hM : ∀ j, ∃ M : ℝ, 1 ≤ M ∧ ∀ R n : ℕ, 1 ≤ R → n < (R + 1) ^ d → ∀ y : Site d,
      (∀ i, |(y i : ℝ) / R - x0 j i| ≤ 2 * A j) → y ∈ nbox (0 : Site d) (K * R) →
      2 * (n : ℝ) * greenAt d (nbox (0 : Site d) (K * R)) 0 y + (R : ℝ) ^ 2
        ≤ M * (R : ℝ) ^ 2 := by
    intro j
    obtain ⟨i, hi⟩ := hfar j
    obtain ⟨C, hC⟩ := hG.2.1 (|x0 j i| - 2 * A j) (by linarith)
    refine ⟨max C 1, le_max_right _ _, fun R n hR hn y hy hyV => ?_⟩
    refine (hC R n hR hn y hyV ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have h1 := abs_sub_abs_le_abs_sub (x0 j i) ((y i : ℝ) / R)
    rw [abs_sub_comm (x0 j i)] at h1
    have h2 := hy i
    have h3 : |x0 j i| - 2 * A j ≤ |(y i : ℝ) / R| := by linarith
    rw [abs_div, abs_of_pos hR0, le_div_iff₀ hR0] at h3
    refine h3.trans ?_
    have h4 : (y i).natAbs ≤ supNorm y :=
      Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i)
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h4
  choose M hM1 hMb using hM
  have hbx := fun j => hbox d hd lam hlam K hK ρ hρ hρ0 hconc (x0 j) (A j) (hA j) (hfar j)
    (M j) (hM1 j)
  choose T hTs hT using hbx
  -- the exceptional sets
  set Tg : ℕ → Set (Site d → ℕ → Instr d) := fun R => {ins | ∃ n : ℕ, n < (R + 1) ^ d ∧
    ∃ x ∈ nbox (0 : Site d) (K * R),
      ¬ (arwModel d lam).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins x
        ≤ (⌊2 * (n : ℝ) * greenAt d (nbox (0 : Site d) (K * R)) 0 x + (R : ℝ) ^ 2⌋₊ : ℕ∞)}
    with hTg
  set Tf : ℕ → Set (Site d → ℕ → Instr d) := fun R => {ins | ∃ n : ℕ, n < (R + 1) ^ d ∧
    ∃ x, odoV d (nbox (0 : Site d) (K * R)) (Pi.single 0 n, ins) x = ⊤} with hTf
  have hTfs : ExpSmall (instrMeasure d lam) Tf := by
    refine ⟨1, one_pos, 0, fun R _ => ?_⟩
    have h : ∀ᵐ ins ∂instrMeasure d lam, ∀ n : ℕ, ∀ x,
        odoV d (nbox (0 : Site d) (K * R)) (Pi.single 0 n, ins) x ≠ ⊤ :=
      ae_all_iff.2 fun n => (hbf d (by omega) lam hlam _ _).mono fun ins h => h.2
    have h0 : instrMeasure d lam (Tf R) = 0 := by
      refine measure_mono_null (fun ins hins => ?_) (ae_iff.1 h)
      obtain ⟨n, _, x, hx⟩ := hins
      exact fun h => h n x hx
    rw [h0]
    exact zero_le
  set T' : ℕ → ℕ → Set (Site d → ℕ → Instr d) := fun m =>
    match m with
    | 0 => Tg
    | 1 => Tf
    | m + 2 => T m.unpair.1 m.unpair.2 with hT'
  refine ⟨T', fun m => ?_, fun R n ins hR hR1 hn hav => ?_⟩
  · match m with
    | 0 => exact hgb d hd lam hlam K hK
    | 1 => exact hTfs
    | m + 2 => exact hTs _ _
  have hav' : ∀ j i, ∀ᶠ k in atTop, ins k ∉ T j i (R k) := fun j i => by
    have h := hav (Nat.pair j i + 2)
    simp only [hT', Nat.unpair_pair] at h
    exact h
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hav 1)
  have hsh : StrictMono fun k => k0 + k := fun a b h => Nat.add_lt_add_left h k0
  -- the odometers and the occupation sums
  set F : ℕ → E d → ℝ := fun k x => interp (fun z => (((arwModel d lam).jumps
    (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k)) (ins k) z).toNat : ℝ)) (R k) x
      / (R k : ℝ) ^ 2 with hF
  set c : ℕ → Site d → ℝ := fun k y => if (arwModel d lam).occ (nbox (0 : Site d) (K * R k))
    (Pi.single 0 (n k)) (ins k) y then (1 : ℝ) else 0 with hcdef
  let P : ℕ → (ℕ → ℕ) → Prop := fun j g => ∃ U ηb : E d → ℝ,
    TendstoLocallyUniformlyOn (fun k => F (k0 + g k)) U atTop (boxE (x0 j) (A j)) ∧
    ContinuousOn U (boxE (x0 j) (A j)) ∧ (∀ x ∈ boxE (x0 j) (A j), 0 ≤ U x) ∧
    (∀ x ∈ boxE (x0 j) (A j), x ∉ openCube d K → U x = 0) ∧
    (∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ boxE (x0 j) (A j) →
      Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) (K * R (k0 + g k)),
        c (k0 + g k) y * φ (scaled (R (k0 + g k)) y)) / (R (k0 + g k) : ℝ) ^ d) atTop
        (𝓝 (∫ x, ηb x * φ x))) ∧
    ∀ᵐ x : E d, x ∈ boxE (x0 j) (A j) → ηb x = if 0 < U x then ρ else 0
  have hstep : ∀ j (f : ℕ → ℕ), StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧ P j (f ∘ g) := by
    intro j f hf
    have ht : Tendsto (fun k => k0 + f k) atTop atTop := (hsh.comp hf).tendsto_atTop
    obtain ⟨g, hg, U, ηb, h1, h2, h3, h4, _, _, h5, h6⟩ :=
      hT j (fun k => R (k0 + f k)) (fun k => n (k0 + f k)) (fun k => ins (k0 + f k))
        (hR.comp ht) (fun k => hR1 _) (fun i => ht.eventually (hav' j i))
        (fun k x h => hk0 (k0 + f k) (Nat.le_add_right _ _) ⟨n (k0 + f k), hn _, x, h⟩) (by
          filter_upwards [ht.eventually (hav 0)] with k hk y hy
          by_cases hyV : y ∈ nbox (0 : Site d) (K * R (k0 + f k))
          swap
          · have h0 : (arwModel d lam).jumps (nbox (0 : Site d) (K * R (k0 + f k)))
                (Pi.single 0 (n (k0 + f k))) (ins (k0 + f k)) y = 0 := by
              have h := odoV_eq_zero_of_notMem
                (Pi.single 0 (n (k0 + f k)), ins (k0 + f k)) hyV
              change (if odoV d _ _ y = ⊤ then ⊤ else (jumpsOut d _ y (odoV d _ _ y).toNat : ℕ∞)) = 0
              rw [h]
              simp [jumpsOut]
            rw [h0, ENat.toNat_zero, Nat.cast_zero]
            exact mul_nonneg (zero_le_one.trans (hM1 j)) (sq_nonneg _)
          have hle : (arwModel d lam).jumps (nbox (0 : Site d) (K * R (k0 + f k)))
              (Pi.single 0 (n (k0 + f k))) (ins (k0 + f k)) y
              ≤ (⌊2 * (n (k0 + f k) : ℝ) * greenAt d (nbox (0 : Site d) (K * R (k0 + f k))) 0 y
                + (R (k0 + f k) : ℝ) ^ 2⌋₊ : ℕ∞) := by
            by_contra h
            exact hk ⟨_, hn _, y, hyV, h⟩
          have hle' := ENat.toNat_le_of_le_natCast hle
          have hw := hMb j _ _ (hR1 _) (hn (k0 + f k)) y hy hyV
          refine (Nat.cast_le.2 hle').trans ?_
          rcases le_total 0 (2 * (n (k0 + f k) : ℝ)
              * greenAt d (nbox (0 : Site d) (K * R (k0 + f k))) 0 y + (R (k0 + f k) : ℝ) ^ 2)
            with h | h
          · exact (Nat.floor_le h).trans hw
          · rw [Nat.floor_of_nonpos h, Nat.cast_zero]
            exact mul_nonneg (zero_le_one.trans (hM1 j)) (sq_nonneg _))
    exact ⟨g, hg, U, ηb, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨δ, hδ, hP⟩ := exists_diagonal P hstep
  have hQ : ∀ j, P j δ := by
    intro j
    obtain ⟨f, τ, ⟨U, ηb, h1, h2, h3, h4, h5, h6⟩, hτ, he⟩ := hP j
    refine ⟨U, ηb, fun u hu x hx => ?_, h2, h3, h4, fun φ a b c' => ?_, h6⟩
    · obtain ⟨t, ht, h⟩ := h1 u hu x hx
      refine ⟨t, ht, ?_⟩
      filter_upwards [hτ.eventually h, he] with k hk hk'
      rwa [hk']
    · refine ((h5 φ a b c').comp hτ).congr' ?_
      filter_upwards [he] with k hk
      simp only [Function.comp_apply, hk]
  choose Uj ηj h1 h2 h3 h4 h5 h6 using hQ
  have hne : ∀ j, ∀ x ∈ boxE (x0 j) (A j), x ≠ 0 := by
    intro j x hx h0
    obtain ⟨i, hi⟩ := hfar j
    have h := hx i
    rw [h0] at h
    simp only [PiLp.zero_apply, zero_sub, abs_neg] at h
    linarith [hA j]
  choose J hJ using hcov
  set U : E d → ℝ := fun x => if h : x = 0 then 0 else Uj (J x h) x with hU
  have hUj : ∀ j, Set.EqOn (Uj j) U (boxE (x0 j) (A j)) := by
    intro j x hx
    have h0 := hne j x hx
    rw [hU]
    simp only [dite_eq_right h0]
    exact tendsto_nhds_unique ((h1 j).tendsto_at hx) ((h1 _).tendsto_at (hJ x h0))
  have hUc : ContinuousOn U {0}ᶜ := by
    intro x hx
    have h0 : x ≠ 0 := hx
    have hmem := (isOpen_boxE (x0 (J x h0)) (A (J x h0))).mem_nhds (hJ x h0)
    exact (((h2 _).congr (hUj _).symm).continuousAt hmem).continuousWithinAt
  have hUm : Measurable U := measurable_of_continuousOn_compl_singleton 0 hUc
  set ηb : E d → ℝ := fun x => if 0 < U x then ρ else 0 with hηb
  have hηm : Measurable ηb :=
    Measurable.ite (measurableSet_lt measurable_const hUm) measurable_const measurable_const
  have hη01 : ∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    simp only [hηb]
    split_ifs
    · exact hρ
    · exact ⟨le_rfl, zero_le_one⟩
  have hψ : StrictMono fun k => k0 + δ k := hsh.comp hδ
  refine ⟨fun k => k0 + δ k, hψ, U, ηb, hUc, fun x hx => ?_, fun x hx hxK => ?_, ?_, hηm, hη01,
    fun φ hφ hφc _ => ?_, ae_of_all _ fun x _ => rfl⟩
  · rw [← hUj _ (hJ x hx)]
    exact h3 _ x (hJ x hx)
  · rw [← hUj _ (hJ x hx)]
    exact h4 _ x (hJ x hx) hxK
  · intro u hu x hx
    have h0 : x ≠ 0 := hx
    obtain ⟨t, ht, h⟩ := ((h1 (J x h0)).congr_right (hUj _)) u hu x (hJ x h0)
    rw [(isOpen_boxE _ _).nhdsWithin_eq (hJ x h0)] at ht
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  refine tendsto_all_of_tendsto_off_zero (fun k => R (k0 + δ k)) (hR.comp hψ.tendsto_atTop)
    (fun k => nbox (0 : Site d) (K * R (k0 + δ k))) (fun k => c (k0 + δ k)) (fun k y => ?_)
    ηb hηm hη01 (fun g hg hgc hg0 => ?_) φ hφ hφc
  · simp only [hcdef]
    split_ifs <;> simp
  refine tendsto_off_zero (fun j => boxE (x0 j) (A j)) (fun j => isOpen_boxE _ _)
    (fun x hx => ⟨J x hx, hJ x hx⟩) _ _ (fun k y => scaled (R (k0 + δ k)) y)
    (fun k => (R (k0 + δ k) : ℝ) ^ d) ηb ηj hηm hη01 (fun j => ?_) h5 g hg hgc hg0
  filter_upwards [h6 j] with x hx h
  rw [hx h, hUj j h]

end ArwPoint
