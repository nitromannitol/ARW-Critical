/-
The geometry behind the statement that no particle crosses an annulus: a path of jumps which
climbs through the annulus contains a segment inside it, and if the killed odometer is small
there, this segment is a long empty path.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-- Two lattice points which are close in every coordinate are close. -/
lemma norm_toE_le {x y : Site d} {H : ℕ} (h : ∀ i, |x i - y i| ≤ (H : ℤ)) :
    ‖toE d x - toE d y‖ ≤ (d : ℝ) * H := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : toE 0 x - toE 0 y = 0 := Subsingleton.elim _ _
    simp [this]
  have h1 : ∑ i, ‖(toE d x - toE d y) i‖ ^ 2 ≤ ∑ _i : Fin d, (H : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : |(x i : ℝ) - y i| ≤ H := by exact_mod_cast h i
    have h3 : (toE d x - toE d y) i = (x i : ℝ) - y i := by simp [toE]
    rw [h3, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- A coordinate of a lattice point is at most its norm. -/
lemma abs_apply_le_norm (x : Site d) (i : Fin d) : |(x i : ℝ)| ≤ ‖toE d x‖ := by
  have h := PiLp.norm_apply_le (toE d x) i
  simpa [toE, Real.norm_eq_abs] using h

/-- Adjacent lattice points are at distance at most one. -/
lemma norm_toE_adj {x y : Site d} (h : Adj x y) : ‖toE d x - toE d y‖ ≤ 1 := by
  unfold Adj at h
  have h1 : ∀ i, ((x i - y i).natAbs : ℕ) ≤ 1 := fun i =>
    h ▸ Finset.single_le_sum (f := fun k => (x k - y k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h2 : ∀ i, ‖(toE d x - toE d y) i‖ ^ 2 = ((x i - y i).natAbs : ℝ) := by
    intro i
    have h3 : (toE d x - toE d y) i = ((x i - y i : ℤ) : ℝ) := by simp [toE]
    have h4 : |((x i - y i : ℤ) : ℝ)| = ((x i - y i).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h3, Real.norm_eq_abs, h4]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h1 i) with h5 | h5 <;> simp [h5]
  rw [EuclideanSpace.norm_eq, Finset.sum_congr rfl fun i _ => h2 i, ← Nat.cast_sum, h,
    Nat.cast_one, Real.sqrt_one]

/-- A chain which starts below the level `A` and ends above the level `B`, with steps of `f` at
most `1`, contains a chain from the level `A` to the level `B` which stays between them. -/
lemma exists_crossing {α : Type*} {r : α → α → Prop} (f : α → ℝ)
    (hr : ∀ a b, r a b → f b ≤ f a + 1) {Γ : List α} (hΓ : Γ.IsChain r) {a z : α}
    (ha : Γ.head? = some a) (hz : Γ.getLast? = some z) {A B : ℝ} (haA : f a < A) (hAB : A + 1 < B)
    (hzB : B ≤ f z) :
    ∃ (Δ : List α) (x0 xe : α), Δ.IsChain r ∧ Δ.head? = some x0 ∧ Δ.getLast? = some xe ∧
      f x0 ≤ A + 1 ∧ B ≤ f xe ∧ (∀ x ∈ Δ, x ∈ Γ ∧ A ≤ f x ∧ f x < B + 1) := by
  have hlen : 0 < Γ.length := by
    cases Γ with
    | nil => simp at ha
    | cons b l => simp
  have h0 : Γ[0] = a := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at ha
    exact Option.some.inj ha
  have hex : ∃ i, ∃ h : i < Γ.length, B ≤ f Γ[i] := by
    refine ⟨Γ.length - 1, by omega, ?_⟩
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
    rwa [Option.some.inj hz]
  set j := Nat.find hex with hj
  obtain ⟨hjl, hjB⟩ := Nat.find_spec hex
  have hbelow : ∀ k (hk : k < Γ.length), k < j → f Γ[k] < B := fun k hk hkj =>
    lt_of_not_ge fun h => Nat.find_min hex hkj ⟨hk, h⟩
  let P : ℕ → Prop := fun k => ∃ h : k < Γ.length, f Γ[k] < A
  have hP0 : P 0 := ⟨hlen, h0 ▸ haA⟩
  set i := Nat.findGreatest P j with hi
  obtain ⟨hil, hiA⟩ : P i := Nat.findGreatest_spec (Nat.zero_le j) hP0
  have hij : i < j := by
    refine lt_of_le_of_ne (Nat.findGreatest_le j) fun h => ?_
    have : Γ[i] = Γ[j] := by simp only [h]
    rw [this] at hiA
    linarith
  have habove : ∀ k (hk : k < Γ.length), i < k → k ≤ j → A ≤ f Γ[k] := fun k hk h1 h2 =>
    le_of_not_gt fun h => Nat.findGreatest_is_greatest h1 h2 ⟨hk, h⟩
  have hstep : ∀ k (hk : k + 1 < Γ.length), f Γ[k + 1] ≤ f (Γ[k]'(by omega)) + 1 :=
    fun k hk => hr _ _ (List.isChain_iff_getElem.1 hΓ k hk)
  set Δ := (Γ.take (j + 1)).drop (i + 1) with hΔ
  have hΔl : Δ.length = j - i := by
    rw [hΔ, List.length_drop, List.length_take]
    omega
  have hΔg : ∀ k (hk : k < Δ.length), Δ[k] = Γ[i + 1 + k]'(by omega) := by
    intro k hk
    simp only [hΔ, List.getElem_drop, List.getElem_take]
  have hΔ0 : 0 < Δ.length := by omega
  refine ⟨Δ, Γ[i + 1]'(by omega), Γ[j], (hΓ.take _).drop _, ?_, ?_, ?_, hjB, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hΔ0, hΔg 0 hΔ0]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hΔg _ (by omega)]
    congr 2
    omega
  · have := hstep i (by omega)
    linarith
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [hΔg k hk]
    have hkl : i + 1 + k < Γ.length := by omega
    refine ⟨List.getElem_mem hkl, habove _ hkl (by omega) (by omega), ?_⟩
    rcases lt_or_eq_of_le (show i + 1 + k ≤ j by omega) with h | h
    · have := hbelow _ hkl h
      linarith
    · have hj1 : i + k + 1 < Γ.length := by omega
      have h1 := hstep (i + k) hj1
      have h2 := hbelow (i + k) (by omega) (by omega)
      have h3 : Γ[i + 1 + k] = Γ[i + k + 1] := by
        congr 1
        omega
      rw [h3]
      linarith

/-- The killed jumps grow with the set. -/
lemma jumps_le_of_subset [NeZero d] (lam : ℝ) {Q V : Finset (Site d)} (hQV : Q ⊆ V)
    (h : Site d → ℕ) (ins : Site d → ℕ → Instr d) (x : Site d) (hfin : odoV d V (h, ins) x ≠ ⊤) :
    (arwModel d lam).jumps Q h ins x ≤ (arwModel d lam).jumps V h ins x := by
  have hle : odoV d Q (h, ins) x ≤ odoV d V (h, ins) x :=
    iSup₂_le fun l (hl : Legal d Q (h, ins) l) =>
      le_iSup₂ (f := fun (l : List (Site d)) (_ : Legal d V (h, ins) l) => (l.count x : ℕ∞)) l
        fun k hk => ⟨hQV (hl k hk).1, (hl k hk).2⟩
  have hQ : odoV d Q (h, ins) x ≠ ⊤ := ne_top_of_le_ne_top hfin hle
  change (if odoV d Q (h, ins) x = ⊤ then ⊤
      else (jumpsOut d (h, ins) x (odoV d Q (h, ins) x).toNat : ℕ∞))
    ≤ (if odoV d V (h, ins) x = ⊤ then ⊤
      else (jumpsOut d (h, ins) x (odoV d V (h, ins) x).toNat : ℕ∞))
  rw [ite_eq_right hQ, ite_eq_right hfin, Nat.cast_le]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_mono (ENat.toNat_le_toNat hle hfin)))

/-- A particle which reaches the far side of an annulus, through which the killed jumps are
small, has a path there which is a long empty path. -/
lemma longEmptyPath_of_reaches [NeZero d] (hPO : PathOut) (lam : ℝ) (hlam : 0 < lam)
    (V : Finset (Site d)) (n : ℕ) (ins : Site d → ℕ → Instr d)
    (hfin : ∀ x, odoV d V (Pi.single 0 n, ins) x ≠ ⊤) (θ : ℝ) (H l : ℕ) (r w R : ℝ)
    (hr : 0 < r) (hR : 0 < R) (hwR : 2 ≤ w * R) (hH : (d : ℝ) * H ≤ w * R / 2)
    (hl : (d : ℝ) * l ≤ w * R / 4)
    (hV : ∀ z : Site d, r * R ≤ ‖toE d z‖ → ‖toE d z‖ ≤ (r + 3 * w) * R → z ∈ V)
    (hsm : ∀ z : Site d, r * R ≤ ‖toE d z‖ → ‖toE d z‖ ≤ (r + 3 * w) * R →
      (arwModel d lam).jumps V (Pi.single 0 n) ins z ≤ (⌊θ * (H : ℝ) ^ 2⌋₊ : ℕ∞))
    (y : Site d) (hy : (r + 3 * w) * R ≤ ‖toE d y‖)
    (hpart : 0 < partCount d (Pi.single 0 n, ins)
          (fun z => (odoV d V (Pi.single 0 n, ins) z).toNat) y
        ∨ 1 ≤ (arwModel d lam).jumps V (Pi.single 0 n) ins y) :
    ∃ x0 ∈ V, LongEmptyPath (arwModel d lam) θ H l x0 ins := by
  have hz0 : ‖toE d (0 : Site d)‖ = 0 := by
    have : toE d (0 : Site d) = 0 := by
      ext i
      simp [toE]
    rw [this, norm_zero]
  have hrR : 0 < r * R := mul_pos hr hR
  have hr3 : (r + 3 * w) * R = r * R + 3 * (w * R) := by ring
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [hz0] at hy
    linarith
  obtain ⟨Γ, hΓ, hhead, hlast, hjumps⟩ := hPO d lam hlam V n ins hfin y hy0 hpart
  -- the part of the path inside the annulus
  obtain ⟨Δ, x0, xe, hΔ, hΔh, hΔl, hx0, hxe, hmem⟩ := exists_crossing
    (r := Adj) (fun x => ‖toE d x‖)
    (fun p q hpq => by
      have h1 := norm_toE_adj hpq
      rw [norm_sub_rev] at h1
      linarith [norm_sub_norm_le (toE d q) (toE d p)])
    hΓ hhead hlast (A := r * R + w * R) (B := r * R + 2 * (w * R))
    (by
      rw [hz0]
      linarith)
    (by linarith) (by linarith)
  have hx0Δ : x0 ∈ Δ := List.mem_of_head? hΔh
  -- the sites near the path lie in the annulus
  have hnear : ∀ z ∈ nearPath H Δ, r * R ≤ ‖toE d z‖ ∧ ‖toE d z‖ ≤ (r + 3 * w) * R := by
    rintro z ⟨x, hx, hz⟩
    obtain ⟨-, hx1, hx2⟩ := hmem x hx
    have h : ‖toE d z - toE d x‖ ≤ (d : ℝ) * H := by
      refine norm_toE_le fun i => ?_
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz i)
      rw [abs_le]
      omega
    have h1 := norm_sub_norm_le (toE d z) (toE d x)
    have h2 := norm_sub_norm_le (toE d x) (toE d z)
    rw [norm_sub_rev] at h2
    constructor <;> linarith
  have hnearV : ∀ z ∈ nearPath H Δ, z ∈ V := fun z hz => hV z (hnear z hz).1 (hnear z hz).2
  refine ⟨x0, hnearV x0 ⟨x0, hx0Δ, ?_⟩, ?_⟩
  · exact Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨by omega, by omega⟩
  refine ⟨(V : Set (Site d)), Pi.single 0 n, Δ, xe, hΔ, hΔh, hΔl, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have h1 : ‖toE d xe - toE d x0‖ ≤ (d : ℝ) * l := norm_toE_le fun i => (h i).le
    have h2 := norm_sub_norm_le (toE d xe) (toE d x0)
    linarith
  · intro x hx
    obtain ⟨hxΓ, -, hx2⟩ := hmem x hx
    have hxy : x ≠ y := by
      rintro rfl
      linarith
    refine (hjumps x hxΓ hxy).trans ?_
    exact le_iSup₂ (f := fun (Q : Finset (Site d)) (_ : (Q : Set (Site d)) ⊆ (V : Set (Site d)))
      => (arwModel d lam).jumps Q (Pi.single 0 n) ins x) V subset_rfl
  · intro z hz
    refine ⟨hnearV z hz, Pi.single_eq_of_ne (fun h => ?_) _⟩
    have := (hnear z hz).1
    rw [h, hz0] at this
    linarith
  · intro z hz
    refine iSup₂_le fun Q hQ => ?_
    exact (jumps_le_of_subset lam (Finset.coe_subset.1 hQ) _ ins z (hfin z)).trans
      (hsm z (hnear z hz).1 (hnear z hz).2)

end ArwPoint
