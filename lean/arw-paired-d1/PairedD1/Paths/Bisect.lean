import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import PairedD1.Paths.InTree

/-!
The local bound (`paths:eq:local`, lines 1072-1083): the cut inputs are bracketed along the
bisection tree by testing the responses of the two halves, with the macroscopic estimate on the
long intervals and the microscopic one on the short intervals.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

lemma BisectPiece_resp (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    resp lam θ ω u m a c = respS (balanced (lam.rho) θ) ω u m a c := by
  unfold resp respS outS
  split_ifs <;> rfl

lemma BisectPiece_count (s : ℤ → Bool) (l : ℤ) :
    ArwStacks.count s {true} l + ArwStacks.count s {false} l = l := by
  have key : ∀ (T : Finset ℤ) (f : ℤ → ℤ), (∀ k, f k = 1) → ∑ k ∈ T, f k = T.card := by
    intro T f hf
    simp [hf]
  unfold ArwStacks.count
  rw [sub_add_sub_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    key, key, Int.card_Ioc, Int.card_Ioc]
  · omega
  all_goals
    intro k
    cases hk : s k <;> simp

lemma BisectPiece_fst (g : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) (hm : 0 < m) :
    (outS g ω u m a c).1 = cutL g ω u m a c 0 := by
  simp [outS, cutL, hm]

lemma BisectPiece_snd (g : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) (hm : 0 < m) :
    (outS g ω u m a c).2 = cutR g ω u m a c m := by
  unfold outS cutR
  rw [dite_eq_left hm, ite_eq_right (Nat.pos_iff_ne_zero.1 hm),
    dite_eq_left (Nat.sub_lt hm Nat.one_pos)]

/-- Testing a nonincreasing response of a part of length `k` at two integers around the value
that solves the affine equation brackets the actual input. -/
lemma BisectPiece_bracket (f : ℤ → ℝ) (hf : Antitone f) (α γ z : ℤ) (k m : ℕ) (hkm : k ≤ m)
    (Ek Em M : ℝ) (hEk : 0 ≤ Ek) (hEm : 0 ≤ Em) (hα : |(α : ℝ)| ≤ M) (hγ : |(γ : ℝ)| ≤ M)
    (hz : |f z - ((α : ℝ) - γ) / (m + 1)| ≤ Em)
    (htest : ∀ x : ℤ, |(x : ℝ)| ≤ M + (k + 1) * (Em + Ek + 1) + 1 →
      |f x - ((α : ℝ) - x) / (k + 1)| ≤ Ek) :
    |(z : ℝ)| ≤ M + (k + 1) * (Em + Ek + 1) + 1 := by
  set r : ℝ := ((k : ℝ) + 1) / (m + 1) with hr
  set zs : ℝ := (α : ℝ) - r * ((α : ℝ) - γ) with hzs
  set W : ℝ := ((k : ℝ) + 1) * (Em + Ek + 1) with hW
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one hm0]
    have : (k : ℝ) ≤ m := by exact_mod_cast hkm
    linarith
  have hW0 : 0 ≤ W := mul_nonneg hk0.le (by linarith)
  have hzsM : |zs| ≤ M := by
    have h1 : zs = (1 - r) * α + r * γ := by rw [hzs]; ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr1), abs_of_nonneg hr0]
    have h2 := mul_le_mul_of_nonneg_left hα (sub_nonneg.2 hr1)
    have h3 := mul_le_mul_of_nonneg_left hγ hr0
    linarith
  have hzs' := abs_le.1 hzsM
  have hmid : ((α : ℝ) - zs) / (k + 1) = ((α : ℝ) - γ) / (m + 1) := by
    have h1 : (α : ℝ) - zs = r * ((α : ℝ) - γ) := by rw [hzs]; ring
    rw [h1, hr]
    field_simp
  have hWk : W / ((k : ℝ) + 1) = Em + Ek + 1 := by
    rw [hW, mul_div_cancel_left₀ _ hk0.ne']
  have hz' := abs_le.1 hz
  have hup : z ≤ ⌈zs + W⌉ := by
    by_contra hcon
    have h1 := hf (le_of_lt (not_le.1 hcon))
    have h2 := Int.le_ceil (zs + W)
    have h3 := Int.ceil_lt_add_one (zs + W)
    have h4 := abs_le.1 (htest ⌈zs + W⌉ (abs_le.2 ⟨by linarith, by linarith⟩))
    have h5 : ((α : ℝ) - ⌈zs + W⌉) / (k + 1) ≤ ((α : ℝ) - γ) / (m + 1) - (Em + Ek + 1) := by
      rw [← hmid, ← hWk, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hk0.le
    linarith
  have hlo : ⌊zs - W⌋ ≤ z := by
    by_contra hcon
    have h1 := hf (le_of_lt (not_le.1 hcon))
    have h2 := Int.floor_le (zs - W)
    have h3 := Int.lt_floor_add_one (zs - W)
    have h4 := abs_le.1 (htest ⌊zs - W⌋ (abs_le.2 ⟨by linarith, by linarith⟩))
    have h5 : ((α : ℝ) - γ) / (m + 1) + (Em + Ek + 1) ≤ ((α : ℝ) - ⌊zs - W⌋) / (k + 1) := by
      rw [← hmid, ← hWk, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hk0.le
    linarith
  have h1 : (z : ℝ) ≤ ⌈zs + W⌉ := by exact_mod_cast hup
  have h2 : (⌊zs - W⌋ : ℝ) ≤ z := by exact_mod_cast hlo
  have h3 := Int.ceil_lt_add_one (zs + W)
  have h4 := Int.lt_floor_add_one (zs - W)
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma BisectPiece_pos {n lev u m : ℕ} (h : InTree n lev u m) (hn : 1 ≤ n) : 1 ≤ m := by
  induction h <;> omega

/-- Every site is a leaf. -/
lemma BisectPiece_leaf (N i : ℕ) (hi : i < N) : ∃ lev, InTree N lev i 1 := by
  have key : ∀ m lev u, InTree N lev u m → u ≤ i → i < u + m → ∃ lev', InTree N lev' i 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro lev u h h1 h2
      rcases lt_or_ge m 2 with hm | hm
      · have e1 : m = 1 := by omega
        have e2 : u = i := by omega
        exact ⟨lev, e1 ▸ e2 ▸ h⟩
      · rcases lt_or_ge i (u + m / 2) with hh | hh
        · exact ih (m / 2) (by omega) _ _ (InTree.left h hm) h1 hh
        · exact ih (m - m / 2) (by omega) _ _ (InTree.right h hm) hh (by omega)
  exact key N 0 0 InTree.root (Nat.zero_le _) (by omega)

/-- The bracketing along the tree. -/
lemma BisectPiece_det (hRes : Restriction) (hMono : MonoInputs) (ω : LineEnv) (hω : GoodEnv ω)
    (g : ℤ → ℤ) (N : ℕ) (_hN : 1 ≤ N) (a c : ℤ) (E : ℕ → ℕ → ℝ) (bnd : ℕ → ℝ) (T : ℝ)
    (hE : ∀ lev u m, InTree N lev u m → 0 ≤ E lev m)
    (hres : ∀ lev u m, InTree N lev u m → ∀ x y : ℤ, |(x : ℝ)| ≤ T → |(y : ℝ)| ≤ T →
      |(respS g ω u m x y).1 - ((x : ℝ) - y) / (m + 1)| ≤ E lev m ∧
        |(respS g ω u m x y).2 - ((y : ℝ) - x) / (m + 1)| ≤ E lev m)
    (hstep : ∀ lev u m u' m', InTree N lev u m → 2 ≤ m → InTree N (lev + 1) u' m' →
      (m' = m / 2 ∨ m' = m - m / 2) →
      bnd lev + ((m' : ℝ) + 1) * (E lev m + E (lev + 1) m' + 1) + 1 ≤ bnd (lev + 1))
    (hbox : ∀ lev u m, InTree N lev u m → bnd lev + 2 ≤ T)
    (ha : |(a : ℝ)| ≤ bnd 0) (hc : |(c : ℝ)| ≤ bnd 0) :
    ∀ lev u m, InTree N lev u m →
      |(cutR g ω 0 N a c u : ℝ)| ≤ bnd lev ∧ |(cutL g ω 0 N a c (u + m) : ℝ)| ≤ bnd lev := by
  have hnode : ∀ u m : ℕ, u + m ≤ N →
      outS g ω u m (cutR g ω 0 N a c u) (cutL g ω 0 N a c (u + m))
        = (cutL g ω 0 N a c u, cutR g ω 0 N a c (u + m)) := by
    intro u m h
    have := hRes ω hω g 0 N a c u (u + m) (Nat.le_add_right _ _) h
    rwa [Nat.add_sub_cancel_left, zero_add] at this
  -- the two halves of a node
  have hsplit : ∀ lev u m, InTree N lev u m → 2 ≤ m →
      |(cutR g ω 0 N a c u : ℝ)| ≤ bnd lev → |(cutL g ω 0 N a c (u + m) : ℝ)| ≤ bnd lev →
      (|(cutR g ω 0 N a c u : ℝ)| ≤ bnd (lev + 1) ∧
        |(cutL g ω 0 N a c (u + m / 2) : ℝ)| ≤ bnd (lev + 1)) ∧
      (|(cutR g ω 0 N a c (u + m / 2) : ℝ)| ≤ bnd (lev + 1) ∧
        |(cutL g ω 0 N a c (u + m) : ℝ)| ≤ bnd (lev + 1)) := by
    intro lev u m h hm hα hγ
    have huN := Lib_InTree_add_le h
    set k := m / 2 with hk
    set l := m - m / 2 with hl
    have hk0 : 0 < k := by omega
    have hl0 : 0 < l := by omega
    have hkl : k + l = m := by omega
    set α := cutR g ω 0 N a c u with hαd
    set γ := cutL g ω 0 N a c (u + m) with hγd
    set z := cutL g ω 0 N a c (u + k) with hzd
    set w := cutR g ω 0 N a c (u + k) with hwd
    have hL : InTree N (lev + 1) u k := InTree.left h hm
    have hR : InTree N (lev + 1) (u + k) l := InTree.right h hm
    have hEm := hE lev u m h
    have hEk := hE (lev + 1) u k hL
    have hEl := hE (lev + 1) (u + k) l hR
    have hbT := hbox lev u m h
    have hsk := hstep lev u m u k h hm hL (Or.inl rfl)
    have hsl := hstep lev u m (u + k) l h hm hR (Or.inr rfl)
    have hbT' := hbox (lev + 1) u k hL
    have hWk : 0 ≤ ((k : ℝ) + 1) * (E lev m + E (lev + 1) k + 1) :=
      mul_nonneg (by positivity) (by linarith)
    have hWl : 0 ≤ ((l : ℝ) + 1) * (E lev m + E (lev + 1) l + 1) :=
      mul_nonneg (by positivity) (by linarith)
    have hαT : |(α : ℝ)| ≤ T := by linarith
    have hγT : |(γ : ℝ)| ≤ T := by linarith
    have hact := hres lev u m h α γ hαT hγT
    have hout := hnode u m huN
    rw [← hαd, ← hγd] at hout
    have houtL := hnode u k (by omega)
    rw [← hαd, ← hzd, ← hwd] at houtL
    have houtR := hnode (u + k) l (by omega)
    have hukl : u + k + l = u + m := by omega
    rw [hukl, ← hwd, ← hγd, ← hzd] at houtR
    refine ⟨⟨by linarith, ?_⟩, ⟨?_, by linarith⟩⟩
    · set f : ℤ → ℝ := fun x => (((α - (outS g ω u k α x).1 : ℤ)) : ℝ) with hf
      have hanti : Antitone f := by
        intro x y hxy
        have h1 := (hMono ω hω g u k α α x y le_rfl hxy 0 (Nat.zero_le _)).2
        rw [← BisectPiece_fst g ω u k α x hk0, ← BisectPiece_fst g ω u k α y hk0] at h1
        simp only [hf]
        exact_mod_cast (by omega : α - (outS g ω u k α y).1 ≤ α - (outS g ω u k α x).1)
      have hfz : f z = (respS g ω u m α γ).1 := by
        simp only [hf, respS, hout, houtL]
      have := BisectPiece_bracket f hanti α γ z k m (by omega) (E (lev + 1) k) (E lev m)
        (bnd lev) hEk hEm hα hγ (by rw [hfz]; exact hact.1) (fun x hx => by
          have hxT : |(x : ℝ)| ≤ T := by linarith
          exact (hres (lev + 1) u k hL α x hαT hxT).1)
      linarith
    · set f : ℤ → ℝ := fun x => (((γ - (outS g ω (u + k : ℕ) l x γ).2 : ℤ)) : ℝ) with hf
      have hanti : Antitone f := by
        intro x y hxy
        have h1 := (hMono ω hω g (u + k : ℕ) l x y γ γ hxy le_rfl l le_rfl).1
        rw [← BisectPiece_snd g ω _ l x γ hl0, ← BisectPiece_snd g ω _ l y γ hl0] at h1
        simp only [hf]
        exact_mod_cast (by omega : γ - (outS g ω (u + k : ℕ) l y γ).2
          ≤ γ - (outS g ω (u + k : ℕ) l x γ).2)
      have hfz : f w = (respS g ω u m α γ).2 := by
        simp only [hf, respS, hout, houtR]
      have := BisectPiece_bracket f hanti γ α w l m (by omega) (E (lev + 1) l) (E lev m)
        (bnd lev) hEl hEm hγ hα (by rw [hfz]; exact hact.2) (fun x hx => by
          have hxT : |(x : ℝ)| ≤ T := by
            have := hbox (lev + 1) (u + k) l hR
            linarith
          exact (hres (lev + 1) (u + k) l hR x γ hxT hγT).2)
      linarith
  intro lev u m h
  induction h with
  | root =>
    have h1 : cutR g ω 0 N a c 0 = a := by simp [cutR]
    have h2 : cutL g ω 0 N a c (0 + N) = c := by simp [cutL]
    rw [h1, h2]
    exact ⟨ha, hc⟩
  | left h hm ih =>
    exact (hsplit _ _ _ h hm ih.1 ih.2).1
  | @right lev u m h hm ih =>
    have h1 := (hsplit _ _ _ h hm ih.1 ih.2).2
    have h2 : u + m / 2 + (m - m / 2) = u + m := by omega
    rw [h2]
    exact h1

/-- A short interval below a short part: the error times the length of the part. -/
lemma BisectPiece_micro (Cm t' X N : ℝ) (m' p : ℕ) (hC : 0 ≤ Cm) (ht : 0 ≤ t') (hX : 0 ≤ X)
    (hN : 1 ≤ N) (hm' : (m' : ℝ) ≤ N ^ (4 / 5 : ℝ)) (hp : m' ≤ p)
    (hp3 : (p : ℝ) ≤ 3 * N ^ (4 / 5 : ℝ)) :
    ((m' : ℝ) + 1) * (Cm * ((p : ℝ) ^ (3 / 5 : ℝ) * t' + Real.sqrt (t' * X / (p + 1)) + t'))
      ≤ Cm * (8 * N ^ (32 / 25 : ℝ) * t' + Real.sqrt (2 * t' * X * N ^ (4 / 5 : ℝ))) := by
  have hN0 : 0 < N := by linarith
  have h45 : 1 ≤ N ^ (4 / 5 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h1225 : 1 ≤ N ^ (12 / 25 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have hm1 : (m' : ℝ) + 1 ≤ 2 * N ^ (4 / 5 : ℝ) := by linarith
  have hp35 : (p : ℝ) ^ (3 / 5 : ℝ) ≤ 3 * N ^ (12 / 25 : ℝ) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hp3 (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le]
    have h3 : (3 : ℝ) ^ (3 / 5 : ℝ) ≤ 3 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by norm_num : (3 / 5 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have h4 : (4 / 5 : ℝ) * (3 / 5) = 12 / 25 := by norm_num
    rw [h4]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hN0.le _)
  have hA : ((m' : ℝ) + 1) * ((p : ℝ) ^ (3 / 5 : ℝ) * t' + t')
      ≤ 8 * N ^ (32 / 25 : ℝ) * t' := by
    have h1 : (p : ℝ) ^ (3 / 5 : ℝ) + 1 ≤ 4 * N ^ (12 / 25 : ℝ) := by linarith
    have h2 := mul_le_mul hm1 h1
      (by have := Real.rpow_nonneg (Nat.cast_nonneg p) (3 / 5 : ℝ); linarith)
      (by linarith)
    have h3 : N ^ (4 / 5 : ℝ) * N ^ (12 / 25 : ℝ) = N ^ (32 / 25 : ℝ) := by
      rw [← Real.rpow_add hN0]
      norm_num
    have h4 := mul_le_mul_of_nonneg_right h2 ht
    rw [← h3]
    linarith only [h4]
  have hB : ((m' : ℝ) + 1) * Real.sqrt (t' * X / (p + 1))
      ≤ Real.sqrt (2 * t' * X * N ^ (4 / 5 : ℝ)) := by
    have hm0 : (0 : ℝ) ≤ (m' : ℝ) + 1 := by positivity
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg ht hX) (by positivity))]
    have h1 : ((m' : ℝ) + 1) ^ 2 / (p + 1) ≤ 2 * N ^ (4 / 5 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : (m' : ℝ) + 1 ≤ (p : ℝ) + 1 := by
        have : (m' : ℝ) ≤ p := by exact_mod_cast hp
        linarith
      rw [sq]
      exact mul_le_mul hm1 h2 hm0 (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg ht hX)
    have h4 : ((m' : ℝ) + 1) ^ 2 * (t' * X / (p + 1))
        = ((m' : ℝ) + 1) ^ 2 / (p + 1) * (t' * X) := by ring
    linarith only [h3, h4]
  have h := mul_le_mul_of_nonneg_left (add_le_add hA hB) hC
  linarith only [h]

set_option maxHeartbeats 2000000 in
theorem BisectPiece_holds (𝓜 : Set Model) : BisectPiece 𝓜 := by
  intro hMacro hMicro hRes hGood hMono lam b B κ q S hS hRate hB
  have hlam := hS.lam_mem
  have hb := hS.b_pos
  have hB0 : 0 < B := lt_of_lt_of_le hb hS.b_le
  obtain ⟨CM, hCM, hmac⟩ := hMacro lam b B κ q S hS hRate hB
  obtain ⟨Cμ, hCμ, hmic⟩ := hMicro lam hlam
  set K : ℝ := 4 * CM + 4 with hK
  have hK0 : 0 ≤ K := by linarith
  set s : ℝ := 9 * K + 4 with hs
  set A : ℝ := s ^ 2 with hA
  have hs4 : 4 ≤ s := by linarith
  have hA16 : 16 ≤ A := by
    have := mul_le_mul hs4 hs4 (by norm_num) (by linarith)
    rw [hA, sq]
    linarith
  refine ⟨max CM (8 * A + 5), lt_of_lt_of_le hCM (le_max_left _ _), ?_⟩
  intro l hl n' hn' h t hh ht θ ε hε
  set x : ℝ := h + t with hx
  have hx2 : 2 ≤ x := by linarith
  set H : ℝ := A * x with hH
  have hH1 : 1 ≤ H := by
    have := mul_le_mul (show (1 : ℝ) ≤ A by linarith) (show (1 : ℝ) ≤ x by linarith)
      zero_le_one (by linarith)
    linarith
  set L : ℝ := Real.log (2 + H) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hHbig : h + K * (2 * t + 2 * L + 4) + 2 ≤ H := by
    have hlogA : Real.log A ≤ 2 * s := by
      rw [hA, Real.log_pow]
      have := Real.log_le_self (show 0 ≤ s by linarith)
      push_cast
      linarith
    have hLb : L ≤ 2 * s + x + 1 := by
      have h1 : 2 + H ≤ A * (2 + x) := by
        rw [hH]
        linarith only [hA16]
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by linarith : A ≠ 0) (by linarith : 2 + x ≠ 0)] at h2
      have h3 := Real.log_le_sub_one_of_pos (show 0 < 2 + x by linarith)
      linarith
    have h4 : K * (2 * t + 2 * L + 4) ≤ K * (4 * x + 4 * s + 6) :=
      mul_le_mul_of_nonneg_left (by linarith) hK0
    have h5 : K * (4 * x + 4 * s + 6) ≤ K * (x * (7 + 2 * s)) := by
      refine mul_le_mul_of_nonneg_left ?_ hK0
      have := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ 2 * s by linarith)
      linarith only [this, hx2]
    have h6 : 2 + K * (7 + 2 * s) ≤ A := by
      have h7 : s * s = 9 * K * s + 4 * s := by
        conv_lhs => arg 1; rw [hs]
        ring
      have h8 := mul_le_mul_of_nonneg_left (show 1 ≤ s by linarith)
        (show 0 ≤ 7 * K by linarith)
      rw [hA, sq]
      linarith only [h8, hs4, h7]
    have h9 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ x by linarith)
    rw [hH]
    linarith only [h4, h5, h9, hh, ht, hx]
  -- the constants of the eventual estimates
  set c1 : ℝ := (min 1 (l / 2)) ^ B with hc1
  have hmin0 : 0 < min 1 (l / 2) := lt_min one_pos (by linarith)
  have hc10 : 0 < c1 := Real.rpow_pos_of_pos hmin0 _
  have hc11 : c1 ≤ 1 := Real.rpow_le_one hmin0.le (min_le_left _ _) hB0.le
  set c2 : ℝ := c1 / (2 * l) ^ (2 / 5 : ℝ) with hc2
  have hc20 : 0 < c2 := div_pos hc10 (Real.rpow_pos_of_pos (by linarith) _)
  set c4 : ℝ := max 1 (2 * l) * (2 / l) with hc4
  have hc40 : 0 < c4 := mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (div_pos two_pos hl)
  set w0 : ℝ := t + L + 3 with hw0
  set τ : ℝ := t + 10 with hτ
  set K0 : ℝ := 12 * (CM * w0 + 1) + 96 * Cμ * τ + 4608 * Cμ ^ 2 * τ * H + 12 with hK0d
  have hK00 : 0 < K0 := by
    have h1 : 0 ≤ CM * w0 := mul_nonneg hCM.le (by linarith)
    have h2 : 0 ≤ 96 * Cμ * τ := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ 4608 * Cμ ^ 2 * τ * H :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith
  have hlog : ∀ᶠ y : ℝ in atTop, K0 * (1 + Real.log y) ^ 3 ≤ min 1 c2 * y ^ (1 / 25 : ℝ) := by
    have h1 := isLittleO_log_rpow_rpow_atTop (3 : ℝ) (show (0 : ℝ) < 1 / 25 by norm_num)
    have h2 : (0 : ℝ) < min 1 c2 / (8 * K0) :=
      div_pos (lt_min one_pos hc20) (by linarith)
    filter_upwards [h1.bound h2, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (0 : ℝ)] with y hy hy1 hy0
    have h3 : Real.log y ^ (3 : ℝ) = Real.log y ^ 3 := by
      exact_mod_cast Real.rpow_natCast (Real.log y) 3
    rw [h3, Real.norm_of_nonneg (pow_nonneg (by linarith) 3),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0 _)] at hy
    have h4 : (1 + Real.log y) ^ 3 ≤ 8 * Real.log y ^ 3 := by
      have := pow_le_pow_left₀ (by linarith) (show 1 + Real.log y ≤ 2 * Real.log y by linarith) 3
      rw [mul_pow] at this
      linarith
    have h5 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 8 * K0 by linarith)
    have h6 : 8 * K0 * (min 1 c2 / (8 * K0) * y ^ (1 / 25 : ℝ))
        = min 1 c2 * y ^ (1 / 25 : ℝ) := by
      field_simp
    have h7 := mul_le_mul_of_nonneg_left h4 hK00.le
    linarith
  set Cp : ℝ := 100 * Cμ * H ^ 2 * c4 ^ 2 with hCp
  have hsmall : ∀ᶠ y : ℝ in atTop, Cp * (y ^ 3)⁻¹ ≤ ε / 2 := by
    have h1 : Tendsto (fun y : ℝ => Cp * (y ^ 3)⁻¹) atTop (𝓝 (Cp * 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop three_ne_zero)).const_mul _
    rw [mul_zero] at h1
    exact h1.eventually_le_const (by linarith)
  have hratio : ∀ᶠ j in atTop, l / 2 * S.n j ≤ n' j ∧ (n' j : ℝ) ≤ 2 * l * S.n j := by
    have h1 := hn'.eventually (Ioo_mem_nhds (by linarith : l / 2 < l) (by linarith : l < 2 * l))
    filter_upwards [h1, hS.n_top.eventually_ge_atTop 1] with j hj hj1
    have h2 : (0 : ℝ) < S.n j := by exact_mod_cast hj1
    exact ⟨((lt_div_iff₀ h2).1 hj.1).le, ((div_lt_iff₀ h2).1 hj.2).le⟩
  have hN : Tendsto (fun j => (n' j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (hratio.mono fun j hj => hj.1) ?_
    exact (tendsto_natCast_atTop_atTop.comp hS.n_top).const_mul_atTop (by linarith)
  filter_upwards [hratio, hN.eventually hlog, hN.eventually hsmall, hN.eventually_ge_atTop 2,
    hS.n_top.eventually_ge_atTop 1, hS.low_top.eventually_ge_atTop 1,
    hRate (1 / 10) (by norm_num),
    hmac l hl n' hn' H t hH1 ht θ (ε / 2) (by linarith)]
    with j hj hjlog hjsmall hN2 hn1 hj1 hjrate hjmac
  set N : ℕ := n' j with hNdef
  set Q : ℕ → ℝ := S.Q j with hQdef
  have hN2' : 2 ≤ N := by exact_mod_cast hN2
  have hN1' : 1 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hQpos : ∀ m, 1 ≤ m → 0 < Q m := fun m hm => hS.pos j m hm
  have hmono : ∀ k m : ℕ, 1 ≤ k → k ≤ m → Q k ≤ Q m := by
    intro k m hk hkm
    have h1 := (hS.ratio j k m hk hkm).2
    have h2 : ((k : ℝ) / m) ^ b ≤ 1 :=
      Real.rpow_le_one (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast hkm) (Nat.cast_nonneg _)) hb.le
    have h3 := h1.trans h2
    rwa [div_le_one (hQpos m (hk.trans hkm))] at h3
  have hlow : ∀ k m : ℕ, 1 ≤ k → k ≤ m → Q m * ((k : ℝ) / m) ^ B ≤ Q k := by
    intro k m hk hkm
    have h1 := (hS.ratio j k m hk hkm).1
    rw [le_div_iff₀ (hQpos m (hk.trans hkm))] at h1
    linarith
  have hQN1 : 1 ≤ Q N := hj1.trans (hmono 1 N le_rfl hN1')
  have hQN0 : 0 < Q N := by linarith
  have hnS : (0 : ℝ) < S.n j := by exact_mod_cast hn1
  have hQNlow : c2 * (N : ℝ) ^ (2 / 5 : ℝ) ≤ Q N := by
    have h1 : c1 * Q (S.n j) ≤ Q N := by
      rcases le_total (S.n j) N with h | h
      · have h2 := hmono _ _ hn1 h
        have h3 := mul_le_mul_of_nonneg_right hc11 (hQpos _ hn1).le
        linarith
      · have h2 := hlow N _ hN1' h
        have h3 : c1 ≤ ((N : ℝ) / S.n j) ^ B := by
          refine Real.rpow_le_rpow hmin0.le ((min_le_right _ _).trans ?_) hB0.le
          rw [le_div_iff₀ hnS]
          exact hj.1
        have h4 := mul_le_mul_of_nonneg_right h3 (hQpos _ hn1).le
        linarith
    have h5 : (N : ℝ) ^ (2 / 5 : ℝ) / (2 * l) ^ (2 / 5 : ℝ) ≤ Q (S.n j) := by
      rw [← Real.div_rpow hNpos.le (by linarith)]
      have h8 : (1 / 2 - 1 / 10 : ℝ) = 2 / 5 := by norm_num
      have h9 := hjrate.1
      rw [h8] at h9
      refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) h9
      rw [div_le_iff₀ (by linarith)]
      linarith [hj.2]
    have h6 := mul_le_mul_of_nonneg_left h5 hc10.le
    have h7 : c2 * (N : ℝ) ^ (2 / 5 : ℝ)
        = c1 * ((N : ℝ) ^ (2 / 5 : ℝ) / (2 * l) ^ (2 / 5 : ℝ)) := by
      rw [hc2]; ring
    linarith
  have hQNup : Q N ≤ c4 * N := by
    have h1 : Q N ≤ max 1 (2 * l) * Q (S.n j) := by
      rcases le_total N (S.n j) with h | h
      · have h2 := hmono _ _ hN1' h
        have h3 := mul_le_mul_of_nonneg_right (le_max_left 1 (2 * l)) (hQpos _ hn1).le
        linarith
      · have h2 := hlow (S.n j) N hn1 h
        have h3 : (S.n j : ℝ) / N ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast h) hNpos.le
        have h4 : (S.n j : ℝ) / N ≤ ((S.n j : ℝ) / N) ^ B := by
          have := Real.rpow_le_rpow_of_exponent_ge
            (show 0 < (S.n j : ℝ) / N from div_pos hnS hNpos) h3 hS.B_lt.le
          rwa [Real.rpow_one] at this
        have h5 : Q N * ((S.n j : ℝ) / N) ≤ Q (S.n j) :=
          (mul_le_mul_of_nonneg_left h4 hQN0.le).trans h2
        rw [← mul_div_assoc, div_le_iff₀ hNpos] at h5
        have h6 : (N : ℝ) ≤ 2 * l * S.n j := hj.2
        have h7 : Q N * S.n j ≤ (2 * l * Q (S.n j)) * S.n j := by
          have h8 := mul_le_mul_of_nonneg_left h6 (hQpos _ hn1).le
          linarith only [h5, h8]
        have h9 := le_of_mul_le_mul_right h7 hnS
        exact h9.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hQpos _ hn1).le)
    have h10 : Q (S.n j) ≤ S.n j := by
      refine hjrate.2.trans ?_
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ S.n j by exact_mod_cast hn1)
        (show (1 / 2 + 1 / 10 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h11 : (S.n j : ℝ) ≤ 2 / l * N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl]
      linarith [hj.1]
    rw [hc4, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (h10.trans h11)
      (le_trans zero_le_one (le_max_left _ _)))
  set D : ℝ := bigD Q N with hD
  have hDe : D = ((N : ℝ) + 1) * Q N := rfl
  have hND : (N : ℝ) * Q N ≤ D := by
    rw [hDe]
    exact mul_le_mul_of_nonneg_right (by linarith) hQN0.le
  have hND' : (N : ℝ) ≤ D :=
    (le_mul_of_one_le_right hNpos.le hQN1).trans hND
  have hD2 : 2 ≤ D := by linarith
  set T : ℝ := H * D with hT
  set t' : ℝ := t + 10 * Real.log N with ht'
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have ht'1 : 1 ≤ t' := by linarith
  set X : ℝ := 2 * H * D + 2 with hX
  have hX0 : 0 ≤ X := by
    have := mul_nonneg (show 0 ≤ 2 * H by linarith) (show 0 ≤ D by linarith)
    linarith
  set W : ℝ := t + 1 + 2 * Real.log N + L with hW
  set μ0 : ℝ := Cμ * (8 * (N : ℝ) ^ (32 / 25 : ℝ) * t'
    + Real.sqrt (2 * t' * X * (N : ℝ) ^ (4 / 5 : ℝ))) with hμ0
  set β : ℝ := 2 * (N : ℝ) ^ (4 / 5 : ℝ) * (CM * Q N * W + 1) + 2 * μ0 + 1 with hβ
  have h45 : 1 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have h45N : (1 : ℝ) < (N : ℝ) ^ (4 / 5 : ℝ) :=
    Real.one_lt_rpow (by linarith) (by norm_num)
  have hμ00 : 0 ≤ μ0 := by
    have := Real.rpow_nonneg hNpos.le (32 / 25)
    have : 0 ≤ t' := by linarith
    positivity
  have hW0 : 0 ≤ W := by linarith
  have hβ0 : 0 ≤ β := by
    have h1 : 0 ≤ CM * Q N * W := mul_nonneg (mul_nonneg hCM.le hQN0.le) hW0
    have h2 := mul_nonneg (show 0 ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) by linarith)
      (show 0 ≤ CM * Q N * W + 1 by linarith)
    linarith
  have hβD : (2 + 2 * Real.log N) * β ≤ D := by
    set Λ : ℝ := 1 + Real.log N with hΛ
    have hΛ1 : 1 ≤ Λ := by linarith
    have h23 : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ1 (by norm_num)
    have h13 : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ1 (by norm_num)
    have h30 : 0 ≤ Λ ^ 3 := by positivity
    set y : ℝ := (N : ℝ) ^ (1 / 25 : ℝ) with hy
    have hy0 : 0 ≤ y := Real.rpow_nonneg hNpos.le _
    have hKy : K0 * Λ ^ 3 ≤ y :=
      hjlog.trans (mul_le_of_le_one_left hy0 (min_le_left _ _))
    have hKy2 : K0 * Λ ^ 3 ≤ c2 * y :=
      hjlog.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hy0)
    have hpow : ∀ e : ℝ, 1 / 25 ≤ e → y ≤ (N : ℝ) ^ e := fun e he =>
      Real.rpow_le_rpow_of_exponent_le hN1 he
    have hp1 : 0 ≤ CM * w0 := mul_nonneg hCM.le (by linarith)
    have hp2 : 0 ≤ 96 * Cμ * τ := mul_nonneg (by linarith) (by linarith)
    have hp3 : 0 ≤ 4608 * Cμ ^ 2 * τ * H :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have hWΛ : W ≤ w0 * Λ := by
      have := mul_le_mul_of_nonneg_left hΛ1 (show 0 ≤ t + L + 1 by linarith)
      rw [hW, hw0]
      linarith only [this, hΛ]
    have ht'Λ : t' ≤ τ * Λ := by
      have := mul_le_mul_of_nonneg_left hΛ1 (show 0 ≤ t by linarith)
      rw [ht', hτ]
      linarith only [this, hΛ]
    -- the long intervals
    have ha : 2 * Λ * (2 * (N : ℝ) ^ (4 / 5 : ℝ) * (CM * Q N * W + 1)) ≤ D / 3 := by
      have h1 : CM * Q N * W + 1 ≤ Q N * (CM * w0 + 1) * Λ := by
        have h2 := mul_le_mul_of_nonneg_left hWΛ (mul_nonneg hCM.le hQN0.le)
        have h3 : (1 : ℝ) * 1 ≤ Q N * Λ := mul_le_mul hQN1 hΛ1 zero_le_one hQN0.le
        linarith only [h2, h3]
      have h4 : 12 * (CM * w0 + 1) * Λ ^ 2 ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
        refine le_trans ?_ (hKy.trans (hpow _ (by norm_num)))
        exact mul_le_mul (by linarith) h23 (by positivity) hK00.le
      have h5 : (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) = N := by
        rw [← Real.rpow_add hNpos]
        norm_num
      have h6 := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ 2 * Λ * (2 * (N : ℝ) ^ (4 / 5 : ℝ)) from
          mul_nonneg (by linarith) (by linarith))
      have h7 := mul_le_mul_of_nonneg_left h4
        (show 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) * Q N from mul_nonneg (by linarith) hQN0.le)
      have h8 : (N : ℝ) ^ (4 / 5 : ℝ) * Q N * (N : ℝ) ^ (1 / 5 : ℝ) = N * Q N := by
        linear_combination Q N * h5
      linarith
    -- the short intervals, first term
    have hb' : 2 * Λ * (16 * Cμ * (N : ℝ) ^ (32 / 25 : ℝ) * t') ≤ D / 3 := by
      have h1 : 96 * Cμ * τ * Λ ^ 2 ≤ c2 * (N : ℝ) ^ (3 / 25 : ℝ) := by
        refine le_trans ?_ (hKy2.trans (mul_le_mul_of_nonneg_left (hpow _ (by norm_num))
          hc20.le))
        exact mul_le_mul (by linarith) h23 (by positivity) hK00.le
      have h2 : (N : ℝ) ^ (32 / 25 : ℝ) * (N : ℝ) ^ (3 / 25 : ℝ)
          = N * (N : ℝ) ^ (2 / 5 : ℝ) := by
        conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        norm_num
      have h3 := mul_le_mul_of_nonneg_left ht'Λ
        (show 0 ≤ 2 * Λ * (16 * Cμ * (N : ℝ) ^ (32 / 25 : ℝ)) from
          mul_nonneg (by linarith)
            (mul_nonneg (by linarith) (Real.rpow_nonneg hNpos.le _)))
      have h4 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le (32 / 25))
      have h5 := mul_le_mul_of_nonneg_left hQNlow hNpos.le
      have h6 : (N : ℝ) ^ (32 / 25 : ℝ) * (c2 * (N : ℝ) ^ (3 / 25 : ℝ))
          = N * (c2 * (N : ℝ) ^ (2 / 5 : ℝ)) := by
        linear_combination c2 * h2
      linarith
    -- the short intervals, square root
    have hc' : 2 * Λ * (2 * Cμ * Real.sqrt (2 * t' * X * (N : ℝ) ^ (4 / 5 : ℝ))) ≤ D / 6 := by
      have hD0 : 0 ≤ D := by linarith
      have hX4 : X ≤ 4 * H * D := by
        have := mul_le_mul hH1 hD2 (by norm_num) (by linarith)
        linarith
      have h1 : 4608 * Cμ ^ 2 * τ * H * Λ ^ 3 ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
        refine le_trans ?_ (hKy.trans (hpow _ (by norm_num)))
        exact mul_le_mul_of_nonneg_right (by linarith) h30
      have h5 : (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) = N := by
        rw [← Real.rpow_add hNpos]
        norm_num
      have h2 : 4608 * Cμ ^ 2 * Λ ^ 2 * t' * H * (N : ℝ) ^ (4 / 5 : ℝ) ≤ D := by
        have h3 := mul_le_mul_of_nonneg_left ht'Λ
          (show 0 ≤ 4608 * Cμ ^ 2 * Λ ^ 2 * H * (N : ℝ) ^ (4 / 5 : ℝ) from
            mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
        have h4 := mul_le_mul_of_nonneg_left h1
          (show 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) by linarith)
        linarith
      have h6 : (4 * Λ * Cμ) ^ 2 * (2 * t' * X * (N : ℝ) ^ (4 / 5 : ℝ)) ≤ (D / 6) ^ 2 := by
        have h7 := mul_le_mul_of_nonneg_left hX4
          (show 0 ≤ (4 * Λ * Cμ) ^ 2 * (2 * t') * (N : ℝ) ^ (4 / 5 : ℝ) from
            mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith))
        have h8 := mul_le_mul_of_nonneg_right h2 hD0
        linarith only [h7, h8]
      have h9 := Real.le_sqrt_of_sq_le (show (4 * Λ * Cμ * Real.sqrt
          (2 * t' * X * (N : ℝ) ^ (4 / 5 : ℝ))) ^ 2 ≤ (D / 6) ^ 2 by
        rw [mul_pow, Real.sq_sqrt]
        · exact h6
        · exact mul_nonneg (mul_nonneg (by linarith) hX0) (by linarith))
      rw [Real.sqrt_sq (by linarith : 0 ≤ D / 6)] at h9
      linarith
    have hd : 2 * Λ ≤ D / 6 := by
      have h1 : 12 * Λ ≤ (N : ℝ) := by
        have h2 : 12 * Λ ≤ K0 * Λ ^ 3 :=
          mul_le_mul (by linarith) h13 (by linarith) hK00.le
        have h3 : y ≤ N := by
          have := hpow 1 (by norm_num)
          have h4 := Real.rpow_le_rpow_of_exponent_le hN1 (show (1 / 25 : ℝ) ≤ 1 by norm_num)
          rwa [Real.rpow_one] at h4
        linarith
      linarith
    have he : 2 + 2 * Real.log N = 2 * Λ := by rw [hΛ]; ring
    rw [he, hβ, hμ0]
    linarith
  -- depths
  have hdepth : ∀ lev u m : ℕ, InTree N lev u m → (lev : ℝ) ≤ 1 + 2 * Real.log N := by
    intro lev u m htree
    have h1 := Lib_InTree_depth htree hN1'
    have h2 : (2 : ℝ) ^ lev ≤ 2 * N := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul two_ne_zero hNpos.ne'] at h3
    have h4 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    rcases Nat.eq_zero_or_pos lev with h | h
    · rw [h, Nat.cast_zero]
      linarith
    · have h8 : (1 : ℝ) ≤ lev := by exact_mod_cast h
      have h9 := mul_le_mul_of_nonneg_left
        (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith) (sub_nonneg.2 h8)
      linarith
  -- the errors and the bounds on the inputs
  set Eμ : ℕ → ℝ := fun m => Cμ * ((m : ℝ) ^ (3 / 5 : ℝ) * t'
    + Real.sqrt (t' * X / (m + 1)) + t') with hEμ
  set E : ℕ → ℕ → ℝ := fun lev m =>
    if (N : ℝ) ^ (4 / 5 : ℝ) ≤ m then CM * Q m * (t + lev + L) else Eμ m with hE
  have hEμ0 : ∀ m, 0 ≤ Eμ m := by
    intro m
    have : 0 ≤ t' := by linarith
    have := Real.rpow_nonneg (Nat.cast_nonneg m) (3 / 5 : ℝ)
    simp only [hEμ]
    positivity
  set w : ℝ := t + L + 1 with hw
  set bnd : ℕ → ℝ := fun lev => h * D
    + K * D * (2 * w + 2 - (1 / 2) ^ lev * (2 * w + 2 * lev + 2)) + lev * β with hbnd
  have hbndT : ∀ lev u m, InTree N lev u m → bnd lev + 2 ≤ T := by
    intro lev u m htree
    have h1 : (lev : ℝ) * β ≤ D := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hβ0) hβD
      linarith [hdepth lev u m htree]
    have h2 : K * D * (2 * w + 2 - (1 / 2) ^ lev * (2 * w + 2 * lev + 2))
        ≤ K * D * (2 * w + 2) := by
      refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (mul_nonneg hK0 (by linarith))
      have : (0 : ℝ) ≤ lev := Nat.cast_nonneg _
      exact mul_nonneg (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right hHbig (show 0 ≤ D by linarith)
    have h4 : 2 * w + 2 = 2 * t + 2 * L + 4 := by rw [hw]; ring
    rw [h4] at h2
    simp only [hbnd, hT, h4]
    linarith
  have hstep : ∀ lev u m u' m', InTree N lev u m → 2 ≤ m → InTree N (lev + 1) u' m' →
      (m' = m / 2 ∨ m' = m - m / 2) →
      bnd lev + ((m' : ℝ) + 1) * (E lev m + E (lev + 1) m' + 1) + 1 ≤ bnd (lev + 1) := by
    intro lev u m u' m' htree hm htree' hm'
    have hdiff : bnd (lev + 1) = bnd lev + K * D * (1 / 2) ^ lev * (w + lev) + β := by
      simp only [hbnd, pow_succ]
      push_cast
      ring
    rw [hdiff]
    have hlev0 : (0 : ℝ) ≤ lev := Nat.cast_nonneg _
    have hmN : m ≤ N := by
      have := Lib_InTree_add_le htree
      omega
    have hm'm : m' ≤ m := by omega
    have hm'1 : 1 ≤ m' := by omega
    have hm1 : 1 ≤ m := by omega
    have hQm : Q m ≤ Q N := hmono m N hm1 hmN
    have hQm' : Q m' ≤ Q N := hmono m' N hm'1 (hm'm.trans hmN)
    have hwlev : 1 ≤ w + lev := by linarith
    have hKD : 0 ≤ K * D * (1 / 2) ^ lev * (w + lev) :=
      mul_nonneg (mul_nonneg (mul_nonneg hK0 (by linarith)) (by positivity)) (by linarith)
    have hEmac : CM * Q m * (t + lev + L) ≤ CM * Q N * (w + lev) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hQm hCM.le) (by linarith) (by linarith)
        (mul_nonneg hCM.le hQN0.le)
    by_cases hbig : (N : ℝ) ^ (4 / 5 : ℝ) ≤ m'
    · have hbigm : (N : ℝ) ^ (4 / 5 : ℝ) ≤ m := hbig.trans (by exact_mod_cast hm'm)
      have hm'2 : 2 ≤ m' := by
        have : (1 : ℝ) < m' := lt_of_lt_of_le h45N hbig
        have : 1 < m' := by exact_mod_cast this
        omega
      have hlen : ((m' : ℝ) + 1) ≤ 2 * ((N : ℝ) + 1) * (1 / 2) ^ lev := by
        have h1 := Lib_InTree_upper htree'
        have h2 : m' * 2 ^ lev ≤ N := by
          have h3 : m' * 2 ^ lev ≤ (m' - 1) * 2 ^ (lev + 1) := by
            rw [pow_succ, mul_comm (2 ^ lev) 2, ← mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega)
          omega
        have h4 : (m' : ℝ) * 2 ^ lev ≤ N := by exact_mod_cast h2
        have h5 : (1 : ℝ) ≤ m' := by exact_mod_cast hm'1
        have h6 : ((m' : ℝ) + 1) * 2 ^ lev ≤ 2 * ((N : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_right (show (m' : ℝ) + 1 ≤ 2 * m' by linarith)
            (show (0 : ℝ) ≤ 2 ^ lev by positivity)
          linarith
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact h6
      have h1 : E lev m + E (lev + 1) m' + 1 ≤ 2 * CM * Q N * (w + lev) + 1 := by
        have h2 : CM * Q m' * (t + ((lev + 1 : ℕ) : ℝ) + L) ≤ CM * Q N * (w + lev) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hQm' hCM.le) (le_of_eq ?_) ?_
            (mul_nonneg hCM.le hQN0.le)
          · rw [hw]; push_cast; ring
          · push_cast; linarith
        simp only [hE, ite_eq_left hbig, ite_eq_left hbigm]
        linarith
      have h3 : (1 : ℝ) * 1 ≤ Q N * (w + lev) := mul_le_mul hQN1 hwlev zero_le_one hQN0.le
      have h4 : ((m' : ℝ) + 1) * (E lev m + E (lev + 1) m' + 1) + 1
          ≤ ((m' : ℝ) + 1) * ((2 * CM + 2) * (Q N * (w + lev))) := by
        have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (m' : ℝ) + 1 by positivity)
        have h6 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (m' : ℝ) + 1 by positivity)
        have h7 : (0 : ℝ) ≤ m' := Nat.cast_nonneg _
        linarith
      have h8 := mul_le_mul_of_nonneg_right hlen
        (show 0 ≤ (2 * CM + 2) * (Q N * (w + lev)) from
          mul_nonneg (by linarith) (mul_nonneg hQN0.le (by linarith)))
      have h9 : 2 * ((N : ℝ) + 1) * (1 / 2) ^ lev * ((2 * CM + 2) * (Q N * (w + lev)))
          = K * D * (1 / 2) ^ lev * (w + lev) := by
        rw [hK, hDe]; ring
      linarith
    · have hsm : (m' : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) := (not_le.1 hbig).le
      have hm3 : (m : ℝ) ≤ 3 * (N : ℝ) ^ (4 / 5 : ℝ) := by
        have h1 : m ≤ 2 * m' + 1 := by omega
        have h2 : (m : ℝ) ≤ 2 * m' + 1 := by exact_mod_cast h1
        linarith
      have ht'0 : 0 ≤ t' := by linarith
      have hmu := BisectPiece_micro Cμ t' X N m' m hCμ.le ht'0 hX0 hN1 hsm hm'm hm3
      have hmu' := BisectPiece_micro Cμ t' X N m' m' hCμ.le ht'0 hX0 hN1 hsm le_rfl
        (hsm.trans (by linarith))
      change ((m' : ℝ) + 1) * Eμ m ≤ μ0 at hmu
      change ((m' : ℝ) + 1) * Eμ m' ≤ μ0 at hmu'
      have hlen : (m' : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) := by linarith
      have hlevW : w + lev ≤ W := by
        have h1 := hdepth _ _ _ htree'
        push_cast at h1
        linarith
      have h1 : ((m' : ℝ) + 1) * E lev m
          ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) * (CM * Q N * W) + μ0 := by
        have h2 : 0 ≤ CM * Q N * W := mul_nonneg (mul_nonneg hCM.le hQN0.le) hW0
        have h3 := mul_nonneg (show 0 ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) by linarith) h2
        by_cases hbm : (N : ℝ) ^ (4 / 5 : ℝ) ≤ m
        · have h4 : CM * Q m * (t + lev + L) ≤ CM * Q N * W :=
            hEmac.trans (mul_le_mul_of_nonneg_left hlevW (mul_nonneg hCM.le hQN0.le))
          have h5 : 0 ≤ CM * Q m * (t + lev + L) :=
            mul_nonneg (mul_nonneg hCM.le (hQpos m hm1).le) (by linarith)
          have h6 := mul_le_mul hlen h4 h5 (by linarith)
          simp only [hE, ite_eq_left hbm]
          linarith
        · simp only [hE, ite_eq_right hbm]
          linarith
      have h7 : E (lev + 1) m' = Eμ m' := by simp only [hE, ite_eq_right hbig]
      rw [h7]
      have h8 : ((m' : ℝ) + 1) * (E lev m + Eμ m' + 1) + 1 ≤ β := by
        rw [hβ]
        linarith
      linarith
  -- the exceptional sets
  set MacBad : Set LineEnv := {ω | ∃ lev u m : ℕ, InTree N lev u m ∧
    (N : ℝ) ^ (4 / 5 : ℝ) ≤ m ∧ ∃ a c : ℤ,
    |(a : ℝ)| ≤ H * bigD Q N ∧ |(c : ℝ)| ≤ H * bigD Q N ∧
    CM * Q m * (t + lev + Real.log (2 + H)) < resAt lam (θ j) ω u m a c} with hMacBad
  have hMacle : lawLeft lam MacBad ≤ ENNReal.ofReal (CM * Real.exp (-t) + ε / 2) := hjmac
  set R : ℕ := ⌊H * D⌋₊ with hR
  set I : Finset (ℕ × ℕ × ℤ × ℤ) := Finset.range (N + 1) ×ˢ Finset.Icc 1 N
    ×ˢ Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R with hI
  set F : ℕ × ℕ × ℤ × ℤ → Set LineEnv := fun p =>
    {ω | Cμ * ((p.2.1 : ℝ) ^ (3 / 5 : ℝ) * t'
        + Real.sqrt (t' * (|(p.2.2.1 : ℝ)| + |(p.2.2.2 : ℝ)|) / (p.2.1 + 1)) + t')
      < resAt lam (θ j) ω p.1 p.2.1 p.2.2.1 p.2.2.2} with hF
  set MicBad : Set LineEnv := ⋃ p ∈ I, F p with hMicBad
  have hexp : Real.exp (-t') = Real.exp (-t) * ((N : ℝ) ^ 10)⁻¹ := by
    have h1 : Real.exp (10 * Real.log N) = (N : ℝ) ^ 10 := by
      have := Real.exp_nat_mul (Real.log N) 10
      push_cast at this
      rw [this, Real.exp_log hNpos]
    rw [ht', neg_add, Real.exp_add, Real.exp_neg (10 * Real.log N), h1]
  have hMicle : lawLeft lam MicBad ≤ ENNReal.ofReal (ε / 2) := by
    set y : ℝ := Cμ * ((N : ℝ) + 1) * Real.exp (-t') with hy
    have hy0 : 0 ≤ y := mul_nonneg (mul_nonneg hCμ.le (by positivity)) (Real.exp_pos _).le
    have h1 : ∀ p ∈ I, lawLeft lam (F p) ≤ ENNReal.ofReal y := by
      rintro ⟨u, m, a, c⟩ hp
      simp only [hI, Finset.mem_product, Finset.mem_Icc] at hp
      refine (hmic m hp.2.1.1 (θ j) u a c t' ht'1).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : (m : ℝ) ≤ N := by exact_mod_cast hp.2.1.2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCμ.le)
        (Real.exp_pos _).le
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hjsmall)
    have hcard : I.card = (N + 1) * N * (2 * R + 1) * (2 * R + 1) := by
      have e1 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
      simp only [hI, Finset.card_product, Finset.card_range, Int.card_Icc, Nat.card_Icc,
        Nat.add_sub_cancel, e1]
      ring
    have hH0 : 0 ≤ H := by linarith
    have hc41 : 1 ≤ c4 := by
      have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (2 * l)) (div_pos two_pos hl).le
      have h3 : 2 * l * (2 / l) = 4 := by
        field_simp
        ring
      rw [hc4]
      linarith
    have hRr : (2 * (R : ℝ) + 1) ≤ 5 * H * c4 * (N : ℝ) ^ 2 := by
      have h2 := Nat.floor_le (show 0 ≤ H * D from mul_nonneg hH0 (by linarith))
      rw [← hR] at h2
      have h3 : D ≤ 2 * N * (c4 * N) := by
        rw [hDe]
        exact mul_le_mul (by linarith) hQNup hQN0.le (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 hH0
      have h5 : (1 : ℝ) ≤ H * c4 * (N : ℝ) ^ 2 := by
        have h6 := mul_le_mul hH1 hc41 zero_le_one hH0
        have h7 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
        have h8 := mul_le_mul h6 h7 zero_le_one (mul_nonneg hH0 hc40.le)
        linarith
      linarith only [h2, h4, h5]
    have hNN : ((N : ℝ) + 1) * N * ((N : ℝ) + 1) ≤ 4 * (N : ℝ) ^ 3 := by
      have h2 : (N : ℝ) + 1 ≤ 2 * N := by linarith
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_right h2 hNpos.le) h2 (by positivity)
        (by positivity)
      linarith only [h3]
    rw [hcard]
    push_cast
    have h9 : ((N : ℝ) + 1) * N * (2 * R + 1) * (2 * R + 1) * y
        = (((N : ℝ) + 1) * N * ((N : ℝ) + 1)) * (2 * R + 1) ^ 2
          * (Cμ * Real.exp (-t')) := by
      rw [hy]; ring
    have h10 : (2 * (R : ℝ) + 1) ^ 2 ≤ (5 * H * c4 * (N : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hRr 2
    have h11 : Real.exp (-t') ≤ ((N : ℝ) ^ 10)⁻¹ := by
      rw [hexp]
      exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (by linarith))
    rw [h9]
    refine (mul_le_mul (mul_le_mul hNN h10 (sq_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left h11 hCμ.le) (mul_nonneg hCμ.le (Real.exp_pos _).le)
      (mul_nonneg (by positivity) (sq_nonneg _))).trans (le_of_eq ?_)
    rw [hCp]
    have h12 : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp
    ring
  -- the deterministic part
  have hsub : {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ h * bigD Q N ∧ |(c : ℝ)| ≤ h * bigD Q N ∧
        ∃ i : Fin N, max CM (8 * A + 5) * (h + t) * bigD Q N
          < |(zsolS (balanced (lam.rho) (θ j)) ω 0 N a c i : ℝ)|
            + |(ysolS (balanced (lam.rho) (θ j)) ω 0 N a c i : ℝ)|}
      ⊆ {ω | ¬ GoodEnv ω} ∪ MacBad ∪ MicBad := by
    rintro ω ⟨a, c, ha, hc, i, hbig⟩
    by_contra hbad
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hbad
    obtain ⟨⟨hω, hmacω⟩, hmicω⟩ := hbad
    set g : ℤ → ℤ := balanced (lam.rho) (θ j) with hg
    change |(a : ℝ)| ≤ h * D at ha
    change |(c : ℝ)| ≤ h * D at hc
    change max CM (8 * A + 5) * (h + t) * D < _ at hbig
    have hE0 : ∀ lev u m, InTree N lev u m → 0 ≤ E lev m := by
      intro lev u m htree
      by_cases hbm : (N : ℝ) ^ (4 / 5 : ℝ) ≤ m
      · simp only [hE, ite_eq_left hbm]
        have : (0 : ℝ) ≤ lev := Nat.cast_nonneg _
        exact mul_nonneg (mul_nonneg hCM.le
          (hQpos m (BisectPiece_pos htree hN1')).le) (by linarith)
      · simp only [hE, ite_eq_right hbm]
        exact hEμ0 m
    have hres : ∀ lev u m, InTree N lev u m → ∀ x y : ℤ, |(x : ℝ)| ≤ T → |(y : ℝ)| ≤ T →
        |(respS g ω u m x y).1 - ((x : ℝ) - y) / (m + 1)| ≤ E lev m ∧
          |(respS g ω u m x y).2 - ((y : ℝ) - x) / (m + 1)| ≤ E lev m := by
      intro lev u m htree x y hxT hyT
      have hm1 := BisectPiece_pos htree hN1'
      have huN := Lib_InTree_add_le htree
      have hr : resAt lam (θ j) ω u m x y ≤ E lev m := by
        by_cases hbm : (N : ℝ) ^ (4 / 5 : ℝ) ≤ m
        · simp only [hE, ite_eq_left hbm]
          by_contra hcon
          exact hmacω ⟨lev, u, m, htree, hbm, x, y, hxT, hyT, not_le.1 hcon⟩
        · simp only [hE, ite_eq_right hbm]
          have hxR : |x| ≤ (R : ℤ) := by
            have h1 : (x.natAbs : ℝ) ≤ H * D := by
              rw [Nat.cast_natAbs, Int.cast_abs]
              exact hxT
            have h2 := Nat.le_floor h1
            rw [← hR] at h2
            rw [Int.abs_eq_natAbs]
            exact_mod_cast h2
          have hyR : |y| ≤ (R : ℤ) := by
            have h1 : (y.natAbs : ℝ) ≤ H * D := by
              rw [Nat.cast_natAbs, Int.cast_abs]
              exact hyT
            have h2 := Nat.le_floor h1
            rw [← hR] at h2
            rw [Int.abs_eq_natAbs]
            exact_mod_cast h2
          have hmem : (u, m, x, y) ∈ I := by
            simp only [hI, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
            exact ⟨by omega, ⟨hm1, by omega⟩, abs_le.1 hxR, abs_le.1 hyR⟩
          have h3 : resAt lam (θ j) ω u m x y ≤ Cμ * ((m : ℝ) ^ (3 / 5 : ℝ) * t'
              + Real.sqrt (t' * (|(x : ℝ)| + |(y : ℝ)|) / (m + 1)) + t') := by
            by_contra hcon
            exact hmicω (mem_iUnion₂.2 ⟨(u, m, x, y), hmem, not_le.1 hcon⟩)
          refine h3.trans ?_
          have hxy : |(x : ℝ)| + |(y : ℝ)| ≤ X := by
            rw [hX]
            linarith
          have h4 : Real.sqrt (t' * (|(x : ℝ)| + |(y : ℝ)|) / (m + 1))
              ≤ Real.sqrt (t' * X / (m + 1)) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hxy (by linarith)) (by positivity))
          exact mul_le_mul_of_nonneg_left (by linarith) hCμ.le
      unfold resAt bigger at hr
      rw [BisectPiece_resp] at hr
      exact ⟨(le_max_left _ _).trans hr, (le_max_right _ _).trans hr⟩
    have hbnd0 : bnd 0 = h * D := by
      simp only [hbnd, pow_zero, Nat.cast_zero]
      ring
    have hdet := BisectPiece_det hRes hMono ω hω g N hN1' a c E bnd T hE0 hres hstep hbndT
      (hbnd0 ▸ ha) (hbnd0 ▸ hc)
    obtain ⟨lev, hleaf⟩ := BisectPiece_leaf N i.1 i.2
    have hcut := hdet lev i.1 1 hleaf
    have hbT := hbndT lev i.1 1 hleaf
    set α : ℤ := cutR g ω 0 N a c i.1 with hα
    set γ : ℤ := cutL g ω 0 N a c (i.1 + 1) with hγ
    have hout := hRes ω hω g 0 N a c i.1 (i.1 + 1) (Nat.le_succ _) i.2
    rw [Nat.add_sub_cancel_left, zero_add, ← hα, ← hγ] at hout
    set Li : ℤ := cutL g ω 0 N a c i.1 with hLi
    set Ri : ℤ := cutR g ω 0 N a c (i.1 + 1) with hRi
    have hsum : Li + Ri = ysolS g ω 0 N a c i := by
      have h1 : Li = count (ω.1 (i.1 + 1)) {false} (ysolS g ω 0 N a c i) := by
        rw [hLi]
        unfold cutL
        rw [dite_eq_left i.2, zero_add]
      have h2 : Ri = count (ω.1 (i.1 + 1)) {true} (ysolS g ω 0 N a c i) := by
        rw [hRi]
        unfold cutR
        rw [ite_eq_right (Nat.succ_ne_zero _), dite_eq_left (show i.1 + 1 - 1 < N from i.2),
          zero_add]
        rfl
      rw [h1, h2, add_comm]
      exact BisectPiece_count _ _
    have hαT : |(α : ℝ)| ≤ T := by linarith [hcut.1]
    have hγT : |(γ : ℝ)| ≤ T := by linarith [hcut.2]
    have hr := hres lev i.1 1 hleaf α γ hαT hγT
    have hE1 : E lev 1 = Eμ 1 := by
      simp only [hE, Nat.cast_one, ite_eq_right (not_le.2 h45N)]
    have hEβ : Eμ 1 ≤ β := by
      have ht'0 : 0 ≤ t' := by linarith
      have h1 := BisectPiece_micro Cμ t' X N 1 1 hCμ.le ht'0 hX0 hN1
        (by rw [Nat.cast_one]; exact h45) le_rfl (by rw [Nat.cast_one]; linarith)
      change (((1 : ℕ) : ℝ) + 1) * Eμ 1 ≤ μ0 at h1
      rw [Nat.cast_one] at h1
      have h2 : 0 ≤ CM * Q N * W := mul_nonneg (mul_nonneg hCM.le hQN0.le) hW0
      have h3 := mul_nonneg (show 0 ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) by linarith)
        (show 0 ≤ CM * Q N * W + 1 by linarith)
      have h4 := hEμ0 1
      rw [hβ]
      linarith
    have hED : E lev 1 ≤ D := by
      rw [hE1]
      refine hEβ.trans (le_trans ?_ hβD)
      exact le_mul_of_one_le_left hβ0 (by linarith)
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at hr
    have hF1 : (respS g ω i.1 1 α γ).1 = (α : ℝ) - Li := by
      simp only [respS, hout]
      push_cast
      ring
    have hG1 : (respS g ω i.1 1 α γ).2 = (γ : ℝ) - Ri := by
      simp only [respS, hout]
      push_cast
      ring
    rw [hF1, hG1] at hr
    have hr1 := abs_le.1 hr.1
    have hr2 := abs_le.1 hr.2
    have hα' := abs_le.1 hcut.1
    have hγ' := abs_le.1 hcut.2
    have hLb : |(Li : ℝ)| ≤ 2 * bnd lev + E lev 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hRb : |(Ri : ℝ)| ≤ 2 * bnd lev + E lev 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hyb : |(ysolS g ω 0 N a c i : ℝ)| ≤ 4 * bnd lev + 2 * E lev 1 := by
      rw [← hsum, Int.cast_add]
      exact (abs_add_le _ _).trans (by linarith)
    have hzb : |(zsolS g ω 0 N a c i : ℝ)| ≤ |(ysolS g ω 0 N a c i : ℝ)| + 1 := by
      have h1 : ysolS g ω 0 N a c i
          = zsolS g ω 0 N a c i
            - (if (restr 0 N ω).2 i (zsolS g ω 0 N a c i) then 1 else 0) := rfl
      have h2 : |zsolS g ω 0 N a c i| ≤ |ysolS g ω 0 N a c i| + 1 := by
        rw [h1]
        split_ifs
        · have := abs_add_le (zsolS g ω 0 N a c i - 1) 1
          rw [sub_add_cancel, abs_one] at this
          exact this
        · rw [sub_zero]
          omega
      exact_mod_cast h2
    have hfin : |(zsolS g ω 0 N a c i : ℝ)| + |(ysolS g ω 0 N a c i : ℝ)|
        ≤ (8 * H + 5) * D := by
      have h1 : bnd lev ≤ H * D := by linarith
      linarith
    have hfin2 : (8 * H + 5) * D ≤ max CM (8 * A + 5) * (h + t) * D := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have h1 : 8 * H + 5 ≤ (8 * A + 5) * x := by
        rw [hH]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
    linarith
  have hnull : lawLeft lam {ω | ¬ GoodEnv ω} = 0 := ae_iff.1 (hGood lam hlam)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
  rw [hnull, zero_add]
  refine (add_le_add hMacle hMicle).trans ?_
  rw [← ENNReal.ofReal_add (add_nonneg (mul_nonneg hCM.le (Real.exp_pos _).le)
    (by linarith)) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mul_le_mul_of_nonneg_right (le_max_left CM (8 * A + 5)) (Real.exp_pos (-t)).le
  linarith

end ArwHyper.Paths
