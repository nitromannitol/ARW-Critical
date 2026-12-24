/-
`ScaleBound` of `FirstCut.lean`: the union bound over the classes of one scale (l.586-607).
-/
import ArwStacks.FirstCut
import ArwStacks.Restriction

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Fi

lemma cube_card (d n : ℕ) : (cube d n).card = n ^ d := by
  simp [cube, Fintype.card_piFinset]

/-- A bound for the potential on a cube of side `r` bounds `D`. -/
lemma dAbs_le {d r : ℕ} (hr : 1 ≤ r) (z : Site d) (v : ArwDensity.shift d z (cube d r) → ℝ)
    {e : ℝ} (h : ∀ x, |pot d _ v x| ≤ e) : dAbs r _ v ≤ e / (r : ℝ) ^ 2 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hcard : Fintype.card (ArwDensity.shift d z (cube d r)) = r ^ d := by
    rw [Fintype.card_coe, ArwDensity.shift, Finset.card_map, cube_card]
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun x => |pot d _ v x|) e fun x _ => h x
  rw [Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow] at hsum
  unfold dAbs
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
  calc (∑ x, |pot d _ v x|) * (r : ℝ) ^ 2 ≤ ((r : ℝ) ^ d * e) * (r : ℝ) ^ 2 := by gcongr
    _ = e * ((r : ℝ) ^ d * (r : ℝ) ^ 2) := by ring

/-- The potential of a configuration, extended by zero. -/
noncomputable abbrev upot (d : ℕ) (V : Finset (Site d)) (η : V → Bool) : Site d → ℝ :=
  ext0 V (pot d V fun y => bitReal (η y))

lemma pot_bits_sub (d : ℕ) (V : Finset (Site d)) (η ξ : V → Bool) (x : V) :
    pot d V (fun y => bitReal (η y) - bitReal (ξ y)) x
      = upot d V η x.1 - upot d V ξ x.1 := by
  have h : (fun y => bitReal (η y) - bitReal (ξ y))
      = (fun y => bitReal (η y)) - fun y => bitReal (ξ y) := rfl
  simp only [upot, ext0, x.2, dite_true, h, pot, Matrix.mulVec_sub, Pi.sub_apply]

/-- One class: the good cubes `K`, each with its function `t k`, around `g`. -/
def cls (d N : ℕ) (S : Site d → Finset (Site d)) (g : Site d → ℝ) (a e : ℝ)
    (K : Finset (Site d)) (t : ∀ k ∈ K, Site d → ℝ) : Set (cube d N → Bool) :=
  {η | ∀ k (hk : k ∈ K), ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ 2 ∧
    ∀ x ∈ S k, |upot d (cube d N) η x - ev d q x| ≤ a ∧ |ev d q x - g x - t k hk x| ≤ e}

/-- The bound of one class (l.600-606): a representative and `SubFit` on every subcube. -/
lemma class_le (hFit : SubFit) {d : ℕ} [NeZero d] (ν : Bitlaw d) {N r : ℕ} (hr : 1 ≤ r)
    {S : Site d → Finset (Site d)} {g : Site d → ℝ} {a e ε b p : ℝ} {K : Finset (Site d)}
    {t : ∀ k ∈ K, Site d → ℝ} (Z : Finset (Site d))
    (hin : ∀ z ∈ Z, ArwDensity.shift d z (cube d r) ⊆ cube d N)
    (_hdis : (Z : Set (Site d)).PairwiseDisjoint fun z => ArwDensity.shift d z (cube d r))
    (hnear : ∀ z ∈ Z, ∃ k ∈ K,
      ∀ x ∈ nearSet (cube d N) (ArwDensity.shift d z (cube d r)), x.1 ∈ S k)
    (hnb : ∀ z ∈ Z, ∀ x ∈ ArwDensity.shift d z (cube d r), ∀ w, nbr x w ∈ cube d N)
    (ha : 2 * a ≤ ε / 8 * (r : ℝ) ^ 2) (hae : 2 * a + 2 * e ≤ ε * (r : ℝ) ^ 2)
    (hbad : ∀ z ∈ Z, ∀ c : ℝ, law d ν (ArwDensity.shift d z (cube d r))
      (close d r (ArwDensity.shift d z (cube d r)) c (2 * b)) ≤ ENNReal.ofReal (1 - p))
    (hcb : ∀ (ξ : cube d N → Bool) (c : Site d → ℝ),
      (∀ z ∈ Z, ∀ h : ArwDensity.shift d z (cube d r) ⊆ cube d N,
        res d h ξ ∈ close d r (ArwDensity.shift d z (cube d r)) (c z) (ε / 8)) →
      (∀ z ∈ Z, law d ν (ArwDensity.shift d z (cube d r))
        (close d r (ArwDensity.shift d z (cube d r)) (c z) (2 * b)) ≤ ENNReal.ofReal (1 - p)) →
      ∀ E : Set (cube d N → Bool),
        (∀ η ∈ E, ∀ z ∈ Z, ∀ x ∈ nearSet (cube d N) (ArwDensity.shift d z (cube d r)),
          |pot d (cube d N) (fun y => bitReal (η y) - bitReal (ξ y)) x| ≤ ε * (r : ℝ) ^ 2) →
        law d ν (cube d N) E ≤ 2 * ENNReal.ofReal (1 - p / 2) ^ Z.card) :
    law d ν (cube d N) (cls d N S g a e K t) ≤ 2 * ENNReal.ofReal (1 - p / 2) ^ Z.card := by
  rcases (cls d N S g a e K t).eq_empty_or_nonempty with h0 | ⟨ξ, hξ⟩
  · rw [h0, measure_empty]; exact zero_le
  choose q hq2 hqx using hξ
  have hc : ∀ z, ∃ c : ℝ, z ∈ Z → ∀ h : ArwDensity.shift d z (cube d r) ⊆ cube d N,
      ∀ x, |pot d (ArwDensity.shift d z (cube d r))
        (fun y => bitReal (res d h ξ y) - c) x| ≤ 2 * a := by
    intro z
    by_cases hz : z ∈ Z
    swap
    · exact ⟨0, fun h => (hz h).elim⟩
    obtain ⟨k, hk, hn⟩ := hnear z hz
    obtain ⟨c, hc⟩ := hFit d (cube d N) _ (hin z hz) (fun y => bitReal (ξ y)) (q k hk)
      (hq2 k hk) (hnb z hz) a fun x hx => by
        have := (hqx k hk x.1 (hn x hx)).1
        simpa only [upot, ext0, x.2, dite_true] using this
    exact ⟨c, fun _ _ => hc⟩
  choose c hc using hc
  refine hcb ξ c (fun z hz h => ?_) (fun z hz => hbad z hz (c z)) _ fun η hη z hz x hx => ?_
  · refine (dAbs_le hr z _ (hc z hz h)).trans ?_
    have : (0 : ℝ) < r := by exact_mod_cast hr
    rw [div_le_iff₀ (by positivity)]
    exact ha
  · obtain ⟨k, hk, hn⟩ := hnear z hz
    obtain ⟨q', -, hq'⟩ := hη k hk
    have h1 := hq' x.1 (hn x hx)
    have h2 := hqx k hk x.1 (hn x hx)
    rw [pot_bits_sub]
    have a1 := abs_le.1 h1.1
    have a2 := abs_le.1 h1.2
    have a3 := abs_le.1 h2.1
    have a4 := abs_le.1 h2.2
    rw [abs_le]
    exact ⟨by linarith [a1.1, a2.1, a3.2, a4.2], by linarith [a1.2, a2.2, a3.1, a4.1]⟩

/-- The number of classes (l.595). -/
lemma count_le {Cn L ε K : ℝ} {D m X : ℕ} (hCn : 0 < Cn) (hε : 0 < ε) (hε1 : ε < 1)
    (hK : 1 ≤ K) (hL : L = Real.log (K / ε))
    (hX : Real.log (X : ℝ) ≤ Cn * (m : ℝ)) :
    (X : ℝ) * 2 ^ m * ((1 + 32 * K ^ 2 / ε) ^ D) ^ m
      ≤ Real.exp ((Cn + Real.log 2 + D * (Real.log 33 + 2)) * (1 + L) * m) := by
  have hKε : 1 ≤ K / ε := (one_le_div hε).2 (hε1.le.trans hK)
  have hL0 : 0 ≤ L := hL ▸ Real.log_nonneg hKε
  have h33 : 1 + 32 * K ^ 2 / ε ≤ 33 * (K / ε) ^ 2 := by
    have h1 : K ^ 2 / ε ≤ (K / ε) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg K) (by positivity) (by nlinarith)
    have h2 : (1 : ℝ) ≤ (K / ε) ^ 2 := one_le_pow₀ hKε
    rw [mul_div_assoc]; linarith
  have hb : 1 + 32 * K ^ 2 / ε ≤ Real.exp (Real.log 33 + 2 * L) := by
    refine h33.trans_eq ?_
    rw [Real.exp_add, Real.exp_log (by norm_num), hL,
      show (2 : ℝ) * Real.log (K / ε) = Real.log ((K / ε) ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have hXe : (X : ℝ) ≤ Real.exp (Cn * m) := by
    rcases Nat.eq_zero_or_pos X with h | h
    · rw [h, Nat.cast_zero]; exact (Real.exp_pos _).le
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast h)).1 hX
  have h2 : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have h3 : ((1 + 32 * K ^ 2 / ε) ^ D) ^ m
      ≤ Real.exp (((D * m : ℕ) : ℝ) * (Real.log 33 + 2 * L)) := by
    rw [← pow_mul, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hb _
  calc (X : ℝ) * 2 ^ m * ((1 + 32 * K ^ 2 / ε) ^ D) ^ m
      ≤ Real.exp (Cn * m) * Real.exp (m * Real.log 2)
          * Real.exp (((D * m : ℕ) : ℝ) * (Real.log 33 + 2 * L)) := by
        rw [h2]; gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_mul]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
      have h5 : (0 : ℝ) ≤ Real.log 33 := Real.log_nonneg (by norm_num)
      have key : Cn + Real.log 2 + D * (Real.log 33 + 2 * L)
          ≤ (Cn + Real.log 2 + D * (Real.log 33 + 2)) * (1 + L) := by
        nlinarith [mul_nonneg hCn.le hL0, mul_nonneg h4 hL0, mul_nonneg (mul_nonneg hD h5) hL0, hD]
      nlinarith [mul_le_mul_of_nonneg_right key hm]

theorem ScaleBound_holds (hNet : PotentialNet) (hCov : PolyCover) (hFit : SubFit)
    (hTiles : Tiles) (hClass : ClassBound) : ScaleBound := by
  intro d _ hd
  obtain ⟨Cn, hCn, rn, -, hnet⟩ := hNet d hd 1 one_pos
  obtain ⟨D, hD⟩ := hCov d
  have h33 : (0 : ℝ) ≤ Real.log 33 := Real.log_nonneg (by norm_num)
  have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  refine ⟨Cn + Real.log 2 + D * (Real.log 33 + 2), by positivity, ?_⟩
  intro C ν hC hTest ε b p hε hε1 hεb hb1 hp hp1 hCε r1 hbad κ hκ J
  obtain ⟨rc, hrc⟩ := hClass d hd C ν hC hTest (2 ^ (κ + J)) Nat.one_le_two_pow ε b p hε hε1
    hεb hb1 hp hp1 hCε
  refine ⟨J + κ + rc + r1 + rn, fun n hn j hjJ hjn => ?_⟩
  set r := 2 ^ (n - j - κ) with hr
  set M := 2 ^ (n - j) with hM
  set m := (2 ^ j) ^ d with hm
  have hbig : rc + r1 + rn ≤ r :=
    (show rc + r1 + rn ≤ n - j - κ by omega).trans Nat.lt_two_pow_self.le
  have hr1 : 1 ≤ r := Nat.one_le_two_pow
  have hMr : M = 2 ^ κ * r := by
    rw [hM, hr, ← pow_add]; congr 1; omega
  have hNr : 2 ^ n ≤ 2 ^ (κ + J) * r := by
    rw [hr, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have hrM : r ≤ M := hMr ▸ Nat.le_mul_of_pos_left r (by positivity)
  obtain ⟨Z, hZcard, hZk, hZin, hZdis⟩ := hTiles d n j κ hκ (by omega)
  -- the net at accuracy `M ^ 2`
  have hXi : ∀ W : Finset (Site d), ArwDensity.shift d 0 (cube d (2 ^ n)) = W →
      ∃ Xi : Finset (W → Bool), Real.log (Xi.card : ℝ) ≤ Cn * (((2 ^ n : ℕ) : ℝ) / M) ^ d ∧
        ∀ η : W → Bool, ∃ ξ ∈ Xi, ∀ x,
          |pot d W (fun y => bitReal (η y) - bitReal (ξ y)) x| ≤ 1 * (M : ℝ) ^ 2 := by
    rintro W rfl
    exact hnet M (2 ^ n) (by omega) (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)) 0
  obtain ⟨Xi, hXic, hXin⟩ := hXi (cube d (2 ^ n)) (by
    ext x; simp [ArwDensity.shift]; exact Iff.rfl)
  have hXm : Real.log (Xi.card : ℝ) ≤ Cn * (m : ℝ) := by
    have : ((2 ^ n : ℕ) : ℝ) / M = 2 ^ j := by
      rw [hM]; push_cast
      rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
    rw [this] at hXic
    rw [hm]; push_cast; exact hXic
  set x0 : Site d → Site d := fun k i => (M : ℤ) * k i with hx0
  set S : Site d → Finset (Site d) := fun k =>
    (ArwDensity.shift d (x0 k) (cube d M)).filter (· ∈ innerCube (x0 k) M 1) with hS
  have hmem : ∀ k x, x ∈ innerCube (x0 k) M 1 → x ∈ S k := fun k x hx =>
    Finset.mem_filter.2 ⟨hx.1, hx⟩
  have hM0 : (0 : ℝ) < M := by positivity
  have hr0 : (0 : ℝ) < r := by positivity
  have he : 0 < ε * (r : ℝ) ^ 2 / 8 := by positivity
  have hT := fun (ξ : cube d (2 ^ n) → Bool) (k : Site d) =>
    hD (S k) (upot d _ ξ) (2 * (M : ℝ) ^ 2) (ε * (r : ℝ) ^ 2 / 8) (by positivity) he
  choose T hTc hTq using hT
  set τ := ε / (16 * ((2 : ℝ) ^ κ) ^ 2) with hτ
  have hτM : τ * (M : ℝ) ^ 2 = ε * (r : ℝ) ^ 2 / 16 := by
    rw [hτ, hMr]; push_cast; field_simp
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ κ) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
    linarith
  set P := (cube d (2 ^ j)).powerset.filter fun K => m ≤ 2 * K.card with hP
  set cl := fun (ξ : cube d (2 ^ n) → Bool) (K : Finset (Site d)) (t : ∀ k ∈ K, Site d → ℝ) =>
    cls d (2 ^ n) S (upot d _ ξ) (τ * (M : ℝ) ^ 2) (ε * (r : ℝ) ^ 2 / 8) K t with hcl
  have hcover : Good d n j τ ⊆ ⋃ ξ ∈ Xi, ⋃ K ∈ P, ⋃ t ∈ K.pi (T ξ), cl ξ K t := by
    rintro η ⟨K, hK, hKc, hq⟩
    obtain ⟨ξ, hξ, hξη⟩ := hXin η
    choose q hq2 hqx using hq
    have ht : ∀ k (hk : k ∈ K), ∃ t ∈ T ξ k, ∀ x ∈ S k,
        |ev d (q k hk) x - upot d _ ξ x - t x| ≤ ε * (r : ℝ) ^ 2 / 8 := by
      intro k hk
      refine hTq ξ k (q k hk) (hq2 k hk) fun x hx => ?_
      have h1 := abs_le.1 (hqx k hk x (Finset.mem_filter.1 hx).2)
      have h3 : |upot d (cube d (2 ^ n)) η x - upot d _ ξ x| ≤ (M : ℝ) ^ 2 := by
        by_cases hxN : x ∈ cube d (2 ^ n)
        · have := hξη ⟨x, hxN⟩
          rwa [pot_bits_sub, one_mul] at this
        · simp only [upot, ext0, hxN, dite_false, sub_zero, abs_zero]; positivity
      have h4 := abs_le.1 h3
      have h5 : τ * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hτ1
      rw [abs_le]
      exact ⟨by linarith [h1.2, h4.1], by linarith [h1.1, h4.2]⟩
    choose t htT htx using ht
    refine Set.mem_biUnion hξ (Set.mem_biUnion (x := K)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hK, hKc⟩)
      (Set.mem_biUnion (x := t) (Finset.mem_pi.2 htT) fun k hk => ?_))
    exact ⟨q k hk, hq2 k hk, fun x hx =>
      ⟨hqx k hk x (Finset.mem_filter.1 hx).2, htx k hk x hx⟩⟩
  set β := Real.exp (-(p * ((2 : ℝ) ^ κ / 4) ^ d / 4) * ((2 : ℝ) ^ j) ^ d) with hβ
  have hmR : (m : ℝ) = ((2 : ℝ) ^ j) ^ d := by rw [hm]; push_cast; rfl
  have hclass : ∀ ξ, ∀ K ∈ P, ∀ t : ∀ k ∈ K, Site d → ℝ,
      law d ν (cube d (2 ^ n)) (cl ξ K t) ≤ ENNReal.ofReal (2 * β) := by
    intro ξ K hK t
    obtain ⟨hKs, hKc⟩ := Finset.mem_filter.1 hK
    rw [Finset.mem_powerset] at hKs
    set Z' := K.biUnion Z with hZ'
    have hZ'mem : ∀ z ∈ Z', ∃ k ∈ K, z ∈ Z k := fun z hz => Finset.mem_biUnion.1 hz
    have hin : ∀ z ∈ Z', ArwDensity.shift d z (cube d r) ⊆ cube d (2 ^ n) := by
      intro z hz
      obtain ⟨k, hk, hzk⟩ := hZ'mem z hz
      exact (hZin k (hKs hk) z hzk).1
    have hdis : (Z' : Set (Site d)).PairwiseDisjoint fun z => ArwDensity.shift d z (cube d r) := by
      intro z hz z' hz' hne
      obtain ⟨k, hk, hzk⟩ := hZ'mem z hz
      obtain ⟨k', hk', hzk'⟩ := hZ'mem z' hz'
      exact hZdis k (hKs hk) k' (hKs hk') z hzk z' hzk' hne
    have hbd := class_le hFit ν hr1 (S := S) (g := upot d _ ξ) (a := τ * (M : ℝ) ^ 2)
      (e := ε * (r : ℝ) ^ 2 / 8) (ε := ε) (b := b) (p := p) (K := K) (t := t) Z' hin hdis
      (fun z hz => by
        obtain ⟨k, hk, hzk⟩ := hZ'mem z hz
        refine ⟨k, hk, fun x hx => hmem k _ ?_⟩
        rcases hx with hx | ⟨y, hy, hadj⟩
        · exact ((hZin k (hKs hk) z hzk).2 _ hx).1
        · obtain ⟨w, hw⟩ := (Restrict.adj_iff y x.1).1 hadj
          exact hw ▸ (((hZin k (hKs hk) z hzk).2 y hy).2 w).1)
      (fun z hz x hx w => by
        obtain ⟨k, hk, hzk⟩ := hZ'mem z hz
        exact (((hZin k (hKs hk) z hzk).2 x hx).2 w).2)
      (by rw [hτM]; linarith [he])
      (by rw [hτM]; linarith [he])
      (fun z _ c => hbad r (by omega) z c)
      (fun ξ' c hc hb' E hE =>
        hrc r (2 ^ n) (by omega) Nat.one_le_two_pow hNr ξ' Z' hin hdis c hc hb' E hE)
    refine hbd.trans ?_
    have hcard : Z'.card = K.card * (2 ^ (κ - 2)) ^ d := by
      rw [hZ', Finset.card_biUnion fun k hk k' hk' hne => hZk k (hKs hk) k' (hKs hk') hne,
        Finset.sum_congr rfl fun k hk => hZcard k (hKs hk), Finset.sum_const, smul_eq_mul]
    have hK4 : ((2 : ℝ) ^ κ / 4) = 2 ^ (κ - 2) := by
      rw [div_eq_iff (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1; omega
    have hbase : ENNReal.ofReal (1 - p / 2) ≤ ENNReal.ofReal (Real.exp (-(p / 2))) :=
      ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(p / 2))])
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    gcongr
    refine (pow_le_pow_left₀ zero_le hbase _).trans ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, hβ]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hKm : (m : ℝ) ≤ 2 * K.card := by exact_mod_cast hKc
    rw [← hmR, hK4, hcard]
    push_cast
    have h0 : (0 : ℝ) ≤ p * ((2 : ℝ) ^ (κ - 2)) ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hKm h0]
  set c := (1 + 32 * ((2 : ℝ) ^ κ) ^ 2 / ε) ^ D with hc
  have hc1 : 1 ≤ c := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hTcard : ∀ ξ k, ((T ξ k).card : ℝ) ≤ c := by
    intro ξ k
    refine (hTc ξ k).trans_eq ?_
    rw [hc, hMr]; push_cast; congr 2; field_simp; ring
  have hsum : ∀ ξ, ∀ K ∈ P,
      law d ν (cube d (2 ^ n)) (⋃ t ∈ K.pi (T ξ), cl ξ K t) ≤ ENNReal.ofReal (c ^ m * (2 * β)) := by
    intro ξ K hK
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => hclass ξ K hK t).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hKm : K.card ≤ m := by
      refine (Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hK).1)).trans_eq ?_
      rw [cube_card]
    rw [Finset.card_pi, Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k _ => hTcard ξ k).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hc1 hKm
  have hPcard : P.card ≤ 2 ^ m := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_powerset]
    rw [cube_card]
  have hall : law d ν (cube d (2 ^ n)) (Good d n j τ)
      ≤ ENNReal.ofReal ((Xi.card : ℝ) * 2 ^ m * c ^ m * (2 * β)) := by
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have h1 : ∀ ξ ∈ Xi, law d ν (cube d (2 ^ n)) (⋃ K ∈ P, ⋃ t ∈ K.pi (T ξ), cl ξ K t)
        ≤ ENNReal.ofReal (2 ^ m * (c ^ m * (2 * β))) := by
      intro ξ _
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun K hK => hsum ξ K hK).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact_mod_cast hPcard
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  refine hall.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcount := count_le (D := D) (m := m) (X := Xi.card) hCn hε hε1
    (one_le_pow₀ (n := κ) (one_le_two (α := ℝ))) rfl hXm
  refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq ?_
  rw [mul_left_comm, hβ, ← Real.exp_add, hmR]
  congr 2
  ring

end Fi

end ArwStacks
