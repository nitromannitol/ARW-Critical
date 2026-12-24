import HyperuniformD1.FirstBound.Steps
import ArwMonotonicity.Main
import HyperuniformD1.FirstBound.WiredLimit

/-!
Restriction for the limit law: partition a long interval at the blocks that are asked to show the
event, bound the number of such blocks, and let the length tend to infinity.
-/

open Filter MeasureTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology

namespace ArwHyper

lemma P1_RestrictLimit_translate (lam : ℝ) (z : Site 1) (V : Finset (Site 1))
    (s : Set (Site 1 → Bool)) :
    prob lam (V.map (Equiv.addRight z).toEmbedding) s
      = prob lam V {ω | (fun y => ω (y - z)) ∈ s} := by
  classical
  set V2 := V.map (Equiv.addRight z).toEmbedding with hV2
  have mem : ∀ a : Site 1, a + z ∈ V2 ↔ a ∈ V := fun a =>
    Finset.mem_map' (Equiv.addRight z).toEmbedding
  let e : V ≃ V2 := (Equiv.addRight z).subtypeEquiv (fun a => (mem a).symm)
  have hgrid : (grid 1 lam V2).relabel e = grid 1 lam V := by
    unfold grid Data.relabel
    congr 1
    ext i j
    exact if_congr (adj_add_right (i : Site 1) (j : Site 1) z) rfl rfl
  have hw : ∀ x : V2 → Bool, wired 1 lam V (x ∘ e) = wired 1 lam V2 x := by
    intro x
    unfold wired
    rw [← hgrid]
    exact law_relabel (grid 1 lam V2) e (fun _ => 1) x
  have hpat : ∀ x : V2 → Bool, extPat V2 x = fun y => extPat V (x ∘ e) (y - z) := by
    intro x
    funext y
    have hy : y ∈ V2 ↔ y - z ∈ V := by
      have := mem (y - z)
      rwa [sub_add_cancel] at this
    by_cases h : y ∈ V2
    · rw [extPat_of_mem x h, extPat_of_mem _ (hy.1 h)]
      exact congrArg x (Subtype.ext (sub_add_cancel y z).symm)
    · rw [extPat_of_notMem x h, extPat_of_notMem _ (fun h' => h (hy.2 h'))]
  unfold prob
  rw [← Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl Bool))
    (fun y => if extPat V y ∈ {ω : Site 1 → Bool | (fun y => ω (y - z)) ∈ s}
      then wired 1 lam V y else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hc : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) x = x ∘ e := rfl
  rw [hc, hw, hpat x]
  exact if_congr Iff.rfl rfl rfl

lemma P1_RestrictLimit_segShift (x z : ℤ) (n : ℕ) :
    (seg x n).map (Equiv.addRight (fun _ : Fin 1 => z)).toEmbedding = seg (x + z) n := by
  ext w
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    have := Finset.mem_Ico.1 hb
    exact Finset.mem_map.2 ⟨b + z, Finset.mem_Ico.2 (by omega), rfl⟩
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 h
    have := Finset.mem_Ico.1 hb
    refine ⟨fun _ => b - z, Finset.mem_map.2 ⟨b - z, Finset.mem_Ico.2 (by omega), rfl⟩, ?_⟩
    funext i
    exact sub_add_cancel b z

lemma P1_RestrictLimit_piFin_prob (lam : ℝ) (n : ℕ) (B : Set (Fin n → Bool)) :
    piFin lam n B = prob lam (seg 1 n) (Lib_WiredLimit_ev 1 n B) := by
  classical
  unfold piFin prob
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
  have h : (fun i : Fin n => extPat (seg 1 n) y fun _ => 1 + (i.1 : ℤ))
      = fun i => y (segSite n i) := by
    funext i
    exact extPat_of_mem y (segSite n i).2
  change _ ↔ (fun i : Fin n => extPat (seg 1 n) y fun _ => 1 + (i.1 : ℤ)) ∈ B
  rw [h]

/-- One pattern is a cylinder. -/
lemma P1_RestrictLimit_cyl (x : ℤ) (m : ℕ) (a : Fin m → Bool) :
    ∃ σ : seg x m → Bool, Lib_WiredLimit_ev x m {a} = cyl (seg x m) σ := by
  have key : ∀ w : seg x m, ∃ i : Fin m, (w : Site 1) = fun _ => x + (i.1 : ℤ) := by
    intro w
    obtain ⟨b, hb, hw⟩ := Finset.mem_map.1 w.2
    have := Finset.mem_Ico.1 hb
    refine ⟨⟨(b - x).toNat, by omega⟩, ?_⟩
    rw [← hw]
    funext _
    change b = x + ((b - x).toNat : ℤ)
    omega
  choose ix hix using key
  refine ⟨fun w => a (ix w), ?_⟩
  ext ω
  constructor
  · intro h w
    rw [hix w]
    exact congrFun (Set.mem_singleton_iff.1 h) (ix w)
  · intro h
    refine Set.mem_singleton_iff.2 (funext fun i => ?_)
    have hmem : (fun _ : Fin 1 => x + (i.1 : ℤ)) ∈ seg x m :=
      Finset.mem_map.2 ⟨x + (i.1 : ℤ), Finset.mem_Ico.2 (by have := i.2; omega), rfl⟩
    have h1 := h ⟨_, hmem⟩
    have h2 : ix ⟨_, hmem⟩ = i := by
      have := congrFun (hix ⟨_, hmem⟩) 0
      exact Fin.ext (by dsimp only at this; omega)
    dsimp only at h1
    rw [h2] at h1
    exact h1

lemma P1_RestrictLimit_tendsto {lam : ℝ} {μ : Measure (Site 1 → Bool)}
    (hμ : IsWiredLimit 1 lam μ) (x : ℤ) (m : ℕ) (A : Set (Fin m → Bool)) :
    Tendsto (fun V => prob lam V (Lib_WiredLimit_ev x m A)) atTop
      (𝓝 (μ.real (Lib_WiredLimit_ev x m A))) := by
  classical
  have := hμ.1
  set A' := A.toFinite.toFinset with hA'
  have hone : ∀ a : Fin m → Bool, Tendsto (fun V => prob lam V (Lib_WiredLimit_ev x m {a}))
      atTop (𝓝 (μ.real (Lib_WiredLimit_ev x m {a}))) := by
    intro a
    obtain ⟨σ, hσ⟩ := P1_RestrictLimit_cyl x m a
    have h := hμ.2.2 (seg x m) σ
    have e : (fun V => prob lam V (Lib_WiredLimit_ev x m {a}))
        = fun V => cylP 1 V (seg x m) (wired 1 lam V) σ := by
      funext V
      rw [hσ]
      exact (wiredCyl_eq_prob V (seg x m) σ).symm
    rw [e, hσ]
    exact h
  have hsum : ∀ V, prob lam V (Lib_WiredLimit_ev x m A)
      = ∑ a ∈ A', prob lam V (Lib_WiredLimit_ev x m {a}) := by
    intro V
    unfold prob
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Lib_WiredLimit_ev, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq]
    exact if_congr (by rw [hA', Set.Finite.mem_toFinset]) rfl rfl
  have hμsum : μ.real (Lib_WiredLimit_ev x m A)
      = ∑ a ∈ A', μ.real (Lib_WiredLimit_ev x m {a}) := by
    have hU : Lib_WiredLimit_ev x m A = ⋃ a ∈ A', Lib_WiredLimit_ev x m {a} := by
      ext ω
      simp [Lib_WiredLimit_ev, hA']
    rw [hU]
    refine measureReal_biUnion_finset ?_ fun a _ => Lib_WiredLimit_measurable x m {a}
    intro a _ b _ hab
    exact Set.disjoint_left.2 fun ω ha hb => hab
      ((Set.mem_singleton_iff.1 ha).symm.trans (Set.mem_singleton_iff.1 hb))
  rw [hμsum]
  simp only [hsum]
  exact tendsto_finsetSum _ fun a _ => hone a

/-! ### The bound in a finite interval -/

lemma P1_RestrictLimit_nonneg {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (B : Set (Fin n → Bool)) :
    0 ≤ piFin lam n B := by
  classical
  unfold piFin
  exact Finset.sum_nonneg fun y _ => wired_nonneg lawIsProbability le_rfl hlam _ y

lemma P1_RestrictLimit_le_one {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (B : Set (Fin n → Bool)) :
    piFin lam n B ≤ 1 := by
  rw [P1_RestrictLimit_piFin_prob]
  exact prob_le_one lawIsProbability le_rfl hlam _ _

lemma P1_RestrictLimit_mono {lam : ℝ} (hlam : 0 < lam) {N N' : ℕ} (e : N = N')
    (B : Set (Fin N → Bool)) (B' : Set (Fin N' → Bool))
    (h : ∀ x : Fin N' → Bool, x ∈ B' → x ∘ Fin.cast e ∈ B) : piFin lam N' B' ≤ piFin lam N B := by
  classical
  subst e
  unfold piFin
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ =>
    wired_nonneg lawIsProbability le_rfl hlam _ y
  rw [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, h _ hy.2⟩

lemma P1_RestrictLimit_prodSplit (f : ℕ → ℝ) (k : ℕ) :
    ∏ i ∈ Finset.range (2 * k + 1), f i
      = (∏ a ∈ Finset.range (k + 1), f (2 * a)) * ∏ a ∈ Finset.range k, f (2 * a + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
    have e' : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [e, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ (fun a => f (2 * a)) (k + 1),
      Finset.prod_range_succ (fun a => f (2 * a + 1)) k, e']
    ring

lemma P1_RestrictLimit_amgm (z : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hz : ∀ i, 0 ≤ z i) :
    ∏ i ∈ Finset.range n, z i ≤ ((∑ i ∈ Finset.range n, z i) / n) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.range n) (fun _ => (n : ℝ)⁻¹) z
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn'])
    (fun i _ => hz i)
  have h2 := pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _) h n
  rw [← Finset.prod_pow] at h2
  simp only [Real.rpow_inv_natCast_pow (hz _) hn.ne'] at h2
  rwa [← Finset.mul_sum, inv_mul_eq_div] at h2

/-- The probability that all blocks of `S` show the event. -/
lemma P1_RestrictLimit_blocks (hBP : BlockProduct) {lam : ℝ} (hlam : 0 < lam) (m T : ℕ)
    (A : Set (Fin m → Bool)) (S : Finset ℕ) (hS : S ⊆ Finset.range T) :
    piFin lam (m * T) {x | ∀ j ∈ S, block (m * j) m x ∈ A}
      ≤ (((m : ℝ) * T + S.card + 1) / (S.card + 1)) ^ (S.card + 1) * ((m : ℝ) + 1) ^ S.card
          / ((m : ℝ) * T + 1) * piFin lam m A ^ S.card := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, S.card = k := ⟨_, rfl⟩
  rw [hk]
  -- the blocks in increasing order
  obtain ⟨j, hjS, hSj, hjk, hstep⟩ : ∃ j : ℕ → ℕ, (∀ i < k, j i ∈ S) ∧
      (∀ t ∈ S, ∃ i < k, j i = t) ∧ j k = T ∧ ∀ i < k, j i + 1 ≤ j (i + 1) := by
    refine ⟨fun i => if h : i < k then S.orderEmbOfFin hk ⟨i, h⟩ else T, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [hi, dite_true]
      exact S.orderEmbOfFin_mem hk _
    · intro t ht
      have : t ∈ Set.range (S.orderEmbOfFin hk) := by
        rw [Finset.range_orderEmbOfFin]
        exact ht
      obtain ⟨⟨i, hi⟩, h⟩ := this
      exact ⟨i, hi, by simp only [hi, dite_true]; exact h⟩
    · simp
    · intro i hi
      by_cases h : i + 1 < k
      · simp only [hi, h, dite_true]
        exact (S.orderEmbOfFin hk).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
      · simp only [hi, h, dite_true, dite_false]
        exact Finset.mem_range.1 (hS (S.orderEmbOfFin_mem hk _))
  -- the boundaries
  obtain ⟨s, h0, hodd, heven⟩ : ∃ s : ℕ → ℕ, s 0 = 0 ∧ (∀ a, s (2 * a + 1) = m * j a) ∧
      ∀ a, s (2 * a + 2) = m * j a + m := by
    refine ⟨fun t => if t = 0 then 0 else m * j ((t - 1) / 2) + (if t % 2 = 0 then m else 0),
      by simp, fun a => ?_, fun a => ?_⟩
    · have h1 : (2 * a + 1 - 1) / 2 = a := by omega
      have h2 : (2 * a + 1) % 2 ≠ 0 := by omega
      simp
    · have h1 : (2 * a + 2 - 1) / 2 = a := by omega
      have h2 : (2 * a + 2) % 2 = 0 := by omega
      have h3 : ¬ (2 * a + 2 = 0) := by omega
      change (if 2 * a + 2 = 0 then 0
        else m * j ((2 * a + 2 - 1) / 2) + (if (2 * a + 2) % 2 = 0 then m else 0)) = m * j a + m
      rw [ite_eq_right h3, ite_eq_left h2, h1]
  have hmono : ∀ i < 2 * k + 1, s i ≤ s (i + 1) := by
    intro i hi
    obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' i
    · rcases b with _ | a
      · simp [h0]
      · have e1 : 2 * (a + 1) = 2 * a + 2 := by ring
        have e2 : 2 * a + 2 + 1 = 2 * (a + 1) + 1 := by ring
        rw [e1, e2, heven, hodd]
        calc m * j a + m = m * (j a + 1) := by ring
          _ ≤ m * j (a + 1) := Nat.mul_le_mul_left m (hstep a (by omega))
    · have e : 2 * b + 1 + 1 = 2 * b + 2 := by ring
      rw [e, hodd, heven]
      omega
  have hN : s (2 * k + 1) = m * T := by rw [hodd, hjk]
  have hlen : ∀ a, s (2 * a + 1 + 1) - s (2 * a + 1) = m := by
    intro a
    have e : 2 * a + 1 + 1 = 2 * a + 2 := by ring
    rw [e, hodd, heven]
    omega
  have hgap : ∀ a ≤ k, ∑ b ∈ Finset.range (a + 1), (s (2 * b + 1) - s (2 * b)) ≤ s (2 * a + 1) := by
    intro a
    induction a with
    | zero => intro _; simp [h0]
    | succ a ih =>
      intro ha
      have h1 := ih (by omega)
      have h2 := hmono (2 * a + 1) (by omega)
      have h3 := hmono (2 * a + 2) (by omega)
      have e1 : 2 * a + 1 + 1 = 2 * a + 2 := by ring
      have e2 : 2 * (a + 1) = 2 * a + 2 := by ring
      rw [e1] at h2
      rw [Finset.sum_range_succ, e2]
      omega
  set E : (i : ℕ) → Set (Fin (s (i + 1) - s i) → Bool) := fun i =>
    {y | i % 2 = 1 → (fun t : Fin m => if h : t.1 < s (i + 1) - s i then y ⟨t.1, h⟩ else false) ∈ A}
    with hE
  have h := hBP lam hlam (2 * k + 1) s h0 hmono E
  have hle : piFin lam (m * T) {x | ∀ j ∈ S, block (m * j) m x ∈ A}
      ≤ piFin lam (s (2 * k + 1))
          {x | ∀ i < 2 * k + 1, block (s i) (s (i + 1) - s i) x ∈ E i} := by
    refine P1_RestrictLimit_mono hlam hN _ _ fun x hx i hi hi1 => ?_
    obtain ⟨a, rfl⟩ : ∃ a, i = 2 * a + 1 := ⟨i / 2, by omega⟩
    have ha : a < k := by omega
    have hjT : j a < T := Finset.mem_range.1 (hS (hjS a ha))
    have e : (fun t : Fin m => if h : t.1 < s (2 * a + 1 + 1) - s (2 * a + 1) then
          block (s (2 * a + 1)) (s (2 * a + 1 + 1) - s (2 * a + 1)) (x ∘ Fin.cast hN) ⟨t.1, h⟩
        else false) = block (m * j a) m x := by
      funext t
      have ht : t.1 < s (2 * a + 1 + 1) - s (2 * a + 1) := by rw [hlen]; exact t.2
      have hlt : m * j a + t.1 < m * T := by
        have h1 : m * (j a + 1) ≤ m * T := Nat.mul_le_mul_left m hjT
        have h2 := t.2
        rw [Nat.mul_add, mul_one] at h1
        omega
      have hlt' : s (2 * a + 1) + t.1 < s (2 * k + 1) := by rw [hodd a, hN]; exact hlt
      simp only [block, ht, hlt, hlt', dite_true, Function.comp]
      exact congrArg x (Fin.ext (by simp [hodd a]))
    rw [e]
    exact hx _ (hjS a ha)
  refine hle.trans (h.trans ?_)
  have hp : ∏ i ∈ Finset.range (2 * k + 1), piFin lam (s (i + 1) - s i) (E i)
      ≤ piFin lam m A ^ k := by
    rw [P1_RestrictLimit_prodSplit (fun i => piFin lam (s (i + 1) - s i) (E i))]
    have h2 : ∀ a ∈ Finset.range k,
        piFin lam (s (2 * a + 1 + 1) - s (2 * a + 1)) (E (2 * a + 1)) = piFin lam m A := by
      intro a _
      have gen : ∀ len : ℕ, len = m → piFin lam len
          {y | (2 * a + 1) % 2 = 1 →
            (fun t : Fin m => if h : t.1 < len then y ⟨t.1, h⟩ else false) ∈ A}
          = piFin lam m A := by
        intro len hl
        subst hl
        congr 1
        ext y
        have e : (fun t : Fin len => if h : t.1 < len then y ⟨t.1, h⟩ else false) = y := by
          funext t
          simp [t.2]
        have h1 : (2 * a + 1) % 2 = 1 := by omega
        change ((2 * a + 1) % 2 = 1 → _ ∈ A) ↔ y ∈ A
        rw [e]
        exact ⟨fun h => h h1, fun h _ => h⟩
      exact gen _ (hlen a)
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_range]
    refine mul_le_of_le_one_left (pow_nonneg (P1_RestrictLimit_nonneg hlam _ _) _) ?_
    exact Finset.prod_le_one₀ (fun a _ => P1_RestrictLimit_nonneg hlam _ _)
      fun a _ => P1_RestrictLimit_le_one hlam _ _
  have hl : ∏ i ∈ Finset.range (2 * k + 1), (((s (i + 1) - s i : ℕ) : ℝ) + 1)
      ≤ (((m : ℝ) * T + k + 1) / (k + 1)) ^ (k + 1) * ((m : ℝ) + 1) ^ k := by
    rw [P1_RestrictLimit_prodSplit (fun i => (((s (i + 1) - s i : ℕ) : ℝ) + 1))]
    have h2 : ∏ a ∈ Finset.range k, (((s (2 * a + 1 + 1) - s (2 * a + 1) : ℕ) : ℝ) + 1)
        = ((m : ℝ) + 1) ^ k := by
      rw [Finset.prod_congr rfl fun a _ => by rw [hlen a], Finset.prod_const, Finset.card_range]
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (P1_RestrictLimit_amgm (fun a => ((s (2 * a + 1) - s (2 * a) : ℕ) : ℝ) + 1) (k + 1)
      (Nat.succ_pos k) fun a => by positivity).trans ?_
    have h3 : ∑ a ∈ Finset.range (k + 1), (((s (2 * a + 1) - s (2 * a) : ℕ) : ℝ) + 1)
        ≤ (m : ℝ) * T + k + 1 := by
      have h4 := hgap k le_rfl
      rw [hN] at h4
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_sum,
        nsmul_eq_mul, mul_one]
      have h5 : ((∑ a ∈ Finset.range (k + 1), (s (2 * a + 1) - s (2 * a)) : ℕ) : ℝ)
          ≤ (m : ℝ) * T := by exact_mod_cast h4
      push_cast at h5 ⊢
      linarith
    push_cast
    gcongr
  have hNr : ((s (2 * k + 1) : ℕ) : ℝ) = (m : ℝ) * T := by rw [hN]; push_cast; ring
  rw [hNr]
  refine mul_le_mul ?_ hp (Finset.prod_nonneg fun i _ => P1_RestrictLimit_nonneg hlam _ _)
    (by positivity)
  exact div_le_div_of_nonneg_right hl (by positivity)

/-- The choice of the blocks costs less than the powers of `p` gain. -/
lemma P1_RestrictLimit_count (m T k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkT : k ≤ T) (p : ℝ)
    (hp : 0 ≤ p) (hbig : 6 * m * Real.sqrt p * T ≤ k) :
    (T.choose k : ℝ) * ((((m : ℝ) * T + k + 1) / (k + 1)) ^ (k + 1) * ((m : ℝ) + 1) ^ k
      / ((m : ℝ) * T + 1) * p ^ k) ≤ (1 / 2) ^ k := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkT' : (k : ℝ) ≤ T := by exact_mod_cast hkT
  have hT : (1 : ℝ) ≤ T := hk'.trans hkT'
  set Q : ℝ := ((m : ℝ) * T + k + 1) / (k + 1) with hQ
  set R : ℝ := ((m : ℝ) + 2) * T / k with hR
  have hQ0 : 0 ≤ Q := by positivity
  have hQR : Q ≤ R := by
    have h1 : (m : ℝ) * T + k + 1 ≤ ((m : ℝ) + 2) * T := by nlinarith
    exact div_le_div₀ (by positivity) h1 (by positivity) (by linarith)
  have hQ1 : Q ≤ (m : ℝ) * T + 1 := by
    rw [hQ, div_le_iff₀ (by positivity)]
    have : 0 ≤ (m : ℝ) * T * k := by positivity
    nlinarith
  have hQpow : Q ^ (k + 1) / ((m : ℝ) * T + 1) ≤ R ^ k := by
    rw [pow_succ, mul_div_assoc]
    have h1 : Q / ((m : ℝ) * T + 1) ≤ 1 := (div_le_one (by positivity)).2 hQ1
    calc Q ^ k * (Q / ((m : ℝ) * T + 1)) ≤ Q ^ k * 1 :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hQ0 k)
      _ = Q ^ k := mul_one _
      _ ≤ R ^ k := pow_le_pow_left₀ hQ0 hQR k
  have hch : (T.choose k : ℝ) ≤ (Real.exp 1 * T / k) ^ k := by
    have h1 : (T.choose k : ℝ) ≤ (T : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k T
    have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
      rw [Real.exp_one_pow]
      exact Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
    have h3 : (T : ℝ) ^ k / k.factorial = ((T : ℝ) / k) ^ k * ((k : ℝ) ^ k / k.factorial) := by
      have : (k : ℝ) ≠ 0 := by positivity
      rw [div_pow]
      field_simp
    rw [h3] at h1
    refine h1.trans ?_
    rw [mul_div_assoc, mul_pow, mul_comm (Real.exp 1 ^ k)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hbase : Real.exp 1 * T / k * (R * ((m : ℝ) + 1) * p) ≤ 1 / 2 := by
    have hsq : (6 * m * Real.sqrt p * T) ^ 2 ≤ (k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbig 2
    have hsq' : 36 * (m : ℝ) ^ 2 * p * (T : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have e : (6 * m * Real.sqrt p * T) ^ 2 = 36 * (m : ℝ) ^ 2 * p * (T : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hp]
        ring
      rwa [e] at hsq
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have hmm : ((m : ℝ) + 2) * ((m : ℝ) + 1) ≤ 6 * (m : ℝ) ^ 2 := by nlinarith
    have h1 : Real.exp 1 * (((m : ℝ) + 2) * ((m : ℝ) + 1)) ≤ 18 * (m : ℝ) ^ 2 := by
      calc Real.exp 1 * (((m : ℝ) + 2) * ((m : ℝ) + 1)) ≤ 3 * (6 * (m : ℝ) ^ 2) :=
            mul_le_mul he hmm (by positivity) (by norm_num)
        _ = 18 * (m : ℝ) ^ 2 := by ring
    have e : Real.exp 1 * T / k * (R * ((m : ℝ) + 1) * p)
        = Real.exp 1 * (((m : ℝ) + 2) * ((m : ℝ) + 1)) * (p * (T : ℝ) ^ 2) / (k : ℝ) ^ 2 := by
      rw [hR]
      have : (k : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ p * (T : ℝ) ^ 2 by positivity)
    linarith
  have e : Q ^ (k + 1) * ((m : ℝ) + 1) ^ k / ((m : ℝ) * T + 1) * p ^ k
      = Q ^ (k + 1) / ((m : ℝ) * T + 1) * (((m : ℝ) + 1) ^ k * p ^ k) := by ring
  rw [e]
  calc (T.choose k : ℝ) * (Q ^ (k + 1) / ((m : ℝ) * T + 1) * (((m : ℝ) + 1) ^ k * p ^ k))
      ≤ (Real.exp 1 * T / k) ^ k * (R ^ k * (((m : ℝ) + 1) ^ k * p ^ k)) :=
        mul_le_mul hch (mul_le_mul_of_nonneg_right hQpow (by positivity)) (by positivity)
          (by positivity)
    _ = (Real.exp 1 * T / k * (R * ((m : ℝ) + 1) * p)) ^ k := by
        rw [mul_pow (Real.exp 1 * T / k), mul_pow (R * ((m : ℝ) + 1)), mul_pow R, mul_assoc (R ^ k)]
    _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (by positivity) hbase k

lemma P1_RestrictLimit_geom (T : ℕ) :
    ∑ k ∈ Finset.Ioc 0 T, (1 / 2 : ℝ) ^ k = 1 - (1 / 2) ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le T), ih, pow_succ]
    ring

/-- The mean number of blocks among `T` that show the event. -/
lemma P1_RestrictLimit_mean (hBP : BlockProduct) {lam : ℝ} (hlam : 0 < lam) (m T : ℕ)
    (hm : 1 ≤ m) (A : Set (Fin m → Bool)) :
    ∑ j ∈ Finset.range T, piFin lam (m * T) {x | block (m * j) m x ∈ A}
      ≤ 6 * m * Real.sqrt (piFin lam m A) * T + 2 := by
  classical
  set p := piFin lam m A with hpdef
  have hp : 0 ≤ p := P1_RestrictLimit_nonneg hlam m A
  set w : (seg 1 (m * T) → Bool) → ℝ := fun y => wired 1 lam (seg 1 (m * T)) y with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => wired_nonneg lawIsProbability le_rfl hlam _ y
  have hw1 : ∑ y, w y = 1 := sum_wired lawIsProbability le_rfl hlam _
  set rd : (seg 1 (m * T) → Bool) → Fin (m * T) → Bool := fun y i => y (segSite (m * T) i)
    with hrd
  have hpi : ∀ B : Set (Fin (m * T) → Bool),
      piFin lam (m * T) B = ∑ y, if rd y ∈ B then w y else 0 := by
    intro B
    unfold piFin
    rw [Finset.sum_filter]
  set Y : (seg 1 (m * T) → Bool) → ℕ := fun y =>
    ((Finset.range T).filter fun j => block (m * j) m (rd y) ∈ A).card with hY
  have hL : ∑ j ∈ Finset.range T, piFin lam (m * T) {x | block (m * j) m x ∈ A}
      = ∑ y, w y * Y y := by
    simp only [hpi, Set.mem_ofPred_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  set K := ⌈6 * m * Real.sqrt p * T⌉₊ with hK
  have htail : ∀ k ∈ Finset.Ioc K T,
      (∑ y, if k ≤ Y y then w y else 0) ≤ (1 / 2) ^ k := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hbig : 6 * m * Real.sqrt p * T ≤ k :=
      (Nat.le_ceil _).trans (by rw [← hK]; exact_mod_cast hk.1.le)
    have hunion : (∑ y, if k ≤ Y y then w y else 0)
        ≤ ∑ S ∈ (Finset.range T).powersetCard k,
            piFin lam (m * T) {x | ∀ j ∈ S, block (m * j) m x ∈ A} := by
      simp only [hpi, Set.mem_ofPred_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      have hnn : ∀ S ∈ (Finset.range T).powersetCard k,
          0 ≤ if ∀ j ∈ S, block (m * j) m (rd y) ∈ A then w y else 0 := by
        intro S _
        split
        · exact hw0 y
        · exact le_rfl
      split
      · rename_i h
        obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq h
        have hSm : S ∈ (Finset.range T).powersetCard k :=
          Finset.mem_powersetCard.2 ⟨hS.trans (Finset.filter_subset _ _), hcard⟩
        have hall : ∀ j ∈ S, block (m * j) m (rd y) ∈ A := fun j hj =>
          (Finset.mem_filter.1 (hS hj)).2
        have h1 := Finset.single_le_sum hnn hSm
        rw [ite_eq_left hall] at h1
        convert h1
      · convert Finset.sum_nonneg hnn
    refine hunion.trans ?_
    have hterm : ∀ S ∈ (Finset.range T).powersetCard k,
        piFin lam (m * T) {x | ∀ j ∈ S, block (m * j) m x ∈ A}
          ≤ (((m : ℝ) * T + k + 1) / (k + 1)) ^ (k + 1) * ((m : ℝ) + 1) ^ k
              / ((m : ℝ) * T + 1) * p ^ k := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have := P1_RestrictLimit_blocks hBP hlam m T A S hS.1
      rwa [hS.2] at this
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
    exact P1_RestrictLimit_count m T k hm (by omega) hk.2 p hp hbig
  have hpoint : ∀ y, w y * Y y ≤ w y * K + ∑ k ∈ Finset.Ioc K T, if k ≤ Y y then w y else 0 := by
    intro y
    have hYT : Y y ≤ T := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_range]
    have hf : (Finset.Ioc K T).filter (fun k => k ≤ Y y) = Finset.Ioc K (Y y) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    rw [← Finset.sum_filter, hf, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
      mul_comm (((Y y - K : ℕ)) : ℝ), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 y)
    exact_mod_cast (by omega : Y y ≤ K + (Y y - K))
  have hsum : ∑ y, w y * Y y ≤ K + 1 := by
    refine (Finset.sum_le_sum fun y _ => hpoint y).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.sum_comm]
    refine add_le_add le_rfl ((Finset.sum_le_sum htail).trans ?_)
    have h1 : ∑ k ∈ Finset.Ioc K T, (1 / 2 : ℝ) ^ k ≤ ∑ k ∈ Finset.Ioc 0 T, (1 / 2 : ℝ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (Nat.zero_le K))
        fun _ _ _ => by positivity
    rw [P1_RestrictLimit_geom] at h1
    have : (0 : ℝ) ≤ (1 / 2) ^ T := by positivity
    linarith
  have hKr : (K : ℝ) ≤ 6 * m * Real.sqrt p * T + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  rw [hL]
  linarith

theorem P1_RestrictLimit_holds : P1_RestrictLimit := by
  intro hBP
  refine ⟨6, by norm_num, fun lam hlam μ hμ x m hm A => ?_⟩
  change μ.real (Lib_WiredLimit_ev x m A) ≤ _
  rw [Lib_WiredLimit_invariant hμ x 1 m A]
  set L := μ.real (Lib_WiredLimit_ev 1 m A) with hLdef
  set c := 6 * (m : ℝ) * Real.sqrt (piFin lam m A) with hc
  have hc0 : 0 ≤ c := by positivity
  by_contra hcon
  rw [not_le] at hcon
  set δ := L - c with hδ
  have hδ0 : 0 < δ := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hev : ∀ᶠ V in atTop, L - δ / 2 < prob lam V (Lib_WiredLimit_ev 1 m A) :=
    (P1_RestrictLimit_tendsto hμ 1 m A).eventually (lt_mem_nhds (by linarith))
  obtain ⟨V0, hV0⟩ := eventually_atTop.1 hev
  set R := V0.sup (fun v : Site 1 => (v 0).natAbs) with hR
  obtain ⟨T, hT⟩ := exists_nat_gt (((2 * R + 1 : ℕ) * L + 2) / (δ / 2) + (2 * R + 1 : ℕ))
  have hA : (0 : ℝ) ≤ ((2 * R + 1 : ℕ) * L + 2) / (δ / 2) := by positivity
  have hTR : 2 * R + 1 < T := by
    have : ((2 * R + 1 : ℕ) : ℝ) < T := by linarith
    exact_mod_cast this
  have hgood : ∀ j ∈ Finset.Ico (R + 1) (T - R),
      L - δ / 2 ≤ piFin lam (m * T) {y | block (m * j) m y ∈ A} := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjT : j < T := by omega
    have h1 : j ≤ m * j := Nat.le_mul_of_pos_left j hm
    have h2 : T - j ≤ m * (T - j) := Nat.le_mul_of_pos_left _ hm
    have h3 : m * (T - j) + m * j = m * T := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hjT.le]
    have hsub : V0 ⊆ seg (1 + -((m * j : ℕ) : ℤ)) (m * T) := by
      intro v hv
      have hvR : (v 0).natAbs ≤ R := Finset.le_sup (f := fun v : Site 1 => (v 0).natAbs) hv
      refine Finset.mem_map.2 ⟨v 0, Finset.mem_Ico.2 (by omega), ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    have h4 := (hV0 _ hsub).le
    rw [← P1_RestrictLimit_segShift 1 (-((m * j : ℕ) : ℤ)), P1_RestrictLimit_translate] at h4
    refine h4.trans (le_of_eq ?_)
    rw [P1_RestrictLimit_piFin_prob]
    congr 1
    ext ω
    have e1 : (fun i : Fin m => ω ((fun _ => 1 + (i.1 : ℤ)) - fun _ => -((m * j : ℕ) : ℤ)))
        = block (m * j) m (fun i : Fin (m * T) => ω fun _ => 1 + (i.1 : ℤ)) := by
      funext t
      have hlt : m * j + t.1 < m * T := by
        have h5 : m * (j + 1) ≤ m * T := Nat.mul_le_mul_left m hjT
        have h6 := t.2
        rw [Nat.mul_add, mul_one] at h5
        omega
      simp only [block, hlt, dite_true]
      congr 1
      funext _
      change 1 + (t.1 : ℤ) - -((m * j : ℕ) : ℤ) = 1 + ((m * j + t.1 : ℕ) : ℤ)
      push_cast
      ring
    change (fun i : Fin m => ω ((fun _ => 1 + (i.1 : ℤ)) - fun _ => -((m * j : ℕ) : ℤ))) ∈ A
      ↔ block (m * j) m (fun i : Fin (m * T) => ω fun _ => 1 + (i.1 : ℤ)) ∈ A
    rw [e1]
  have hlow : ((T - (2 * R + 1) : ℕ) : ℝ) * (L - δ / 2)
      ≤ ∑ j ∈ Finset.range T, piFin lam (m * T) {y | block (m * j) m y ∈ A} := by
    have h1 := Finset.card_nsmul_le_sum _ _ _ hgood
    have h2 : (Finset.Ico (R + 1) (T - R)).card = T - (2 * R + 1) := by
      rw [Nat.card_Ico]
      omega
    rw [h2, nsmul_eq_mul] at h1
    refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
      P1_RestrictLimit_nonneg hlam _ _)
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact Finset.mem_range.2 (by omega)
  have hup := P1_RestrictLimit_mean hBP hlam m T hm A
  rw [← hc] at hup
  have h := hlow.trans hup
  rw [Nat.cast_sub hTR.le] at h
  have hT' : ((2 * R + 1 : ℕ) * L + 2) / (δ / 2) < (T : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [div_lt_iff₀ (by linarith)] at hT'
  have hLδ : L - δ / 2 = c + δ / 2 := by rw [hδ]; ring
  rw [hLδ] at h
  have h5 : ((2 * R + 1 : ℕ) : ℝ) * (c + δ / 2) ≤ ((2 * R + 1 : ℕ) : ℝ) * L :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  nlinarith

end ArwHyper
