/-
`WeightStmt` (o.302-303). The line of a redirected tree gets fresh data: a marked tree with fresh
data for the line gives a redirected tree, and the old data of the line are kept aside. This map is
injective once the set of the later deliveries to `j` and the old direction into `j` are recorded.
The weight changes by a bounded factor, and the new direction into the line costs `tau`.
-/
import HighDimSeeded.Lower.Proofs.Shared.ReleaseTree
import HighDimSeeded.Lower.Proofs.Shared.TStep
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## The weight of one datum -/

private noncomputable def mu (lam p : ℝ) (x : TreeDatum d) : ℝ := (oneLaw d lam p).real {x}

private lemma coin_single {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (coin x).real {b} = if b then x else 1 - x := by
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  unfold Measure.real coin
  cases b <;> simp [hx.1, h1]

private lemma unif_single (e : Fin d × Bool) :
    ((((2 * d : ℕ) : ℝ≥0∞))⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e).real {e} = tauOf d := by
  unfold Measure.real
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_mul, mul_one]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  unfold tauOf
  push_cast
  rw [one_div]

private lemma mu_eq {lam p : ℝ} (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (x : TreeDatum d) :
    mu lam p x = (if x.1 then sOf lam else 1 - sOf lam) *
      ∏ k : Fin 2, (tauOf d * if (x.2 k).2 then p else 1 - p) := by
  have hc : coin01 p = coin p := (TreeLaw.coin_eq_coin01 hp).symm
  have : IsProbabilityMeasure (coin p) := hc ▸ inferInstance
  have : IsProbabilityMeasure (coin (sOf lam)) := by
    have h : coin01 (sOf lam) = coin (sOf lam) := by
      unfold coin01
      rw [min_eq_left (TreeLaw.sOf_mem_Icc hlam).2, max_eq_right (TreeLaw.sOf_mem_Icc hlam).1]
    exact h ▸ inferInstance
  have : IsFiniteMeasure
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Finset.univ_eq_empty, Finset.sum_empty, smul_zero]
      infer_instance
    · exact Measure.smul_finite _ (ENNReal.inv_ne_top.2 (by exact_mod_cast (by omega : 2 * d ≠ 0)))
  unfold mu oneLaw
  rw [hc]
  obtain ⟨a, f⟩ := x
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod, coin_single (TreeLaw.sOf_mem_Icc hlam)]
  congr 1
  unfold Measure.real
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  change (Measure.prod _ (coin p)).real {f k} = tauOf d * if (f k).2 then p else 1 - p
  generalize f k = y
  obtain ⟨e, c⟩ := y
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod, unif_single, coin_single hp]

private lemma sum_dir {p : ℝ} (hd : 0 < d) :
    ∑ y : (Fin d × Bool) × Bool, tauOf d * (if y.2 then p else 1 - p) = 1 := by
  have h : ∀ e : Fin d × Bool, ∑ b : Bool, tauOf d * (if b then p else 1 - p) = tauOf d := by
    intro e
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  unfold tauOf
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

private lemma sum_mu {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x : TreeDatum d, mu lam p x = 1 := by
  have h : ∑ f : Fin 2 → (Fin d × Bool) × Bool,
      ∏ k : Fin 2, (tauOf d * if (f k).2 then p else 1 - p) = 1 := by
    rw [← Fintype.prod_sum fun (_ : Fin 2) (y : (Fin d × Bool) × Bool) =>
      tauOf d * if y.2 then p else 1 - p]
    simp only [sum_dir hd, Finset.prod_const_one]
  calc ∑ x : TreeDatum d, mu lam p x
      = ∑ x : TreeDatum d, (if x.1 then sOf lam else 1 - sOf lam) *
          ∏ k : Fin 2, (tauOf d * if (x.2 k).2 then p else 1 - p) :=
        Finset.sum_congr rfl fun x _ => mu_eq hlam hp x
    _ = (∑ a : Bool, if a then sOf lam else 1 - sOf lam) *
          ∑ f : Fin 2 → (Fin d × Bool) × Bool,
            ∏ k : Fin 2, (tauOf d * if (f k).2 then p else 1 - p) := by
        rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    _ = 1 := by
        rw [h, mul_one, Fintype.sum_bool]
        simp

/-! ## Walks which avoid `j` -/

/-- The first `k` steps of `g` from `x` stay away from `j`. -/
private def Av (j : Torus d n) : (k : ℕ) → Torus d n → (Fin k → Fin d × Bool) → Prop
  | 0, _, _ => True
  | k + 1, x, g => tstep x (g 0) ≠ j ∧ Av j k (tstep x (g 0)) (Fin.tail g)

open scoped Classical in
private lemma av_card (j : Torus d n) (k : ℕ) : ∀ x : Torus d n,
    (2 * d - 2) ^ k ≤ (Finset.univ.filter fun g : Fin k → Fin d × Bool => Av j k x g).card := by
  induction k with
  | zero =>
    intro x
    simp [Av]
  | succ k ih =>
    intro x
    set G := Finset.univ.filter fun e : Fin d × Bool => ¬tstep x e = j with hG
    have hGc : 2 * d - 2 ≤ G.card := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin d × Bool))) (fun e => tstep x e = j)
      have h2 := bad_card x j
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
      rw [hG]
      omega
    have h1 : (2 * d - 2) ^ (k + 1)
        ≤ (G.sigma fun e => Finset.univ.filter fun g => Av j k (tstep x e) g).card := by
      rw [Finset.card_sigma, pow_succ']
      refine (Nat.mul_le_mul_right _ hGc).trans ?_
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun e _ => ih _
    refine h1.trans (Finset.card_le_card_of_injOn (fun q => Fin.cons q.1 q.2) ?_ ?_)
    · rintro ⟨e, g⟩ hq
      rw [Finset.mem_coe, Finset.mem_sigma] at hq
      simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Av, Fin.cons_zero, Fin.tail_cons]
      exact hq
    · rintro ⟨e, g⟩ _ ⟨e', g'⟩ _ h
      obtain ⟨rfl, rfl⟩ := Fin.cons_inj.1 h
      rfl

/-- The site after the first `l + 1` steps. -/
private def walkAt {k : ℕ} (x : Torus d n) (g : Fin k → Fin d × Bool) (l : ℕ) : Torus d n :=
  ((List.ofFn g).take (l + 1)).foldl tstep x

private lemma av_sites (j : Torus d n) (k : ℕ) : ∀ (x : Torus d n) (g : Fin k → Fin d × Bool),
    Av j k x g → ∀ l < k, walkAt x g l ≠ j := by
  induction k with
  | zero => intro x g _ l hl; omega
  | succ k ih =>
    intro x g h l hl
    unfold walkAt
    rw [List.ofFn_succ, List.take_succ_cons, List.foldl_cons]
    cases l with
    | zero => exact h.1
    | succ l => exact ih _ _ h.2 l (by omega)

private lemma walkAt_zero {k : ℕ} (x : Torus d n) (g : Fin (k + 1) → Fin d × Bool) :
    walkAt x g 0 = tstep x (g 0) := by
  simp [walkAt, List.ofFn_succ]

private lemma walkAt_succ {k : ℕ} (x : Torus d n) (g : Fin k → Fin d × Bool) (l : ℕ)
    (h : l + 1 < k) : walkAt x g (l + 1) = tstep (walkAt x g l) (g ⟨l + 1, h⟩) := by
  unfold walkAt
  rw [List.take_add_one (i := l + 1), List.getElem?_eq_getElem (by simpa using h),
    List.foldl_append]
  simp

/-! ## The surgery -/

theorem WeightStmt_holds : WeightStmt := by
  classical
  intro lam hlam b₀ _ p₀ hp₀
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  set δ := min (sOf lam) (1 - sOf lam) with hδ
  have hδ0 : 0 < δ := lt_min hs0 (by linarith)
  set c : ℝ := (δ * p₀ / 2) ^ (b₀ + 1) with hc
  have hc0 : 0 < c := by positivity
  set Λ : ℝ := max 1 lam with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  set N := Fintype.card (Addr b₀) with hN
  refine ⟨Λ ^ N * 2 ^ (N + 1) / c, by positivity, 2, fun d hd => ⟨0, fun n _ p hp st j _ t₀ w
    hw1 hwb g hg0 hmono => ?_⟩⟩
  have hd0 : 0 < d := by omega
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2.le⟩
  have hτ0 : 0 ≤ tauOf d := by unfold tauOf; positivity
  obtain ⟨u, i, rfl⟩ : ∃ u i, w = u ++ [i] := by
    have hne : w ≠ [] := by
      rintro rfl
      simp at hw1
    exact ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have hdl : (u ++ [i]).dropLast = u := by simp
  have hgl : (u ++ [i]).getLastD 0 = i := by simp
  have hwl : (u ++ [i]).length = u.length + 1 := by simp
  set L := b₀ - (u ++ [i]).length with hL
  have hlen : ∀ l, (lineAdr (u ++ [i]) l).length = u.length + 1 + l := by
    intro l
    simp [lineAdr]
    omega
  let a : Fin (L + 1) → Addr b₀ := fun l => ⟨lineAdr (u ++ [i]) l.val, by
    rw [hlen]
    have := l.isLt
    omega⟩
  have ha : Function.Injective a := by
    intro l l' h
    have h' := congrArg (fun v : Addr b₀ => v.1.length) h
    simp only [a, hlen] at h'
    exact Fin.ext (by omega)
  let u0 : Addr b₀ := ⟨u, by omega⟩
  have hau : ∀ l, a l ≠ u0 := by
    intro l h
    have h' := congrArg (fun v : Addr b₀ => v.1.length) h
    simp only [a, u0, hlen] at h'
    omega
  set T : (Addr b₀ → TreeDatum d) → List (Fin 2) → TreeDatum d := fun σ => extT t₀ σ with hT
  have hTin : ∀ (σ : Addr b₀ → TreeDatum d) (v : List (Fin 2)) (h : v.length ≤ b₀),
      T σ v = σ ⟨v, h⟩ := fun σ v h => dite_eq_left h
  let R : (Addr b₀ → TreeDatum d) → Finset (Addr b₀) := fun σ =>
    Finset.univ.filter fun v => v.1 ∈ runAt (T σ) st j b₀ (u ++ [i])
  let y : (Addr b₀ → TreeDatum d) → Torus d n := fun σ =>
    tstep j ((parentDir (T σ) (u ++ [i])).1, !(parentDir (T σ) (u ++ [i])).2)
  -- the choices: the directions, the last direction and the second children
  let K := (Fin (L + 1) → Fin d × Bool) × (Fin d × Bool) × (Fin (L + 1) → (Fin d × Bool) × Bool)
  let dir : K → Fin (L + 1) → Fin d × Bool := fun q l =>
    if h : l.val + 1 < L + 1 then q.1 ⟨l.val + 1, h⟩ else q.2.1
  let bit : (Addr b₀ → TreeDatum d) → (Fin (L + 1) → Fin d × Bool) → Fin (L + 1) → Bool :=
    fun σ e l => decide (seenBy (T σ) st j (u ++ [i]) l.val (walkAt (y σ) e l.val) = none)
  let z : (Addr b₀ → TreeDatum d) → K → Fin (L + 1) → TreeDatum d := fun σ q l =>
    (bit σ q.1 l, fun k => if k = 0 then (dir q l, true) else q.2.2 l)
  let Φ : (Addr b₀ → TreeDatum d) → K → Addr b₀ → TreeDatum d := fun σ q v =>
    if v = u0 then ((σ v).1, Function.update (σ v).2 i (q.1 0, true))
    else if h : ∃ l, v = a l then z σ q h.choose
    else if v ∈ R σ then (false, (σ v).2) else σ v
  have hΦu : ∀ σ q, Φ σ q u0 = ((σ u0).1, Function.update (σ u0).2 i (q.1 0, true)) :=
    fun σ q => ite_eq_left rfl
  have hΦa : ∀ σ q l, Φ σ q (a l) = z σ q l := by
    intro σ q l
    have h : ∃ l', a l = a l' := ⟨l, rfl⟩
    simp only [Φ, ite_eq_right (hau l), dite_eq_left h]
    rw [← ha h.choose_spec]
  have hΦo : ∀ σ q v, v ≠ u0 → (∀ l, v ≠ a l) →
      Φ σ q v = if v ∈ R σ then (false, (σ v).2) else σ v := by
    intro σ q v h1 h2
    have h : ¬∃ l, v = a l := fun ⟨l, hl⟩ => h2 l hl
    simp only [Φ, ite_eq_right h1, dite_eq_right h]
  set Mk := Finset.univ.filter fun σ : Addr b₀ → TreeDatum d =>
    Marked (T σ) st j b₀ (u ++ [i]) with hMk
  set Im := Finset.univ.filter fun σ' : Addr b₀ → TreeDatum d =>
    ∃ σ : Addr b₀ → TreeDatum d, Marked (T σ) st j b₀ (u ++ [i]) ∧
      Redirect (T σ) st j b₀ (u ++ [i]) (T σ') with hIm
  -- facts of a marked tree
  have hF : ∀ σ, Marked (T σ) st j b₀ (u ++ [i]) →
      ((T σ u).2 i).2 = true ∧ tstep (siteOf (T σ) j u) ((T σ u).2 i).1 = j ∧
      y σ = siteOf (T σ) j u ∧
      ∀ v ∈ runAt (T σ) st j b₀ (u ++ [i]), (T σ v).1 = true ∧ u.length + 1 ≤ v.length ∧
        v.length ≤ b₀ ∧ ∀ l, v ≠ lineAdr (u ++ [i]) l := by
    intro σ hM
    obtain ⟨_, pre, post, hsplit, hbit, hstate, hpost⟩ := hM
    have hw : (j, u ++ [i]) ∈ trace (T σ) st j b₀ := by rw [hsplit]; simp
    obtain ⟨k, _, hk⟩ := mem_trace.1 hw
    have hsite : tstep (siteOf (T σ) j u) ((T σ u).2 i).1 = j := by
      rw [← siteOf_snoc]
      exact (levels_site (T σ) st j k _ hk).symm
    have hret : ((T σ u).2 i).2 = true := by
      obtain ⟨b, i', h1, h2⟩ := levels_retained (T σ) st j k _ hk
      obtain ⟨rfl, h3⟩ := List.append_inj' h1 rfl
      obtain rfl : i = i' := by simpa using h3
      exact h2
    refine ⟨hret, hsite, ?_, fun v hv => ?_⟩
    · have h1 : parentDir (T σ) (u ++ [i]) = ((T σ u).2 i).1 := by
        unfold parentDir
        rw [hdl, hgl]
      simp only [y, h1]
      conv_lhs => arg 1; rw [← hsite]
      exact tstep_back _ _
    obtain ⟨pre', post', hsplit', hv'⟩ := hv
    obtain ⟨_, rfl⟩ := trace_split_unique hsplit hsplit'
    have hvt : (j, v) ∈ trace (T σ) st j b₀ := by
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hv')
    have hsorted := trace_sorted (T σ) st j b₀
    rw [hsplit, List.pairwise_append, List.pairwise_cons] at hsorted
    have hnodup := trace_nodup (T σ) st j b₀
    rw [hsplit, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup
    have hvw : v ≠ u ++ [i] := fun h =>
      hnodup.2.1.1 (h ▸ List.mem_map_of_mem (f := Prod.snd) hv')
    have h1 := hsorted.2.1.1 _ hv'
    rw [hwl] at h1
    refine ⟨hpost _ hv' rfl, h1, (trace_length _ _ _ _ _ hvt).2, fun l hl => ?_⟩
    cases l with
    | zero => exact hvw (by simpa [lineAdr] using hl)
    | succ l =>
      obtain ⟨k', _, hk'⟩ := mem_trace.1 hvt
      refine no_descendants hsplit hbit hstate 0 k' _ hk' ?_
      change (u ++ [i]) ++ [0] <+: v
      rw [hl]
      exact ⟨List.replicate l 0, by simp [lineAdr, List.replicate_succ]⟩
  -- the redirected tree
  have hred : ∀ σ q, Marked (T σ) st j b₀ (u ++ [i]) → Av j (L + 1) (y σ) q.1 →
      Redirect (T σ) st j b₀ (u ++ [i]) (T (Φ σ q)) := by
    intro σ q hM hav
    obtain ⟨_, _, _, hR⟩ := hF σ hM
    have hu' : T (Φ σ q) u = Φ σ q u0 := hTin _ _ u0.2
    have hline : ∀ (l : ℕ) (hl : l < L + 1),
        T (Φ σ q) (lineAdr (u ++ [i]) l) = z σ q ⟨l, hl⟩ :=
      fun l hl => (hTin _ _ (a ⟨l, hl⟩).2).trans (hΦa σ q ⟨l, hl⟩)
    have hwalk : ∀ l ≤ L, lineSite (T (Φ σ q)) (u ++ [i]) (y σ) (q.1 0) l
        = walkAt (y σ) q.1 l := by
      intro l
      induction l with
      | zero => intro _; rw [walkAt_zero]; rfl
      | succ l ih =>
        intro hl
        rw [walkAt_succ _ _ l (by omega), lineSite, ih (by omega), hline l (by omega)]
        have h : l + 1 < L + 1 := by omega
        simp only [z, dir, ite_true, dite_eq_left h]
    unfold Redirect
    simp only [hdl, hgl, ← hL]
    refine ⟨fun v h1 h2 h3 => ?_, ?_, fun k hk => ?_, ?_, fun l hl => ?_, fun v hv => ?_⟩
    · by_cases h : v.length ≤ b₀
      · rw [hTin _ _ h, hTin _ _ h, hΦo σ q ⟨v, h⟩ (fun e => h1 (congrArg Subtype.val e))
          (fun l e => h2 l.val (by omega) (congrArg Subtype.val e)),
          ite_eq_right (by simpa [R] using h3)]
      · simp only [hT, extT, dite_eq_right h]
    · rw [hu', hΦu, hTin _ _ u0.2]
    · rw [hu', hΦu, hTin _ _ u0.2]
      exact Function.update_of_ne hk _ _
    · rw [hu', hΦu]
      simp
    · have he : ((T (Φ σ q) u).2 i).1 = q.1 0 := by
        rw [hu', hΦu]
        simp
      rw [he, hline l (by omega)]
      change lineSite _ _ (y σ) _ _ ≠ j ∧
        _ = decide (seenBy _ _ _ _ _ (lineSite _ _ (y σ) _ _) = none) ∧ _
      rw [hwalk l hl]
      exact ⟨av_sites j _ _ _ hav l (by omega), rfl, by simp [z]⟩
    · obtain ⟨_, h1, h2, h3⟩ := hR v hv
      have hv0 : (⟨v, h2⟩ : Addr b₀) ≠ u0 := by
        intro e
        have := congrArg (fun v : Addr b₀ => v.1.length) e
        simp only [u0] at this
        omega
      rw [hTin _ _ h2, hTin _ _ h2, hΦo σ q ⟨v, h2⟩ hv0
        (fun l e => h3 l.val (congrArg Subtype.val e)), ite_eq_left (by simpa [R] using hv)]
      exact ⟨rfl, rfl⟩
  -- the fresh data have weight at least `c`
  set Ch : (Addr b₀ → TreeDatum d) → Finset K := fun σ =>
    Finset.univ.filter fun q => Av j (L + 1) (y σ) q.1 with hCh
  have hgood : ∀ σ, c ≤ ∑ q ∈ Ch σ, tauOf d * ∏ l, mu lam p (z σ q l) := by
    intro σ
    set G := Finset.univ.filter fun e : Fin (L + 1) → Fin d × Bool => Av j (L + 1) (y σ) e with hG
    have hChG : Ch σ = G ×ˢ (Finset.univ ×ˢ Finset.univ) := by
      ext ⟨e, r⟩
      simp only [hCh, hG, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
        fun h => (Finset.mem_filter.1 (Finset.mem_product.1 h).1).2⟩
    have hsum : ∀ e ∈ G, ∀ eL : Fin d × Bool, (δ * (tauOf d * p₀)) ^ (L + 1)
        ≤ ∑ c1 : Fin (L + 1) → (Fin d × Bool) × Bool, ∏ l, mu lam p (z σ (e, eL, c1) l) := by
      intro e _ eL
      have h1 : ∀ c1 : Fin (L + 1) → (Fin d × Bool) × Bool, ∏ l, mu lam p (z σ (e, eL, c1) l)
          = ∏ l, ((if bit σ e l then sOf lam else 1 - sOf lam) * (tauOf d * p) *
              (tauOf d * if (c1 l).2 then p else 1 - p)) := by
        intro c1
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [mu_eq hlam hp1, Fin.prod_univ_two]
        simp only [z, ite_true, one_ne_zero, ite_false]
        ring
      simp only [h1]
      rw [← Fintype.prod_sum fun (l : Fin (L + 1)) (x : (Fin d × Bool) × Bool) =>
        (if bit σ e l then sOf lam else 1 - sOf lam) * (tauOf d * p) *
          (tauOf d * if x.2 then p else 1 - p)]
      simp only [← Finset.mul_sum, sum_dir hd0, mul_one]
      calc (δ * (tauOf d * p₀)) ^ (L + 1) = ∏ _l : Fin (L + 1), δ * (tauOf d * p₀) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun l _ => ?_
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hp.1 hτ0) (by positivity) ?_
          · split
            · exact min_le_left _ _
            · exact min_le_right _ _
          · split <;> linarith
    have h2 : (G.card : ℝ) * (2 * d : ℕ) * (δ * (tauOf d * p₀)) ^ (L + 1)
        ≤ ∑ q ∈ Ch σ, ∏ l, mu lam p (z σ q l) := by
      rw [hChG, Finset.sum_product]
      have : ∀ e ∈ G, ((2 * d : ℕ) : ℝ) * (δ * (tauOf d * p₀)) ^ (L + 1)
          ≤ ∑ q ∈ (Finset.univ : Finset (Fin d × Bool)) ×ˢ Finset.univ,
              ∏ l, mu lam p (z σ (e, q) l) := by
        intro e he
        rw [Finset.sum_product]
        refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun eL _ => hsum e he eL)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.mul_comm d]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum this)
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have h3 : ((2 * d - 2 : ℕ) : ℝ) ^ (L + 1) ≤ (G.card : ℝ) := by
      exact_mod_cast av_card j (L + 1) (y σ)
    have h4 : (1 : ℝ) / 2 ≤ ((2 * d - 2 : ℕ) : ℝ) * tauOf d := by
      have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
      rw [Nat.cast_sub (by omega)]
      unfold tauOf
      push_cast
      rw [mul_one_div, div_le_div_iff₀ two_pos (by positivity)]
      linarith
    have h5 : tauOf d * ((2 * d : ℕ) : ℝ) = 1 := by
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      unfold tauOf
      push_cast
      field_simp
    rw [← Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hτ0)
    have h6 : c ≤ (δ * p₀ / 2) ^ (L + 1) := by
      have hδ1 : δ ≤ 1 := (min_le_left _ _).trans hs1.le
      have hp01 : p₀ ≤ 1 := hp.1.trans hp1.2
      have : δ * p₀ ≤ 1 * 1 := mul_le_mul hδ1 hp01 hp₀.le zero_le_one
      exact pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
    refine h6.trans ?_
    calc (δ * p₀ / 2) ^ (L + 1) = (1 / 2) ^ (L + 1) * (δ * p₀) ^ (L + 1) := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (((2 * d - 2 : ℕ) : ℝ) * tauOf d) ^ (L + 1) * (δ * p₀) ^ (L + 1) := by
          gcongr
      _ = ((2 * d - 2 : ℕ) : ℝ) ^ (L + 1) * (δ * (tauOf d * p₀)) ^ (L + 1) := by
          rw [← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ (G.card : ℝ) * (δ * (tauOf d * p₀)) ^ (L + 1) := by gcongr
      _ = tauOf d * ((G.card : ℝ) * (2 * d : ℕ) * (δ * (tauOf d * p₀)) ^ (L + 1)) := by
          linear_combination (-(G.card : ℝ) * (δ * (tauOf d * p₀)) ^ (L + 1)) * h5
  -- the weights of a tree and of its redirected tree
  have hmu0 : ∀ x : TreeDatum d, 0 ≤ mu lam p x := fun x => measureReal_nonneg
  have hwt : ∀ σ : Addr b₀ → TreeDatum d, wtT lam p σ = ∏ v, mu lam p (σ v) := fun σ => rfl
  have hwt0 : ∀ σ : Addr b₀ → TreeDatum d, 0 ≤ wtT lam p σ :=
    fun σ => Finset.prod_nonneg fun v _ => hmu0 _
  have hw : ∀ σ q, Marked (T σ) st j b₀ (u ++ [i]) →
      wtT lam p σ * (tauOf d * ∏ l, mu lam p (z σ q l))
        ≤ Λ ^ N * tauOf d * (wtT lam p (Φ σ q) * ∏ l, mu lam p (σ (a l))) := by
    intro σ q hM
    obtain ⟨hret, _, _, hR⟩ := hF σ hM
    set A := Finset.univ.image a with hA
    have h1 : ∏ l, mu lam p (z σ q l) = ∏ v ∈ A, mu lam p (Φ σ q v) := by
      rw [hA, Finset.prod_image ha.injOn]
      simp only [hΦa]
    have h2 : ∏ l, mu lam p (σ (a l)) = ∏ v ∈ A, mu lam p (σ v) := by
      rw [hA, Finset.prod_image ha.injOn]
    have h3 : ∀ v ∈ Aᶜ, mu lam p (σ v) ≤ Λ * mu lam p (Φ σ q v) := by
      intro v hv
      have hva : ∀ l, v ≠ a l := fun l e =>
        Finset.mem_compl.1 hv (e ▸ Finset.mem_image_of_mem a (Finset.mem_univ l))
      have hsame : mu lam p (σ v) = mu lam p (Φ σ q v) →
          mu lam p (σ v) ≤ Λ * mu lam p (Φ σ q v) := fun e =>
        e ▸ le_mul_of_one_le_left (hmu0 _) hΛ1
      by_cases hvu : v = u0
      · refine hsame ?_
        subst hvu
        rw [hΦu, mu_eq hlam hp1, mu_eq hlam hp1]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hk : k = i
        · subst hk
          have h : ((σ u0).2 k).2 = true := by
            rw [← hTin σ u u0.2]
            exact hret
          simp only [Function.update_self, h]
        · simp only [Function.update_of_ne hk]
      · rw [hΦo σ q v hvu hva] at hsame ⊢
        by_cases hvR : v ∈ R σ
        · rw [ite_eq_left hvR]
          have hb : (σ v).1 = true := by
            have := (hR v.1 (by simpa [R] using hvR)).1
            rwa [hTin σ v.1 v.2] at this
          rw [mu_eq hlam hp1, mu_eq hlam hp1, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun k _ =>
            mul_nonneg hτ0 (by split <;> linarith [hp1.1, hp1.2]))
          rw [ite_eq_left hb, ite_eq_right Bool.false_ne_true]
          have e : sOf lam = lam * (1 - sOf lam) := by
            unfold sOf
            field_simp
            ring
          exact e.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
        · rw [ite_eq_right hvR] at hsame ⊢
          exact hsame rfl
    have h4 : ∏ v ∈ Aᶜ, mu lam p (σ v) ≤ Λ ^ N * ∏ v ∈ Aᶜ, mu lam p (Φ σ q v) := by
      refine (Finset.prod_le_prod₀ (fun v _ => hmu0 _) h3).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ1 (Finset.card_le_univ _))
        (Finset.prod_nonneg fun v _ => hmu0 _)
    rw [hwt, hwt, h1, h2, ← Finset.prod_compl_mul_prod A fun v => mu lam p (σ v),
      ← Finset.prod_compl_mul_prod A fun v => mu lam p (Φ σ q v)]
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (mul_nonneg hτ0
      (Finset.prod_nonneg (s := A) fun v _ => hmu0 (σ v)))
      (Finset.prod_nonneg (s := A) fun v _ => hmu0 (Φ σ q v)))
    linear_combination h5
  -- the sum
  set E : (Addr b₀ → TreeDatum d) → Finset (Fin d × Bool) := fun σ' =>
    Finset.univ.filter fun e => tstep (siteOf (T σ') j u) e = j with hE
  set H : Finset (Addr b₀) × ((_ : Addr b₀ → TreeDatum d) × (Fin d × Bool)) ×
      (Fin (L + 1) → TreeDatum d) → ℝ := fun x =>
    wtT lam p x.2.1.1 * g x.2.1.1 * ∏ l, mu lam p (x.2.2 l) with hH
  have hH0 : ∀ x, 0 ≤ H x := fun x =>
    mul_nonneg (mul_nonneg (hwt0 _) (hg0 _)) (Finset.prod_nonneg fun l _ => hmu0 _)
  let f : (_ : Addr b₀ → TreeDatum d) × K → Finset (Addr b₀) ×
      ((_ : Addr b₀ → TreeDatum d) × (Fin d × Bool)) × (Fin (L + 1) → TreeDatum d) :=
    fun x => (R x.1, ⟨Φ x.1 x.2, ((T x.1 u).2 i).1⟩, fun l => x.1 (a l))
  set P := Mk.sigma Ch with hP
  have hPmem : ∀ x ∈ P, Marked (T x.1) st j b₀ (u ++ [i]) ∧ Av j (L + 1) (y x.1) x.2.1 := by
    intro x hx
    rw [hP, Finset.mem_sigma] at hx
    simpa [hMk, hCh] using hx
  have hinj : Set.InjOn f P := by
    rintro ⟨σ, q⟩ hx ⟨σ', q'⟩ hx' h
    have hM := (hPmem _ hx).1
    have hM' := (hPmem _ hx').1
    simp only [f, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨hRR, ⟨hΦΦ, hee⟩, haa⟩ := h
    have hσ : σ = σ' := by
      funext v
      have hv := congrFun hΦΦ v
      by_cases hvu : v = u0
      · subst hvu
        rw [hΦu, hΦu, Prod.mk.injEq] at hv
        refine Prod.ext hv.1 ?_
        have key : ∀ σ : Addr b₀ → TreeDatum d, Marked (T σ) st j b₀ (u ++ [i]) →
            ∀ e : (Fin d × Bool) × Bool,
              (σ u0).2 = Function.update (Function.update (σ u0).2 i e) i (((T σ u).2 i).1, true) :=
                  by
          intro σ hM e
          have h : (((T σ u).2 i).1, true) = (σ u0).2 i := by
            rw [← (hF σ hM).1, hTin σ u u0.2]
          rw [Function.update_idem, h, Function.update_eq_self]
        rw [key σ hM (q.1 0, true), key σ' hM' (q'.1 0, true), hv.2, hee]
      by_cases hva : ∃ l, v = a l
      · obtain ⟨l, rfl⟩ := hva
        exact congrFun haa l
      have hva' : ∀ l, v ≠ a l := fun l e => hva ⟨l, e⟩
      rw [hΦo σ q v hvu hva', hΦo σ' q' v hvu hva', ← hRR] at hv
      by_cases hvR : v ∈ R σ
      · rw [ite_eq_left hvR, ite_eq_left hvR, Prod.mk.injEq] at hv
        have key : ∀ σ : Addr b₀ → TreeDatum d, Marked (T σ) st j b₀ (u ++ [i]) → v ∈ R σ →
            (σ v).1 = true := by
          intro σ hM h
          have := ((hF σ hM).2.2.2 v.1 (by simpa [R] using h)).1
          rwa [hTin σ v.1 v.2] at this
        exact Prod.ext ((key σ hM hvR).trans (key σ' hM' (hRR ▸ hvR)).symm) hv.2
      · rwa [ite_eq_right hvR, ite_eq_right hvR] at hv
    subst hσ
    have hz : ∀ l, z σ q l = z σ q' l := fun l => by
      rw [← hΦa, ← hΦa, hΦΦ]
    have h0 : q.1 0 = q'.1 0 := by
      have := congrFun hΦΦ u0
      rw [hΦu, hΦu, Prod.mk.injEq] at this
      have := congrFun this.2 i
      simpa using this
    have hdir : ∀ l, dir q l = dir q' l := fun l => by
      have := congrArg (fun x : TreeDatum d => (x.2 0).1) (hz l)
      simpa [z] using this
    have h1 : q.1 = q'.1 := by
      funext m
      obtain ⟨m, hm⟩ := m
      cases m with
      | zero => exact h0
      | succ m =>
        have := hdir ⟨m, by omega⟩
        simpa only [dir, dite_eq_left hm] using this
    have h2 : q.2.1 = q'.2.1 := by
      have := hdir (Fin.last L)
      simpa [dir] using this
    have h3 : q.2.2 = q'.2.2 := by
      funext l
      have := congrArg (fun x : TreeDatum d => x.2 1) (hz l)
      simpa [z] using this
    obtain rfl : q = q' := Prod.ext h1 (Prod.ext h2 h3)
    rfl
  set Tg := (Finset.univ : Finset (Finset (Addr b₀))) ×ˢ
    ((Im.sigma E) ×ˢ (Finset.univ : Finset (Fin (L + 1) → TreeDatum d))) with hTg
  have hmaps : P.image f ⊆ Tg := by
    intro x hx
    obtain ⟨⟨σ, q⟩, hq, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hM, hav⟩ := hPmem _ hq
    obtain ⟨_, hsite, _, hR⟩ := hF σ hM
    have hr := hred σ q hM hav
    have hcongr : siteOf (T (Φ σ q)) j u = siteOf (T σ) j u := by
      refine siteOf_congr j u fun v hv => hr.1 v ?_ (fun l _ e => ?_) fun h => ?_
      · rintro rfl
        rw [hdl] at hv
        omega
      · rw [e, hlen] at hv
        omega
      · have := (hR v h).2.1
        omega
    simp only [f, hTg, Finset.mem_product, Finset.mem_univ, true_and, and_true,
      Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · simp only [hIm, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨σ, hM, hr⟩
    · simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and, hcongr]
      exact hsite
  have hTsum : ∑ x ∈ Tg, H x ≤ 2 ^ (N + 1) * ∑ σ' ∈ Im, wtT lam p σ' * g σ' := by
    have h1 : ∑ z' : Fin (L + 1) → TreeDatum d, ∏ l, mu lam p (z' l) = 1 := by
      rw [← Fintype.prod_sum fun (_ : Fin (L + 1)) (x : TreeDatum d) => mu lam p x]
      simp only [sum_mu hd0 hlam hp1, Finset.prod_const_one]
    have h2 : ∑ x ∈ Im.sigma E ×ˢ (Finset.univ : Finset (Fin (L + 1) → TreeDatum d)),
        wtT lam p x.1.1 * g x.1.1 * ∏ l, mu lam p (x.2 l)
          ≤ 2 * ∑ σ' ∈ Im, wtT lam p σ' * g σ' := by
      rw [Finset.sum_product, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ' _ => ?_
      simp only [← Finset.mul_sum, h1, mul_one]
      rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hwt0 _) (hg0 _))
      exact_mod_cast bad_card (siteOf (T σ') j u) j
    rw [hTg, Finset.sum_product]
    simp only [hH]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, ← hN, nsmul_eq_mul]
    push_cast
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hmain : c * ∑ σ ∈ Mk, wtT lam p σ * g σ
      ≤ Λ ^ N * tauOf d * (2 ^ (N + 1) * ∑ σ' ∈ Im, wtT lam p σ' * g σ') := by
    have h1 : c * ∑ σ ∈ Mk, wtT lam p σ * g σ
        ≤ ∑ x ∈ P, wtT lam p x.1 * (tauOf d * ∏ l, mu lam p (z x.1 x.2 l)) * g x.1 := by
      rw [hP, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      refine (mul_le_mul_of_nonneg_right (hgood σ) (mul_nonneg (hwt0 _) (hg0 _))).trans
        (le_of_eq ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    have h2 : ∑ x ∈ P, wtT lam p x.1 * (tauOf d * ∏ l, mu lam p (z x.1 x.2 l)) * g x.1
        ≤ ∑ x ∈ P, Λ ^ N * tauOf d * H (f x) := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hM, hav⟩ := hPmem x hx
      have hm := hmono x.1 (Φ x.1 x.2) hM (hred x.1 x.2 hM hav)
      refine (mul_le_mul (hw x.1 x.2 hM) hm (hg0 _) ?_).trans (le_of_eq ?_)
      · exact mul_nonneg (mul_nonneg (by positivity) hτ0)
          (mul_nonneg (hwt0 _) (Finset.prod_nonneg fun l _ => hmu0 _))
      · simp only [hH, f]
        ring
    refine h1.trans (h2.trans ?_)
    rw [← Finset.mul_sum, ← Finset.sum_image hinj]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) hτ0)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hmaps fun x _ _ => hH0 x).trans hTsum
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  change ∑ σ ∈ Mk, wtT lam p σ * g σ
    ≤ Λ ^ N * 2 ^ (N + 1) / c * tauOf d * ∑ σ' ∈ Im, wtT lam p σ' * g σ'
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc0]
  linear_combination hmain

end ArwHighDim.Seeded.Lower.LowerCut
