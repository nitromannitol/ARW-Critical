/-
Proposition `high` for activated random walk, from the pieces on walk counts, filling and the
stationary pattern. On the event every site of `Q` makes at least `k` jumps. After the filling
either every site of `Q` holds one particle, and the final pattern is that of one particle per site
in the unused instructions, or some site is empty; no jump was made from it, so the walk count of
one particle per site in the unused instructions is at least `k` there.
-/
import ArwPoint.PiecesA
import ArwStacks.AllMeasurable
import ArwDensity.FamilyWired
import ArwDensity.StackProb
import ArwStacks.GreenBasic

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

private lemma ae_jumps_infinite {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) :
    ∀ᵐ ins ∂instrMeasure d lam, ∀ y : Site d, {j | ins y j ≠ none}.Infinite := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set ν : Measure (ℕ → Instr d) := Measure.infinitePi fun _ : ℕ => instrLaw d lam with hν
  have hsing : ∀ a : Instr d, MeasurableSet {a} := fun _ => trivial
  have hlt : instrLaw d lam {none} < 1 := by
    set p : Fin d × Bool := (⟨0, hd⟩, true)
    have hpos : instrLaw d lam {some p} ≠ 0 := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
      have hle : ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) ≤ instrLaw d lam {some p} := by
        unfold instrLaw
        simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply]
        refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_univ p)))
        simp [Measure.smul_apply, Measure.dirac_apply' _ (hsing _)]
      have : 0 < ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) :=
        ENNReal.ofReal_pos.2 (by positivity)
      exact (this.trans_le hle).ne'
    have hsub : ({none} : Set (Instr d)) ⊆ {some p}ᶜ := fun a ha => by
      rw [Set.mem_singleton_iff.1 ha]
      exact fun h => Option.some_ne_none p (Set.mem_singleton_iff.1 h).symm
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [prob_compl_eq_one_sub (hsing _)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos
  have hmiss : ∀ n : ℕ, ν {w | ∀ j, n ≤ j → w j = none} = 0 := by
    intro n
    have hle : ∀ m : ℕ, ν {w | ∀ j, n ≤ j → w j = none} ≤ instrLaw d lam {none} ^ m := by
      intro m
      have hbox : ν (Set.pi ((Finset.range m).image (n + ·) : Set ℕ) fun _ => {none}) =
          instrLaw d lam {none} ^ m := by
        rw [hν, Measure.infinitePi_pi _ (fun _ _ => hsing _), Finset.prod_const,
          Finset.card_image_of_injective _ (add_right_injective n), Finset.card_range]
      rw [← hbox]
      refine measure_mono fun w hw => ?_
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
      exact hw _ (Nat.le_add_right n i)
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)
      zero_le
  have hone : ∀ᵐ w ∂ν, {j | w j ≠ none}.Infinite := by
    have h : ∀ᵐ w ∂ν, ∀ n : ℕ, ∃ j, n ≤ j ∧ w j ≠ none := by
      refine ae_all_iff.2 fun n => ?_
      rw [ae_iff]
      exact measure_mono_null (fun w hw j hj => by_contra fun e => hw ⟨j, hj, e⟩) (hmiss n)
    filter_upwards [h] with w hw
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨j, hj, e⟩ := hw (a + 1)
    exact ⟨j, e, hj⟩
  exact ae_all_iff.2 fun y =>
    (measurePreserving_eval_infinitePi (fun _ : Site d => ν) y).quasiMeasurePreserving.ae hone

private lemma odoV_outside (V : Finset (Site d)) (ω : Stacks d) {x : Site d} (hx : x ∉ V) :
    odoV d V ω x ≠ ⊤ := by
  have h : odoV d V ω x ≤ 0 := iSup₂_le fun l hl => by
    have : x ∉ l := fun hm => by
      obtain ⟨k, hk, e⟩ := List.getElem_of_mem hm
      exact hx (e ▸ (hl k hk).1)
    simp [List.count_eq_zero.2 this]
  exact ne_top_of_le_ne_top ENat.zero_ne_top h

private lemma ae_odo_finite [NeZero d] (push : ArrowPush) (dom : JumpsLeWalk) (mgf : WalkMgf)
    (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) (Q : Finset (Site d)) (h : Site d → ℕ) :
    ∀ᵐ ins ∂instrMeasure d lam, ∀ x, odoV d Q (h, ins) x ≠ ⊤ := by
  obtain ⟨hm, hmap⟩ := push d lam hlam
  have hw : ∀ᵐ ins ∂instrMeasure d lam, ∀ j : Q,
      walkOdo d Q h ((arwModel d lam).arrow ins) j ≠ ⊤ := by
    refine ae_all_iff.2 fun j => ?_
    have hj := (mgf d hd Q h j 0 (by simp)).1
    rw [← hmap] at hj
    exact ae_of_ae_map hm.aemeasurable hj
  filter_upwards [hw, ae_jumps_infinite hd hlam] with ins hw hinf x
  by_cases hx : x ∈ Q
  · intro htop
    have hle := dom d lam Q h ins (fun y _ => hinf y) x
    have e : (arwModel d lam).jumps Q h ins x = ⊤ := ite_eq_left htop
    rw [e] at hle
    exact hw ⟨x, hx⟩ (top_le_iff.1 hle)
  · exact odoV_outside Q _ hx

private lemma use_congr (V : Finset (Site d)) {a : Site d} (ha : a ∈ V) (i : Instr d)
    {η η' : Site d → Option ℕ} (h : ∀ x ∈ V, η x = η' x) :
    ∀ x ∈ V, useInstr d a i η x = useInstr d a i η' x := by
  intro x hx
  cases i with
  | none => simp only [useInstr, Function.update_apply, h a ha, h x hx]
  | some p =>
    have e : ∀ y ∈ V, Function.update η a (some (actives (η a) - 1)) y
        = Function.update η' a (some (actives (η' a) - 1)) y := fun y hy => by
      simp only [Function.update_apply, h a ha, h y hy]
    simp only [useInstr]
    by_cases hz : x = nbr a p
    · subst hz
      rw [Function.update_self, Function.update_self, e _ hx]
    · rw [Function.update_of_ne hz, Function.update_of_ne hz, e _ hx]

private lemma run_snoc (ω : Stacks d) (l : List (Site d)) (a : Site d) :
    runList d ω (l ++ [a]) = toppleAt d ω (runList d ω l) a := by
  simp [runList]

private lemma run_congr (V : Finset (Site d)) {h h' : Site d → ℕ} (hh : ∀ x ∈ V, h x = h' x)
    (ins : Site d → ℕ → Instr d) (l : List (Site d)) (hl : ∀ y ∈ l, y ∈ V) :
    (runList d (h, ins) l).2 = (runList d (h', ins) l).2 ∧
      ∀ x ∈ V, (runList d (h, ins) l).1 x = (runList d (h', ins) l).1 x := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, fun x hx => congrArg some (hh x hx)⟩
  | append_singleton l a ih =>
    obtain ⟨h2, h1⟩ := ih fun y hy => hl y (List.mem_append_left _ hy)
    have ha : a ∈ V := hl a (List.mem_append_right _ (List.mem_singleton_self a))
    rw [run_snoc, run_snoc]
    refine ⟨by simp only [toppleAt, h2], fun x hx => ?_⟩
    simp only [toppleAt, h2]
    exact use_congr V ha _ h1 x hx

private lemma finalOcc_congr (V : Finset (Site d)) {h h' : Site d → ℕ}
    (hh : ∀ x ∈ V, h x = h' x) (ins : Site d → ℕ → Instr d) {x : Site d} (hx : x ∈ V) :
    finalOcc d V (h, ins) x = finalOcc d V (h', ins) x := by
  have leg : ∀ g g' : Site d → ℕ, (∀ x ∈ V, g x = g' x) → ∀ l,
      Legal d V (g, ins) l → Legal d V (g', ins) l := by
    intro g g' hg l hl k hk
    have hmem : ∀ y ∈ l.take k, y ∈ V := fun y hy => by
      obtain ⟨n, hn, e⟩ := List.getElem_of_mem (List.mem_of_mem_take hy)
      exact e ▸ (hl n hn).1
    refine ⟨(hl k hk).1, ?_⟩
    rw [← (run_congr V hg ins _ hmem).2 _ (hl k hk).1]
    exact (hl k hk).2
  have hodo : odoV d V (h, ins) = odoV d V (h', ins) := by
    funext y
    exact le_antisymm (iSup₂_le fun l hl => le_iSup₂_of_le l (leg h h' hh l hl) le_rfl)
      (iSup₂_le fun l hl => le_iSup₂_of_le l (leg h' h (fun x hx => (hh x hx).symm) l hl) le_rfl)
  simp only [finalOcc, partCount, jumpsTo, jumpsOut, hodo, hh x hx]

private lemma walk_mono (V : Finset (Site d)) {h h' : Site d → ℕ} (hh : ∀ x ∈ V, h x ≤ h' x)
    (a : Site d → ℕ → Fin d × Bool) (x : Site d) : walkOdo d V h a x ≤ walkOdo d V h' a x := by
  set s : Site d → ℕ → Instr d := fun y k => some (a y k)
  have run : ∀ l : List (Site d), (∀ y ∈ l, y ∈ V) →
      (runList d (h, s) l).2 = (runList d (h', s) l).2 ∧
        ∀ x ∈ V, ∃ m n : ℕ, m ≤ n ∧ (runList d (h, s) l).1 x = some m ∧
          (runList d (h', s) l).1 x = some n := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact fun _ => ⟨rfl, fun x hx => ⟨h x, h' x, hh x hx, rfl, rfl⟩⟩
    | append_singleton l b ih =>
      intro hl
      obtain ⟨h2, h1⟩ := ih fun y hy => hl y (List.mem_append_left _ hy)
      have hb : b ∈ V := hl b (List.mem_append_right _ (List.mem_singleton_self b))
      rw [run_snoc, run_snoc]
      refine ⟨by simp only [toppleAt, h2], fun x hx => ?_⟩
      simp only [toppleAt, h2, s, useInstr]
      set p := a b ((runList d (h', s) l).2 b)
      have left : ∀ y ∈ V, ∃ m n : ℕ, m ≤ n ∧
          Function.update (runList d (h, s) l).1 b
            (some (actives ((runList d (h, s) l).1 b) - 1)) y = some m ∧
          Function.update (runList d (h', s) l).1 b
            (some (actives ((runList d (h', s) l).1 b) - 1)) y = some n := by
        intro y hy
        by_cases e : y = b
        · subst e
          obtain ⟨m, n, hmn, e1, e2⟩ := h1 y hy
          refine ⟨m - 1, n - 1, Nat.sub_le_sub_right hmn 1, ?_, ?_⟩
          · rw [Function.update_self, e1]; rfl
          · rw [Function.update_self, e2]; rfl
        · rw [Function.update_of_ne e, Function.update_of_ne e]
          exact h1 y hy
      obtain ⟨m, n, hmn, e1, e2⟩ := left x hx
      by_cases hz : x = nbr b p
      · subst hz
        refine ⟨m + 1, n + 1, Nat.succ_le_succ hmn, ?_, ?_⟩
        · rw [Function.update_self, e1]; rfl
        · rw [Function.update_self, e2]; rfl
      · refine ⟨m, n, hmn, ?_, ?_⟩
        · rw [Function.update_of_ne hz, e1]
        · rw [Function.update_of_ne hz, e2]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (fun k hk => ?_) le_rfl
  have hmem : ∀ y ∈ l.take k, y ∈ V := fun y hy => by
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem (List.mem_of_mem_take hy)
    exact e ▸ (hl n hn).1
  obtain ⟨m, n, hmn, e1, e2⟩ := (run _ hmem).2 _ (hl k hk).1
  refine ⟨(hl k hk).1, ?_⟩
  have := (hl k hk).2
  rw [e1] at this
  rw [e2]
  exact lt_of_lt_of_le this hmn

private lemma measurable_eta [NeZero d] (V : Finset (Site d)) (t : V → ℤ) :
    Measurable fun ω => (gridNet d V).eta ω t := by
  refine Measurable.of_eval fun i => ?_
  have hz : Measurable fun ω => (gridNet d V).zsol ω t i :=
    (measurable_pi_apply i).comp ((AllMeasurable_holds (net := gridNet d V)).2.2.1 t)
  have hb : Measurable fun ω : Env (fun _ : V => Fin d × Bool) => ω.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have he : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  exact he.comp (hb.prodMk hz)

/-- One particle per site in the instruction lists has the law of the stationary pattern. -/
private lemma pattern_stat [NeZero d] (walkP : GridNetWalk)
    (chain : ∀ V : Finset (Site d), TerminalLawARW (gridNet d V)) (sp : StackPattern) {lam : ℝ}
    (hlam : 0 < lam) (V : Finset (Site d)) (E : Set (V → Bool)) :
    instrMeasure d lam {ins | (fun j : V => finalOcc d V (fun _ => 1, ins) j) ∈ E}
      = (gridNet d V).stat (iidBits fun _ => lam / (1 + lam)) E := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have one : ∀ x : V → Bool, (gridNet d V).lawF (iidBits fun _ => lam / (1 + lam))
      {ω | (gridNet d V).eta ω 1 = x} = ENNReal.ofReal (wired d lam V x) := fun x =>
    chain V (grid d lam V) (gridAdmissible d hd lam hlam V) (walkP d V) 1 x
  have set : (fun ω => (gridNet d V).eta ω 1) ⁻¹' E
      = ⋃ x ∈ Finset.univ.filter (fun x => x ∈ E), {ω | (gridNet d V).eta ω 1 = x} := by
    ext ω
    simp
  have meas : ∀ x : V → Bool, MeasurableSet {ω | (gridNet d V).eta ω 1 = x} := fun x =>
    measurable_eta V 1 (measurableSet_singleton x)
  rw [sp d lam hlam V E]
  change _ = Measure.map (fun ω => (gridNet d V).eta ω 1)
    ((gridNet d V).lawF (iidBits fun _ => lam / (1 + lam))) E
  rw [Measure.map_apply (measurable_eta V 1) (Set.toFinite E).measurableSet, set,
    measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_left.2 fun ω h h' =>
      hxy (h.symm.trans h')) fun x _ => meas x]
  exact Finset.sum_congr rfl fun x _ => (one x).symm

private lemma gBound_pos_of_one_le (d : ℕ) (hd : 1 ≤ d) {m : ℕ} (hm : 1 ≤ m) : 0 < gBound d m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases eq_or_lt_of_le hd with h1 | h2
  · rw [← h1, gBound_one]
    linarith
  · rw [gBound_of_two_le h2]
    exact Real.log_pos (by linarith)

/-- The walk count of one particle per site exceeds twice the mean bound with small probability. -/
private lemma one_tail (conc : WalkConc) (d : ℕ) [NeZero d] (hd : 1 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d)
      (j : ArwDensity.shift d z (cube d m)) (k : ℕ), 2 * C * (m : ℝ) ^ 2 ≤ k →
      arrowMeasure d {a | (k : ℕ∞) ≤ walkOdo d (ArwDensity.shift d z (cube d m)) (fun _ => 1) a j}
        ≤ ENNReal.ofReal (2 * Real.exp (-c * k / gBound d m)) := by
  obtain ⟨c, hc, conc⟩ := conc d hd
  obtain ⟨C, hC, green⟩ := GreenBasicAll_holds d hd
  refine ⟨c / 4, C, by positivity, hC, fun m hm z => ?_⟩
  set Q := ArwDensity.shift d z (cube d m) with hQ
  intro j k hk
  obtain ⟨hpot, hgreen⟩ := green m hm z Q (subset_of_eq hQ)
  set w := meanVisits d Q (fun _ => 1) j with hw
  have hwle : w ≤ C * (m : ℝ) ^ 2 := by
    have e : w = pot d Q (fun _ => 1) j := by
      simp only [hw, meanVisits, Nat.cast_one]
    exact e ▸ hpot j
  have hw0 : 0 ≤ w := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hgreen j i).1 ?_
    exact Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkpos : (0 : ℝ) < k :=
    lt_of_lt_of_le (mul_pos (mul_pos two_pos hC) (pow_pos (by linarith) 2)) hk
  have hhalf : (k : ℝ) / 2 ≤ k - w := by linarith
  have ht : 0 < (k : ℝ) - w := lt_of_lt_of_le (half_pos hkpos) hhalf
  have hL : 0 < gBound d m := gBound_pos_of_one_le d hd hm
  have hsub : {a | (k : ℕ∞) ≤ walkOdo d Q (fun _ => 1) a j} ⊆
      {a | ∀ n : ℕ, walkOdo d Q (fun _ => 1) a j = n → (k : ℝ) - w ≤ |(n : ℝ) - w|} := by
    intro a ha n hn
    have ha' : (k : ℕ∞) ≤ (n : ℕ∞) := hn ▸ ha
    have : (k : ℝ) ≤ n := by exact_mod_cast ha'
    exact le_trans (by linarith) (le_abs_self _)
  refine le_trans (measure_mono hsub) (le_trans (conc m hm z (fun _ => 1) j _ ht) ?_)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le)
  rw [show w + ((k : ℝ) - w) = k by ring, div_le_div_iff₀ (mul_pos hL hkpos) hL]
  have hsq : ((k : ℝ) / 2) ^ 2 ≤ ((k : ℝ) - w) ^ 2 :=
    pow_le_pow_left₀ (half_pos hkpos).le hhalf 2
  have := mul_le_mul_of_nonneg_left hsq (mul_pos (mul_pos hc hL) hL).le
  have := mul_le_mul_of_nonneg_left hsq (mul_pos hc hL).le
  nlinarith

theorem PieceHigh_holds : PieceHigh := by
  intro conc mgf push dom fill fshift sp _ chain walkP d _ hd
  obtain ⟨c, C, hc, hC, tail⟩ := one_tail conc d hd
  refine ⟨c, hc, 2 * C, 2, fun lam hlam m hm z h => ?_⟩
  intro Q E k hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : 2 * C * (m : ℝ) ^ 2 ≤ k := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (by positivity)) hk
    exact mul_nonneg (gBound_nonneg d hm) (Nat.cast_nonneg _)
  have hfin := ae_odo_finite push dom mgf hd hlam Q h
  set f : (Site d → ℕ → Instr d) → (Site d → ℕ → Instr d) :=
    fun ins => shiftIns d (fun y => (fillOdo d Q (h, ins) y).toNat) ins with hf
  have fs : MeasurePreserving f (instrMeasure d lam) (instrMeasure d lam) :=
    fshift d lam hlam Q h hfin
  set A : Set (Site d → ℕ → Instr d) :=
    {ins | (fun j : Q => finalOcc d Q (fun _ => 1, ins) j) ∈ E} with hA
  set B : Q → Set (Site d → ℕ → Instr d) := fun j =>
    {ins | (k : ℕ∞) ≤ walkOdo d Q (fun _ => 1) ((arwModel d lam).arrow ins) j} with hB
  set S : Set (Site d → ℕ → Instr d) :=
    {ins | (∀ j : Q, (k : ℕ∞) ≤ (arwModel d lam).jumps Q h ins j) ∧
      (fun j : Q => (arwModel d lam).occ Q h ins j) ∈ E} with hS
  have key : ∀ᵐ ins ∂instrMeasure d lam, ins ∈ S → ins ∈ f ⁻¹' (A ∪ ⋃ j, B j) := by
    filter_upwards [hfin, ae_jumps_infinite hd hlam] with ins hfin hinf hins
    obtain ⟨hjumps, hE⟩ := hins
    obtain ⟨-, hle, hocc, hwalk, hzero⟩ := fill d Q h ins hinf hfin
    set ζ : Site d → ℕ := fun x =>
      if x ∈ Q then partCount d (h, ins) (fun y => (fillOdo d Q (h, ins) y).toNat) x else 0 with hζ
    by_cases hall : ∀ x ∈ Q, ζ x = 1
    · refine Or.inl ?_
      have e : (fun j : Q => finalOcc d Q (fun _ => 1, f ins) j)
          = fun j : Q => (arwModel d lam).occ Q h ins j := by
        funext j
        exact ((hocc j j.2).trans (finalOcc_congr Q hall (f ins) j.2)).symm
      change (fun j : Q => finalOcc d Q (fun _ => 1, f ins) j) ∈ E
      rw [e]
      exact hE
    · push Not at hall
      obtain ⟨x, hx, hne⟩ := hall
      have h0 : ζ x = 0 := by
        have : ζ x ≤ 1 := hle x hx
        omega
      refine Or.inr (Set.mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩)
      have h1 : (k : ℕ∞) ≤ walkOdo d Q h ((arwModel d lam).arrow ins) x :=
        le_trans (hjumps ⟨x, hx⟩) (dom d lam Q h ins (fun y _ => hinf y) x)
      have h2 : walkOdo d Q h ((arwModel d lam).arrow ins) x
          = walkOdo d Q ζ ((arwModel d lam).arrow (f ins)) x := by
        refine (hwalk x hx).trans ?_
        rw [hzero x hx h0, Nat.cast_zero, zero_add]
        rfl
      exact le_trans (h2 ▸ h1) (walk_mono Q (fun y hy => hle y hy) _ x)
  have hBj : ∀ j : Q, instrMeasure d lam (B j)
      ≤ ENNReal.ofReal (2 * Real.exp (-c * k / gBound d m)) := by
    intro j
    obtain ⟨hmeas, hmap⟩ := push d lam hlam
    refine le_trans ?_ (tail m hm z j k hk')
    rw [← hmap]
    exact Measure.le_map_apply hmeas.aemeasurable
      {a | (k : ℕ∞) ≤ walkOdo d Q (fun _ => 1) a j}
  have hsum : ∑ j : Q, instrMeasure d lam (B j)
      ≤ ENNReal.ofReal (2 * Q.card * Real.exp (-c * k / gBound d m)) := by
    refine le_trans (Finset.sum_le_sum fun j _ => hBj j) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  calc instrMeasure d lam S
      ≤ instrMeasure d lam (f ⁻¹' (A ∪ ⋃ j, B j)) := measure_mono_ae key
    _ ≤ (instrMeasure d lam).map f (A ∪ ⋃ j, B j) :=
        Measure.le_map_apply fs.measurable.aemeasurable _
    _ = instrMeasure d lam (A ∪ ⋃ j, B j) := by rw [fs.map_eq]
    _ ≤ instrMeasure d lam A + ∑ j, instrMeasure d lam (B j) :=
        le_trans (measure_union_le _ _)
          (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
    _ ≤ 3 * (gridNet d Q).stat (iidBits fun _ => lam / (1 + lam)) E
          + ENNReal.ofReal (2 * Q.card * Real.exp (-c * k / gBound d m)) := by
        refine add_le_add ?_ hsum
        rw [hA, pattern_stat walkP (fun V => chain d V) sp hlam Q E]
        exact le_mul_of_one_le_left zero_le (by norm_num)

end ArwPoint
