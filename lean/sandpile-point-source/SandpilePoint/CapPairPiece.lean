/-
Lemma `pair` (l.985-996) for the woven lists: `CapPairPiece`.

On a woven list entry `j` is a sleep attempt exactly when `3` divides `j`. Run the other sites of
`V` first and look at the first time at which the pair holds one particle which is to be used, at
`z`. If `z` reads a sleep, the run ends with the particle in the pair. If `z` reads an arrow, it
points to the other site with probability `1 / (2 d)`; that site has no particle, so it has used a
multiple of `3` entries, and it keeps the particle.

Copied lines, at commit ad3ed2e: `partCount_state` and `partCount_step` from
ArwPoint/CapSteps.lean; `exists_rank`, `capRet_eq`, `measurable_capRet`, `capRet_le` and the frame
of the proof of the theorem from ArwPoint/CapPair.lean; `arrowLaw_singleton` from
ArwPoint/ArrowPush.lean.
-/
import SandpilePoint.Pieces
import ArwPoint.CapSteps

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped ENNReal

namespace SandpilePoint

variable {d : ℕ} {V : Finset (Site d)} {K : ℕ} {rk : Site d → ℕ}

/-! ### Copied facts on the truncated stabilization -/

private lemma partCount_state {ω : Stacks d} {l : List (Site d)} (hl : Legal d V ω l)
    (z : Site d) :
    partCount d ω (fun a => l.count a) z = ArwMonotonicity.count ((runList d ω l).1 z) := by
  have := count_add_jumpsOut V ω l hl z
  simp only [partCount]
  omega

/-- One use of `a` changes the number of particles at `z` by the jump into `z` minus the jump out
of `z`. -/
private lemma partCount_step {ω : Stacks d} {w : List (Site d)} {a : Site d}
    (hl : CapLegal d V K ω (w ++ [a])) (z : Site d) :
    partCount d ω (fun b => (w ++ [a]).count b) z
        + (if z = a ∧ ω.2 a (w.count a) ≠ none then 1 else 0)
      = partCount d ω (fun b => w.count b) z
        + (if ∃ p, ω.2 a (w.count a) = some p ∧ nbr a p = z then 1 else 0) := by
  have h := (capLegal_snoc _ _ _ _ _).1 hl
  have hs : (runList d ω (w ++ [a])).1 =
      useInstr d a (ω.2 a (w.count a)) (runList d ω w).1 := by
    rw [runList_snoc, toppleAt, runList_snd]
  rw [partCount_state hl.1, partCount_state h.1.1, hs]
  exact count_useInstr a z _ _ h.2.2.1

/-- An order of the sites of `V` in which `x` and `y` come last. -/
private lemma exists_rank (V : Finset (Site d)) (x y : Site d) :
    ∃ rk : Site d → ℕ, Set.InjOn rk V ∧
      ∀ a ∈ V, ¬ (a = x ∨ a = y) → ∀ z, (z = x ∨ z = y) → rk a < rk z := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Site d)
  have hM : ∀ a ∈ V, f a < V.sup f + 1 := fun a ha => Nat.lt_succ_of_le (Finset.le_sup ha)
  refine ⟨fun a => (if a = x ∨ a = y then V.sup f + 1 else 0) + f a, fun a ha b hb hab => ?_,
    fun a ha hna z hz => ?_⟩
  · have h1 := hM a (Finset.mem_coe.1 ha)
    have h2 := hM b (Finset.mem_coe.1 hb)
    simp only at hab
    exact hf (by split_ifs at hab <;> omega)
  · have := hM a ha
    simp only [hna, hz, ite_true, ite_false]
    omega

private lemma capRet_eq {h : Site d → ℕ} {ins : Site d → ℕ → Instr d} {w : List (Site d)}
    (hc : ∀ a, capCount d V K (h, ins) a = (w.count a : ℕ∞)) (z : Site d) :
    capRet d V K (h, ins) z = partCount d (h, ins) (fun a => w.count a) z := by
  unfold capRet
  simp only [hc, ENat.toNat_natCast]

private lemma measurable_capRet (h : Site d → ℕ) (x : Site d) :
    Measurable fun i : Site d → ℕ → Instr d => capRet d V K (h, i) x := by
  have hTm : ∀ y, Measurable fun i : Site d → ℕ → Instr d =>
      jumpsTo d (h, i) y x (capCount d V K (h, i) y).toNat := fun y => by
    have h2 : Measurable fun q : ℕ × (Site d → ℕ → Instr d) => jumpsTo d (h, q.2) y x q.1 :=
      measurable_from_prod_countable_right fun n => measurable_jumpsTo h y x n
    exact h2.comp (((measurable_of_countable ENat.toNat).comp
      (measurable_capCount V K h y)).prodMk measurable_id)
  unfold capRet partCount
  exact (measurable_const.add (Finset.measurable_fun_sum _ fun y _ => hTm y)).sub
    (measurable_capJumps V K h x)

private lemma capRet_le {h : Site d → ℕ} {ins : Site d → ℕ → Instr d} {x : Site d}
    (hK : ∀ y, capJumps d V K (h, ins) y ≤ K) :
    capRet d V K (h, ins) x ≤ h x + ∑ _y ∈ Finset.univ.image (nbr x), K := by
  unfold capRet partCount
  refine (Nat.sub_le _ _).trans (Nat.add_le_add_left (Finset.sum_le_sum fun y _ => ?_) _)
  refine le_trans ?_ (hK y)
  unfold capJumps jumpsTo jumpsOut
  refine Finset.card_le_card fun j hj => ?_
  rw [Finset.mem_filter] at hj ⊢
  obtain ⟨p, hp, -⟩ := hj.2
  exact ⟨hj.1, by rw [hp]; exact Option.some_ne_none p⟩

/-! ### Woven lists -/

/-- Entry `j` of every list is a sleep attempt exactly when `3` divides `j`. -/
private def WovenAt (ins : Site d → ℕ → Instr d) : Prop := ∀ y j, ins y j = none ↔ j % 3 = 0

private lemma wovenAt_of_woven [NeZero d] {ins : Site d → ℕ → Instr d}
    (h : woven ((arwModel d 1).arrow ins) = ins) : WovenAt ins := by
  intro y j
  rw [← congrFun (congrFun h y) j]
  show weaveSite false ((arwModel d 1).arrow ins y) j = none ↔ _
  unfold weaveSite
  simp only [Bool.false_eq_true, ite_false, add_zero]
  split_ifs with hj <;> simp [hj]

/-- A site which has used a number of entries not divisible by `3` has a particle. -/
private lemma count_mod_three {h : Site d → ℕ} {ins : Site d → ℕ → Instr d} (hv : WovenAt ins)
    {l : List (Site d)} (hl : CapLegal d V K (h, ins) l) (a : Site d) (ha : l.count a % 3 ≠ 0) :
    1 ≤ partCount d (h, ins) (fun b => l.count b) a := by
  induction l using List.reverseRecOn generalizing a with
  | nil => simp at ha
  | append_singleton l b ih =>
    have hstep := partCount_step hl a
    obtain ⟨hl', -, hact, -⟩ := (capLegal_snoc _ _ _ _ _).1 hl
    rw [active_iff hl'.1] at hact
    by_cases hab : a = b
    · subst hab
      have hne : ¬ ∃ p, (h, ins).2 a (l.count a) = some p ∧ nbr a p = a :=
        fun ⟨p, _, hp⟩ => nbr_ne a p hp
      rw [ite_eq_right hne, add_zero] at hstep
      have hc : (l ++ [a]).count a = l.count a + 1 := by simp
      rw [hc] at ha
      obtain ⟨hpos, hns⟩ := hact
      by_cases h0 : l.count a % 3 = 0
      · have hnone : (h, ins).2 a (l.count a) = none := (hv a _).2 h0
        rw [ite_eq_right (fun hh => hh.2 hnone), add_zero] at hstep
        omega
      · have hs : Slept (h, ins) a (l.count a) :=
          ⟨l.count a - 1, by omega, (hv a _).2 (by omega)⟩
        have : partCount d (h, ins) (fun y => l.count y) a ≠ 1 := fun e => hns ⟨hs, e⟩
        split_ifs at hstep <;> omega
    · have hc : (l ++ [b]).count a = l.count a := by simp [Ne.symm hab]
      rw [ite_eq_right (fun hh => hab hh.1), add_zero] at hstep
      have := ih hl' a (by rwa [hc] at ha)
      split_ifs at hstep <;> omega

private lemma elig_one {h : Site d → ℕ} {ins : Site d → ℕ → Instr d} (hv : WovenAt ins)
    {u : Site d → ℕ} {a : Site d} (h1 : partCount d (h, ins) u a = 1) (h0 : u a % 3 = 0)
    (hK : jumpsOut d (h, ins) a (u a) < K) : Elig K (h, ins) u a := by
  refine ⟨⟨by omega, fun ⟨⟨m, hm, hs⟩, _⟩ => ?_⟩, hK⟩
  have := (hv a m).1 hs
  omega

/-! ### The end of the run -/

/-- The site `z` of the pair holds the particle and reads an arrow to the other site `z'`. Then the
run ends with one particle in the pair. -/
private lemma arrow_stops {x y z z' : Site d} (hxy : x ≠ y)
    (hlast : ∀ a ∈ V, ¬ (a = x ∨ a = y) → ∀ z, (z = x ∨ z = y) → rk a < rk z)
    {h : Site d → ℕ} {ins : Site d → ℕ → Instr d} (hv : WovenAt ins) {w : List (Site d)}
    (hw : Follows V K rk (h, ins) w) (hz : IsNext V K rk (h, ins) w z) (hzp : z = x ∨ z = y)
    (hz' : z' = x ∨ z' = y) (hne : z' ≠ z) (hz'V : z' ∈ V) (h1 : pairCount (h, ins) w x y = 1)
    {p : Fin d × Bool} (hs : ins z (w.count z) = some p) (hp : nbr z p = z') :
    ∃ w', Follows V K rk (h, ins) w' ∧ (∀ a, ¬ IsNext V K rk (h, ins) w' a) ∧
      pairCount (h, ins) w' x y = 1 := by
  have hpair : ∀ f : Site d → ℕ, f x + f y = f z + f z' := by
    intro f
    rcases hzp with e1 | e1 <;> rcases hz' with e2 | e2
    · exact absurd (e2.trans e1.symm) hne
    · rw [e1, e2]
    · rw [e1, e2, add_comm]
    · exact absurd (e2.trans e1.symm) hne
  have hmem : ∀ a, (a = x ∨ a = y) → a = z ∨ a = z' := by
    intro a ha
    rcases hzp with e1 | e1 <;> rcases hz' with e2 | e2 <;> rcases ha with e3 | e3 <;>
      first
        | exact Or.inl (e3.trans e1.symm)
        | exact Or.inr (e3.trans e2.symm)
        | exact absurd (e2.trans e1.symm) hne
  have hw1 : Follows V K rk (h, ins) (w ++ [z]) := (follows_snoc _ _ _).2 ⟨hw, hz⟩
  have hstep := partCount_step hw1.capLegal
  have hsome : (h, ins).2 z (w.count z) = some p := hs
  have hzpos : 0 < partCount d (h, ins) (fun b => w.count b) z := hz.2.1.1.1
  have h1' : partCount d (h, ins) (fun b => w.count b) z
      + partCount d (h, ins) (fun b => w.count b) z' = 1 :=
    (hpair fun a => partCount d (h, ins) (fun b => w.count b) a).symm.trans h1
  have hzz : partCount d (h, ins) (fun b => (w ++ [z]).count b) z = 0 := by
    have e := hstep z
    have hno : ¬ ∃ q, (h, ins).2 z (w.count z) = some q ∧ nbr z q = z :=
      fun ⟨q, _, hn⟩ => nbr_ne z q hn
    rw [ite_eq_left ⟨rfl, by rw [hsome]; exact Option.some_ne_none p⟩, ite_eq_right hno] at e
    omega
  have hz'1 : partCount d (h, ins) (fun b => (w ++ [z]).count b) z' = 1 := by
    have e := hstep z'
    rw [ite_eq_right (fun hh => hne hh.1), ite_eq_left ⟨p, hsome, hp⟩] at e
    omega
  have hother : ∀ a, a ≠ z → a ≠ z' → partCount d (h, ins) (fun b => (w ++ [z]).count b) a
      = partCount d (h, ins) (fun b => w.count b) a := by
    intro a haz haz'
    have e := hstep a
    have hno : ¬ ∃ q, (h, ins).2 z (w.count z) = some q ∧ nbr z q = a := by
      rintro ⟨q, hq, hn⟩
      have hqp : p = q := Option.some.inj (hsome.symm.trans hq)
      exact haz' (by rw [← hn, ← hqp]; exact hp)
    rw [ite_eq_right (fun hh => haz hh.1), ite_eq_right hno] at e
    omega
  have hpair1 : pairCount (h, ins) (w ++ [z]) x y = 1 :=
    (hpair fun a => partCount d (h, ins) (fun b => (w ++ [z]).count b) a).trans
      (show partCount d (h, ins) (fun b => (w ++ [z]).count b) z
        + partCount d (h, ins) (fun b => (w ++ [z]).count b) z' = 1 by omega)
  have hm : w.count z' % 3 = 0 := by
    by_contra c
    have := count_mod_three hv hw.capLegal z' c
    omega
  have hc : (w ++ [z]).count z' = w.count z' := by simp [Ne.symm hne]
  have honly : ∀ a, IsNext V K rk (h, ins) (w ++ [z]) a → a = z' := by
    rintro a ⟨haV, hae, -⟩
    by_contra haz'
    by_cases haz : a = z
    · have := hae.1.1
      rw [haz, hzz] at this
      omega
    · have hcount : (w ++ [z]).count a = w.count a := by simp [Ne.symm haz]
      have hap : ¬ (a = x ∨ a = y) := fun c => (hmem a c).elim haz haz'
      have hew : Elig K (h, ins) (fun b => w.count b) a := by
        refine ⟨⟨by rw [← hother a haz haz']; exact hae.1.1, fun hsl => hae.1.2 ?_⟩, ?_⟩
        · exact ⟨by simpa only [hcount] using hsl.1, by rw [hother a haz haz']; exact hsl.2⟩
        · have := hae.2
          simpa only [hcount] using this
      exact absurd (hz.2.2 a haV hew) (not_le.2 (hlast a haV hap z hzp))
  by_cases hK : jumpsOut d (h, ins) z' (w.count z') < K
  · have hel : Elig K (h, ins) (fun b => (w ++ [z]).count b) z' :=
      elig_one hv hz'1 (show (w ++ [z]).count z' % 3 = 0 by rw [hc]; exact hm)
        (show jumpsOut d (h, ins) z' ((w ++ [z]).count z') < K by rw [hc]; exact hK)
    obtain ⟨b, hb⟩ := exists_isNext (rk := rk) hz'V hel
    rw [honly b hb] at hb
    have hs' : (h, ins).2 z' ((w ++ [z]).count z') = none := (hv z' _).2 (by rw [hc]; exact hm)
    exact ⟨_, sleep_stops hxy hlast hw1 hb hz' hpair1 hs'⟩
  · refine ⟨w ++ [z], hw1, fun a ha => ?_, hpair1⟩
    have hlt := ha.2.1.2
    rw [honly a ha] at hlt
    exact hK (by simpa only [hc] using hlt)

/-- The entries which end the run: the sleep, or the arrow to the other site. -/
private def good (x : Site d) (e : Fin d × Bool) (w : List (Site d)) (z : Site d) :
    Set (Instr d) :=
  if w.count z % 3 = 0 then {none} else {some (if z = x then e else (e.1, !e.2))}

private lemma pair_stops {x z : Site d} {e : Fin d × Bool} (hx : x ∈ V) (hy : nbr x e ∈ V)
    (hlast : ∀ a ∈ V, ¬ (a = x ∨ a = nbr x e) → ∀ z, (z = x ∨ z = nbr x e) → rk a < rk z)
    {h : Site d → ℕ} {ins : Site d → ℕ → Instr d} (hv : WovenAt ins) {w : List (Site d)}
    (hw : Follows V K rk (h, ins) w) (hz : IsNext V K rk (h, ins) w z)
    (hzp : z = x ∨ z = nbr x e) (h1 : pairCount (h, ins) w x (nbr x e) = 1)
    (hs : ins z (w.count z) ∈ good x e w z) :
    ∃ w', Follows V K rk (h, ins) w' ∧ (∀ a, ¬ IsNext V K rk (h, ins) w' a) ∧
      pairCount (h, ins) w' x (nbr x e) = 1 := by
  have hxy : x ≠ nbr x e := (nbr_ne x e).symm
  unfold good at hs
  by_cases h0 : w.count z % 3 = 0
  · rw [ite_eq_left h0] at hs
    exact ⟨_, sleep_stops hxy hlast hw hz hzp h1 hs⟩
  rw [ite_eq_right h0] at hs
  by_cases hzx : z = x
  · rw [ite_eq_left hzx] at hs
    exact arrow_stops hxy hlast hv hw hz hzp (Or.inr rfl) (by rw [hzx]; exact hxy.symm) hy h1 hs
      (by rw [hzx])
  · rw [ite_eq_right hzx] at hs
    have hzy : z = nbr x e := hzp.resolve_left hzx
    exact arrow_stops hxy hlast hv hw hz hzp (Or.inl rfl) (Ne.symm hzx) hx h1 hs
      (by rw [hzy]; exact nbr_back x e)

/-! ### The law -/

private lemma arrowLaw_singleton (p : Fin d × Bool) :
    arrowLaw d {p} = ENNReal.ofReal (1 / (2 * d)) := by
  unfold arrowLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private lemma le_stepLaw_good (hd : 1 ≤ d) (x : Site d) (e : Fin d × Bool) (w : List (Site d))
    (z : Site d) : ENNReal.ofReal (1 / (2 * d)) ≤ stepLaw d (w.count z) (good x e w z) := by
  unfold good stepLaw
  by_cases h0 : w.count z % 3 = 0
  · rw [ite_eq_left h0, ite_eq_left h0, Measure.dirac_apply_of_mem (Set.mem_singleton _),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_le_one (by linarith)]
    linarith
  · rw [ite_eq_right h0, ite_eq_right h0,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    have hpre : ∀ p : Fin d × Bool, (some : Fin d × Bool → Instr d) ⁻¹' {some p} = {p} :=
      fun p => by
        ext
        simp
    rw [hpre, arrowLaw_singleton]

/-! ### The statement -/

theorem CapPairPiece_holds : CapPairPiece := by
  intro hstab hind hfacts d _ hd2 V K hK h x e hx hy'
  have hd : 1 ≤ d := by omega
  obtain ⟨hprob, hae⟩ := hfacts d
  set μ := wovenMeasure d with hμ
  have hgood : ∀ᵐ ins ∂μ, WovenAt ins ∧ ∀ y, {j | ins y j ≠ none}.Infinite := by
    filter_upwards [hae] with ins hi
    exact ⟨wovenAt_of_woven hi.1, hi.2⟩
  set y := nbr x e with hy
  have hxy : x ≠ y := (nbr_ne x e).symm
  set c : ℝ := 1 / (2 * d) with hcdef
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  obtain ⟨rk, hrk, hlast⟩ := exists_rank V x y
  have hjK : ∀ᵐ ins ∂μ, ∀ z, capJumps d V K (h, ins) z ≤ K := by
    filter_upwards [hgood] with ins hins z
    exact ((hstab d V K h ins hins.2).1 z).2
  set J : Set (Site d → ℕ → Instr d) := {ins | 1 ≤ capJumps d V K (h, ins) x} with hJ
  set N : Set (Site d → ℕ → Instr d) :=
    {ins | 1 ≤ capRet d V K (h, ins) x + capRet d V K (h, ins) y} with hN
  have hJm : MeasurableSet J := measurableSet_le measurable_const (measurable_capJumps V K h x)
  -- the first times
  set E : List (Site d) × Site d → Set (Site d → ℕ → Instr d) :=
    fun q => {ins | FirstAt V K rk h x y q.1 q.2 ins} with hE
  set F : List (Site d) × Site d → Set (Site d → ℕ → Instr d) :=
    fun q => E q ∩ {ins | ins q.2 (q.1.count q.2) ∈ good x e q.1 q.2} with hF
  have hEm : ∀ q, MeasurableSet (E q) := fun q => measurableSet_firstAt h x y q.1 q.2
  have hFm : ∀ q, MeasurableSet (F q) := fun q => by
    have hev : Measurable fun ins : Site d → ℕ → Instr d => ins q.2 (q.1.count q.2) :=
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    exact (hEm q).inter (hev (MeasurableSet.of_discrete (s := good x e q.1 q.2)))
  have hEd : Pairwise (Function.onFun Disjoint E) := fun q q' hqq =>
    Set.disjoint_left.2 fun ins h1 h2 => by
      obtain ⟨e1, e2⟩ := FirstAt.unique hrk h1 h2
      exact hqq (Prod.ext e1 e2)
  have hFd : Pairwise (Function.onFun Disjoint F) := fun q q' hqq =>
    (hEd hqq).mono Set.inter_subset_left Set.inter_subset_left
  have hFE : (⋃ q, F q) ⊆ ⋃ q, E q := Set.iUnion_mono fun q => Set.inter_subset_left
  have hprod : μ (⋃ q, E q) * ENNReal.ofReal c ≤ μ (⋃ q, F q) := by
    rw [measure_iUnion hFd hFm, measure_iUnion hEd hEm, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun q => ?_
    refine le_of_le_of_eq ?_ (hind d q.2 (q.1.count q.2) (E q) (hEm q)
      (fun i i' hii hi => FirstAt.congr hii hi) (good x e q.1 q.2)).symm
    gcongr
    exact le_stepLaw_good hd x e q.1 q.2
  -- an entry which ends the run leaves the pair nonempty
  have hmemN : ∀ ins, WovenAt ins → ∀ q, ins ∈ E q →
      ins q.2 (q.1.count q.2) ∈ good x e q.1 q.2 → ins ∈ N := by
    intro ins hv q hq hs
    obtain ⟨hw, hz, hzp, h1, -⟩ := hq
    obtain ⟨w', hw', hmax, hp⟩ := pair_stops hx hy' hlast hv hw hz hzp h1 hs
    have hcount := capCount_of_maximal hw' hmax
    show 1 ≤ capRet d V K (h, ins) x + capRet d V K (h, ins) y
    rw [capRet_eq hcount, capRet_eq hcount]
    exact hp.ge
  have hFN : μ (⋃ q, F q) ≤ μ N := by
    refine measure_mono_ae ?_
    filter_upwards [hgood] with ins hins hm
    obtain ⟨q, hq, hs⟩ := Set.mem_iUnion.1 hm
    exact hmemN ins hins.1 q hq hs
  have hJN : J ≤ᵐ[μ] (N ∪ ((⋃ q, E q) \ ⋃ q, F q) : Set (Site d → ℕ → Instr d)) := by
    filter_upwards [hgood] with ins hins hj
    by_cases hn : ins ∈ N
    · exact Or.inl hn
    refine Or.inr ⟨?_, fun hS => ?_⟩
    swap
    · obtain ⟨q, hq, hs⟩ := Set.mem_iUnion.1 hS
      exact hn (hmemN ins hins.1 q hq hs)
    obtain ⟨w, hw, hmax⟩ := exists_maximal (V := V) (K := K) (rk := rk) (h := h) hins.2
    have hcount := capCount_of_maximal hw hmax
    have hux : 0 < w.count x := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have : 1 ≤ capJumps d V K (h, ins) x := hj
      unfold capJumps at this
      rw [hcount, ENat.toNat_natCast, h0] at this
      simp [jumpsOut] at this
    have h0 : pairCount (h, ins) w x y = 0 := by
      have : ¬ 1 ≤ capRet d V K (h, ins) x + capRet d V K (h, ins) y := hn
      rw [capRet_eq hcount, capRet_eq hcount] at this
      unfold pairCount
      omega
    classical
    have hex : ∃ k, k < w.length ∧ Hit V K rk (h, ins) x y (w.take k) :=
      exists_hit hxy hw (Or.inl hux) h0
    obtain ⟨hk, h1, z, hzp, hz⟩ := Nat.find_spec hex
    refine Set.mem_iUnion.2 ⟨(w.take (Nat.find hex), z), hw.take _, hz, hzp, h1,
      fun j hj' hh => ?_⟩
    change j < (w.take (Nat.find hex)).length at hj'
    change Hit V K rk (h, ins) x y ((w.take (Nat.find hex)).take j) at hh
    rw [List.length_take] at hj'
    rw [List.take_take, min_eq_left (by omega)] at hh
    exact Nat.find_min hex (show j < Nat.find hex by omega) ⟨by omega, hh⟩
  -- the chance of a jump against the chance of a nonempty pair
  have hcJ : c * μ.real J ≤ μ.real N := by
    have h1 : μ.real (⋃ q, E q) * c ≤ μ.real (⋃ q, F q) := by
      have := ENNReal.toReal_mono (measure_ne_top μ _) hprod
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at this
    have h2 : μ.real (⋃ q, F q) ≤ μ.real N := ENNReal.toReal_mono (measure_ne_top _ _) hFN
    have h3 : μ.real J ≤ μ.real N + (μ.real (⋃ q, E q) - μ.real (⋃ q, F q)) := by
      rw [← measureReal_sdiff hFE (MeasurableSet.iUnion hFm)]
      refine le_trans ?_ (measureReal_union_le _ _)
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hJN)
    have h4 := mul_le_mul_of_nonneg_left h3 hc.le
    have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hc1)
    linarith
  have hm : capMW d V K h x ≤ K * μ.real J := by
    have hint : Integrable (J.indicator fun _ => (K : ℝ)) μ :=
      (integrable_const _).indicator hJm
    have hle : (fun ins => (capJumps d V K (h, ins) x : ℝ)) ≤ᵐ[μ] J.indicator fun _ => (K : ℝ) := by
      filter_upwards [hjK] with ins hins
      by_cases hj : ins ∈ J
      · rw [Set.indicator_of_mem hj]
        exact_mod_cast hins x
      · rw [Set.indicator_of_notMem hj]
        have : capJumps d V K (h, ins) x = 0 := by
          have : ¬ 1 ≤ capJumps d V K (h, ins) x := hj
          omega
        simp [this]
    have := integral_mono_of_nonneg (ae_of_all _ fun ins => Nat.cast_nonneg _) hint hle
    rwa [integral_indicator_const _ hJm, smul_eq_mul, mul_comm] at this
  have hint : ∀ z, Integrable (fun ins => (capRet d V K (h, ins) z : ℝ)) μ := fun z => by
    refine Integrable.of_bound ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_capRet h z)).aestronglyMeasurable
      ((h z + ∑ _y ∈ Finset.univ.image (nbr z), K : ℕ) : ℝ) ?_
    filter_upwards [hjK] with ins hins
    rw [Real.norm_natCast]
    exact_mod_cast capRet_le hins
  have hr : μ.real N ≤ capRW d V K h x + capRW d V K h y := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun ins => add_nonneg (Nat.cast_nonneg (capRet d V K (h, ins) x))
        (Nat.cast_nonneg (capRet d V K (h, ins) y))) ((hint x).add (hint y)) 1
    rw [one_mul, integral_add (hint x) (hint y)] at hmarkov
    have hset : N = {ins | (1 : ℝ) ≤ (capRet d V K (h, ins) x : ℝ)
        + (capRet d V K (h, ins) y : ℝ)} := by
      ext ins
      show _ ↔ (1 : ℝ) ≤ _
      rw [← Nat.cast_add, Nat.one_le_cast]
      rfl
    rw [hset]
    exact hmarkov
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  calc c / K * capMW d V K h x ≤ c / K * (K * μ.real J) :=
        mul_le_mul_of_nonneg_left hm (div_nonneg hc.le hKpos.le)
    _ = c * μ.real J := by field_simp
    _ ≤ μ.real N := hcJ
    _ ≤ _ := hr

end SandpilePoint
