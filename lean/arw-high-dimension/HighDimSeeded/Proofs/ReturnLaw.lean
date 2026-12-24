/-
`ReturnLawStmt`: whatever the state from which a return starts, the steps and retention bits of
the tree of the walk are independent. With the sleepers and the gap bits fixed, the steps and
retention bits are read from one i.i.d. family at adaptively chosen indices, none twice.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.WalkMarkLaw
import HighDimSeeded.Proofs.TreeHit

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace ReturnLawProof

open WalkLaw TreeHitProof

variable {d : ℕ}

/-- One index for each jump of each site and one spare for each vertex. -/
abbrev Idx (d : ℕ) := (Site d × ℕ) ⊕ ℕ

section Reading

variable (a : Site d → Bool) (g : Site d → ℕ → Bool)

/-- The mark of vertex `k` with step and retention `c`, for sleepers `a` and gap bits `g`. -/
def mk (s : ASt d) (k : ℕ) (c : Site d × Bool) : Mark d :=
  let y := WalkLaw.pos s k c.1
  (c.1, g y (s.used y + (abit false s k y (a y)).toNat), a y, c.2)

/-- The state before vertex `k`, from the steps and retention bits of the earlier vertices. -/
def stv (v : ℕ → Site d × Bool) : ℕ → ASt d
  | 0 => init
  | k + 1 => next false (stv v k) k (mk a g (stv v k) k (v k))

/-- The index which vertex `k` reads. -/
def rd (s : ASt d) (k : ℕ) : Idx d :=
  match src s k with
  | some q => Sum.inl q
  | none => Sum.inr k

def pk (n : ℕ) (prev : Fin n → Site d × Bool) : Idx d :=
  rd (stv a g (fun j => if h : j < n then prev ⟨j, h⟩ else (0, false)) n) n

lemma stv_congr (v w : ℕ → Site d × Bool) (k : ℕ) (h : ∀ j < k, v j = w j) :
    stv a g v k = stv a g w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stv]
    rw [ih fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)]

lemma pk_eq (v : ℕ → Site d × Bool) (k : ℕ) :
    pk a g k (fun i => v i.val) = rd (stv a g v k) k := by
  unfold pk
  rw [stv_congr a g _ v k fun j hj => by simp [hj]]

/-- No index is read twice. -/
lemma pk_injective (v : ℕ → Site d × Bool) :
    Function.Injective fun n => pk a g n fun i => v i.val := by
  intro k k' h
  simp only [pk_eq] at h
  set m : ℕ → Mark d := fun k => mk a g (stv a g v k) k (v k) with hm
  have hst : ∀ n, stM false m n = stv a g v n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show next false (stM false m n) n (m n) = _
      rw [ih]
      rfl
  unfold rd at h
  cases hq : src (stv a g v k) k with
  | none =>
    cases hq' : src (stv a g v k') k' with
    | none =>
      rw [hq, hq'] at h
      exact Sum.inr_injective h
    | some q' =>
      rw [hq, hq'] at h
      exact absurd h (by simp)
  | some q =>
    cases hq' : src (stv a g v k') k' with
    | none =>
      rw [hq, hq'] at h
      exact absurd h (by simp)
    | some q' =>
      rw [hq, hq'] at h
      have hqq : q = q' := Sum.inl_injective h
      refine (reads_inj false m k k' 0 0 ?_).1
      show idx0 (stM false m k) k = idx0 (stM false m k') k'
      unfold idx0
      rw [hst, hst, hq, hq', hqq]

end Reading

/-- The steps and retention bits in the tables. -/
def tX (T : Tab d) : Idx d → Site d × Bool :=
  Sum.elim (fun q => (T.1.2 q.1 q.2).2) (fun k => sk (T.2 k))

lemma abit_prop (s : ASt d) (k : ℕ) (y : Site d) (x z : Bool) :
    abit false s k y (if fst false s k y then x else z) = abit false s k y x := by
  unfold abit fst
  cases s.bit y <;> simp

/-- The state depends on the mark of a vertex only through what is kept here. -/
lemma next_markOf (T : Tab d) (s : ASt d) (k : ℕ) (c : Site d × Bool) :
    next false s k (markOf false T s k c)
      = next false s k (mk T.1.1 (fun y n => (T.1.2 y n).1) s k c) := by
  set ac := decide (k = 0) || ((src s k).isSome && c.2) with hac
  have h1 : act s k (markOf false T s k c) = ac := rfl
  have h2 : act s k (mk T.1.1 (fun y n => (T.1.2 y n).1) s k c) = ac := rfl
  cases hc : ac with
  | false =>
    rw [skipped false s k _ (h1.trans hc), skipped false s k _ (h2.trans hc)]
  | true =>
    set y := WalkLaw.pos s k c.1 with hy
    have hp : (markOf false T s k c).2.2.1
        = if fst false s k y then T.1.1 y else (T.2 k).2.2.1 := by
      show (if ac && fst false s k y then T.1.1 y else (T.2 k).2.2.1) = _
      rw [hc, Bool.true_and]
    have ha : abit false s k y (markOf false T s k c).2.2.1 = abit false s k y (T.1.1 y) := by
      rw [hp]
      exact abit_prop s k y _ _
    have hf : (markOf false T s k c).2.1
        = (T.1.2 y (s.used y + (abit false s k y (T.1.1 y)).toNat)).1 := by
      rw [← ha]
      show (if ac then (T.1.2 y (s.used y
        + (abit false s k y (markOf false T s k c).2.2.1).toNat)).1 else (T.2 k).2.1) = _
      rw [hc]
      rfl
    unfold next
    rw [h1, h2, hc]
    simp only [ite_true]
    have e1 : (markOf false T s k c).1 = c.1 := rfl
    have e2 : (mk T.1.1 (fun y n => (T.1.2 y n).1) s k c).1 = c.1 := rfl
    have e3 : (mk T.1.1 (fun y n => (T.1.2 y n).1) s k c).2.2.1 = T.1.1 y := rfl
    have e4 : (mk T.1.1 (fun y n => (T.1.2 y n).1) s k c).2.1
        = (T.1.2 y (s.used y + (abit false s k y (T.1.1 y)).toNat)).1 := rfl
    rw [e1, e2, e3, e4, ← hy, ha, hf]

/-- The steps and retention bits of the run are the adaptive reading. -/
lemma run_sk (T : Tab d) :
    (fun k => sk (run false T k))
      = adaptRead (pk T.1.1 fun y n => (T.1.2 y n).1) (tX T) := by
  set a := T.1.1 with ha
  set g : Site d → ℕ → Bool := fun y n => (T.1.2 y n).1 with hg
  set v : ℕ → Site d × Bool := fun k => sk (run false T k) with hv
  have hc : ∀ k, v k = ek T (st false T k) k := fun k => rfl
  have hst : ∀ k, st false T k = stv a g v k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show next false (st false T k) k (markOf false T (st false T k) k (ek T (st false T k) k))
        = next false (stv a g v k) k (mk a g (stv a g v k) k (v k))
      rw [← hc, ← ih]
      exact next_markOf T _ k (v k)
  have hr : ∀ k, v k = tX T (pk a g k fun i => v i.val) := by
    intro k
    rw [pk_eq, ← hst, hc]
    unfold ek rd
    cases src (st false T k) k with
    | none => rfl
    | some q => rfl
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [adaptRead_eq, hr n]
    congr 2
    funext i
    exact ih i.val i.isLt

lemma measurable_sk : Measurable (sk : Mark d → Site d × Bool) := by
  unfold sk
  fun_prop

/-- The steps and retention bits of independent marks. -/
lemma marks_sk (lam p : ℝ) :
    (marksLaw d lam 0 p).map (fun ω k => sk (ω k))
      = Measure.infinitePi fun _ : ℕ => (stepLaw d).prod (coin01 p) := by
  unfold marksLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_sk), map_sk]

end ReturnLawProof

open ReturnLawProof WalkLaw TreeHitProof in
theorem ReturnLawStmt_holds : ReturnLawStmt := by
  intro d lam p hd hlam hp v η
  set a : Site d → Bool := fun x => decide (η (v + x) = none) with hadef
  have := Gap.prob_instr (d := d) hd hlam
  have hmk : IsProbabilityMeasure (marksLaw d lam 0 p) := by unfold marksLaw; infer_instance
  have hstk : IsProbabilityMeasure (stackLaw d lam p) := by unfold stackLaw; infer_instance
  have henv : Measurable fun z : ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) × Marks d =>
      (envFrom η v z.1, z.2) := by
    refine Measurable.prodMk (Measurable.prodMk (Measurable.prodMk measurable_const ?_) ?_)
      measurable_snd
    · refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun i => ?_
      exact (measurable_pi_apply i).comp ((measurable_pi_apply (v + x)).comp
        (measurable_fst.comp measurable_fst))
    · refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun i => ?_
      exact (measurable_pi_apply i).comp ((measurable_pi_apply (v + x)).comp
        (measurable_snd.comp measurable_fst))
  have hsks : Measurable fun (ω : Marks d) (k : ℕ) => sk (ω k) :=
    measurable_pi_iff.2 fun k => measurable_sk.comp (measurable_pi_apply k)
  have hwalk : (fun z : ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) × Marks d =>
        skel (walkMarks false (envFrom η v z.1) z.2))
      = (fun (ω : Marks d) (k : ℕ) => sk (ω k)) ∘ run false
        ∘ (fun z : KEnv d × Marks d => tab z.1 z.2) ∘ fun z => (envFrom η v z.1, z.2) := by
    funext z
    show skel (walkMarks false (envFrom η v z.1) z.2) = _
    rw [walkMarks_eq]
    rfl
  have hm : Measurable fun z : ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) × Marks d =>
      skel (walkMarks false (envFrom η v z.1) z.2) := by
    rw [hwalk]
    exact hsks.comp ((measurable_run false).comp (measurable_tab.comp henv))
  refine ⟨hm.aemeasurable, ?_⟩
  have htarget : (marksLaw d lam 0 p).map skel
      = Measure.infinitePi fun _ : ℕ => (stepLaw d).prod (coin01 p) := marks_sk lam p
  rw [htarget]
  set ν : Measure (Site d × Bool) := (stepLaw d).prod (coin01 p) with hν
  set γ : Measure Bool := coin01 (sOf lam) with hγ
  -- the gap bits, and the directions and retention bits of the jumps
  set G : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool) → Site d → ℕ → Bool × Site d × Bool :=
    fun z x n => (gapBit (z.1 x) n, jumpDir (z.1 x) n, z.2 x (jumpAt (z.1 x) n)) with hGdef
  have hGm : Measurable G := by
    have hI : ∀ y : Site d, Measurable fun z : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool) =>
        fun n => (z.1 y n, z.2 y n) := by
      intro y
      refine measurable_pi_iff.2 fun n => Measurable.prodMk ?_ ?_
      · exact (measurable_pi_apply n).comp ((measurable_pi_apply y).comp measurable_fst)
      · exact (measurable_pi_apply n).comp ((measurable_pi_apply y).comp measurable_snd)
    exact measurable_pi_iff.2 fun y => Gap.measurable_out.comp (hI y)
  set shift : (Site d → ℕ → Bool × Site d × Bool) → Site d → ℕ → Bool × Site d × Bool :=
    fun q y => q (v + y) with hshift
  have hsm : Measurable shift := measurable_pi_iff.2 fun y => measurable_pi_apply _
  set unz : (Site d → ℕ → Bool × Site d × Bool)
      → (Site d × ℕ → Bool) × (Site d × ℕ → Site d × Bool) :=
    fun q => (fun c => (q c.1 c.2).1, fun c => (q c.1 c.2).2) with hunz
  have hum : Measurable unz := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.2 fun c => measurable_fst.comp
        ((measurable_pi_apply c.2).comp (measurable_pi_apply c.1))
    · exact measurable_pi_iff.2 fun c => measurable_snd.comp
        ((measurable_pi_apply c.2).comp (measurable_pi_apply c.1))
  set Γ := Measure.infinitePi fun _ : Site d × ℕ => γ with hΓ
  set N := Measure.infinitePi fun _ : Site d × ℕ => ν with hN
  have hjumps : (stackLaw d lam p).map (unz ∘ shift ∘ G) = Γ.prod N := by
    have hG : (stackLaw d lam p).map G
        = Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => γ.prod ν :=
      GapLawStmt_holds d lam p hd hlam hp
    have hS : (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => γ.prod ν).map
        shift = Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => γ.prod ν :=
      Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : Site d => Measure.infinitePi fun _ : ℕ => γ.prod ν)
        (f := fun y => v + y) (add_right_injective v)
    have hU : (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => γ.prod ν).map
        unz = Γ.prod N := by
      rw [← Measure.infinitePi_map_curry (fun (_ : Site d) (_ : ℕ) => γ.prod ν),
        Measure.map_map hum (MeasurableEquiv.curry (Site d) ℕ (Bool × Site d × Bool)).measurable,
        ← Gap.zip_infinitePi (fun _ : Site d × ℕ => γ) (fun _ : Site d × ℕ => ν),
        Measure.map_map (hum.comp (MeasurableEquiv.curry (Site d) ℕ _).measurable)
          (by fun_prop)]
      exact Measure.map_id
    rw [← Measure.map_map hum (hsm.comp hGm), ← Measure.map_map hsm hGm, hG, hS, hU]
  -- together with the spares
  set Φ : ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) × Marks d
      → (Site d × ℕ → Bool) × (Idx d → Site d × Bool) :=
    fun z => ((unz (shift (G z.1))).1,
      Sum.elim (unz (shift (G z.1))).2 fun k => sk (z.2 k)) with hΦ
  set M := Measure.infinitePi fun _ : Idx d => ν with hM
  have helim : Measurable fun w : (Site d × ℕ → Site d × Bool) × (ℕ → Site d × Bool) =>
      Sum.elim w.1 w.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    cases j with
    | inl j => exact (measurable_pi_apply j).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hΦlaw : ((stackLaw d lam p).prod (marksLaw d lam 0 p)).map Φ = Γ.prod M := by
    have h1 : ((stackLaw d lam p).prod (marksLaw d lam 0 p)).map
          (Prod.map (unz ∘ shift ∘ G) fun ω k => sk (ω k))
        = (Γ.prod N).prod (Measure.infinitePi fun _ : ℕ => ν) := by
      rw [← Measure.map_prod_map _ _ (hum.comp (hsm.comp hGm)) hsks, hjumps, marks_sk]
    have h2 : Γ.prod M = ((Γ.prod N).prod (Measure.infinitePi fun _ : ℕ => ν)).map
        (Prod.map id (fun w => Sum.elim w.1 w.2) ∘ MeasurableEquiv.prodAssoc) := by
      rw [← Measure.map_map (measurable_id.prodMap helim) MeasurableEquiv.prodAssoc.measurable,
        Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id helim, Measure.map_id,
        sum_elim_law ν]
    rw [h2, ← h1, Measure.map_map
      ((measurable_id.prodMap helim).comp MeasurableEquiv.prodAssoc.measurable)
      ((hum.comp (hsm.comp hGm)).prodMap hsks)]
    rfl
  have hΦm : Measurable Φ := by
    refine Measurable.prodMk (measurable_fst.comp (hum.comp (hsm.comp (hGm.comp measurable_fst))))
      (helim.comp (Measurable.prodMk ?_ (hsks.comp measurable_snd)))
    exact measurable_snd.comp (hum.comp (hsm.comp (hGm.comp measurable_fst)))
  -- the reading, for fixed gap bits
  set T : (Site d × ℕ → Bool) × (Idx d → Site d × Bool) → Tab d :=
    fun w => ((a, fun y n => (w.1 (y, n), w.2 (Sum.inl (y, n)))),
      fun k => ((w.2 (Sum.inr k)).1, false, false, (w.2 (Sum.inr k)).2)) with hT
  have hTm : Measurable T := by
    refine Measurable.prodMk (Measurable.prodMk measurable_const ?_) ?_
    · refine measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun n => Measurable.prodMk ?_ ?_
      · exact (measurable_pi_apply (y, n)).comp measurable_fst
      · exact (measurable_pi_apply _).comp measurable_snd
    · refine measurable_pi_iff.2 fun k => ?_
      have h : Measurable fun w : (Site d × ℕ → Bool) × (Idx d → Site d × Bool) =>
          w.2 (Sum.inr k) := (measurable_pi_apply _).comp measurable_snd
      exact (measurable_fst.comp h).prodMk
        (measurable_const.prodMk (measurable_const.prodMk (measurable_snd.comp h)))
  set R : (Site d × ℕ → Bool) × (Idx d → Site d × Bool) → ℕ → Site d × Bool :=
    fun w k => sk (run false (T w) k) with hR
  have hRm : Measurable R := hsks.comp ((measurable_run false).comp hTm)
  have hRw : ∀ w, R w = adaptRead (pk a fun y n => w.1 (y, n)) w.2 := by
    intro w
    have htX : tX (T w) = w.2 := by
      funext j
      cases j with
      | inl j => rfl
      | inr j => rfl
    show (fun k => sk (run false (T w) k)) = _
    rw [run_sk, htX]
  have hcomp : (fun z : ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) × Marks d =>
      skel (walkMarks false (envFrom η v z.1) z.2)) = R ∘ Φ := by
    funext z
    show skel (walkMarks false (envFrom η v z.1) z.2) = R (Φ z)
    rw [walkMarks_eq, hRw]
    have h : skel (run false (tab (envFrom η v z.1) z.2))
        = fun k => sk (run false (tab (envFrom η v z.1) z.2) k) := rfl
    rw [h, run_sk]
    have htX : tX (tab (envFrom η v z.1) z.2) = (Φ z).2 := by
      funext j
      cases j with
      | inl j => rfl
      | inr j => rfl
    rw [htX]
    rfl
  rw [hcomp, ← Measure.map_map hRm hΦm, hΦlaw]
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hRm hS, Measure.prod_apply (hRm hS)]
  have hsec : ∀ gc : Site d × ℕ → Bool, M (Prod.mk gc ⁻¹' (R ⁻¹' S))
      = (Measure.infinitePi fun _ : ℕ => ν) S := by
    intro gc
    set f := pk a fun y n => gc (y, n) with hf
    have hread : M.map (adaptRead f) = Measure.infinitePi fun _ : ℕ => ν :=
      AdaptiveReadStmt_holds (Idx d) (Site d × Bool) ν f (pk_injective _ _)
    have hpre : Prod.mk gc ⁻¹' (R ⁻¹' S) = adaptRead f ⁻¹' S := by
      ext X
      show R (gc, X) ∈ S ↔ adaptRead f X ∈ S
      rw [hRw]
    rw [hpre, ← Measure.map_apply (measurable_adaptRead_fin f) hS, hread]
  simp only [hsec, lintegral_const, measure_univ, mul_one]

end ArwHighDim.Seeded
