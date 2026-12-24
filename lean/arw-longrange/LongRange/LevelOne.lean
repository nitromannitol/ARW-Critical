/-
The exploration of a box of level one, one mark read at a time: what `SurvivePiece` and
`LevelOneCountPiece` share. The marks of level one are collected in independent coordinates, one for
each site (its bit, its sleeps and its categories) and one for each jump (its local step), and the
exploration `run1` is the final state of a procedure which reads one coordinate at a time.
-/
import LongRange.MarkLaws

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace LevelOne

open MarkLaws

/-! ## Infinite products -/

lemma infinitePi_sum {α β : Type*} {X : α ⊕ β → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.infinitePi fun a => μ (.inl a)).prod (Measure.infinitePi fun b => μ (.inr b))).map
      (MeasurableEquiv.sumPiEquivProdPi X).symm = Measure.infinitePi μ := by
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  rw [MeasurableEquiv.map_apply]
  have h : (MeasurableEquiv.sumPiEquivProdPi X).symm ⁻¹' Set.pi s t
      = (Set.pi s.toLeft fun a => t (.inl a)) ×ˢ (Set.pi s.toRight fun b => t (.inr b)) := by
    ext p
    constructor
    · intro h
      exact ⟨fun a ha => h (.inl a) (Finset.mem_toLeft.1 ha),
        fun b hb => h (.inr b) (Finset.mem_toRight.1 hb)⟩
    · rintro ⟨h1, h2⟩ (a | b) hi
      · exact h1 a (Finset.mem_toLeft.2 hi)
      · exact h2 b (Finset.mem_toRight.2 hi)
  rw [h, Measure.prod_prod, Measure.infinitePi_pi _ (fun a _ => ht _),
    Measure.infinitePi_pi _ (fun b _ => ht _), Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]

/-! ## The coordinates -/

variable {d : ℕ}

/-- One coordinate for each site and one for each jump. -/
abbrev Idx (d : ℕ) := Site d ⊕ (Site d × ℕ)

/-- The bit of a site, and its sleeps and categories of level one. -/
abbrev SiteVal := Bool × (ℕ → Bool × Fin 3)

/-- The values of the coordinates. -/
def Val (d : ℕ) : Idx d → Type
  | .inl _ => SiteVal
  | .inr _ => Site d

instance instMeasurableSpaceVal (i : Idx d) : MeasurableSpace (Val d i) :=
  match i with
  | .inl _ => inferInstanceAs (MeasurableSpace SiteVal)
  | .inr _ => inferInstanceAs (MeasurableSpace (Site d))

/-- The law of the coordinate of a site. -/
noncomputable def siteLaw (d : ℕ) (lam : ℝ) (sc : Scale) : Measure SiteVal :=
  (coin (rOf lam)).prod
    (Measure.infinitePi fun _ : ℕ => (coin (sOf lam)).prod (catLaw d sc 1))

/-- The laws of the coordinates. -/
noncomputable def coordLaw (d : ℕ) (lam : ℝ) (sc : Scale) : (i : Idx d) → Measure (Val d i)
  | .inl _ => siteLaw d lam sc
  | .inr _ => vLaw d sc 1

/-- The coordinates of the marks. -/
def coords (ξ : Marks d) : (i : Idx d) → Val d i
  | .inl x => (ξ.1 x, fun j => (sigma ξ x j, cat ξ 1 (x, j)))
  | .inr q => vv ξ 1 q

lemma site_prob {lam : ℝ} {sc : Scale} (h : Probs d lam sc) :
    IsProbabilityMeasure (siteLaw d lam sc) := by
  have := h.coinR
  have := h.coinS
  have := h.catP 0
  unfold siteLaw
  infer_instance

lemma coord_prob {lam : ℝ} {sc : Scale} (h : Probs d lam sc) (i : Idx d) :
    IsProbabilityMeasure (coordLaw d lam sc i) := by
  cases i with
  | inl x => exact site_prob h
  | inr q => exact h.vP 0

variable {lam : ℝ} {sc : Scale}

/-- The marks of level one of one instruction. -/
def jumpOne (m : JumpMark d) : (Bool × Fin 3) × Site d := ((m.1, (m.2.1 0).1), (m.2.1 0).2.1)

lemma measurable_jumpOne : Measurable (jumpOne : JumpMark d → _) := by
  unfold jumpOne
  fun_prop

lemma map_jumpOne (h : Probs d lam sc) (x : Site d) :
    (jumpLaw d lam sc x).map jumpOne
      = ((coin (sOf lam)).prod (catLaw d sc 1)).prod (vLaw d sc 1) := by
  have := h.coinS
  have := h.catP 0
  have := h.vP 0
  have := h.resP 0 (offset d sc 1 x)
  have := h.zP 0
  have := fun n => h.level n x
  have := h.dP
  let g : (ℕ → LevelMark d) × (ℕ → Site d) → Fin 3 × Site d :=
    fun p => ((p.1 0).1, (p.1 0).2.1)
  have hg : Measurable g := by unfold g; fun_prop
  have h1 : (jumpOne : JumpMark d → _)
      = MeasurableEquiv.prodAssoc.symm ∘ Prod.map id g := rfl
  have h2 : ((Measure.infinitePi fun i : ℕ => levelLaw d sc (i + 1) x).prod
      (Measure.infinitePi fun N : ℕ => dLaw d sc N)).map g
        = (catLaw d sc 1).prod (vLaw d sc 1) := by
    have e1 : g = (Prod.map id Prod.fst) ∘ (Function.eval 0) ∘ Prod.fst := rfl
    rw [e1, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_fst_prod, measure_univ,
      one_smul, Measure.infinitePi_map_eval]
    change ((catLaw d sc 1).prod ((vLaw d sc 1).prod
      ((resLaw d sc 1 (offset d sc 1 x)).prod (zLaw d sc 1)))).map (Prod.map id Prod.fst) = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  have h3 : (jumpLaw d lam sc x).map (Prod.map id g)
      = (coin (sOf lam)).prod ((catLaw d sc 1).prod (vLaw d sc 1)) := by
    unfold jumpLaw
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, h2]
  rw [h1, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap hg), h3]
  exact (MeasurePreserving.symm _ ⟨MeasurableEquiv.prodAssoc.measurable,
    Measure.prodAssoc_prod⟩).map_eq

/-- The marks of level one of the instructions of one site. -/
def stackOne (w : ℕ → JumpMark d) : (ℕ → Bool × Fin 3) × (ℕ → Site d) :=
  (fun j => (jumpOne (w j)).1, fun j => (jumpOne (w j)).2)

lemma measurable_stackOne : Measurable (stackOne : (ℕ → JumpMark d) → _) := by
  unfold stackOne jumpOne
  fun_prop

lemma map_stackOne (h : Probs d lam sc) (x : Site d) :
    (Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x).map stackOne
      = (Measure.infinitePi fun _ : ℕ => (coin (sOf lam)).prod (catLaw d sc 1)).prod
          (Measure.infinitePi fun _ : ℕ => vLaw d sc 1) := by
  have := h.coinS
  have := h.catP 0
  have := h.vP 0
  have := h.jump x
  have e : (stackOne : (ℕ → JumpMark d) → _)
      = (fun y => (fun j => (y j).1, fun j => (y j).2)) ∘ (fun w j => jumpOne (w j)) := rfl
  have hm : Measurable fun (w : ℕ → JumpMark d) j => jumpOne (w j) := by
    unfold jumpOne
    fun_prop
  rw [e, ← Measure.map_map (by fun_prop) hm,
    Measure.infinitePi_map_pi _ (fun _ => measurable_jumpOne)]
  simp only [map_jumpOne h x]
  exact infinitePi_unzip _ _

lemma measurable_coords : Measurable (coords : Marks d → ∀ i, Val d i) := by
  refine Measurable.of_eval fun i => ?_
  cases i with
  | inl x =>
    change Measurable fun ξ : Marks d => (ξ.1 x, fun j => (jumpOne (ξ.2 x j)).1)
    unfold jumpOne
    fun_prop
  | inr q =>
    change Measurable fun ξ : Marks d => (jumpOne (ξ.2 q.1 q.2)).2
    unfold jumpOne
    fun_prop

/-- The coordinates of the marks are independent, with the laws `coordLaw`. -/
theorem map_coords (h : Probs d lam sc) :
    (marksLaw d lam sc).map coords = Measure.infinitePi (coordLaw d lam sc) := by
  have := h.coinR
  have := h.coinS
  have := h.catP 0
  have := h.vP 0
  have := h.jump
  have := coord_prob h
  have := site_prob h
  let SC : Measure (ℕ → Bool × Fin 3) :=
    Measure.infinitePi fun _ : ℕ => (coin (sOf lam)).prod (catLaw d sc 1)
  let V : Measure (ℕ → Site d) := Measure.infinitePi fun _ : ℕ => vLaw d sc 1
  let F1 : Marks d → (Site d → Bool) × ((Site d → ℕ → Bool × Fin 3) × (Site d → ℕ → Site d)) :=
    Prod.map id fun W => (fun x => (stackOne (W x)).1, fun x => (stackOne (W x)).2)
  let F2 := (MeasurableEquiv.prodAssoc (α := Site d → Bool) (β := Site d → ℕ → Bool × Fin 3)
    (γ := Site d → ℕ → Site d)).symm
  let F3 : ((Site d → Bool) × (Site d → ℕ → Bool × Fin 3)) × (Site d → ℕ → Site d)
      → (Site d → SiteVal) × (Site d × ℕ → Site d) :=
    Prod.map (fun p x => (p.1 x, p.2 x))
      (MeasurableEquiv.curry (Site d) ℕ (Site d)).symm
  let F4 : (Site d → SiteVal) × (Site d × ℕ → Site d) → ∀ i, Val d i :=
    (MeasurableEquiv.sumPiEquivProdPi (Val d)).symm
  have hs : Measurable fun W : Site d → ℕ → JumpMark d =>
      (fun x => (stackOne (W x)).1, fun x => (stackOne (W x)).2) := by
    unfold stackOne jumpOne
    fun_prop
  have hF1 : Measurable F1 := measurable_id.prodMap hs
  have hF2 : Measurable F2 := MeasurableEquiv.measurable _
  have hF3 : Measurable F3 := by
    refine Measurable.prodMap ?_ (MeasurableEquiv.measurable _)
    fun_prop
  have hF4 : Measurable F4 := MeasurableEquiv.measurable _
  have e : (coords : Marks d → _) = F4 ∘ F3 ∘ F2 ∘ F1 := by
    funext ξ i
    cases i <;> rfl
  have m1 : (marksLaw d lam sc).map F1
      = (Measure.infinitePi fun _ : Site d => coin (rOf lam)).prod
          ((Measure.infinitePi fun _ : Site d => SC).prod
            (Measure.infinitePi fun _ : Site d => V)) := by
    unfold marksLaw
    rw [← Measure.map_prod_map _ _ measurable_id hs, Measure.map_id]
    congr 1
    have e' : (fun W : Site d → ℕ → JumpMark d =>
          (fun x => (stackOne (W x)).1, fun x => (stackOne (W x)).2))
        = (fun y => (fun x => (y x).1, fun x => (y x).2)) ∘ (fun W x => stackOne (W x)) := rfl
    have hm : Measurable fun (W : Site d → ℕ → JumpMark d) x => stackOne (W x) := by
      unfold stackOne jumpOne
      fun_prop
    rw [e', ← Measure.map_map (by fun_prop) hm,
      Measure.infinitePi_map_pi _ (fun _ => measurable_stackOne)]
    simp only [map_stackOne h]
    exact infinitePi_unzip _ _
  have m2 : ((Measure.infinitePi fun _ : Site d => coin (rOf lam)).prod
        ((Measure.infinitePi fun _ : Site d => SC).prod
          (Measure.infinitePi fun _ : Site d => V))).map F2
      = ((Measure.infinitePi fun _ : Site d => coin (rOf lam)).prod
          (Measure.infinitePi fun _ : Site d => SC)).prod
            (Measure.infinitePi fun _ : Site d => V) :=
    (MeasurePreserving.symm _ ⟨MeasurableEquiv.prodAssoc.measurable,
      Measure.prodAssoc_prod⟩).map_eq
  have m3 : (((Measure.infinitePi fun _ : Site d => coin (rOf lam)).prod
        (Measure.infinitePi fun _ : Site d => SC)).prod
          (Measure.infinitePi fun _ : Site d => V)).map F3
      = (Measure.infinitePi fun _ : Site d => siteLaw d lam sc).prod
          (Measure.infinitePi fun _ : Site d × ℕ => vLaw d sc 1) := by
    have hz : Measurable fun p : (Site d → Bool) × (Site d → ℕ → Bool × Fin 3) =>
        fun x => (p.1 x, p.2 x) := by fun_prop
    unfold F3
    rw [← Measure.map_prod_map _ _ hz (MeasurableEquiv.measurable _)]
    congr 1
    · exact infinitePi_zip _ _
    · exact Measure.infinitePi_map_curry_symm fun (_ : Site d) (_ : ℕ) => vLaw d sc 1
  rw [e, ← Measure.map_map hF4 (hF3.comp (hF2.comp hF1)),
    ← Measure.map_map hF3 (hF2.comp hF1), ← Measure.map_map hF2 hF1, m1, m2, m3]
  exact infinitePi_sum (coordLaw d lam sc)

/-! ## The jumps made at a site, from its coordinate -/

/-- The first jump instruction. -/
noncomputable def firstJump (w : ℕ → Bool × Fin 3) : ℕ := sInf {j : ℕ | (w j).1 = false}

/-- What the jumps made at a site depend on. -/
abbrev Key := ℕ × (Bool × Fin 3) × (Bool × Fin 3) × (Bool × Fin 3)

/-- The values read at a site. -/
noncomputable def keyOf (w : ℕ → Bool × Fin 3) : Key :=
  (firstJump w, w 0, w (firstJump w), w (firstJump w + 1))

lemma measurable_firstJump : Measurable firstJump := by
  refine measurable_to_countable' fun n => ?_
  have h : firstJump ⁻¹' {n}
      = ({w | (w n).1 = false} ∩ ⋂ m, ⋂ _ : m < n, {w | (w m).1 = true})
        ∪ {w | n = 0 ∧ ∀ m, (w m).1 = true} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter]
    by_cases hw : ∃ j, (w j).1 = false
    · have hmem : (w (firstJump w)).1 = false := Nat.sInf_mem hw
      have hmin : ∀ m < firstJump w, (w m).1 = true := fun m hm => by
        have := Nat.notMem_of_lt_sInf hm
        simpa using this
      constructor
      · rintro rfl
        exact .inl ⟨hmem, hmin⟩
      · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
        · rcases lt_trichotomy (firstJump w) n with hlt | heq | hgt
          · rw [h2 _ hlt] at hmem
            exact absurd hmem (by simp)
          · exact heq
          · rw [hmin _ hgt] at h1
            exact absurd h1 (by simp)
        · rw [h2] at hmem
          exact absurd hmem (by simp)
    · have h0 : firstJump w = 0 := by
        have : {j : ℕ | (w j).1 = false} = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun j hj => hw ⟨j, hj⟩
        simp [firstJump, this]
      have ht : ∀ m, (w m).1 = true := fun m => by
        cases hm : (w m).1
        · exact absurd ⟨m, hm⟩ hw
        · rfl
      rw [h0]
      constructor
      · rintro rfl
        exact .inr ⟨rfl, ht⟩
      · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
        · rw [ht n] at h1
          exact absurd h1 (by simp)
        · rfl
  rw [h]
  have hco : ∀ (m : ℕ) (b : Bool), MeasurableSet {w : ℕ → Bool × Fin 3 | (w m).1 = b} :=
    fun m b => (measurable_fst.comp (measurable_pi_apply m)) (MeasurableSet.singleton b)
  refine ((hco n false).inter (.iInter fun m => .iInter fun _ => hco m true)).union ?_
  by_cases hn : n = 0
  · simp only [hn, true_and, Set.ofPred_forall]
    exact .iInter fun m => hco m true
  · simp [hn]

lemma measurable_keyOf : Measurable keyOf := by
  have h : Measurable fun p : (ℕ → Bool × Fin 3) × ℕ => p.1 p.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  have h1 : Measurable fun w : ℕ → Bool × Fin 3 => w (firstJump w) :=
    h.comp (measurable_id.prodMk measurable_firstJump)
  have h2 : Measurable fun w : ℕ → Bool × Fin 3 => w (firstJump w + 1) :=
    h.comp (measurable_id.prodMk (measurable_firstJump.add_const 1))
  unfold keyOf
  exact measurable_firstJump.prodMk ((measurable_pi_apply 0).prodMk (h1.prodMk h2))

/-- The jumps made at `x`, with their categories: with the old bit `γ` the first jump and one more
instruction, without it one instruction. -/
def emitK (x : Site d) (γ : Bool) (k : Key) : List ((Site d × ℕ) × Fin 3) :=
  if γ then
    ((x, k.1), k.2.2.1.2) :: if k.2.2.2.1 then [] else [((x, k.1 + 1), k.2.2.2.2)]
  else if k.2.1.1 then [] else [((x, 0), k.2.1.2)]

/-- The local ones among them. -/
def locals (l : List ((Site d × ℕ) × Fin 3)) : List (Site d × ℕ) :=
  (l.filter fun p => decide (p.2 = 0)).map Prod.fst

lemma fst_emitK (ξ : Marks d) (x : Site d) (γ : Bool) :
    (emitK x γ (keyOf (coords ξ (.inl x) : SiteVal).2)).map Prod.fst = emit ξ x γ := by
  change (emitK x γ (keyOf fun j => (sigma ξ x j, cat ξ 1 (x, j)))).map Prod.fst = _
  cases γ
  · cases h : sigma ξ x 0 <;> simp [emitK, emit, keyOf, h]
  · have ht : firstJump (fun j => (sigma ξ x j, cat ξ 1 (x, j)))
        = sInf {j : ℕ | sigma ξ x j = false} := rfl
    cases h : sigma ξ x (sInf {j : ℕ | sigma ξ x j = false} + 1) <;>
      simp [emitK, emit, keyOf, ht, h]

lemma fst_of_mem_emitK {x : Site d} {γ : Bool} {k : Key} {p : (Site d × ℕ) × Fin 3}
    (hp : p ∈ emitK x γ k) : p.1.1 = x := by
  unfold emitK at hp
  split_ifs at hp <;> simp at hp
  all_goals (rcases hp with rfl | rfl <;> rfl)

/-- The category of each jump made. -/
lemma of_mem_emitK (x : Site d) (γ : Bool) (w : ℕ → Bool × Fin 3) :
    ∀ p ∈ emitK x γ (keyOf w), p.2 = (w p.1.2).2 := by
  intro p hp
  have e : keyOf w = (firstJump w, w 0, w (firstJump w), w (firstJump w + 1)) := rfl
  rw [e] at hp
  generalize firstJump w = τ at hp
  unfold emitK at hp
  cases γ
  · cases h : (w 0).1 <;> simp [h] at hp
    subst hp
    rfl
  · cases h : (w (τ + 1)).1 <;> simp [h] at hp
    · rcases hp with rfl | rfl <;> rfl
    · subst hp
      rfl

lemma snd_emitK (ξ : Marks d) (x : Site d) (γ : Bool) :
    ∀ p ∈ emitK x γ (keyOf (coords ξ (.inl x) : SiteVal).2), p.2 = cat ξ 1 p.1 := by
  intro p hp
  have h1 := of_mem_emitK x γ (fun j => (sigma ξ x j, cat ξ 1 (x, j))) p hp
  have h2 := fst_of_mem_emitK hp
  rw [h1]
  change cat ξ 1 (x, p.1.2) = cat ξ 1 p.1
  rw [← h2]

lemma length_emitK (x : Site d) (γ : Bool) (k : Key) : (emitK x γ k).length ≤ 2 := by
  unfold emitK
  split_ifs <;> simp

lemma nodup_emitK (x : Site d) (γ : Bool) (k : Key) : ((emitK x γ k).map Prod.fst).Nodup := by
  unfold emitK
  split_ifs <;> simp

lemma length_locals_le (l : List ((Site d × ℕ) × Fin 3)) : (locals l).length ≤ l.length := by
  rw [locals, List.length_map]
  exact List.length_filter_le _ _

/-! ## The exploration, one coordinate at a time -/

/-- The state: whether the entrance has been read, the processed sites, the queue, the jumps whose
local step has been read, the site which the last of them reached and which is still to be read, and
all jumps made, with their categories. -/
structure MState (d : ℕ) where
  root : Bool
  done : List (Site d)
  queue : List (Site d × ℕ)
  used : Finset (Site d × ℕ)
  pend : Option (Site d)
  out : List ((Site d × ℕ) × Fin 3)

instance : Countable (MState d) :=
  Function.Injective.countable
    (f := fun s : MState d => (s.root, s.done, s.queue, s.used, s.pend, s.out))
    fun a b h => by
      cases a
      cases b
      simp only [Prod.mk.injEq] at h
      simp [h]

/-- The initial state. -/
def init : MState d := ⟨false, [], [], ∅, none, []⟩

/-- The effect of the coordinate of a site. -/
def siteK (s : MState d) (x : Site d) (b : Bool) (k : Key) : MState d :=
  if s.root then
    ⟨true, x :: s.done, s.queue ++ locals (emitK x b k), s.used, none, s.out ++ emitK x b k⟩
  else
    ⟨true, x :: s.done, locals (emitK x false k), s.used, none, emitK x false k⟩

/-- The effect of the local step of the first jump of the queue. -/
def jumpStep (s : MState d) (q : Site d × ℕ) (v : Site d) : MState d :=
  ⟨s.root, s.done, s.queue.tail, insert q s.used,
    if q.1 + v ∈ s.done then none else some (q.1 + v), s.out⟩

/-- The effect of one coordinate. -/
noncomputable def move (s : MState d) : (i : Idx d) → Val d i → MState d
  | .inl x, v => siteK s x (v : SiteVal).1 (keyOf (v : SiteVal).2)
  | .inr q, v => jumpStep s q v

/-- The coordinates which have been read. -/
def seen (s : MState d) : Finset (Idx d) := s.done.toFinset.image .inl ∪ s.used.image .inr

/-- The coordinate which a state asks for. -/
def ask (e : Site d) (K : ℕ) (s : MState d) : Option (Idx d) :=
  if s.root then
    match s.pend with
    | some x => some (.inl x)
    | none => if s.done.length < K then s.queue.head?.map .inr else none
  else some (.inl e)

/-- The coordinate which is read next: never one which has been read. -/
def next (e : Site d) (K : ℕ) (s : MState d) : Option (Idx d) :=
  (ask e K s).filter fun i => decide (i ∉ seen s)

/-- One read. -/
noncomputable def run (e : Site d) (K : ℕ) (ω : ∀ i, Val d i) (s : MState d) : MState d :=
  (next e K s).elim s fun i => move s i (ω i)

lemma mem_seen_inl (s : MState d) (x : Site d) : (.inl x : Idx d) ∈ seen s ↔ x ∈ s.done := by
  simp [seen]

lemma mem_seen_inr (s : MState d) (q : Site d × ℕ) : (.inr q : Idx d) ∈ seen s ↔ q ∈ s.used := by
  simp [seen]

lemma not_mem_of_next {e : Site d} {K : ℕ} {s : MState d} {i : Idx d} (h : next e K s = some i) :
    i ∉ seen s := by
  have := (Option.filter_eq_some_iff.1 h).2
  simpa using this

lemma seen_move (s : MState d) (i : Idx d) (v : Val d i) : insert i (seen s) ⊆ seen (move s i v) := by
  intro j hj
  rw [Finset.mem_insert] at hj
  cases i with
  | inl x =>
    have hd : (move s (.inl x) v).done = x :: s.done := by
      simp only [move, siteK]
      split_ifs <;> rfl
    have hu : (move s (.inl x) v).used = s.used := by
      simp only [move, siteK]
      split_ifs <;> rfl
    cases j with
    | inl y =>
      rw [mem_seen_inl, hd, List.mem_cons]
      rcases hj with hj | hj
      · exact .inl (Sum.inl_injective hj)
      · exact .inr ((mem_seen_inl _ _).1 hj)
    | inr q =>
      rw [mem_seen_inr, hu]
      rcases hj with hj | hj
      · exact absurd hj (by simp)
      · exact (mem_seen_inr _ _).1 hj
  | inr q =>
    cases j with
    | inl y =>
      rw [mem_seen_inl]
      rcases hj with hj | hj
      · exact absurd hj (by simp)
      · exact (mem_seen_inl s y).1 hj
    | inr p =>
      rw [mem_seen_inr]
      change p ∈ insert q s.used
      rw [Finset.mem_insert]
      rcases hj with hj | hj
      · exact .inl (Sum.inr_injective hj)
      · exact .inr ((mem_seen_inr _ _).1 hj)

lemma measurable_move (s : MState d) (i : Idx d) (t : MState d) :
    MeasurableSet {v : Val d i | move s i v = t} := by
  cases i with
  | inl x =>
    change MeasurableSet ((fun v : SiteVal => (v.1, keyOf v.2)) ⁻¹'
      {p : Bool × Key | siteK s x p.1 p.2 = t})
    exact (measurable_fst.prodMk (measurable_keyOf.comp measurable_snd))
      (Set.to_countable _).measurableSet
  | inr q =>
    change MeasurableSet {v : Site d | jumpStep s q v = t}
    exact (Set.to_countable _).measurableSet

/-- The final state is a measurable function of the coordinates. -/
lemma measurableSet_iterate (e : Site d) (K : ℕ) (s₀ : MState d) (T : ℕ) (t : MState d) :
    MeasurableSet {ω : ∀ i, Val d i | (run e K ω)^[T] s₀ = t} := by
  induction T generalizing t with
  | zero => exact .const (s₀ = t)
  | succ T ih =>
    have h : {ω : ∀ i, Val d i | (run e K ω)^[T + 1] s₀ = t}
        = ⋃ s, {ω | (run e K ω)^[T] s₀ = s} ∩ {ω | run e K ω s = t} := by
      ext ω
      simp [Function.iterate_succ_apply']
    rw [h]
    refine .iUnion fun s => (ih s).inter ?_
    unfold run
    cases next e K s with
    | none => exact .const (s = t)
    | some i => exact (measurable_pi_apply i) (measurable_move s i t)

/-- What the potential bounds: a level set of its final value has small probability. -/
theorem marks_le (hP : PotentialPiece) (h : Probs d lam sc) (e : Site d) (K T : ℕ)
    (Φ : MState d → ℝ≥0∞)
    (hΦ : ∀ s i, next e K s = some i →
      ∫⁻ v, Φ (move s i v) ∂coordLaw d lam sc i ≤ Φ s)
    (c : ℝ≥0∞) (A : Set (Marks d)) (hA : ∀ ξ ∈ A, c ≤ Φ ((run e K (coords ξ))^[T] init)) :
    c * marksLaw d lam sc A ≤ Φ init := by
  have := coord_prob h
  have key : ∫⁻ ω, Φ ((run e K ω)^[T] init) ∂Measure.infinitePi (coordLaw d lam sc) ≤ Φ init :=
    hP (Idx d) (MState d) (Val d) (coordLaw d lam sc) (next e K) move seen Φ
      (fun s i hi => ⟨not_mem_of_next hi, seen_move s i, measurable_move s i, hΦ s i hi⟩) init T
  have hm : Measurable fun ω : ∀ i, Val d i => Φ ((run e K ω)^[T] init) := by
    let : MeasurableSpace (MState d) := ⊤
    have : Measurable fun ω : ∀ i, Val d i => (run e K ω)^[T] init :=
      measurable_to_countable' fun t => measurableSet_iterate e K init T t
    exact (measurable_from_top (f := Φ)).comp this
  have hle : marksLaw d lam sc A
      ≤ Measure.infinitePi (coordLaw d lam sc) {ω | c ≤ Φ ((run e K ω)^[T] init)} := by
    rw [← map_coords h]
    exact (measure_mono (show A ⊆ coords ⁻¹' {ω | c ≤ Φ ((run e K ω)^[T] init)} from
      fun ξ hξ => hA ξ hξ)).trans
      (Measure.le_map_apply measurable_coords.aemeasurable _)
  exact (mul_le_mul_right hle c).trans ((mul_meas_ge_le_lintegral₀ hm.aemeasurable c).trans key)

/-! ## The exploration `run1` -/

/-- The state agrees with the state of `run1`. -/
structure Rel (ξ : Marks d) (m : MState d) (s : State1 d) : Prop where
  root : m.root = true
  pend : m.pend = none
  done : s.done = m.done
  queue : s.queue = m.queue
  out : s.out = m.out.map Prod.fst
  cats : ∀ p ∈ m.out, p.2 = cat ξ 1 p.1

/-- What holds along the exploration. -/
structure Inv (K : ℕ) (m : MState d) : Prop where
  nodup : m.queue.Nodup
  queued : ∀ q ∈ m.queue, q ∉ m.used ∧ q.1 ∈ m.done
  used : ∀ q ∈ m.used, q.1 ∈ m.done
  le : m.done.length ≤ K
  reached : m.done.length ≤ m.used.card + 1
  popped : m.used.card + m.queue.length ≤ m.out.length
  made : m.out.length ≤ 2 * m.done.length

lemma filter_emit (ξ : Marks d) (x : Site d) (γ : Bool) :
    (emit ξ x γ).filter (fun p => decide (cat ξ 1 p = 0))
      = locals (emitK x γ (keyOf (coords ξ (.inl x) : SiteVal).2)) := by
  rw [← fst_emitK, locals, List.filter_map]
  congr 1
  refine List.filter_congr fun p hp => ?_
  simp [snd_emitK ξ x γ p hp]

/-- One step of `run1` is one or two reads. -/
lemma sim_step (sc : Scale) (ξ : Marks d) (e : Site d) {m : MState d} {s : State1 d}
    (hr : Rel ξ m s) (hi : Inv sc.K m) (hlt : s.done.length < sc.K) (hq : s.queue ≠ []) :
    ∃ n ≤ 2, Rel ξ ((run e sc.K (coords ξ))^[n] m) (step1 sc ξ s) ∧
      Inv sc.K ((run e sc.K (coords ξ))^[n] m) ∧
      ((run e sc.K (coords ξ))^[n] m).used.card = m.used.card + 1 := by
  obtain ⟨q, rest, hsq⟩ := List.exists_cons_of_ne_nil hq
  have hmq : m.queue = q :: rest := by rw [← hr.queue, hsq]
  have hlt' : m.done.length < sc.K := by rwa [← hr.done]
  have hqu := hi.queued q (by simp [hmq])
  have hnd : q ∉ rest ∧ rest.Nodup := List.nodup_cons.1 (hmq ▸ hi.nodup)
  have hask : ask e sc.K m = some (.inr q) := by
    simp [ask, hr.root, hr.pend, hlt', hmq]
  have hnext : next e sc.K m = some (.inr q) := by
    rw [next, hask, Option.filter_eq_some_iff]
    exact ⟨rfl, by simpa [mem_seen_inr] using hqu.1⟩
  have h1 : run e sc.K (coords ξ) m = jumpStep m q (vv ξ 1 q) := by
    rw [run, hnext]
    rfl
  have hcard : (insert q m.used).card = m.used.card + 1 := Finset.card_insert_of_notMem hqu.1
  have hrest : ∀ p ∈ rest, p ∉ insert q m.used ∧ p.1 ∈ m.done := by
    intro p hp
    have h := hi.queued p (by simp [hmq, hp])
    refine ⟨?_, h.2⟩
    rw [Finset.mem_insert, not_or]
    exact ⟨fun hpq => hnd.1 (hpq ▸ hp), h.1⟩
  have hused : ∀ p ∈ insert q m.used, p.1 ∈ m.done := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hqu.2
    · exact hi.used p hp
  have hpop : m.used.card + 1 + rest.length ≤ m.out.length := by
    have := hi.popped
    rw [hmq, List.length_cons] at this
    omega
  by_cases hy : q.1 + vv ξ 1 q ∈ m.done
  · have hstep : step1 sc ξ s = ⟨s.done, rest, s.out⟩ := by
      rw [step1, ite_eq_left hlt, hsq]
      simp only [hr.done, hy, ↓reduceIte]
    have hm1 : run e sc.K (coords ξ) m
        = ⟨m.root, m.done, rest, insert q m.used, none, m.out⟩ := by
      rw [h1, jumpStep, ite_eq_left hy, hmq]
      rfl
    refine ⟨1, by omega, ?_⟩
    rw [Function.iterate_one, hm1, hstep]
    refine ⟨⟨hr.root, rfl, hr.done, rfl, hr.out, hr.cats⟩,
      ⟨hnd.2, hrest, hused, hi.le, ?_, ?_, hi.made⟩, hcard⟩
    · have := hi.reached
      simp only [hcard]
      omega
    · simpa only [hcard] using hpop
  · set y : Site d := q.1 + vv ξ 1 q with hydef
    set new := emitK y (ξ.1 y) (keyOf (coords ξ (.inl y) : SiteVal).2) with hnew
    have hfst : new.map Prod.fst = emit ξ y (ξ.1 y) := fst_emitK ξ y (ξ.1 y)
    have hfil : (emit ξ y (ξ.1 y)).filter (fun p => decide (cat ξ 1 p = 0)) = locals new :=
      filter_emit ξ y (ξ.1 y)
    have hstep : step1 sc ξ s
        = ⟨y :: s.done, rest ++ locals new, s.out ++ new.map Prod.fst⟩ := by
      rw [step1, ite_eq_left hlt, hsq]
      simp only [← hydef, hr.done, hy, ↓reduceIte, hfil, hfst]
    have hm1 : run e sc.K (coords ξ) m
        = ⟨m.root, m.done, rest, insert q m.used, some y, m.out⟩ := by
      rw [h1, jumpStep, ← hydef, ite_eq_right hy, hmq]
      rfl
    have hm2 : run e sc.K (coords ξ) ⟨m.root, m.done, rest, insert q m.used, some y, m.out⟩
        = ⟨true, y :: m.done, rest ++ locals new, insert q m.used, none, m.out ++ new⟩ := by
      have hn : next e sc.K ⟨m.root, m.done, rest, insert q m.used, some y, m.out⟩
          = some (.inl y) := by
        rw [next, Option.filter_eq_some_iff]
        refine ⟨by simp [ask, hr.root], ?_⟩
        simpa [mem_seen_inl] using hy
      rw [run, hn]
      change siteK _ y (ξ.1 y) (keyOf (coords ξ (.inl y) : SiteVal).2) = _
      rw [siteK, ite_eq_left hr.root]
    refine ⟨2, le_rfl, ?_⟩
    rw [show (run e sc.K (coords ξ))^[2] m
      = run e sc.K (coords ξ) (run e sc.K (coords ξ) m) from rfl, hm1, hm2, hstep]
    have hloc : ∀ p ∈ locals new, p.1 = y := by
      intro p hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact fst_of_mem_emitK (List.mem_filter.1 hp').1
    refine ⟨⟨rfl, rfl, by simp [hr.done], rfl, by simp [hr.out], ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      hcard⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hr.cats p hp
      · exact snd_emitK ξ y (ξ.1 y) p hp
    · refine List.nodup_append.2 ⟨hnd.2, ?_, ?_⟩
      · exact (nodup_emitK y (ξ.1 y) _).sublist (List.filter_sublist.map Prod.fst)
      · rintro a ha b hb rfl
        exact hy (hloc a hb ▸ (hrest a ha).2)
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact ⟨(hrest p hp).1, List.mem_cons_of_mem _ (hrest p hp).2⟩
      · have hpy := hloc p hp
        refine ⟨fun hc => hy (hpy ▸ hused p hc), ?_⟩
        rw [hpy]
        exact List.mem_cons_self
    · exact fun p hp => List.mem_cons_of_mem _ (hused p hp)
    · simp only [List.length_cons]
      omega
    · have := hi.reached
      simp only [List.length_cons, hcard]
      omega
    · have := length_locals_le new
      simp only [hcard, List.length_append]
      omega
    · have h2 : new.length ≤ 2 := length_emitK _ _ _
      have := hi.made
      simp only [List.length_cons, List.length_append]
      omega

/-- A state which `run1` does not change reads nothing. -/
lemma run_stopped (e : Site d) (K : ℕ) (ω : ∀ i, Val d i) {m : MState d} (hr : m.root = true)
    (hp : m.pend = none) (h : K ≤ m.done.length ∨ m.queue = []) : run e K ω m = m := by
  have : ask e K m = none := by
    rcases h with h | h
    · simp [ask, hr, hp, Nat.not_lt.2 h]
    · simp [ask, hr, hp, h]
  simp [run, next, this]

/-- The exploration `run1` is the final state of the reads. -/
theorem sim (sc : Scale) (hK : 1 ≤ sc.K) (ξ : Marks d) (e : Site d) :
    ∃ m : MState d, (run e sc.K (coords ξ))^[4 * sc.K + 3] init = m ∧
      Rel ξ m (run1 sc ξ e) ∧ Inv sc.K m ∧ (sc.K ≤ m.done.length ∨ m.queue = []) := by
  set M := run e sc.K (coords ξ) with hM
  set new := emitK e false (keyOf (coords ξ (.inl e) : SiteVal).2) with hnew
  set m₁ : MState d := ⟨true, [e], locals new, ∅, none, new⟩ with hm₁
  set s₁ : State1 d := ⟨[e], (emit ξ e false).filter (fun p => decide (cat ξ 1 p = 0)),
    emit ξ e false⟩ with hs₁
  have h0 : M init = m₁ := by
    have hn : next e sc.K (init : MState d) = some (.inl e) := by
      rw [next, Option.filter_eq_some_iff]
      exact ⟨by simp [ask, init], by simp [seen, init]⟩
    rw [hM, run, hn]
    rfl
  have hR1 : Rel ξ m₁ s₁ :=
    ⟨rfl, rfl, rfl, filter_emit ξ e false, (fst_emitK ξ e false).symm, snd_emitK ξ e false⟩
  have hI1 : Inv sc.K m₁ := by
    refine ⟨(nodup_emitK e false _).sublist (List.filter_sublist.map Prod.fst), ?_, by simp [hm₁],
      by simpa [hm₁] using hK, by simp [hm₁], by simpa [hm₁] using length_locals_le new,
      by simpa [hm₁] using (length_emitK e false _ : new.length ≤ 2)⟩
    intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    exact ⟨by simp [hm₁], by simp [hm₁, fst_of_mem_emitK (List.mem_filter.1 hp').1]⟩
  have main : ∀ j, ∃ n ≤ 2 * j, Rel ξ (M^[n] m₁) ((step1 sc ξ)^[j] s₁) ∧ Inv sc.K (M^[n] m₁) ∧
      ((sc.K ≤ (M^[n] m₁).done.length ∨ (M^[n] m₁).queue = []) ∨ j ≤ (M^[n] m₁).used.card) := by
    intro j
    induction j with
    | zero => exact ⟨0, le_rfl, hR1, hI1, .inr (Nat.zero_le _)⟩
    | succ j ih =>
      obtain ⟨n, hn, hr, hi, hc⟩ := ih
      rw [Function.iterate_succ_apply']
      by_cases hstop : sc.K ≤ (M^[n] m₁).done.length ∨ (M^[n] m₁).queue = []
      · have hfix : step1 sc ξ ((step1 sc ξ)^[j] s₁) = (step1 sc ξ)^[j] s₁ := by
          rcases hstop with h | h
          · rw [step1, ite_eq_right (by rw [hr.done]; omega)]
          · rw [step1, hr.queue, h]
            split_ifs <;> rfl
        exact ⟨n, by omega, by rw [hfix]; exact hr, hi, .inl hstop⟩
      · have hj : j ≤ (M^[n] m₁).used.card := hc.resolve_left hstop
        rw [not_or, not_le] at hstop
        obtain ⟨k, hk, hr', hi', hc'⟩ := sim_step sc ξ e hr hi (by rw [hr.done]; exact hstop.1)
          (by rw [hr.queue]; exact hstop.2)
        rw [← hM] at hr' hi' hc'
        rw [← Function.iterate_add_apply] at hr' hi' hc'
        exact ⟨k + n, by omega, hr', hi', .inr (by omega)⟩
  obtain ⟨n, hn, hr, hi, hc⟩ := main (2 * sc.K + 1)
  have hstop : sc.K ≤ (M^[n] m₁).done.length ∨ (M^[n] m₁).queue = [] := by
    refine hc.resolve_right fun h => ?_
    have := hi.popped
    have := hi.made
    have := hi.le
    omega
  have hfix : M (M^[n] m₁) = M^[n] m₁ := by
    rw [hM]
    exact run_stopped e sc.K _ (hM ▸ hr.root) (hM ▸ hr.pend) (hM ▸ hstop)
  refine ⟨M^[n] m₁, ?_, hr, hi, hstop⟩
  rw [show 4 * sc.K + 3 = (4 * sc.K + 2 - n) + n + 1 by omega, Function.iterate_succ_apply, h0,
    Function.iterate_add_apply, Function.iterate_fixed hfix]

/-! ## The categories of the jumps made at a site -/

/-- The category of the instruction after the first jump, if it is a jump. -/
def tailCats (a : Bool × Fin 3) : List (Fin 3) := if a.1 then [] else [a.2]

/-- The categories of the jumps made at a site. -/
def catsOf (γ : Bool) (k : Key) : List (Fin 3) :=
  if γ then k.2.2.1.2 :: tailCats k.2.2.2 else tailCats k.2.1

lemma map_snd_emitK (x : Site d) (γ : Bool) (k : Key) :
    (emitK x γ k).map Prod.snd = catsOf γ k := by
  unfold emitK catsOf tailCats
  split_ifs <;> simp

lemma measurable_afterFirst : Measurable fun w : ℕ → Bool × Fin 3 =>
    ((w (firstJump w)).2, w (firstJump w + 1)) := by
  have h2 := measurable_snd.comp (measurable_snd.comp measurable_keyOf)
  exact (measurable_snd.comp (measurable_fst.comp h2)).prodMk (measurable_snd.comp h2)

/-- The first jump instruction has a fresh category, and the instruction after it is fresh. -/
lemma map_afterFirst {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (C : Measure (Fin 3))
    [IsProbabilityMeasure C] :
    (Measure.infinitePi fun _ : ℕ => (coin s).prod C).map
        (fun w => ((w (firstJump w)).2, w (firstJump w + 1)))
      = C.prod ((coin s).prod C) := by
  have := coin_prob hs0 hs1.le
  set ν := (coin s).prod C with hν
  set P := Measure.infinitePi fun _ : ℕ => ν with hP
  have hf := measurable_afterFirst
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ((coin s).prod C))
  have : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => ν))
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hf.aemeasurable).2 inferInstance
  have hct : coin s {true} = ENNReal.ofReal s := by simp [coin]
  have hcf : coin s {false} = ENNReal.ofReal (1 - s) := by simp [coin]
  have hT : ν {a | a.1 = true} = ENNReal.ofReal s := by
    have : {a : Bool × Fin 3 | a.1 = true} = {true} ×ˢ Set.univ := by
      ext a
      simp
    rw [this, hν, Measure.prod_prod, measure_univ, mul_one, hct]
  have key : ∀ (c : Fin 3) (b : Bool × Fin 3), C.prod ν {(c, b)}
      ≤ P.map (fun w => ((w (firstJump w)).2, w (firstJump w + 1))) {(c, b)} := by
    intro c b
    rw [Measure.map_apply hf (MeasurableSet.singleton _)]
    let t : ℕ → ℕ → Set (Bool × Fin 3) := fun n i =>
      if i < n then {a | a.1 = true} else if i = n then {(false, c)} else {b}
    let A : ℕ → Set (ℕ → Bool × Fin 3) := fun n => Set.pi (Finset.range (n + 2)) (t n)
    have hmem : ∀ n w, w ∈ A n →
        (∀ i < n, (w i).1 = true) ∧ w n = (false, c) ∧ w (n + 1) = b := by
      intro n w hw
      refine ⟨fun i hi => ?_, ?_, ?_⟩
      · have := hw i (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
        simpa [t, hi] using this
      · have := hw n (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
        simpa [t] using this
      · have := hw (n + 1) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
        simpa [t] using this
    have hfirst : ∀ n w, w ∈ A n → firstJump w = n := by
      intro n w hw
      obtain ⟨h1, h2, _⟩ := hmem n w hw
      have hn : n ∈ {j : ℕ | (w j).1 = false} := by simp [h2]
      refine le_antisymm (Nat.sInf_le hn) (le_of_not_gt fun hlt => ?_)
      have hm : (w (firstJump w)).1 = false := Nat.sInf_mem ⟨n, hn⟩
      rw [h1 _ hlt] at hm
      exact absurd hm (by simp)
    have hsub : (⋃ n, A n) ⊆ (fun w => ((w (firstJump w)).2, w (firstJump w + 1))) ⁻¹' {(c, b)} := by
      refine Set.iUnion_subset fun n w hw => ?_
      obtain ⟨_, h2, h3⟩ := hmem n w hw
      simp [hfirst n w hw, h2, h3]
    have hdis : Pairwise (Function.onFun Disjoint A) := by
      intro n m hnm
      refine Set.disjoint_left.2 fun w hn hm => hnm ?_
      rw [← hfirst n w hn, ← hfirst m w hm]
    have htm : ∀ n i, MeasurableSet (t n i) := fun n i => (Set.to_countable _).measurableSet
    have hA : ∀ n, P (A n)
        = ENNReal.ofReal s ^ n * (ν {(false, c)} * ν {b}) := by
      intro n
      rw [hP, Measure.infinitePi_pi _ (fun i _ => htm n i), Finset.prod_range_succ,
        Finset.prod_range_succ, mul_assoc]
      congr 1
      · rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal s), Finset.prod_const,
          Finset.card_range]
        intro i hi
        simp only [t, Finset.mem_range.1 hi, ↓reduceIte, hT]
      · simp [t]
    refine le_trans ?_ (measure_mono hsub)
    rw [measure_iUnion hdis fun n => .pi (Finset.countable_toSet _) fun i _ => htm n i]
    simp only [hA]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    have hfc : ν {(false, c)} = ENNReal.ofReal (1 - s) * C {c} := by
      rw [← Set.singleton_prod_singleton, hν, Measure.prod_prod, hcf]
    have h1s : (1 : ℝ≥0∞) - ENNReal.ofReal s = ENNReal.ofReal (1 - s) := by
      rw [ENNReal.ofReal_sub _ hs0, ENNReal.ofReal_one]
    have h0 : ENNReal.ofReal (1 - s) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero]
      linarith
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hfc, h1s, ← mul_assoc, ← mul_assoc,
      ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
  have hle : C.prod ν ≤ P.map (fun w => ((w (firstJump w)).2, w (firstJump w + 1))) := by
    refine Measure.le_iff.2 fun S _ => ?_
    have hS : (S.toFinite.toFinset : Set (Fin 3 × Bool × Fin 3)) = S := S.toFinite.coe_toFinset
    rw [← hS, ← sum_measure_singleton, ← sum_measure_singleton]
    exact Finset.sum_le_sum fun x _ => key x.1 x.2
  exact (Measure.eq_of_le_of_isProbabilityMeasure hle).symm

/-- The mean over the instructions of a site of a function of the categories of its jumps. -/
lemma lintegral_cats {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (C : Measure (Fin 3))
    [IsProbabilityMeasure C] (γ : Bool) (g : List (Fin 3) → ℝ) (hg : ∀ l, 0 ≤ g l) :
    ∫⁻ w, ENNReal.ofReal (g (catsOf γ (keyOf w)))
        ∂Measure.infinitePi (fun _ : ℕ => (coin s).prod C)
      = ENNReal.ofReal (if γ then
          ∑ c, C.real {c} * (s * g [c] + (1 - s) * ∑ c', C.real {c'} * g [c, c'])
        else s * g [] + (1 - s) * ∑ c, C.real {c} * g [c]) := by
  have := coin_prob hs0 hs1.le
  have hct : (coin s).real {true} = s := by
    simp [coin, measureReal_def, ENNReal.toReal_ofReal hs0]
  have hcf : (coin s).real {false} = 1 - s := by
    simp [coin, measureReal_def, ENNReal.toReal_ofReal (sub_nonneg.2 hs1.le)]
  have hν : ∀ a : Bool × Fin 3,
      ((coin s).prod C).real {a} = (coin s).real {a.1} * C.real {a.2} := fun a => by
    rw [← measureReal_prod_prod, Set.singleton_prod_singleton]
  have hsum : ∀ h : Bool × Fin 3 → ℝ, ∫ a, h a ∂(coin s).prod C
      = s * ∑ c, C.real {c} * h (true, c) + (1 - s) * ∑ c, C.real {c} * h (false, c) := by
    intro h
    rw [integral_fintype .of_finite, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hν, hct, hcf, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have htail : ∀ h : List (Fin 3) → ℝ, ∫ a, h (tailCats a) ∂(coin s).prod C
      = s * h [] + (1 - s) * ∑ c, C.real {c} * h [c] := by
    intro h
    rw [hsum]
    simp only [tailCats, ↓reduceIte, Bool.false_eq_true, ← Finset.sum_mul,
      sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]
  have hfin : ∀ {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
      (μ : Measure β) [IsFiniteMeasure μ] (h : β → ℝ), (∀ b, 0 ≤ h b) →
      ∫⁻ b, ENNReal.ofReal (h b) ∂μ = ENNReal.ofReal (∫ b, h b ∂μ) := by
    intro β _ _ _ μ _ h h0
    rw [ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ h0)]
  cases γ
  · have h0 : (Measure.infinitePi fun _ : ℕ => (coin s).prod C).map (Function.eval 0)
        = (coin s).prod C := Measure.infinitePi_map_eval _ 0
    have e : (fun w => ENNReal.ofReal (g (catsOf false (keyOf w))))
        = (fun a => ENNReal.ofReal (g (tailCats a))) ∘ Function.eval 0 := rfl
    rw [e]
    change ∫⁻ w : ℕ → Bool × Fin 3, ENNReal.ofReal (g (tailCats (w 0)))
        ∂Measure.infinitePi (fun _ : ℕ => (coin s).prod C) = _
    rw [← lintegral_map (f := fun a => ENNReal.ofReal (g (tailCats a))) (measurable_of_finite _)
        (measurable_pi_apply 0), h0, hfin _ (fun a => g (tailCats a)) fun a => hg _, htail]
    rfl
  · have hf := measurable_afterFirst
    have e : ∀ w, catsOf true (keyOf w)
        = (w (firstJump w)).2 :: tailCats (w (firstJump w + 1)) := fun w => rfl
    simp only [e]
    rw [← lintegral_map (f := fun p : Fin 3 × (Bool × Fin 3) =>
          ENNReal.ofReal (g (p.1 :: tailCats p.2))) (measurable_of_finite _) hf,
      map_afterFirst hs0 hs1 C,
      hfin _ (fun p : Fin 3 × (Bool × Fin 3) => g (p.1 :: tailCats p.2)) fun p => hg _,
      integral_prod _ .of_finite, integral_fintype .of_finite]
    simp only [smul_eq_mul, ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by rw [htail fun l => g (c :: l)]

/-- The mean over the coordinate of a site. -/
lemma lintegral_site {lam : ℝ} {sc : Scale} (hr0 : 0 ≤ rOf lam) (hr1 : rOf lam ≤ 1)
    (hs0 : 0 ≤ sOf lam) (hs1 : sOf lam < 1) [IsProbabilityMeasure (catLaw d sc 1)]
    (F : Bool → Key → ℝ≥0∞) :
    ∫⁻ v, F v.1 (keyOf v.2) ∂siteLaw d lam sc
      = ENNReal.ofReal (rOf lam) * ∫⁻ w, F true (keyOf w)
            ∂Measure.infinitePi (fun _ : ℕ => (coin (sOf lam)).prod (catLaw d sc 1))
        + ENNReal.ofReal (1 - rOf lam) * ∫⁻ w, F false (keyOf w)
            ∂Measure.infinitePi (fun _ : ℕ => (coin (sOf lam)).prod (catLaw d sc 1)) := by
  have := coin_prob hr0 hr1
  have := coin_prob hs0 hs1.le
  have hm : Measurable fun v : SiteVal => F v.1 (keyOf v.2) :=
    (measurable_of_countable fun p : Bool × Key => F p.1 p.2).comp
      (measurable_fst.prodMk (measurable_keyOf.comp measurable_snd))
  rw [siteLaw, lintegral_prod _ hm.aemeasurable, coin, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  rfl

/-- The mean over the coordinate of the entrance, whose bit is not used. -/
lemma lintegral_entrance {lam : ℝ} {sc : Scale} (hr0 : 0 ≤ rOf lam) (hr1 : rOf lam ≤ 1)
    (hs0 : 0 ≤ sOf lam) (hs1 : sOf lam < 1) [IsProbabilityMeasure (catLaw d sc 1)]
    (F : Key → ℝ≥0∞) :
    ∫⁻ v, F (keyOf v.2) ∂siteLaw d lam sc
      = ∫⁻ w, F (keyOf w)
          ∂Measure.infinitePi (fun _ : ℕ => (coin (sOf lam)).prod (catLaw d sc 1)) := by
  rw [lintegral_site hr0 hr1 hs0 hs1 fun _ => F, ← add_mul,
    ← ENNReal.ofReal_add hr0 (sub_nonneg.2 hr1), add_sub_cancel, ENNReal.ofReal_one, one_mul]

/-- The level-one numbers: `p_1`, `ω_1` and the law of the category. -/
lemma cat_real {sc : Scale} (hw : 0 ≤ omegaN d sc 1) (h1 : pN d sc 1 + omegaN d sc 1 ≤ 1) :
    (catLaw d sc 1).real {0} = pN d sc 1 ∧ (catLaw d sc 1).real {1} = omegaN d sc 1 ∧
      (catLaw d sc 1).real {2} = 1 - pN d sc 1 - omegaN d sc 1 := by
  have hp : 0 ≤ pN d sc 1 := measureReal_nonneg
  have h2 : 0 ≤ 1 - pN d sc 1 - omegaN d sc 1 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [catLaw, measureReal_def, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hw,
      ENNReal.toReal_ofReal h2]

/-- `K ≥ 2`, `ε > 0` and `K ε ≤ g / 16`. -/
lemma bigK_facts {lam c₀ C₀ α : ℝ} (h : Setting d lam c₀ C₀ α) :
    2 ≤ bigK d lam c₀ α ∧ 0 < eps d α ∧ (bigK d lam c₀ α : ℝ) * eps d α ≤ gOf lam / 16 := by
  obtain ⟨_, _, hW, hSm⟩ := h
  have hα := hSm.1
  have heps : 0 < eps d α :=
    lt_of_lt_of_le (mul_pos hW.1 hα.1) (hW.2.2.2 α hα).2.2.1
  have h2 : (2 : ℝ) ≤ etaOf lam c₀ / eps d α := le_trans (le_max_left _ _) hSm.2.2.1
  have h0 : (0 : ℝ) ≤ etaOf lam c₀ / eps d α := by linarith
  refine ⟨Nat.le_floor (by exact_mod_cast h2), heps, ?_⟩
  have : (bigK d lam c₀ α : ℝ) ≤ etaOf lam c₀ / eps d α := Nat.floor_le h0
  calc (bigK d lam c₀ α : ℝ) * eps d α ≤ etaOf lam c₀ := (le_div_iff₀ heps).1 this
    _ ≤ gOf lam / 16 := min_le_left _ _

end LevelOne
end Short
end ArwLongrange
