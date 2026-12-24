/-
Tools for the queue of boxes one level up (Lemma 13).

The marks are rebuilt from independent copies, one for each box of level `n` and one for each jump,
and the exploration of the boxes is written as a run which reads one copy at a time.
-/
import LongRange.MarkLaws
import LongRange.BoxTools

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace Boxes

open MarkLaws
open BoxTools hiding fib_step

/-! ## Product measures -/

section Copies
variable {ι κ : Type*}

/-- Choosing for every coordinate one of several independent copies gives the same law. -/
theorem pick_preserving {Y : Type*} [MeasurableSpace Y] (P : κ → Measure Y)
    [∀ k, IsProbabilityMeasure (P k)] (c : κ → ι) :
    MeasurePreserving (fun ω : ι → κ → Y => fun k => ω (c k) k)
      (Measure.infinitePi fun _ => Measure.infinitePi P) (Measure.infinitePi P) := by
  refine ⟨by fun_prop, ?_⟩
  rw [← Measure.infinitePi_map_curry (fun (_ : ι) (k : κ) => P k),
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun p : ι × κ => P p.2)
    (f := fun k => (c k, k)) fun a b h => (Prod.mk.inj h).2

/-- Coordinate by coordinate. -/
theorem pi_preserving {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (P : κ → Measure Y)
    [∀ k, IsProbabilityMeasure (P k)] (Q : κ → Measure Z) (F : κ → (ι → Y) → Z)
    (hF : ∀ k, MeasurePreserving (F k) (Measure.infinitePi fun _ : ι => P k) (Q k)) :
    MeasurePreserving (fun ω : ι → κ → Y => fun k => F k fun i => ω i k)
      (Measure.infinitePi fun _ => Measure.infinitePi P) (Measure.infinitePi Q) := by
  have hswap : MeasurePreserving (fun ω : ι → κ → Y => fun k i => ω i k)
      (Measure.infinitePi fun _ : ι => Measure.infinitePi P)
      (Measure.infinitePi fun k => Measure.infinitePi fun _ : ι => P k) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← Measure.infinitePi_map_curry (fun (_ : ι) (k : κ) => P k),
      Measure.map_map (by fun_prop) (by fun_prop)]
    have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun p : ι × κ => P p.2)
      (f := fun p : κ × ι => (p.2, p.1)) fun a b h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext h2 h1
    rw [← Measure.infinitePi_map_curry (fun (k : κ) (_ : ι) => P k), ← h,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hmap : MeasurePreserving (fun η : κ → ι → Y => fun k => F k (η k))
      (Measure.infinitePi fun k => Measure.infinitePi fun _ : ι => P k)
      (Measure.infinitePi Q) := by
    have hm : ∀ k, Measurable (F k) := fun k => (hF k).measurable
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi _ hm]
    congr 1
    funext k
    exact (hF k).map_eq
  exact hmap.comp hswap

/-- A product measure of pairs splits into two product measures. -/
theorem unzip_preserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow α β ι)
      (Measure.infinitePi fun _ : ι => μ.prod ν)
      ((Measure.infinitePi fun _ => μ).prod (Measure.infinitePi fun _ => ν)) :=
  ⟨MeasurableEquiv.measurable _, infinitePi_unzip (fun _ => μ) fun _ => ν⟩

/-- The two parts of a pair may choose their copies separately. -/
theorem prod_preserving {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ρ : Measure γ} {σ : Measure δ}
    [SFinite ρ] [SFinite σ] {F : (ι → α) → γ} {G : (ι → β) → δ}
    (hF : MeasurePreserving F (Measure.infinitePi fun _ => μ) ρ)
    (hG : MeasurePreserving G (Measure.infinitePi fun _ => ν) σ) :
    MeasurePreserving (fun ω : ι → α × β => (F fun i => (ω i).1, G fun i => (ω i).2))
      (Measure.infinitePi fun _ => μ.prod ν) (ρ.prod σ) :=
  (hF.prod hG).comp (unzip_preserving μ ν)

end Copies

/-! ## The laws -/

variable {d : ℕ}

section Marks
variable {lam : ℝ} {sc : Scale}

/-- The marks of one level of one instruction have the level law. -/
theorem level_preserving (h : Probs d lam sc) (m : ℕ) (q : Site d × ℕ) :
    MeasurePreserving (fun x : Marks d => (x.2 q.1 q.2).2.1 m) (marksLaw d lam sc)
      (levelLaw d sc (m + 1) q.1) := by
  have := h.coinR
  have := h.coinS
  have := h.jump
  have := fun i => h.level i q.1
  have := h.dP
  have h1 : MeasurePreserving (fun x : Marks d => x.2) (marksLaw d lam sc)
      (Measure.infinitePi fun x : Site d => Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x) :=
    measurePreserving_snd
  have h2 := measurePreserving_eval_infinitePi
    (fun x : Site d => Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x) q.1
  have h3 := measurePreserving_eval_infinitePi (fun _ : ℕ => jumpLaw d lam sc q.1) q.2
  have h4 : MeasurePreserving (fun r : JumpMark d => r.2) (jumpLaw d lam sc q.1)
      ((Measure.infinitePi fun i : ℕ => levelLaw d sc (i + 1) q.1).prod
        (Measure.infinitePi fun N : ℕ => dLaw d sc N)) :=
    measurePreserving_snd
  have h5 : MeasurePreserving (Prod.fst : (ℕ → LevelMark d) × (ℕ → Site d) → _)
      ((Measure.infinitePi fun i : ℕ => levelLaw d sc (i + 1) q.1).prod
        (Measure.infinitePi fun N : ℕ => dLaw d sc N))
      (Measure.infinitePi fun i : ℕ => levelLaw d sc (i + 1) q.1) :=
    measurePreserving_fst
  have h6 := measurePreserving_eval_infinitePi (fun i : ℕ => levelLaw d sc (i + 1) q.1) m
  exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))

end Marks

/-! ## The copies -/

/-- One copy for each box of level `n` and one for each jump. -/
abbrev Coord (d : ℕ) := Site d ⊕ (Site d × ℕ)

variable (sc : Scale) (n : ℕ)

/-- The marks: bits, sleeps and the levels up to `n` from the copy of the box, the rest from the copy
of the jump. -/
noncomputable def mix (ω : Coord d → Marks d) : Marks d :=
  (fun x => (ω (.inl (boxAt d sc n x))).1 x,
   fun x j => (((ω (.inl (boxAt d sc n x))).2 x j).1,
     fun i => ((ω (if i < n then .inl (boxAt d sc n x) else .inr (x, j))).2 x j).2.1 i,
     ((ω (.inr (x, j))).2 x j).2.2))

theorem mix_preserving {lam : ℝ} (h : Probs d lam sc) :
    MeasurePreserving (mix (d := d) sc n)
      (Measure.infinitePi fun _ : Coord d => marksLaw d lam sc) (marksLaw d lam sc) := by
  have := h.coinR
  have := h.coinS
  have := h.jump
  have := h.level
  have := h.dP
  have hH : ∀ (x : Site d) (j : ℕ), MeasurePreserving
      (fun r : Coord d → JumpMark d => (((r (.inl (boxAt d sc n x))).1,
        fun i => (r (if i < n then .inl (boxAt d sc n x) else .inr (x, j))).2.1 i,
        (r (.inr (x, j))).2.2) : JumpMark d))
      (Measure.infinitePi fun _ : Coord d => jumpLaw d lam sc x) (jumpLaw d lam sc x) := by
    intro x j
    have hL := pick_preserving (ι := Coord d) (fun i : ℕ => levelLaw d sc (i + 1) x)
      (fun i => if i < n then .inl (boxAt d sc n x) else .inr (x, j))
    have hT := measurePreserving_eval_infinitePi
      (fun _ : Coord d => Measure.infinitePi fun N : ℕ => dLaw d sc N) (.inr (x, j))
    have hS := measurePreserving_eval_infinitePi
      (fun _ : Coord d => coin (sOf lam)) (.inl (boxAt d sc n x))
    exact prod_preserving hS (prod_preserving hL hT)
  have hJ := pi_preserving (ι := Coord d)
    (fun x : Site d => Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x)
    (fun x : Site d => Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x) _
    fun x => pi_preserving (ι := Coord d) (fun _ : ℕ => jumpLaw d lam sc x)
      (fun _ : ℕ => jumpLaw d lam sc x) _ fun j => hH x j
  have hB := pick_preserving (ι := Coord d) (fun _ : Site d => coin (rOf lam))
    (fun x => .inl (boxAt d sc n x))
  exact prod_preserving hB hJ

theorem agree_mix (ω : Coord d → Marks d) (e I : Site d) (he : boxAt d sc n e = I) :
    Agree d sc n e (mix sc n ω) (ω (.inl I)) := by
  intro x hx
  rw [he] at hx
  refine ⟨by simp [mix, hx], fun j => ⟨by simp [sigma, mix, hx], fun i h1 h2 => ?_⟩⟩
  have h : i - 1 < n := by omega
  simp [cat, vv, zz, mix, hx, h]

theorem cat_mix (ω : Coord d → Marks d) (q : Site d × ℕ) :
    cat (mix sc n ω) (n + 1) q = cat (ω (.inr q)) (n + 1) q := by
  simp [cat, mix]

theorem vv_mix (ω : Coord d → Marks d) (q : Site d × ℕ) :
    vv (mix sc n ω) (n + 1) q = vv (ω (.inr q)) (n + 1) q := by
  simp [vv, mix]

/-! ## Jumps with their offsets -/

/-- A jump with the offsets of its levels `1, …, n`. -/
abbrev Jmp (d : ℕ) := (Site d × ℕ) × List (Site d)

/-- The offsets of a jump. -/
def offs (x : Marks d) (q : Site d × ℕ) : List (Site d) :=
  (List.range n).map fun i => zz x (i + 1) q

/-- Offsets as a function of the level. -/
def zf (zs : List (Site d)) (i : ℕ) : Site d := zs.getD (i - 1) 0

theorem zf_offs (x : Marks d) (q : Site d × ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    zf (offs n x q) i = zz x i q := by
  have h : i - 1 < n := by omega
  have : i - 1 + 1 = i := by omega
  simp [zf, offs, h, this]

/-- The offsets give a central entrance in every box. -/
def Offs (zs : List (Site d)) : Prop :=
  ∀ y : Site d, boxAt d sc n (ent sc (zf zs) n y) = y ∧ Central d sc n (ent sc (zf zs) n y)

theorem offs_ok (x : Marks d) (q : Site d × ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ n → zz x i q ∈ zBox d sc i) : Offs sc n (offs n x q) := by
  intro y
  have hz : ∀ i, 1 ≤ i → i ≤ n → zf (offs n x q) i ∈ zBox d sc i := fun i a b => by
    rw [zf_offs n x q i a b]; exact h i a b
  obtain ⟨h1, h2⟩ := ent_spec sc (zf (offs n x q)) n y hz
  exact ⟨h1, fun m a b => by rw [h2 m a b]; exact hz m a b⟩

/-! ## The trial of one box from its copy -/

/-- What is asked of the list of a box with index `I`. -/
def Fine (I : Site d) (x : Marks d) (L : List (Site d × ℕ)) : Prop :=
  L.length = mOut d sc n ∧ L.Nodup ∧ ∀ q ∈ L, boxAt d sc n q.1 = I ∧
    ∀ i, 1 ≤ i → i ≤ n → zz x i q ∈ zBox d sc i

/-- The trial of the box `I` with entrance `E`, computed from the marks `x`. -/
noncomputable def accept (I E : Site d) (x : Marks d) : Option (List (Jmp d)) :=
  open Classical in
  (trial d sc x n E).bind fun L =>
    if Fine sc n I x L then some (L.map fun q => (q, offs n x q)) else none

theorem accept_spec {I E : Site d} {x : Marks d} {L : List (Jmp d)}
    (h : accept sc n I E x = some L) :
    L.length = mOut d sc n ∧ (L.map Prod.fst).Nodup ∧
      ∀ j ∈ L, boxAt d sc n j.1.1 = I ∧ Offs sc n j.2 := by
  unfold accept at h
  obtain ⟨l, _, h2⟩ := Option.bind_eq_some_iff.1 h
  split at h2
  case isFalse => cases h2
  case isTrue hf =>
    obtain rfl := Option.some.inj h2
    have hid : (l.map fun q => (q, offs n x q)).map Prod.fst = l := by
      rw [List.map_map]; exact List.map_id _
    refine ⟨by simpa using hf.1, by rw [hid]; exact hf.2.1, fun j hj => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
    exact ⟨(hf.2.2 q hq).1, offs_ok sc n x q (hf.2.2 q hq).2⟩

theorem fib_accept (hT : TrialMeasurablePiece) (I E : Site d) :
    Fib (accept (d := d) sc n I E) := by
  classical
  intro t
  have key : ∀ o : Option (List (Site d × ℕ)), MeasurableSet {x : Marks d |
      (o.bind fun L => if Fine sc n I x L then some (L.map fun q => (q, offs n x q)) else none)
        = t} := by
    intro o
    cases o with
    | none => exact MeasurableSet.const ((none : Option (List (Jmp d))) = t)
    | some L =>
      have hz : Fib fun x : Marks d => L.map fun q => offs n x q :=
        Fib.listMap _ _ fun q _ => Fib.listMap _ _ fun i _ => fib_zz (i + 1) q
      let g : List (List (Site d)) → Option (List (Jmp d)) := fun l =>
        if L.length = mOut d sc n ∧ L.Nodup ∧ (∀ q ∈ L, boxAt d sc n q.1 = I) ∧
            (∀ zs ∈ l, ∀ i ∈ List.range n, zs.getD i 0 ∈ zBox d sc (i + 1))
        then some (L.zip l) else none
      have hg : ∀ x : Marks d,
          (if Fine sc n I x L then some (L.map fun q => (q, offs n x q)) else none)
            = g (L.map fun q => offs n x q) := by
        intro x
        have h1 : Fine sc n I x L ↔ L.length = mOut d sc n ∧ L.Nodup ∧
            (∀ q ∈ L, boxAt d sc n q.1 = I) ∧
            (∀ zs ∈ L.map (fun q => offs n x q), ∀ i ∈ List.range n,
              zs.getD i 0 ∈ zBox d sc (i + 1)) := by
          have h2 : ∀ q : Site d × ℕ, (∀ i ∈ List.range n, (offs n x q).getD i 0
              ∈ zBox d sc (i + 1)) ↔ ∀ i, 1 ≤ i → i ≤ n → zz x i q ∈ zBox d sc i := by
            intro q
            have h3 : ∀ i < n, (offs n x q).getD i 0 = zz x (i + 1) q := fun i hi => by
              simp [offs, hi]
            constructor
            · intro h i a b
              have hi : i - 1 < n := by omega
              have := h (i - 1) (List.mem_range.2 hi)
              rw [h3 _ hi, show i - 1 + 1 = i by omega] at this
              exact this
            · intro h i hi
              rw [List.mem_range] at hi
              rw [h3 i hi]
              exact h (i + 1) (by omega) (by omega)
          unfold Fine
          rw [List.forall_mem_map]
          constructor
          · rintro ⟨a, b, c⟩
            exact ⟨a, b, fun q hq => (c q hq).1, fun q hq => (h2 q).2 (c q hq).2⟩
          · rintro ⟨a, b, c, e⟩
            exact ⟨a, b, fun q hq => ⟨c q hq, (h2 q).1 (e q hq)⟩⟩
        have h4 : ∀ l : List (Site d × ℕ),
            l.zip (l.map fun q => offs n x q) = l.map fun q => (q, offs n x q) := by
          intro l
          induction l with
          | nil => rfl
          | cons a l ih => rw [List.map_cons, List.zip_cons_cons, ih]; rfl
        simp only [g, h4 L]
        exact if_congr h1 rfl rfl
      simp only [Option.bind_some, hg]
      exact hz.comp g t
  have : {x : Marks d | accept sc n I E x = t} = ⋃ o : Option (List (Site d × ℕ)),
      {x | trial d sc x n E = o} ∩ {x |
        (o.bind fun L => if Fine sc n I x L then some (L.map fun q => (q, offs n x q)) else none)
          = t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left']
    rfl
  rw [this]
  exact MeasurableSet.iUnion fun o => (hT d sc n E o).inter (key o)

/-! ## The exploration -/

/-- The state: phase (`0` nothing read, `1` running, `2` the root box failed), tried boxes, waiting
lists, processed lists, jumps still to be used in the current box, the box to be tried next with its
entrance, and the copies read. -/
structure St (d : ℕ) where
  /-- The phase. -/
  phase : Fin 3
  /-- Tried boxes. -/
  tried : List (Site d)
  /-- Waiting lists. -/
  queue : List (List (Jmp d))
  /-- Processed lists, the current one included. -/
  proc : List (List (Jmp d))
  /-- Jumps still to be used. -/
  cur : List (Jmp d)
  /-- The box to be tried and its entrance. -/
  pend : Option (Site d × Site d)
  /-- The copies read. -/
  seen : Finset (Coord d)

instance : Countable (St d) :=
  Function.Injective.countable
    (f := fun s : St d => (s.phase, s.tried, s.queue, s.proc, s.cur, s.pend, s.seen))
    fun a b h => by
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      simp only [St.mk.injEq]
      exact h

/-- Nothing has been read. -/
def start : St d := ⟨0, [], [], [], [], none, ∅⟩

/-- Take the next waiting box if the current one is used up. -/
def norm (s : St d) : St d :=
  match s.cur, s.queue with
  | [], L :: rest =>
    if s.proc.length < kn sc (n + 1) then
      { s with queue := rest, proc := s.proc ++ [L], cur := L.take sc.k }
    else s
  | _, _ => s

variable (e : Site d)

/-- The copy which the state reads next. -/
noncomputable def nxt (s : St d) : Option (Coord d) :=
  if s.phase = 0 then some (.inl (boxAt d sc n e))
  else if s.phase = 1 then
    match s.pend with
    | some p => some (.inl p.1)
    | none => s.cur.head?.map fun j => .inr j.1
  else none

/-- Read the root box. -/
noncomputable def rootStep (s : St d) (i : Coord d) (x : Marks d) : St d :=
  match accept sc n (boxAt d sc n e) e x with
  | some L => norm sc n ⟨1, [boxAt d sc n e], [], [L], L.take (rootUse d sc n), none,
      insert i s.seen⟩
  | none => { s with phase := 2, seen := insert i s.seen }

/-- Try the box which waits to be tried. -/
noncomputable def boxStep (s : St d) (p : Site d × Site d) (i : Coord d) (x : Marks d) : St d :=
  norm sc n
    { s with
      queue := s.queue ++ (accept sc n p.1 p.2 x).toList
      pend := none
      seen := insert i s.seen }

/-- Use the next jump. -/
noncomputable def jumpStep (s : St d) (j : Jmp d) (rest : List (Jmp d)) (i : Coord d)
    (c : Fin 3) (v : Site d) : St d :=
  if c = 0 ∧ boxAt d sc n j.1.1 + v ∉ s.tried then
    { s with
      tried := (boxAt d sc n j.1.1 + v) :: s.tried
      cur := rest
      pend := some (boxAt d sc n j.1.1 + v, ent sc (zf j.2) n (boxAt d sc n j.1.1 + v))
      seen := insert i s.seen }
  else norm sc n { s with cur := rest, seen := insert i s.seen }

/-- One read. -/
noncomputable def step (s : St d) (i : Coord d) (x : Marks d) : St d :=
  if s.phase = 0 then rootStep sc n e s i x
  else if s.phase = 1 then
    match s.pend with
    | some p => boxStep sc n s p i x
    | none =>
      match s.cur with
      | j :: rest => jumpStep sc n s j rest i (cat x (n + 1) j.1) (vv x (n + 1) j.1)
      | [] => s
  else s

theorem step_start (s : St d) (h : s.phase = 0) (i : Coord d) (x : Marks d) :
    step sc n e s i x = rootStep sc n e s i x := by
  simp [step, h]

theorem step_box (s : St d) (h : s.phase = 1) (p) (hp : s.pend = some p) (i : Coord d)
    (x : Marks d) : step sc n e s i x = boxStep sc n s p i x := by
  simp [step, h, hp]

theorem step_jump (s : St d) (h : s.phase = 1) (hp : s.pend = none) (j rest)
    (hc : s.cur = j :: rest) (i : Coord d) (x : Marks d) :
    step sc n e s i x = jumpStep sc n s j rest i (cat x (n + 1) j.1) (vv x (n + 1) j.1) := by
  simp [step, h, hp, hc]

/-- The cases in which a copy is read. -/
theorem nxt_cases (s : St d) (i : Coord d) (h : nxt sc n e s = some i) :
    (s.phase = 0 ∧ i = .inl (boxAt d sc n e)) ∨
    (s.phase = 1 ∧ ∃ p, s.pend = some p ∧ i = .inl p.1) ∨
    (s.phase = 1 ∧ s.pend = none ∧ ∃ j rest, s.cur = j :: rest ∧ i = .inr j.1) := by
  unfold nxt at h
  split at h
  · rename_i h0
    exact Or.inl ⟨h0, (Option.some.inj h).symm⟩
  · split at h
    · rename_i h1
      split at h
      · rename_i p hp
        exact Or.inr (Or.inl ⟨h1, p, hp, (Option.some.inj h).symm⟩)
      · rename_i hp
        cases hc : s.cur with
        | nil => simp [hc] at h
        | cons j rest =>
          simp [hc] at h
          exact Or.inr (Or.inr ⟨h1, hp, j, rest, rfl, h.symm⟩)
    · cases h

theorem fib_step (hT : TrialMeasurablePiece) (s : St d) (i : Coord d)
    (h : nxt sc n e s = some i) : Fib fun x => step sc n e s i x := by
  rcases nxt_cases sc n e s i h with ⟨h0, _⟩ | ⟨h1, p, hp, _⟩ | ⟨h1, hp, j, rest, hc, _⟩
  · simp only [step_start sc n e s h0]
    unfold rootStep
    exact (fib_accept sc n hT _ e).comp fun o => match o with
      | some L => norm sc n ⟨1, [boxAt d sc n e], [], [L], L.take (rootUse d sc n), none,
          insert i s.seen⟩
      | none => { s with phase := 2, seen := insert i s.seen }
  · simp only [step_box sc n e s h1 p hp]
    unfold boxStep
    exact (fib_accept sc n hT _ _).comp fun o =>
      norm sc n { s with queue := s.queue ++ o.toList, pend := none, seen := insert i s.seen }
  · simp only [step_jump sc n e s h1 hp j rest hc]
    exact (fib_cat_vv (n + 1) j.1).comp fun cv => jumpStep sc n s j rest i cv.1 cv.2

/-! ## The invariant -/

/-- What holds while running, apart from the normal form. -/
structure Pre (s : St d) : Prop where
  box : ∀ I, (.inl I : Coord d) ∈ s.seen → I ∈ s.tried
  pend : ∀ p, s.pend = some p → p.1 ∈ s.tried ∧ (.inl p.1 : Coord d) ∉ s.seen ∧
    boxAt d sc n p.2 = p.1 ∧ Central d sc n p.2
  nodup : ((s.proc ++ s.queue).flatten.map Prod.fst).Nodup
  mem : ∀ j ∈ (s.proc ++ s.queue).flatten,
    (.inl (boxAt d sc n j.1.1) : Coord d) ∈ s.seen ∧ Offs sc n j.2
  len : ∀ L ∈ s.proc ++ s.queue, L.length = mOut d sc n
  curNodup : (s.cur.map Prod.fst).Nodup
  cur : ∀ j ∈ s.cur, ∃ L ∈ s.proc, j ∈ L.take (mOut d sc n / 2)
  fresh : ∀ j ∈ s.cur, (.inr j.1 : Coord d) ∉ s.seen
  read : ∀ q, (.inr q : Coord d) ∈ s.seen →
    ∃ L ∈ s.proc, q ∈ (L.take (mOut d sc n / 2)).map Prod.fst
  pos : 1 ≤ s.proc.length
  le : s.proc.length ≤ kn sc (n + 1)
  triedLe : s.tried.length + s.cur.length ≤ 1 + rootUse d sc n + sc.k * (s.proc.length - 1)
  seenLe : s.seen.card + s.cur.length + (if s.pend.isSome then 1 else 0)
    ≤ s.tried.length + rootUse d sc n + sc.k * (s.proc.length - 1)

/-- The current box is used up only if nothing waits. -/
def Normal (s : St d) : Prop :=
  s.pend = none → s.proc.length < kn sc (n + 1) → s.cur = [] → s.queue = []

/-- The invariant. -/
def Inv (s : St d) : Prop :=
  (s.phase = 0 → s = start) ∧ (s.phase = 2 → s.seen.card ≤ 1) ∧
    (s.phase = 1 → Pre sc n s ∧ Normal sc n s)

/-- The numbers used. -/
structure Facts (d : ℕ) (sc : Scale) (n : ℕ) : Prop where
  k1 : 1 ≤ sc.k
  km : sc.k ≤ mOut d sc n / 2
  K1 : 1 ≤ kn sc (n + 1)

@[simp] theorem norm_seen (s : St d) : (norm sc n s).seen = s.seen := by
  unfold norm; split
  · split <;> rfl
  · rfl

@[simp] theorem norm_phase (s : St d) : (norm sc n s).phase = s.phase := by
  unfold norm; split
  · split <;> rfl
  · rfl

/-- The two cases of `norm`. -/
theorem norm_cases (s : St d) :
    (∃ L rest, s.cur = [] ∧ s.queue = L :: rest ∧ s.proc.length < kn sc (n + 1) ∧
      norm sc n s = { s with queue := rest, proc := s.proc ++ [L], cur := L.take sc.k }) ∨
    (norm sc n s = s ∧ (s.proc.length < kn sc (n + 1) → s.cur = [] → s.queue = [])) := by
  unfold norm
  split
  · rename_i L rest hc hq
    split
    · rename_i hlt
      exact Or.inl ⟨L, rest, hc, hq, hlt, rfl⟩
    · rename_i hlt
      exact Or.inr ⟨rfl, fun h => absurd h hlt⟩
  · rename_i h
    refine Or.inr ⟨rfl, fun _ hc => ?_⟩
    cases hq : s.queue with
    | nil => rfl
    | cons L rest => exact (h L rest hc hq).elim

theorem norm_inv (hF : Facts d sc n) (s : St d) (h : Pre sc n s) (_hp : s.pend = none) :
    Pre sc n (norm sc n s) ∧ Normal sc n (norm sc n s) := by
  rcases norm_cases sc n s with ⟨L, rest, hc, hq, hlt, hn⟩ | ⟨hn, hN⟩
  swap
  · rw [hn]
    exact ⟨h, fun _ a b => hN a b⟩
  rw [hn]
  have hlist : s.proc ++ [L] ++ rest = s.proc ++ s.queue := by simp [hq]
  have hLm : L ∈ s.proc ++ s.queue := by simp [hq]
  have hL : L.length = mOut d sc n := h.len L hLm
  have htake : (L.take sc.k).length = sc.k := by
    have := hF.km
    rw [List.length_take, hL]; omega
  have hsub : (L.take sc.k).Sublist (s.proc ++ s.queue).flatten :=
    (List.take_sublist _ _).trans (List.sublist_flatten_of_mem hLm)
  have hhalf : L.take sc.k = (L.take (mOut d sc n / 2)).take sc.k := by
    rw [List.take_take, min_eq_left hF.km]
  have hpos := h.pos
  have hmul : sc.k * (s.proc.length - 1) + sc.k = sc.k * s.proc.length := by
    rw [← Nat.mul_succ]; congr 1; omega
  refine ⟨⟨h.box, fun p hp' => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact h.pend p hp'
  · show (((s.proc ++ [L] ++ rest).flatten).map Prod.fst).Nodup
    rw [hlist]; exact h.nodup
  · show ∀ j ∈ (s.proc ++ [L] ++ rest).flatten, _
    rw [hlist]; exact h.mem
  · show ∀ M ∈ s.proc ++ [L] ++ rest, _
    rw [hlist]; exact h.len
  · exact h.nodup.sublist (hsub.map _)
  · intro j hj
    refine ⟨L, by simp, ?_⟩
    rw [hhalf] at hj
    exact List.mem_of_mem_take hj
  · intro j hj hseen
    obtain ⟨M, hM, hjM⟩ := h.read _ hseen
    have hnd := h.nodup
    rw [List.flatten_append, List.map_append, List.nodup_append] at hnd
    obtain ⟨j', hj', e'⟩ := List.mem_map.1 hjM
    refine hnd.2.2 j.1 ?_ j.1 ?_ rfl
    · exact List.mem_map.2 ⟨j', List.mem_flatten.2 ⟨M, hM, List.mem_of_mem_take hj'⟩, e'⟩
    · refine List.mem_map.2 ⟨j, List.mem_flatten.2 ⟨L, by simp [hq], ?_⟩, rfl⟩
      exact List.mem_of_mem_take hj
  · intro q hq'
    obtain ⟨M, hM, hqM⟩ := h.read q hq'
    exact ⟨M, List.mem_append_left _ hM, hqM⟩
  · simp
  · simpa using hlt
  · have := h.triedLe
    rw [hc] at this
    simp only [List.length_nil, add_zero] at this
    simp only [htake, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    omega
  · have := h.seenLe
    rw [hc] at this
    simp only [List.length_nil, add_zero] at this
    simp only [htake, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    omega
  · intro _ _ h0
    have : (L.take sc.k).length = 0 := by
      change L.take sc.k = [] at h0
      rw [h0]; rfl
    have := hF.k1
    omega

theorem inv_step (hF : Facts d sc n) (s : St d) (i : Coord d) (x : Marks d) (hs : Inv sc n s)
    (h : nxt sc n e s = some i) :
    Inv sc n (step sc n e s i x) ∧ i ∉ s.seen ∧ (step sc n e s i x).seen = insert i s.seen := by
  have run : ∀ t : St d, t.phase = 1 → Pre sc n t → Normal sc n t → Inv sc n t :=
    fun t ht a b => ⟨by simp [ht], by simp [ht], fun _ => ⟨a, b⟩⟩
  have runNorm : ∀ t : St d, t.phase = 1 → Pre sc n t → t.pend = none → Inv sc n (norm sc n t) := by
    intro t ht a b
    obtain ⟨c, c'⟩ := norm_inv sc n hF t a b
    exact run _ (by simpa using ht) c c'
  rcases nxt_cases sc n e s i h with ⟨h0, rfl⟩ | ⟨h1, p, hp, rfl⟩ | ⟨h1, hp, j, rest, hc, rfl⟩
  · obtain rfl := hs.1 h0
    rw [step_start sc n e _ h0]
    refine ⟨?_, by simp [start], ?_⟩
    swap
    · unfold rootStep
      split <;> simp
    unfold rootStep
    split
    swap
    · exact ⟨by simp, by simp [start], by simp⟩
    rename_i L hL
    obtain ⟨hlen, hnd, hmem⟩ := accept_spec sc n hL
    have hJ : rootUse d sc n ≤ mOut d sc n / 2 := min_le_left _ _
    have htl : (L.take (rootUse d sc n)).length ≤ rootUse d sc n := List.length_take_le _ _
    refine runNorm _ rfl ?_ rfl
    refine ⟨?_, by simp, by simpa [start] using hnd, ?_, by simpa [start] using hlen,
      hnd.sublist ((List.take_sublist _ _).map _), ?_, ?_, ?_, by simp, by simpa using hF.K1,
      ?_, ?_⟩
    · intro I hI
      simp [start] at hI
      simp [hI]
    · intro k hk
      have hk' : k ∈ L := by simpa using hk
      refine ⟨?_, (hmem k hk').2⟩
      simp [(hmem k hk').1]
    · intro k hk
      refine ⟨L, by simp, ?_⟩
      have : L.take (rootUse d sc n) = (L.take (mOut d sc n / 2)).take (rootUse d sc n) := by
        rw [List.take_take, min_eq_left hJ]
      change k ∈ L.take (rootUse d sc n) at hk
      rw [this] at hk
      exact List.mem_of_mem_take hk
    · intro k _
      simp [start]
    · intro q hq
      simp [start] at hq
    · show 1 + (L.take (rootUse d sc n)).length ≤ _
      omega
    · show (insert _ (∅ : Finset (Coord d))).card + (L.take (rootUse d sc n)).length + 0 ≤ _
      simp only [Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]
      simp only [List.length_singleton, Nat.sub_self, mul_zero, add_zero]
      omega
  · obtain ⟨a, _⟩ := hs.2.2 h1
    obtain ⟨hpt, hps, _, _⟩ := a.pend p hp
    rw [step_box sc n e s h1 p hp]
    refine ⟨?_, hps, by simp [boxStep]⟩
    have hlist : (s.proc ++ (s.queue ++ (accept sc n p.1 p.2 x).toList)).flatten
        = (s.proc ++ s.queue).flatten ++ (accept sc n p.1 p.2 x).toList.flatten := by
      simp
    have hnew : ∀ k ∈ (accept sc n p.1 p.2 x).toList.flatten,
        boxAt d sc n k.1.1 = p.1 ∧ Offs sc n k.2 := by
      intro k hk
      obtain ⟨L, hL, hkL⟩ := List.mem_flatten.1 hk
      rw [Option.mem_toList] at hL
      exact (accept_spec sc n hL).2.2 k hkL
    refine runNorm _ h1 ?_ rfl
    refine ⟨?_, by simp, ?_, ?_, ?_, a.curNodup, a.cur, ?_, ?_, a.pos, a.le, a.triedLe, ?_⟩
    · intro I hI
      rcases Finset.mem_insert.1 hI with hI | hI
      · exact Sum.inl.inj hI ▸ hpt
      · exact a.box I hI
    · show ((s.proc ++ (s.queue ++ (accept sc n p.1 p.2 x).toList)).flatten.map Prod.fst).Nodup
      rw [hlist, List.map_append, List.nodup_append]
      refine ⟨a.nodup, ?_, ?_⟩
      · cases hac : accept sc n p.1 p.2 x with
        | none => simp
        | some L => simpa using (accept_spec sc n hac).2.1
      · rintro q hq q' hq' rfl
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hq
        obtain ⟨k', hk', e'⟩ := List.mem_map.1 hq'
        refine hps ?_
        rw [← (hnew k' hk').1, e']
        exact (a.mem k hk).1
    · intro k hk
      change k ∈ (s.proc ++ (s.queue ++ (accept sc n p.1 p.2 x).toList)).flatten at hk
      rw [hlist, List.mem_append] at hk
      rcases hk with hk | hk
      · exact ⟨Finset.mem_insert_of_mem (a.mem k hk).1, (a.mem k hk).2⟩
      · refine ⟨?_, (hnew k hk).2⟩
        rw [(hnew k hk).1]
        exact Finset.mem_insert_self _ _
    · intro L hL
      change L ∈ s.proc ++ (s.queue ++ (accept sc n p.1 p.2 x).toList) at hL
      rw [← List.append_assoc, List.mem_append] at hL
      rcases hL with hL | hL
      · exact a.len L hL
      · rw [Option.mem_toList] at hL
        exact (accept_spec sc n hL).1
    · intro k hk hseen
      rcases Finset.mem_insert.1 hseen with h' | h'
      · cases h'
      · exact a.fresh k hk h'
    · intro q hq
      rcases Finset.mem_insert.1 hq with h' | h'
      · cases h'
      · exact a.read q h'
    · have := a.seenLe
      simp only [hp, Option.isSome_some, ite_true] at this
      show (insert _ s.seen).card + s.cur.length + 0 ≤ _
      have := Finset.card_insert_le (α := Coord d) (.inl p.1) s.seen
      dsimp only
      omega
  · obtain ⟨a, _⟩ := hs.2.2 h1
    have hfresh : (.inr j.1 : Coord d) ∉ s.seen := a.fresh j (by simp [hc])
    have hcn := a.curNodup
    rw [hc, List.map_cons, List.nodup_cons] at hcn
    obtain ⟨M, hM, hjM⟩ := a.cur j (by simp [hc])
    have hjA : j ∈ (s.proc ++ s.queue).flatten :=
      List.mem_flatten.2 ⟨M, List.mem_append_left _ hM, List.mem_of_mem_take hjM⟩
    have hbox : ∀ I, (.inl I : Coord d) ∈ insert (.inr j.1) s.seen → (.inl I : Coord d) ∈ s.seen := by
      intro I hI
      rcases Finset.mem_insert.1 hI with h' | h'
      · cases h'
      · exact h'
    have hfr : ∀ k ∈ rest, (.inr k.1 : Coord d) ∉ insert (.inr j.1 : Coord d) s.seen := by
      intro k hk hmem
      rcases Finset.mem_insert.1 hmem with h' | h'
      · exact hcn.1 (List.mem_map.2 ⟨k, hk, Sum.inr.inj h'⟩)
      · exact a.fresh k (by simp [hc, hk]) h'
    have hread : ∀ q, (.inr q : Coord d) ∈ insert (.inr j.1 : Coord d) s.seen →
        ∃ L ∈ s.proc, q ∈ (L.take (mOut d sc n / 2)).map Prod.fst := by
      intro q hq
      rcases Finset.mem_insert.1 hq with h' | h'
      · rw [Sum.inr.inj h']
        exact ⟨M, hM, List.mem_map.2 ⟨j, hjM, rfl⟩⟩
      · exact a.read q h'
    have hmem' : ∀ k ∈ (s.proc ++ s.queue).flatten,
        (.inl (boxAt d sc n k.1.1) : Coord d) ∈ insert (.inr j.1) s.seen ∧ Offs sc n k.2 :=
      fun k hk => ⟨Finset.mem_insert_of_mem (a.mem k hk).1, (a.mem k hk).2⟩
    have htri := a.triedLe
    have hsee := a.seenLe
    have hcard := Finset.card_insert_le (α := Coord d) (.inr j.1) s.seen
    simp only [hc, hp, List.length_cons, Option.isSome_none, Bool.false_eq_true, ite_false,
      add_zero] at htri hsee
    rw [step_jump sc n e s h1 hp j rest hc]
    refine ⟨?_, hfresh, by unfold jumpStep; split <;> simp⟩
    unfold jumpStep
    split
    · rename_i hnew
      obtain ⟨_, hI⟩ := hnew
      refine run _ h1 ?_ (fun h => by cases h)
      have hE := (a.mem j hjA).2 (boxAt d sc n j.1.1 + vv x (n + 1) j.1)
      refine ⟨fun I hI' => List.mem_cons_of_mem _ (a.box I (hbox I hI')), ?_, a.nodup, hmem', a.len,
        hcn.2, fun k hk => a.cur k (by simp [hc, hk]), hfr, hread, a.pos, a.le, ?_, ?_⟩
      · intro p' hp'
        obtain rfl := Option.some.inj hp'
        exact ⟨List.mem_cons_self .., fun h' => hI (a.box _ (hbox _ h')), hE.1, hE.2⟩
      · show (s.tried.length + 1) + rest.length ≤ _
        dsimp only
        omega
      · show (insert _ s.seen).card + rest.length + 1 ≤ (s.tried.length + 1) + _ + _
        dsimp only
        omega
    · refine runNorm _ h1 ?_ hp
      refine ⟨fun I hI => a.box I (hbox I hI), fun p' hp' => ?_, a.nodup, hmem', a.len, hcn.2,
        fun k hk => a.cur k (by simp [hc, hk]), hfr, hread, a.pos, a.le, ?_, ?_⟩
      · change s.pend = some p' at hp'
        rw [hp] at hp'; cases hp'
      · show s.tried.length + rest.length ≤ _
        dsimp only
        omega
      · show (insert _ s.seen).card + rest.length + (if s.pend.isSome then 1 else 0) ≤ _
        simp only [hp, Option.isSome_none, Bool.false_eq_true, ite_false, add_zero]
        omega

/-! ## The run -/

/-- The copy read, if the invariant holds. -/
noncomputable def nextOf (s : St d) : Option (Coord d) :=
  open Classical in if Inv sc n s then nxt sc n e s else none

/-- The state after `T` reads. -/
noncomputable def runT (ω : Coord d → Marks d) (T : ℕ) : St d :=
  (fun s => (nextOf sc n e s).elim s fun i => step sc n e s i (ω i))^[T] start

theorem nextOf_some (s : St d) (i : Coord d) (h : nextOf sc n e s = some i) :
    Inv sc n s ∧ nxt sc n e s = some i := by
  unfold nextOf at h
  split at h
  · rename_i hs
    exact ⟨hs, h⟩
  · cases h

theorem inv_start : Inv (d := d) sc n start :=
  ⟨fun _ => rfl, by simp [start], by simp [start]⟩

/-- A bound for the number of copies read. -/
noncomputable def bound (d : ℕ) (sc : Scale) (n : ℕ) : ℕ :=
  2 * (1 + rootUse d sc n + sc.k * (kn sc (n + 1) - 1))

theorem card_le (s : St d) (h : Inv sc n s) : s.seen.card ≤ bound d sc n := by
  unfold bound
  have h01 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases h01 s.phase with h0 | h1 | h2
  · rw [h.1 h0]; simp [start]
  · obtain ⟨a, _⟩ := h.2.2 h1
    have h1' := a.seenLe
    have h2' := a.triedLe
    have h3 : sc.k * (s.proc.length - 1) ≤ sc.k * (kn sc (n + 1) - 1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right a.le 1)
    omega
  · have := h.2.1 h2
    omega

theorem run_inv (hF : Facts d sc n) (ω : Coord d → Marks d) (T : ℕ) :
    Inv sc n (runT sc n e ω T) ∧
      (nxt sc n e (runT sc n e ω T) ≠ none → T ≤ (runT sc n e ω T).seen.card) := by
  induction T with
  | zero => exact ⟨inv_start sc n, fun _ => Nat.zero_le _⟩
  | succ T ih =>
    have hr : runT sc n e ω (T + 1)
        = (nextOf sc n e (runT sc n e ω T)).elim (runT sc n e ω T)
            fun i => step sc n e (runT sc n e ω T) i (ω i) := by
      unfold runT
      rw [Function.iterate_succ_apply']
    cases hx : nxt sc n e (runT sc n e ω T) with
    | none =>
      have : nextOf sc n e (runT sc n e ω T) = none := by
        unfold nextOf; rw [hx]; split <;> rfl
      rw [hr, this]
      exact ⟨ih.1, fun h => absurd hx h⟩
    | some i =>
      have : nextOf sc n e (runT sc n e ω T) = some i := by
        unfold nextOf; rw [ite_eq_left ih.1, hx]
      rw [hr, this]
      obtain ⟨h1, h2, h3⟩ := inv_step sc n e hF _ i (ω i) ih.1 hx
      refine ⟨h1, fun _ => ?_⟩
      show T + 1 ≤ (step sc n e (runT sc n e ω T) i (ω i)).seen.card
      rw [h3, Finset.card_insert_of_notMem h2]
      have := ih.2 (by rw [hx]; simp)
      omega

theorem run_done (hF : Facts d sc n) (ω : Coord d → Marks d) (T : ℕ) (hT : bound d sc n < T) :
    nxt sc n e (runT sc n e ω T) = none := by
  by_contra h
  have h1 := (run_inv sc n e hF ω T).2 h
  have h2 := card_le sc n _ (run_inv sc n e hF ω T).1
  omega

theorem fib_run (hM : TrialMeasurablePiece) (T : ℕ) :
    Fib fun ω : Coord d → Marks d => runT sc n e ω T := by
  induction T with
  | zero => intro t; exact MeasurableSet.const ((start : St d) = t)
  | succ T ih =>
    intro t
    have : {ω : Coord d → Marks d | runT sc n e ω (T + 1) = t}
        = ⋃ s : St d, {ω | runT sc n e ω T = s} ∩
            {ω | (nextOf sc n e s).elim s (fun i => step sc n e s i (ω i)) = t} := by
      ext ω
      have hr : runT sc n e ω (T + 1)
          = (nextOf sc n e (runT sc n e ω T)).elim (runT sc n e ω T)
              fun i => step sc n e (runT sc n e ω T) i (ω i) := by
        unfold runT
        rw [Function.iterate_succ_apply']
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left', hr]
    rw [this]
    refine MeasurableSet.iUnion fun s => (ih s).inter ?_
    cases hx : nextOf sc n e s with
    | none => exact MeasurableSet.const (s = t)
    | some i =>
      exact (fib_step sc n e hM s i (nextOf_some sc n e s i hx).2 t).preimage
        (measurable_pi_apply i)

/-! ## The run against the exploration of the marks -/

/-- The list of jumps without offsets. -/
abbrev strip (L : List (Jmp d)) : List (Site d × ℕ) := L.map Prod.fst

/-- The state of the exploration of `ξ` which the run stands for. -/
noncomputable def view (ξ : Marks d) (s : St d) : StateUp d :=
  let t := (strip s.cur).foldl (useJump sc ξ n (trial d sc ξ n))
    (s.tried, s.queue.map strip ++ s.pend.elim [] fun p => (trial d sc ξ n p.2).toList)
  ⟨t.1, t.2, s.proc.map strip⟩

/-- While running, the exploration of `ξ` is some iterate of the view. -/
def Follows (ξ : Marks d) (s : St d) : Prop :=
  ∃ L₀, trial d sc ξ n e = some L₀ ∧ ∃ m, kn sc (n + 1) ≤ m + s.proc.length ∧
    (∀ j ∈ s.cur ++ s.queue.flatten, j.2 = offs n ξ j.1) ∧
    runUp sc ξ n (trial d sc ξ n) e L₀ = (stepUp sc ξ n (trial d sc ξ n))^[m] (view sc n ξ s)

/-- The run stands for the exploration of `ξ`. -/
def Sim (ξ : Marks d) (s : St d) : Prop :=
  (s.phase = 2 → trial d sc ξ n e = none) ∧ (s.phase = 1 → Follows sc n e ξ s)

theorem norm_follows (ξ : Marks d) (s : St d) (h : Follows sc n e ξ s) (hp : s.pend = none) :
    Follows sc n e ξ (norm sc n s) := by
  rcases norm_cases sc n s with ⟨L, rest, hc, hq, hlt, hn⟩ | ⟨hn, _⟩
  swap
  · rwa [hn]
  obtain ⟨L₀, h0, m, hm, hoff, hrun⟩ := h
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [hn]
  refine ⟨L₀, h0, m', ?_, ?_, ?_⟩
  · show kn sc (n + 1) ≤ m' + (s.proc ++ [L]).length
    simp only [List.length_append, List.length_singleton]
    omega
  · intro j hj
    apply hoff j
    rw [hc, hq]
    rcases List.mem_append.1 hj with hj | hj
    · simp [List.mem_of_mem_take hj]
    · simp only [List.nil_append, List.flatten_cons, List.mem_append]
      exact Or.inr hj
  · rw [hrun, Function.iterate_succ_apply]
    congr 1
    simp [stepUp, view, hc, hq, hp, hlt, strip, List.map_take]

theorem sim_step (hL : LocalClaim d sc n) (he : Central d sc n e) (ω : Coord d → Marks d)
    (hG : Good d sc (mix sc n ω)) (s : St d) (i : Coord d) (hs : Inv sc n s)
    (h : nxt sc n e s = some i) (hsim : Sim sc n e (mix sc n ω) s) :
    Sim sc n e (mix sc n ω) (step sc n e s i (ω i)) := by
  set ξ := mix sc n ω with hξ
  have haccept : ∀ I E : Site d, boxAt d sc n E = I → Central d sc n E →
      accept sc n I E (ω (.inl I))
        = (trial d sc ξ n E).map fun L => L.map fun q => (q, offs n ξ q) := by
    intro I E hb hc
    have hag : Agree d sc n E ξ (ω (.inl I)) := agree_mix sc n ω E I hb
    obtain ⟨h1, h2⟩ := hL E hc ξ hG
    unfold accept
    rw [h1 _ hag]
    cases htr : trial d sc ξ n E with
    | none => rfl
    | some L =>
      obtain ⟨hlen, hnd, hq⟩ := h2 L htr
      have hz : ∀ q ∈ L, ∀ k, 1 ≤ k → k ≤ n → zz (ω (.inl I)) k q = zz ξ k q := by
        intro q hqL k a b
        have hbq : boxAt d sc n q.1 = boxAt d sc n E := (hq q hqL).2.1
        exact (((hag q.1 hbq).2 q.2).2 k a b).2.2
      have hfine : Fine sc n I (ω (.inl I)) L := by
        refine ⟨hlen, hnd, fun q hqL => ⟨(hq q hqL).2.1.trans hb, fun k a b => ?_⟩⟩
        rw [hz q hqL k a b]
        exact (((hG q.1).2 q.2).2 k a).1
      have hmap : (L.map fun q => (q, offs n (ω (.inl I)) q)) = L.map fun q => (q, offs n ξ q) := by
        refine List.map_congr_left fun q hqL => ?_
        have : offs n (ω (.inl I)) q = offs n ξ q := by
          refine List.map_congr_left fun k hk => ?_
          rw [List.mem_range] at hk
          exact hz q hqL (k + 1) (by omega) (by omega)
        rw [this]
      simp only [Option.bind_some, Option.map_some, ite_eq_left hfine, hmap]
  have hstrip : ∀ L : List (Site d × ℕ), strip (L.map fun q => (q, offs n ξ q)) = L := by
    intro L
    unfold strip
    rw [List.map_map]; exact List.map_id _
  rcases nxt_cases sc n e s i h with ⟨h0, rfl⟩ | ⟨h1, p, hp, rfl⟩ | ⟨h1, hp, j, rest, hc, rfl⟩
  · obtain rfl := hs.1 h0
    rw [step_start sc n e _ h0]
    unfold rootStep
    rw [haccept _ e rfl he]
    cases htr : trial d sc ξ n e with
    | none => exact ⟨fun _ => htr, fun h => by simp at h⟩
    | some L =>
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      refine norm_follows sc n e ξ _ ⟨L, htr, kn sc (n + 1), by omega, ?_, ?_⟩ rfl
      · intro k hk
        have hk' : k ∈ L.map fun q => (q, offs n ξ q) := by
          rcases List.mem_append.1 hk with hk | hk
          · exact List.mem_of_mem_take hk
          · simp at hk
        obtain ⟨q, _, rfl⟩ := List.mem_map.1 hk'
        rfl
      · have hst : strip ((L.map fun q => (q, offs n ξ q)).take (rootUse d sc n))
            = L.take (rootUse d sc n) := by
          unfold strip
          rw [List.map_take]
          exact congrArg (List.take _) (hstrip L)
        simp only [runUp, view, hst, List.map_cons, List.map_nil, hstrip, Option.elim_none,
          List.append_nil]
  · obtain ⟨a, _⟩ := hs.2.2 h1
    obtain ⟨_, _, hb, hcen⟩ := a.pend p hp
    obtain ⟨L₀, h0', m, hm, hoff, hrun⟩ := hsim.2 h1
    rw [step_box sc n e s h1 p hp]
    refine ⟨fun h => by simp [boxStep, h1] at h, fun _ => ?_⟩
    unfold boxStep
    refine norm_follows sc n e ξ _ ⟨L₀, h0', m, hm, ?_, ?_⟩ rfl
    · intro k hk
      change k ∈ s.cur ++ (s.queue ++ (accept sc n p.1 p.2 (ω (.inl p.1))).toList).flatten at hk
      rw [List.flatten_append, ← List.append_assoc, List.mem_append] at hk
      rcases hk with hk | hk
      · exact hoff k hk
      · obtain ⟨M, hM, hkM⟩ := List.mem_flatten.1 hk
        rw [Option.mem_toList, haccept _ _ hb hcen, Option.map_eq_some_iff] at hM
        obtain ⟨M', _, rfl⟩ := hM
        obtain ⟨q, _, rfl⟩ := List.mem_map.1 hkM
        rfl
    · rw [hrun]
      congr 1
      have hq : (accept sc n p.1 p.2 (ω (.inl p.1))).toList.map strip
          = (trial d sc ξ n p.2).toList := by
        rw [haccept _ _ hb hcen]
        cases trial d sc ξ n p.2 with
        | none => rfl
        | some M => simp [hstrip]
      simp only [view, hp, Option.elim_some, Option.elim_none, List.append_nil, List.map_append, hq]
  · obtain ⟨a, _⟩ := hs.2.2 h1
    obtain ⟨L₀, h0', m, hm, hoff, hrun⟩ := hsim.2 h1
    have hjoff : j.2 = offs n ξ j.1 := hoff j (by simp [hc])
    have hent : ∀ I, entrance d sc ξ j.1 n I = ent sc (zf j.2) n I := by
      intro I
      rw [entrance_eq]
      refine ent_congr sc _ _ _ _ fun k a b => ?_
      rw [hjoff, zf_offs n ξ j.1 k a b]
    have hcat : cat (ω (.inr j.1)) (n + 1) j.1 = cat ξ (n + 1) j.1 := (cat_mix sc n ω j.1).symm
    have hvv : vv (ω (.inr j.1)) (n + 1) j.1 = vv ξ (n + 1) j.1 := (vv_mix sc n ω j.1).symm
    have hoff' : ∀ k ∈ rest ++ s.queue.flatten, k.2 = offs n ξ k.1 := by
      intro k hk
      apply hoff k
      rw [hc, List.cons_append]
      exact List.mem_cons_of_mem _ hk
    rw [step_jump sc n e s h1 hp j rest hc, hcat, hvv]
    unfold jumpStep
    split
    · rename_i hnew
      obtain ⟨h0c, hI⟩ := hnew
      refine ⟨fun h => by simp [h1] at h, fun _ => ⟨L₀, h0', m, hm, hoff', ?_⟩⟩
      rw [hrun]
      congr 1
      have huse : ∀ Q, useJump sc ξ n (trial d sc ξ n) (s.tried, Q) j.1
          = ((boxAt d sc n j.1.1 + vv ξ (n + 1) j.1) :: s.tried,
              Q ++ (trial d sc ξ n (ent sc (zf j.2) n
                (boxAt d sc n j.1.1 + vv ξ (n + 1) j.1))).toList) := by
        intro Q
        unfold useJump
        rw [ite_eq_left h0c]
        simp only [ite_eq_right hI, hent]
      simp only [view, hc, hp, strip, List.map_cons, List.foldl_cons, Option.elim_none,
        List.append_nil, huse, Option.elim_some]
    · rename_i hnot
      have huse : ∀ Q, useJump sc ξ n (trial d sc ξ n) (s.tried, Q) j.1 = (s.tried, Q) := by
        intro Q
        unfold useJump
        split
        · rename_i h0c
          have : boxAt d sc n j.1.1 + vv ξ (n + 1) j.1 ∈ s.tried := by
            by_contra hc'
            exact hnot ⟨h0c, hc'⟩
          simp only [ite_eq_left this]
        · rfl
      refine ⟨fun h => by simp [h1] at h, fun _ => ?_⟩
      refine norm_follows sc n e ξ _ ⟨L₀, h0', m, hm, hoff', ?_⟩ hp
      rw [hrun]
      congr 1
      simp only [view, hc, hp, strip, List.map_cons, List.foldl_cons, Option.elim_none,
        List.append_nil, huse]

theorem run_sim (_hF : Facts d sc n) (hL : LocalClaim d sc n) (he : Central d sc n e)
    (ω : Coord d → Marks d) (hG : Good d sc (mix sc n ω)) (T : ℕ) :
    Sim sc n e (mix sc n ω) (runT sc n e ω T) := by
  induction T with
  | zero => exact ⟨fun h => by simp [runT, start] at h, fun h => by simp [runT, start] at h⟩
  | succ T ih =>
    have hr : runT sc n e ω (T + 1)
        = (nextOf sc n e (runT sc n e ω T)).elim (runT sc n e ω T)
            fun i => step sc n e (runT sc n e ω T) i (ω i) := by
      unfold runT
      rw [Function.iterate_succ_apply']
    rw [hr]
    cases hx : nextOf sc n e (runT sc n e ω T) with
    | none => exact ih
    | some i =>
      obtain ⟨h1, h2⟩ := nextOf_some sc n e _ i hx
      exact sim_step sc n e hL he ω hG _ i h1 h2 ih

/-- At the end of the run the processed lists are those of the exploration. -/
theorem final (ξ : Marks d) (s : St d) (hs : Inv sc n s) (hsim : Sim sc n e ξ s)
    (hd : nxt sc n e s = none) :
    (s.phase = 1 → ∃ L₀, trial d sc ξ n e = some L₀ ∧
      (runUp sc ξ n (trial d sc ξ n) e L₀).done = s.proc.map strip) ∧
    ((trial d sc ξ n e).isSome → s.phase = 1) := by
  have h01 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  constructor
  · intro h1
    obtain ⟨L₀, h0, m, _, _, hrun⟩ := hsim.2 h1
    refine ⟨L₀, h0, ?_⟩
    obtain ⟨_, hN⟩ := hs.2.2 h1
    have hpc : s.pend = none ∧ s.cur = [] := by
      unfold nxt at hd
      rw [ite_eq_right (by simp [h1]), ite_eq_left h1] at hd
      split at hd
      · cases hd
      · rename_i hp
        refine ⟨hp, ?_⟩
        simpa using hd
    have hfix : stepUp sc ξ n (trial d sc ξ n) (view sc n ξ s) = view sc n ξ s := by
      have hv : view sc n ξ s = ⟨s.tried, s.queue.map strip, s.proc.map strip⟩ := by
        simp [view, hpc.1, hpc.2, strip]
      rw [hv]
      unfold stepUp
      simp only [List.length_map]
      split
      · rename_i hlt
        rw [hN hpc.1 hlt hpc.2]
        rfl
      · rfl
    rw [hrun, Function.iterate_fixed hfix]
    rfl
  · intro hs'
    rcases h01 s.phase with h0 | h1 | h2
    · simp [nxt, h0] at hd
    · exact h1
    · rw [hsim.1 h2] at hs'
      simp at hs'

/-! ## Averages and probabilities -/

theorem two_point {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) (g : Ω → ℝ≥0∞) {a b p : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : p ≤ μ.real A) (h1 : ∀ x ∈ A, g x ≤ ENNReal.ofReal a)
    (h2 : ∀ x ∉ A, g x ≤ ENNReal.ofReal b) :
    ∫⁻ x, g x ∂μ ≤ ENNReal.ofReal (b - (b - a) * p) := by
  have hb : 0 ≤ b := ha.trans hab
  have h0 : 0 ≤ μ.real A := measureReal_nonneg
  have h01 : μ.real A ≤ 1 := measureReal_le_one
  rw [← lintegral_add_compl g hA]
  have hA1 : ∫⁻ x in A, g x ∂μ ≤ ENNReal.ofReal a * μ A := by
    refine (lintegral_mono_ae ?_).trans_eq (setLIntegral_const _ _)
    filter_upwards [ae_restrict_mem hA] with x hx using h1 x hx
  have hA2 : ∫⁻ x in Aᶜ, g x ∂μ ≤ ENNReal.ofReal b * μ Aᶜ := by
    refine (lintegral_mono_ae ?_).trans_eq (setLIntegral_const _ _)
    filter_upwards [ae_restrict_mem hA.compl] with x hx using h2 x hx
  refine (add_le_add hA1 hA2).trans ?_
  have e1 : μ A = ENNReal.ofReal (μ.real A) := (ofReal_measureReal).symm
  have e2 : μ Aᶜ = ENNReal.ofReal (1 - μ.real A) := by
    rw [← probReal_compl_eq_one_sub hA, ofReal_measureReal]
  rw [e1, e2, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha h0) (mul_nonneg hb (by linarith))]
  apply ENNReal.ofReal_le_ofReal
  have := mul_le_mul_of_nonneg_left hp (sub_nonneg.2 hab)
  nlinarith

/-- A box with a central entrance is accepted at least as often as its trial succeeds. -/
theorem accept_prob {lam : ℝ} (hlaw : Probs d lam sc) (hL : LocalClaim d sc n)
    (hgood : ∀ᵐ x ∂marksLaw d lam sc, Good d sc x) (I E : Site d) (hb : boxAt d sc n E = I)
    (hc : Central d sc n E) :
    piN d lam sc n E ≤ (marksLaw d lam sc).real {x | (accept sc n I E x).isSome} := by
  have := hlaw.marks
  unfold piN
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hgood] with x hx hs
  change (trial d sc x n E).isSome at hs
  obtain ⟨L, htr⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨hlen, hnd, hq⟩ := (hL E hc x hx).2 L htr
  have hfine : Fine sc n I x L := ⟨hlen, hnd, fun q hqL =>
    ⟨(hq q hqL).2.1.trans hb, fun k a _ => (((hx q.1).2 q.2).2 k a).1⟩⟩
  unfold accept
  simp [htr, hfine]

/-- A jump opens an untried box with probability at least one half. -/
theorem jump_prob (hSp : SplitPiece) {lam c₀ C₀ α : ℝ} (h : Setting d lam c₀ C₀ α) (n : ℕ)
    (hn : 1 ≤ n) (q : Site d × ℕ) (b : Site d) (T : List (Site d))
    (hT : T.length ≤ (kOf lam + 2) * kn (scaleOf d lam c₀ α) (n + 1)) :
    let sc := scaleOf d lam c₀ α
    1 / 2 ≤ (marksLaw d lam sc).real
      {x | cat x (n + 1) q = 0 ∧ b + vv x (n + 1) q ∉ T} := by
  intro sc
  have hlaw : Probs d lam sc := probs_of_split hSp h
  have hsp := hSp d lam c₀ C₀ α h (n + 1) (by omega)
  have hp : 15 / 16 ≤ pN d sc (n + 1) := hsp.2.2.2.2.2.2.1
  have hatom : ∀ y, (vLaw d sc (n + 1)).real {y}
      ≤ eps d α / (c₀ * pN d sc (n + 1) * 2 ^ (n + 1 - 1)) :=
    hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  rw [Nat.add_sub_cancel] at hatom
  have hpre := level_preserving hlaw n q
  set A : Set (LevelMark d) := ({0} : Set (Fin 3)) ×ˢ ({v : Site d | b + v ∉ T} ×ˢ Set.univ)
    with hA
  have hAm : MeasurableSet A :=
    (measurableSet_singleton _).prod ((Set.to_countable _).measurableSet.prod MeasurableSet.univ)
  have heq : (marksLaw d lam sc).real {x | cat x (n + 1) q = 0 ∧ b + vv x (n + 1) q ∉ T}
      = (levelLaw d sc (n + 1) q.1).real A := by
    have h1 := hpre.measure_preimage (s := A) hAm.nullMeasurableSet
    unfold Measure.real
    rw [← h1]
    congr 2
    ext x
    simp [hA, cat, vv]
  have := hlaw.catP n
  have := hlaw.vP n
  have := hlaw.resP n (offset d sc (n + 1) q.1)
  have := hlaw.zP n
  have hc0 : (catLaw d sc (n + 1)).real {0} = pN d sc (n + 1) := by
    have : catLaw d sc (n + 1) {0} = ENNReal.ofReal (pN d sc (n + 1)) := by
      simp [catLaw]
    unfold Measure.real
    rw [this, ENNReal.toReal_ofReal (by linarith)]
  have hsplit : (levelLaw d sc (n + 1) q.1).real A
      = pN d sc (n + 1) * (vLaw d sc (n + 1)).real {v | b + v ∉ T} := by
    unfold levelLaw
    rw [hA, measureReal_prod_prod, measureReal_prod_prod, hc0, probReal_univ, mul_one]
  rw [heq, hsplit]
  have hc₀ : 0 < c₀ := h.2.2.1.1
  have hα := h.2.2.2.1
  have heps : 0 < eps d α := by
    have := (h.2.2.1.2.2.2 α hα).2.2.1
    have := mul_pos hc₀ hα.1
    linarith
  have hp0 : 0 < pN d sc (n + 1) := by linarith
  have hbad : (vLaw d sc (n + 1)).real {v | b + v ∈ T}
      ≤ (T.length : ℝ) * (eps d α / (c₀ * pN d sc (n + 1) * 2 ^ n)) := by
    have hsub : {v : Site d | b + v ∈ T} = ⋃ I ∈ T.toFinset, {I - b} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset, Set.mem_singleton_iff,
        exists_prop]
      constructor
      · intro hv; exact ⟨b + v, hv, by abel⟩
      · rintro ⟨I, hI, rfl⟩; simpa using hI
    rw [hsub]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun I _ => hatom (I - b)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.toFinset_card_le)
      (div_nonneg heps.le (by positivity))
  have hnum : (T.length : ℝ) * (eps d α / (c₀ * pN d sc (n + 1) * 2 ^ n))
      ≤ 1 / (8 * pN d sc (n + 1)) := by
    have hK : (bigK d lam c₀ α : ℝ) * eps d α ≤ etaOf lam c₀ := by
      have h0 : 0 ≤ etaOf lam c₀ / eps d α := le_trans (le_trans (by norm_num) (le_max_left _ _))
        h.2.2.2.2.2.1
      have := Nat.floor_le h0
      rw [le_div_iff₀ heps] at this
      exact this
    have hη : etaOf lam c₀ ≤ c₀ / (8 * ((kOf lam : ℝ) + 2)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hk2 : (0 : ℝ) < 8 * ((kOf lam : ℝ) + 2) := by positivity
    rw [le_div_iff₀ hk2] at hη
    have hTr : (T.length : ℝ) ≤ ((kOf lam : ℝ) + 2) * (2 ^ n * (bigK d lam c₀ α : ℝ)) := by
      have : kn sc (n + 1) = 2 ^ n * bigK d lam c₀ α := by
        show 2 ^ (n + 1 - 1) * bigK d lam c₀ α = _
        rw [Nat.add_sub_cancel]
      rw [show kn (scaleOf d lam c₀ α) (n + 1) = kn sc (n + 1) from rfl, this] at hT
      exact_mod_cast hT
    have hden : 0 < c₀ * pN d sc (n + 1) * 2 ^ n := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ hden (by positivity), one_mul]
    have h1 := mul_le_mul_of_nonneg_right hTr heps.le
    have h2 := mul_le_mul_of_nonneg_left hK
      (show (0 : ℝ) ≤ ((kOf lam : ℝ) + 2) * 2 ^ n by positivity)
    have h3 : (T.length : ℝ) * eps d α * 8 ≤ c₀ * 2 ^ n := by
      have h4 := mul_le_mul_of_nonneg_right hη (show (0 : ℝ) ≤ 2 ^ n by positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_right h3 hp0.le
    nlinarith
  have hv : (vLaw d sc (n + 1)).real {v | b + v ∉ T}
      = 1 - (vLaw d sc (n + 1)).real {v | b + v ∈ T} := by
    rw [← probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
    rfl
  rw [hv]
  have h5 := mul_le_mul_of_nonneg_left (hbad.trans hnum) hp0.le
  have h6 : pN d sc (n + 1) * (1 / (8 * pN d sc (n + 1))) = 1 / 8 := by
    field_simp
  nlinarith

end Boxes
end Short
end ArwLongrange
