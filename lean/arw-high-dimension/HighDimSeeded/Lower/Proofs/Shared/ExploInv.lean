/-
The moves of the deferred-arrival exploration as a case distinction, and what holds after every
number of moves: which sites are used, where deliveries wait, and how the addresses of the accepted
and the waiting vertices lie in the forest.
-/
import HighDimSeeded.Lower.Cuts.Explo

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The delivery of one move: one particle arrives at `y`, which is then toppled. -/
noncomputable def exploT (κ : KEnvV (Torus d n) d) (E : Exp d n) (y : Torus d n) :
    (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) :=
  localW tstep κ ∅ y (Function.update E.conf y (arrive (E.conf y)), E.cnt)

private lemma emitW_cnt (κ : KEnvV (Torus d n) d) (y x : Torus d n) (h : x ≠ y)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) :
    (emitW tstep κ y q).1.2 x = q.1.2 x := by
  have e : (emitW tstep κ y q).1.2 = Function.update q.1.2 y (q.1.2 y + 1) := by
    unfold emitW
    dsimp only
    split <;> rfl
  rw [e, Function.update_of_ne h]

/-- A delivery to `y` changes no count of instructions away from `y`. -/
lemma exploT_cnt (κ : KEnvV (Torus d n) d) (E : Exp d n) (y x : Torus d n) (h : x ≠ y) :
    (exploT κ E y).1.2 x = E.cnt x := by
  have it : ∀ (m : ℕ) q, ((emitW tstep κ y)^[m] q).1.2 x = q.1.2 x := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro q
      rw [Function.iterate_succ_apply, ih, emitW_cnt κ y x h]
  unfold exploT localW
  split
  · exact it _ _
  · rfl

open scoped Classical in
/-- The six kinds of moves. -/
lemma explo_step_cases (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) (P : Exp d n → Prop)
    (take : ∀ y w rest, E.queue = (y, w) :: rest → E.forest = true → E.accepts H y w →
      P { E with
          conf := (exploT κ E y).1.1, cnt := (exploT κ E y).1.2
          queue := rest ++ (exploT κ E y).2.mapIdx fun i z => (z, (w.1, w.2 ++ [i]))
          acc := E.acc ++ [(y, w)] })
    (drop : ∀ y w rest, E.queue = (y, w) :: rest → E.forest = true → ¬ E.accepts H y w →
      P { E with queue := rest, dfr := E.dfr ++ [y], defer := E.defer + 1 })
    (late : ∀ y w rest, E.queue = (y, w) :: rest → E.forest = false →
      P { E with
          conf := (exploT κ E y).1.1, cnt := (exploT κ E y).1.2
          queue := rest ++
            ((exploT κ E y).2.filter fun z => decide (E.used z)).map fun z => (z, w)
          bdry := E.bdry ++ (exploT κ E y).2.filter fun z => !decide (E.used z) })
    (close : E.queue = [] → E.forest = true →
      P { E with forest := false, queue := E.dfr.map fun y => (y, (0, [])), dfr := [] })
    (stop : E.queue = [] → E.forest = false → E.bdry = [] → P E)
    (grow : E.queue = [] → E.forest = false → E.bdry ≠ [] →
      P { E with
          forest := true
          queue := E.bdry.dedup.mapIdx fun i y => (y, (E.trees + i, []))
          dfr := E.bdry.diff E.bdry.dedup
          bdry := []
          trees := E.trees + E.bdry.dedup.length }) :
    P (Exp.step κ H E) := by
  unfold Exp.step
  split
  · rename_i y w rest hq
    dsimp only
    split_ifs with hf ha
    · exact take y w rest hq hf ha
    · exact drop y w rest hq hf ha
    · exact late y w rest hq (by simpa using hf)
  · rename_i hq
    split_ifs with hf hb
    · exact close hq hf
    · exact stop hq (by simpa using hf) hb
    · exact grow hq (by simpa using hf) hb

lemma exploRun_succ (κ : KEnvV (Torus d n) d) (H : ℕ) (α : Torus d n →₀ ℕ) (k : ℕ) :
    exploRun κ H α (k + 1) = Exp.step κ H (exploRun κ H α k) :=
  Function.iterate_succ_apply' _ _ _

/-- The addresses of the accepted vertices and, in a forest, of the waiting ones. -/
def exploAddr (E : Exp d n) : List Vtx :=
  E.acc.map Prod.snd ++ if E.forest then E.queue.map Prod.snd else []

/-- What holds after every number of moves. -/
structure ExploInv (H : ℕ) (E : Exp d n) : Prop where
  bdry_forest : E.forest = true → E.bdry = []
  dfr_late : E.forest = false → E.dfr = []
  used_late : E.forest = false → ∀ q ∈ E.queue, E.used q.1
  used_dfr : E.forest = true → ∀ y ∈ E.dfr, E.used y ∨ ∃ q ∈ E.queue, q.1 = y
  bdry_unused : ∀ y ∈ E.bdry, ¬ E.used y
  cnt_used : ∀ x, E.cnt x ≠ 0 → E.used x
  acc_root : ∀ q ∈ E.acc, q.2.1 < E.trees
  queue_root : E.forest = true → ∀ q ∈ E.queue, q.2.1 < E.trees
  queue_len : E.forest = true → E.queue.Pairwise fun a b =>
    a.2.2.length ≤ b.2.2.length ∧ b.2.2.length ≤ a.2.2.length + 1
  acc_len : E.acc.Pairwise fun a b => a.2.1 = b.2.1 → a.2.2.length ≤ b.2.2.length
  acc_rule : E.acc.Pairwise fun a b =>
    a.1 = b.1 → a.2.1 = b.2.1 ∧ b.2.2.take (b.2.2.length - H) <+: a.2.2
  acc_queue : E.forest = true → ∀ a ∈ E.acc, ∀ q ∈ E.queue,
    a.2.1 = q.2.1 → a.2.2.length ≤ q.2.2.length
  addr_nodup : (exploAddr E).Nodup
  addr_parent : ∀ u ∈ exploAddr E, u.2 ≠ [] → (u.1, u.2.dropLast) ∈ E.acc.map Prod.snd

lemma used_of_first {E : Exp d n} {x : Torus d n} {v : Vtx} (hx : E.first x = some v) :
    E.used x := by
  classical
  unfold Exp.first at hx
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hx
  have h := List.find?_some hq
  have e : q.1 = x := of_decide_eq_true h
  exact ⟨q.2, e ▸ List.mem_of_find?_eq_some hq⟩

private lemma inv_start (H : ℕ) (α : Torus d n →₀ ℕ) (a : Torus d n → Bool) :
    ExploInv H (Exp.start α a) := by
  constructor <;> simp [Exp.start, Exp.used, exploAddr]

private lemma used_mono {E E' : Exp d n} {p : Torus d n × Vtx} (h : E'.acc = E.acc ++ [p])
    {x : Torus d n} (hx : E.used x) : E'.used x := by
  obtain ⟨v, hv⟩ := hx
  exact ⟨v, by rw [h]; exact List.mem_append_left _ hv⟩

private lemma inv_take (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) (I : ExploInv H E)
    (y : Torus d n) (w : Vtx) (rest : List (Torus d n × Vtx)) (hq : E.queue = (y, w) :: rest)
    (hf : E.forest = true) (ha : E.accepts H y w) :
    ExploInv H { E with
      conf := (exploT κ E y).1.1, cnt := (exploT κ E y).1.2
      queue := rest ++ (exploT κ E y).2.mapIdx fun i z => (z, (w.1, w.2 ++ [i]))
      acc := E.acc ++ [(y, w)] } := by
  set C := (exploT κ E y).2.mapIdx fun i z => (z, (w.1, w.2 ++ [i])) with hC
  set E' : Exp d n := { E with
    conf := (exploT κ E y).1.1, cnt := (exploT κ E y).1.2
    queue := rest ++ C, acc := E.acc ++ [(y, w)] } with hE'
  have hyu : E'.used y := ⟨w, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hmono : ∀ x, E.used x → E'.used x := fun x => used_mono (p := (y, w)) rfl
  have hhead : (y, w) ∈ E.queue := by rw [hq]; exact List.mem_cons_self
  have htail : ∀ q ∈ rest, q ∈ E.queue := fun q h => by rw [hq]; exact List.mem_cons_of_mem _ h
  have hlen := I.queue_len hf
  rw [hq, List.pairwise_cons] at hlen
  have hCmem : ∀ q ∈ C, ∃ i, q.2 = (w.1, w.2 ++ [i]) := by
    intro q h
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
    exact ⟨i, rfl⟩
  have hClen : ∀ q ∈ C, q.2.2.length = w.2.length + 1 := by
    intro q h
    obtain ⟨i, e⟩ := hCmem q h
    simp [e]
  have hCroot : ∀ q ∈ C, q.2.1 = w.1 := by
    intro q h
    obtain ⟨i, e⟩ := hCmem q h
    rw [e]
  have hold : exploAddr E = E.acc.map Prod.snd ++ w :: rest.map Prod.snd := by
    simp [exploAddr, hf, hq]
  have hnew : exploAddr E' = exploAddr E ++ C.map Prod.snd := by
    rw [hold]
    simp [exploAddr, hE', hf]
  have hwacc : w ∉ E.acc.map Prod.snd := by
    have h := I.addr_nodup
    rw [hold, List.nodup_append] at h
    exact fun hm => h.2.2 w hm w List.mem_cons_self rfl
  have hbdry : E.bdry = [] := I.bdry_forest hf
  refine
    { bdry_forest := fun _ => hbdry
      dfr_late := fun h => absurd (hf.symm.trans h) (by decide)
      used_late := fun h => absurd (hf.symm.trans h) (by decide)
      used_dfr := ?_, bdry_unused := ?_, cnt_used := ?_, acc_root := ?_, queue_root := ?_
      queue_len := ?_, acc_len := ?_, acc_rule := ?_, acc_queue := ?_
      addr_nodup := ?_, addr_parent := ?_ }
  · intro _ z hz
    rcases I.used_dfr hf z hz with h | ⟨q, hqm, rfl⟩
    · exact Or.inl (hmono z h)
    · rw [hq, List.mem_cons] at hqm
      rcases hqm with rfl | h
      · exact Or.inl hyu
      · exact Or.inr ⟨q, List.mem_append_left _ h, rfl⟩
  · intro z hz
    change z ∈ E.bdry at hz
    rw [hbdry] at hz
    exact absurd hz List.not_mem_nil
  · intro x hx
    change (exploT κ E y).1.2 x ≠ 0 at hx
    by_cases h : x = y
    · rw [h]; exact hyu
    · rw [exploT_cnt κ E y x h] at hx
      exact hmono x (I.cnt_used x hx)
  · intro q h
    rcases List.mem_append.1 h with h | h
    · exact I.acc_root q h
    · rw [List.mem_singleton] at h
      subst h
      exact I.queue_root hf _ hhead
  · intro _ q h
    rcases List.mem_append.1 h with h | h
    · exact I.queue_root hf q (htail q h)
    · change q.2.1 < E.trees
      rw [hCroot q h]
      exact I.queue_root hf _ hhead
  · intro _
    refine List.pairwise_append.2 ⟨hlen.2, ?_, fun a h b h' => ?_⟩
    · refine List.pairwise_of_forall_mem_list fun a h b h' => ?_
      rw [hClen a h, hClen b h']
      omega
    · have h1 := hlen.1 a h
      have h2 := hClen b h'
      simp only at h1
      omega
  · refine List.pairwise_append.2 ⟨I.acc_len, List.pairwise_singleton _ _, fun a h b h' => ?_⟩
    rw [List.mem_singleton] at h'
    subst h'
    exact I.acc_queue hf a h _ hhead
  · refine List.pairwise_append.2 ⟨I.acc_rule, List.pairwise_singleton _ _, fun a h b h' => ?_⟩
    rw [List.mem_singleton] at h'
    subst h'
    intro e
    change a.1 = y at e
    exact ha a.2 (by rw [← e]; exact h)
  · intro _ a h q h' hr
    rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
    · exact I.acc_queue hf a h q (htail q h') hr
    · have h1 := I.acc_queue hf a h _ hhead (hr.trans (hCroot q h'))
      have h2 := hClen q h'
      simp only at h1
      omega
    · rw [List.mem_singleton] at h
      subst h
      exact (hlen.1 q h').1
    · rw [List.mem_singleton] at h
      subst h
      have h2 := hClen q h'
      change w.2.length ≤ q.2.2.length
      omega
  · rw [hnew, List.nodup_append]
    refine ⟨I.addr_nodup, ?_, ?_⟩
    · have e : C.map Prod.snd = (List.range (exploT κ E y).2.length).map
          fun i => (w.1, w.2 ++ [i]) := by
        refine List.ext_getElem (by simp [hC]) fun i h1 h2 => ?_
        simp [hC]
      rw [e]
      refine List.Nodup.map (fun i j h => ?_) List.nodup_range
      simpa using h
    · rintro u hu v hv rfl
      obtain ⟨q, hqC, rfl⟩ := List.mem_map.1 hv
      obtain ⟨i, e⟩ := hCmem q hqC
      have h := I.addr_parent _ hu (by rw [e]; simp)
      rw [e] at h
      simp only [List.dropLast_concat] at h
      exact hwacc h
  · intro u hu hne
    have hsub : ∀ v ∈ E.acc.map Prod.snd, v ∈ E'.acc.map Prod.snd := by
      intro v hv
      simp only [hE', List.map_append, List.mem_append]
      exact Or.inl hv
    rw [hnew, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hsub _ (I.addr_parent u hu hne)
    · obtain ⟨q, hqC, rfl⟩ := List.mem_map.1 hu
      obtain ⟨i, e⟩ := hCmem q hqC
      rw [e]
      simp [hE']

private lemma inv_drop (H : ℕ) (E : Exp d n) (I : ExploInv H E)
    (y : Torus d n) (w : Vtx) (rest : List (Torus d n × Vtx)) (hq : E.queue = (y, w) :: rest)
    (hf : E.forest = true) (ha : ¬ E.accepts H y w) :
    ExploInv H { E with queue := rest, dfr := E.dfr ++ [y], defer := E.defer + 1 } := by
  have hyu : E.used y := by
    by_contra h
    exact ha fun w' hw => absurd ⟨w', hw⟩ h
  have htail : ∀ q ∈ rest, q ∈ E.queue := fun q h => by rw [hq]; exact List.mem_cons_of_mem _ h
  have hsub : (exploAddr
      { E with queue := rest, dfr := E.dfr ++ [y], defer := E.defer + 1 }).Sublist
      (exploAddr E) := by
    simp only [exploAddr, hf, ite_true, hq, List.map_cons]
    exact (List.Sublist.refl _).append (List.sublist_cons_self _ _)
  refine
    { bdry_forest := I.bdry_forest
      dfr_late := fun h => absurd (hf.symm.trans h) (by decide)
      used_late := fun h => absurd (hf.symm.trans h) (by decide)
      used_dfr := ?_, bdry_unused := I.bdry_unused, cnt_used := I.cnt_used
      acc_root := I.acc_root, queue_root := fun _ q h => I.queue_root hf q (htail q h)
      queue_len := ?_, acc_len := I.acc_len, acc_rule := I.acc_rule
      acc_queue := fun _ a h q h' => I.acc_queue hf a h q (htail q h')
      addr_nodup := I.addr_nodup.sublist hsub
      addr_parent := fun u hu => I.addr_parent u (hsub.subset hu) }
  · intro _ z hz
    rcases List.mem_append.1 hz with hz | hz
    · rcases I.used_dfr hf z hz with h | ⟨q, hqm, rfl⟩
      · exact Or.inl h
      · rw [hq, List.mem_cons] at hqm
        rcases hqm with rfl | h
        · exact Or.inl hyu
        · exact Or.inr ⟨q, h, rfl⟩
    · rw [List.mem_singleton] at hz
      subst hz
      exact Or.inl hyu
  · intro _
    have hlen := I.queue_len hf
    rw [hq, List.pairwise_cons] at hlen
    exact hlen.2

private lemma inv_late (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) (I : ExploInv H E)
    (y : Torus d n) (w : Vtx) (rest : List (Torus d n × Vtx)) (hq : E.queue = (y, w) :: rest)
    (hf : E.forest = false) [DecidablePred E.used] :
    ExploInv H { E with
      conf := (exploT κ E y).1.1, cnt := (exploT κ E y).1.2
      queue := rest ++ ((exploT κ E y).2.filter fun z => decide (E.used z)).map fun z => (z, w)
      bdry := E.bdry ++ (exploT κ E y).2.filter fun z => !decide (E.used z) } := by
  have hyu : E.used y := I.used_late hf (y, w) (by rw [hq]; exact List.mem_cons_self)
  have htail : ∀ q ∈ rest, q ∈ E.queue := fun q h => by rw [hq]; exact List.mem_cons_of_mem _ h
  have no : ∀ {P : Prop}, E.forest = true → P := fun h => absurd (h.symm.trans hf) (by decide)
  have haddr : E.acc.map Prod.snd = exploAddr E := by simp [exploAddr, hf]
  refine
    { bdry_forest := fun h => no h, dfr_late := I.dfr_late, used_late := ?_
      used_dfr := fun h => no h, bdry_unused := ?_, cnt_used := ?_, acc_root := I.acc_root
      queue_root := fun h => no h, queue_len := fun h => no h, acc_len := I.acc_len
      acc_rule := I.acc_rule, acc_queue := fun h => no h, addr_nodup := ?_, addr_parent := ?_ }
  · intro _ q h
    rcases List.mem_append.1 h with h | h
    · exact I.used_late hf q (htail q h)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      have h := of_decide_eq_true (List.mem_filter.1 hz).2
      exact h
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact I.bdry_unused z hz
    · have h := (List.mem_filter.1 hz).2
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h
  · intro x hx
    change (exploT κ E y).1.2 x ≠ 0 at hx
    by_cases h : x = y
    · rw [h]; exact hyu
    · rw [exploT_cnt κ E y x h] at hx
      exact I.cnt_used x hx
  · simpa [exploAddr, hf] using haddr ▸ I.addr_nodup
  · intro u hu
    refine I.addr_parent u ?_
    simpa [exploAddr, hf] using hu

private lemma inv_close (H : ℕ) (E : Exp d n) (I : ExploInv H E) (hq : E.queue = [])
    (hf : E.forest = true) :
    ExploInv H { E with forest := false, queue := E.dfr.map fun y => (y, (0, [])), dfr := [] } := by
  have hsub : (exploAddr { E with
      forest := false, queue := E.dfr.map fun y => (y, (0, [])), dfr := [] }) = exploAddr E := by
    simp [exploAddr, hf, hq]
  refine
    { bdry_forest := fun h => absurd h Bool.false_ne_true, dfr_late := fun _ => rfl
      used_late := ?_, used_dfr := fun h => absurd h Bool.false_ne_true
      bdry_unused := I.bdry_unused, cnt_used := I.cnt_used, acc_root := I.acc_root
      queue_root := fun h => absurd h Bool.false_ne_true
      queue_len := fun h => absurd h Bool.false_ne_true
      acc_len := I.acc_len, acc_rule := I.acc_rule
      acc_queue := fun h => absurd h Bool.false_ne_true
      addr_nodup := hsub ▸ I.addr_nodup, addr_parent := fun u hu => I.addr_parent u (hsub ▸ hu) }
  intro _ q h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
  rcases I.used_dfr hf z hz with h | ⟨q, hqm, _⟩
  · exact h
  · rw [hq] at hqm
    exact absurd hqm List.not_mem_nil

private lemma inv_grow (H : ℕ) (E : Exp d n) (I : ExploInv H E) (hf : E.forest = false)
    [DecidableEq (Torus d n)] :
    ExploInv H { E with
      forest := true
      queue := E.bdry.dedup.mapIdx fun i y => (y, (E.trees + i, []))
      dfr := E.bdry.diff E.bdry.dedup
      bdry := []
      trees := E.trees + E.bdry.dedup.length } := by
  set C := E.bdry.dedup.mapIdx fun i y => (y, ((E.trees + i, []) : Vtx)) with hC
  have hCmem : ∀ q ∈ C, ∃ i < E.bdry.dedup.length, q.2 = (E.trees + i, []) := by
    intro q h
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
    exact ⟨i, hi, rfl⟩
  have hnil : ∀ q ∈ C, q.2.2 = [] := by
    intro q h
    obtain ⟨i, _, e⟩ := hCmem q h
    rw [e]
  have haddr : exploAddr E = E.acc.map Prod.snd := by simp [exploAddr, hf]
  refine
    { bdry_forest := fun _ => rfl, dfr_late := fun h => absurd h.symm Bool.false_ne_true
      used_late := fun h => absurd h.symm Bool.false_ne_true, used_dfr := ?_
      bdry_unused := fun z h => absurd h List.not_mem_nil, cnt_used := I.cnt_used
      acc_root := fun q h => Nat.lt_add_right _ (I.acc_root q h), queue_root := ?_
      queue_len := ?_, acc_len := I.acc_len, acc_rule := I.acc_rule, acc_queue := ?_
      addr_nodup := ?_, addr_parent := ?_ }
  · intro _ z hz
    have h1 : z ∈ E.bdry.dedup := List.mem_dedup.2 (List.diff_subset _ _ hz)
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h1
    exact Or.inr ⟨(z, (E.trees + i, [])), List.mem_mapIdx.2 ⟨i, hi, by rw [e]⟩, rfl⟩
  · intro _ q h
    obtain ⟨i, hi, e⟩ := hCmem q h
    change q.2.1 < E.trees + E.bdry.dedup.length
    rw [e]
    change E.trees + i < E.trees + E.bdry.dedup.length
    omega
  · intro _
    refine List.pairwise_of_forall_mem_list fun a h b h' => ?_
    rw [hnil a h, hnil b h']
    exact ⟨le_rfl, Nat.le_succ _⟩
  · intro _ a h q h' hr
    obtain ⟨i, _, e⟩ := hCmem q h'
    have h1 := I.acc_root a h
    rw [hr, e] at h1
    change E.trees + i < E.trees at h1
    omega
  · have e : C.map Prod.snd = (List.range E.bdry.dedup.length).map
        fun i => ((E.trees + i, []) : Vtx) := by
      refine List.ext_getElem (by simp [hC]) fun i h1 h2 => ?_
      simp [hC]
    change (E.acc.map Prod.snd ++ C.map Prod.snd).Nodup
    rw [List.nodup_append, e]
    refine ⟨haddr ▸ I.addr_nodup, List.Nodup.map (fun i j h => ?_) List.nodup_range, ?_⟩
    · simpa using h
    · rintro u hu v hv rfl
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
      obtain ⟨q, hqm, e'⟩ := List.mem_map.1 hu
      have h1 := I.acc_root q hqm
      rw [e'] at h1
      change E.trees + i < E.trees at h1
      omega
  · intro u hu hne
    change u ∈ E.acc.map Prod.snd ++ C.map Prod.snd at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact I.addr_parent u (haddr ▸ hu) hne
    · obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 hu
      exact absurd (hnil q hqm) hne

open scoped Classical in
lemma exploInv_step (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) (I : ExploInv H E) :
    ExploInv H (Exp.step κ H E) :=
  explo_step_cases κ H E (ExploInv H)
    (fun y w rest hq hf ha => inv_take κ H E I y w rest hq hf ha)
    (fun y w rest hq hf ha => inv_drop H E I y w rest hq hf ha)
    (fun y w rest hq hf => inv_late κ H E I y w rest hq hf)
    (fun hq hf => inv_close H E I hq hf)
    (fun _ _ _ => I)
    (fun _ hf _ => inv_grow H E I hf)

lemma exploInv_run (κ : KEnvV (Torus d n) d) (H : ℕ) (α : Torus d n →₀ ℕ) (k : ℕ) :
    ExploInv H (exploRun κ H α k) := by
  induction k with
  | zero => exact inv_start H α κ.1.1
  | succ k ih =>
    rw [exploRun_succ]
    exact exploInv_step κ H _ ih

end ArwHighDim.Seeded.Lower.LowerCut
