/-
Lemma 7, from level `n` to level `n + 1`: a trial of level `n + 1` reads only marks of its box, and
hands up distinct long jumps of its box.
-/
import LongRange.ShortPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

namespace LocalUpPiece

variable {d : ℕ}

/-- What every jump in a list of the exploration of a box of level `n + 1` satisfies. -/
def Jump (sc : Scale) (ξ : Marks d) (n : ℕ) (e : Site d) (q : Site d × ℕ) : Prop :=
  sigma ξ q.1 q.2 = false ∧ boxAt d sc (n + 1) q.1 = boxAt d sc (n + 1) e ∧
    offset d sc (n + 1) q.1 ∈ wBox d sc (n + 1) ∧
    ∀ i, 1 ≤ i → i ≤ n → cat ξ i q = 1 ∧ offset d sc i q.1 ∈ wBox d sc i

/-- The lists of the processed boxes `D` and of the waiting ones have no jump twice, and each of
their jumps is in a tried box. -/
def Lists (sc : Scale) (ξ : Marks d) (n : ℕ) (e : Site d) (D : List (List (Site d × ℕ)))
    (t : List (Site d) × List (List (Site d × ℕ))) : Prop :=
  (D ++ t.2).flatten.Nodup ∧
    ∀ L ∈ D ++ t.2, ∀ q ∈ L, Jump sc ξ n e q ∧ boxAt d sc n q.1 ∈ t.1

theorem box_succ (sc : Scale) {n : ℕ} {x y : Site d} (h : boxAt d sc n x = boxAt d sc n y) :
    boxAt d sc (n + 1) x = boxAt d sc (n + 1) y := by
  simp only [boxAt, h]

theorem entrance_congr (sc : Scale) (ξ ξ' : Marks d) (q : Site d × ℕ) (n : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ n → zz ξ' i q = zz ξ i q) (y : Site d) :
    entrance d sc ξ' q n y = entrance d sc ξ q n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    simp only [entrance]
    rw [h (n + 1) (by omega) le_rfl]
    exact ih (fun i h1 h2 => h i h1 (by omega)) _

/-! ## The tried list only grows -/

theorem subset_useJump (sc : Scale) (ξ : Marks d) (n : ℕ)
    (child : Site d → Option (List (Site d × ℕ)))
    (t : List (Site d) × List (List (Site d × ℕ))) (q : Site d × ℕ) :
    t.1 ⊆ (useJump sc ξ n child t q).1 := by
  unfold useJump
  dsimp only
  split_ifs
  · exact List.Subset.refl _
  · exact List.subset_cons_self _ _
  · exact List.Subset.refl _

theorem subset_foldl (sc : Scale) (ξ : Marks d) (n : ℕ)
    (child : Site d → Option (List (Site d × ℕ))) (l : List (Site d × ℕ))
    (t : List (Site d) × List (List (Site d × ℕ))) :
    t.1 ⊆ (l.foldl (useJump sc ξ n child) t).1 := by
  induction l generalizing t with
  | nil => exact List.Subset.refl _
  | cons q l ih =>
    exact List.Subset.trans (subset_useJump sc ξ n child t q) (ih _)

theorem subset_stepUp (sc : Scale) (ξ : Marks d) (n : ℕ)
    (child : Site d → Option (List (Site d × ℕ))) (s : StateUp d) :
    s.tried ⊆ (stepUp sc ξ n child s).tried := by
  unfold stepUp
  split_ifs
  swap
  · exact List.Subset.refl _
  rcases s.queue with _ | ⟨L, rest⟩
  · exact List.Subset.refl _
  · exact subset_foldl sc ξ n child (L.take sc.k) (s.tried, rest)

theorem subset_iterate (sc : Scale) (ξ : Marks d) (n : ℕ)
    (child : Site d → Option (List (Site d × ℕ))) (s : StateUp d) (T : ℕ) :
    s.tried ⊆ ((stepUp sc ξ n child)^[T] s).tried := by
  induction T generalizing s with
  | zero => exact List.Subset.refl _
  | succ T ih =>
    rw [Function.iterate_succ_apply]
    exact List.Subset.trans (subset_stepUp sc ξ n child s) (ih _)

theorem mem_tried_runUp (sc : Scale) (ξ : Marks d) (n : ℕ)
    (child : Site d → Option (List (Site d × ℕ))) (e : Site d) (L₀ : List (Site d × ℕ)) :
    boxAt d sc n e ∈ (runUp sc ξ n child e L₀).tried := by
  unfold runUp
  dsimp only
  exact subset_iterate sc ξ n child _ _
    (subset_foldl sc ξ n child _ ([boxAt d sc n e], []) (List.mem_singleton_self _))

/-! ## Two runs which read the same marks -/

section Run

variable (sc : Scale) (ξ ξ' : Marks d) (n : ℕ) (e : Site d)
  (child child' : Site d → Option (List (Site d × ℕ))) (T : List (Site d))
  (hag : ∀ q : Site d × ℕ, boxAt d sc (n + 1) q.1 = boxAt d sc (n + 1) e →
    cat ξ' (n + 1) q = cat ξ (n + 1) q ∧ vv ξ' (n + 1) q = vv ξ (n + 1) q ∧
      ∀ i, 1 ≤ i → i ≤ n → zz ξ' i q = zz ξ i q)
  (hchild : ∀ (q : Site d × ℕ) (I : Site d), I ∈ T →
    child' (entrance d sc ξ q n I) = child (entrance d sc ξ q n I) ∧
      ∀ out, child (entrance d sc ξ q n I) = some out →
        out.Nodup ∧ ∀ p ∈ out, Jump sc ξ n e p ∧ boxAt d sc n p.1 = I)

include hag hchild

theorem use_fact (D : List (List (Site d × ℕ)))
    (t : List (Site d) × List (List (Site d × ℕ))) (q : Site d × ℕ)
    (hT : (useJump sc ξ n child t q).1 ⊆ T)
    (hq : boxAt d sc (n + 1) q.1 = boxAt d sc (n + 1) e) (hL : Lists sc ξ n e D t) :
    Lists sc ξ n e D (useJump sc ξ n child t q) ∧
      useJump sc ξ' n child' t q = useJump sc ξ n child t q := by
  obtain ⟨hc, hv, hz⟩ := hag q hq
  unfold useJump at hT ⊢
  dsimp only at hT ⊢
  rw [hc, hv]
  by_cases h0 : cat ξ (n + 1) q = 0
  swap
  · rw [ite_eq_right h0, ite_eq_right h0]
    exact ⟨hL, rfl⟩
  rw [ite_eq_left h0] at hT ⊢
  rw [ite_eq_left h0]
  set I := boxAt d sc n q.1 + vv ξ (n + 1) q
  by_cases hI : I ∈ t.1
  · rw [ite_eq_left hI, ite_eq_left hI]
    exact ⟨hL, rfl⟩
  rw [ite_eq_right hI] at hT ⊢
  rw [ite_eq_right hI]
  have hIT : I ∈ T := hT List.mem_cons_self
  obtain ⟨heq, hout⟩ := hchild q I hIT
  rw [entrance_congr sc ξ ξ' q n hz I, heq]
  refine ⟨?_, rfl⟩
  have hnew : ∀ L ∈ (child (entrance d sc ξ q n I)).toList,
      L.Nodup ∧ ∀ p ∈ L, Jump sc ξ n e p ∧ boxAt d sc n p.1 = I := fun L hL' =>
    hout L (Option.mem_def.1 (Option.mem_toList.1 hL'))
  refine ⟨?_, fun L hL' p hp => ?_⟩
  · show (D ++ (t.2 ++ (child (entrance d sc ξ q n I)).toList)).flatten.Nodup
    rw [← List.append_assoc, List.flatten_append]
    refine List.nodup_append.2 ⟨hL.1, ?_, fun a ha b hb hab => ?_⟩
    · cases h : child (entrance d sc ξ q n I) with
      | none => simp
      | some out => simpa using (hout out h).1
    · obtain ⟨La, hLa, haL⟩ := List.mem_flatten.1 ha
      obtain ⟨Lb, hLb, hbL⟩ := List.mem_flatten.1 hb
      have h1 := (hL.2 La hLa a haL).2
      rw [hab, ((hnew Lb hLb).2 b hbL).2] at h1
      exact hI h1
  · change L ∈ D ++ (t.2 ++ (child (entrance d sc ξ q n I)).toList) at hL'
    rw [← List.append_assoc, List.mem_append] at hL'
    rcases hL' with hL' | hL'
    · exact ⟨(hL.2 L hL' p hp).1, List.mem_cons_of_mem _ (hL.2 L hL' p hp).2⟩
    · have h := (hnew L hL').2 p hp
      exact ⟨h.1, by rw [h.2]; exact List.mem_cons_self⟩

theorem foldl_fact (D : List (List (Site d × ℕ))) (l : List (Site d × ℕ))
    (hl : ∀ q ∈ l, boxAt d sc (n + 1) q.1 = boxAt d sc (n + 1) e)
    (t : List (Site d) × List (List (Site d × ℕ)))
    (hT : (l.foldl (useJump sc ξ n child) t).1 ⊆ T) (hL : Lists sc ξ n e D t) :
    Lists sc ξ n e D (l.foldl (useJump sc ξ n child) t) ∧
      l.foldl (useJump sc ξ' n child') t = l.foldl (useJump sc ξ n child) t := by
  induction l generalizing t with
  | nil => exact ⟨hL, rfl⟩
  | cons q l ih =>
    rw [List.foldl_cons] at hT
    obtain ⟨h1, h2⟩ := use_fact sc ξ ξ' n e child child' T hag hchild D t q
      (List.Subset.trans (subset_foldl sc ξ n child l _) hT) (hl q List.mem_cons_self) hL
    rw [List.foldl_cons, List.foldl_cons, h2]
    exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) _ hT h1

theorem step_fact (s : StateUp d) (hT : (stepUp sc ξ n child s).tried ⊆ T)
    (hL : Lists sc ξ n e s.done (s.tried, s.queue)) :
    Lists sc ξ n e (stepUp sc ξ n child s).done
        ((stepUp sc ξ n child s).tried, (stepUp sc ξ n child s).queue) ∧
      stepUp sc ξ' n child' s = stepUp sc ξ n child s := by
  unfold stepUp at hT ⊢
  by_cases hlt : s.done.length < kn sc (n + 1)
  swap
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    exact ⟨hL, rfl⟩
  rw [ite_eq_left hlt] at hT ⊢
  rw [ite_eq_left hlt]
  rcases hq : s.queue with _ | ⟨L, rest⟩
  · exact ⟨hL, rfl⟩
  rw [hq] at hT hL
  dsimp only at hT ⊢
  have hmove : Lists sc ξ n e (s.done ++ [L]) (s.tried, rest) := by
    unfold Lists at hL ⊢
    simpa only [List.append_assoc, List.singleton_append] using hL
  have hjumps : ∀ q ∈ L.take sc.k, boxAt d sc (n + 1) q.1 = boxAt d sc (n + 1) e :=
    fun q hq' => (hL.2 L (List.mem_append_right _ List.mem_cons_self) q
      (List.mem_of_mem_take hq')).1.2.1
  obtain ⟨h1, h2⟩ := foldl_fact sc ξ ξ' n e child child' T hag hchild _ _ hjumps _ hT hmove
  rw [h2]
  exact ⟨h1, rfl⟩

theorem iterate_fact (m : ℕ) (s : StateUp d) (hT : ((stepUp sc ξ n child)^[m] s).tried ⊆ T)
    (hL : Lists sc ξ n e s.done (s.tried, s.queue)) :
    Lists sc ξ n e ((stepUp sc ξ n child)^[m] s).done
        (((stepUp sc ξ n child)^[m] s).tried, ((stepUp sc ξ n child)^[m] s).queue) ∧
      (stepUp sc ξ' n child')^[m] s = (stepUp sc ξ n child)^[m] s := by
  induction m generalizing s with
  | zero => exact ⟨hL, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hT
    obtain ⟨h1, h2⟩ := step_fact sc ξ ξ' n e child child' T hag hchild s
      (List.Subset.trans (subset_iterate sc ξ n child _ m) hT) hL
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h2]
    exact ih _ hT h1

theorem run_fact (L₀ : List (Site d × ℕ)) (hT : (runUp sc ξ n child e L₀).tried ⊆ T)
    (hnd : L₀.Nodup) (h₀ : ∀ p ∈ L₀, Jump sc ξ n e p ∧ boxAt d sc n p.1 = boxAt d sc n e) :
    Lists sc ξ n e (runUp sc ξ n child e L₀).done
        ((runUp sc ξ n child e L₀).tried, (runUp sc ξ n child e L₀).queue) ∧
      runUp sc ξ' n child' e L₀ = runUp sc ξ n child e L₀ := by
  unfold runUp at hT ⊢
  dsimp only at hT ⊢
  have hstart : Lists sc ξ n e [L₀] ([boxAt d sc n e], []) := by
    refine ⟨by simpa using hnd, fun L hL p hp => ?_⟩
    have : L = L₀ := by simpa using hL
    subst this
    exact ⟨(h₀ p hp).1, List.mem_singleton.2 (h₀ p hp).2⟩
  have hsub := List.Subset.trans (subset_iterate sc ξ n child _ _) hT
  obtain ⟨h1, h2⟩ := foldl_fact sc ξ ξ' n e child child' T hag hchild [L₀]
    (L₀.take (rootUse d sc n)) (fun q hq => (h₀ q (List.mem_of_mem_take hq)).1.2.1) _ hsub hstart
  rw [h2]
  exact iterate_fact sc ξ ξ' n e child child' T hag hchild _ _ hT h1

end Run

theorem flatMap_drop_sublist {β : Type} (k : ℕ) (l : List (List β)) :
    (l.flatMap fun L => L.drop k).Sublist l.flatten := by
  induction l with
  | nil => simp
  | cons L l ih =>
    rw [List.flatMap_cons, List.flatten_cons]
    exact (List.drop_sublist k L).append ih

end LocalUpPiece

open LocalUpPiece in
theorem LocalUpPiece_holds : LocalUpPiece := by
  intro hent hconf d lam c₀ C₀ α hS n hn hloc e he ξ hgood
  have hconf' := hconf hent d lam c₀ C₀ α hS n hn hloc e he ξ hgood
  generalize scaleOf d lam c₀ α = sc at hloc he hgood hconf' ⊢
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hen : Central d sc (m + 1) e := fun i h1 h2 => he i h1 (by omega)
  have htr : ∀ η : Marks d, trial d sc η (m + 2) e
      = (trial d sc η (m + 1) e).bind fun L₀ =>
        if (runUp sc η (m + 1) (trial d sc η (m + 1)) e L₀).done.length = kn sc (m + 2) ∧
            mOut d sc (m + 2)
              ≤ (longUp sc η (m + 1) (runUp sc η (m + 1) (trial d sc η (m + 1)) e L₀)).length
        then some ((longUp sc η (m + 1)
          (runUp sc η (m + 1) (trial d sc η (m + 1)) e L₀)).take (mOut d sc (m + 2)))
        else none := fun η => rfl
  have hz : ∀ (q : Site d × ℕ) (i : ℕ), 1 ≤ i → i ≤ m + 1 → zz ξ i q ∈ zBox d sc i :=
    fun q i hi _ => (((hgood q.1).2 q.2).2 i hi).1
  -- what the root trial hands up, and the boxes which the run of `ξ` tries
  have key : ∀ (L₀ : List (Site d × ℕ)), trial d sc ξ (m + 1) e = some L₀ →
      ∀ (ξ' : Marks d) (child' : Site d → Option (List (Site d × ℕ))),
      (∀ q : Site d × ℕ, boxAt d sc (m + 2) q.1 = boxAt d sc (m + 2) e →
        cat ξ' (m + 2) q = cat ξ (m + 2) q ∧ vv ξ' (m + 2) q = vv ξ (m + 2) q ∧
          ∀ i, 1 ≤ i → i ≤ m + 1 → zz ξ' i q = zz ξ i q) →
      (∀ (q : Site d × ℕ) (I : Site d),
        I ∈ (runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀).tried →
        child' (entrance d sc ξ q (m + 1) I)
          = trial d sc ξ (m + 1) (entrance d sc ξ q (m + 1) I)) →
      LocalUpPiece.Lists sc ξ (m + 1) e
          (runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀).done
          ((runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀).tried,
            (runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀).queue) ∧
        runUp sc ξ' (m + 1) child' e L₀
          = runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀ := by
    intro L₀ hL₀ ξ' child' hag hc
    have hfar := hconf' L₀ hL₀
    obtain ⟨-, hnd, hp⟩ := (hloc e hen ξ hgood).2 L₀ hL₀
    refine run_fact sc ξ ξ' (m + 1) e (trial d sc ξ (m + 1)) child'
      (runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀).tried hag (fun q I hI => ?_) L₀
      (List.Subset.refl _) hnd (fun p hp' => ?_)
    · refine ⟨hc q I hI, fun out hout => ?_⟩
      obtain ⟨hbox, hoff⟩ := (hent d sc ξ q (m + 1) I).1 (hz q)
      have hcen : Central d sc (m + 1) (entrance d sc ξ q (m + 1) I) := fun i h1 h2 => by
        rw [hoff i h1 h2]; exact hz q i h1 h2
      obtain ⟨-, hnd', hp'⟩ := (hloc _ hcen ξ hgood).2 out hout
      refine ⟨hnd', fun p hpo => ?_⟩
      have h := hp' p hpo
      have hb : boxAt d sc (m + 1) p.1 = I := h.2.1.trans hbox
      have hf := hfar I hI p.1 hb
      exact ⟨⟨h.1, hf.1, hf.2, h.2.2⟩, hb⟩
    · have h := hp p hp'
      have hf := hfar _ (mem_tried_runUp sc ξ (m + 1) _ e L₀) p.1 h.2.1
      exact ⟨⟨h.1, hf.1, hf.2, h.2.2⟩, h.2.1⟩
  refine ⟨fun ξ' hag => ?_, fun out hout => ?_⟩
  · -- the trial reads only marks of its box
    have h0 : trial d sc ξ' (m + 1) e = trial d sc ξ (m + 1) e := by
      refine (hloc e hen ξ hgood).1 ξ' fun x hx => ?_
      obtain ⟨h1, h2⟩ := hag x (box_succ sc hx)
      exact ⟨h1, fun j => ⟨(h2 j).1, fun i hi hi' => (h2 j).2 i hi (by omega)⟩⟩
    rw [htr ξ', htr ξ, h0]
    cases hL₀ : trial d sc ξ (m + 1) e with
    | none => rfl
    | some L₀ =>
      have hag' : ∀ q : Site d × ℕ, boxAt d sc (m + 2) q.1 = boxAt d sc (m + 2) e →
          cat ξ' (m + 2) q = cat ξ (m + 2) q ∧ vv ξ' (m + 2) q = vv ξ (m + 2) q ∧
            ∀ i, 1 ≤ i → i ≤ m + 1 → zz ξ' i q = zz ξ i q := by
        intro q hq
        have h := (hag q.1 hq).2 q.2
        have htop := h.2 (m + 2) (by omega) le_rfl
        exact ⟨htop.1, htop.2.1, fun i hi hi' => (h.2 i hi (by omega)).2.2⟩
      have hchild' : ∀ (q : Site d × ℕ) (I : Site d),
          I ∈ (runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀).tried →
          trial d sc ξ' (m + 1) (entrance d sc ξ q (m + 1) I)
            = trial d sc ξ (m + 1) (entrance d sc ξ q (m + 1) I) := by
        intro q I hI
        obtain ⟨hbox, hoff⟩ := (hent d sc ξ q (m + 1) I).1 (hz q)
        have hcen : Central d sc (m + 1) (entrance d sc ξ q (m + 1) I) := fun i h1 h2 => by
          rw [hoff i h1 h2]; exact hz q i h1 h2
        refine (hloc _ hcen ξ hgood).1 ξ' fun x hx => ?_
        obtain ⟨h1, h2⟩ := hag x (hconf' L₀ hL₀ I hI x (hx.trans hbox)).1
        exact ⟨h1, fun j => ⟨(h2 j).1, fun i hi hi' => (h2 j).2 i hi (by omega)⟩⟩
      obtain ⟨hlists, hrun⟩ := key L₀ hL₀ ξ' (trial d sc ξ' (m + 1)) hag' hchild'
      have hlong : longUp sc ξ' (m + 1) (runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀)
          = longUp sc ξ (m + 1) (runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀) := by
        unfold longUp
        refine List.filter_congr fun p hp => ?_
        obtain ⟨L, hL, hpL⟩ := List.mem_flatMap.1 hp
        have hj := (hlists.2 L (List.mem_append_left _ hL) p (List.mem_of_mem_drop hpL)).1
        show decide (cat ξ' (m + 1 + 1) p = 1) = decide (cat ξ (m + 1 + 1) p = 1)
        rw [(hag' p hj.2.1).1]
      simp only [Option.bind_some, hrun, hlong]
  · -- what a successful trial hands up
    rw [htr ξ] at hout
    obtain ⟨L₀, hL₀, hout⟩ := Option.bind_eq_some_iff.1 hout
    obtain ⟨hlists, -⟩ := key L₀ hL₀ ξ (trial d sc ξ (m + 1)) (fun _ _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩)
      (fun _ _ _ => rfl)
    split_ifs at hout with h
    obtain rfl := Option.some.inj hout
    have hsub : (longUp sc ξ (m + 1) (runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀)).Sublist
        ((runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀).done
          ++ (runUp sc ξ (m + 1) (trial d sc ξ (m + 1)) e L₀).queue).flatten := by
      rw [List.flatten_append]
      exact (List.filter_sublist.trans (flatMap_drop_sublist _ _)).trans
        (List.sublist_append_left _ _)
    refine ⟨List.length_take_of_le h.2,
      hlists.1.sublist ((List.take_sublist _ _).trans hsub), fun q hq => ?_⟩
    have hq' := List.mem_of_mem_take hq
    unfold longUp at hq'
    obtain ⟨hmem, hcat⟩ := List.mem_filter.1 hq'
    obtain ⟨L, hL, hqL⟩ := List.mem_flatMap.1 hmem
    have hj := (hlists.2 L (List.mem_append_left _ hL) q (List.mem_of_mem_drop hqL)).1
    refine ⟨hj.1, hj.2.1, fun i hi hi' => ?_⟩
    rcases Nat.lt_or_ge i (m + 2) with hlt | hge
    · exact hj.2.2.2 i hi (by omega)
    · obtain rfl : i = m + 2 := by omega
      exact ⟨of_decide_eq_true hcat, hj.2.2.1⟩

end Short
end ArwLongrange
