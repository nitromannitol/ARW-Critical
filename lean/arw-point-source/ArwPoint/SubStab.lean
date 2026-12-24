/-
Restriction of a legal list of activated random walk to a smaller set: with the particles that
jump in from outside added at the start, the restricted list is legal and ends in the same states.
Consequently a subdomain, fed with these particles, stabilizes as inside the large set.
-/
import ArwPoint.TupleBalance

open ArwMonotonicity ArwDensity

namespace ArwPoint

variable {d : ℕ}

/-- The letters of `l` outside `Q` are dropped and their jumps into `Q` are added to the initial
particles. The list that remains is legal for `Q` and ends with the same states on `Q`. -/
theorem restrict_run (V Q : Finset (Site d)) (h : Site d → ℕ) (ins : Site d → ℕ → Instr d)
    (l : List (Site d)) (hl : Legal d V (h, ins) l) :
    let h' := fun z => h z + ∑ y ∈ (Finset.univ.image (nbr z)).filter (fun y => y ∉ Q),
      jumpsTo d (h, ins) y z (l.count y)
    Legal d Q (h', ins) (l.filter (· ∈ Q)) ∧
      ∀ z ∈ Q, (runList d (h', ins) (l.filter (· ∈ Q))).1 z = (runList d (h, ins) l).1 z := by
  intro h'
  have hcount : ∀ (m : List (Site d)) y,
      (m.filter (· ∈ Q)).count y = if y ∈ Q then m.count y else 0 := by
    intro m y
    split_ifs with hy
    · exact List.count_filter (by simpa using hy)
    · exact List.count_eq_zero.2 (by simp [hy])
  have hpref : ∀ m, m <+: l → Legal d V (h, ins) m := by
    intro m hm k hk
    have hk' : k < l.length := lt_of_lt_of_le hk hm.length_le
    have e : m[k] = l[k] := hm.getElem hk
    have e' : m.take k = l.take k := by
      conv_lhs => rw [List.prefix_iff_eq_take.1 hm]
      rw [List.take_take, min_eq_left hk.le]
    rw [e, e']
    exact hl k hk'
  -- the count in the restricted run is larger by the arrivals from outside which are still to come
  have key : ∀ m, m <+: l → Legal d Q (h', ins) (m.filter (· ∈ Q)) → ∀ z ∈ Q,
      count ((runList d (h', ins) (m.filter (· ∈ Q))).1 z)
          + ∑ y ∈ (Finset.univ.image (nbr z)).filter (fun y => y ∉ Q),
              jumpsTo d (h, ins) y z (m.count y)
        = count ((runList d (h, ins) m).1 z)
          + ∑ y ∈ (Finset.univ.image (nbr z)).filter (fun y => y ∉ Q),
              jumpsTo d (h, ins) y z (l.count y) := by
    intro m hm hLQ z hz
    have h1 := count_add_jumpsOut Q (h', ins) _ hLQ z
    have h2 := count_add_jumpsOut V (h, ins) m (hpref m hm) z
    have e1 : ∑ y ∈ Finset.univ.image (nbr z),
          jumpsTo d (h', ins) y z ((m.filter (· ∈ Q)).count y)
        = ∑ y ∈ (Finset.univ.image (nbr z)).filter (fun y => y ∈ Q),
            jumpsTo d (h, ins) y z (m.count y) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hcount]
      split_ifs
      · rfl
      · simp [jumpsTo]
    have e2 : jumpsOut d (h', ins) z ((m.filter (· ∈ Q)).count z)
        = jumpsOut d (h, ins) z (m.count z) := by
      rw [hcount, ite_eq_left hz]
      rfl
    have e3 : ((h', ins) : Stacks d).1 z = h z
        + ∑ y ∈ (Finset.univ.image (nbr z)).filter (fun y => y ∉ Q),
          jumpsTo d (h, ins) y z (l.count y) := rfl
    have e4 : ((h, ins) : Stacks d).1 z = h z := rfl
    rw [e1, e2, e3] at h1
    rw [e4, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.image (nbr z))
      (fun y => y ∈ Q)] at h2
    omega
  have hle : ∀ m, m <+: l → Legal d Q (h', ins) (m.filter (· ∈ Q)) → ∀ z ∈ Q,
      count ((runList d (h, ins) m).1 z)
        ≤ count ((runList d (h', ins) (m.filter (· ∈ Q))).1 z) := by
    intro m hm hLQ z hz
    have h1 := key m hm hLQ z hz
    have h2 : ∑ y ∈ (Finset.univ.image (nbr z)).filter (fun y => y ∉ Q),
          jumpsTo d (h, ins) y z (m.count y)
        ≤ ∑ y ∈ (Finset.univ.image (nbr z)).filter (fun y => y ∉ Q),
          jumpsTo d (h, ins) y z (l.count y) :=
      Finset.sum_le_sum fun y _ => jumpsTo_mono (h, ins) y z (hm.sublist.count_le y)
    omega
  have main : ∀ m, m <+: l → Legal d Q (h', ins) (m.filter (· ∈ Q)) ∧
      (∀ z ∈ Q, (runList d (h', ins) (m.filter (· ∈ Q))).1 z = none →
        (runList d (h, ins) m).1 z = none) ∧
      (∀ z ∈ Q, (runList d (h, ins) m).1 z = none →
        (runList d (h', ins) (m.filter (· ∈ Q))).1 z = none ∨
          1 < count ((runList d (h', ins) (m.filter (· ∈ Q))).1 z)) := by
    intro m
    induction m using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨legal_nil _ _, ?_, ?_⟩ <;> intro z _ hz <;> simp [runList] at hz
    | append_singleton m a ih =>
      intro hpre
      have hm : m <+: l := (List.prefix_append m [a]).trans hpre
      obtain ⟨hLQ, h2, h3⟩ := ih hm
      have hstep := (legal_snoc V (h, ins) m a).1 (hpref _ hpre)
      have harr : ∀ o, arrive o ≠ none := fun o => by cases o <;> simp [arrive]
      by_cases haQ : a ∈ Q
      · have hf : (m ++ [a]).filter (· ∈ Q) = m.filter (· ∈ Q) ++ [a] := by simp [haQ]
        obtain ⟨k, hk, hk1⟩ : ∃ k, (runList d (h, ins) m).1 a = some k ∧ 1 ≤ k := by
          have := hstep.2.2
          cases e : (runList d (h, ins) m).1 a with
          | none => simp [e, actives] at this
          | some k =>
            rw [e] at this
            exact ⟨k, rfl, Nat.succ_le_of_lt this⟩
        obtain ⟨k', hk', hkk⟩ :
            ∃ k', (runList d (h', ins) (m.filter (· ∈ Q))).1 a = some k' ∧ k ≤ k' := by
          have h1 := hle m hm hLQ a haQ
          cases e : (runList d (h', ins) (m.filter (· ∈ Q))).1 a with
          | none => simp [h2 a haQ e] at hk
          | some k' => exact ⟨k', rfl, by simpa [e, hk, count] using h1⟩
        have hidx : (runList d (h', ins) (m.filter (· ∈ Q))).2 a
            = (runList d (h, ins) m).2 a := by
          rw [runList_snd, runList_snd, hcount, ite_eq_left haQ]
        rw [hf]
        refine ⟨(legal_snoc Q (h', ins) _ a).2 ⟨hLQ, haQ, ?_⟩, ?_⟩
        · rw [hk']
          exact lt_of_lt_of_le hk1 hkk
        rw [runList_snoc, runList_snoc]
        simp only [toppleAt, hidx]
        cases hi : ins a ((runList d (h, ins) m).2 a) with
        | none =>
          have hs1 : sleepTry (some 1) = none := rfl
          have hsn : ∀ n, n ≠ 1 → sleepTry (some n) = some n := by
            intro n hn
            match n, hn with
            | 0, _ => rfl
            | 1, hn => exact absurd rfl hn
            | n + 2, _ => rfl
          simp only [useInstr, hk, hk']
          constructor
          · intro z hz hn
            by_cases hza : z = a
            · subst hza
              rw [Function.update_self] at hn ⊢
              by_cases e : k' = 1
              · rw [show k = 1 by omega, hs1]
              · simp [hsn k' e] at hn
            · rw [Function.update_of_ne hza] at hn ⊢
              exact h2 z hz hn
          · intro z hz hn
            by_cases hza : z = a
            · subst hza
              rw [Function.update_self] at hn ⊢
              have hk0 : k = 1 := by
                by_contra e
                simp [hsn k e] at hn
              by_cases e : k' = 1
              · exact Or.inl (e ▸ hs1)
              · refine Or.inr ?_
                rw [hsn k' e]
                change 1 < k'
                omega
            · rw [Function.update_of_ne hza] at hn ⊢
              exact h3 z hz hn
        | some p =>
          simp only [useInstr]
          constructor
          · intro z hz hn
            by_cases hzw : z = nbr a p
            · subst hzw
              rw [Function.update_self] at hn
              exact absurd hn (harr _)
            by_cases hza : z = a
            · subst hza
              rw [Function.update_of_ne hzw, Function.update_self] at hn
              cases hn
            rw [Function.update_of_ne hzw, Function.update_of_ne hza] at hn ⊢
            exact h2 z hz hn
          · intro z hz hn
            by_cases hzw : z = nbr a p
            · subst hzw
              rw [Function.update_self] at hn
              exact absurd hn (harr _)
            by_cases hza : z = a
            · subst hza
              rw [Function.update_of_ne hzw, Function.update_self] at hn
              cases hn
            rw [Function.update_of_ne hzw, Function.update_of_ne hza] at hn ⊢
            exact h3 z hz hn
      · have hf : (m ++ [a]).filter (· ∈ Q) = m.filter (· ∈ Q) := by simp [haQ]
        have hne : ∀ z ∈ Q, z ≠ a := fun z hz e => haQ (e ▸ hz)
        have hle' := hle _ hpre (hf ▸ hLQ)
        rw [hf] at hle' ⊢
        refine ⟨hLQ, ?_⟩
        rw [runList_snoc] at hle' ⊢
        simp only [toppleAt] at hle' ⊢
        cases hi : ins a ((runList d (h, ins) m).2 a) with
        | none =>
          simp only [useInstr]
          constructor <;> intro z hz hn
          · rw [Function.update_of_ne (hne z hz)]
            exact h2 z hz hn
          · rw [Function.update_of_ne (hne z hz)] at hn
            exact h3 z hz hn
        | some p =>
          simp only [hi, useInstr] at hle' ⊢
          constructor
          · intro z hz hn
            by_cases hzw : z = nbr a p
            · subst hzw
              have h1 := hle' _ hz
              rw [Function.update_self, Function.update_of_ne (hne _ hz), h2 _ hz hn, hn] at h1
              simp [arrive, count] at h1
            rw [Function.update_of_ne hzw, Function.update_of_ne (hne z hz)]
            exact h2 z hz hn
          · intro z hz hn
            by_cases hzw : z = nbr a p
            · subst hzw
              rw [Function.update_self] at hn
              exact absurd hn (harr _)
            rw [Function.update_of_ne hzw, Function.update_of_ne (hne z hz)] at hn
            exact h3 z hz hn
  obtain ⟨hLQ, h2, h3⟩ := main l (List.prefix_refl l)
  refine ⟨hLQ, fun z hz => ?_⟩
  have h1 := key l (List.prefix_refl l) hLQ z hz
  have hc := Nat.add_right_cancel h1
  cases e : (runList d (h, ins) l).1 z with
  | none =>
    rcases h3 z hz e with h4 | h4
    · exact h4
    · rw [hc, e] at h4
      exact absurd h4 (lt_irrefl 1)
  | some k =>
    cases e' : (runList d (h', ins) (l.filter (· ∈ Q))).1 z with
    | none => simp [h2 z hz e'] at e
    | some k' =>
      rw [e, e'] at hc
      exact congrArg some hc

theorem SubStab_holds : SubStab := by
  intro d _ lam V Q hQV h ins hfin u h' x hx
  obtain ⟨l, hl, hs⟩ := exists_stable_list V (h, ins) hfin
  have hu : ∀ y, u y = jumpsOut d (h, ins) y (l.count y) := fun y => by
    change ((arwModel d lam).jumps V h ins y).toNat = _
    rw [jumps_of_stable lam V h ins l hl hs, ENat.toNat_natCast]
  have hh : h' = fun z => h z + ∑ y ∈ (Finset.univ.image (nbr z)).filter (fun y => y ∉ Q),
      jumpsTo d (h, ins) y z (l.count y) := by
    funext z
    change h z + _ = h z + _
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    change ((Finset.range (u y)).filter fun k => nbr y (thin d ins y k) = z).card = _
    rw [hu]
    exact card_filter_thin (h, ins) y (fun p => nbr y p = z) (l.count y)
  obtain ⟨hLQ, heq⟩ := restrict_run V Q h ins l hl
  rw [← hh] at hLQ heq
  have hsQ : ∀ y ∈ Q, actives ((runList d (h', ins) (l.filter (· ∈ Q))).1 y) = 0 := fun y hy => by
    rw [heq y hy]
    exact hs y (hQV hy)
  constructor
  · rw [jumps_of_stable lam Q h' ins _ hLQ hsQ, jumps_of_stable lam V h ins l hl hs,
      List.count_filter (by simpa using hx)]
    rfl
  · change finalOcc d Q (h', ins) x = finalOcc d V (h, ins) x
    rw [finalOcc_eq_of_stable Q _ _ hLQ hsQ x hx,
      finalOcc_eq_of_stable V _ _ hl hs x (hQV hx), heq x hx]

end ArwPoint
