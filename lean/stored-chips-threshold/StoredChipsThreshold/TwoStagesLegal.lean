import StoredChipsThreshold.RequiredJumps
import StoredChipsThreshold.Claims

/-!
`TwoStagesLegal`. If the first stage fills every site, then the list of the jumps of the first stage
followed by the list of the jumps of the second is legal for the heights `b`, and the jump counts
are the jumps of both stages, the excess `B - b_x(l_x)`, and the jumps of the run that goes on from
there. No list is used for the second claim: it rests on the jump counts being the least fixed
point, so the counts may be infinite after the two stages.
-/

open ArwMonotonicity ArwDensity ArwStacks

namespace HeightStacks.Threshold

open TwoStage

/-! ### The claim -/

theorem twoStagesLegal_holds : LegalWithStoredParticles → TwoStagesLegal := by
  intro legalWithStoredParticles d _ V B b h e hb hF
  have hFj := first_jumps hF
  have hFull : ∀ x ∈ V, firstJ B V h e x + B = h x / 2 + deliver V e (firstJ B V h e) x :=
    fun x hx => first_count hF hx
  refine ⟨fun l₁ l₂ h1 hc h2 => ?_, fun hS => ?_⟩
  · have h1' : LegalList V h e b l₁ :=
      legalWithStoredParticles d V B b _ h e l₁ hb (fun y => Nat.div_le_self _ _) h1
    intro k hk
    by_cases hk1 : k < l₁.length
    · rw [List.getElem_append_left hk1, List.take_append_of_le_length hk1.le]
      exact h1' k hk1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk1)
      have hj : j < l₂.length := by
        rw [List.length_append] at hk
        omega
      have hg : (l₁ ++ l₂)[l₁.length + j] = l₂[j] := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have ht : (l₁ ++ l₂).take (l₁.length + j) = l₁ ++ l₂.take j := List.take_length_add_append ..
      obtain ⟨hv, hlt⟩ := h2 j hj
      rw [hg, ht]
      refine ⟨hv, ?_⟩
      have hcount : (fun y => (l₁ ++ l₂.take j).count y)
          = fun y => firstJ B V h e y + (l₂.take j).count y := by
        funext y
        rw [List.count_append, hc y]
      have hx : (l₁ ++ l₂.take j).count l₂[j] = firstJ B V h e l₂[j] + (l₂.take j).count l₂[j] :=
        congrFun hcount _
      rw [hcount, hx, deliver_add]
      simp only [needed_store] at hlt
      have h3 := needed_add_height (hb l₂[j]).1 (hb l₂[j]).2
        (h l₂[j] + (deliver V e (firstJ B V h e) l₂[j]
          + deliver V (after e (firstJ B V h e)) (fun y => (l₂.take j).count y) l₂[j]))
      have h4 := (b l₂[j] (h l₂[j] + (deliver V e (firstJ B V h e) l₂[j]
          + deliver V (after e (firstJ B V h e)) (fun y => (l₂.take j).count y) l₂[j]))).is_le
      have h6 := hFull _ hv
      omega
  · intro x
    obtain ⟨s, hs⟩ : ∃ s : Site d → ℕ, s = fun y => (secondVisits B V h e y).toNat := ⟨_, rfl⟩
    have hSj : jumps V (fun y => (h y + 1) / 2) (after e (firstJ B V h e)) (fun _ => store 0)
        = fun y => (s y : ℕ∞) := by
      rw [hs]
      exact second_jumps hS
    have hJ : bothJ B V h e = fun y => firstJ B V h e y + s y := by
      rw [hs]
      rfl
    have hAJ : ∀ y ∈ V, bothA B V h e y = h y + deliver V e (bothJ B V h e) y :=
      fun y hy => ite_eq_left hy
    have hAB : ∀ y ∈ V, bothA B V h e y = bothJ B V h e y + B :=
      fun y hy => bothA_eq hF hS hy
    have hE : ∀ y ∈ V, needed (b y) (bothA B V h e y)
        = bothJ B V h e y + excess V (after b (bothA B V h e)) y := by
      intro y hy
      have h1 := needed_add_height (hb y).1 (hb y).2 (bothA B V h e y)
      have h2 := (b y (bothA B V h e y)).is_le
      have h3 : excess V (after b (bothA B V h e)) y = B - (b y (bothA B V h e y) : ℕ) :=
        ite_eq_left hy
      have h4 := hAB y hy
      omega
    have hJ0 : ∀ y ∉ V, bothJ B V h e y + excess V (after b (bothA B V h e)) y = 0 := by
      intro y hy
      have h1 : firstJ B V h e y = 0 := by
        have := congrFun hFj y
        rw [jumps_of_notMem _ _ _ _ hy] at this
        exact_mod_cast this.symm
      have h2 : s y = 0 := by
        have := congrFun hSj y
        rw [jumps_of_notMem _ _ _ _ hy] at this
        exact_mod_cast this.symm
      have h3 : excess V (after b (bothA B V h e)) y = 0 := ite_eq_right hy
      rw [hJ, h3]
      change firstJ B V h e y + s y + 0 = 0
      omega
    -- the equation of the run that goes on, and the whole run
    have key : ∀ r : Site d → ℕ∞,
        required V h e b (fun y => ((bothJ B V h e y
            + excess V (after b (bothA B V h e)) y : ℕ) : ℕ∞) + r y)
          = fun y => ((bothJ B V h e y + excess V (after b (bothA B V h e)) y : ℕ) : ℕ∞)
            + required V (deliver V (after e (bothJ B V h e)) (excess V (after b (bothA B V h e))))
              (after (after e (bothJ B V h e)) (excess V (after b (bothA B V h e))))
              (after b (bothA B V h e)) r y := by
      intro r
      funext y
      by_cases hy : y ∈ V
      · rw [required_of_mem hy, required_of_mem hy]
        have hsum : ∑ z ∈ V, upto (sentTo e z y) (((bothJ B V h e z
              + excess V (after b (bothA B V h e)) z : ℕ) : ℕ∞) + r z)
            = (deliver V e (bothJ B V h e) y : ℕ∞)
              + ((deliver V (after e (bothJ B V h e)) (excess V (after b (bothA B V h e))) y : ℕ∞)
                + ∑ z ∈ V, upto (sentTo (after (after e (bothJ B V h e))
                    (excess V (after b (bothA B V h e)))) z y) (r z)) := by
          simp only [Nat.cast_add, add_assoc]
          rw [sum_upto_add, sum_upto_add]
        have ha : (h y : ℕ∞) + ∑ z ∈ V, upto (sentTo e z y) (((bothJ B V h e z
              + excess V (after b (bothA B V h e)) z : ℕ) : ℕ∞) + r z)
            = (bothA B V h e y : ℕ∞)
              + ((deliver V (after e (bothJ B V h e)) (excess V (after b (bothA B V h e))) y : ℕ∞)
                + ∑ z ∈ V, upto (sentTo (after (after e (bothJ B V h e))
                    (excess V (after b (bothA B V h e)))) z y) (r z)) := by
          rw [hsum, hAJ y hy, Nat.cast_add, add_assoc]
        rw [ha, upto_shift (needed_mono (b y)) (needed_add (b y) _), hE y hy]
        rfl
      · rw [required_of_notMem hy, required_of_notMem hy, hJ0 y hy, Nat.cast_zero, add_zero]
    have hfix := required_jumps V h e b
    have hFU : ∀ y, (firstJ B V h e y : ℕ∞) ≤ jumps V h e b y := by
      have h1 : jumps V (fun y => h y / 2) e (fun _ => store B) ≤ jumps V h e b := by
        refine jumps_le _ _ _ _ fun y => ?_
        by_cases hy : y ∈ V
        · conv_rhs => rw [← hfix]
          rw [required_of_mem hy, required_of_mem hy]
          refine upto_le fun n hn => le_trans (b := (needed (b y) n : ℕ∞)) ?_
            (le_upto (hn.trans (add_le_add (Nat.cast_le.2 (Nat.div_le_self _ _)) le_rfl)))
          have h2 := needed_add_height (hb y).1 (hb y).2 n
          have h3 := (b y n).is_le
          rw [needed_store, Nat.cast_le]
          omega
        · rw [required_of_notMem hy]
          exact bot_le
      intro y
      have h2 := h1 y
      rwa [hFj] at h2
    have hsU : ∀ y, (s y : ℕ∞) ≤ jumps V h e b y - firstJ B V h e y := by
      have h1 : jumps V (fun y => (h y + 1) / 2) (after e (firstJ B V h e)) (fun _ => store 0)
          ≤ fun y => jumps V h e b y - firstJ B V h e y := by
        refine jumps_le _ _ _ _ fun y => ?_
        by_cases hy : y ∈ V
        · rw [required_of_mem hy]
          refine upto_le fun n hn => ?_
          rw [needed_store, Nat.sub_zero]
          refine (ENat.addLECancellable_of_ne_top
            (ENat.natCast_ne_top (firstJ B V h e y))).le_tsub_of_add_le_left ?_
          have hm : ((firstJ B V h e y + B + n : ℕ) : ℕ∞)
              ≤ (h y : ℕ∞) + ∑ z ∈ V, upto (sentTo e z y) (jumps V h e b z) := by
            have h2 : ∑ z ∈ V, upto (sentTo e z y) (jumps V h e b z)
                = (deliver V e (firstJ B V h e) y : ℕ∞)
                  + ∑ z ∈ V, upto (sentTo (after e (firstJ B V h e)) z y)
                    (jumps V h e b z - firstJ B V h e z) := by
              rw [← sum_upto_add]
              exact Finset.sum_congr rfl fun z _ => by rw [add_tsub_cancel_of_le (hFU z)]
            have h3 : h y = h y / 2 + (h y + 1) / 2 := by omega
            rw [h2, hFull y hy]
            conv_rhs => rw [h3]
            simp only [Nat.cast_add]
            refine (add_le_add le_rfl hn).trans (le_of_eq ?_)
            simp only [add_assoc, add_left_comm]
          have h4 : firstJ B V h e y + n ≤ needed (b y) (firstJ B V h e y + B + n) := by
            have legalWithStoredParticles := needed_add_height (hb y).1 (hb y).2
              (firstJ B V h e y + B + n)
            have h6 := (b y (firstJ B V h e y + B + n)).is_le
            omega
          rw [← Nat.cast_add]
          refine (Nat.cast_le.2 h4).trans ?_
          conv_rhs => rw [← hfix]
          rw [required_of_mem hy]
          exact le_upto hm
        · rw [required_of_notMem hy]
          exact bot_le
      intro y
      have h2 := h1 y
      rwa [hSj] at h2
    have hJU : (fun y => (bothJ B V h e y : ℕ∞)) ≤ jumps V h e b := by
      intro y
      change (bothJ B V h e y : ℕ∞) ≤ jumps V h e b y
      rw [hJ, Nat.cast_add, ← add_tsub_cancel_of_le (hFU y)]
      exact add_le_add le_rfl (hsU y)
    have hEU : ∀ y, ((bothJ B V h e y + excess V (after b (bothA B V h e)) y : ℕ) : ℕ∞)
        ≤ jumps V h e b y := by
      intro y
      by_cases hy : y ∈ V
      · refine le_trans (b := required V h e b (fun z => (bothJ B V h e z : ℕ∞)) y) ?_ ?_
        · rw [required_of_mem hy, ← hE y hy]
          refine le_upto ?_
          rw [hAJ y hy, Nat.cast_add]
          refine add_le_add le_rfl (le_of_eq ?_)
          unfold deliver
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun z _ => (upto_natCast (sentTo_mono e z y) _).symm
        · conv_rhs => rw [← hfix]
          exact required_mono V h e b hJU y
      · rw [hJ0 y hy, Nat.cast_zero]
        exact bot_le
    obtain ⟨R, hR⟩ : ∃ R, R = jumps V
        (deliver V (after e (bothJ B V h e)) (excess V (after b (bothA B V h e))))
        (after (after e (bothJ B V h e)) (excess V (after b (bothA B V h e))))
        (after b (bothA B V h e)) := ⟨_, rfl⟩
    have hle : jumps V h e b ≤ fun y => ((bothJ B V h e y
        + excess V (after b (bothA B V h e)) y : ℕ) : ℕ∞) + R y := by
      refine jumps_le _ _ _ _ (le_of_eq ?_)
      rw [key R, hR, required_jumps]
    have hge : ∀ y, ((bothJ B V h e y + excess V (after b (bothA B V h e)) y : ℕ) : ℕ∞) + R y
        ≤ jumps V h e b y := by
      obtain ⟨r, hr⟩ : ∃ r : Site d → ℕ∞, r = fun y => jumps V h e b y
          - ((bothJ B V h e y + excess V (after b (bothA B V h e)) y : ℕ) : ℕ∞) := ⟨_, rfl⟩
      have hU : (fun y => ((bothJ B V h e y + excess V (after b (bothA B V h e)) y : ℕ) : ℕ∞)
          + r y) = jumps V h e b := by
        funext y
        rw [hr]
        exact add_tsub_cancel_of_le (hEU y)
      have h1 := key r
      rw [hU, hfix] at h1
      have h2 : R ≤ r := by
        rw [hR]
        refine jumps_le _ _ _ _ fun y => le_of_eq ?_
        have h3 := (congrFun hU y).trans (congrFun h1 y)
        exact (WithTop.add_left_cancel (ENat.natCast_ne_top _) h3).symm
      intro y
      rw [← congrFun hU y]
      exact add_le_add le_rfl (h2 y)
    rw [hR] at hle hge
    exact le_antisymm (hle x) (hge x)

end HeightStacks.Threshold
