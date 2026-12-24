/-
The induction backwards over the segments (l. 199-201): a bound for `overlapValue`.
-/
import Threshold.Pieces

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {b q k ℓ : ℕ}

private lemma segOp_mono {a : ℝ} (ha : 0 ≤ a) (w : Fin q → Fin b × Bool) :
    Monotone (segOp a w) := by
  intro f g h y
  unfold segOp
  refine add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h _)
    (by positivity)) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) ha)
  split_ifs
  exacts [h _, le_rfl]

private lemma segOp_smul (a r : ℝ) (w : Fin q → Fin b × Bool) (g : Site b → ℝ) :
    segOp a w (r • g) = r • segOp a w g := by
  funext y
  simp only [segOp, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, Finset.sum_div,
    mul_ite, mul_zero, mul_div_assoc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

private lemma segOp_iterate_le {a r : ℝ} (ha : 0 ≤ a) (w : Fin q → Fin b × Bool)
    {f g : Site b → ℝ} (h : ∀ z, f z ≤ r * g z) (n : ℕ) (y : Site b) :
    (segOp a w)^[n] f y ≤ r * (segOp a w)^[n] g y := by
  have hs : ∀ n, (segOp a w)^[n] (r • g) = r • (segOp a w)^[n] g := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, segOp_smul]
  have := (segOp_mono ha w).iterate n (show f ≤ r • g from h) y
  rwa [hs n] at this

private lemma mem_translate (S : Finset (Site b)) (v z : Site b) :
    z ∈ S.image (· + v) ↔ z - v ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [add_sub_cancel_right]
  · exact fun hz => ⟨_, hz, sub_add_cancel _ _⟩

private lemma shortBounds_translate {C0 : ℝ} {S : Finset (Site b)} (v : Site b)
    (h : ShortBounds C0 ℓ S) : ShortBounds C0 ℓ (S.image (· + v)) := by
  have key : ∀ x j, hit x (S.image (· + v)) j = hit (x - v) S j := by
    intro x j
    unfold hit
    congr 3
    refine Finset.filter_congr fun w _ => ?_
    rw [mem_translate, sub_add_eq_add_sub]
  refine ⟨fun x => ?_, fun x j hj => ?_⟩
  · simp only [key]
    exact h.1 _
  · rw [key]
    exact h.2 _ _ hj

private lemma vS_translate (h : ℝ) (S : Finset (Site b)) (v z : Site b) :
    vS h (S.image (· + v)) z = vS h S (z - v) := by
  unfold vS
  simp only [mem_translate]

private lemma one_le_vS {h : ℝ} (h0 : 0 ≤ h) (S : Finset (Site b)) (y : Site b) :
    1 ≤ vS h S y := by
  unfold vS
  split_ifs <;> linarith

private lemma vS_le {h : ℝ} (h0 : 0 ≤ h) (S : Finset (Site b)) (y : Site b) :
    vS h S y ≤ 1 + h := by
  unfold vS
  split_ifs <;> linarith

/-- The vertex set of the first walk of the first path, empty if no segment is left. -/
private def firstSet : List (Seg b k ℓ × Fin k) → Finset (Site b)
  | [] => ∅
  | z :: _ => vset z.1.1.2

private lemma firstSet_spec {C0 : ℝ}
    (hshort : ∀ n ∈ Finset.Ico ℓ (2 * ℓ), ∀ w : Fin n → Fin b × Bool, GoodSeg w →
      ShortBounds C0 ℓ (vset w))
    (l : List (Seg b k ℓ × Fin k)) (hl : ∀ z ∈ l, GoodSeg z.1.1.2) :
    (firstSet l = ∅ ∨ ShortBounds C0 ℓ (firstSet l)) ∧ (firstSet l).card ≤ 2 * ℓ := by
  cases l with
  | nil => exact ⟨Or.inl rfl, by simp [firstSet]⟩
  | cons z rest =>
    refine ⟨Or.inr (hshort _ z.1.1.1.2 _ (hl z (List.mem_cons_self ..))), ?_⟩
    have hn := (Finset.mem_Ico.1 z.1.1.1.2).2
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_range]
    omega

/-- The induction backwards over the segments. -/
theorem PathValuePiece_holds : PathValuePiece := by
  intro b k ℓ c h C0 C1 _ _ hℓ hZ hc hh hC0 hC1 hbC hshort hseg l hl
  set Z := goodMass b ℓ with hZdef
  set K := max 1 (4 * C1) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK4 : 4 * C1 ≤ K := le_max_right _ _
  have hZ0 : 0 < Z := by linarith
  have h0 : 0 ≤ h := by linarith
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hsmall : h * (C0 / (b : ℝ) ^ 4) ≤ Z := by
    have hb4 : 0 ≤ (b : ℝ) ^ 4 := by positivity
    have : h * C0 / (b : ℝ) ^ 4 ≤ 1 / 2 :=
      div_le_of_le_mul₀ hb4 (by norm_num) (by linarith)
    rw [← mul_div_assoc]
    linarith
  have hZsum : (∑ n ∈ Finset.Ico ℓ (2 * ℓ), (∑ w : Fin n → Fin b × Bool,
      (open Classical in if GoodSeg w then (1 : ℝ) else 0)) / (2 * b) ^ n) = ℓ * Z := by
    rw [hZdef]
    unfold goodMass meanSeg
    rw [mul_div_cancel₀ _ hℓ'.ne']
  have main : ∀ l : List (Seg b k ℓ × Fin k), (∀ z ∈ l, GoodSeg z.1.1.2) → ∀ e r,
      (e = 0 → overlapValue c Z l e r ≤ K ^ agreeCount l e * vS h (firstSet l) r) ∧
        (e ≠ 0 → overlapValue c Z l e r ≤ 2 * K ^ agreeCount l e) := by
    intro l
    induction l with
    | nil =>
      intro _ e r
      simp only [overlapValue, agreeCount, pow_zero, one_mul, mul_one]
      exact ⟨fun _ => one_le_vS h0 _ _, fun _ => one_le_two⟩
    | cons z rest ih =>
      obtain ⟨s, t⟩ := z
      intro hl e r
      have hw : GoodSeg s.1.2 := hl (s, t) (List.mem_cons_self ..)
      have hrest : ∀ z ∈ rest, GoodSeg z.1.1.2 := fun z hz => hl z (List.mem_cons_of_mem _ hz)
      have hn := Finset.mem_Ico.1 s.1.1.2
      set e' := e + Pi.single t 1 - Pi.single s.2 1 with he'
      set x := pos s.1.2 s.1.1.1 with hx
      set N := agreeCount rest e' with hN
      set S' := (firstSet rest).image (· + x) with hS'
      obtain ⟨hF, hFc⟩ := firstSet_spec hshort rest hrest
      have hS'short : S' = ∅ ∨ ShortBounds C0 ℓ S' := by
        rcases hF with hF | hF
        · exact Or.inl (by rw [hS', hF, Finset.image_empty])
        · exact Or.inr (shortBounds_translate x hF)
      have hS'card : S'.card ≤ 2 * ℓ := Finset.card_image_le.trans hFc
      have ih' := fun y => ih hrest e' y
      have hKN : 0 ≤ K ^ N := by positivity
      constructor
      · intro he
        rw [overlapValue, ite_eq_left he, agreeCount, ite_eq_left he]
        rw [← he', ← hx, ← hN]
        have hf : ∀ y, overlapValue c Z rest e' (y - x) ≤ 2 * K ^ N * vS h S' y := by
          intro y
          rw [hS', vS_translate]
          have hV := one_le_vS h0 (firstSet rest) (y - x)
          by_cases h' : e' = 0
          · refine ((ih' (y - x)).1 h').trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
            exact le_mul_of_one_le_left hKN one_le_two
          · exact ((ih' (y - x)).2 h').trans (le_mul_of_one_le_right (by positivity) hV)
        have H := hseg _ s.1.2 S' hn.1 hn.2 hw hS'short hS'card r
        rw [← hx, div_le_iff₀ hℓ'] at H
        have step : ∀ n, (segOp (c / (2 * b)) s.1.2)^[n]
            (fun z => (open Classical in 1 + c * (if z = x then 1 else 0)) *
              overlapValue c Z rest e' (z - x)) r
            ≤ 2 * K ^ N * (segOp (c / (2 * b)) s.1.2)^[n]
              (fun z => (open Classical in 1 + c * (if z = x then 1 else 0)) * vS h S' z) r := by
          intro n
          refine segOp_iterate_le (by positivity) _ (fun z => ?_) n r
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hf z) (by split_ifs <;> positivity)
        have hsum := Finset.sum_le_sum (s := Finset.Ico ℓ (2 * ℓ)) fun n _ => step n
        rw [← Finset.mul_sum] at hsum
        rw [div_le_iff₀ (mul_pos hℓ' hZ0)]
        refine hsum.trans ((mul_le_mul_of_nonneg_left H (by positivity)).trans ?_)
        have hV : 0 ≤ vS h (vset s.1.2) r := zero_le_one.trans (one_le_vS h0 _ _)
        change _ ≤ K ^ (1 + N) * vS h (vset s.1.2) r * (ℓ * Z)
        rw [pow_add, pow_one]
        calc 2 * K ^ N * (C1 * vS h (vset s.1.2) r * ℓ)
            = 4 * C1 * (1 / 2) * (K ^ N * vS h (vset s.1.2) r * ℓ) := by ring
          _ ≤ K * Z * (K ^ N * vS h (vset s.1.2) r * ℓ) := by gcongr
          _ = K * K ^ N * vS h (vset s.1.2) r * (ℓ * Z) := by ring
      · intro he
        rw [overlapValue, ite_eq_right he, agreeCount, ite_eq_right he, zero_add]
        rw [← he', ← hx, ← hN, div_le_iff₀ (mul_pos hℓ' hZ0)]
        by_cases h' : e' = 0
        · have hterm : ∀ n ∈ Finset.Ico ℓ (2 * ℓ), (∑ w : Fin n → Fin b × Bool,
              (open Classical in
                if GoodSeg w then overlapValue c Z rest e' (r + pos w n - x) else 0))
                  / (2 * b) ^ n
              ≤ K ^ N * ((∑ w : Fin n → Fin b × Bool,
                (open Classical in if GoodSeg w then (1 : ℝ) else 0)) / (2 * b) ^ n
                  + h * (C0 / (b : ℝ) ^ 4)) := by
            intro n hnI
            have hhit : hit r S' n ≤ C0 / (b : ℝ) ^ 4 := by
              rcases hS'short with hE | hE
              · have : hit r S' n = 0 := by simp [hit, hE]
                rw [this]
                positivity
              · exact hE.2 r n (Finset.mem_Ico.1 hnI).1
            have hcount : (∑ w : Fin n → Fin b × Bool,
                (open Classical in if r + pos w n ∈ S' then (1 : ℝ) else 0)) / (2 * b) ^ n
                  = hit r S' n := by
              unfold hit
              rw [Finset.sum_boole]
            refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right
              (mul_le_mul_of_nonneg_left hhit h0) _) hKN)
            rw [← hcount, ← mul_div_assoc h, ← add_div, ← mul_div_assoc, Finset.mul_sum,
              ← Finset.sum_add_distrib, Finset.mul_sum]
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
            have hv := (ih' (r + pos w n - x)).1 h'
            rw [← vS_translate, ← hS'] at hv
            unfold vS at hv
            by_cases hg : GoodSeg w
            · simpa only [hg, ite_true] using hv
            · simp only [hg, ite_false, zero_add]
              refine mul_nonneg hKN (mul_nonneg h0 ?_)
              split_ifs <;> norm_num
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hZsum, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul, show 2 * ℓ - ℓ = ℓ by omega]
          calc K ^ N * (ℓ * Z + ℓ * (h * (C0 / (b : ℝ) ^ 4)))
              ≤ K ^ N * (ℓ * Z + ℓ * Z) := by gcongr
            _ = 2 * K ^ N * (ℓ * Z) := by ring
        · have hterm : ∀ n ∈ Finset.Ico ℓ (2 * ℓ), (∑ w : Fin n → Fin b × Bool,
              (open Classical in
                if GoodSeg w then overlapValue c Z rest e' (r + pos w n - x) else 0))
                  / (2 * b) ^ n
              ≤ 2 * K ^ N * ((∑ w : Fin n → Fin b × Bool,
                (open Classical in if GoodSeg w then (1 : ℝ) else 0)) / (2 * b) ^ n) := by
            intro n _
            rw [← mul_div_assoc, Finset.mul_sum]
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
            by_cases hg : GoodSeg w
            · simpa only [hg, ite_true, mul_one] using (ih' (r + pos w n - x)).2 h'
            · simp only [hg, ite_false, mul_zero, le_refl]
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.mul_sum, hZsum]
  refine ((main l hl 0 0).1 rfl).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (vS_le h0 _ _) (by positivity)

end ArwThreshold
