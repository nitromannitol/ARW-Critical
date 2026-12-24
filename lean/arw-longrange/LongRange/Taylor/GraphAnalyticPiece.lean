/-
The sum over a connected multigraph extends analytically to `α = 0` (lines 322-328 of the text).
The bridges are removed one at a time: translating the side which does not contain the vertex `0`
contracts a bridge and gives a factor `ε⁻¹`. Without bridges the terms are holomorphic in `α`
under a summable majorant, which is the hypothesis `BridgelessPiece`.
-/
import LongRange.Taylor.BridgelessPiece
import Mathlib.Analysis.Complex.LocallyUniformLimit

open MeasureTheory ArwMonotonicity ArwLongrange.WalkShells
open scoped ENNReal

namespace ArwLongrange
namespace StageB

variable {d : ℕ}

/-- A sum of nonnegative terms, computed in `ℝ≥0∞`. -/
lemma tsum_eq_toReal_tsum_ofReal {ι : Type*} {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    ∑' i, r i = (∑' i, ENNReal.ofReal (r i)).toReal := by
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun i => (ENNReal.toReal_ofReal (hr i)).symm

/-- **Contraction of a bridge**: the sum over the graph is the sum of the weights times the sum over
the graph with the bridge contracted. -/
lemma graphWeight_contract {m : ℕ} {E : List (Fin (m + 2) × Fin (m + 2))} (hE : Conn E) {i : ℕ}
    (hi : i < E.length) (hbr : ¬ Conn (E.eraseIdx i)) :
    ∃ E' : List (Fin (m + 1) × Fin (m + 1)), Conn E' ∧ E'.length + 1 = E.length ∧
      ∀ β : ℝ, graphWeight d β E = (∑' y : Site d, weight β y) * graphWeight d β E' := by
  classical
  obtain ⟨⟨a, b⟩, hab⟩ : ∃ e, E[i] = e := ⟨_, rfl⟩
  have hperm := List.getElem_cons_eraseIdx_perm (l := E) hi
  rw [hab] at hperm
  set S : Set (Fin (m + 2)) := {u | Relation.ReflTransGen
    (fun x y => (x, y) ∈ E.eraseIdx i ∨ (y, x) ∈ E.eraseIdx i) 0 u} with hS
  have h0S : (0 : Fin (m + 2)) ∈ S := Relation.ReflTransGen.refl
  have hclosed : ∀ x y, (x, y) ∈ E.eraseIdx i → (x ∈ S ↔ y ∈ S) := fun x y h =>
    ⟨fun hx => Relation.ReflTransGen.tail hx (Or.inl h),
      fun hy => Relation.ReflTransGen.tail hy (Or.inr h)⟩
  have hsplit : ∀ x y, (x, y) ∈ E → (x = a ∧ y = b) ∨ (x, y) ∈ E.eraseIdx i := by
    intro x y h
    rcases List.mem_cons.1 (hperm.mem_iff.2 h) with h' | h'
    · exact Or.inl (Prod.mk.injEq .. ▸ h')
    · exact Or.inr h'
  have hne : ¬ (a ∈ S ↔ b ∈ S) := by
    intro hiff
    refine hbr fun u => ?_
    change u ∈ S
    induction hE u with
    | refl => exact h0S
    | @tail x y _ hxy ih =>
      rcases hxy with h | h
      · rcases hsplit _ _ h with ⟨rfl, rfl⟩ | h'
        · exact hiff.1 ih
        · exact (hclosed _ _ h').1 ih
      · rcases hsplit _ _ h with ⟨rfl, rfl⟩ | h'
        · exact hiff.2 ih
        · exact (hclosed _ _ h').2 ih
  obtain ⟨v, w, hv, hw, hvw⟩ : ∃ v w, v ∉ S ∧ w ∈ S ∧ (a = w ∧ b = v ∨ a = v ∧ b = w) := by
    by_cases ha : a ∈ S
    · exact ⟨b, a, fun hb => hne (iff_of_true ha hb), ha, Or.inl ⟨rfl, rfl⟩⟩
    · have hb : b ∈ S := by
        by_contra hb
        exact hne (iff_of_false ha hb)
      exact ⟨a, b, ha, hb, Or.inr ⟨rfl, rfl⟩⟩
  have hv0 : v ≠ 0 := fun h => hv (h ▸ h0S)
  have hwv : w ≠ v := fun h => hv (h ▸ hw)
  have hex : ∀ u, ∃ s, v.succAbove s = if u = v then w else u := by
    intro u
    refine Fin.exists_succAbove_eq ?_
    split_ifs with h
    exacts [hwv, h]
  choose π hπ using hex
  have hπs : ∀ s, π (v.succAbove s) = s := fun s => by
    apply Fin.succAbove_right_injective (p := v)
    rw [hπ, ite_eq_right (Fin.succAbove_ne v s)]
  have hπ0 : π 0 = 0 := by
    have := hπs 0
    rwa [Fin.succAbove_ne_zero_zero hv0] at this
  have hπv : π v = π w := by
    apply Fin.succAbove_right_injective (p := v)
    rw [hπ, hπ, ite_eq_left rfl, ite_eq_right hwv]
  set E' := (E.eraseIdx i).map (Prod.map π π) with hE'
  refine ⟨E', ?_, ?_, ?_⟩
  · intro s
    have h := Relation.ReflTransGen.lift' (p := fun x y => (x, y) ∈ E' ∨ (y, x) ∈ E') π
      (fun x y hxy => ?_) 0 (v.succAbove s) (hE (v.succAbove s))
    · simpa only [Function.onFun, hπ0, hπs] using h
    have bridge : π a = π b := by
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hπv.symm, hπv]
    have mem : ∀ x y, (x, y) ∈ E.eraseIdx i → (π x, π y) ∈ E' := fun x y h =>
      List.mem_map.2 ⟨(x, y), h, rfl⟩
    change Relation.ReflTransGen _ (π x) (π y)
    rcases hxy with h | h
    · rcases hsplit _ _ h with ⟨rfl, rfl⟩ | h'
      · rw [bridge]
      · exact Relation.ReflTransGen.single (Or.inl (mem _ _ h'))
    · rcases hsplit _ _ h with ⟨rfl, rfl⟩ | h'
      · rw [bridge]
      · exact Relation.ReflTransGen.single (Or.inr (mem _ _ h'))
  · rw [hE', List.length_map, List.length_eraseIdx_of_lt hi]
    omega
  intro β
  -- the positions, and the change of variables which contracts the bridge
  let P : (Fin (m + 1) → Site d) → Fin (m + 2) → Site d := fun x => Fin.cons 0 x
  let Q : (Fin m → Site d) → Fin (m + 1) → Site d := fun z => Fin.cons 0 z
  let τ : Site d → Fin (m + 2) → Site d := fun y u => if u ∈ S then 0 else y
  let fw : (Fin (m + 1) → Site d) → Site d × (Fin m → Site d) := fun x =>
    (P x v - P x w,
      fun t => P x (v.succAbove t.succ) - τ (P x v - P x w) (v.succAbove t.succ))
  let bw : Site d × (Fin m → Site d) → Fin (m + 1) → Site d := fun p k =>
    Q p.2 (π k.succ) + τ p.1 k.succ
  have hbw : ∀ p u, P (bw p) u = Q p.2 (π u) + τ p.1 u := by
    intro p u
    induction u using Fin.cases with
    | zero => simp [P, Q, τ, hπ0, h0S]
    | succ k => rfl
  have hfw : ∀ x u, Q (fw x).2 (π u) = P x u - τ (fw x).1 u := by
    intro x u
    have hQ : ∀ s, Q (fw x).2 s = P x (v.succAbove s) - τ (fw x).1 (v.succAbove s) := by
      intro s
      induction s using Fin.cases with
      | zero => simp [P, Q, τ, Fin.succAbove_ne_zero_zero hv0, h0S]
      | succ t => rfl
    rw [hQ, hπ]
    split_ifs with h
    · subst h
      simp only [τ, ite_eq_left hw, ite_eq_right hv, fw, sub_zero, sub_sub_cancel]
    · rfl
  let e : (Fin (m + 1) → Site d) ≃ Site d × (Fin m → Site d) :=
    { toFun := fw
      invFun := bw
      left_inv := fun x => by
        funext k
        change Q (fw x).2 (π k.succ) + τ (fw x).1 k.succ = x k
        rw [hfw, sub_add_cancel]
        rfl
      right_inv := fun p => by
        have h1 : P (bw p) v - P (bw p) w = p.1 := by
          rw [hbw, hbw, hπv]
          simp only [τ, ite_eq_left hw, ite_eq_right hv, add_zero, add_sub_cancel_left]
        refine Prod.ext h1 (funext fun t => ?_)
        change P (bw p) (v.succAbove t.succ)
          - τ (P (bw p) v - P (bw p) w) (v.succAbove t.succ) = p.2 t
        rw [h1, hbw, hπs, add_sub_cancel_right]
        rfl }
  have hfac : ∀ x, (E.map fun f => weight β (edgeStep x f)).prod
      = weight β (e x).1 * (E'.map fun f => weight β (edgeStep (e x).2 f)).prod := by
    intro x
    rw [← (hperm.map fun f => weight β (edgeStep x f)).prod_eq, List.map_cons, List.prod_cons,
      hE', List.map_map]
    congr 1
    · change weight β (P x b - P x a) = weight β (P x v - P x w)
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [← weight_neg β (P x a - P x b), neg_sub]
    · refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
      change weight β (P x f.2 - P x f.1) = weight β (Q (fw x).2 (π f.2) - Q (fw x).2 (π f.1))
      have hτ : τ (fw x).1 f.1 = τ (fw x).1 f.2 := by
        simp only [τ, hclosed f.1 f.2 hf]
      rw [hfw, hfw, hτ, sub_sub_sub_cancel_right]
  have hnn : ∀ {k : ℕ} (L : List (Fin (k + 1) × Fin (k + 1))) (z : Fin k → Site d),
      0 ≤ (L.map fun f => weight β (edgeStep z f)).prod := fun L z =>
    List.prod_nonneg fun r hr => by
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hr
      exact weight_nonneg _ _
  change ∑' x, (E.map fun f => weight β (edgeStep x f)).prod
    = (∑' y : Site d, weight β y) * ∑' z, (E'.map fun f => weight β (edgeStep z f)).prod
  rw [tsum_eq_toReal_tsum_ofReal (hnn E), tsum_eq_toReal_tsum_ofReal (weight_nonneg β),
    tsum_eq_toReal_tsum_ofReal (hnn E'), ← ENNReal.toReal_mul]
  congr 1
  simp_rw [hfac, ENNReal.ofReal_mul (weight_nonneg _ _)]
  rw [e.tsum_eq fun p : Site d × (Fin m → Site d) => ENNReal.ofReal (weight β p.1)
      * ENNReal.ofReal (E'.map fun f => weight β (edgeStep p.2 f)).prod, ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- The case without bridges. -/
lemma graphAnalytic_of_bridgeless (hEps : EpsAnalyticPiece) (hB : BridgelessPiece) (hd : 1 ≤ d)
    {n : ℕ} (E : List (Fin (n + 1) × Fin (n + 1))) (hE : Conn E)
    (hbr : ∀ i < E.length, Conn (E.eraseIdx i)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 ρ) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) ρ, F α = graphSum d α E := by
  classical
  obtain ⟨ρ₁, hρ₁, Eε, hEan, -, -, hEval⟩ := hEps d hd
  obtain ⟨α₀, hα₀, hsum⟩ := hB d hd n E hE hbr
  have hu : Summable fun x : Fin n → Site d =>
      ∏ j : Fin E.length, weight (-α₀) (edgeStep x E[j.1]) :=
    hsum.congr fun x => (Fin.prod_univ_fun_getElem E fun f => weight (-α₀) (edgeStep x f)).symm
  let term : ℂ → Site d → ℂ := fun α y =>
    if y = 0 then 0 else (euclNorm y : ℂ) ^ (-((d : ℂ) + α))
  have hpos : ∀ y : Site d, y ≠ 0 → 0 < euclNorm y := fun y hy =>
    lt_of_lt_of_le one_pos (one_le_euclNorm hy)
  have hdiff : ∀ y : Site d, Differentiable ℂ fun α => term α y := by
    intro y
    by_cases hy : y = 0
    · simp [term, hy]
    · simp only [term, ite_eq_right hy]
      exact (differentiable_id.const_add (d : ℂ)).neg.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.2 (hpos y hy).ne'))
  have hbound : ∀ α : ℂ, ‖α‖ < α₀ → ∀ y : Site d, ‖term α y‖ ≤ weight (-α₀) y := by
    intro α hα y
    by_cases hy : y = 0
    · simp [term, hy, weight]
    simp only [term, ite_eq_right hy]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hpos y hy), weight_of_ne hy]
    refine Real.rpow_le_rpow_of_exponent_le (one_le_euclNorm hy) ?_
    have h := (abs_le.1 (Complex.abs_re_le_norm α)).1
    simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re]
    linarith
  have hval : ∀ (α : ℝ) (y : Site d), term α y = (weight α y : ℂ) := by
    intro α y
    by_cases hy : y = 0
    · simp [term, hy, weight]
    simp only [term, ite_eq_right hy]
    rw [weight_of_ne hy, Complex.ofReal_cpow (hpos y hy).le]
    push_cast
    rfl
  let T : ℂ → ℂ := fun α => ∑' x : Fin n → Site d,
    ∏ j : Fin E.length, term α (edgeStep x E[j.1])
  set ρ := min ρ₁ α₀ with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ hα₀
  have hT : DifferentiableOn ℂ T (Metric.ball 0 ρ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun x => ?_) Metric.isOpen_ball
      fun x α hα => ?_
    · exact (Differentiable.fun_finsetProd fun j _ => hdiff _).differentiableOn
    · rw [norm_prod]
      have hα' : ‖α‖ < α₀ := lt_of_lt_of_le (mem_ball_zero_iff.1 hα) (min_le_right _ _)
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hbound α hα' _
  refine ⟨ρ, hρ0, fun α => Eε α ^ E.length * T α, ?_, fun α hα => ?_⟩
  · exact ((hEan.mono (Metric.ball_subset_ball (min_le_left _ _))).pow _).mul
      (hT.analyticOnNhd Metric.isOpen_ball)
  have hW : T α = (graphWeight d α E : ℂ) := by
    change _ = ((∑' x : Fin n → Site d, (E.map fun f => weight α (edgeStep x f)).prod : ℝ) : ℂ)
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun x => ?_
    rw [← Fin.prod_univ_fun_getElem E fun f => weight α (edgeStep x f), Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => hval α _
  change Eε α ^ E.length * T α = _
  rw [hW, hEval α ⟨hα.1, lt_of_lt_of_le hα.2 (min_le_left _ _)⟩, graphSum]
  push_cast
  rfl

/-- **E2. The sum over a connected multigraph extends analytically to `α = 0`.** -/
theorem GraphAnalyticPiece_holds : GraphAnalyticPiece := by
  intro hEps hB d hd n
  induction n with
  | zero =>
    intro E hE
    refine graphAnalytic_of_bridgeless hEps hB hd E hE fun i _ v => ?_
    rw [Fin.fin_one_eq_zero v]
  | succ m ih =>
    intro E hE
    by_cases hbr : ∀ i < E.length, Conn (E.eraseIdx i)
    · exact graphAnalytic_of_bridgeless hEps hB hd E hE hbr
    push Not at hbr
    obtain ⟨i, hi, hni⟩ := hbr
    obtain ⟨E', hE', hlen, hW⟩ := graphWeight_contract (d := d) hE hi hni
    obtain ⟨ρ, hρ, F, hF, hval⟩ := ih E' hE'
    obtain ⟨c, C, hc, -, hmass⟩ := (WalkMassPiece_holds d hd).2
    refine ⟨min ρ (1 / 4), lt_min hρ (by norm_num), F,
      hF.mono (Metric.ball_subset_ball (min_le_left _ _)), fun α hα => ?_⟩
    have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, (lt_of_lt_of_le hα.2 (min_le_right _ _)).le⟩
    have heps : 0 < eps d α := lt_of_lt_of_le (mul_pos hc hα.1) (hmass α hα4).1
    have hZ : eps d α * ∑' y : Site d, weight α y = 1 := by
      have h0 : (∑' y : Site d, weight α y) ≠ 0 := fun h => by
        rw [eps, h, inv_zero] at heps
        exact lt_irrefl _ heps
      rw [eps, inv_mul_cancel₀ h0]
    rw [hval α ⟨hα.1, lt_of_lt_of_le hα.2 (min_le_left _ _)⟩]
    congr 1
    unfold graphSum
    rw [hW α, ← hlen, pow_succ]
    linear_combination (-(eps d α ^ E'.length * graphWeight d α E')) * hZ

end StageB
end ArwLongrange
