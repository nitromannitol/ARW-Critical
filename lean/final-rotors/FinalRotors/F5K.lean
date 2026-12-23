/-
The increment of the rotor potential under a unit change of `k` is bounded (`incK`).
-/
import FinalRotors.F
import FinalRotors.J4Period
import FinalRotors.F3
import FinalRotors.FlowStep
import FinalRotors.X4a
import FinalRotors.G1a0

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace F5

variable {q m : Z2} {T : TorusFields q m} (R : RotorFields T)

/-- The rotor term minus half the ordinary field at phase zero. -/
noncomputable def rf (k ℓ x : Z2) (d : Fin 4) : ℝ := pdir d (R.Ta k ℓ x) - stepVal (T.E 0 k) x d / 2

lemma Ufull_rf (k ℓ x : Z2) (d : Fin 4) : Ufull R k ℓ x d = R.V k ℓ x + rf R k ℓ x d
    + ((toC ℓ + hhalf) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC x)).re := by
  rw [Ufull_eq, rf, J4Period.stepVal_E]
  have e : (0 - toC k) / (starRingEnd ℂ) (toC q) = -(toC k / (starRingEnd ℂ) (toC q)) := by ring
  rw [e, neg_mul, Complex.neg_re]
  ring

lemma pdir_mem (d t : Fin 4) : -(3 / 4) ≤ pdir d t ∧ pdir d t ≤ 0 := by
  unfold pdir
  have h : ((d - t : Fin 4).val : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 (d - t).isLt
  have h0 : (0 : ℝ) ≤ ((d - t : Fin 4).val : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

lemma pdir_tight {d t : Fin 4} (h : t ≠ d) : pdir (d - 1) t - pdir d t = 1 / 4 := by
  unfold pdir
  have e : (d - t : Fin 4).val = (d - 1 - t : Fin 4).val + 1 := by
    revert h
    revert d t
    decide
  rw [e]
  push_cast
  ring

lemma pdir_arc_le (d t : Fin 4) : pdir (d - 1) t - pdir d t ≤ 1 / 4 := by
  by_cases h : t = d
  · subst h
    have h1 := (pdir_mem (t - 1) t).2
    have h2 : pdir t t = 0 := by simp [pdir]
    linarith
  · exact (pdir_tight h).le

lemma E_per (ζ : ℂ) (k : Z2) : Periodic q (T.E ζ k) := fun i x z => by
  simp only [TorusFields.E, T.E0_per k i x z, constField]

lemma rf_per (k ℓ x z : Z2) (d : Fin 4) : rf R k ℓ (x + mulG q z) d = rf R k ℓ x d := by
  unfold rf
  rw [R.Ta_per, J4Period.stepVal_periodic (E_per 0 k)]

lemma pairS_per (x z k ℓ kb ℓb : Z2) :
    pairS T R 0 (x + mulG q z) k ℓ kb ℓb = pairS T R 0 x k ℓ kb ℓb := by
  unfold pairS
  simp only [J4Period.stepVal_periodic (E_per 0 _), R.Ta_per]

/-! ### Torus cycles -/

lemma cls_mod {h : Z2} (c : TorusCycle q h) (n : ℕ) : ∃ z, c.x n = c.x (n % c.len) + mulG q z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < c.len
    · exact ⟨0, by rw [Nat.mod_eq_of_lt hn, X24a.mulG_zero, add_zero]⟩
    · have hn' : c.len ≤ n := not_lt.1 hn
      obtain ⟨z, hz⟩ := ih (n - c.len) (by have := c.pos; omega)
      refine ⟨z + h, ?_⟩
      have w := c.winding (n - c.len)
      rw [Nat.sub_add_cancel hn'] at w
      rw [w, hz, ← Nat.mod_eq_sub_mod hn', X24a.mulG_add, add_assoc]

/-- Less than one length apart, the sites are in different classes. -/
lemma cls_ne {h : Z2} (c : TorusCycle q h) {a b : ℕ} (hab : a < b) (hlt : b < a + c.len) (z : Z2) :
    c.x a ≠ c.x b + mulG q z := by
  intro he
  obtain ⟨za, ha⟩ := cls_mod c a
  obtain ⟨zb, hb⟩ := cls_mod c b
  have e : c.x (a % c.len) = c.x (b % c.len) + mulG q (zb + z + -za) := by
    rw [X24a.mulG_add, X24a.mulG_add, X24a.mulG_neg]
    have : c.x (a % c.len) = c.x a - mulG q za := by rw [ha]; abel
    rw [this, he, hb]
    abel
  have hm := c.simple _ _ (Nat.mod_lt _ c.pos) (Nat.mod_lt _ c.pos) ⟨_, e⟩
  have hd : c.len ∣ b - a := (Nat.modEq_iff_dvd' hab.le).1 hm
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma flow_off {h : Z2} (c : TorusCycle q h) {u : Z2} (hu : ¬ ∃ n z, u = c.x n + mulG q z) (d : Fin 4) :
    stepVal c.flow u d = 0 := by
  classical
  have h1 : ∀ n, (c.x n : X4a.V q) ≠ u := fun n e => by
    obtain ⟨z, hz⟩ := X4a.mk_eq_iff.1 e.symm
    exact hu ⟨n, z, hz⟩
  rw [X4a.stepVal_flow]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [if_neg (fun h => h1 n h.1), if_neg (fun h => h1 (n + 1) h.1), sub_zero]

lemma flow_int {h : Z2} (c : TorusCycle q h) (y : Z2) (d : Fin 4) : ∃ n : ℤ, stepVal c.flow y d = n := by
  classical
  rw [X4a.stepVal_flow]
  exact ⟨∑ n ∈ Finset.range c.len,
    ((if (c.x n : X4a.V q) = y ∧ c.d n = d then (1 : ℤ) else 0)
      - (if (c.x (n + 1) : X4a.V q) = y ∧ c.d n = d + 2 then 1 else 0)), by push_cast; rfl⟩

/-- The flow is `1` along the step of the cycle and `-1` back along the step before. -/
lemma flow_step {j : Fin 2} (hq : 5 ≤ ‖toC q‖) (c : TorusCycle q (-unitStep j)) (n : ℕ) :
    stepVal c.flow (c.x n) (c.d n) = 1 ∧ stepVal c.flow (c.x (n + 1)) (c.d n + 2) = -1 := by
  have hj : (-unitStep j : Z2) ≠ 0 := by
    intro h
    have := congrFun h j
    simp [unitStep] at this
  have h1 := flowOnStep_holds q _ hq hj c n
  refine ⟨h1, ?_⟩
  rw [c.next n, X4a.stepVal_rev, h1]

lemma toC_add' (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

lemma E_flow {k0 : Z2} {j : Fin 2} (c : TorusCycle q (-unitStep j))
    (hcyc : ∀ i x, T.E0 (k0 + unitStep j) i x
      + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x - T.E0 k0 i x = c.flow i x)
    (x : Z2) (d : Fin 4) :
    stepVal (T.E 0 (k0 + unitStep j)) x d - stepVal (T.E 0 k0) x d = stepVal c.flow x d := by
  have H : ∀ i y, T.E 0 (k0 + unitStep j) i y - T.E 0 k0 i y = c.flow i y := by
    intro i y
    rw [← hcyc]
    have e : (0 - toC (k0 + unitStep j)) / (starRingEnd ℂ) (toC q)
        = (0 - toC k0) / (starRingEnd ℂ) (toC q) + -(toC (unitStep j)) / (starRingEnd ℂ) (toC q) := by
      rw [toC_add']
      ring
    simp only [TorusFields.E, e, constField]
    split_ifs <;> simp only [Complex.add_re, Complex.add_im] <;> ring
  unfold stepVal
  split_ifs <;> simp only [← H] <;> ring

/-! ### The loss of two references whose ordinary fields differ by the flow of a cycle -/

lemma vertex {h : Z2} (c : TorusCycle q h) {k ℓ kb ℓb x : Z2} {s : ℤ}
    (hE : ∀ d, stepVal (T.E 0 k) x d - stepVal (T.E 0 kb) x d = s * stepVal c.flow x d) (hs : s ≠ 0) :
    (∃ n : ℕ, pairS T R 0 x k ℓ kb ℓb = n) ∧
      (pairS T R 0 x k ℓ kb ℓb = 0 → ∀ d e, stepVal c.flow x d ≠ 0 → stepVal c.flow x e ≠ 0 →
        rf R k ℓ x d - rf R kb ℓb x d = rf R k ℓ x e - rf R kb ℓb x e) := by
  obtain ⟨C, -, H⟩ := lemVertex_holds
  choose N hN using flow_int c x
  have h1 : ∀ d, stepVal (T.E 0 k) x d - stepVal (T.E 0 kb) x d = ((s * N d : ℤ) : ℝ) := fun d => by
    rw [hE, hN]
    push_cast
    ring
  have h2 : ∑ d, s * N d = 0 := by
    have h3 : ∑ d, stepVal c.flow x d = 0 := by rw [X4a.sum_stepVal, X4a.flow_divg]
    simp only [hN] at h3
    have h4 : ∑ d, N d = 0 := by exact_mod_cast h3
    rw [← Finset.mul_sum, h4, mul_zero]
  have key := H (R.Ta k ℓ x) (R.Ta kb ℓb x) (fun d => stepVal (T.E 0 k) x d)
    (fun d => stepVal (T.E 0 kb) x d) (fun d => s * N d) h1 h2
  obtain ⟨hn, hz, -⟩ := key
  refine ⟨hn, fun h0 d e hd he => ?_⟩
  have nz : ∀ d, stepVal c.flow x d ≠ 0 → s * N d ≠ 0 := fun d hd => by
    refine mul_ne_zero hs fun h => hd ?_
    rw [hN, h, Int.cast_zero]
  exact (hz h0).2 d e (nz d hd) (nz e he)

lemma total (hq : 5 ≤ ‖toC q‖) {S : Finset Z2} (hS : ∀ x, x ∈ S ↔ x ∈ fund q) {k ℓ kb ℓb : Z2}
    (hc : Compatible k ℓ) (hcb : Compatible kb ℓb) :
    ∑ x ∈ S, pairS T R 0 x k ℓ kb ℓb
      = (((k 0 - kb 0) * (ℓ 0 - ℓb 0) + (k 1 - kb 1) * (ℓ 1 - ℓb 1) : ℤ) : ℝ) := by
  have h := j4_torStack_holds q m T R (by linarith) 0 k ℓ kb ℓb hc hcb
  have hf : (fund q).Finite := G1a0.fund_finite (ne_zero_of_five hq)
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at h
  have e : S = hf.toFinset := by
    ext x
    rw [hS, hf.mem_toFinset]
  rw [e]
  exact h

end F5

open F5 in
theorem incK_holds : incK := by
  refine ⟨7, fun q m hq _ T R hT k ℓ j hc hc' x0 => ?_⟩
  classical
  have hq0 := ne_zero_of_five hq
  obtain ⟨hfin, -, hrep, -, -⟩ := torusBasics_holds q hq0
  set S := hfin.toFinset with hSdef
  have hS : ∀ x, x ∈ S ↔ x ∈ fund q := fun x => hfin.mem_toFinset
  obtain ⟨c, hcyc⟩ := T.unit_E k j
  set k' := k + unitStep j with hk'
  have hE : ∀ x d, stepVal (T.E 0 k') x d - stepVal (T.E 0 k) x d
      = ((1 : ℤ) : ℝ) * stepVal c.flow x d := fun x d => by
    rw [Int.cast_one, one_mul]
    exact E_flow c hcyc x d
  -- no loss anywhere
  have hv := fun x => vertex R c (ℓ := ℓ) (ℓb := ℓ) (hE x) one_ne_zero
  have zero : ∀ x, pairS T R 0 x k' ℓ k ℓ = 0 := by
    have h0 : ∑ x ∈ S, pairS T R 0 x k' ℓ k ℓ = 0 := by
      rw [total R hq hS hc' hc]
      simp
    have nn : ∀ y ∈ S, 0 ≤ pairS T R 0 y k' ℓ k ℓ := fun y _ => by
      obtain ⟨n, hn⟩ := (hv y).1
      rw [hn]
      exact Nat.cast_nonneg _
    intro x
    obtain ⟨y, hy, z, rfl⟩ := hrep x
    rw [pairS_per]
    exact (Finset.sum_eq_zero_iff_of_nonneg nn).1 h0 y ((hS y).2 hy)
  -- the difference of the two potentials
  set Φ : Z2 → Fin 4 → ℝ := fun x d => Ufull R k' ℓ x d - Ufull R k ℓ x d with hΦdef
  have hΦ : ∀ x d, Φ x d = (R.V k' ℓ x - R.V k ℓ x) + (rf R k' ℓ x d - rf R k ℓ x d) := fun x d => by
    simp only [hΦdef, Ufull_rf]
    ring
  have hrf : ∀ x d, rf R k' ℓ x d - rf R k ℓ x d
      = (pdir d (R.Ta k' ℓ x) - pdir d (R.Ta k ℓ x)) - stepVal c.flow x d / 2 := fun x d => by
    have := hE x d
    rw [Int.cast_one, one_mul] at this
    unfold rf
    linarith
  have edge : ∀ x d, Φ x d = Φ (x + step d) (d + 2) := fun x d => by
    simp only [hΦdef]
    rw [← Ufull_edge R hc x d, ← Ufull_edge R hc' x d]
  have per : ∀ x z d, Φ (x + mulG q z) d = Φ x d := fun x z d => by
    rw [hΦ, hΦ, R.V_per, R.V_per, rf_per, rf_per]
  have same : ∀ x d e, stepVal c.flow x d ≠ 0 → stepVal c.flow x e ≠ 0 → Φ x d = Φ x e := by
    intro x d e hd he
    have := (hv x).2 (zero x) d e hd he
    rw [hΦ, hΦ, this]
  set D0 := Φ (c.x 0) (c.d 0) with hD0
  have cyc : ∀ n, Φ (c.x n) (c.d n) = D0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have f1 := (flow_step hq c (n + 1)).1
      have f2 := (flow_step hq c n).2
      rw [same _ (c.d (n + 1)) (c.d n + 2) (by rw [f1]; norm_num) (by rw [f2]; norm_num), c.next n,
        ← edge, ih]
  have onC : ∀ u, (∃ n z, u = c.x n + mulG q z) → ∀ d, |Φ u d - D0| ≤ 2 := by
    rintro u ⟨n, z, rfl⟩ d
    rw [per]
    have f1 := (flow_step hq c n).1
    by_cases hd : stepVal c.flow (c.x n) d = 0
    · have e1 : Φ (c.x n) d - D0 = (rf R k' ℓ (c.x n) d - rf R k ℓ (c.x n) d)
          - (rf R k' ℓ (c.x n) (c.d n) - rf R k ℓ (c.x n) (c.d n)) := by
        rw [← cyc n, hΦ, hΦ]
        ring
      rw [e1, hrf, hrf, hd, f1, abs_le]
      have a1 := pdir_mem d (R.Ta k' ℓ (c.x n))
      have a2 := pdir_mem d (R.Ta k ℓ (c.x n))
      have a3 := pdir_mem (c.d n) (R.Ta k' ℓ (c.x n))
      have a4 := pdir_mem (c.d n) (R.Ta k ℓ (c.x n))
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
    · rw [same _ d (c.d n) hd (by rw [f1]; norm_num), cyc n, sub_self, abs_zero]
      norm_num
  -- a midpoint of the cycle carries the constant
  have atC : ∀ (y : MidPos) (n : ℕ) (z : Z2), y.1 = (mpos (c.x n) (c.d n)).1 + 2 • mulG q z →
      ∀ x d, y = mpos x d → Φ x d = D0 := by
    intro y n z hy x d he
    have e : mpos x d = mpos (c.x n + mulG q z) (c.d n) := by
      apply Subtype.ext
      rw [← he, hy]
      show 2 • c.x n + step (c.d n) + 2 • mulG q z = 2 • (c.x n + mulG q z) + step (c.d n)
      rw [smul_add]
      abel
    rw [height_mpos edge e, per, cyc]
  have offrf : ∀ u, (¬ ∃ n z, u = c.x n + mulG q z) → ∀ v,
      Φ u (v - 1) - Φ u v = (pdir (v - 1) (R.Ta k' ℓ u) - pdir v (R.Ta k' ℓ u))
        - (pdir (v - 1) (R.Ta k ℓ u) - pdir v (R.Ta k ℓ u)) := by
    intro u hu v
    rw [hΦ, hΦ, hrf, hrf, flow_off c hu, flow_off c hu]
    ring
  have bound : ∀ x d, |Φ x d - D0| ≤ 2 := by
    intro x d
    have up : Φ x d ≤ D0 + 2 := by
      obtain ⟨y, hp, n, z, hy⟩ := hT k ℓ k' j (Or.inr rfl) hc hc' c hcyc x d
      have key : ∀ a, Relation.ReflTransGen (TightArc (R.Ta k' ℓ)) a y →
          ∀ x d, a = mpos x d → Φ x d ≤ D0 + 2 := by
        intro a ha
        induction ha using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro x d he
          rw [atC y n z hy x d he]
          linarith
        | head h' _ ih =>
          intro x d he
          obtain ⟨u, v, htv, ha, hb⟩ := h'
          rw [height_mpos edge (he.symm.trans ha)]
          by_cases hu : ∃ n z, u = c.x n + mulG q z
          · have := (abs_le.1 (onC u hu v)).2
            linarith
          · have h1 := ih u (v - 1) hb
            have h2 := offrf u hu v
            have h3 := pdir_tight htv
            have h4 := pdir_arc_le v (R.Ta k ℓ u)
            linarith
      exact key _ hp x d rfl
    have down : D0 - 2 ≤ Φ x d := by
      obtain ⟨y, hp, n, z, hy⟩ := hT k ℓ k j (Or.inl rfl) hc hc' c hcyc x d
      have key : ∀ a, Relation.ReflTransGen (TightArc (R.Ta k ℓ)) a y →
          ∀ x d, a = mpos x d → D0 - 2 ≤ Φ x d := by
        intro a ha
        induction ha using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro x d he
          rw [atC y n z hy x d he]
          linarith
        | head h' _ ih =>
          intro x d he
          obtain ⟨u, v, htv, ha, hb⟩ := h'
          rw [height_mpos edge (he.symm.trans ha)]
          by_cases hu : ∃ n z, u = c.x n + mulG q z
          · have := (abs_le.1 (onC u hu v)).1
            linarith
          · have h1 := ih u (v - 1) hb
            have h2 := offrf u hu v
            have h3 := pdir_tight htv
            have h4 := pdir_arc_le v (R.Ta k' ℓ u)
            linarith
      exact key _ hp x d rfl
    rw [abs_le]
    constructor <;> linarith
  -- the periodic parts have mean zero
  have W : ∀ x, |(R.V k' ℓ x - R.V k ℓ x) - D0| ≤ 13 / 4 := by
    intro x
    obtain ⟨d, hd0, hd1⟩ : ∃ d, 0 ≤ stepVal c.flow x d ∧ stepVal c.flow x d ≤ 1 := by
      by_cases hu : ∃ n z, x = c.x n + mulG q z
      · obtain ⟨n, z, rfl⟩ := hu
        refine ⟨c.d n, ?_⟩
        rw [J4Period.stepVal_periodic (X4a.flow_periodic c), (flow_step hq c n).1]
        norm_num
      · refine ⟨0, ?_⟩
        rw [flow_off c hu]
        norm_num
    have h1 := abs_le.1 (bound x d)
    rw [hΦ, hrf] at h1
    have a1 := pdir_mem d (R.Ta k' ℓ x)
    have a2 := pdir_mem d (R.Ta k ℓ x)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, a1.1, a1.2, a2.1, a2.2]
  have mean0 : ∑ x ∈ S, (R.V k' ℓ x - R.V k ℓ x) = 0 := by
    have h := fun k => R.V_mean k ℓ
    simp only [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hSdef] at h
    rw [Finset.sum_sub_distrib, h, h, sub_zero]
  have hne : S.Nonempty := by
    obtain ⟨y, hy, -⟩ := hrep 0
    exact ⟨y, (hS y).2 hy⟩
  have hD : |D0| ≤ 13 / 4 := by
    have hN : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
    have h1 : ∑ x ∈ S, ((R.V k' ℓ x - R.V k ℓ x) - D0) = -(S.card * D0) := by
      rw [Finset.sum_sub_distrib, mean0, Finset.sum_const, nsmul_eq_mul, zero_sub]
    have h2 : |∑ x ∈ S, ((R.V k' ℓ x - R.V k ℓ x) - D0)| ≤ S.card * (13 / 4) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun x _ => W x).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, abs_neg, abs_mul, abs_of_pos hN] at h2
    exact le_of_mul_le_mul_left h2 hN
  have h1 := abs_le.1 (W x0)
  have h2 := abs_le.1 hD
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end FinalRotors

#print axioms FinalRotors.incK_holds
