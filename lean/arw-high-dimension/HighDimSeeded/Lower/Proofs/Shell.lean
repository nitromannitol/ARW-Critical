/-
`rel:eq:shell` (o.307, o.316). In the tree of the release each address has its own data. So below
the first delivery of the window to a site `x` with `dist(j, x) = ℓ` a prescribed path of length `ℓ`
to `j` is followed with probability `((1-s) p / 2d)^ℓ`, independently of what makes that delivery
the first one. A path followed from one site of the shell excludes, for the sites which come later,
nothing but what is excluded already, so the successes count at most once, and on a success the
whole shell is charged.
-/
import HighDimSeeded.Lower.Cuts.Rules
import HighDimSeeded.Lower.Proofs.FixedFresh
import HighDimSeeded.Lower.Proofs.Fresh
import HighDimSeeded.Lower.Proofs.HeldRead
import HighDimSeeded.Lower.Proofs.Least
import HighDimSeeded.Lower.Proofs.Meas
import HighDimSeeded.Lower.Proofs.RunLocal
import HighDimSeeded.Lower.Proofs.Shared.LateRead
import HighDimSeeded.Lower.Proofs.Shared.RunTree
import HighDimSeeded.Lower.Proofs.Shared.TStep

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## Words of steps on the torus -/

private lemma valMinAbs_int (k : ℤ) :
    ((k : ZMod (2 * n + 2)).valMinAbs).natAbs ≤ k.natAbs :=
  ZMod.natAbs_min_of_le_div_two _ _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

/-- One step changes the distance by at most one. -/
private lemma tdist_step (j y : Torus d n) (e : Fin d × Bool) :
    tdist j y ≤ tdist j (tstep y e) + 1 := by
  have h1 : ∀ i, ((j i - y i).valMinAbs).natAbs
      ≤ ((j i - tstep y e i).valMinAbs).natAbs + if i = e.1 then 1 else 0 := by
    intro i
    by_cases hi : i = e.1
    · subst hi
      rw [ite_eq_left rfl]
      have ht : j e.1 - y e.1
          = (j e.1 - tstep y e e.1) + ((if e.2 then 1 else -1 : ℤ) : ZMod (2 * n + 2)) := by
        unfold tstep
        rw [Function.update_self]
        split_ifs <;> push_cast <;> ring
      rw [ht]
      refine (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans ?_)
      refine Nat.add_le_add_left ((valMinAbs_int _).trans ?_) _
      split_ifs <;> simp
    · rw [ite_eq_right hi, add_zero]
      unfold tstep
      rw [Function.update_of_ne hi]
  unfold tdist
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ e.1, ite_eq_left (Finset.mem_univ _)]

lemma tdist_word (j : Torus d n) (l : List (Fin d × Bool)) :
    ∀ y : Torus d n, l.foldl tstep y = j → tdist j y ≤ l.length := by
  induction l with
  | nil =>
    intro y h
    simp only [List.foldl_nil] at h
    subst h
    simp [tdist]
  | cons e l ih =>
    intro y h
    exact (tdist_step j y e).trans (Nat.succ_le_succ (ih _ h))

/-- A site at positive distance has a step towards `j`. -/
private lemma tdist_down (j y : Torus d n) (h : 0 < tdist j y) :
    ∃ e : Fin d × Bool, tdist j (tstep y e) + 1 ≤ tdist j y := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h)
  set z : ℤ := (j i - y i).valMinAbs with hz
  have hz0 : z ≠ 0 := fun h0 => hi (by rw [h0]; rfl)
  refine ⟨(i, decide (0 < z)), ?_⟩
  have hlt : ((j i - tstep y (i, decide (0 < z)) i).valMinAbs).natAbs + 1
      ≤ ((j i - y i).valMinAbs).natAbs := by
    have ht : j i - tstep y (i, decide (0 < z)) i
        = ((z - if 0 < z then 1 else -1 : ℤ) : ZMod (2 * n + 2)) := by
      have hc : ((z : ℤ) : ZMod (2 * n + 2)) = j i - y i := ZMod.coe_valMinAbs _
      unfold tstep
      rw [Function.update_self]
      split_ifs with h1 h2 h2 <;> simp only [decide_eq_true_eq] at h1
      all_goals first
        | exact absurd h2 h1
        | exact absurd h1 h2
        | (push_cast; rw [hc]; ring)
    rw [ht]
    refine (Nat.add_le_add_right (valMinAbs_int _) 1).trans ?_
    rw [← hz]
    split_ifs <;> omega
  unfold tdist
  have hrest : ∀ k ∈ Finset.univ.erase i,
      ((j k - tstep y (i, decide (0 < z)) k).valMinAbs).natAbs
        = ((j k - y k).valMinAbs).natAbs := by
    intro k hk
    unfold tstep
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
    (Finset.mem_univ i), Finset.sum_congr rfl hrest]
  omega

private lemma exists_word (j : Torus d n) :
    ∀ (k : ℕ) (y : Torus d n), tdist j y = k →
      ∃ l : List (Fin d × Bool), l.length = k ∧ l.foldl tstep y = j := by
  intro k
  induction k with
  | zero =>
    intro y h
    refine ⟨[], rfl, ?_⟩
    funext i
    have h0 := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)
    have := (ZMod.valMinAbs_eq_zero _).1 (Int.natAbs_eq_zero.1 h0)
    exact (sub_eq_zero.1 this).symm
  | succ k ih =>
    intro y h
    obtain ⟨e, he⟩ := tdist_down j y (by omega)
    have h2 := tdist_step j y e
    obtain ⟨l, hl, hw⟩ := ih (tstep y e) (by omega)
    exact ⟨e :: l, by simp [hl], hw⟩

private lemma word_injective (l : List (Fin d × Bool)) :
    Function.Injective fun y : Torus d n => l.foldl tstep y := by
  induction l with
  | nil => exact fun a b h => h
  | cons e l ih =>
    intro a b h
    have := congrArg (fun x => tstep x (e.1, !e.2)) (ih h)
    simpa only [tstep_back] using this

/-- The shell has at most `(2d)^ℓ` sites. -/
private lemma shell_card (j : Torus d n) (ℓ : ℕ) (w : Torus d n → Fin ℓ → Fin d × Bool)
    (S : Finset (Torus d n)) (hw : ∀ x ∈ S, (List.ofFn (w x)).foldl tstep x = j) :
    S.card ≤ (2 * d) ^ ℓ := by
  have h : S.card ≤ (Finset.univ : Finset (Fin ℓ → Fin d × Bool)).card := by
    refine Finset.card_le_card_of_injOn w (fun _ _ => Finset.mem_univ _) fun x hx y hy e => ?_
    refine word_injective (List.ofFn (w x)) ?_
    show (List.ofFn (w x)).foldl tstep x = (List.ofFn (w x)).foldl tstep y
    rw [hw x hx, e, hw y hy]
  simpa [Fintype.card_prod, mul_comm] using h

/-! ## Two facts on finite products -/

/-- Under a finite product of two laws, an event which does not see the coordinates of `T` and `U`
and an event which sees only them are independent. -/
private lemma indep_of_mix {ι α β : Type*} [Finite ι] [Fintype ι] [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (T U : Set ι) (A B : Set ((ι → α) × (ι → β)))
    (hA : ∀ z z' : (ι → α) × (ι → β), (∀ i ∉ T, z'.1 i = z.1 i) → (∀ i ∉ U, z'.2 i = z.2 i) →
      z ∈ A → z' ∈ A)
    (hB : ∀ z z' : (ι → α) × (ι → β), (∀ i ∈ T, z'.1 i = z.1 i) → (∀ i ∈ U, z'.2 i = z.2 i) →
      z ∈ B → z' ∈ B) :
    ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => ν)) (A ∩ B)
      = ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => ν)) A
        * ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => ν)) B := by
  classical
  set P := (Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => ν) with hP
  let mix : (ι → α) × (ι → β) → (ι → α) × (ι → β) → (ι → α) × (ι → β) := fun a b =>
    (fun i => if i ∈ T then b.1 i else a.1 i, fun i => if i ∈ U then b.2 i else a.2 i)
  let φ : ((ι → α) × (ι → β)) × ((ι → α) × (ι → β))
      → ((ι → α) × (ι → β)) × ((ι → α) × (ι → β)) := fun q => (mix q.1 q.2, mix q.2 q.1)
  have hinv : Function.Involutive φ := by
    intro q
    refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    all_goals simp only [φ, mix]
    all_goals split_ifs <;> rfl
  have hpt : ∀ a : (ι → α) × (ι → β), P {a} = (∏ i, μ {a.1 i}) * ∏ i, ν {a.2 i} := by
    intro a
    have e : ({a} : Set ((ι → α) × (ι → β))) = {a.1} ×ˢ {a.2} := by
      rw [Set.singleton_prod_singleton]
    rw [e, hP, Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton]
  have hswap : ∀ q, (P.prod P) {φ q} = (P.prod P) {q} := by
    intro q
    have e : ∀ r : ((ι → α) × (ι → β)) × ((ι → α) × (ι → β)),
        (P.prod P) {r} = P {r.1} * P {r.2} := by
      intro r
      rw [← Measure.prod_prod, Set.singleton_prod_singleton]
    rw [e, e, hpt, hpt, hpt, hpt, mul_mul_mul_comm,
      mul_mul_mul_comm (∏ i, μ {q.1.1 i})]
    congr 1
    all_goals rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [φ, mix]
      split_ifs
      · exact mul_comm _ _
      · rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [φ, mix]
      split_ifs
      · exact mul_comm _ _
      · rfl
  have hmap : (P.prod P).map φ = P.prod P := by
    refine Measure.ext_of_singleton fun q => ?_
    rw [Measure.map_apply (measurable_of_countable φ) (measurableSet_singleton q)]
    have e : φ ⁻¹' {q} = {φ q} := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => by rw [← h, hinv], fun h => by rw [h, hinv]⟩
    rw [e, hswap]
  have hpre : φ ⁻¹' (A ×ˢ B) = (A ∩ B) ×ˢ Set.univ := by
    ext q
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_univ, and_true, φ]
    refine and_congr ⟨fun h => hA _ _ (fun i hi => ?_) (fun i hi => ?_) h,
        fun h => hA _ _ (fun i hi => ?_) (fun i hi => ?_) h⟩
      ⟨fun h => hB _ _ (fun i hi => ?_) (fun i hi => ?_) h,
        fun h => hB _ _ (fun i hi => ?_) (fun i hi => ?_) h⟩
    all_goals simp [mix, hi]
  have h := Measure.map_apply (μ := P.prod P) (measurable_of_countable φ)
    (MeasurableSet.of_discrete (s := A ×ˢ B))
  rw [hmap, hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one] at h
  exact h.symm

/-- Finitely many distinct coordinates of a finite product are independent. -/
private lemma pi_forall_inj {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : κ → ι) (hf : Function.Injective f)
    (A : κ → Set α) :
    (Measure.pi fun _ : ι => μ) {z | ∀ k, z (f k) ∈ A k} = ∏ k, μ (A k) := by
  have e : {z : ι → α | ∀ k, z (f k) ∈ A k}
      = Set.univ.pi (Function.extend f A fun _ => Set.univ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : ∃ k, f k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [hf.extend_apply]
        exact h k
      · rw [Function.extend_apply' _ _ _ hi]
        exact Set.mem_univ _
    · intro h k
      have := h (f k)
      rwa [hf.extend_apply] at this
  rw [e, Measure.pi_pi]
  refine (Fintype.prod_of_injective f hf _ _ (fun i hi => ?_) fun k => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hi), measure_univ]
  · rw [hf.extend_apply]

/-! ## The run of the tree -/

private lemma shell_addrSite_snoc {b : ℕ} (σ : Steps d b) (j : Torus d n) (w : List (Fin 2))
    (i : Fin 2) (h : (w ++ [i]).length ≤ b) :
    addrSite tstep σ j (w ++ [i]) = tstep (addrSite tstep σ j w) (σ ⟨w ++ [i], h⟩) := by
  have e : (w ++ [i]).inits.tail = w.inits.tail ++ [w ++ [i]] := by
    rw [List.inits_append, List.tail_append_of_ne_nil (by cases w <;> simp)]
    rfl
  unfold addrSite
  rw [e, List.foldl_append, List.foldl_cons, List.foldl_nil, dite_eq_left h]

private lemma addrSite_eq {b : ℕ} (σ σ' : Steps d b) (j : Torus d n) (w : List (Fin 2))
    (h : ∀ v : Node b, v.1 <+: w → σ' v = σ v) :
    addrSite tstep σ' j w = addrSite tstep σ j w := by
  unfold addrSite
  refine List.foldl_ext _ _ _ fun x v hv => ?_
  have hv' : v <+: w := (List.mem_inits _ _).1 (List.mem_of_mem_tail hv)
  split_ifs with hl
  · rw [h ⟨v, hl⟩ hv']
  · rfl

private lemma runLevels_data {V : Type} [DecidableEq V] (π : List (Fin 2) → V) (H : Finset V)
    (D D' : List (Fin 2) → NodeDatum) (st : Conf V) (k : ℕ)
    (h : ∀ w : List (Fin 2), w.length ≤ k → D' w = D w) :
    runLevels π H D' st k = runLevels π H D st k := by
  induction k with
  | zero => simp only [runLevels, h [] (Nat.zero_le _)]
  | succ k ih =>
    have e := ih fun w hw => h w (hw.trans k.le_succ)
    simp only [runLevels, e]
    refine List.foldl_ext _ _ _ fun q w hw => ?_
    have hl := runLevels_length π H D st k w hw
    unfold runDeliver
    rw [h w hl.le]

private lemma mem_fold {V : Type} [DecidableEq V] (π : List (Fin 2) → V)
    (D : List (Fin 2) → NodeDatum) (w : List (Fin 2)) (h1 : (D w).1 = false)
    (h2 : (D w).2 0 = true) (l : List (List (Fin 2))) (q : Conf V × List (List (Fin 2)))
    (hw : w ∈ l ∨ w ++ [0] ∈ q.2) : w ++ [0] ∈ (l.foldl (runDeliver π ∅ D) q).2 := by
  induction l generalizing q with
  | nil => simpa using hw
  | cons u l ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    have hmono : ∀ x ∈ q.2, x ∈ (runDeliver π ∅ D q u).2 := by
      intro x hx
      unfold runDeliver
      rw [ite_eq_right (Finset.notMem_empty _)]
      exact List.mem_append_left _ hx
    rcases hw with hw | hw
    · rcases List.mem_cons.1 hw with rfl | hw
      · refine Or.inr ?_
        unfold runDeliver
        rw [ite_eq_right (Finset.notMem_empty _)]
        refine List.mem_append_right _ (List.mem_map.2 ⟨0, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩)
        · exact List.mem_finRange _
        · simp [h1, h2]
      · exact Or.inl hw
    · exact Or.inr (hmono _ hw)

/-- A line of deliveries which jump by their first particle stays pending. -/
private lemma line_pending {V : Type} [DecidableEq V] (π : List (Fin 2) → V)
    (D : List (Fin 2) → NodeDatum) (st : Conf V) (k : ℕ) (w : List (Fin 2))
    (hw : w ∈ (runLevels π ∅ D st k).2) (m : ℕ)
    (h : ∀ i < m, (D (w ++ List.replicate i 0)).1 = false
      ∧ (D (w ++ List.replicate i 0)).2 0 = true) :
    w ++ List.replicate m 0 ∈ (runLevels π ∅ D st (k + m)).2 := by
  induction m with
  | zero => simpa using hw
  | succ m ih =>
    have h0 := ih fun i hi => h i (hi.trans m.lt_succ_self)
    rw [List.replicate_succ', ← List.append_assoc]
    exact mem_fold π D _ (h m m.lt_succ_self).1 (h m m.lt_succ_self).2 _ _ (Or.inl h0)

private lemma zeros_prefix {u v : List (Fin 2)} {k : ℕ} (h : u <+: v ++ List.replicate k 0)
    (hl : v.length ≤ u.length) (hne : u ≠ v) :
    ∃ m, 1 ≤ m ∧ m ≤ k ∧ u = v ++ List.replicate m 0 := by
  obtain ⟨t, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append v _) h hl
  have ht := (List.prefix_append_right_inj v).1 h
  obtain ⟨hk, e⟩ := List.prefix_replicate_iff.1 ht
  refine ⟨t.length, ?_, hk, by rw [← e]⟩
  rcases t with _ | ⟨a, t⟩
  · exact absurd (List.append_nil v) hne
  · simp

/-! ## The shell in the tree -/

/-- The data of the tree: a direction and a datum for each address. -/
private abbrev Data (d N : ℕ) := Steps d (N + 1) × (Node (N + 1) → NodeDatum)

private noncomputable def dataLaw (d N : ℕ) (lam p : ℝ) : Measure (Data d N) :=
  (Measure.pi fun _ : Node (N + 1) => PointBound.unif d).prod
    (Measure.pi fun _ : Node (N + 1) => TreeLaw.nodeLaw lam p)

private lemma treeP_eq {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (N : ℕ) (j : Torus d n)
    (a : Torus d n → Bool) (P : Run d n N → Prop) :
    treeP lam p N j a P = dataLaw d N lam p
      {z | P (runSeen (addrSite tstep z.1 j) ∅ (extD z.2) (hitV {j} a) N)} := by
  have := PointBound.unif_prob hd
  have := TreeLaw.isProbabilityMeasure_nodeLaw (p := p) hlam
  have h2 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * d ≠ 0)
  have hcard : ((Fintype.card (Steps d (N + 1)) : ℕ) : ℝ≥0∞)⁻¹
      = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ ^ Fintype.card (Node (N + 1)) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm d 2,
      Nat.cast_pow, ← ENNReal.inv_pow]
  have hpt : ∀ σ : Steps d (N + 1), (Measure.pi fun _ : Node (N + 1) => PointBound.unif d) {σ}
      = ((Fintype.card (Steps d (N + 1)) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro σ
    rw [Measure.pi_singleton, hcard]
    simp only [PointBound.unif_singleton, Finset.prod_const, Finset.card_univ]
  unfold treeP dataLaw
  rw [Measure.prod_apply MeasurableSet.of_discrete, lintegral_fintype, div_eq_mul_inv,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => by rw [hpt]; rfl

/-- The probability that one delivery jumps by its first particle and keeps it. -/
private lemma node_jump {lam p : ℝ} (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    TreeLaw.nodeLaw lam p ({false} ×ˢ {f : Fin 2 → Bool | f 0 = true})
      = ENNReal.ofReal ((1 - sOf lam) * p) := by
  have hs := TreeLaw.sOf_mem_Icc hlam
  have := TreeLaw.isProbabilityMeasure_coin_sOf hlam
  have h1 : coin (sOf lam) {false} = ENNReal.ofReal (1 - sOf lam) := by
    rw [← ofReal_measureReal, TreeLaw.coin_real hs]
    rfl
  have h2 : (Measure.pi fun _ : Fin 2 => coin01 p) {f : Fin 2 → Bool | f 0 = true}
      = ENNReal.ofReal p := by
    have e : {f : Fin 2 → Bool | f 0 = true} = {f | ∀ _ : Unit, f 0 ∈ ({true} : Set Bool)} := by
      simp
    rw [e, pi_forall_inj (coin01 p) (fun _ : Unit => (0 : Fin 2)) (fun _ _ _ => rfl)
      (fun _ => {true}), Fintype.prod_unique, ← ofReal_measureReal, TreeLaw.coin01_real hp]
    rfl
  unfold TreeLaw.nodeLaw
  rw [Measure.prod_prod, h1, h2, ← ENNReal.ofReal_mul (by linarith [hs.2])]

/-- The tree form of `rel:eq:shell`. -/
private lemma tree_shell {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (j : Torus d n) (a : Torus d n → Bool) (b₀ K ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ x ∈ Finset.univ.filter (fun x => tdist j x = ℓ), treeP lam p (K + ℓ) j a
        (fun w => ∃ k : Fin (K + ℓ + 1), b₀ ≤ k.val ∧ k.val ≤ K ∧ x ∈ (w k).2)
      ≤ (((ENNReal.ofReal ((1 - sOf lam) * p) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹) ^ ℓ)⁻¹
          + ((2 * d) ^ ℓ : ℕ))
        * treeP lam p (K + ℓ) j a
          (fun w => ∃ k : Fin (K + ℓ + 1), b₀ ≤ k.val ∧ k.val ≤ K + ℓ ∧ j ∈ (w k).2) := by
  classical
  set N := K + ℓ with hN
  set S := Finset.univ.filter (fun x : Torus d n => tdist j x = ℓ) with hS
  have := PointBound.unif_prob hd
  have := TreeLaw.isProbabilityMeasure_nodeLaw (p := p) hlam
  set μ := dataLaw d N lam p with hμ
  have hword : ∀ x : Torus d n, ∃ w : Fin ℓ → Fin d × Bool,
      x ∈ S → (List.ofFn w).foldl tstep x = j := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨l, hl, hw⟩ := exists_word j ℓ x (Finset.mem_filter.1 hx).2
      subst hl
      exact ⟨l.get, fun _ => by rw [List.ofFn_get]; exact hw⟩
    · have : Nonempty (Fin d × Bool) := ⟨(⟨0, hd⟩, true)⟩
      exact ⟨fun _ => Classical.arbitrary _, fun h => absurd h hx⟩
  choose word hw using hword
  -- the events
  set site : Data d N → List (Fin 2) → Torus d n := fun z w => addrSite tstep z.1 j w with hsite
  set pend : Data d N → List (Fin 2) → Prop := fun z w =>
    w ∈ (runLevels (site z) ∅ (extD z.2) (hitV {j} a) (w.length - 1)).2 with hpend
  set late : Data d N → Node (N + 1) → Prop := fun z u =>
    b₀ + 1 ≤ u.1.length ∧ u.1.length ≤ K + 1 ∧ pend z u.1 with hlate
  let rk : Node (N + 1) → ℕ := fun u =>
    u.1.length * Fintype.card (Node (N + 1)) + (Fintype.equivFin (Node (N + 1)) u).val
  let nd : Node (N + 1) → ℕ → Node (N + 1) := fun u i =>
    if h : (u.1 ++ List.replicate i 0).length ≤ N + 1 then ⟨_, h⟩ else u
  set first : Torus d n → Node (N + 1) → Set (Data d N) := fun x u =>
    {z | late z u ∧ site z u.1 = x ∧ ∀ v, rk v < rk u → late z v → site z v.1 ≠ x} with hfirst
  set chain : Torus d n → Node (N + 1) → Set (Data d N) := fun x u =>
    {z | ∀ i : Fin ℓ, z.1 (nd u (i.val + 1)) = word x i
      ∧ z.2 (nd u i.val) ∈ ({false} ×ˢ {f : Fin 2 → Bool | f 0 = true} : Set NodeDatum)}
    with hchain
  set A : Torus d n → Node (N + 1) → Set (Data d N) := fun x u =>
    first x u ∩ {z | ∀ y ∈ S, ∀ v, rk v < rk u → z ∈ first y v → z ∉ chain y v} with hA
  set E : Torus d n → Set (Data d N) := fun x => {z | ∃ u, late z u ∧ site z u.1 = x} with hE
  set J : Set (Data d N) :=
    {z | ∃ u : Node (N + 1), b₀ + 1 ≤ u.1.length ∧ pend z u.1 ∧ site z u.1 = j} with hJ
  set c : ℝ≥0∞ := (ENNReal.ofReal ((1 - sOf lam) * p) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹) ^ ℓ with hc
  have hrk : ∀ u v : Node (N + 1), rk v < rk u → v.1.length ≤ u.1.length := by
    intro u v h
    by_contra hcon
    have h1 := Nat.mul_le_mul_right (Fintype.card (Node (N + 1))) (Nat.lt_of_not_le hcon)
    have h2 := (Fintype.equivFin (Node (N + 1)) u).isLt
    simp only [rk] at h
    rw [Nat.succ_mul] at h1
    omega
  have hrk_inj : ∀ u v : Node (N + 1), rk u = rk v → u = v := by
    intro u v h
    have hl : u.1.length = v.1.length := by
      rcases lt_trichotomy u.1.length v.1.length with h1 | h1 | h1
      · have := Nat.mul_le_mul_right (Fintype.card (Node (N + 1))) h1
        have h2 := (Fintype.equivFin (Node (N + 1)) u).isLt
        simp only [rk] at h
        rw [Nat.succ_mul] at this
        omega
      · exact h1
      · have := Nat.mul_le_mul_right (Fintype.card (Node (N + 1))) h1
        have h2 := (Fintype.equivFin (Node (N + 1)) v).isLt
        simp only [rk] at h
        rw [Nat.succ_mul] at this
        omega
    simp only [rk, hl] at h
    exact (Fintype.equivFin (Node (N + 1))).injective (Fin.ext (by omega))
  have hnd : ∀ (u : Node (N + 1)) (i : ℕ), u.1.length ≤ K + 1 → i ≤ ℓ →
      (nd u i).1 = u.1 ++ List.replicate i 0 := by
    intro u i hu hi
    have h : (u.1 ++ List.replicate i 0).length ≤ N + 1 := by
      rw [List.length_append, List.length_replicate]
      omega
    simp only [nd, dite_eq_left h]
  -- the path below a delivery
  have hpath : ∀ (z : Data d N) (x : Torus d n) (u : Node (N + 1)), u.1.length ≤ K + 1 →
      z ∈ chain x u → ∀ m ≤ ℓ, site z (u.1 ++ List.replicate m 0)
        = ((List.ofFn (word x)).take m).foldl tstep (site z u.1) := by
    intro z x u hu hz m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hm' : m < ℓ := hm
      have hlen : ((u.1 ++ List.replicate m 0) ++ [0]).length ≤ N + 1 := by
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega
      have hv : nd u (m + 1) = ⟨(u.1 ++ List.replicate m 0) ++ [0], hlen⟩ := by
        refine Subtype.ext ?_
        rw [hnd u (m + 1) hu hm, List.replicate_succ', ← List.append_assoc]
      have hstep := (hz ⟨m, hm'⟩).1
      simp only at hstep
      rw [hv] at hstep
      have htake : (List.ofFn (word x)).take (m + 1)
          = (List.ofFn (word x)).take m ++ [word x ⟨m, hm'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hm'), List.getElem_ofFn]
      rw [List.replicate_succ', ← List.append_assoc, htake, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ← ih hm'.le]
      simp only [hsite]
      rw [shell_addrSite_snoc z.1 j _ 0 hlen, hstep]
  -- a success is a delivery to `j`
  have hsucc : ∀ x ∈ S, ∀ u, first x u ∩ chain x u ⊆ J := by
    rintro x hx u z ⟨⟨⟨hu1, hu2, hu3⟩, hux, -⟩, hz⟩
    have hval := hnd u ℓ hu2 le_rfl
    have hlen : (nd u ℓ).1.length = u.1.length + ℓ := by
      rw [hval, List.length_append, List.length_replicate]
    refine ⟨nd u ℓ, by omega, ?_, ?_⟩
    · have hline := line_pending (site z) (extD z.2) (hitV {j} a) (u.1.length - 1) u.1 hu3 ℓ
        fun i hi => by
          have h := (hz ⟨i, hi⟩).2
          have hv := hnd u i hu2 hi.le
          have hle : (u.1 ++ List.replicate i 0).length ≤ N + 1 := hv ▸ (nd u i).2
          have e : extD z.2 (u.1 ++ List.replicate i 0) = z.2 (nd u i) := by
            unfold extD
            rw [dite_eq_left hle]
            exact congrArg z.2 (Subtype.ext hv.symm)
          rw [e]
          exact ⟨h.1, h.2⟩
      simp only [hpend]
      rw [hlen, hval, show u.1.length + ℓ - 1 = u.1.length - 1 + ℓ by omega]
      exact hline
    · rw [hval, hpath z x u hu2 hz ℓ le_rfl, hux,
        List.take_of_length_le (by rw [List.length_ofFn])]
      exact hw x hx
  -- the chain is independent of what comes before it
  have hind : ∀ x ∈ S, ∀ u, μ (A x u ∩ chain x u) = μ (A x u) * c := by
    intro x hx u
    by_cases hu : u.1.length ≤ K + 1
    swap
    · have e : A x u = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz => hu hz.1.1.2.1
      rw [e, Set.empty_inter, measure_empty, zero_mul]
    have hinj : ∀ s : ℕ, s ≤ 1 → Function.Injective fun i : Fin ℓ => nd u (i.val + s) := by
      intro s hs i k h
      have h' := congrArg (fun v : Node (N + 1) => v.1.length) h
      simp only at h'
      by_cases hs0 : ℓ = 0
      · omega
      have hi : i.val + s ≤ ℓ := by omega
      have hk : k.val + s ≤ ℓ := by omega
      rw [hnd u _ hu hi, hnd u _ hu hk] at h'
      simp only [List.length_append, List.length_replicate] at h'
      exact Fin.ext (by omega)
    have hC : μ (chain x u) = c := by
      have e : chain x u
          = {σ : Steps d (N + 1) | ∀ i : Fin ℓ, σ (nd u (i.val + 1)) ∈ ({word x i} : Set _)}
          ×ˢ {D : Node (N + 1) → NodeDatum | ∀ i : Fin ℓ, D (nd u (i.val + 0))
            ∈ ({false} ×ˢ {f : Fin 2 → Bool | f 0 = true} : Set NodeDatum)} := by
        ext z
        simp only [hchain, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, add_zero,
          forall_and]
      rw [e, hμ, dataLaw, Measure.prod_prod,
        pi_forall_inj (PointBound.unif d) _ (hinj 1 le_rfl) (fun i => {word x i}),
        pi_forall_inj (TreeLaw.nodeLaw lam p) _ (hinj 0 zero_le_one)
          (fun _ => ({false} ×ˢ {f : Fin 2 → Bool | f 0 = true}))]
      simp only [PointBound.unif_singleton, node_jump hlam ⟨hp.1.le, hp.2⟩, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [hc, mul_pow, mul_comm]
    set T : Set (Node (N + 1)) := {v | u.1 <+: v.1 ∧ v ≠ u} with hT
    set U : Set (Node (N + 1)) := {v | u.1 <+: v.1} with hU
    refine (indep_of_mix (PointBound.unif d) (TreeLaw.nodeLaw lam p) T U (A x u) (chain x u)
      ?_ ?_).trans (congrArg _ hC)
    swap
    · intro z z' h1 h2 hz i
      have hv : ∀ s ≤ ℓ, u.1 <+: (nd u s).1 := fun s hs => by
        rw [hnd u s hu hs]
        exact List.prefix_append _ _
      have hi := i.isLt
      have hne : nd u (i.val + 1) ≠ u := by
        intro h
        have h' := congrArg (fun v : Node (N + 1) => v.1.length) h
        simp only [hnd u (i.val + 1) hu (by omega), List.length_append,
          List.length_replicate] at h'
        omega
      rw [h1 _ ⟨hv _ (by omega), hne⟩, h2 _ (hv _ hi.le)]
      exact hz i
    intro z z' h1 h2 hz
    -- what agrees off the subtree of `u`
    have hsite_eq : ∀ v : List (Fin 2), v.length ≤ u.1.length → site z' v = site z v := by
      intro v hv
      refine addrSite_eq z.1 z'.1 j v fun q hq => h1 q ?_
      rintro ⟨hq1, hq2⟩
      exact hq2 (Subtype.ext (hq1.eq_of_length_le ((hq.length_le).trans hv)).symm)
    have hpend_eq : ∀ v : List (Fin 2), 1 ≤ v.length → v.length ≤ u.1.length →
        (pend z' v ↔ pend z v) := by
      intro v hv1 hv2
      have hD : ∀ w : List (Fin 2), w.length ≤ v.length - 1 → extD z'.2 w = extD z.2 w := by
        intro w hw'
        unfold extD
        split_ifs with hl
        · refine h2 _ fun hcon => ?_
          have := List.IsPrefix.length_le (show u.1 <+: w from hcon)
          omega
        · rfl
      have hπ : (runLevels (site z') ∅ (extD z.2) (hitV {j} a) (v.length - 1)).2
          = (runLevels (site z) ∅ (extD z.2) (hitV {j} a) (v.length - 1)).2 :=
        (runLevels_congr (site z) (site z') ∅ (extD z.2) (hitV {j} a) (hitV {j} a) Set.univ
          (v.length - 1) (fun w hw' => ⟨hsite_eq w (by omega), Set.mem_univ _⟩)
          (fun _ _ => rfl) _ le_rfl).1
      simp only [hpend]
      rw [runLevels_data (site z') ∅ (extD z.2) (extD z'.2) _ _ hD, hπ]
    have hfirst_eq : ∀ (y : Torus d n) (v : Node (N + 1)), v.1.length ≤ u.1.length →
        (z' ∈ first y v ↔ z ∈ first y v) := by
      intro y v hv
      have hl : ∀ q : Node (N + 1), q.1.length ≤ v.1.length → (late z' q ↔ late z q) := by
        intro q hq
        simp only [hlate]
        refine and_congr_right fun h3 => and_congr_right fun _ => ?_
        exact hpend_eq _ (by omega) (hq.trans hv)
      simp only [hfirst, Set.mem_ofPred_eq]
      rw [hl v le_rfl, hsite_eq _ hv]
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun q =>
        forall_congr' fun hq => ?_
      rw [hl q (hrk v q hq), hsite_eq _ ((hrk v q hq).trans hv)]
    obtain ⟨hz1, hz2⟩ := hz
    have hz1' : z' ∈ first x u := (hfirst_eq x u le_rfl).2 hz1
    refine ⟨hz1', fun y hy v hv hfv hcv => ?_⟩
    have hvl := hrk u v hv
    have hfv0 := (hfirst_eq y v hvl).1 hfv
    have hvK : v.1.length ≤ K + 1 := hfv0.1.2.1
    by_cases hmeet : ∃ s ≤ ℓ, u.1 <+: v.1 ++ List.replicate s 0
    · obtain ⟨s, hs, hpre⟩ := hmeet
      have hne : u.1 ≠ v.1 := fun h => by
        rw [Subtype.ext h] at hv
        exact lt_irrefl _ hv
      obtain ⟨m, hm1, hm2, hm⟩ := zeros_prefix hpre hvl hne
      have hmℓ : m ≤ ℓ := hm2.trans hs
      have h3 := hpath z' y v hvK hcv m hmℓ
      rw [← hm, hz1'.2.1, hfv.2.1] at h3
      have h4 : ((List.ofFn (word y)).drop m).foldl tstep x = j := by
        rw [h3, ← List.foldl_append, List.take_append_drop]
        exact hw y hy
      have h5 := tdist_word j _ x h4
      rw [List.length_drop, List.length_ofFn, (Finset.mem_filter.1 hx).2] at h5
      omega
    · refine hz2 y hy v hv hfv0 fun i => ?_
      have hi := i.isLt
      have hout : ∀ s ≤ ℓ, ¬ u.1 <+: (nd v s).1 := fun s hs h => by
        rw [hnd v s hvK hs] at h
        exact hmeet ⟨s, hs, h⟩
      have h3 := hcv i
      rw [h1 _ fun h => hout _ (by omega) h.1, h2 _ fun h => hout _ hi.le h] at h3
      exact h3
  -- the sum
  have hcover : ∀ x, E x ⊆ (⋃ u, A x u) ∪ (E x ∩ ⋃ y ∈ S, ⋃ v, first y v ∩ chain y v) := by
    intro x z hz
    obtain ⟨u0, hu0⟩ := hz
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun u => late z u ∧ site z u.1 = x) rk
      ⟨u0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu0⟩⟩
    have hu' := (Finset.mem_filter.1 hu).2
    have hf : z ∈ first x u := ⟨hu'.1, hu'.2, fun v hv hl hs =>
      Nat.not_le.2 hv (hmin v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, hs⟩))⟩
    by_cases h : ∀ y ∈ S, ∀ v, rk v < rk u → z ∈ first y v → z ∉ chain y v
    · exact Or.inl (Set.mem_iUnion.2 ⟨u, hf, h⟩)
    · push Not at h
      obtain ⟨y, hy, v, -, h1, h2⟩ := h
      exact Or.inr ⟨⟨u0, hu0⟩, Set.mem_iUnion₂.2 ⟨y, hy, Set.mem_iUnion.2 ⟨v, h1, h2⟩⟩⟩
  have hUJ : (⋃ y ∈ S, ⋃ v, first y v ∩ chain y v) ⊆ J :=
    Set.iUnion₂_subset fun y hy => Set.iUnion_subset fun v => hsucc y hy v
  have hdisj : ∑ q ∈ S ×ˢ Finset.univ, μ (A q.1 q.2 ∩ chain q.1 q.2) ≤ μ J := by
    rw [← measure_biUnion_finset _ fun _ _ => MeasurableSet.of_discrete]
    · refine measure_mono (Set.iUnion₂_subset fun q hq => ?_)
      exact fun z hz => hsucc q.1 (Finset.mem_product.1 hq).1 q.2 ⟨hz.1.1, hz.2⟩
    · rintro ⟨x, u⟩ hq ⟨y, v⟩ hr hne
      have hx := (Finset.mem_product.1 hq).1
      have hy := (Finset.mem_product.1 hr).1
      refine Set.disjoint_left.2 fun z h h' => ?_
      rcases lt_trichotomy (rk u) (rk v) with h1 | h1 | h1
      · exact h'.1.2 x hx u h1 h.1.1 h.2
      · have huv := hrk_inj u v h1
        subst huv
        have : x = y := h.1.1.2.1.symm.trans h'.1.1.2.1
        exact hne (by rw [this])
      · exact h.1.2 y hy v h1 h'.1.1 h'.2
  have hc0 : c ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero ?_ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)))
    have hs := (TreeLaw.sOf_mem hlam).2
    exact (ENNReal.ofReal_pos.2 (mul_pos (by linarith) hp.1)).ne'
  have hct : c ≠ ∞ := by
    have h2 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * d ≠ 0)
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 h2))
  have hsumA : ∑ x ∈ S, ∑ u, μ (A x u) ≤ c⁻¹ * μ J := by
    have h : (∑ x ∈ S, ∑ u, μ (A x u)) * c ≤ μ J := by
      refine le_trans (le_of_eq ?_) hdisj
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => (hind x hx u).symm
    rw [mul_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)).2 h
  have hE1 : ∀ x ∈ S, μ (E x) ≤ (∑ u, μ (A x u)) + μ J := by
    intro x _
    refine (measure_mono (hcover x)).trans ((measure_union_le _ _).trans ?_)
    refine add_le_add ?_ (measure_mono (Set.inter_subset_right.trans hUJ))
    exact measure_iUnion_fintype_le _ _
  have hcard : S.card ≤ (2 * d) ^ ℓ := shell_card j ℓ word S hw
  have hmain : ∑ x ∈ S, μ (E x) ≤ (c⁻¹ + ((2 * d) ^ ℓ : ℕ)) * μ J := by
    refine (Finset.sum_le_sum hE1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_mul]
    exact add_le_add hsumA (mul_le_mul_left (by exact_mod_cast hcard) _)
  -- back to the run
  have hrun : ∀ (z : Data d N) (k : Fin (N + 1)) (x : Torus d n),
      x ∈ (runSeen (site z) ∅ (extD z.2) (hitV {j} a) N k).2 ↔
        ∃ w ∈ (runLevels (site z) ∅ (extD z.2) (hitV {j} a) k.val).2, site z w = x :=
    fun z k x => List.mem_map
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    (hmain.trans (mul_le_mul_right ?_ _))
  · rw [treeP_eq hd hlam]
    refine congrArg μ (Set.ext fun z => ?_)
    constructor
    · rintro ⟨k, hk1, hk2, hk3⟩
      obtain ⟨w, hw1, hw2⟩ := (hrun z k x).1 hk3
      have hl := runLevels_length _ _ _ _ _ w hw1
      refine ⟨⟨w, by omega⟩, ⟨?_, ?_, ?_⟩, hw2⟩
      · show b₀ + 1 ≤ w.length
        omega
      · show w.length ≤ K + 1
        omega
      · show w ∈ (runLevels (site z) ∅ (extD z.2) (hitV {j} a) (w.length - 1)).2
        rw [show w.length - 1 = k.val by omega]
        exact hw1
    · rintro ⟨u, ⟨h1, h2, h3⟩, h4⟩
      refine ⟨⟨u.1.length - 1, by omega⟩, ?_, ?_, (hrun z _ x).2 ⟨u.1, h3, h4⟩⟩
      · show b₀ ≤ u.1.length - 1
        omega
      · show u.1.length - 1 ≤ K
        omega
  · rw [treeP_eq hd hlam]
    refine measure_mono fun z hz => ?_
    obtain ⟨u, h1, h3, h4⟩ := hz
    have h2 := u.2
    refine ⟨⟨u.1.length - 1, by omega⟩, ?_, ?_, (hrun z _ j).2 ⟨u.1, h3, h4⟩⟩
    · show b₀ ≤ u.1.length - 1
      omega
    · show u.1.length - 1 ≤ K + ℓ
      omega

end ArwHighDim.Seeded.Lower.LowerCut

namespace ArwHighDim.Seeded.Lower

open LowerCut

/-- `rel:eq:shell`, from the least action principle, measurability, the fresh instructions after
the weak stabilization and the release read as a tree. -/
theorem shellStmt_of (least : LeastStmt) (meas : MeasStmt) (fresh : FreshStmt)
    (held : HeldReadStmt) : ShellStmt := by
  intro lam hlam b₀ ℓ hℓ p₀ hp₀
  have hs := TreeLaw.sOf_mem hlam
  have hu : 0 < (1 - sOf lam) * p₀ := mul_pos (by linarith [hs.2]) hp₀
  obtain ⟨d₁, hd₁⟩ := shift_mem hlam
  refine ⟨((1 - sOf lam) * p₀)⁻¹ ^ ℓ + 1, d₁, fun d hd => ⟨0, fun n _ => ?_⟩⟩
  intro z p hz hp α j r
  obtain ⟨hd0, hr⟩ := hd₁ d hd
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hr z hz)
  have hp1 : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  have hp2 : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hp₀.trans_le hp.1, hp.2.le⟩
  have : IsProbabilityMeasure (lawT d n lam r p) := by
    have := isProbabilityMeasure_instrLaw d lam hd0 hlam
    have := TreeLaw.isProbabilityMeasure_coin hr'
    unfold lawT lawKV
    infer_instance
  set μ := lawT d n lam r p with hμ
  set S := Finset.univ.filter (fun x : Torus d n => tdist j x = ℓ) with hS
  -- the deliveries up to the depth `K`
  set lk : ℕ → Torus d n → Set (KEnvV (Torus d n) d) := fun K x =>
    {κ | κ ∈ visT α {j} j ∧ ∃ k, b₀ ≤ k ∧ k ≤ K ∧ x ∈ (relT α ∅ j κ k).2} with hlk
  have hmono : ∀ x, Monotone fun K => lk K x := by
    intro x K K' h κ hκ
    obtain ⟨h1, k, h2, h3, h4⟩ := hκ
    exact ⟨h1, k, h2, h3.trans h, h4⟩
  have hZ : ∀ x, lateEv α b₀ ∅ j x = ⋃ K, lk K x := by
    intro x
    ext κ
    simp only [lateEv, insert_empty_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, hlk]
    constructor
    · rintro ⟨h1, k, h2, h3⟩
      exact ⟨k, h1, k, h2, le_rfl, h3⟩
    · rintro ⟨K, h1, k, h2, _, h3⟩
      exact ⟨h1, k, h2, h3⟩
  set C : ℝ≥0∞ := ((ENNReal.ofReal ((1 - sOf lam) * p) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹) ^ ℓ)⁻¹
    + ((2 * d) ^ ℓ : ℕ) with hC
  have hK : ∀ K, ∑ x ∈ S, μ (lk K x) ≤ C * μ (lateEv α b₀ ∅ j j) := by
    intro K
    set N := K + ℓ with hN
    have hread : ∀ (x : Torus d n) (K' : ℕ), K' ≤ N → μ (lk K' x)
        = ∫⁻ κ, (visT α {j} j).indicator (fun κ => treeP lam p N j (sleepB α {j} κ)
            (fun w => ∃ k : Fin (N + 1), b₀ ≤ k.val ∧ k.val ≤ K' ∧ x ∈ (w k).2)) κ ∂μ := by
      intro x K' hK'
      rw [hμ, ← late_read least meas fresh held hd0 hlam hr' hp1 α j N]
      refine congrArg _ (Set.ext fun κ => and_congr_right fun _ => ?_)
      constructor
      · rintro ⟨k, h1, h2, h3⟩
        exact ⟨⟨k, by omega⟩, h1, h2, h3⟩
      · rintro ⟨k, h1, h2, h3⟩
        exact ⟨k.val, h1, h2, h3⟩
    have hmeas : ∀ f : (Torus d n → Bool) → ℝ≥0∞,
        AEMeasurable ((visT α {j} j).indicator fun κ => f (sleepB α {j} κ)) μ := by
      intro f
      refine (Measurable.indicator ?_ (meas d n α b₀ {j} j j).1).aemeasurable
      refine (Measurable.of_discrete (f := f)).comp (measurable_pi_iff.2 fun x => ?_)
      refine measurable_to_bool ?_
      have e : (fun κ => sleepB α {j} κ x) ⁻¹' {true}
          = ⋃ q : {q : Conf (Torus d n) × (Torus d n → ℕ) // q.1 x = none},
            {κ | holdT α {j} κ = q.1} := by
        ext κ
        simp only [sleepB, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
          Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨q, h⟩ => by rw [h]; exact q.2⟩
      rw [e]
      exact MeasurableSet.iUnion fun q => (meas d n α b₀ {j} j j).2.2.2.2.2 q.1.1 q.1.2
    have hN' : μ (lk N j) ≤ μ (lateEv α b₀ ∅ j j) := by
      refine measure_mono ?_
      rw [hZ j]
      exact Set.subset_iUnion (fun K => lk K j) N
    refine le_trans ?_ (mul_le_mul_right hN' C)
    rw [Finset.sum_congr rfl fun x _ => hread x K (by omega), hread j N le_rfl,
      ← lintegral_finsetSum' _ fun x _ => hmeas fun a => treeP lam p N j a
        (fun w => ∃ k : Fin (N + 1), b₀ ≤ k.val ∧ k.val ≤ K ∧ x ∈ (w k).2),
      ← lintegral_const_mul'' _ (hmeas fun a => treeP lam p N j a
        (fun w => ∃ k : Fin (N + 1), b₀ ≤ k.val ∧ k.val ≤ N ∧ j ∈ (w k).2))]
    refine lintegral_mono fun κ => ?_
    by_cases hv : κ ∈ visT α {j} j
    · simp only [Set.indicator_of_mem hv]
      have h := tree_shell (d := d) (n := n) hd0 hlam hp2 j (sleepB α {j} κ) b₀ K ℓ hℓ
      exact h
    · simp [Set.indicator_of_notMem hv]
  have hsum : ∑ x ∈ S, μ (lateEv α b₀ ∅ j x) ≤ C * μ (lateEv α b₀ ∅ j j) := by
    have e : ∀ x, μ (lateEv α b₀ ∅ j x) = ⨆ K, μ (lk K x) := fun x => by
      rw [hZ x]
      exact (hmono x).measure_iUnion
    rw [Finset.sum_congr rfl fun x _ => e x,
      ENNReal.finsetSum_iSup_of_monotone fun x _ _ h => measure_mono (hmono x h)]
    exact iSup_le hK
  -- to real numbers
  have hq : 0 < (1 - sOf lam) * p := mul_pos (by linarith [hs.2]) hp2.1
  have hD : (0 : ℝ) < ((2 * d) ^ ℓ : ℕ) := by
    have : 0 < (2 * d) ^ ℓ := pow_pos (by omega) _
    exact_mod_cast this
  have hCr : C = ENNReal.ofReal ((((1 - sOf lam) * p)⁻¹ ^ ℓ + 1) * (2 * d : ℝ) ^ ℓ) := by
    have h2 : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * d)
    have h3 : (2 * d : ℝ) = ((2 * d : ℕ) : ℝ) := by push_cast; ring
    have e1 : ENNReal.ofReal (((1 - sOf lam) * p)⁻¹ ^ ℓ)
        = (ENNReal.ofReal ((1 - sOf lam) * p) ^ ℓ)⁻¹ := by
      rw [ENNReal.ofReal_pow (inv_nonneg.2 hq.le), ENNReal.ofReal_inv_of_pos hq,
        ← ENNReal.inv_pow]
    have e2 : ENNReal.ofReal (((2 * d : ℕ) : ℝ) ^ ℓ) = ((2 * d : ℕ) : ℝ≥0∞) ^ ℓ := by
      rw [ENNReal.ofReal_pow h2.le, ENNReal.ofReal_natCast]
    have h4 : 0 ≤ ((1 - sOf lam) * p)⁻¹ ^ ℓ := pow_nonneg (inv_nonneg.2 hq.le) _
    rw [hC, h3, add_mul, one_mul, ENNReal.ofReal_add (mul_nonneg h4 (pow_nonneg h2.le _))
      (pow_nonneg h2.le _), ENNReal.ofReal_mul h4, e1, e2, Nat.cast_pow]
    congr 1
    have h5 : (((2 * d : ℕ) : ℝ≥0∞))⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 (by exact_mod_cast h2.ne')
    rw [ENNReal.inv_pow, ENNReal.mul_inv (Or.inr h5) (Or.inl ENNReal.ofReal_ne_top), inv_inv,
      mul_pow, ← ENNReal.inv_pow]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (hCr ▸ ENNReal.ofReal_ne_top)
    (measure_ne_top μ _)) hsum
  rw [ENNReal.toReal_sum fun x _ => measure_ne_top μ _, ENNReal.toReal_mul, hCr,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  refine hreal.trans ?_
  unfold Zj
  rw [← measureReal_def, ← hμ]
  have hle : ((1 - sOf lam) * p)⁻¹ ^ ℓ ≤ ((1 - sOf lam) * p₀)⁻¹ ^ ℓ := by
    refine pow_le_pow_left₀ (by positivity) (inv_anti₀ hu ?_) _
    exact mul_le_mul_of_nonneg_left hp.1 (by linarith [hs.2])
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ?_)
    measureReal_nonneg
  positivity

theorem ShellStmt_holds : ShellStmt :=
  shellStmt_of LeastStmt_holds MeasStmt_holds (FreshStmt_of LeastStmt_holds MeasStmt_holds)
    (heldReadStmt_of ShiftStmt_holds FixedFreshStmt_holds RunLocalStmt_holds)

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.ShellStmt_holds
