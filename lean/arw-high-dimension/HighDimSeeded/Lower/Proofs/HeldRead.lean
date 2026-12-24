/-
The release with sites held has the law of the tree run with independent uniform directions.

First the run on the torus, by generations and from the front of the queue, is compared with the
run on tree data, one delivery at a time (`core_gen`). Then the tree data are replaced by the
directions and the data of the addresses.
-/
import HighDimSeeded.Lower.Cuts.Interp
import HighDimSeeded.Lower.Proofs.Shared.OneDelivery
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw
import HighDimSeeded.Proofs.ReleaseLaw

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## The torus side, with counters at `0` -/

/-- A state and the pending sites. -/
abbrev Stage (d n : ℕ) := Conf (Torus d n) × List (Torus d n)

/-- The deliveries to the sites of `ys`, on the stacks `i`. -/
noncomputable def foldI (H : Set (Torus d n)) (i : Ins d n) (c : Conf (Torus d n))
    (ys acc : List (Torus d n)) :=
  ys.foldl (deliverW tstep (envOf i) H) ((c, fun _ => 0), acc)

/-- The generations which follow the state `c` with the pending sites `q`. -/
noncomputable def lvW (H : Set (Torus d n)) :
    Ins d n → Conf (Torus d n) → List (Torus d n) → ℕ → Stage d n
  | _, c, q, 0 => (c, q)
  | i, c, q, k + 1 =>
    lvW H (shiftK (envOf i) (foldI H i c q []).1.2)
      (foldI H i c q []).1.1 (foldI H i c q []).2 k

/-- What `Φ` sees after the deliveries to `ys`. -/
noncomputable def genE (H : Set (Torus d n)) (ys : List (Torus d n)) (c : Conf (Torus d n))
    (acc : List (Torus d n))
    (Φ : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) (i : Ins d n) : ℝ≥0∞ :=
  Φ (foldI H i c ys acc).1.1 (foldI H i c ys acc).2
    (shiftK (envOf i) (foldI H i c ys acc).1.2)

lemma shiftK_zero (i : Ins d n) : shiftK (envOf i) (fun _ => 0) = i := by
  unfold shiftK envOf
  simp

lemma shiftK_shiftK (κ : KEnvV (Torus d n) d) (m m' : Torus d n → ℕ) :
    shiftK (envOf (shiftK κ m)) m' = shiftK κ (m + m') := by
  refine Prod.ext (funext fun x => funext fun k => ?_) (funext fun x => funext fun k => ?_)
  · show κ.1.2 x (m x + (m' x + k)) = κ.1.2 x ((m + m') x + k)
    rw [Pi.add_apply, add_assoc]
  · show κ.2 x (m x + (m' x + k)) = κ.2 x ((m + m') x + k)
    rw [Pi.add_apply, add_assoc]

lemma localW_shift (shift : ShiftStmt) (κ : KEnvV (Torus d n) d) (H : Set (Torus d n))
    (y : Torus d n) (c : Conf (Torus d n)) (m : Torus d n → ℕ) :
    localW tstep κ H y (c, m)
      = (((localW tstep (envOf (shiftK κ m)) H y (c, fun _ => 0)).1.1,
          m + (localW tstep (envOf (shiftK κ m)) H y (c, fun _ => 0)).1.2),
        (localW tstep (envOf (shiftK κ m)) H y (c, fun _ => 0)).2) :=
  shift (Torus d n) d tstep κ H y c m (fun _ => false) 0

lemma foldW_shift (shift : ShiftStmt) (H : Set (Torus d n)) (ys : List (Torus d n)) :
    ∀ (κ : KEnvV (Torus d n) d) (c : Conf (Torus d n)) (m : Torus d n → ℕ)
      (l : List (Torus d n)),
      ys.foldl (deliverW tstep κ H) ((c, m), l)
        = (((foldI H (shiftK κ m) c ys l).1.1, m + (foldI H (shiftK κ m) c ys l).1.2),
            (foldI H (shiftK κ m) c ys l).2) := by
  induction ys with
  | nil =>
    intro κ c m l
    have : (m + fun _ => 0) = m := add_zero m
    simp [foldI, this]
  | cons y ys ih =>
    intro κ c m l
    set t := localW tstep (envOf (shiftK κ m)) H y
      (Function.update c y (arrive (c y)), fun _ => 0) with ht
    have h1 : deliverW tstep κ H ((c, m), l) y = ((t.1.1, m + t.1.2), l ++ t.2) := by
      unfold deliverW
      rw [localW_shift shift]
    have h2 : foldI H (shiftK κ m) c (y :: ys) l
        = ys.foldl (deliverW tstep (envOf (shiftK κ m)) H) ((t.1.1, t.1.2), l ++ t.2) := rfl
    rw [List.foldl_cons, h1, ih, h2, ih, shiftK_shiftK]
    simp only [add_assoc]

lemma genE_cons (shift : ShiftStmt) (H : Set (Torus d n)) (y : Torus d n)
    (ys : List (Torus d n)) (c : Conf (Torus d n)) (acc : List (Torus d n))
    (Φ : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞) (i : Ins d n) :
    genE H (y :: ys) c acc Φ i
      = genE H ys (localW tstep (envOf i) H y
            (Function.update c y (arrive (c y)), fun _ => 0)).1.1
          (acc ++ (localW tstep (envOf i) H y
            (Function.update c y (arrive (c y)), fun _ => 0)).2) Φ
          (shiftK (envOf i) (localW tstep (envOf i) H y
            (Function.update c y (arrive (c y)), fun _ => 0)).1.2) := by
  set t := localW tstep (envOf i) H y
    (Function.update c y (arrive (c y)), fun _ => 0) with ht
  have h : foldI H i c (y :: ys) acc
      = ys.foldl (deliverW tstep (envOf i) H) ((t.1.1, t.1.2), acc ++ t.2) := rfl
  unfold genE
  rw [h, foldW_shift shift]
  simp only [shiftK_shiftK]

lemma measurable_genE (shift : ShiftStmt) (H : Set (Torus d n)) (ys : List (Torus d n)) :
    ∀ (c : Conf (Torus d n)) (acc : List (Torus d n))
      (Φ : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞),
      (∀ c l, Measurable (Φ c l)) → Measurable (genE H ys c acc Φ) := by
  induction ys with
  | nil =>
    intro c acc Φ hΦ
    have : genE H [] c acc Φ = Φ c acc := by
      funext i
      show Φ c acc (shiftK (envOf i) (fun _ => 0)) = Φ c acc i
      rw [shiftK_zero]
    rw [this]
    exact hΦ _ _
  | cons y ys ih =>
    intro c acc Φ hΦ
    rw [funext (genE_cons shift H y ys c acc Φ)]
    exact (measurable_out H y (Function.update c y (arrive (c y)))
      (fun c' l i => genE H ys c' (acc ++ l) Φ i) fun c' l => ih _ _ _ hΦ).comp measurable_envOf

lemma lvW_succ (H : Set (Torus d n)) (i : Ins d n) (c : Conf (Torus d n))
    (q : List (Torus d n)) (k : ℕ) :
    lvW H i c q (k + 1) = lvW H (shiftK (envOf i) (foldI H i c q []).1.2)
      (foldI H i c q []).1.1 (foldI H i c q []).2 k := rfl

lemma lvW_cons (H : Set (Torus d n)) (i : Ins d n) (c : Conf (Torus d n))
    (q : List (Torus d n)) (k : ℕ) :
    (fun j : Fin (k + 2) => lvW H i c q j)
      = Fin.cons (α := fun _ : Fin (k + 2) => Stage d n) (c, q) (fun j : Fin (k + 1) =>
          lvW H (shiftK (envOf i) (foldI H i c q []).1.2)
            (foldI H i c q []).1.1 (foldI H i c q []).2 j) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl

lemma measurable_lvW (shift : ShiftStmt) (H : Set (Torus d n)) (k : ℕ) :
    ∀ (c : Conf (Torus d n)) (q : List (Torus d n)) (G : (Fin (k + 1) → Stage d n) → ℝ≥0∞),
      Measurable fun i => G (fun j => lvW H i c q j) := by
  induction k with
  | zero =>
    intro c q G
    have : ∀ i : Ins d n, (fun j : Fin 1 => lvW H i c q j) = fun _ => (c, q) := by
      intro i
      funext j
      rw [Fin.val_eq_zero j]
      rfl
    simp only [this]
    exact measurable_const
  | succ k ih =>
    intro c q G
    simp only [lvW_cons]
    exact measurable_genE shift H q c []
      (fun c' l i => G (Fin.cons (α := fun _ : Fin (k + 2) => Stage d n) (c, q)
        fun j => lvW H i c' l j)) fun c' l => ih c' l fun R => G (Fin.cons (c, q) R)

/-! ## The tree side -/

open Classical in
/-- The number of jumps of one delivery. -/
noncomputable def hNum (H : Set (Torus d n)) (c : Conf (Torus d n)) (y : Torus d n)
    (D : TreeDatum d) : ℕ :=
  if y ∈ H then (if c y = some 0 then 0 else 1)
  else 1 + (if c y = none then 1 else 0) - (if D.1 then 1 else 0)

/-- One delivery on the data `t`. -/
noncomputable def hDeliver (H : Set (Torus d n)) (t : List (Fin 2) → TreeDatum d)
    (q : Conf (Torus d n) × List (Torus d n × List (Fin 2))) (v : Torus d n × List (Fin 2)) :
    Conf (Torus d n) × List (Torus d n × List (Fin 2)) :=
  (Function.update q.1 v.1 (drawVal H v.1 (t v.2)),
    q.2 ++ treeKids v.1 v.2 (t v.2) (hNum H q.1 v.1 (t v.2)))

/-- The deliveries to `ys`. -/
noncomputable def hFold (H : Set (Torus d n)) (t : List (Fin 2) → TreeDatum d)
    (c : Conf (Torus d n)) (ys acc : List (Torus d n × List (Fin 2))) :=
  ys.foldl (hDeliver H t) (c, acc)

/-- The generations which follow. -/
noncomputable def hlv (H : Set (Torus d n)) (t : List (Fin 2) → TreeDatum d) :
    Conf (Torus d n) → List (Torus d n × List (Fin 2)) → ℕ → Stage d n
  | c, q, 0 => (c, q.map Prod.fst)
  | c, q, k + 1 => hlv H t (hFold H t c q []).1 (hFold H t c q []).2 k

/-- The states which occur: held sites may keep one particle. -/
def GoodH (H : Set (Torus d n)) (c : Conf (Torus d n)) : Prop :=
  ∀ y, c y = none ∨ c y = some 0 ∨ (y ∈ H ∧ c y = some 1)

lemma good_drawVal (H : Set (Torus d n)) (y : Torus d n) (D : TreeDatum d) :
    drawVal H y D = none ∨ drawVal H y D = some 0 ∨ (y ∈ H ∧ drawVal H y D = some 1) := by
  by_cases hy : y ∈ H
  · exact Or.inr (Or.inr ⟨hy, by simp [drawVal, hy]⟩)
  · cases h : D.1
    · exact Or.inr (Or.inl (by simp [drawVal, hy, h]))
    · exact Or.inl (by simp [drawVal, hy, h])

lemma good_update {H : Set (Torus d n)} {c : Conf (Torus d n)} (hc : GoodH H c) (y : Torus d n)
    (D : TreeDatum d) : GoodH H (Function.update c y (drawVal H y D)) := by
  intro x
  by_cases h : x = y
  · subst h
    rw [Function.update_self]
    exact good_drawVal H x D
  · rw [Function.update_of_ne h]
    exact hc x

lemma drawNum_eq {H : Set (Torus d n)} {c : Conf (Torus d n)} (hc : GoodH H c) (y : Torus d n)
    (D : TreeDatum d) : drawNum H y D (if c y = some 0 then 1 else 2) = hNum H c y D := by
  by_cases hy : y ∈ H
  · by_cases h : c y = some 0 <;> simp [drawNum, hNum, hy, h]
  · rcases hc y with h | h | h
    · simp [drawNum, hNum, hy, h]
    · simp [drawNum, hNum, hy, h]
    · exact absurd h.1 hy

/-! ### What the addresses are -/

lemma mem_treeKids_snd {y : Torus d n} {w : List (Fin 2)} {D : TreeDatum d} {m : ℕ}
    {u : Torus d n × List (Fin 2)} (hu : u ∈ treeKids y w D m) : ∃ i, u.2 = w ++ [i] := by
  simp only [treeKids, List.mem_map] at hu
  obtain ⟨i, _, rfl⟩ := hu
  exact ⟨i, rfl⟩

lemma nodup_treeKids_snd (y : Torus d n) (w : List (Fin 2)) (D : TreeDatum d) (m : ℕ) :
    ((treeKids y w D m).map Prod.snd).Nodup := by
  unfold treeKids
  rw [List.map_map]
  refine List.Nodup.map (fun i j h => ?_) ((List.nodup_finRange 2).filter _)
  have h' : w ++ [i] = w ++ [j] := h
  simpa using h'

lemma mem_hFold (H : Set (Torus d n)) (t : List (Fin 2) → TreeDatum d)
    (ys : List (Torus d n × List (Fin 2))) :
    ∀ (c : Conf (Torus d n)) (acc : List (Torus d n × List (Fin 2)))
      (u : Torus d n × List (Fin 2)), u ∈ (hFold H t c ys acc).2 →
        u ∈ acc ∨ ∃ v ∈ ys, ∃ i, u.2 = v.2 ++ [i] := by
  induction ys with
  | nil => exact fun c acc u hu => Or.inl hu
  | cons y ys ih =>
    intro c acc u hu
    rcases ih _ _ u hu with h | ⟨v, hv, i, hi⟩
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons_self .., mem_treeKids_snd h⟩
    · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, i, hi⟩

lemma hFold_congr (H : Set (Torus d n)) {t t' : List (Fin 2) → TreeDatum d}
    (ys : List (Torus d n × List (Fin 2))) :
    ∀ (c : Conf (Torus d n)) (acc : List (Torus d n × List (Fin 2))),
      (∀ u ∈ ys, t u.2 = t' u.2) → hFold H t c ys acc = hFold H t' c ys acc := by
  induction ys with
  | nil => exact fun _ _ _ => rfl
  | cons y ys ih =>
    intro c acc h
    have h1 : hDeliver H t (c, acc) y = hDeliver H t' (c, acc) y := by
      unfold hDeliver
      rw [h y (List.mem_cons_self ..)]
    unfold hFold
    rw [List.foldl_cons, List.foldl_cons, h1]
    exact ih _ _ fun u hu => h u (List.mem_cons_of_mem _ hu)

/-- `k` generations read the data of `k` lengths of addresses. -/
lemma hlv_congr (H : Set (Torus d n)) {t t' : List (Fin 2) → TreeDatum d} (k : ℕ) :
    ∀ (L : ℕ) (c : Conf (Torus d n)) (q : List (Torus d n × List (Fin 2))),
      (∀ u ∈ q, u.2.length = L) →
      (∀ w : List (Fin 2), L ≤ w.length → w.length < L + k → t w = t' w) →
      hlv H t c q k = hlv H t' c q k := by
  induction k with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ k ih =>
    intro L c q hq h
    have e : hFold H t c q [] = hFold H t' c q [] :=
      hFold_congr H q c [] fun u hu => h _ (hq u hu).ge (by rw [hq u hu]; omega)
    show hlv H t (hFold H t c q []).1 (hFold H t c q []).2 k
      = hlv H t' (hFold H t' c q []).1 (hFold H t' c q []).2 k
    rw [← e]
    refine ih (L + 1) _ _ (fun u hu => ?_) fun w h1 h2 => h w (by omega) (by omega)
    rcases mem_hFold H t q c [] u hu with h0 | ⟨v, hv, i, hi⟩
    · exact absurd h0 List.not_mem_nil
    · rw [hi, List.length_append, hq v hv]
      rfl

/-! ### Measurability and resampling -/

lemma measurable_hFold (H : Set (Torus d n)) (ys : List (Torus d n × List (Fin 2))) :
    ∀ (c : Conf (Torus d n)) (acc : List (Torus d n × List (Fin 2)))
      (Φ : Conf (Torus d n) × List (Torus d n × List (Fin 2)) →
        (List (Fin 2) → TreeDatum d) → ℝ≥0∞),
      (∀ q, Measurable (Φ q)) → Measurable fun t => Φ (hFold H t c ys acc) t := by
  induction ys with
  | nil => exact fun c acc Φ hΦ => hΦ _
  | cons y ys ih =>
    intro c acc Φ hΦ
    exact measurable_bind' (f := fun t : List (Fin 2) → TreeDatum d => t y.2)
      (fun D => by
        have hm : Measurable fun t : List (Fin 2) → TreeDatum d => t y.2 := measurable_pi_apply _
        exact hm (measurableSet_singleton D))
      (g := fun D t => Φ (hFold H t (Function.update c y.1 (drawVal H y.1 D)) ys
        (acc ++ treeKids y.1 y.2 D (hNum H c y.1 D))) t)
      fun D => ih _ _ Φ hΦ

lemma hlv_cons (H : Set (Torus d n)) (t : List (Fin 2) → TreeDatum d) (c : Conf (Torus d n))
    (q : List (Torus d n × List (Fin 2))) (k : ℕ) :
    (fun j : Fin (k + 2) => hlv H t c q j)
      = Fin.cons (α := fun _ : Fin (k + 2) => Stage d n) (c, q.map Prod.fst)
          (fun j : Fin (k + 1) => hlv H t (hFold H t c q []).1 (hFold H t c q []).2 j) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl

lemma measurable_hlv (H : Set (Torus d n)) (k : ℕ) :
    ∀ (c : Conf (Torus d n)) (q : List (Torus d n × List (Fin 2)))
      (G : (Fin (k + 1) → Stage d n) → ℝ≥0∞),
      Measurable fun t : List (Fin 2) → TreeDatum d => G (fun j => hlv H t c q j) := by
  induction k with
  | zero =>
    intro c q G
    have : ∀ t : List (Fin 2) → TreeDatum d,
        (fun j : Fin 1 => hlv H t c q j) = fun _ => (c, q.map Prod.fst) := by
      intro t
      funext j
      rw [Fin.val_eq_zero j]
      rfl
    simp only [this]
    exact measurable_const
  | succ k ih =>
    intro c q G
    simp only [hlv_cons]
    exact measurable_hFold H q c []
      (fun p t => G (Fin.cons (α := fun _ : Fin (k + 2) => Stage d n) (c, q.map Prod.fst)
        fun j => hlv H t p.1 p.2 j)) fun p => ih p.1 p.2 fun R => G (Fin.cons _ R)

lemma prob_drawLaw {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    IsProbabilityMeasure (drawLaw d lam p) := by
  have := prob_dirLaw hd
  have := TreeLaw.isProbabilityMeasure_coin_sOf hlam
  unfold drawLaw
  infer_instance

lemma prob_treeLaw {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    IsProbabilityMeasure (treeLaw d lam p) := by
  have := prob_drawLaw (p := p) hd hlam
  show IsProbabilityMeasure (Measure.infinitePi fun _ : List (Fin 2) => drawLaw d lam p)
  infer_instance

/-- One coordinate of the tree data may be drawn first. -/
lemma lintegral_resample {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (w : List (Fin 2))
    (F : (List (Fin 2) → TreeDatum d) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ t, F t ∂treeLaw d lam p
      = ∫⁻ D, ∫⁻ t, F (Function.update t w D) ∂treeLaw d lam p ∂drawLaw d lam p := by
  have := prob_drawLaw (p := p) hd hlam
  have := prob_treeLaw (p := p) hd hlam
  have h : MeasurePreserving
      (fun q : (List (Fin 2) → TreeDatum d) × TreeDatum d => Function.update q.1 w q.2)
      ((treeLaw d lam p).prod (drawLaw d lam p)) (treeLaw d lam p) :=
    ArwHighDim.Seeded.ReleaseLaw.measurePreserving_update_infinitePi
      (fun _ : List (Fin 2) => drawLaw d lam p) w
  rw [← h.lintegral_comp hF]
  exact lintegral_prod_symm' _ (hF.comp h.measurable)

/-! ## The comparison -/

section
variable {lam r p : ℝ} (shift : ShiftStmt) (hF : FixedFreshStmt) (hL : RunLocalStmt)
  (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
include shift hF hL hd hlam hr hp

lemma core_gen (H : Set (Torus d n)) (m : ℕ) :
    ∀ (L : ℕ) (c : Conf (Torus d n)) (q : List (Torus d n × List (Fin 2))), GoodH H c →
      (q.map Prod.snd).Nodup → (∀ u ∈ q, u.2.length = L) →
      ∀ g : (Fin (m + 1) → Stage d n) → ℝ≥0∞,
        ∫⁻ κ, g (fun k => lvW H (insOf κ) c (q.map Prod.fst) k) ∂lawT d n lam r p
          = ∫⁻ t, g (fun k => hlv H t c q k) ∂treeLaw d lam p := by
  have := prob_lawT (n := n) (p := p) hd hlam hr
  have := prob_treeLaw (p := p) hd hlam
  induction m with
  | zero =>
    intro L c q _ _ _ g
    have h1 : ∀ i : Ins d n, (fun k : Fin 1 => lvW H i c (q.map Prod.fst) k)
        = fun _ => (c, q.map Prod.fst) := by
      intro i
      funext k
      rw [Fin.val_eq_zero k]
      rfl
    have h2 : ∀ t : List (Fin 2) → TreeDatum d, (fun k : Fin 1 => hlv H t c q k)
        = fun _ => (c, q.map Prod.fst) := by
      intro t
      funext k
      rw [Fin.val_eq_zero k]
      rfl
    simp only [h1, h2, lintegral_const, measure_univ]
  | succ m ih =>
    intro L c q hc hq hlen g
    have inner : ∀ G : (Fin (m + 1) → Stage d n) → ℝ≥0∞,
        ∀ (ys : List (Torus d n × List (Fin 2))) (c' : Conf (Torus d n))
          (acc : List (Torus d n × List (Fin 2))), GoodH H c' →
          (ys.map Prod.snd).Nodup → (∀ u ∈ ys, u.2.length = L) →
          (acc.map Prod.snd).Nodup →
          (∀ a ∈ acc, a.2.length = L + 1 ∧ a.2.dropLast ∉ ys.map Prod.snd) →
          ∫⁻ κ, genE H (ys.map Prod.fst) c' (acc.map Prod.fst)
              (fun c'' l i => G (fun k => lvW H i c'' l k)) (insOf κ) ∂lawT d n lam r p
            = ∫⁻ t, G (fun k => hlv H t (hFold H t c' ys acc).1 (hFold H t c' ys acc).2 k)
                ∂treeLaw d lam p := by
      intro G ys
      induction ys with
      | nil =>
        intro c' acc hc' _ _ hacc hall
        have e : ∀ i : Ins d n, genE H [] c' (acc.map Prod.fst)
              (fun c'' l i => G (fun k => lvW H i c'' l k)) i
            = G (fun k => lvW H i c' (acc.map Prod.fst) k) := by
          intro i
          show G (fun k => lvW H (shiftK (envOf i) (fun _ => 0)) c' (acc.map Prod.fst) k) = _
          rw [shiftK_zero]
        simp only [List.map_nil, e]
        exact ih (L + 1) c' acc hc' hacc (fun a ha => (hall a ha).1) G
      | cons y ys ihy =>
        intro c' acc hc' hys hylen hacc hall
        have hyL : y.2.length = L := hylen y (List.mem_cons_self ..)
        rw [List.map_cons, List.nodup_cons] at hys
        set Φ : Conf (Torus d n) → List (Torus d n) → Ins d n → ℝ≥0∞ :=
          fun c'' l i => G (fun k => lvW H i c'' l k) with hΦ
        have hΦm : ∀ c l, Measurable (Φ c l) := fun c l => measurable_lvW shift H m c l G
        have hst : c' y.1 = none ∨ c' y.1 = some 0 ∨ c' y.1 = some 1 := by
          rcases hc' y.1 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h.2)
        have step : ∫⁻ κ, genE H ((y :: ys).map Prod.fst) c' (acc.map Prod.fst) Φ (insOf κ)
              ∂lawT d n lam r p
            = ∫⁻ D, ∫⁻ κ, genE H (ys.map Prod.fst) (Function.update c' y.1 (drawVal H y.1 D))
                ((acc ++ treeKids y.1 y.2 D (hNum H c' y.1 D)).map Prod.fst) Φ (insOf κ)
                  ∂lawT d n lam r p ∂drawLaw d lam p := by
          have e : ∀ κ : KEnvV (Torus d n) d,
              genE H ((y :: ys).map Prod.fst) c' (acc.map Prod.fst) Φ (insOf κ)
                = genE H (ys.map Prod.fst)
                    (localW tstep κ H y.1
                      (Function.update c' y.1 (arrive (c' y.1)), fun _ => 0)).1.1
                    (acc.map Prod.fst ++ (localW tstep κ H y.1
                      (Function.update c' y.1 (arrive (c' y.1)), fun _ => 0)).2) Φ
                    (shiftK κ (localW tstep κ H y.1
                      (Function.update c' y.1 (arrive (c' y.1)), fun _ => 0)).1.2) := by
            intro κ
            rw [List.map_cons, genE_cons shift]
            rfl
          rw [lintegral_congr e]
          refine (oneArrival hF hL hd hlam hr hp H y.1 c' hst
            (fun c'' l i => genE H (ys.map Prod.fst) c'' (acc.map Prod.fst ++ l) Φ i)
            (fun c'' l => measurable_genE shift H _ _ _ _ hΦm)).trans ?_
          refine lintegral_congr fun D => lintegral_congr fun κ => ?_
          rw [List.map_append, drawNum_eq hc', drawJumps_eq y.1 y.2]
        rw [step]
        have next : ∀ D : TreeDatum d,
            ∫⁻ κ, genE H (ys.map Prod.fst) (Function.update c' y.1 (drawVal H y.1 D))
                ((acc ++ treeKids y.1 y.2 D (hNum H c' y.1 D)).map Prod.fst) Φ (insOf κ)
                  ∂lawT d n lam r p
              = ∫⁻ t, G (fun k => hlv H (Function.update t y.2 D)
                  (hFold H (Function.update t y.2 D) c' (y :: ys) acc).1
                  (hFold H (Function.update t y.2 D) c' (y :: ys) acc).2 k)
                    ∂treeLaw d lam p := by
          intro D
          set acc' := acc ++ treeKids y.1 y.2 D (hNum H c' y.1 D) with hacc'
          have hnd : (acc'.map Prod.snd).Nodup := by
            rw [hacc', List.map_append, List.nodup_append]
            refine ⟨hacc, nodup_treeKids_snd _ _ _ _, fun a ha b hb hab => ?_⟩
            obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
            obtain ⟨i, hi⟩ := mem_treeKids_snd hv
            refine (hall u hu).2 ?_
            rw [hab, hi, List.dropLast_concat, List.map_cons]
            exact List.mem_cons_self ..
          have hall' : ∀ a ∈ acc', a.2.length = L + 1 ∧ a.2.dropLast ∉ ys.map Prod.snd := by
            intro a ha
            rcases List.mem_append.1 ha with ha | ha
            · refine ⟨(hall a ha).1, fun h => (hall a ha).2 ?_⟩
              rw [List.map_cons]
              exact List.mem_cons_of_mem _ h
            · obtain ⟨i, hi⟩ := mem_treeKids_snd ha
              refine ⟨by rw [hi, List.length_append, hyL]; rfl, ?_⟩
              rw [hi, List.dropLast_concat]
              exact hys.1
          rw [ihy _ acc' (good_update hc' y.1 D) hys.2
            (fun u hu => hylen u (List.mem_cons_of_mem _ hu)) hnd hall']
          refine lintegral_congr fun t => ?_
          set t' := Function.update t y.2 D with ht'
          have h1 : hFold H t' c' (y :: ys) acc
              = hFold H t' (Function.update c' y.1 (drawVal H y.1 D)) ys acc' := by
            have : t' y.2 = D := by rw [ht', Function.update_self]
            show hFold H t' (hDeliver H t' (c', acc) y).1 ys (hDeliver H t' (c', acc) y).2 = _
            unfold hDeliver
            rw [this]
          have h2 : hFold H t' (Function.update c' y.1 (drawVal H y.1 D)) ys acc'
              = hFold H t (Function.update c' y.1 (drawVal H y.1 D)) ys acc' := by
            refine hFold_congr H ys _ _ fun u hu => ?_
            rw [ht', Function.update_of_ne]
            intro h
            exact hys.1 (h ▸ List.mem_map_of_mem hu)
          rw [h1, h2]
          congr 1
          funext k
          refine hlv_congr H k.val (L + 1) _ _ (fun u hu => ?_) fun w hw _ => ?_
          · rcases mem_hFold H t ys _ _ u hu with h | ⟨v, hv, i, hi⟩
            · exact (hall' u h).1
            · rw [hi, List.length_append, hylen v (List.mem_cons_of_mem _ hv)]
              rfl
          · rw [ht', Function.update_of_ne]
            intro h
            rw [h, hyL] at hw
            omega
        simp only [next]
        exact (lintegral_resample hd hlam y.2
          (fun t => G (fun k => hlv H t (hFold H t c' (y :: ys) acc).1
            (hFold H t c' (y :: ys) acc).2 k))
          (measurable_hFold H (y :: ys) c' acc (fun q t => G (fun k => hlv H t q.1 q.2 k))
            fun q => measurable_hlv H m q.1 q.2 G)).symm
    have main := inner (fun R => g (Fin.cons (c, q.map Prod.fst) R)) q c [] hc hq hlen
      List.nodup_nil (fun a ha => absurd ha List.not_mem_nil)
    simp only [lvW_cons, hlv_cons]
    exact main

omit shift hF hL hd hlam hr hp in
lemma levelW_eq_lvW (shift : ShiftStmt) (κ : KEnvV (Torus d n) d) (H : Set (Torus d n))
    (j : Torus d n) (s : Conf (Torus d n) × (Torus d n → ℕ)) (k : ℕ) :
    ((levelW tstep κ H j s k).1.1, (levelW tstep κ H j s k).2)
      = lvW H (shiftK κ (localW tstep κ H j s).1.2) (localW tstep κ H j s).1.1
          (localW tstep κ H j s).2 k := by
  set gen : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) →
      (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) :=
    fun q => q.2.foldl (deliverW tstep κ H) (q.1, []) with hgen
  have h1 : ∀ k, levelW tstep κ H j s k = gen^[k] (localW tstep κ H j s) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      rfl
  have h2 : ∀ (k : ℕ) (c : Conf (Torus d n)) (m : Torus d n → ℕ) (l : List (Torus d n)),
      ((gen^[k] ((c, m), l)).1.1, (gen^[k] ((c, m), l)).2) = lvW H (shiftK κ m) c l k := by
    intro k
    induction k with
    | zero => exact fun _ _ _ => rfl
    | succ k ih =>
      intro c m l
      have e : gen ((c, m), l)
          = (((foldI H (shiftK κ m) c l []).1.1, m + (foldI H (shiftK κ m) c l []).1.2),
              (foldI H (shiftK κ m) c l []).2) := foldW_shift shift H l κ c m []
      rw [Function.iterate_succ_apply, e, ih, lvW_succ, shiftK_shiftK]
  rw [h1]
  exact h2 k _ _ _

/-- The run of one release, from the first delivery on. -/
noncomputable def hRoot (H : Set (Torus d n)) (t : List (Fin 2) → TreeDatum d)
    (st : Conf (Torus d n)) (j : Torus d n) (k : ℕ) : Stage d n :=
  hlv H t (Function.update st j (drawVal H j (t [])))
    (treeKids j [] (t []) (drawNum H j (t []) 1)) k

/-- The release of `j` has the law of the run on tree data. -/
theorem heldCore (H : Set (Torus d n)) (j : Torus d n) (hj : j ∉ H) (st : Conf (Torus d n))
    (hstj : st j = some 1)
    (hst : ∀ x, x ≠ j → st x = none ∨ st x = some 0 ∨ (x ∈ H ∧ st x = some 1)) (b : ℕ)
    (g : (Fin (b + 1) → Stage d n) → ℝ≥0∞) :
    ∫⁻ κ, g (fun k => ((levelW tstep κ H j (st, fun _ => 0) k).1.1,
        (levelW tstep κ H j (st, fun _ => 0) k).2)) ∂lawT d n lam r p
      = ∫⁻ t, g (fun k => hRoot H t st j k) ∂treeLaw d lam p := by
  have := hj
  have good : ∀ D : TreeDatum d, GoodH H (Function.update st j (drawVal H j D)) := by
    intro D x
    by_cases h : x = j
    · subst h
      rw [Function.update_self]
      exact good_drawVal H x D
    · rw [Function.update_of_ne h]
      exact hst x h
  have e : ∀ κ : KEnvV (Torus d n) d,
      (fun k : Fin (b + 1) => ((levelW tstep κ H j (st, fun _ => 0) k).1.1,
          (levelW tstep κ H j (st, fun _ => 0) k).2))
        = fun k : Fin (b + 1) =>
            lvW H (shiftK κ (localW tstep κ H j (st, fun _ => 0)).1.2)
              (localW tstep κ H j (st, fun _ => 0)).1.1
              (localW tstep κ H j (st, fun _ => 0)).2 k :=
    fun κ => funext fun k => levelW_eq_lvW shift κ H j _ k
  simp only [e]
  rw [oneDelivery hF hL hd hlam hr hp H j st 1 (Or.inl rfl) hstj
    (fun c l i => g (fun k => lvW H i c l k)) (fun c l => measurable_lvW shift H b c l g)]
  have lenkids : ∀ D : TreeDatum d,
      ∀ u ∈ treeKids j [] D (drawNum H j D 1), u.2.length = 1 := by
    intro D u hu
    obtain ⟨i, hi⟩ := mem_treeKids_snd hu
    rw [hi]
    rfl
  have gen : ∀ D : TreeDatum d,
      ∫⁻ κ, g (fun k => lvW H (insOf κ) (Function.update st j (drawVal H j D))
          (drawJumps j D (drawNum H j D 1)) k) ∂lawT d n lam r p
        = ∫⁻ t, g (fun k => hRoot H (Function.update t [] D) st j k) ∂treeLaw d lam p := by
    intro D
    rw [drawJumps_eq j []]
    rw [core_gen shift hF hL hd hlam hr hp H b 1 _ _ (good D) (nodup_treeKids_snd _ _ _ _)
      (lenkids D) g]
    refine lintegral_congr fun t => ?_
    congr 1
    funext k
    unfold hRoot
    rw [Function.update_self]
    refine hlv_congr H k.val 1 _ _ (lenkids D) fun w hw _ => ?_
    rw [Function.update_of_ne]
    rintro rfl
    simp at hw
  simp only [gen]
  refine (lintegral_resample hd hlam [] (fun t => g (fun k => hRoot H t st j k)) ?_).symm
  exact measurable_bind' (f := fun t : List (Fin 2) → TreeDatum d => t [])
    (fun D => by
      have hm : Measurable fun t : List (Fin 2) → TreeDatum d => t [] := measurable_pi_apply _
      exact hm (measurableSet_singleton D))
    (g := fun D t => g (fun k => hlv H t (Function.update st j (drawVal H j D))
      (treeKids j [] D (drawNum H j D 1)) k))
    fun D => measurable_hlv H b _ _ g

end

/-! ## Directions and data of the addresses -/

section Change
variable {b : ℕ}

/-- The directions, extended. -/
def extS (hd : 0 < d) (σ : Steps d (b + 1)) (w : List (Fin 2)) : Fin d × Bool :=
  if h : w.length ≤ b + 1 then σ ⟨w, h⟩ else (⟨0, hd⟩, false)

/-- The tree data of the directions `σ` and the data `D`. -/
def tOf (hd : 0 < d) (σ : Steps d (b + 1)) (D : Node (b + 1) → NodeDatum) (w : List (Fin 2)) :
    TreeDatum d :=
  ((extD D w).1, fun i => (extS hd σ (w ++ [i]), (extD D w).2 i))

lemma addrSite_snocH (hd : 0 < d) (σ : Steps d (b + 1)) (j : Torus d n) (w : List (Fin 2))
    (i : Fin 2) (h : (w ++ [i]).length ≤ b + 1) :
    addrSite tstep σ j (w ++ [i])
      = tstep (addrSite tstep σ j w) (extS hd σ (w ++ [i])) := by
  have h1 : (w ++ [i]).inits = w.inits ++ [w ++ [i]] := by
    rw [List.inits_append]
    rfl
  have h2 : w.inits ≠ [] := by
    intro e
    have := congrArg List.length e
    simp at this
  unfold addrSite
  rw [h1, List.tail_append_of_ne_nil h2, List.foldl_append, List.foldl_cons, List.foldl_nil,
    dite_eq_left h]
  unfold extS
  rw [dite_eq_left h]

lemma treeKids_tOf (hd : 0 < d) (σ : Steps d (b + 1)) (D : Node (b + 1) → NodeDatum)
    (j : Torus d n) (w : List (Fin 2)) (hw : w.length ≤ b) (m : ℕ) :
    treeKids (addrSite tstep σ j w) w (tOf hd σ D w) m
      = (runKids w (extD D w) m).map fun v => (addrSite tstep σ j v, v) := by
  unfold treeKids runKids
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  have h : (w ++ [i]).length ≤ b + 1 := by
    rw [List.length_append]
    simpa using hw
  show (tstep (addrSite tstep σ j w) (extS hd σ (w ++ [i])), w ++ [i])
    = (addrSite tstep σ j (w ++ [i]), w ++ [i])
  rw [addrSite_snocH hd σ j w i h]

lemma run_fold (hd : 0 < d) (σ : Steps d (b + 1)) (D : Node (b + 1) → NodeDatum)
    (j : Torus d n) (H : Finset (Torus d n)) (ws : List (List (Fin 2))) :
    ∀ (c : Conf (Torus d n)) (acc : List (List (Fin 2))), (∀ w ∈ ws, w.length ≤ b) →
      hFold (↑H : Set (Torus d n)) (tOf hd σ D) c
          (ws.map fun w => (addrSite tstep σ j w, w))
          (acc.map fun w => (addrSite tstep σ j w, w))
        = ((ws.foldl (runDeliver (addrSite tstep σ j) H (extD D)) (c, acc)).1,
            (ws.foldl (runDeliver (addrSite tstep σ j) H (extD D)) (c, acc)).2.map
              fun w => (addrSite tstep σ j w, w)) := by
  induction ws with
  | nil => exact fun _ _ _ => rfl
  | cons w ws ih =>
    intro c acc h
    set π := addrSite tstep σ j with hπ
    have hw : w.length ≤ b := h w (List.mem_cons_self ..)
    have one : hDeliver (↑H : Set (Torus d n)) (tOf hd σ D) (c, acc.map fun w => (π w, w))
          (π w, w)
        = ((runDeliver π H (extD D) (c, acc) w).1,
            (runDeliver π H (extD D) (c, acc) w).2.map fun w => (π w, w)) := by
      have kids : ∀ m, treeKids (π w) w (tOf hd σ D w) m
          = (runKids w (extD D w) m).map fun v => (π v, v) :=
        fun m => treeKids_tOf hd σ D j w hw m
      have bit : (tOf hd σ D w).1 = (extD D w).1 := rfl
      unfold hDeliver runDeliver
      by_cases hy : π w ∈ H
      · have hy' : π w ∈ (↑H : Set (Torus d n)) := hy
        simp only [drawVal, hNum, ite_eq_left hy, ite_eq_left hy', kids, List.map_append]
      · have hy' : π w ∉ (↑H : Set (Torus d n)) := hy
        simp only [drawVal, hNum, ite_eq_right hy, ite_eq_right hy', bit, kids, List.map_append]
    unfold hFold
    rw [List.map_cons, List.foldl_cons, one, List.foldl_cons]
    exact ih _ _ fun u hu => h u (List.mem_cons_of_mem _ hu)

lemma mem_runFold (π : List (Fin 2) → Torus d n) (H : Finset (Torus d n))
    (D : List (Fin 2) → NodeDatum) (ws : List (List (Fin 2))) :
    ∀ (c : Conf (Torus d n)) (acc : List (List (Fin 2))) (u : List (Fin 2)),
      u ∈ (ws.foldl (runDeliver π H D) (c, acc)).2 → u ∈ acc ∨ ∃ w ∈ ws, ∃ i, u = w ++ [i] := by
  induction ws with
  | nil => exact fun c acc u hu => Or.inl hu
  | cons w ws ih =>
    intro c acc u hu
    have kids : ∀ (k : ℕ) (v : List (Fin 2)), v ∈ runKids w (D w) k → ∃ i, v = w ++ [i] := by
      intro k v hv
      simp only [runKids, List.mem_map] at hv
      obtain ⟨i, _, rfl⟩ := hv
      exact ⟨i, rfl⟩
    have one : ∀ v ∈ (runDeliver π H D (c, acc) w).2, v ∈ acc ∨ ∃ i, v = w ++ [i] := by
      intro v hv
      unfold runDeliver at hv
      split_ifs at hv
      all_goals
        rcases List.mem_append.1 hv with h | h
        · exact Or.inl h
        · exact Or.inr (kids _ v h)
    rw [List.foldl_cons] at hu
    rcases ih _ _ u hu with h | ⟨v, hv, i, hi⟩
    · rcases one u h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨w, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, i, hi⟩

lemma hRoot_tOf (hd : 0 < d) (σ : Steps d (b + 1)) (D : Node (b + 1) → NodeDatum)
    (j : Torus d n) (H : Finset (Torus d n)) (hj : j ∉ H) (st : Conf (Torus d n)) (k : ℕ)
    (hk : k ≤ b) :
    hRoot (↑H : Set (Torus d n)) (tOf hd σ D) st j k
      = ((runLevels (addrSite tstep σ j) H (extD D) st k).1,
          (runLevels (addrSite tstep σ j) H (extD D) st k).2.map (addrSite tstep σ j)) := by
  set π := addrSite tstep σ j with hπ
  set gen : Conf (Torus d n) × List (Torus d n × List (Fin 2)) →
      Conf (Torus d n) × List (Torus d n × List (Fin 2)) :=
    fun q => hFold (↑H : Set (Torus d n)) (tOf hd σ D) q.1 q.2 [] with hgen
  have h1 : ∀ (k : ℕ) (c : Conf (Torus d n)) (q : List (Torus d n × List (Fin 2))),
      hlv (↑H : Set (Torus d n)) (tOf hd σ D) c q k
        = ((gen^[k] (c, q)).1, (gen^[k] (c, q)).2.map Prod.fst) := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro c q
      rw [Function.iterate_succ_apply]
      exact ih _ _
  have π0 : π [] = j := rfl
  have hj' : j ∉ (↑H : Set (Torus d n)) := hj
  have bit : (tOf hd σ D []).1 = (extD D []).1 := rfl
  have root : (Function.update st j (drawVal (↑H : Set (Torus d n)) j (tOf hd σ D [])),
        treeKids j [] (tOf hd σ D []) (drawNum (↑H : Set (Torus d n)) j (tOf hd σ D []) 1))
      = ((runLevels π H (extD D) st 0).1,
          (runLevels π H (extD D) st 0).2.map fun w => (π w, w)) := by
    have kids : ∀ m, treeKids j [] (tOf hd σ D []) m
        = (runKids [] (extD D []) m).map fun v => (π v, v) :=
      fun m => treeKids_tOf hd σ D j [] (Nat.zero_le _) m
    have num : drawNum (↑H : Set (Torus d n)) j (tOf hd σ D []) 1
        = if (extD D []).1 then 0 else 1 := by
      unfold drawNum
      rw [ite_eq_right hj', bit]
      cases (extD D []).1 <;> rfl
    have val : drawVal (↑H : Set (Torus d n)) j (tOf hd σ D [])
        = if (extD D []).1 then none else some 0 := by
      unfold drawVal
      rw [ite_eq_right hj', bit]
    rw [val, num, kids]
    simp only [runLevels, π0]
  have h2 : ∀ k, k ≤ b →
      gen^[k] ((runLevels π H (extD D) st 0).1,
          (runLevels π H (extD D) st 0).2.map fun w => (π w, w))
        = ((runLevels π H (extD D) st k).1,
            (runLevels π H (extD D) st k).2.map fun w => (π w, w))
      ∧ ∀ w ∈ (runLevels π H (extD D) st k).2, w.length = k + 1 := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨rfl, fun w hw => ?_⟩
      simp only [runLevels, runKids, List.mem_map] at hw
      obtain ⟨i, _, rfl⟩ := hw
      rfl
    | succ k ih =>
      intro hk
      obtain ⟨e, hlen⟩ := ih (by omega)
      constructor
      · rw [Function.iterate_succ_apply', e]
        exact run_fold hd σ D j H _ _ [] fun w hw => by rw [hlen w hw]; exact hk
      · intro u hu
        rcases mem_runFold π H (extD D) _ _ _ u hu with h | ⟨w, hw, i, rfl⟩
        · exact absurd h List.not_mem_nil
        · rw [List.length_append, hlen w hw]
          rfl
  unfold hRoot
  rw [h1, root, (h2 k hk).1]
  simp only [List.map_map]
  rfl

/-! ### The change of variables -/

/-- The data of one address of `Node`. -/
noncomputable def oneNodeLaw (lam p : ℝ) : Measure NodeDatum :=
  (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => coin01 p)

lemma dirLaw_single (e : Fin d × Bool) : dirLaw d {e} = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [dirLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_single e]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

/-- The average over the directions is the integral over independent uniform directions. -/
lemma lintegral_steps (hd : 0 < d) (h : Steps d (b + 1) → ℝ≥0∞) :
    ∫⁻ σ, h σ ∂Measure.pi (fun _ : Node (b + 1) => dirLaw d)
      = (∑ σ, h σ) / Fintype.card (Steps d (b + 1)) := by
  have := prob_dirLaw hd
  have one : ∀ σ : Steps d (b + 1), Measure.pi (fun _ : Node (b + 1) => dirLaw d) {σ}
      = (Fintype.card (Steps d (b + 1)) : ℝ≥0∞)⁻¹ := by
    intro σ
    rw [Measure.pi_singleton]
    simp only [dirLaw_single, Finset.prod_const, Finset.card_univ]
    rw [← ENNReal.inv_pow, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm d 2, Nat.cast_pow]
  rw [lintegral_fintype]
  simp only [one]
  rw [← Finset.sum_mul, ENNReal.div_eq_inv_mul, mul_comm]

/-- The data of the addresses of length `≤ b` have the law which the change of variables gives. -/
lemma map_tOf {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    ((Measure.pi fun _ : Node (b + 1) => dirLaw d).prod
        (Measure.pi fun _ : Node (b + 1) => oneNodeLaw lam p)).map
      (fun x (w : Node b) => tOf hd x.1 x.2 w.1)
      = Measure.pi fun _ : Node b => drawLaw d lam p := by
  classical
  have := prob_dirLaw hd
  have := prob_drawLaw (p := p) hd hlam
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by unfold sOf; positivity, ?_⟩
    unfold sOf
    rw [div_le_one (by linarith)]
    linarith
  have := prob_coin hs
  have : IsProbabilityMeasure (coin01 p) :=
    prob_coin ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have : IsProbabilityMeasure (oneNodeLaw lam p) := by
    unfold oneNodeLaw
    infer_instance
  refine Measure.ext_of_singleton fun τ => ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have hc : ∀ (w : Node b) (i : Fin 2), (w.1 ++ [i]).length ≤ b + 1 := by
    intro w i
    rw [List.length_append]
    simpa using w.2
  set child : Node b × Fin 2 → Node (b + 1) := fun x => ⟨x.1.1 ++ [x.2], hc x.1 x.2⟩ with hchild
  set emb : Node b → Node (b + 1) := fun w => ⟨w.1, w.2.trans (Nat.le_succ _)⟩ with hemb
  have child_inj : Function.Injective child := by
    intro x y h
    have h' : x.1.1 ++ [x.2] = y.1.1 ++ [y.2] := congrArg Subtype.val h
    obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
    exact Prod.ext (Subtype.ext h1) (by simpa using h2)
  have emb_inj : Function.Injective emb := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Node (b + 1) => z.1) h)
  set S : Node (b + 1) → Set (Fin d × Bool) :=
    fun v => {z | ∀ x, child x = v → z = ((τ x.1).2 x.2).1} with hS
  set T : Node (b + 1) → Set NodeDatum := fun v =>
    if h : v.1.length ≤ b then {((τ ⟨v.1, h⟩).1, fun i => ((τ ⟨v.1, h⟩).2 i).2)}
    else Set.univ with hT
  have ext1 : ∀ (σ : Steps d (b + 1)) (w : Node b) (i : Fin 2),
      extS hd σ (w.1 ++ [i]) = σ (child (w, i)) := fun σ w i => dite_eq_left (hc w i)
  have ext2 : ∀ (D : Node (b + 1) → NodeDatum) (w : Node b), extD D w.1 = D (emb w) :=
    fun D w => dite_eq_left (w.2.trans (Nat.le_succ _))
  have pre : (fun (x : Steps d (b + 1) × (Node (b + 1) → NodeDatum)) (w : Node b) =>
        tOf hd x.1 x.2 w.1) ⁻¹' {τ} = (Set.univ.pi S) ×ˢ (Set.univ.pi T) := by
    ext ⟨σ, D⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · intro h
      have h' : ∀ w : Node b, tOf hd σ D w.1 = τ w := fun w => congrFun h w
      constructor
      · intro v x hx
        have := congrArg (fun z : TreeDatum d => (z.2 x.2).1) (h' x.1)
        have e : extS hd σ (x.1.1 ++ [x.2]) = σ v := by rw [ext1, ← hx]
        exact e.symm.trans this
      · intro v
        simp only [hT]
        split_ifs with hv
        · have e : extD D v.1 = D v := ext2 D ⟨v.1, hv⟩
          have a := h' ⟨v.1, hv⟩
          refine Set.mem_singleton_iff.2 (Prod.ext ?_ (funext fun i => ?_))
          · rw [← e]
            exact congrArg (fun z : TreeDatum d => z.1) a
          · rw [← e]
            exact congrArg (fun z : TreeDatum d => (z.2 i).2) a
        · trivial
    · rintro ⟨h1, h2⟩
      funext w
      have a : D (emb w) = ((τ w).1, fun i => ((τ w).2 i).2) := by
        have := h2 (emb w)
        simp only [hT] at this
        rw [dite_eq_left (show (emb w).1.length ≤ b from w.2)] at this
        exact this
      refine Prod.ext ?_ (funext fun i => Prod.ext ?_ ?_)
      · show (extD D w.1).1 = (τ w).1
        rw [ext2, a]
      · show extS hd σ (w.1 ++ [i]) = ((τ w).2 i).1
        rw [ext1]
        exact h1 (child (w, i)) (w, i) rfl
      · show (extD D w.1).2 i = ((τ w).2 i).2
        rw [ext2, a]
  have dirs : ∏ x : Node b × Fin 2, dirLaw d {((τ x.1).2 x.2).1}
      = ∏ v : Node (b + 1), dirLaw d (S v) := by
    refine Fintype.prod_of_injective child child_inj _ _ (fun v hv => ?_) fun x => ?_
    · have : S v = Set.univ := Set.eq_univ_of_forall fun z x hx => absurd ⟨x, hx⟩ hv
      rw [this, measure_univ]
    · have : S (child x) = {((τ x.1).2 x.2).1} := by
        ext z
        constructor
        · exact fun h => h x rfl
        · intro h y hy
          rw [child_inj hy]
          exact h
      rw [this]
  have datas : ∏ w : Node b,
        oneNodeLaw lam p {((τ w).1, fun i => ((τ w).2 i).2)}
      = ∏ v : Node (b + 1), oneNodeLaw lam p (T v) := by
    refine Fintype.prod_of_injective emb emb_inj _ _ (fun v hv => ?_) fun w => ?_
    · have : ¬ v.1.length ≤ b := fun h => hv ⟨⟨v.1, h⟩, rfl⟩
      simp only [hT, dite_eq_right this, measure_univ]
    · have : T (emb w) = {((τ w).1, fun i => ((τ w).2 i).2)} := dite_eq_left w.2
      rw [this]
  have one : ∀ w : Node b, drawLaw d lam p {τ w}
      = (∏ i, dirLaw d {((τ w).2 i).1}) * oneNodeLaw lam p {((τ w).1, fun i => ((τ w).2 i).2)} := by
    intro w
    have e1 : ({τ w} : Set (TreeDatum d)) = {(τ w).1} ×ˢ {(τ w).2} := by
      rw [Set.singleton_prod_singleton]
    have e2 : ({((τ w).1, fun i => ((τ w).2 i).2)} : Set NodeDatum)
        = {(τ w).1} ×ˢ {fun i => ((τ w).2 i).2} := by
      rw [Set.singleton_prod_singleton]
    have e3 : ∀ i, (dirLaw d).prod (coin01 p) {(τ w).2 i}
        = dirLaw d {((τ w).2 i).1} * coin01 p {((τ w).2 i).2} := by
      intro i
      rw [← Measure.prod_prod, Set.singleton_prod_singleton]
    unfold drawLaw oneNodeLaw
    rw [e1, e2, Measure.prod_prod, Measure.prod_prod, Measure.pi_singleton,
      Measure.pi_singleton]
    simp only [e3, Finset.prod_mul_distrib]
    ring
  rw [pre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_singleton, ← dirs,
    ← datas, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => (one w).symm

/-- The law of the tree data, through directions and data of addresses. -/
lemma lintegral_treeLaw_run {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (F : (List (Fin 2) → TreeDatum d) → ℝ≥0∞)
    (hF : ∀ t t', (∀ w : List (Fin 2), w.length ≤ b → t w = t' w) → F t = F t') :
    ∫⁻ t, F t ∂treeLaw d lam p
      = (∑ σ : Steps d (b + 1),
          ∫⁻ D, F (tOf hd σ D) ∂Measure.pi (fun _ : Node (b + 1) => oneNodeLaw lam p))
        / Fintype.card (Steps d (b + 1)) := by
  classical
  have := prob_drawLaw (p := p) hd hlam
  have := prob_treeLaw (p := p) hd hlam
  set cut : (List (Fin 2) → TreeDatum d) → (Node b → TreeDatum d) := fun t w => t w.1 with hcut
  set fill : (Node b → TreeDatum d) → (List (Fin 2) → TreeDatum d) := fun τ w =>
    if h : w.length ≤ b then τ ⟨w, h⟩ else (false, fun _ => ((⟨0, hd⟩, false), false))
    with hfill
  have hFc : ∀ t, F t = F (fill (cut t)) := by
    intro t
    refine hF _ _ fun w hw => ?_
    simp only [hfill, dite_eq_left hw, hcut]
  have hcutm : Measurable cut := measurable_pi_iff.2 fun w => measurable_pi_apply w.1
  have map_cut : (treeLaw d lam p).map cut = Measure.pi fun _ : Node b => drawLaw d lam p := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hcutm (.univ_pi hs)]
    set s' : List (Fin 2) → Set (TreeDatum d) :=
      fun w => if h : w.length ≤ b then s ⟨w, h⟩ else Set.univ with hs'
    set I : Finset (List (Fin 2)) := Finset.univ.image fun w : Node b => w.1 with hI
    have e : cut ⁻¹' Set.univ.pi s = Set.pi (↑I : Set (List (Fin 2))) s' := by
      ext t
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, hI,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro h w ⟨v, rfl⟩
        simp only [hs', dite_eq_left v.2]
        exact h v trivial
      · intro h v _
        have := h v.1 ⟨v, rfl⟩
        simp only [hs', dite_eq_left v.2] at this
        exact this
    have hs'm : ∀ w ∈ I, MeasurableSet (s' w) := by
      intro w _
      simp only [hs']
      split_ifs
      · exact hs _
      · exact .univ
    have key : treeLaw d lam p (Set.pi (↑I : Set (List (Fin 2))) s')
        = ∏ w ∈ I, drawLaw d lam p (s' w) :=
      Measure.infinitePi_pi (μ := fun _ : List (Fin 2) => drawLaw d lam p) hs'm
    rw [e, key, hI, Finset.prod_image fun x _ y _ h => Subtype.ext h]
    exact Finset.prod_congr rfl fun v _ => by simp only [hs', dite_eq_left v.2]
  have htm : Measurable fun (x : Steps d (b + 1) × (Node (b + 1) → NodeDatum)) (w : Node b) =>
      tOf hd x.1 x.2 w.1 := measurable_of_finite _
  have hGm : Measurable fun τ : Node b → TreeDatum d => F (fill τ) := measurable_of_finite _
  have := prob_dirLaw hd
  have : IsProbabilityMeasure (oneNodeLaw lam p) := by
    have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by unfold sOf; positivity, ?_⟩
      unfold sOf
      rw [div_le_one (by linarith)]
      linarith
    have := prob_coin hs
    have : IsProbabilityMeasure (coin01 p) :=
      prob_coin ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    unfold oneNodeLaw
    infer_instance
  calc ∫⁻ t, F t ∂treeLaw d lam p = ∫⁻ t, F (fill (cut t)) ∂treeLaw d lam p :=
        lintegral_congr hFc
    _ = ∫⁻ τ, F (fill τ) ∂(treeLaw d lam p).map cut := (lintegral_map hGm hcutm).symm
    _ = ∫⁻ x, F (fill fun w : Node b => tOf hd x.1 x.2 w.1)
          ∂(Measure.pi fun _ : Node (b + 1) => dirLaw d).prod
            (Measure.pi fun _ : Node (b + 1) => oneNodeLaw lam p) := by
        rw [map_cut, ← map_tOf hd hlam, lintegral_map hGm htm]
    _ = ∫⁻ σ, ∫⁻ D, F (tOf hd σ D) ∂Measure.pi (fun _ : Node (b + 1) => oneNodeLaw lam p)
          ∂Measure.pi (fun _ : Node (b + 1) => dirLaw d) := by
        rw [lintegral_prod _ (measurable_of_finite _).aemeasurable]
        exact lintegral_congr fun σ => lintegral_congr fun D => (hFc (tOf hd σ D)).symm
    _ = _ := lintegral_steps hd _

end Change

/-! ## The row -/

/-- The bits of the environment are independent of the stacks. -/
lemma lintegral_bits {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (G : (Torus d n → Bool) → Ins d n → ℝ≥0∞) (hG : ∀ a, Measurable (G a)) :
    ∫⁻ κ, G κ.1.1 (insOf κ) ∂lawT d n lam r p
      = ∫⁻ a, ∫⁻ κ, G a (insOf κ) ∂lawT d n lam r p ∂bitLaw d n r := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have := prob_coin hr
  have : IsProbabilityMeasure (coin01 p) :=
    prob_coin ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hbit : (Measure.infinitePi fun _ : Torus d n => coin r) = bitLaw d n r := by
    have : coin01 r = coin r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    unfold bitLaw
    rw [Measure.infinitePi_eq_pi, this]
  set ν₁ : Measure (Torus d n → ℕ → Instr d) :=
    Measure.infinitePi fun _ => Measure.infinitePi fun _ => instrLaw d lam with hν₁
  set ν₂ : Measure (Torus d n → ℕ → Bool) :=
    Measure.infinitePi fun _ => Measure.infinitePi fun _ => coin01 p with hν₂
  have split : ∀ F : KEnvV (Torus d n) d → ℝ≥0∞, Measurable F →
      ∫⁻ κ, F κ ∂lawT d n lam r p
        = ∫⁻ a, ∫⁻ ω, ∫⁻ χ, F ((a, ω), χ) ∂ν₂ ∂ν₁ ∂bitLaw d n r := by
    intro F hF
    have e : lawT d n lam r p = ((bitLaw d n r).prod ν₁).prod ν₂ := by
      rw [← hbit]
      rfl
    have : IsProbabilityMeasure (bitLaw d n r) := by
      rw [← hbit]
      infer_instance
    rw [e, lintegral_prod _ hF.aemeasurable,
      lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
  have hGm : Measurable fun κ : KEnvV (Torus d n) d => G κ.1.1 (insOf κ) :=
    measurable_bind' (f := fun κ : KEnvV (Torus d n) d => κ.1.1)
      (fun a => (measurable_fst.comp measurable_fst) (measurableSet_singleton a))
      (g := fun a κ => G a (insOf κ)) fun a => (hG a).comp measurable_insOf
  have : IsProbabilityMeasure (bitLaw d n r) := by
    rw [← hbit]
    infer_instance
  rw [split _ hGm]
  refine lintegral_congr fun a => ?_
  rw [split (fun κ => G a (insOf κ)) ((hG a).comp measurable_insOf)]
  show _ = ∫⁻ _, ∫⁻ ω, ∫⁻ χ, G a (ω, χ) ∂ν₂ ∂ν₁ ∂bitLaw d n r
  rw [lintegral_const, measure_univ, mul_one]
  rfl

/-- The bits of the environment are not read by the run. -/
lemma levelW_bits (shift : ShiftStmt) (κ : KEnvV (Torus d n) d) (H : Set (Torus d n))
    (j : Torus d n) (st : Conf (Torus d n)) (k : ℕ) :
    ((levelW tstep κ H j (st, fun _ => 0) k).1.1, (levelW tstep κ H j (st, fun _ => 0) k).2)
      = ((levelW tstep (envOf (insOf κ)) H j (st, fun _ => 0) k).1.1,
          (levelW tstep (envOf (insOf κ)) H j (st, fun _ => 0) k).2) := by
  have h := shift (Torus d n) d tstep κ H j st (fun _ => 0) (fun _ => false) k
  simp only [zero_add] at h
  rw [h]
  rfl

/-- o.323-331: the release with sites held has the law of the tree run. -/
theorem heldReadStmt_of (shift : ShiftStmt) (hF : FixedFreshStmt) (hL : RunLocalStmt) :
    HeldReadStmt := by
  intro b₀ d n lam r p hd hlam hr hp H E j hjH hjE hE f
  have hj' : j ∉ (↑H : Set (Torus d n)) := hjH
  set G : (Torus d n → Bool) → Ins d n → ℝ≥0∞ := fun a i =>
    f a (fun k => ((levelW tstep (envOf i) ↑H j (hitState E a, fun _ => 0) k).1.1,
      (levelW tstep (envOf i) ↑H j (hitState E a, fun _ => 0) k).2)) with hGdef
  have hG : ∀ a, Measurable (G a) := by
    intro a
    have e : G a = fun i => (fun c l i' => f a (fun k => lvW (↑H) i' c l k))
        (localW tstep (envOf i) ↑H j (hitState E a, fun _ => 0)).1.1
        (localW tstep (envOf i) ↑H j (hitState E a, fun _ => 0)).2
        (shiftK (envOf i) (localW tstep (envOf i) ↑H j (hitState E a, fun _ => 0)).1.2) := by
      funext i
      simp only [hGdef, levelW_eq_lvW shift]
    rw [e]
    exact (measurable_out (↑H) j (hitState E a) (fun c l i' => f a (fun k => lvW (↑H) i' c l k))
      fun c l => measurable_lvW shift (↑H) b₀ c l (f a)).comp measurable_envOf
  have lhs : ∫⁻ κ, f κ.1.1 (fun k =>
        ((levelW tstep κ ↑H j (hitState E κ.1.1, fun _ => 0) k).1.1,
          (levelW tstep κ ↑H j (hitState E κ.1.1, fun _ => 0) k).2)) ∂lawT d n lam r p
      = ∫⁻ κ, G κ.1.1 (insOf κ) ∂lawT d n lam r p := by
    refine lintegral_congr fun κ => ?_
    refine congrArg (f κ.1.1) (funext fun k => ?_)
    exact levelW_bits shift κ ↑H j (hitState E κ.1.1) k
  have each : ∀ a : Torus d n → Bool, ∫⁻ κ, G a (insOf κ) ∂lawT d n lam r p
      = (∑ σ : Steps d (b₀ + 1), ∫⁻ D,
          f a (runSeen (addrSite tstep σ j) H (extD D) (hitV E a) b₀)
            ∂Measure.pi (fun _ : Node (b₀ + 1) => oneNodeLaw lam p))
        / Fintype.card (Steps d (b₀ + 1)) := by
    intro a
    have hstj : hitState E a j = some 1 := ite_eq_left hjE
    have hst : ∀ x, x ≠ j → hitState E a x = none ∨ hitState E a x = some 0
        ∨ (x ∈ (↑H : Set (Torus d n)) ∧ hitState E a x = some 1) := by
      intro x hx
      by_cases h : x ∈ E
      · refine Or.inr (Or.inr ⟨?_, ite_eq_left h⟩)
        rcases Finset.mem_insert.1 (hE h) with h' | h'
        · exact absurd h' hx
        · exact h'
      · unfold hitState
        rw [ite_eq_right h]
        cases a x <;> simp
    have core : ∫⁻ κ, G a (insOf κ) ∂lawT d n lam r p
        = ∫⁻ t, f a (fun k => hRoot (↑H) t (hitState E a) j k) ∂treeLaw d lam p := by
      rw [← heldCore shift hF hL hd hlam hr hp (↑H : Set (Torus d n)) j hj' (hitState E a) hstj
        hst b₀ (f a)]
      refine lintegral_congr fun κ => ?_
      exact congrArg (f a) (funext fun k =>
        (levelW_bits shift κ (↑H : Set (Torus d n)) j (hitState E a) k).symm)
    rw [core, lintegral_treeLaw_run (b := b₀) hd hlam]
    · congr 1
      refine Finset.sum_congr rfl fun σ _ => lintegral_congr fun D => ?_
      congr 1
      funext k
      exact hRoot_tOf hd σ D j H hjH (hitState E a) k.val (Nat.lt_succ_iff.1 k.isLt)
    · intro t t' h
      congr 1
      funext k
      have h0 : t [] = t' [] := h [] (Nat.zero_le _)
      unfold hRoot
      rw [h0]
      refine hlv_congr (↑H : Set (Torus d n)) k.val 1 _ _ (fun u hu => ?_) fun w _ hw => h w ?_
      · obtain ⟨i, hi⟩ := mem_treeKids_snd hu
        rw [hi]
        rfl
      · have := k.isLt
        omega
  rw [lhs, lintegral_bits hd hlam hr G hG]
  simp only [each]
  have swap : ∀ σ : Steps d (b₀ + 1), Measurable fun a : Torus d n → Bool =>
      ∫⁻ D, f a (runSeen (addrSite tstep σ j) H (extD D) (hitV E a) b₀)
        ∂Measure.pi (fun _ : Node (b₀ + 1) => oneNodeLaw lam p) :=
    fun σ => measurable_of_finite _
  simp only [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ (measurable_of_finite _), lintegral_finsetSum _ fun σ _ => swap σ]
  rfl

end ArwHighDim.Seeded.Lower.LowerCut
