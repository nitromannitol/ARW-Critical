/-
Line 130: the values of `A_h` on the tori converge to the value on the lattice. Proved from
`SystemPiece` by compactness: along an ultrafilter the solutions on the tori, read along `π N`,
converge at every state to a bounded solution on the lattice, which is unique.
-/
import LongRange.StageBTree

open Filter
open scoped Topology

namespace ArwLongrange
namespace StageB
namespace TorusLimit

variable {G : Type} [AddCommGroup G] [DecidableEq G] {𝕜 : Type} [RCLike 𝕜] {h : ℕ} {δ : ℝ}
  {P : G → ℝ} {s r p B : ℝ}

/-! ## The weights at real parameters are probabilities -/

lemma norm_oldSum_le (hr : r ∈ Set.Icc (0 : ℝ) 1) (o : Option Bool) {g : Bool → Bool → 𝕜}
    (hg : ∀ a n, ‖g a n‖ ≤ B) : ‖oldSum (r : 𝕜) o g‖ ≤ B := by
  cases o with
  | some a => exact hg a false
  | none =>
    have h1 : ‖(1 : 𝕜) - r‖ = 1 - r := by
      rw [← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_of_nonneg (sub_nonneg.2 hr.2)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_of_nonneg hr.1, h1]
    nlinarith [mul_le_mul_of_nonneg_left (hg true true) hr.1,
      mul_le_mul_of_nonneg_left (hg false true) (sub_nonneg.2 hr.2)]

lemma norm_emitSum_le (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (a : Bool)
    {g : Bool → Fin 3 → 𝕜} (hg : ∀ b k, ‖g b k‖ ≤ B) : ‖emitSum s (p : 𝕜) a g‖ ≤ B := by
  have hq : 0 ≤ 1 - p := sub_nonneg.2 hp.2
  let w : Bool → Fin 3 → ℝ := fun b k => bern s b * binw p (1 + a.toNat - b.toNat) k
  have hw : ∀ b k, 0 ≤ w b k := fun b k => by
    refine mul_nonneg ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
      (pow_nonneg hq _))
    cases b
    · exact sub_nonneg.2 hs.2
    · exact hs.1
  have hc : ∀ (b : Bool) (k : Fin 3), bern (s : 𝕜) b * binw (p : 𝕜) (1 + a.toNat - b.toNat) k
      = (w b k : 𝕜) := fun b k => by
      cases b <;> simp [w, bern, binw]
  have h1 : ∑ b, ∑ k : Fin 3, w b k = 1 := by
    cases a <;> simp [w, bern, binw, Fin.sum_univ_three] <;> ring
  unfold emitSum
  calc ‖∑ b : Bool, ∑ k : Fin 3, bern (s : 𝕜) b * binw (p : 𝕜) (1 + a.toNat - b.toNat) k * g b k‖
      ≤ ∑ b, ∑ k : Fin 3, w b k * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
        rw [hc, norm_mul, RCLike.norm_of_nonneg (hw b k)]
        exact mul_le_mul_of_nonneg_left (hg b k) (hw b k)
    _ = B := by simp only [← Finset.sum_mul, h1, one_mul]

omit [AddCommGroup G] [DecidableEq G] in
lemma norm_term_le (hP : IsStepLaw P δ) {φ : G → 𝕜} (hφ : ∀ x, ‖φ x‖ ≤ B) (x : G) :
    ‖(P x : 𝕜) * φ x‖ ≤ P x * B := by
  rw [norm_mul, RCLike.norm_of_nonneg (hP.1 x)]
  exact mul_le_mul_of_nonneg_left (hφ x) (hP.1 x)

omit [AddCommGroup G] [DecidableEq G] in
lemma summable_step (hP : IsStepLaw P δ) {φ : G → 𝕜} (hφ : ∀ x, ‖φ x‖ ≤ B) :
    Summable fun x => (P x : 𝕜) * φ x :=
  Summable.of_norm_bounded (hP.2.1.summable.mul_right B) (norm_term_le hP hφ)

lemma norm_visits_le (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (l : List ℕ)
    {g : (ℕ → TCell G) → 𝕜} (hg : ∀ t, ‖g t‖ ≤ B) (t : ℕ → TCell G) :
    ‖visits P s (r : 𝕜) (p : 𝕜) l g t‖ ≤ B := by
  induction l generalizing t with
  | nil => exact hg t
  | cons m l ih =>
    simp only [visits, visit]
    split_ifs
    · refine (tsum_of_norm_bounded (hP.2.1.mul_right B) (norm_term_le hP fun x => ?_)).trans_eq
        (one_mul B)
      exact norm_oldSum_le hr _ fun a n => norm_emitSum_le hs hp a fun b k => ih _
    · exact ih t

/-! ## Step laws -/

omit [AddCommGroup G] [DecidableEq G] in
lemma abs_compl_le {f φ : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hf1 : HasSum f 1) (hφ : ∀ x, |φ x| ≤ B)
    (S : Finset G) :
    |∑' x, f x * φ x - ∑ x ∈ S, f x * φ x| ≤ B * (1 - ∑ x ∈ S, f x) := by
  have hb : ∀ x, ‖f x * φ x‖ ≤ f x * B := fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf x)]
    exact mul_le_mul_of_nonneg_left (hφ x) (hf x)
  have hs : Summable fun x => f x * φ x := Summable.of_norm_bounded (hf1.summable.mul_right B) hb
  have h1 : ∑' x : ↑((S : Set G)ᶜ), f x = 1 - ∑ x ∈ S, f x := by
    have := hf1.summable.sum_add_tsum_compl (s := S)
    rw [hf1.tsum_eq] at this
    linarith
  rw [← hs.sum_add_tsum_compl (s := S), add_sub_cancel_left, mul_comm, ← h1]
  exact tsum_of_norm_bounded ((hf1.summable.subtype _).hasSum.mul_right B) fun x => hb x.1

variable {H : ℕ → Type} [∀ N, AddCommGroup (H N)] [∀ N, DecidableEq (H N)]
  {π : ∀ N, G →+ H N} {Q : ∀ N, H N → ℝ} {F : Filter ℕ}

/-- What is assumed of the maps `π N` and the step laws `Q N`. -/
structure Tori (P : G → ℝ) (δ : ℝ) (π : ∀ N, G →+ H N) (Q : ∀ N, H N → ℝ) (F : Filter ℕ) :
    Prop where
  law : IsStepLaw P δ
  laws : ∀ N, IsStepLaw (Q N) δ
  conv : ∀ x, Tendsto (fun N => Q N (π N x)) F (𝓝 (P x))
  sep : ∀ x, x ≠ 0 → ∀ᶠ N in F, π N x ≠ 0

lemma tendsto_step (T : Tori P δ π Q F) (φ : ∀ N, H N → ℝ) (hφ : ∀ N y, |φ N y| ≤ B) :
    Tendsto (fun N => (∑' y, Q N y * φ N y) - ∑' x, P x * φ N (π N x)) F (𝓝 0) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hφ 0 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (5 * (B + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨S, hS⟩ : ∃ S : Finset G, 1 - η < ∑ x ∈ S, P x :=
    (T.law.2.1.eventually (lt_mem_nhds (by linarith : 1 - η < 1))).exists
  have hinj : ∀ᶠ N in F, Set.InjOn (π N) S := by
    have : ∀ᶠ N in F, ∀ q ∈ S ×ˢ S, π N q.1 = π N q.2 → q.1 = q.2 := by
      rw [eventually_all_finset]
      intro q _
      by_cases hq : q.1 = q.2
      · exact Eventually.of_forall fun _ _ => hq
      filter_upwards [T.sep _ (sub_ne_zero.2 hq)] with N hN e
      exact absurd (by rw [map_sub, e, sub_self]) hN
    filter_upwards [this] with N hN x hx y hy e
    exact hN (x, y) (Finset.mk_mem_product hx hy) e
  have hclose : ∀ᶠ N in F, ∑ x ∈ S, |Q N (π N x) - P x| < η := by
    have : Tendsto (fun N => ∑ x ∈ S, |Q N (π N x) - P x|) F (𝓝 (∑ x ∈ S, |P x - P x|)) :=
      tendsto_finsetSum _ fun x _ => ((T.conv x).sub_const _).abs
    simp only [sub_self, abs_zero, Finset.sum_const_zero] at this
    exact this.eventually (gt_mem_nhds hη0)
  filter_upwards [hinj, hclose] with N h1 h2
  have e1 := abs_compl_le (T.laws N).1 (T.laws N).2.1 (hφ N) (S.image (π N))
  rw [Finset.sum_image h1, Finset.sum_image h1] at e1
  have e2 := abs_compl_le T.law.1 T.law.2.1 (fun x => hφ N (π N x)) S
  have e3 : |∑ x ∈ S, Q N (π N x) * φ N (π N x) - ∑ x ∈ S, P x * φ N (π N x)| ≤ B * η := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun x _ => ?_)
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h2.le hB)
    rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hφ _ _) (abs_nonneg _)
  have e4 : ∑ x ∈ S, P x - ∑ x ∈ S, Q N (π N x) ≤ η := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun x _ => (le_abs_self _).trans_eq (abs_sub_comm _ _)).trans h2.le
  have e5 : B * (1 - ∑ x ∈ S, Q N (π N x)) ≤ B * (2 * η) :=
    mul_le_mul_of_nonneg_left (by linarith) hB
  have e6 : B * (1 - ∑ x ∈ S, P x) ≤ B * η := mul_le_mul_of_nonneg_left (by linarith) hB
  have e7 : 5 * (B * η) < ε := by
    have : η * (5 * (B + 1)) = ε := by
      rw [hη]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith
  rw [Real.dist_eq, sub_zero]
  rw [abs_le] at e1 e2 e3
  rw [abs_lt]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-! ## Trees read along `π` -/

def mapCell {K : Type} [AddCommGroup K] (π : G →+ K) (c : TCell G) : TCell K :=
  ⟨π c.step, c.bit, c.new, c.kids⟩

def mapTree {K : Type} [AddCommGroup K] (π : G →+ K) (t : ℕ → TCell G) : ℕ → TCell K :=
  mapCell π ∘ t

def mapState {K : Type} [AddCommGroup K] (π : G →+ K) (t : TState G h) : TState K h :=
  fun i => mapCell π (t i)

section Map

variable {K : Type} [AddCommGroup K] [DecidableEq K] (f : G →+ K)

omit [DecidableEq G] [DecidableEq K] in
lemma mapCell_blank : mapCell f blank = blank := by
  simp [mapCell, blank]

omit [DecidableEq G] [DecidableEq K] in
lemma tree_mapState (t : TState G h) : (mapState f t).tree = mapTree f t.tree := by
  funext i
  simp only [TState.tree, mapTree, Function.comp, mapState]
  split_ifs
  · rfl
  · exact (mapCell_blank f).symm

omit [DecidableEq G] [DecidableEq K] in
lemma childState_map (t : ℕ → TCell G) (j : Fin 2) :
    childState h (mapTree f t) j = mapState f (childState h t j) := by
  funext i
  simp only [childState, mapState, mapTree, Function.comp]
  split_ifs
  · exact (mapCell_blank f).symm
  · simp [mapCell]
  · rfl

omit [DecidableEq G] [DecidableEq K] in
lemma update_mapTree (t : ℕ → TCell G) (m : ℕ) (c : TCell G) :
    Function.update (mapTree f t) m (mapCell f c) = mapTree f (Function.update t m c) :=
  (Function.comp_update (mapCell f) t m c).symm

omit [DecidableEq G] [DecidableEq K] in
lemma posOf_map (t : ℕ → TCell G) (i : ℕ) : posOf (mapTree f t) i = f (posOf t i) := by
  unfold posOf
  rw [map_sum]
  rfl

lemma find_congr {α : Type*} (l : List α) (a b : α → Bool) (hab : ∀ x ∈ l, a x = b x) :
    l.find? a = l.find? b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.find?_cons, hab x List.mem_cons_self,
      ih fun y hy => hab y (List.mem_cons_of_mem _ hy)]

lemma lastBit_map (t : ℕ → TCell G) (m : ℕ) (z : G)
    (hz : ∀ j ∈ Finset.range m, posOf t j - z ≠ 0 → f (posOf t j - z) ≠ 0) :
    lastBit (mapTree f t) m (f z) = lastBit t m z := by
  unfold lastBit
  rw [find_congr _ _ (fun j => decide (Present t j ∧ posOf t j = z))]
  · rfl
  intro j hj
  rw [List.mem_reverse, List.mem_range, ← Finset.mem_range] at hj
  refine decide_eq_decide.2 (and_congr Iff.rfl ?_)
  rw [posOf_map]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  by_contra hne
  exact hz j hj (sub_ne_zero.2 hne) (by rw [map_sub, e, sub_self])

end Map

/-! ## Limits -/

lemma tendsto_oldSum (r : ℝ) (o : Option Bool) {F : Filter ℕ} {g g' : ℕ → Bool → Bool → ℝ}
    {l : Bool → Bool → ℝ} (hg : ∀ a n, Tendsto (fun N => g N a n - g' N a n) F (𝓝 (l a n))) :
    Tendsto (fun N => oldSum r o (g N) - oldSum r o (g' N)) F (𝓝 (oldSum r o l)) := by
  cases o with
  | some a => exact hg a false
  | none =>
    refine Tendsto.congr (fun N => ?_)
      (((hg true true).const_mul r).add ((hg false true).const_mul (1 - r)))
    simp only [oldSum]
    ring

lemma tendsto_emitSum (s p : ℝ) (a : Bool) {F : Filter ℕ} {g g' : ℕ → Bool → Fin 3 → ℝ}
    {l : Bool → Fin 3 → ℝ} (hg : ∀ b k, Tendsto (fun N => g N b k - g' N b k) F (𝓝 (l b k))) :
    Tendsto (fun N => emitSum s p a (g N) - emitSum s p a (g' N)) F (𝓝 (emitSum s p a l)) := by
  simp only [emitSum, ← Finset.sum_sub_distrib, ← mul_sub]
  exact tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun k _ => (hg b k).const_mul _

lemma oldSum_zero (r : ℝ) (o : Option Bool) : oldSum r o (fun _ _ => (0 : ℝ)) = 0 := by
  cases o <;> simp [oldSum]

lemma emitSum_zero (s p : ℝ) (a : Bool) : emitSum s p a (fun _ _ => (0 : ℝ)) = 0 := by
  simp [emitSum]

/-- The limit of one visit of `l` with data which converge at every tree. -/
lemma tendsto_visits_same (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (l : List ℕ)
    {g : ℕ → (ℕ → TCell G) → ℝ} {g₀ : (ℕ → TCell G) → ℝ} (hg : ∀ N t, |g N t| ≤ B)
    (hl : ∀ t, Tendsto (fun N => g N t) F (𝓝 (g₀ t))) (t : ℕ → TCell G) :
    Tendsto (fun N => visits P s r p l (g N) t) F (𝓝 (visits P s r p l g₀ t)) := by
  induction l generalizing t with
  | nil => exact hl t
  | cons m l ih =>
    simp only [visits, visit]
    split_ifs
    · refine tendsto_tsum_of_dominated_convergence (hP.2.1.summable.mul_right B) (fun x => ?_)
        (Eventually.of_forall fun N => norm_term_le (𝕜 := ℝ) hP fun x =>
          norm_oldSum_le (𝕜 := ℝ) hr _ fun a n =>
            norm_emitSum_le (𝕜 := ℝ) hs hp a fun b k =>
              norm_visits_le (𝕜 := ℝ) hP hs hr hp l (hg N) _)
      refine Tendsto.const_mul _ ?_
      have h0 := tendsto_oldSum r (lastBit t m (posOf t (m / 2) + x)) (F := F)
        (g := fun N a n => emitSum s p a fun b k =>
          visits P s r p l (g N) (Function.update t m ⟨x, b, n, k⟩))
        (g' := fun _ _ _ => 0)
        (l := fun a n => emitSum s p a fun b k =>
          visits P s r p l g₀ (Function.update t m ⟨x, b, n, k⟩))
        fun a n => by
          have h1 := tendsto_emitSum s p a (F := F)
            (g := fun N b k => visits P s r p l (g N) (Function.update t m ⟨x, b, n, k⟩))
            (g' := fun _ _ _ => 0)
            (l := fun b k => visits P s r p l g₀ (Function.update t m ⟨x, b, n, k⟩))
            fun b k => by simpa using ih (Function.update t m ⟨x, b, n, k⟩)
          simpa [emitSum_zero] using h1
      simpa [oldSum_zero] using h0
    · exact ih t

/-- The visits on the tori are those on the lattice, in the limit. -/
lemma tendsto_visits (T : Tori P δ π Q F) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (l : List ℕ)
    {g : ∀ N, (ℕ → TCell (H N)) → ℝ} (hg : ∀ N t, |g N t| ≤ B) (t : ℕ → TCell G) :
    Tendsto (fun N => visits (Q N) s r p l (g N) (mapTree (π N) t)
      - visits P s r p l (fun u => g N (mapTree (π N) u)) t) F (𝓝 0) := by
  induction l generalizing t with
  | nil =>
    simp only [visits, sub_self]
    exact tendsto_const_nhds
  | cons m l ih =>
    have hQ : ∀ N u, |visits (Q N) s r p l (g N) u| ≤ B := fun N u =>
      norm_visits_le (𝕜 := ℝ) (T.laws N) hs hr hp l (hg N) u
    have hL : ∀ N u, |visits P s r p l (fun u => g N (mapTree (π N) u)) u| ≤ B := fun N u =>
      norm_visits_le (𝕜 := ℝ) T.law hs hr hp l (fun _ => hg N _) u
    by_cases hm : Present t m
    swap
    · refine Tendsto.congr (fun N => ?_) (ih t)
      have hm' : ¬ Present (mapTree (π N) t) m := hm
      simp only [visits, visit, ite_eq_right hm, ite_eq_right hm']
    let Φ : ∀ N, H N → ℝ := fun N y =>
      oldSum r (lastBit (mapTree (π N) t) m (posOf (mapTree (π N) t) (m / 2) + y)) fun a n =>
        emitSum s p a fun b k =>
          visits (Q N) s r p l (g N) (Function.update (mapTree (π N) t) m ⟨y, b, n, k⟩)
    let Ψ : ℕ → G → ℝ := fun N x =>
      oldSum r (lastBit t m (posOf t (m / 2) + x)) fun a n => emitSum s p a fun b k =>
        visits P s r p l (fun u => g N (mapTree (π N) u)) (Function.update t m ⟨x, b, n, k⟩)
    have hΦ : ∀ N y, ‖Φ N y‖ ≤ B := fun N y =>
      norm_oldSum_le (𝕜 := ℝ) hr _ fun a n =>
        norm_emitSum_le (𝕜 := ℝ) hs hp a fun b k => hQ N _
    have hΨ : ∀ N x, ‖Ψ N x‖ ≤ B := fun N x =>
      norm_oldSum_le (𝕜 := ℝ) hr _ fun a n =>
        norm_emitSum_le (𝕜 := ℝ) hs hp a fun b k => hL N _
    have h1 := tendsto_step T Φ hΦ
    have h2 : Tendsto (fun N => ∑' x, P x * (Φ N (π N x) - Ψ N x)) F
        (𝓝 (∑' _ : G, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (T.law.2.1.summable.mul_right (B + B))
        (fun x => ?_) (Eventually.of_forall fun N => norm_term_le (𝕜 := ℝ) T.law fun x =>
          (norm_sub_le _ _).trans (add_le_add (hΦ N _) (hΨ N x)))
      have hev : ∀ᶠ N in F, ∀ j ∈ Finset.range m,
          posOf t j - (posOf t (m / 2) + x) ≠ 0 →
            π N (posOf t j - (posOf t (m / 2) + x)) ≠ 0 := by
        rw [eventually_all_finset]
        intro j _
        by_cases hj : posOf t j - (posOf t (m / 2) + x) = 0
        · exact Eventually.of_forall fun _ h => absurd hj h
        · exact (T.sep _ hj).mono fun _ h _ => h
      have h3 := tendsto_oldSum r (lastBit t m (posOf t (m / 2) + x)) (F := F)
        (g := fun N a n => emitSum s p a fun b k =>
          visits (Q N) s r p l (g N) (mapTree (π N) (Function.update t m ⟨x, b, n, k⟩)))
        (g' := fun N a n => emitSum s p a fun b k =>
          visits P s r p l (fun u => g N (mapTree (π N) u)) (Function.update t m ⟨x, b, n, k⟩))
        (l := fun _ _ => 0) fun a n => by
          have h4 := tendsto_emitSum s p a (F := F)
            (g := fun N b k =>
              visits (Q N) s r p l (g N) (mapTree (π N) (Function.update t m ⟨x, b, n, k⟩)))
            (g' := fun N b k =>
              visits P s r p l (fun u => g N (mapTree (π N) u))
                (Function.update t m ⟨x, b, n, k⟩))
            (l := fun _ _ => 0) fun b k => ih (Function.update t m ⟨x, b, n, k⟩)
          rwa [emitSum_zero] at h4
      rw [oldSum_zero] at h3
      have h5 : Tendsto (fun N => Φ N (π N x) - Ψ N x) F (𝓝 0) := by
        refine h3.congr' (hev.mono fun N hN => ?_)
        have e1 : lastBit (mapTree (π N) t) m (posOf (mapTree (π N) t) (m / 2) + π N x)
            = lastBit t m (posOf t (m / 2) + x) := by
          rw [posOf_map, ← map_add, lastBit_map _ _ _ _ hN]
        have e2 : ∀ (b n : Bool) (k : Fin 3),
            Function.update (mapTree (π N) t) m ⟨π N x, b, n, k⟩
              = mapTree (π N) (Function.update t m ⟨x, b, n, k⟩) :=
          fun b n k => update_mapTree (π N) t m ⟨x, b, n, k⟩
        simp only [Φ, Ψ, e1, e2]
      simpa using h5.const_mul (P x)
    rw [tsum_zero] at h2
    have h6 := h1.add h2
    rw [add_zero] at h6
    refine h6.congr fun N => ?_
    have hm' : Present (mapTree (π N) t) m := hm
    have s1 : Summable fun x => P x * Φ N (π N x) :=
      summable_step (𝕜 := ℝ) T.law fun x => hΦ N _
    have s2 : Summable fun x => P x * Ψ N x := summable_step (𝕜 := ℝ) T.law (hΨ N)
    simp only [visits, visit, ite_eq_left hm, ite_eq_left hm', mul_sub]
    rw [s1.tsum_sub s2]
    exact sub_add_sub_cancel _ _ _

/-! ## `M` and `ν` -/

/-- The function which `meanOp` averages. -/
def kidSum (f : TState G h → 𝕜) (T : ℕ → TCell G) : 𝕜 :=
  ∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0

omit [DecidableEq G] in
lemma norm_kidSum_le {f : TState G h → 𝕜} (hf : ∀ t, ‖f t‖ ≤ B) (T : ℕ → TCell G) :
    ‖kidSum f T‖ ≤ B + B := by
  have h0 : 0 ≤ B := (norm_nonneg _).trans (hf (childState h T 0))
  have h1 : ∀ j : Fin 2,
      ‖if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0‖ ≤ B := fun j => by
    split_ifs
    · exact hf _
    · rwa [norm_zero]
  unfold kidSum
  rw [Fin.sum_univ_two]
  exact (norm_add_le _ _).trans (add_le_add (h1 0) (h1 1))

lemma tendsto_meanOp (T : Tori P δ π Q F) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {f : ∀ N, TState (H N) h → ℝ} (hf : ∀ N t, |f N t| ≤ B) {f₀ : TState G h → ℝ}
    (hl : ∀ t, Tendsto (fun N => f N (mapState (π N) t)) F (𝓝 (f₀ t))) (t : TState G h) :
    Tendsto (fun N => meanOp (Q N) s r p (f N) (mapState (π N) t)) F
      (𝓝 (meanOp P s r p f₀ t)) := by
  have h1 := tendsto_visits T hs hr hp (List.range' (2 ^ h) (2 ^ h)) (B := B + B)
    (g := fun N => kidSum (f N)) (fun N u => norm_kidSum_le (𝕜 := ℝ) (hf N) u) t.tree
  have e : ∀ N, (fun u => kidSum (f N) (mapTree (π N) u))
      = kidSum (fun v => f N (mapState (π N) v)) := fun N => by
    funext u
    unfold kidSum
    simp only [childState_map]
    rfl
  have h2 := tendsto_visits_same T.law hs hr hp (List.range' (2 ^ h) (2 ^ h)) (F := F)
    (B := B + B) (g := fun N => kidSum fun v => f N (mapState (π N) v)) (g₀ := kidSum f₀)
    (fun N u => norm_kidSum_le (𝕜 := ℝ) (fun v => hf N _) u) (fun u => by
      refine tendsto_finsetSum _ fun j _ => ?_
      split_ifs
      · exact hl _
      · exact tendsto_const_nhds) t.tree
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr fun N => ?_
  rw [e, sub_add_cancel, ← tree_mapState]
  rfl

lemma tendsto_nu (T : Tori P δ π Q F) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {f : ∀ N, TState (H N) h → ℝ} (hf : ∀ N t, |f N t| ≤ B) {f₀ : TState G h → ℝ}
    (hl : ∀ t, Tendsto (fun N => f N (mapState (π N) t)) F (𝓝 (f₀ t))) :
    Tendsto (fun N => nu (h := h) (Q N) s r p (f N)) F (𝓝 (nu P s r p f₀)) := by
  have key : ∀ c : TCell G, Tendsto (fun N => visits (Q N) s r p (List.range' 2 (2 ^ h - 2))
      (fun u => f N fun i => u i) (Function.update (fun _ => blank) 1 (mapCell (π N) c))) F
      (𝓝 (visits P s r p (List.range' 2 (2 ^ h - 2)) (fun u => f₀ fun i => u i)
        (Function.update (fun _ => blank) 1 c))) := fun c => by
    have h1 := tendsto_visits T hs hr hp (List.range' 2 (2 ^ h - 2)) (B := B)
      (g := fun N u => f N fun i => u i) (fun N u => hf N _)
      (Function.update (fun _ => blank) 1 c)
    have h2 := tendsto_visits_same T.law hs hr hp (List.range' 2 (2 ^ h - 2)) (F := F) (B := B)
      (g := fun N u => f N (mapState (π N) fun i => u i)) (g₀ := fun u => f₀ fun i => u i)
      (fun N u => hf N _) (fun u => hl _) (Function.update (fun _ => blank) 1 c)
    have h3 := h1.add h2
    rw [zero_add] at h3
    refine h3.congr fun N => ?_
    have e : mapTree (π N) (Function.update (fun _ => blank) 1 c)
        = Function.update (fun _ => blank) 1 (mapCell (π N) c) := by
      rw [← update_mapTree]
      congr 1
      funext i
      exact mapCell_blank _
    rw [show (fun u => f N fun i => mapTree (π N) u i)
        = (fun u => f N (mapState (π N) fun i => u i)) from rfl, sub_add_cancel, e]
  have h4 := tendsto_oldSum r none (F := F)
    (g := fun N a _ => emitSum s p a fun b k =>
      visits (Q N) s r p (List.range' 2 (2 ^ h - 2)) (fun u => f N fun i => u i)
        (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩))
    (g' := fun _ _ _ => 0)
    (l := fun a _ => emitSum s p a fun b k =>
      visits P s r p (List.range' 2 (2 ^ h - 2)) (fun u => f₀ fun i => u i)
        (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩))
    fun a _ => by
      have h5 := tendsto_emitSum s p a (F := F)
        (g := fun N b k =>
          visits (Q N) s r p (List.range' 2 (2 ^ h - 2)) (fun u => f N fun i => u i)
            (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩))
        (g' := fun _ _ _ => 0)
        (l := fun b k =>
          visits P s r p (List.range' 2 (2 ^ h - 2)) (fun u => f₀ fun i => u i)
            (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩))
        fun b k => by
          have h6 := key ⟨0, b, true, k⟩
          simp only [mapCell, map_zero] at h6
          simpa using h6
      simpa [emitSum_zero] using h5
  simp only [oldSum_zero, sub_zero] at h4
  exact h4

/-! ## The system at real parameters -/

lemma ofReal_visits (l : List ℕ) (g : (ℕ → TCell G) → ℝ) (t : ℕ → TCell G) :
    visits P s (r : ℂ) (p : ℂ) l (fun u => (g u : ℂ)) t = ((visits P s r p l g t : ℝ) : ℂ) := by
  induction l generalizing t with
  | nil => rfl
  | cons m l ih =>
    simp only [visits, visit]
    split_ifs
    · rw [Complex.ofReal_tsum]
      refine tsum_congr fun x => ?_
      rw [Complex.ofReal_mul]
      congr 1
      cases lastBit t m (posOf t (m / 2) + x) <;>
        simp [oldSum, emitSum, bern, binw, ih]
    · exact ih t

lemma re_oldSum (o : Option Bool) (g : Bool → Bool → ℂ) :
    (oldSum (r : ℂ) o g).re = oldSum r o fun a n => (g a n).re := by
  cases o with
  | some a => rfl
  | none => simp [oldSum]

lemma re_emitSum (a : Bool) (v : Bool → Fin 3 → ℂ) :
    (emitSum s (p : ℂ) a v).re = emitSum s p a fun b k => (v b k).re := by
  unfold emitSum
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : bern (RCLike.ofReal s : ℂ) b * binw (p : ℂ) (1 + a.toNat - b.toNat) k
      = ((bern s b * binw p (1 + a.toNat - b.toNat) k : ℝ) : ℂ) := by
    cases b <;> simp [bern, binw]
  rw [e, Complex.re_ofReal_mul]
  rfl

lemma re_visits (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (l : List ℕ) {g : (ℕ → TCell G) → ℂ} (hg : ∀ t, ‖g t‖ ≤ B)
    (t : ℕ → TCell G) :
    (visits P s (r : ℂ) (p : ℂ) l g t).re = visits P s r p l (fun u => (g u).re) t := by
  induction l generalizing t with
  | nil => rfl
  | cons m l ih =>
    simp only [visits, visit]
    split_ifs
    · have hsum : Summable fun x => (RCLike.ofReal (P x) : ℂ) *
          oldSum (r : ℂ) (lastBit t m (posOf t (m / 2) + x)) fun a n =>
            emitSum s (p : ℂ) a fun b k =>
              visits P s (r : ℂ) (p : ℂ) l g (Function.update t m ⟨x, b, n, k⟩) :=
        summable_step (𝕜 := ℂ) hP (B := B) fun x =>
          norm_oldSum_le (𝕜 := ℂ) hr _ fun a n => norm_emitSum_le (𝕜 := ℂ) hs hp a fun b k =>
            norm_visits_le (𝕜 := ℂ) hP hs hr hp l hg _
      rw [Complex.re_tsum hsum]
      refine tsum_congr fun x => ?_
      refine (Complex.re_ofReal_mul _ _).trans ?_
      congr 1
      simp only [re_oldSum, re_emitSum, ih]
    · exact ih t

omit [DecidableEq G] in
lemma Ffun_mapState {K : Type} [AddCommGroup K] [DecidableEq K] (f : G →+ K) (t : TState G h) :
    (Ffun (mapState f t) : ℝ) = Ffun t := by
  unfold Ffun
  rw [tree_mapState]
  rfl

omit [DecidableEq G] in
lemma kidSum_re {f : TState G h → ℂ} (T : ℕ → TCell G) :
    (kidSum f T).re = kidSum (fun v => (f v).re) T := by
  unfold kidSum
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Existence, the bound and uniqueness at real parameters, from those at complex ones. -/
lemma real_system {lam ρ δ₀ C : ℝ}
    (hS : ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ →
      δ ≤ δ₀ → ∀ r p : ℂ, NearPar lam ρ r p → ∀ (f : TState G h → ℂ) (c : ℂ) (B : ℝ), Bdd B f →
        ∃ (V : TState G h → ℂ) (a : ℂ), IsSol P (sOf lam) r p f c V a ∧
          Bdd (C * (B + ‖c‖)) V ∧ ‖a‖ ≤ C * (B + ‖c‖) ∧
          ∀ V' a', IsSol P (sOf lam) r p f c V' a' → V' = V ∧ a' = a)
    (hρ : 0 ≤ ρ) (hP : IsStepLaw P δ) (hδ : δ ≤ δ₀) (hs : sOf lam ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hrs : |r - sOf lam| ≤ ρ) (hp : p ∈ Set.Icc (1 / 16 : ℝ) 1) :
    ∃ (V : TState G h → ℝ) (a : ℝ), IsSol P (sOf lam) r p (fun _ => 0) 1 V a ∧
      (∀ t, |V t| ≤ C) ∧ |a| ≤ C ∧
      ∀ V' a', IsSol P (sOf lam) r p (fun _ => 0) 1 V' a' → V' = V ∧ a' = a := by
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hp.1, hp.2⟩
  have hnear : NearPar lam ρ (r : ℂ) (p : ℂ) := by
    refine ⟨?_, p, hp, by simpa using hρ⟩
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact hrs
  obtain ⟨V, a, ⟨-, heq, hnu⟩, hV, ha, huniq⟩ := hS G P δ hP hδ r p hnear (fun _ => 0) 1 0
    (fun _ => by simp)
  rw [zero_add, norm_one, mul_one] at hV ha
  have hF : ∀ t : TState G h, (Ffun t : ℂ) = ((Ffun t : ℝ) : ℂ) := fun t => by
    unfold Ffun
    split_ifs <;> simp
  have hM : ∀ t, (meanOp P (sOf lam) (r : ℂ) p V t).re
      = meanOp P (sOf lam) r p (fun v => (V v).re) t := fun t => by
    refine (re_visits hP hs hr hp01 _ (B := C + C)
      (fun u => norm_kidSum_le (𝕜 := ℂ) hV u) _).trans ?_
    exact congrArg (fun g => visits P (sOf lam) r p _ g t.tree) (funext fun u => kidSum_re u)
  have hN : (nu P (sOf lam) (r : ℂ) p V).re = nu P (sOf lam) r p fun v => (V v).re := by
    have hv : ∀ u, (visits P (sOf lam) (r : ℂ) (p : ℂ) (List.range' 2 (2 ^ h - 2))
        (fun u => V fun i => u i) u).re
          = visits P (sOf lam) r p (List.range' 2 (2 ^ h - 2)) (fun u => (V fun i => u i).re) u :=
      fun u => re_visits hP hs hr hp01 _ (fun _ => hV _) u
    simp only [nu, rootMean, re_oldSum, re_emitSum, hv]
  refine ⟨fun v => (V v).re, a.re, ⟨⟨C, fun t => (Complex.abs_re_le_norm _).trans (hV t)⟩,
    fun t => ?_, ?_⟩, fun t => (Complex.abs_re_le_norm _).trans (hV t),
    (Complex.abs_re_le_norm _).trans ha, fun V' a' hsol => ?_⟩
  · have := congrArg Complex.re (heq t)
    rw [hF, Complex.add_re, Complex.sub_re, hM, Complex.re_mul_ofReal, Complex.zero_re] at this
    exact this
  · rw [← hN, hnu, Complex.one_re]
  · obtain ⟨⟨B', hB'⟩, heq', hnu'⟩ := hsol
    have hMc : ∀ t, meanOp P (sOf lam) (r : ℂ) p (fun v => (V' v : ℂ)) t
        = ((meanOp P (sOf lam) r p V' t : ℝ) : ℂ) := fun t => by
      have e : (kidSum fun v => (V' v : ℂ)) = fun u : ℕ → TCell G => ((kidSum V' u : ℝ) : ℂ) := by
        funext u
        unfold kidSum
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      change visits P (sOf lam) (r : ℂ) p _ (kidSum fun v => (V' v : ℂ)) t.tree = _
      rw [e, ofReal_visits]
      rfl
    have hNc : nu P (sOf lam) (r : ℂ) p (fun v : TState G h => (V' v : ℂ))
        = ((nu P (sOf lam) r p V' : ℝ) : ℂ) := by
      have hv := fun u => ofReal_visits (P := P) (s := sOf lam) (r := r) (p := p)
        (List.range' 2 (2 ^ h - 2)) (fun u => V' fun i => u i) u
      simp only [nu, rootMean, hv]
      simp [oldSum, emitSum, bern, binw]
    obtain ⟨h1, h2⟩ := huniq (fun v => (V' v : ℂ)) (a' : ℂ) ⟨⟨B', fun t => by
        rw [Complex.norm_real]; exact hB' t⟩, fun t => by
        have h0 : V' t - meanOp P (sOf lam) r p V' t + a' * Ffun t = 0 := heq' t
        rw [hMc, hF]
        change (V' t : ℂ) - ((meanOp P (sOf lam) r p V' t : ℝ) : ℂ)
          + (a' : ℂ) * ((Ffun t : ℝ) : ℂ) = 0
        exact_mod_cast h0, by rw [hNc, hnu', Complex.ofReal_one]⟩
    refine ⟨funext fun v => ?_, ?_⟩
    · rw [← h1]
      simp
    · rw [← h2]
      simp

lemma branchA_eq {lam : ℝ} {V : TState G h → ℝ} {a : ℝ}
    (hsol : IsSol P (sOf lam) r p (fun _ => 0) 1 V a)
    (huniq : ∀ V' a', IsSol P (sOf lam) r p (fun _ => 0) 1 V' a' → V' = V ∧ a' = a) :
    branchA P (sOf lam) r p h = -a := by
  have H : ∃ Va : (TState G h → ℝ) × ℝ, IsSol P (sOf lam) r p (fun _ => 0) 1 Va.1 Va.2 :=
    ⟨(V, a), hsol⟩
  rw [branchA, dite_eq_left H, (huniq _ _ H.choose_spec).2]

end TorusLimit

open TorusLimit

/-- `TorusLimitPiece` from the solvability of the linear system. -/
theorem TorusLimit_of (hS : SystemPiece) : TorusLimitPiece := by
  intro h hh lam hlam
  obtain ⟨δ₀, ρ, C, hδ₀, hρ, -, hsys⟩ := hS h hh lam hlam
  have hs0 : 0 < sOf lam := by
    unfold sOf
    positivity
  have hu0 : 0 < uOf lam := by
    unfold uOf sOf
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, by unfold uOf at hu0; linarith⟩
  refine ⟨δ₀, min ρ (min (sOf lam) (uOf lam)), hδ₀, lt_min hρ (lt_min hs0 hu0), ?_⟩
  intro G _ _ P δ hP hδ H _ _ π Q hQ hconv hsep r p hrs hp
  have hrρ : |r - sOf lam| ≤ ρ := hrs.trans (min_le_left _ _)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hrs.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := abs_le.1 (hrs.trans ((min_le_right _ _).trans (min_le_right _ _)))
    unfold uOf at h2
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hp.1, hp.2⟩
  have sysH := fun N => real_system (h := h) hsys hρ.le (hQ N) hδ hs hr hrρ hp
  choose V a hsol hV ha huniq using sysH
  obtain ⟨V₀, a₀, hsol₀, -, -, huniq₀⟩ := real_system (h := h) hsys hρ.le hP hδ hs hr hrρ hp
  simp only [branchA_eq (hsol _) (huniq _), branchA_eq hsol₀ huniq₀]
  refine Tendsto.neg ((tendsto_iff_ultrafilter _ _ _).2 fun u hu => ?_)
  have hlim : ∀ v : ℕ → ℝ, (∀ N, |v N| ≤ C) → ∃ x, |x| ≤ C ∧ Tendsto v (u : Filter ℕ) (𝓝 x) := by
    intro v hv
    obtain ⟨x, hx, hux⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds' (u.map v)
      (Ultrafilter.mem_map.2 (univ_mem' fun N => abs_le.1 (hv N)))
    exact ⟨x, abs_le.2 hx, hux⟩
  have hg := fun t : TState G h => hlim (fun N => V N (mapState (π N) t)) fun N => hV N _
  choose g hgC hgl using hg
  obtain ⟨α, -, hα⟩ := hlim a ha
  have T : Tori P δ π Q (u : Filter ℕ) :=
    ⟨hP, hQ, fun x => (hconv x).mono_left hu, fun x hx => (hsep x hx).filter_mono hu⟩
  have hsolg : IsSol P (sOf lam) r p (fun _ => 0) 1 g α := by
    refine ⟨⟨C, hgC⟩, fun t => ?_, ?_⟩
    · have h1 := tendsto_meanOp T hs hr hp01 hV hgl t
      have h2 := ((hgl t).sub h1).add (hα.mul_const (Ffun t : ℝ))
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun N => ?_)
      rw [← Ffun_mapState (π N) t]
      exact ((hsol N).2.1 _).symm
    · exact tendsto_nhds_unique (tendsto_nu T hs hr hp01 hV hgl)
        (tendsto_const_nhds.congr fun N => (hsol N).2.2.symm)
  rw [← (huniq₀ g α hsolg).2]
  exact hα

end StageB
end ArwLongrange
