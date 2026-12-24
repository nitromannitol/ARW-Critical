/-
Visits which do not look back. A visit finds an earlier position with probability at most a
multiple of `δ`, so the visits of a bounded number of vertices differ from the visits which always
draw a new old bit by a multiple of `δ` times the bound of the function.
-/
import LongRange.StageBTree

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {𝕜 : Type} [RCLike 𝕜]

/-- The range of the parameters in the bounds. -/
def Small (s : ℝ) (r p : 𝕜) : Prop := s ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r‖ ≤ 2 ∧ ‖p‖ ≤ 2

/-- The average over the old bit, the new bit and the number of children of a new visit. -/
def rootAvg (s : ℝ) (r p : 𝕜) (g : Bool → Fin 3 → 𝕜) : 𝕜 :=
  oldSum r none fun a _ => emitSum s p a g

/-- The average of `g` over one visit at the step `x`, with the old bit `o`. -/
def cellVal (s : ℝ) (r p : 𝕜) (o : Option Bool) (g : TCell G → 𝕜) (x : G) : 𝕜 :=
  oldSum r o fun a n => emitSum s p a fun b k => g ⟨x, b, n, k⟩

lemma norm_emitSum {s : ℝ} {p : 𝕜} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : ‖p‖ ≤ 2) (a : Bool)
    {g : Bool → Fin 3 → 𝕜} {B : ℝ} (hg : ∀ b k, ‖g b k‖ ≤ B) : ‖emitSum s p a g‖ ≤ 864 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg true 0)
  have hbern : ∀ b, ‖bern (s : 𝕜) b‖ ≤ 1 := by
    intro b
    cases b
    · have : bern (s : 𝕜) false = ((1 - s : ℝ) : 𝕜) := by simp [bern]
      rw [this, RCLike.norm_ofReal, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · have : bern (s : 𝕜) true = (s : 𝕜) := by simp [bern]
      rw [this, RCLike.norm_ofReal, abs_le]
      constructor <;> linarith [hs.1, hs.2]
  have hbinw : ∀ n ≤ 2, ∀ k : Fin 3, ‖binw p n k‖ ≤ 144 := by
    intro n hn k
    have h1 : ‖1 - p‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have h2 : n.choose k ≤ 4 := (Nat.choose_le_two_pow n k).trans
      (Nat.pow_le_pow_right two_pos hn)
    have h3 : ‖p‖ ^ (k : ℕ) ≤ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) hp _).trans
        ((pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ k.2)).trans (by norm_num))
    have h4 : ‖1 - p‖ ^ (n - (k : ℕ)) ≤ 9 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans
        ((pow_le_pow_right₀ (by norm_num) (by omega : n - (k : ℕ) ≤ 2)).trans (by norm_num))
    rw [binw, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_natCast]
    calc _ ≤ (4 : ℝ) * 4 * 9 := by
          gcongr
          exact_mod_cast h2
      _ = 144 := by norm_num
  have hn : 1 + a.toNat - (true : Bool).toNat ≤ 2 ∧ 1 + a.toNat - (false : Bool).toNat ≤ 2 := by
    cases a <;> decide
  have h : ∀ (b : Bool) (k : Fin 3),
      ‖bern (s : 𝕜) b * binw p (1 + a.toNat - b.toNat) k * g b k‖ ≤ 1 * 144 * B := by
    intro b k
    have hb : 1 + a.toNat - b.toNat ≤ 2 := by
      cases b
      exacts [hn.2, hn.1]
    rw [norm_mul, norm_mul]
    gcongr
    exacts [hbern b, hbinw _ hb k, hg b k]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => h b k)).trans_eq ?_)
  simp
  ring

lemma norm_oldSum {r : 𝕜} (hr : ‖r‖ ≤ 2) (o : Option Bool) {g : Bool → Bool → 𝕜} {B : ℝ}
    (hg : ∀ a n, ‖g a n‖ ≤ B) : ‖oldSum r o g‖ ≤ 5 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg true true)
  cases o with
  | some a => exact (hg a false).trans (by linarith)
  | none =>
    have h1 : ‖1 - r‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, show (5 : ℝ) * B = 2 * B + 3 * B by ring]
    gcongr
    exacts [hg _ _, hg _ _]

lemma norm_rootAvg {s : ℝ} {r p : 𝕜} (H : Small s r p) {g : Bool → Fin 3 → 𝕜} {B : ℝ}
    (hg : ∀ b k, ‖g b k‖ ≤ B) : ‖rootAvg s r p g‖ ≤ 4320 * B :=
  (norm_oldSum H.2.1 _ fun a _ => norm_emitSum H.1 H.2.2 a hg).trans_eq (by ring)

omit [AddCommGroup G] [DecidableEq G] in
lemma norm_cellVal {s : ℝ} {r p : 𝕜} (H : Small s r p) (o : Option Bool) {g : TCell G → 𝕜}
    {B : ℝ} (hg : ∀ c, ‖g c‖ ≤ B) (x : G) : ‖cellVal s r p o g x‖ ≤ 4320 * B :=
  (norm_oldSum H.2.1 _ fun a _ => norm_emitSum H.1 H.2.2 a fun _ _ => hg _).trans_eq (by ring)

omit [AddCommGroup G] [DecidableEq G] in
lemma cellVal_sub (s : ℝ) (r p : 𝕜) (o : Option Bool) (g g' : TCell G → 𝕜) (x : G) :
    cellVal s r p o (fun c => g c - g' c) x = cellVal s r p o g x - cellVal s r p o g' x := by
  cases o <;> simp only [cellVal, oldSum, emitSum, mul_sub, Finset.sum_sub_distrib]
  ring

omit [AddCommGroup G] [DecidableEq G] in
lemma cellVal_sum {ι : Type*} (I : Finset ι) (s : ℝ) (r p : 𝕜) (o : Option Bool)
    (g : ι → TCell G → 𝕜) (x : G) :
    cellVal s r p o (fun c => ∑ i ∈ I, g i c) x = ∑ i ∈ I, cellVal s r p o (g i) x := by
  classical
  induction I using Finset.induction with
  | empty => cases o <;> simp [cellVal, oldSum, emitSum]
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    cases o <;> simp only [cellVal, oldSum, emitSum, mul_add, Finset.sum_add_distrib]
    ring

omit [AddCommGroup G] [DecidableEq G] in
lemma cellVal_mul (s : ℝ) (r p : 𝕜) (o : Option Bool) (a : 𝕜) (g : TCell G → 𝕜) (x : G) :
    cellVal s r p o (fun c => a * g c) x = a * cellVal s r p o g x := by
  cases o <;> simp only [cellVal, oldSum, emitSum, Finset.mul_sum, mul_add]
  · simp only [mul_left_comm]
  · simp only [mul_left_comm]

/-- A new visit: the weights add up to `1`, and the mean number of children is `p (1 - s + r)`. -/
lemma rootAvg_const (s : ℝ) (r p a : 𝕜) : rootAvg s r p (fun _ _ => a) = a := by
  simp [rootAvg, oldSum, emitSum, bern, binw, Fin.sum_univ_three]
  ring

lemma rootAvg_kids (s : ℝ) (r p : 𝕜) :
    rootAvg s r p (fun _ k => ((k : ℕ) : 𝕜)) = p * (1 - (s : 𝕜) + r) := by
  simp [rootAvg, oldSum, emitSum, bern, binw, Fin.sum_univ_three]
  ring

/-! ## One new cell -/

/-- The average of `g` over a new cell. -/
noncomputable def freshMean (P : G → ℝ) (s : ℝ) (r p : 𝕜) (g : TCell G → 𝕜) : 𝕜 :=
  ∑' x : G, (P x : 𝕜) * cellVal s r p none g x

variable {P : G → ℝ} {δ s : ℝ} {r p : 𝕜}

omit [AddCommGroup G] [DecidableEq G] in
lemma hasSum_cast (hP : IsStepLaw P δ) (a : 𝕜) : HasSum (fun x => (P x : 𝕜) * a) a := by
  have := (RCLike.hasSum_ofReal (𝕜 := 𝕜)).2 hP.2.1
  simpa using this.mul_right a

omit [AddCommGroup G] [DecidableEq G] in
lemma summable_step (hP : IsStepLaw P δ) {v : G → 𝕜} {B : ℝ} (hv : ∀ x, ‖v x‖ ≤ B) :
    Summable fun x => (P x : 𝕜) * v x :=
  Summable.of_norm_bounded (hP.2.1.summable.mul_right B) fun x => by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hP.1 x)]
    exact mul_le_mul_of_nonneg_left (hv x) (hP.1 x)

omit [AddCommGroup G] [DecidableEq G] in
lemma norm_tsum_step (hP : IsStepLaw P δ) {v : G → 𝕜} {B : ℝ} (hv : ∀ x, ‖v x‖ ≤ B) :
    ‖∑' x, (P x : 𝕜) * v x‖ ≤ B := by
  have h := hP.2.1.mul_right B
  rw [one_mul] at h
  refine tsum_of_norm_bounded h fun x => ?_
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hP.1 x)]
  exact mul_le_mul_of_nonneg_left (hv x) (hP.1 x)

omit [AddCommGroup G] [DecidableEq G] in
lemma freshMean_of_new (hP : IsStepLaw P δ) {g : TCell G → 𝕜} {h : Bool → Fin 3 → 𝕜}
    (hg : ∀ x b k, g ⟨x, b, true, k⟩ = h b k) : freshMean P s r p g = rootAvg s r p h := by
  have : ∀ x, cellVal s r p none g x = rootAvg s r p h := fun x => by
    simp only [cellVal, rootAvg, oldSum, hg]
  simp only [freshMean, this]
  exact (hasSum_cast hP _).tsum_eq

/-! ## Several new cells -/

/-- The visit to vertex `m` which does not look back. -/
noncomputable def freshVisit (P : G → ℝ) (s : ℝ) (r p : 𝕜) (m : ℕ) (g : (ℕ → TCell G) → 𝕜)
    (t : ℕ → TCell G) : 𝕜 :=
  if Present t m then freshMean P s r p fun c => g (Function.update t m c) else g t

/-- The visits of `l` in this order, without looking back. -/
noncomputable def freshVisits (P : G → ℝ) (s : ℝ) (r p : 𝕜) :
    List ℕ → ((ℕ → TCell G) → 𝕜) → (ℕ → TCell G) → 𝕜
  | [], g => g
  | m :: l, g => freshVisit P s r p m (freshVisits P s r p l g)

omit [AddCommGroup G] [DecidableEq G] in
lemma freshVisits_append (l l' : List ℕ) (g : (ℕ → TCell G) → 𝕜) :
    freshVisits P s r p (l ++ l') g = freshVisits P s r p l (freshVisits P s r p l' g) := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [List.cons_append, freshVisits, ih]

omit [AddCommGroup G] [DecidableEq G] in
lemma norm_freshVisit (hP : IsStepLaw P δ) (H : Small s r p) (m : ℕ) {g : (ℕ → TCell G) → 𝕜}
    {B : ℝ} (hg : ∀ t, ‖g t‖ ≤ B) (t : ℕ → TCell G) :
    ‖freshVisit P s r p m g t‖ ≤ 4320 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg t)
  unfold freshVisit
  split_ifs
  · exact norm_tsum_step hP fun x => norm_cellVal H _ (fun c => hg _) x
  · exact (hg t).trans (by linarith)

omit [AddCommGroup G] [DecidableEq G] in
lemma norm_freshVisits (hP : IsStepLaw P δ) (H : Small s r p) (l : List ℕ)
    {g : (ℕ → TCell G) → 𝕜} {B : ℝ} (hg : ∀ t, ‖g t‖ ≤ B) (t : ℕ → TCell G) :
    ‖freshVisits P s r p l g t‖ ≤ 4320 ^ l.length * B := by
  induction l generalizing t with
  | nil => simpa [freshVisits] using hg t
  | cons m l ih =>
    rw [List.length_cons, pow_succ', mul_assoc]
    exact norm_freshVisit hP H m ih t

lemma norm_visits (hP : IsStepLaw P δ) (H : Small s r p) (l : List ℕ)
    {g : (ℕ → TCell G) → 𝕜} {B : ℝ} (hg : ∀ t, ‖g t‖ ≤ B) (t : ℕ → TCell G) :
    ‖visits P s r p l g t‖ ≤ 4320 ^ l.length * B := by
  induction l generalizing t with
  | nil => simpa [visits] using hg t
  | cons m l ih =>
    have hB : 0 ≤ B := (norm_nonneg _).trans (hg t)
    rw [List.length_cons, pow_succ', mul_assoc]
    change ‖visit P s r p m (visits P s r p l g) t‖ ≤ _
    unfold visit
    split_ifs
    · exact norm_tsum_step hP fun x => norm_cellVal H _ (fun c => ih _) x
    · exact (ih t).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

omit [AddCommGroup G] [DecidableEq G] in
lemma freshVisit_sub (hP : IsStepLaw P δ) (H : Small s r p) (m : ℕ) {g g' : (ℕ → TCell G) → 𝕜}
    {B B' : ℝ} (hg : ∀ t, ‖g t‖ ≤ B) (hg' : ∀ t, ‖g' t‖ ≤ B') (t : ℕ → TCell G) :
    freshVisit P s r p m (fun t => g t - g' t) t
      = freshVisit P s r p m g t - freshVisit P s r p m g' t := by
  unfold freshVisit
  split_ifs
  · simp only [freshMean, cellVal_sub, mul_sub]
    exact (summable_step hP fun x => norm_cellVal H _ (fun c => hg _) x).tsum_sub
      (summable_step hP fun x => norm_cellVal H _ (fun c => hg' _) x)
  · rfl

omit [AddCommGroup G] [DecidableEq G] in
lemma freshVisits_sub (hP : IsStepLaw P δ) (H : Small s r p) (l : List ℕ)
    {g g' : (ℕ → TCell G) → 𝕜} {B B' : ℝ} (hg : ∀ t, ‖g t‖ ≤ B) (hg' : ∀ t, ‖g' t‖ ≤ B') :
    freshVisits P s r p l (fun t => g t - g' t)
      = fun t => freshVisits P s r p l g t - freshVisits P s r p l g' t := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext t
    simp only [freshVisits, ih]
    exact freshVisit_sub hP H m (norm_freshVisits hP H l hg) (norm_freshVisits hP H l hg') t

/-! ## The difference -/

/-- One visit finds an earlier position with probability at most `m δ`. -/
lemma visit_sub_fresh (hP : IsStepLaw P δ) (H : Small s r p) (m : ℕ) {g : (ℕ → TCell G) → 𝕜}
    {B : ℝ} (hg : ∀ t, ‖g t‖ ≤ B) (t : ℕ → TCell G) :
    ‖visit P s r p m g t - freshVisit P s r p m g t‖ ≤ m * δ * (2 * (4320 * B)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg t)
  have hδ : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  unfold visit freshVisit
  split_ifs
  swap
  · rw [sub_self, norm_zero]
    positivity
  set c : TCell G → 𝕜 := fun c => g (Function.update t m c)
  set o : G → Option Bool := fun x => lastBit t m (posOf t (m / 2) + x)
  change ‖(∑' x, (P x : 𝕜) * cellVal s r p (o x) c x)
    - ∑' x, (P x : 𝕜) * cellVal s r p none c x‖ ≤ _
  have h1 : ∀ x, ‖cellVal s r p (o x) c x‖ ≤ 4320 * B := fun x =>
    norm_cellVal H _ (fun _ => hg _) x
  have h2 : ∀ x, ‖cellVal s r p none c x‖ ≤ 4320 * B := fun x =>
    norm_cellVal H _ (fun _ => hg _) x
  set S : Finset G := (Finset.range m).image fun j => posOf t j - posOf t (m / 2)
  have ho : ∀ x ∉ S, o x = none := by
    intro x hx
    refine Option.map_eq_none_iff.2 (List.find?_eq_none.2 fun j hj h => hx ?_)
    rw [List.mem_reverse, List.mem_range] at hj
    have h' := (of_decide_eq_true h).2
    exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, by rw [h', add_sub_cancel_left]⟩
  rw [← (summable_step hP h1).tsum_sub (summable_step hP h2),
    tsum_eq_sum (s := S) fun x hx => by rw [ho x hx, sub_self]]
  refine (norm_sum_le _ _).trans ?_
  have h3 : ∀ x ∈ S, ‖(P x : 𝕜) * cellVal s r p (o x) c x - (P x : 𝕜) * cellVal s r p none c x‖
      ≤ δ * (2 * (4320 * B)) := by
    intro x _
    rw [← mul_sub, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hP.1 x), two_mul (4320 * B)]
    exact mul_le_mul (hP.2.2 x) ((norm_sub_le _ _).trans (add_le_add (h1 x) (h2 x)))
      (norm_nonneg _) hδ
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc (m : ℝ)]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
  exact Finset.card_image_le.trans_eq (Finset.card_range m)

lemma visits_sub_fresh (hP : IsStepLaw P δ) (H : Small s r p) (N : ℕ) (l : List ℕ)
    (hl : ∀ m ∈ l, m ≤ N) {g : (ℕ → TCell G) → 𝕜} {B : ℝ} (hg : ∀ t, ‖g t‖ ≤ B)
    (t : ℕ → TCell G) :
    ‖visits P s r p l g t - freshVisits P s r p l g t‖
      ≤ l.length * N * δ * (2 * (4320 ^ l.length * B)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg t)
  have hδ : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  induction l generalizing t with
  | nil => simp [visits, freshVisits]
  | cons m l ih =>
    have ih' := ih fun n hn => hl n (List.mem_cons_of_mem _ hn)
    set V := visits P s r p l g with hV
    set F := freshVisits P s r p l g with hF
    have hVb : ∀ t, ‖V t‖ ≤ 4320 ^ l.length * B := norm_visits hP H l hg
    have hFb : ∀ t, ‖F t‖ ≤ 4320 ^ l.length * B := norm_freshVisits hP H l hg
    set E : ℝ := l.length * N * δ * (2 * (4320 ^ l.length * B)) with hE
    have h1 : ‖visit P s r p m V t - freshVisit P s r p m V t‖
        ≤ N * δ * (2 * (4320 * (4320 ^ l.length * B))) := by
      refine (visit_sub_fresh hP H m hVb t).trans ?_
      gcongr
      exact hl m List.mem_cons_self
    have h2 : ‖freshVisit P s r p m V t - freshVisit P s r p m F t‖ ≤ 4320 * E := by
      rw [← freshVisit_sub hP H m hVb hFb]
      exact norm_freshVisit hP H m ih' t
    change ‖visit P s r p m V t - freshVisit P s r p m F t‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (freshVisit P s r p m V t) _).trans
      ((add_le_add h1 h2).trans_eq ?_)
    rw [hE, List.length_cons]
    push_cast
    ring

/-! ## Cells which a function does not read -/

/-- `g` does not read the cell `m`. -/
def Indep (g : (ℕ → TCell G) → 𝕜) (m : ℕ) : Prop := ∀ t c, g (Function.update t m c) = g t

omit [AddCommGroup G] [DecidableEq G] in
lemma freshVisits_mul (l : List ℕ) {a g : (ℕ → TCell G) → 𝕜} (ha : ∀ m ∈ l, Indep a m) :
    freshVisits P s r p l (fun t => a t * g t) = fun t => a t * freshVisits P s r p l g t := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext t
    simp only [freshVisits, ih fun n hn => ha n (List.mem_cons_of_mem _ hn), freshVisit]
    split_ifs
    · have h : ∀ c, a (Function.update t m c) = a t := ha m List.mem_cons_self t
      simp only [freshMean, h, cellVal_mul, mul_left_comm _ (a t), tsum_mul_left]
    · rfl

omit [AddCommGroup G] [DecidableEq G] in
lemma freshVisits_sum (hP : IsStepLaw P δ) (H : Small s r p) {ι : Type*} (I : Finset ι)
    (l : List ℕ) {g : ι → (ℕ → TCell G) → 𝕜} {B : ℝ} (hg : ∀ i t, ‖g i t‖ ≤ B) :
    freshVisits P s r p l (fun t => ∑ i ∈ I, g i t)
      = fun t => ∑ i ∈ I, freshVisits P s r p l (g i) t := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    funext t
    simp only [freshVisits, ih, freshVisit]
    split_ifs
    · simp only [freshMean, cellVal_sum, Finset.mul_sum]
      exact Summable.tsum_finsetSum fun i _ => summable_step hP fun x =>
        norm_cellVal H _ (fun c => norm_freshVisits hP H l (hg i) _) x
    · rfl

omit [AddCommGroup G] [DecidableEq G] in
/-- Cells which are not visited keep their records. -/
lemma freshVisits_congr (l : List ℕ) {g g' : (ℕ → TCell G) → 𝕜} (t : ℕ → TCell G)
    (h : ∀ t' : ℕ → TCell G, (∀ i ∉ l, t' i = t i) → g t' = g' t') :
    freshVisits P s r p l g t = freshVisits P s r p l g' t := by
  induction l generalizing t with
  | nil => exact h t fun _ _ => rfl
  | cons m l ih =>
    have h1 : ∀ c, freshVisits P s r p l g (Function.update t m c)
        = freshVisits P s r p l g' (Function.update t m c) := fun c =>
      ih _ fun t' ht' => h t' fun i hi => by
        rw [List.mem_cons, not_or] at hi
        rw [ht' i hi.2, Function.update_of_ne hi.1]
    have h2 := ih t fun t' ht' => h t' fun i hi => ht' i (List.not_mem_of_not_mem_cons hi)
    simp only [freshVisits, freshVisit, h1, h2]

omit [AddCommGroup G] [DecidableEq G] in
lemma present_update {t : ℕ → TCell G} {m n : ℕ} (c : TCell G) (h : ∀ k, n / 2 ^ (k + 1) ≠ m) :
    Present (Function.update t m c) n ↔ Present t n := by
  unfold Present
  simp only [Function.update_of_ne (h _)]

omit [AddCommGroup G] [DecidableEq G] in
lemma indep_freshVisits (l : List ℕ) {g : (ℕ → TCell G) → 𝕜} {m : ℕ} (hg : Indep g m)
    (hl : ∀ n ∈ l, n ≠ m ∧ ∀ k, n / 2 ^ (k + 1) ≠ m) : Indep (freshVisits P s r p l g) m := by
  induction l with
  | nil => exact hg
  | cons n l ih =>
    intro t c
    have ih' := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    obtain ⟨hne, hanc⟩ := hl n List.mem_cons_self
    simp only [freshVisits, freshVisit, present_update c hanc, Function.update_comm hne.symm,
      ih' _ c]

omit [AddCommGroup G] [DecidableEq G] in
/-- Only the visits of the cells which `g` reads, and of their ancestors, matter. -/
lemma freshVisits_filter (hP : IsStepLaw P δ) (q : ℕ → Prop) [DecidablePred q] (l : List ℕ)
    {g : (ℕ → TCell G) → 𝕜} (hg : ∀ m ∈ l, ¬ q m → Indep g m)
    (hq : ∀ n ∈ l, q n → ∀ k, n / 2 ^ (k + 1) ∈ l → q (n / 2 ^ (k + 1))) :
    freshVisits P s r p l g = freshVisits P s r p (l.filter fun m => q m) g := by
  suffices ∀ l' : List ℕ, l' ⊆ l →
      freshVisits P s r p l' g = freshVisits P s r p (l'.filter fun m => q m) g from
    this l fun _ h => h
  intro l'
  induction l' with
  | nil => intro _; rfl
  | cons m l' ih =>
    intro hsub
    have hm : m ∈ l := hsub List.mem_cons_self
    have ih' := ih fun a ha => hsub (List.mem_cons_of_mem _ ha)
    by_cases hqm : q m
    · rw [List.filter_cons_of_pos (by simpa using hqm)]
      simp only [freshVisits, ih']
    · rw [List.filter_cons_of_neg (by simpa using hqm)]
      have h : Indep (freshVisits P s r p (l'.filter fun m => q m) g) m := by
        refine indep_freshVisits _ (hg m hm hqm) fun n hn => ?_
        rw [List.mem_filter, decide_eq_true_eq] at hn
        have hnl : n ∈ l := hsub (List.mem_cons_of_mem _ hn.1)
        refine ⟨fun h => hqm (h ▸ hn.2), fun k h => hqm ?_⟩
        exact h ▸ hq n hnl hn.2 k (h.symm ▸ hm)
      funext t
      simp only [freshVisits, ih', freshVisit]
      split_ifs
      · simp only [h t]
        exact (freshMean_of_new hP (h := fun _ _ => freshVisits P s r p
          (l'.filter fun m => q m) g t) fun _ _ _ => rfl).trans (rootAvg_const _ _ _ _)
      · rfl

end StageB
end ArwLongrange
