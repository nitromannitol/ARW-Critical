/-
`OperatorPiece` (lines 105, 110, 111 of the text): `M`, `ν`, `ν₀` and the pair operator are bounded
and linear, and `ν F = 1`.

The weights of one visit sum to `1` for every `r` and `p`, and when `‖r‖, ‖p‖ ≤ 2` their norms sum
to at most `125`. A run visits at most `2 ^ h` vertices.
-/
import LongRange.StageBTree

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {𝕜 : Type} [RCLike 𝕜] {h : ℕ}

/-! ## The weights of one visit -/

private lemma kids_le (a b : Bool) : 1 + a.toNat - b.toNat ≤ 2 := by
  cases a <;> cases b <;> decide

private lemma binw_sum (p : 𝕜) {n : ℕ} (hn : n ≤ 2) : ∑ k : Fin 3, binw p n k = 1 := by
  interval_cases n <;> simp [binw, Fin.sum_univ_three, Nat.choose]
  ring

private lemma emitSum_eq (s : ℝ) (p : 𝕜) (a : Bool) (g : Bool → Fin 3 → 𝕜) :
    emitSum s p a g = ∑ b : Bool, bern (s : 𝕜) b
      * ∑ k : Fin 3, binw p (1 + a.toNat - b.toNat) k * g b k := by
  unfold emitSum
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma emitSum_const (s : ℝ) (p : 𝕜) (a : Bool) (c : 𝕜) :
    emitSum s p a (fun _ _ => c) = c := by
  rw [emitSum_eq]
  simp_rw [← Finset.sum_mul, binw_sum p (kids_le a _), one_mul]
  simp [bern]
  ring

lemma emitSum_lin (s : ℝ) (p : 𝕜) (a : Bool) (c : 𝕜) (g₁ g₂ : Bool → Fin 3 → 𝕜) :
    emitSum s p a (fun b k => c * g₁ b k + g₂ b k)
      = c * emitSum s p a g₁ + emitSum s p a g₂ := by
  unfold emitSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

private lemma oldSum_const (r : 𝕜) (o : Option Bool) (c : 𝕜) :
    oldSum r o (fun _ _ => c) = c := by
  cases o <;> simp [oldSum]
  ring

lemma oldSum_lin (r : 𝕜) (o : Option Bool) (c : 𝕜) (g₁ g₂ : Bool → Bool → 𝕜) :
    oldSum r o (fun a n => c * g₁ a n + g₂ a n) = c * oldSum r o g₁ + oldSum r o g₂ := by
  cases o <;> simp [oldSum]
  ring

lemma emitSum_norm {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {p : 𝕜} (hp : ‖p‖ ≤ 2)
    (a : Bool) {g : Bool → Fin 3 → 𝕜} {M : ℝ} (hg : ∀ b k, ‖g b k‖ ≤ M) :
    ‖emitSum s p a g‖ ≤ 25 * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg true 0)
  have hq : ‖1 - p‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have inner : ∀ b, ‖∑ k : Fin 3, binw p (1 + a.toNat - b.toNat) k * g b k‖ ≤ 25 * M := by
    intro b
    have hn := kids_le a b
    generalize 1 + a.toNat - b.toNat = n at hn ⊢
    have term : ∀ k : Fin 3, ‖binw p n k * g b k‖
        ≤ ((n.choose k : ℝ) * 2 ^ (k : ℕ) * 3 ^ (n - k)) * M := by
      intro k
      rw [norm_mul]
      refine mul_le_mul ?_ (hg b k) (norm_nonneg _) (by positivity)
      unfold binw
      rw [norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_natCast]
      gcongr
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => term k).trans ?_)
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM
    interval_cases n <;> simp [Fin.sum_univ_three, Nat.choose] <;> norm_num
  have h1 : ‖bern (s : 𝕜) true‖ = s := by
    simp [bern, abs_of_nonneg hs.1]
  have h2 : ‖bern (s : 𝕜) false‖ = 1 - s := by
    rw [show bern (s : 𝕜) false = ((1 - s : ℝ) : 𝕜) by simp [bern], RCLike.norm_ofReal,
      abs_of_nonneg (by linarith [hs.2])]
  rw [emitSum_eq, Fintype.sum_bool]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, h1, h2]
  have a1 := mul_le_mul_of_nonneg_left (inner true) hs.1
  have a2 := mul_le_mul_of_nonneg_left (inner false) (show 0 ≤ 1 - s by linarith [hs.2])
  linarith

lemma oldSum_norm {r : 𝕜} (hr : ‖r‖ ≤ 2) (o : Option Bool) {g : Bool → Bool → 𝕜} {M : ℝ}
    (hg : ∀ a n, ‖g a n‖ ≤ M) : ‖oldSum r o g‖ ≤ 5 * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg true true)
  cases o with
  | some a => exact (hg a false).trans (by linarith)
  | none =>
    have hq : ‖1 - r‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 := mul_le_mul hr (hg true true) (norm_nonneg _) (by norm_num)
    have a2 := mul_le_mul hq (hg false true) (norm_nonneg _) (by norm_num)
    linarith

/-! ## Visits -/

variable {P : G → ℝ} {δ s : ℝ} {r p : 𝕜}

private lemma term_norm (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : ‖r‖ ≤ 2)
    (hp : ‖p‖ ≤ 2) (m : ℕ) {g : (ℕ → TCell G) → 𝕜} {M : ℝ} (hg : ∀ t, ‖g t‖ ≤ M)
    (t : ℕ → TCell G) (x : G) :
    ‖(P x : 𝕜) * oldSum r (lastBit t m (posOf t (m / 2) + x)) (fun a n =>
        emitSum s p a fun b k => g (Function.update t m ⟨x, b, n, k⟩))‖ ≤ P x * (125 * M) := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hP.1 x)]
  refine mul_le_mul_of_nonneg_left ?_ (hP.1 x)
  refine (oldSum_norm hr _ (M := 25 * M) fun a n =>
    emitSum_norm hs hp a fun b k => hg _).trans (by linarith)

private lemma visit_norm (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : ‖r‖ ≤ 2)
    (hp : ‖p‖ ≤ 2) (m : ℕ) {g : (ℕ → TCell G) → 𝕜} {M : ℝ} (hg : ∀ t, ‖g t‖ ≤ M)
    (t : ℕ → TCell G) : ‖visit P s r p m g t‖ ≤ 125 * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg t)
  unfold visit
  split_ifs
  · have hsum : HasSum (fun x => P x * (125 * M)) (125 * M) := by
      simpa using hP.2.1.mul_right (125 * M)
    exact tsum_of_norm_bounded hsum fun x => term_norm hP hs hr hp m hg t x
  · exact (hg t).trans (by linarith)

lemma visits_norm (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : ‖r‖ ≤ 2)
    (hp : ‖p‖ ≤ 2) (l : List ℕ) {g : (ℕ → TCell G) → 𝕜} {M : ℝ} (hg : ∀ t, ‖g t‖ ≤ M)
    (t : ℕ → TCell G) : ‖visits P s r p l g t‖ ≤ 125 ^ l.length * M := by
  induction l generalizing t with
  | nil => simpa [visits] using hg t
  | cons m l ih =>
    refine (visit_norm hP hs hr hp m ih t).trans (le_of_eq ?_)
    rw [List.length_cons, pow_succ']
    ring

private lemma visit_lin (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : ‖r‖ ≤ 2)
    (hp : ‖p‖ ≤ 2) (m : ℕ) {g₁ g₂ : (ℕ → TCell G) → 𝕜} {M : ℝ} (h₁ : ∀ t, ‖g₁ t‖ ≤ M)
    (h₂ : ∀ t, ‖g₂ t‖ ≤ M) (c : 𝕜) (t : ℕ → TCell G) :
    visit P s r p m (fun t => c * g₁ t + g₂ t) t
      = c * visit P s r p m g₁ t + visit P s r p m g₂ t := by
  unfold visit
  split_ifs
  · have s₁ := Summable.of_norm_bounded (hP.2.1.summable.mul_right (125 * M))
      fun x => term_norm hP hs hr hp m h₁ t x
    have s₂ := Summable.of_norm_bounded (hP.2.1.summable.mul_right (125 * M))
      fun x => term_norm hP hs hr hp m h₂ t x
    rw [← tsum_mul_left, ← (s₁.mul_left c).tsum_add s₂]
    refine tsum_congr fun x => ?_
    simp only [emitSum_lin, oldSum_lin]
    ring
  · rfl

lemma visits_lin (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : ‖r‖ ≤ 2)
    (hp : ‖p‖ ≤ 2) (l : List ℕ) {g₁ g₂ : (ℕ → TCell G) → 𝕜} {M : ℝ} (h₁ : ∀ t, ‖g₁ t‖ ≤ M)
    (h₂ : ∀ t, ‖g₂ t‖ ≤ M) (c : 𝕜) (t : ℕ → TCell G) :
    visits P s r p l (fun t => c * g₁ t + g₂ t) t
      = c * visits P s r p l g₁ t + visits P s r p l g₂ t := by
  induction l generalizing t with
  | nil => rfl
  | cons m l ih =>
    simp only [visits]
    rw [funext ih]
    exact visit_lin hP hs hr hp m (visits_norm hP hs hr hp l h₁)
      (visits_norm hP hs hr hp l h₂) c t

/-- A function which reads none of the visited cells is not changed by the visits. -/
private lemma visits_of_unread (hP : IsStepLaw P δ) {g : (ℕ → TCell G) → 𝕜} (l : List ℕ)
    (hl : ∀ m ∈ l, ∀ t c, g (Function.update t m c) = g t) : visits P s r p l g = g := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [visits]
    rw [ih fun k hk => hl k (List.mem_cons_of_mem _ hk)]
    funext t
    unfold visit
    split_ifs
    · simp only [hl m List.mem_cons_self, emitSum_const, oldSum_const]
      have hsum := ((RCLike.hasSum_ofReal (𝕜 := 𝕜)).mpr hP.2.1).mul_right (g t)
      rw [hsum.tsum_eq, RCLike.ofReal_one, one_mul]
    · rfl

/-! ## The root -/

private lemma rootMean_Ffun (hP : IsStepLaw P δ) (hh : 1 ≤ h) (o : Option Bool) :
    rootMean P s r p o (Ffun (G := G) (h := h)) = 1 := by
  have h1 : 1 < 2 ^ h := Nat.one_lt_two_pow (by omega)
  have hF : (fun T : ℕ → TCell G => Ffun (𝕜 := 𝕜) (G := G) (h := h) fun i => T i)
      = fun T => if (T 1).new then 1 else 0 := by
    funext T
    simp [Ffun, TState.tree, h1]
  have hinv : visits P s r p (List.range' 2 (2 ^ h - 2))
      (fun T : ℕ → TCell G => if (T 1).new then (1 : 𝕜) else 0)
      = fun T => if (T 1).new then 1 else 0 := by
    refine visits_of_unread hP _ fun m hm t c => ?_
    have : 1 ≠ m := by
      rw [List.mem_range'_1] at hm
      omega
    simp only [Function.update_of_ne this]
  unfold rootMean
  rw [hF, hinv]
  simp only [Function.update_self, ite_true, emitSum_const, oldSum_const]

lemma rootMean_norm (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : ‖r‖ ≤ 2)
    (hp : ‖p‖ ≤ 2) (hh : 1 ≤ h) (o : Option Bool) {f : TState G h → 𝕜} {B : ℝ} (hf : Bdd B f) :
    ‖rootMean P s r p o f‖ ≤ 2 * 125 ^ (2 ^ h) * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  have h2 : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
  have key : ‖rootMean P s r p o f‖ ≤ 5 * (25 * (125 ^ (2 ^ h - 2) * B)) := by
    refine oldSum_norm hr o fun a _ => emitSum_norm hs hp a fun b k => ?_
    have := visits_norm (r := r) (p := p) hP hs hr hp (List.range' 2 (2 ^ h - 2))
      (g := fun T => f fun i => T i) (fun T => hf _)
      (Function.update (fun _ => blank) 1 ⟨0, b, true, k⟩)
    simpa using this
  have hpow : (125 : ℝ) * 125 ^ (2 ^ h - 2) ≤ 125 ^ (2 ^ h) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine key.trans ?_
  have := mul_le_mul_of_nonneg_right hpow hB
  have : (0 : ℝ) ≤ 125 ^ (2 ^ h) * B := by positivity
  linarith

lemma rootMean_lin (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : ‖r‖ ≤ 2)
    (hp : ‖p‖ ≤ 2) (o : Option Bool) {f g : TState G h → 𝕜} {B : ℝ} (hf : Bdd B f)
    (hg : Bdd B g) (c : 𝕜) :
    rootMean P s r p o (fun x => c * f x + g x)
      = c * rootMean P s r p o f + rootMean P s r p o g := by
  unfold rootMean
  simp only [visits_lin (r := r) (p := p) hP hs hr hp _
    (g₁ := fun T : ℕ → TCell G => f fun i => T i) (g₂ := fun T : ℕ → TCell G => g fun i => T i)
    (fun T => hf _) (fun T => hg _), emitSum_lin, oldSum_lin]

/-! ## The piece -/

theorem OperatorPiece_holds : OperatorPiece := by
  intro h hh
  refine ⟨2 * 125 ^ (2 ^ h), by positivity, ?_⟩
  intro G _ _ P δ hP s hs r p hr hp
  refine ⟨rootMean_Ffun hP hh none, rootMean_Ffun hP hh (some false), ?_⟩
  intro f g B hf hg
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  set l := List.range' (2 ^ h) (2 ^ h) with hl
  have len : l.length = 2 ^ h := by simp [hl]
  have kids : ∀ (u : TState G h → ℂ), Bdd B u → ∀ T : ℕ → TCell G,
      ‖∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then u (childState h T j) else 0‖ ≤ 2 * B := by
    intro u hu T
    refine (norm_sum_le _ _).trans ?_
    have term : ∀ j : Fin 2,
        ‖(if (j : ℕ) < ((T 1).kids : ℕ) then u (childState h T j) else 0)‖ ≤ B := by
      intro j
      split_ifs
      · exact hu _
      · simpa using hB
    refine (Finset.sum_le_sum fun j _ => term j).trans (le_of_eq ?_)
    simp
  have two : ∀ T : ℕ → TCell G,
      ‖(if ((T 1).kids : ℕ) = 2 then f (childState h T 0) * g (childState h T 1) else 0)‖
        ≤ B ^ 2 := by
    intro T
    split_ifs
    · rw [norm_mul, sq]
      exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hB
    · rw [norm_zero]
      positivity
  refine ⟨fun t => ?_, rootMean_norm hP hs hr hp hh none hf,
    rootMean_norm hP hs hr hp hh (some false) hf, fun t => ?_, fun c => ⟨fun t => ?_,
      rootMean_lin hP hs hr hp none hf hg c, rootMean_lin hP hs hr hp (some false) hf hg c⟩⟩
  · refine (visits_norm hP hs hr hp l (kids f hf) t.tree).trans (le_of_eq ?_)
    rw [len]
    ring
  · refine (visits_norm hP hs hr hp l two t.tree).trans ?_
    rw [len]
    have : (0 : ℝ) ≤ 125 ^ (2 ^ h) * B ^ 2 := by positivity
    linarith
  · unfold meanOp
    rw [← visits_lin hP hs hr hp l (kids f hf) (kids g hg) c t.tree]
    congr 1
    funext T
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

end StageB
end ArwLongrange
