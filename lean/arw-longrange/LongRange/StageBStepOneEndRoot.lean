/-
The end statements of Step 1 (`StageBStepOneEnd`) follow from the statements of `StageBStepOne` and,
on the torus, of the walk, of the torus model and of the bridge. Those are hypotheses here.
-/
import LongRange.StageBStepOneEnd

open Filter ArwMonotonicity

namespace ArwLongrange.StepOne

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {θ : V → ℕ} {W : Finset V}

/-! ## What the rows on `stabAt` give -/

lemma topple_move_congr (i : V) {f g : Conf V → ℝ} {η : Conf V}
    (h : ∀ m : Move V, f (move i m η) = g (move i m η)) : ArwMonotonicity.topple N i f η = ArwMonotonicity.topple N i g η := by
  have ha : f (attempt η i) = g (attempt η i) := h none
  have hl : f (leave η i) = g (leave η i) := h (some none)
  have hj : ∀ j, f (jump η i j) = g (jump η i j) := fun j => h (some (some j))
  unfold ArwMonotonicity.topple
  simp only [ha, hl, hj]

/-- A property which topplings preserve: only the values of `f` where it holds matter. -/
lemma stabAt_congr_closed {f f' : Conf V → ℝ} (C : Conf V → Prop)
    (hC : ∀ η, ∀ i ∈ W, θ i ≤ actives (η i) → C η → ∀ m : Move V, C (move i m η))
    (h : ∀ η, C η → f η = f' η) {η : Conf V} (hη : C η) :
    stabAt N θ W f η = stabAt N θ W f' η := by
  have key : ∀ n η, C η → (ostepAt N θ W)^[n] (onStableAt θ W f) η =
      (ostepAt N θ W)^[n] (onStableAt θ W f') η := by
    intro n
    induction n with
    | zero => intro η hη; simp only [Function.iterate_zero, id_eq, onStableAt, h η hη]
    | succ n ih =>
      intro η hη
      rw [Function.iterate_succ', Function.comp_apply, Function.comp_apply]
      unfold ostepAt
      split
      · rename_i hex
        exact topple_move_congr _ fun m =>
          ih _ (hC η _ hex.choose_spec.1 hex.choose_spec.2 hη m)
      · exact ih η hη
  unfold stabAt
  exact congrArg (limUnder atTop) (funext fun n => key n η hη)

variable (hspec : StabSpecAt.{u}) (huniq : StabUniqueAt.{u}) (hN : Admissible N)
  (hθ : ∀ i, 1 ≤ θ i)

include hspec huniq hN hθ

lemma stabAt_congr_stable {f f' : Conf V → ℝ} (h : ∀ ζ, StableAt θ W ζ → f ζ = f' ζ) :
    stabAt N θ W f = stabAt N θ W f' :=
  huniq V N hN θ hθ W _ f' (hspec V N hN θ hθ W f).1
    fun η hη => ((hspec V N hN θ hθ W f).2 η hη).trans (h η hη)

lemma stabAt_lin (c d : ℝ) (f g : Conf V → ℝ) (η : Conf V) :
    stabAt N θ W (fun ζ => c * f ζ + d * g ζ) η =
      c * stabAt N θ W f η + d * stabAt N θ W g η := by
  have h : (fun η => c * stabAt N θ W f η + d * stabAt N θ W g η) =
      stabAt N θ W (fun ζ => c * f ζ + d * g ζ) := by
    refine huniq V N hN θ hθ W _ _ (fun η i hi ha => ?_) fun η hη => ?_
    · rw [topple_add, topple_smul, topple_smul, (hspec V N hN θ hθ W f).1 η i hi ha,
        (hspec V N hN θ hθ W g).1 η i hi ha]
    · simp only [(hspec V N hN θ hθ W f).2 η hη, (hspec V N hN θ hθ W g).2 η hη]
  exact (congrFun h η).symm

lemma stabAt_zero (η : Conf V) : stabAt N θ W (fun _ => 0) η = 0 := by
  have := stabAt_lin hspec huniq hN hθ (W := W) 0 0 (fun _ => 0) (fun _ => 0) η
  simpa using this

lemma stabAt_smul (c : ℝ) (f : Conf V → ℝ) (η : Conf V) :
    stabAt N θ W (fun ζ => c * f ζ) η = c * stabAt N θ W f η := by
  simpa using stabAt_lin hspec huniq hN hθ (W := W) c 0 f f η

lemma stabAt_sum {ι : Type*} (t : Finset ι) (f : ι → Conf V → ℝ) (η : Conf V) :
    stabAt N θ W (fun ζ => ∑ k ∈ t, f k ζ) η = ∑ k ∈ t, stabAt N θ W (f k) η := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using stabAt_zero hspec huniq hN hθ (W := W) η
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    rw [← ih]
    simpa using stabAt_lin hspec huniq hN hθ (W := W) 1 1 (f k) (fun ζ => ∑ k ∈ t, f k ζ) η

omit hspec huniq hN hθ

/-! ## The visits -/

lemma two_pos (S : Finset V) (i : V) : 1 ≤ two S i := by
  unfold two; split <;> omega

lemma two_empty : two (∅ : Finset V) = fun _ => 1 := by
  funext i; simp [two]

lemma two_self (j : V) : two {j} j = 2 := by simp [two]

lemma two_ne {j i : V} (h : i ≠ j) : two {j} i = 1 := by simp [two, h]

lemma visAt_of_active (hmass : StabMassAt.{u}) (hN : Admissible N) {j : V} {η : Conf V}
    (hj : 0 < actives (η j)) : visAt N (fun _ => 1) j η = 1 := by
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  rw [← hmass V N hN _ hθ (Finset.univ.erase j) η]
  refine stabAt_congr_closed (fun ζ => 0 < actives (ζ j)) (fun ζ i hi _ h m => ?_)
    (fun ζ h => by simp [h]) hj
  exact active_move (Finset.ne_of_mem_erase hi).symm h m

lemma isSome_move {j i : V} (h : i ≠ j) {η : Conf V} {m : Move V} (hm : m ≠ some (some j)) :
    move i m η j = η j := by
  have hj : j ≠ i := h.symm
  match m, hm with
  | none, _ => exact Function.update_of_ne hj _ _
  | some none, _ => exact Function.update_of_ne hj _ _
  | some (some l), hm =>
    have hl : j ≠ l := fun e => hm (by rw [e])
    change Function.update (leave η i) l _ j = η j
    rw [Function.update_of_ne hl]
    exact Function.update_of_ne hj _ _

lemma active_jump (η : Conf V) (i j : V) : 0 < actives (move i (some (some j)) η j) := by
  change 0 < actives (Function.update (leave η i) j (arrive (leave η i j)) j)
  rw [Function.update_self]
  exact actives_arrive_pos _

lemma active_of_two {i : V} {η : Conf V} (h : 2 ≤ actives (η i)) (m : Move V) :
    0 < actives (move i m η i) := by
  obtain ⟨k, hk⟩ : ∃ k, η i = some k := by
    cases hi : η i with
    | none => rw [hi] at h; simp [actives] at h
    | some k => exact ⟨k, rfl⟩
  have h2 : 2 ≤ k := by rw [hk] at h; exact h
  match m with
  | none =>
    change 0 < actives (Function.update η i (sleepTry (η i)) i)
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    rw [Function.update_self, hk]
    exact Nat.succ_pos _
  | some none =>
    change 0 < actives (Function.update η i (some (actives (η i) - 1)) i)
    rw [Function.update_self, hk]
    change 0 < k - 1
    omega
  | some (some l) =>
    by_cases hl : i = l
    · subst hl; exact active_jump η i i
    · change 0 < actives (Function.update (leave η i) l _ i)
      rw [Function.update_of_ne hl]
      change 0 < actives (Function.update η i (some (actives (η i) - 1)) i)
      rw [Function.update_self, hk]
      change 0 < k - 1
      omega

theorem OffHit_of (hspec : StabSpecAt.{u}) (huniq : StabUniqueAt.{u}) (hmass : StabMassAt.{u})
    (hnest : StabNest.{u}) : OffHit.{u} := by
  intro V _ _ P p lam j _ _ _ _ _ hN η
  set N := chain P p lam with hNdef
  set vis : Conf V → ℝ := visAt N (fun _ => 1) j with hvis
  set G : Conf V → ℝ := fun ζ => if (ζ j).isNone then 1 - vis ζ else 0 with hG
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  have h2 := two_pos ({j} : Finset V)
  have hVis : HarmonicAt N (fun _ => 1) (Finset.univ.erase j) vis :=
    (hspec V N hN _ hθ _ _).1
  have hGharm : HarmonicAt N (two {j}) Finset.univ G := by
    intro ζ i _ ha
    by_cases hz : (ζ j).isNone
    · have hij : i ≠ j := by
        rintro rfl
        rw [Option.isNone_iff_eq_none.1 hz, two_self] at ha
        simp [actives] at ha
      rw [two_ne hij] at ha
      have h1 : ArwMonotonicity.topple N i G ζ = ArwMonotonicity.topple N i (fun ξ => 1 - vis ξ) ζ := by
        refine topple_move_congr i fun m => ?_
        by_cases hm : m = some (some j)
        · have hact := active_jump ζ i j
          rw [hm]
          have : vis (move i (some (some j)) ζ) = 1 := visAt_of_active hmass hN hact
          simp only [hG, this, sub_self, ite_self]
        · have : (move i m ζ j).isNone := by rw [isSome_move hij hm]; exact hz
          simp only [hG, this, ite_true]
      have h3 : ArwMonotonicity.topple N i (fun ξ => 1 - vis ξ) ζ = 1 - ArwMonotonicity.topple N i vis ζ := by
        have e : (fun ξ => 1 - vis ξ) = fun ξ => (1 : ℝ) + (-1) * vis ξ := by funext ξ; ring
        rw [e, topple_add, topple_const, topple_smul]; ring
      rw [h1, h3, hVis ζ i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) ha]
      simp only [hG, hz, ite_true]
    · have h0 : G ζ = 0 := by simp only [hG, hz, ite_false, Bool.false_eq_true]
      have h1 : ArwMonotonicity.topple N i G ζ = ArwMonotonicity.topple N i (fun _ => (0 : ℝ)) ζ := by
        refine topple_move_congr i fun m => ?_
        have : ¬ (move i m ζ j).isNone := by
          by_cases hij : i = j
          · subst hij
            rw [two_self] at ha
            have := active_of_two ha m
            intro h
            rw [Option.isNone_iff_eq_none.1 h] at this
            simp [actives] at this
          · by_cases hm : m = some (some j)
            · intro h
              have := active_jump ζ i j
              rw [← hm, Option.isNone_iff_eq_none.1 h] at this
              simp [actives] at this
            · rw [isSome_move hij hm]; exact hz
        simp only [hG, this, ite_false, Bool.false_eq_true]
      rw [h1, topple_const, h0]
  have hasleep : asleep N j = stabAt N (two {j}) Finset.univ (asleep N j) :=
    hnest V N hN _ _ _ _ Finset.Subset.rfl hθ h2 _
  have hG' : G = stabAt N (two {j}) Finset.univ G :=
    huniq V N hN _ h2 _ _ _ hGharm fun _ _ => rfl
  have key : asleep N j η = stabAt N (two {j}) Finset.univ
      (fun ζ => 1 * (if actives (ζ j) = 1 then asleep N j ζ else 0) + 1 * G ζ) η := by
    conv_lhs => rw [hasleep]
    refine congrFun (stabAt_congr_stable hspec huniq hN h2 fun ζ hζ => ?_) η
    have hj : actives (ζ j) < 2 := by simpa [two_self] using hζ j (Finset.mem_univ j)
    have hoth : ∀ i, i ≠ j → actives (ζ i) < 1 := fun i hi => by
      simpa [two_ne hi] using hζ i (Finset.mem_univ i)
    by_cases h1 : actives (ζ j) = 1
    · have : ¬ (ζ j).isNone := fun h => by
        rw [Option.isNone_iff_eq_none.1 h] at h1; simp [actives] at h1
      simp only [h1, hG, this, ite_true, ite_false, Bool.false_eq_true]; ring
    · have h0 : actives (ζ j) = 0 := by omega
      have hst : StableAt (fun _ => 1) Finset.univ ζ := fun i _ => by
        rcases eq_or_ne i j with rfl | hi
        · change actives (ζ i) < 1; omega
        · exact hoth i hi
      have ha : asleep N j ζ = if (ζ j).isNone then 1 else 0 :=
        (hspec V N hN _ hθ _ _).2 ζ hst
      have hv : vis ζ = 0 := by
        have : StableAt (fun _ => 1) (Finset.univ.erase j) ζ := fun i _ => hst i (Finset.mem_univ i)
        have e := (hspec V N hN _ hθ _ (fun ξ => if 0 < actives (ξ j) then (1 : ℝ) else 0)).2 ζ this
        rw [hvis]; unfold visAt; rw [e]; simp [h0]
      simp only [h1, hG, ha, hv, ite_false, sub_zero]; ring
  rw [key, stabAt_lin hspec huniq hN h2, ← hG', one_mul, one_mul]
  rfl

/-! ## The pending jumps -/

section Pending

variable {P : V → V → ℝ}

lemma landing_mono (hP : ∀ x y, 0 ≤ P x y) {H H' : Conf V → ℝ} (h : ∀ η, H η ≤ H' η) :
    ∀ (q : List (V × ℕ)) (η : Conf V), landing P H q η ≤ landing P H' q η
  | [], η => h η
  | _ :: q, _ => Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (landing_mono hP h q _) (hP _ _)

lemma landing_lin (c d : ℝ) (H H' : Conf V → ℝ) : ∀ (q : List (V × ℕ)) (η : Conf V),
    landing P (fun ζ => c * H ζ + d * H' ζ) q η = c * landing P H q η + d * landing P H' q η
  | [], _ => rfl
  | e :: q, η => by
    simp only [landing, landing_lin c d H H' q, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring

lemma landing_const (h1 : ∀ x, ∑ y, P x y = 1) (c : ℝ) : ∀ (q : List (V × ℕ)) (η : Conf V),
    landing P (fun _ => c) q η = c
  | [], _ => rfl
  | e :: q, η => by simp only [landing, landing_const h1 c q, ← Finset.sum_mul, h1, one_mul]

lemma landing_sum {ι : Type*} (t : Finset ι) (c : ι → ℝ) (f : ι → Conf V → ℝ) :
    ∀ (q : List (V × ℕ)) (η : Conf V),
    landing P (fun ζ => ∑ k ∈ t, c k * f k ζ) q η = ∑ k ∈ t, c k * landing P (f k) q η
  | [], _ => rfl
  | e :: q, η => by
    simp only [landing, landing_sum t c f q, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring

lemma val_lin (s p : ℝ) (D : ℕ) (w : V → Bool → ℝ) (c d : ℝ)
    (g g' : (V → Bool) → List (V × ℕ) → ℝ) : ∀ (n : ℕ) (a : V → Bool) (q : List (V × ℕ)),
    val P s p D w (fun a q => c * g a q + d * g' a q) n a q =
      c * val P s p D w g n a q + d * val P s p D w g' n a q := by
  intro n
  induction n with
  | zero => intro a q; rfl
  | succ n ih =>
    intro a q
    simp only [val]
    split
    · rfl
    · simp only [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun i _ => by ring

lemma val_sum {ι : Type*} (s p : ℝ) (D : ℕ) (w : V → Bool → ℝ) (t : Finset ι) (c : ι → ℝ)
    (g : ι → (V → Bool) → List (V × ℕ) → ℝ) (n : ℕ) (a : V → Bool) (q : List (V × ℕ)) :
    val P s p D w (fun a q => ∑ k ∈ t, c k * g k a q) n a q =
      ∑ k ∈ t, c k * val P s p D w (g k) n a q := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using val_lin (P := P) s p D w 0 0 (fun _ _ => 0) (fun _ _ => 0) n a q
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    rw [← ih]
    simpa using val_lin (P := P) s p D w (c k) 1 (g k) (fun a q => ∑ k ∈ t, c k * g k a q) n a q

/-- A harmonic mean is unchanged by the release, to any depth. -/
lemma release_eq (hlink : Link.{u}) {p lam : ℝ} (h0 : ∀ x y, 0 ≤ P x y)
    (h1 : ∀ x, ∑ y, P x y = 1) (hp : 0 < p) (hp1 : p < 1) (hlam : 0 < lam)
    (hN : Admissible (chain P p lam)) {H : Conf V → ℝ}
    (hH : HarmonicAt (chain P p lam) (fun _ => 1) Finset.univ H) (D : ℕ) :
    ∀ (n : ℕ) (a : V → Bool) (q : List (V × ℕ)),
    landing P H q (ofPattern a) =
      val P (lam / (1 + lam)) p D wAll (fun a q => landing P H q (ofPattern a)) n a q := by
  intro n
  induction n with
  | zero => intro a q; rfl
  | succ n ih =>
    intro a q
    simp only [val]
    split
    · rfl
    · rename_i x m hfind
      obtain ⟨hm, q₁, q₂, rfl, hq₁⟩ := List.find?_eq_some_iff_append.1 hfind
      have he : (q₁ ++ (x, m) :: q₂).eraseP (fun e => decide (e.2 ≤ D)) = q₁ ++ q₂ := by
        rw [List.eraseP_append_right _ (fun e he => by simpa using hq₁ e he),
          List.eraseP_cons_of_pos (by exact hm)]
      rw [he, hlink V P p lam h0 h1 hp hp1 hlam hN H hH a q₁ q₂ x m]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun i _ => ?_
      rw [← ih]
      simp only [wAll, mul_one]

end Pending

/-! ## Holding one particle at `j` -/

lemma visAt_eq_held (hspec : StabSpecAt.{u}) (huniq : StabUniqueAt.{u}) (hmass : StabMassAt.{u})
    (hN : Admissible N) (j : V) :
    visAt N (fun _ => 1) j =
      stabAt N (two {j}) Finset.univ (fun ζ => if actives (ζ j) = 1 then 1 else 0) := by
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  refine huniq V N hN _ (two_pos _) _ _ _ (fun η i _ ha => ?_) fun ζ hζ => ?_
  · rcases eq_or_ne i j with rfl | hij
    · rw [two_self] at ha
      have h1 : ArwMonotonicity.topple N i (visAt N (fun _ => 1) i) η =
          ArwMonotonicity.topple N i (fun _ => 1) η :=
        topple_move_congr i fun m => visAt_of_active hmass hN (active_of_two ha m)
      rw [h1, topple_const, visAt_of_active hmass hN (lt_of_lt_of_le Nat.zero_lt_two ha)]
    · rw [two_ne hij] at ha
      exact (hspec V N hN _ hθ _ _).1 η i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) ha
  · have hj : actives (ζ j) < 2 := by simpa [two_self] using hζ j (Finset.mem_univ j)
    have hst : StableAt (fun _ => 1) (Finset.univ.erase j) ζ := fun i hi => by
      simpa [two_ne (Finset.ne_of_mem_erase hi)] using hζ i (Finset.mem_univ i)
    unfold visAt
    rw [(hspec V N hN _ hθ _ _).2 ζ hst]
    exact if_congr (by omega) rfl rfl

lemma stableAt_one_of_held {j : V} {ζ : Conf V} (hζ : StableAt (two {j}) Finset.univ ζ)
    (h0 : actives (ζ j) = 0) : StableAt (fun _ => 1) Finset.univ ζ := fun i _ => by
  rcases eq_or_ne i j with rfl | hi
  · change actives (ζ i) < 1; omega
  · simpa [two_ne hi] using hζ i (Finset.mem_univ i)

variable {P : V → V → ℝ} {p lam : ℝ}

/-- The first instruction at the held particle: it sleeps, or it jumps and is kept, or it goes to
the sink, which leaves `j` empty. -/
lemma asleep_held (hspec : StabSpecAt.{u}) (_h1 : ∀ x, ∑ y, P x y = 1)
    (hN : Admissible (chain P p lam)) {j : V} {ζ : Conf V}
    (hζ : StableAt (two {j}) Finset.univ ζ) (h : actives (ζ j) = 1) :
    asleep (chain P p lam) j ζ = lam / (1 + lam) + (1 - lam / (1 + lam)) * p *
      landing P (asleep (chain P p lam) j) [(j, 1)]
        (ofPattern (Function.update (bitsHeld ∅ ζ) j false)) := by
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  have hsp := hspec V _ hN _ hθ Finset.univ (fun ξ => if (ξ j).isNone then (1 : ℝ) else 0)
  have hj : ζ j = some 1 := by
    cases hz : ζ j with
    | none => rw [hz] at h; simp [actives] at h
    | some k => rw [hz] at h; exact congrArg some h
  have hoth : ∀ i, i ≠ j → actives (ζ i) = 0 := fun i hi => by
    have := hζ i (Finset.mem_univ i)
    rw [two_ne hi] at this; omega
  have hatt : attempt ζ j = Function.update ζ j none := by unfold attempt; rw [hj]; rfl
  have hleave : leave ζ j = Function.update ζ j (some 0) := by unfold leave; rw [h]
  have hpat : leave ζ j = ofPattern (Function.update (bitsHeld ∅ ζ) j false) := by
    rw [hleave]
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp [ofPattern]
    · rw [Function.update_of_ne hi]
      simp only [ofPattern, Function.update_of_ne hi, bitsHeld, Finset.notMem_empty,
        decide_false, Bool.false_and, Bool.or_false]
      have h0 := hoth i hi
      cases hz : ζ i with
      | none => rfl
      | some k =>
        rw [hz] at h0
        have hk : k = 0 := h0
        simp [hk]
  have hA : asleep (chain P p lam) j (attempt ζ j) = 1 := by
    have hst : StableAt (fun _ => 1) Finset.univ (attempt ζ j) := fun i _ => by
      rw [hatt]
      rcases eq_or_ne i j with rfl | hi
      · simp [actives]
      · rw [Function.update_of_ne hi, hoth i hi]; exact Nat.zero_lt_one
    unfold asleep
    rw [hsp.2 _ hst, hatt, Function.update_self]
    rfl
  have hL : asleep (chain P p lam) j (leave ζ j) = 0 := by
    have hst : StableAt (fun _ => 1) Finset.univ (leave ζ j) := fun i _ => by
      rw [hleave]
      rcases eq_or_ne i j with rfl | hi
      · simp [actives]
      · rw [Function.update_of_ne hi, hoth i hi]; exact Nat.zero_lt_one
    unfold asleep
    rw [hsp.2 _ hst, hleave, Function.update_self]
    rfl
  have hharm : ArwMonotonicity.topple (chain P p lam) j (asleep (chain P p lam) j) ζ =
      asleep (chain P p lam) j ζ := hsp.1 ζ j (Finset.mem_univ j) h.ge
  rw [← hharm, ← hpat]
  unfold ArwMonotonicity.topple
  rw [hA, hL, mul_zero, add_zero]
  have hsum : ∑ y, (chain P p lam).P j y * asleep (chain P p lam) j (jump ζ j y) =
      p * landing P (asleep (chain P p lam) j) [(j, 1)] (leave ζ j) := by
    simp only [landing, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    change p * P j y * _ = p * (P j y * asleep (chain P p lam) j (addParticle (leave ζ j) y))
    rw [mul_assoc]
    rfl
  rw [hsum]
  have hs : sleepProb (chain P p lam) j = lam / (1 + lam) := rfl
  rw [hs]
  ring

/-- The term of `OffHit` where the pending jumps land. -/
lemma landing_off (vis : Conf V → ℝ) (j : V) (hvis : ∀ η : Conf V, 0 < actives (η j) → vis η = 1) :
    ∀ (q : List (V × ℕ)) (η : Conf V), (η j = none ∨ 0 < actives (η j)) →
    landing P (fun ζ => if (ζ j).isNone then 1 - vis ζ else 0) q η =
      landing P (fun ζ => 1 - vis ζ) q η
  | [], η, h => by
    rcases h with h | h
    · simp [landing, h]
    · have : ¬ (η j).isNone := fun hz => by
        rw [Option.isNone_iff_eq_none.1 hz] at h; simp [actives] at h
      simp [landing, this, hvis η h]
  | e :: q, η, h => by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [landing_off vis j hvis q]
    rcases eq_or_ne y j with rfl | hy
    · right
      unfold addParticle
      rw [Function.update_self]
      exact actives_arrive_pos _
    · unfold addParticle
      rwa [Function.update_of_ne hy.symm]

lemma landing_off_some (vis : Conf V → ℝ) (j : V) :
    ∀ (q : List (V × ℕ)) (η : Conf V), (η j).isSome →
    landing P (fun ζ => if (ζ j).isNone then 1 - vis ζ else 0) q η = 0
  | [], η, h => by
    have : ¬ (η j).isNone := by
      cases hz : η j with
      | none => rw [hz] at h; exact absurd h (by simp)
      | some k => simp
    simp [landing, this]
  | e :: q, η, h => by
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [landing_off_some vis j q, mul_zero]
    unfold addParticle
    rcases eq_or_ne y j with rfl | hy
    · rw [Function.update_self]
      cases η y <;> rfl
    · rwa [Function.update_of_ne hy.symm]

lemma landing_asleep (hmass : StabMassAt.{u}) (hoff : OffHit.{u}) (h0 : ∀ x y, 0 ≤ P x y)
    (h1 : ∀ x, ∑ y, P x y = 1) (hp : 0 < p) (hp1 : p < 1) (hlam : 0 < lam)
    (hN : Admissible (chain P p lam)) (j : V) (a : V → Bool) (q : List (V × ℕ)) :
    landing P (asleep (chain P p lam) j) q (ofPattern a) =
      landing P (heldAsleep (chain P p lam) j) q (ofPattern a) +
        (if a j then 1 - gAt (chain P p lam) (fun _ => 1) P j a q else 0) := by
  set vis := visAt (chain P p lam) (fun _ => 1) j with hvis
  have he : asleep (chain P p lam) j = fun η => 1 * heldAsleep (chain P p lam) j η +
      1 * (if (η j).isNone then 1 - vis η else 0) := by
    funext η
    rw [one_mul, one_mul]
    exact hoff V P p lam j h0 h1 hp hp1 hlam hN η
  rw [he, landing_lin, one_mul, one_mul]
  congr 1
  cases ha : a j
  · rw [landing_off_some vis j q _ (by simp [ofPattern, ha])]
    rfl
  · rw [landing_off vis j (fun η h => visAt_of_active hmass hN h) q _
      (Or.inl (by simp [ofPattern, ha]))]
    have e : (fun ζ => 1 - vis ζ) = fun ζ => (1 : ℝ) * (fun _ => (1 : ℝ)) ζ + (-1) * vis ζ := by
      funext ζ; ring
    rw [e, landing_lin, landing_const h1]
    simp only [ite_true, gAt, ← hvis]
    ring

/-! ## The end statements on a finite network -/

lemma gAt_nonneg (hmono : StabMonoAt.{u}) (huniq : StabUniqueAt.{u}) (hspec : StabSpecAt.{u})
    (h0 : ∀ x y, 0 ≤ P x y) (hN : Admissible (chain P p lam)) (j : V) (a : V → Bool)
    (q : List (V × ℕ)) : 0 ≤ gAt (chain P p lam) (fun _ => 1) P j a q := by
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  have hv : ∀ η, 0 ≤ visAt (chain P p lam) (fun _ => 1) j η := fun η => by
    have := hmono V _ hN _ hθ (Finset.univ.erase j) (fun _ => 0)
      (fun ζ => if 0 < actives (ζ j) then (1 : ℝ) else 0) (fun ζ => by split <;> norm_num) η
    rwa [stabAt_zero hspec huniq hN hθ] at this
  have h := landing_mono h0 (H := fun _ => 0) hv q (ofPattern a)
  have hz : ∀ (q : List (V × ℕ)) (η : Conf V), landing P (fun _ => (0 : ℝ)) q η = 0 := by
    intro q
    induction q with
    | nil => intro η; rfl
    | cons e q ih => intro η; simp only [landing, ih, mul_zero, Finset.sum_const_zero]
  rwa [hz] at h

lemma zHeld_empty (P : V → V → ℝ) (p lam : ℝ) (D : ℕ) (j x : V) (η : Conf V) :
    zHeld P p lam D j ∅ x η = stabAt (chain P p lam) (two {j}) Finset.univ
      (fun ζ => if actives (ζ j) = 1 then
        (1 - lam / (1 + lam)) * p * val P (lam / (1 + lam)) p D wAll
          (gAt (chain P p lam) (fun _ => 1) P x) (2 ^ D - 1)
          (Function.update (bitsHeld ∅ ζ) j false) [(j, 1)]
        else 0) η := by
  have hw : ∀ s : ℝ, wHeld s (∅ : Finset V) = wAll := fun s => by
    funext y b; simp [wHeld, wAll]
  unfold zHeld
  simp only [hw, two_empty]
  rfl

theorem FirstError_of (hspec : StabSpecAt.{u}) (huniq : StabUniqueAt.{u})
    (hmass : StabMassAt.{u}) (hmono : StabMonoAt.{u}) (hnest : StabNest.{u}) (hlink : Link.{u})
    (hhalf : Half.{u}) (hre : HalfReroute.{u}) (hvm : ValMono.{u}) : FirstError.{u} := by
  intro V _ _ P p lam δ D j h0 h1 hp hp1 hlam hN hδ η s Z E
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  have h2 := two_pos ({j} : Finset V)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hk : 0 ≤ (1 - s) * p := mul_nonneg (sub_nonneg.2 hs1) hp.le
  set N := chain P p lam with hNdef
  set g := gAt N (fun _ => 1) P j with hg
  set h : (V → Bool) → List (V × ℕ) → ℝ := fun a q => landing P (heldAsleep N j) q (ofPattern a)
    with hh
  set n := 2 ^ D - 1 with hn
  set a₀ : Conf V → V → Bool := fun ζ => Function.update (bitsHeld ∅ ζ) j false with ha₀
  set I : Conf V → ℝ := fun ζ => if actives (ζ j) = 1 then
    (1 - s) * p * val P s p D wAll g n (a₀ ζ) [(j, 1)] else 0 with hI
  set F : Conf V → ℝ := fun ζ => if actives (ζ j) = 1 then
    (1 - s) * p * val P s p D wAll (fun a q => h a q - end1 j g a q) n (a₀ ζ) [(j, 1)]
    else 0 with hF
  have hZ : Z = stabAt N (two {j}) Finset.univ I η := zHeld_empty P p lam D j j η
  have hg0 : ∀ a q, 0 ≤ g a q := fun a q => gAt_nonneg hmono huniq hspec h0 hN j a q
  have hw : ∀ (y : V) (b : Bool), (0 : ℝ) ≤ wAll y b ∧ wAll y b ≤ wAll y b :=
    fun _ _ => ⟨zero_le_one, le_rfl⟩
  have hval := hvm V P s p D h0 hs0 hs1 hp.le hp1.le wAll wAll
  have hE : E = stabAt N (two {j}) Finset.univ F η := by
    have hA : asleep N j = stabAt N (two {j}) Finset.univ (asleep N j) :=
      hnest V N hN _ _ _ _ Finset.Subset.rfl hθ h2 _
    set H : Conf V → ℝ := fun ζ => if actives (ζ j) = 1 then
      s + (1 - s) * p * val P s p D wAll (fun a _ => if a j then 1 else 0) n (a₀ ζ) [(j, 1)]
      else if (ζ j).isNone then 1 else 0 with hHdef
    have hhat : hatAsleep P p lam D j η = stabAt N (two {j}) Finset.univ H η := rfl
    have hdiff : E = stabAt N (two {j}) Finset.univ
        (fun ζ => 1 * asleep N j ζ + (-1) * H ζ) η := by
      rw [stabAt_lin hspec huniq hN h2, ← hA, ← hhat]
      change asleep N j η - hatAsleep P p lam D j η = _
      ring
    rw [hdiff]
    refine congrFun (stabAt_congr_stable hspec huniq hN h2 fun ζ hζ => ?_) η
    have hj : actives (ζ j) < 2 := by simpa [two_self] using hζ j (Finset.mem_univ j)
    by_cases ha1 : actives (ζ j) = 1
    · have hrel : landing P (asleep N j) [(j, 1)] (ofPattern (a₀ ζ)) =
          val P s p D wAll (fun a q => landing P (asleep N j) q (ofPattern a)) n (a₀ ζ)
            [(j, 1)] :=
        release_eq hlink h0 h1 hp hp1 hlam hN (hspec V N hN _ hθ _ _).1 D n (a₀ ζ) [(j, 1)]
      have hfun : (fun a q => landing P (asleep N j) q (ofPattern a)) =
          fun a q => 1 * (h a q - end1 j g a q) + 1 * (if a j then (1 : ℝ) else 0) := by
        funext a q
        rw [landing_asleep hmass (OffHit_of hspec huniq hmass hnest) h0 h1 hp hp1 hlam hN j a q]
        simp only [hh, hg, hNdef, end1]
        split <;> ring
      have hal : asleep N j ζ = s + (1 - s) * p *
          landing P (asleep N j) [(j, 1)] (ofPattern (a₀ ζ)) :=
        asleep_held hspec h1 hN hζ ha1
      simp only [hHdef, hF, ha1, ite_true]
      rw [hal, hrel, hfun, val_lin]
      ring
    · have ha0 : actives (ζ j) = 0 := by omega
      have : asleep N j ζ = if (ζ j).isNone then 1 else 0 :=
        (hspec V N hN _ hθ _ _).2 ζ (stableAt_one_of_held hζ ha0)
      simp only [hHdef, hF, ha1, ite_false, this]
      ring
  have hI0 : ∀ ζ, 0 ≤ I ζ := fun ζ => by
    simp only [hI]
    split
    · exact mul_nonneg hk (hval g g hw (fun a q => ⟨hg0 a q, le_rfl⟩) n (a₀ ζ) _).1
    · exact le_rfl
  have hlow : ∀ ζ, (s - ((n : ℕ) : ℝ) * cOne s p D * δ) * I ζ ≤ F ζ := fun ζ => by
    simp only [hI, hF]
    split
    · have := hre V P p lam δ D j h0 h1 hp hp1 hlam hN hδ (a₀ ζ) (Function.update_self ..)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left this hk
    · rw [mul_zero]
  have hup : ∀ ζ, F ζ ≤ I ζ := fun ζ => by
    simp only [hI, hF]
    split
    · refine mul_le_mul_of_nonneg_left ?_ hk
      have hb : ∀ a q, 0 ≤ h a q ∧ h a q ≤ g a q := fun a q => by
        have := hhalf V P p lam j h0 h1 hp hp1 hlam hN a q
        exact ⟨le_trans (mul_nonneg hs0 (hg0 a q)) this.1, this.2⟩
      have he : (fun a q => h a q - end1 j g a q) =
          fun a q => 1 * h a q + (-1) * end1 j g a q := by funext a q; ring
      rw [he, val_lin]
      have h3 := (hval h g hw hb n (a₀ ζ) [(j, 1)]).2
      have h4 := (hval (end1 j g) g hw (fun a q => by
        unfold end1; split
        · exact ⟨hg0 a q, le_rfl⟩
        · exact ⟨le_rfl, hg0 a q⟩) n (a₀ ζ) [(j, 1)]).1
      linarith
    · exact le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ, ← stabAt_zero hspec huniq hN h2 (W := Finset.univ) η]
    exact hmono V N hN _ h2 _ _ _ hI0 η
  · rw [hZ, hE, ← stabAt_smul hspec huniq hN h2]
    exact hmono V N hN _ h2 _ _ _ hlow η
  · rw [hZ, hE]
    exact hmono V N hN _ h2 _ _ _ hup η

theorem LateNearby_of (hspec : StabSpecAt.{u}) (huniq : StabUniqueAt.{u})
    (hmono : StabMonoAt.{u}) (hnear : Nearby.{u}) (hvm : ValMono.{u}) : LateNearby.{u} := by
  intro V _ _ P p lam D j h0 h1 hsym hp hp1 hlam hN η
  have h2 := two_pos ({j} : Finset V)
  set s := lam / (1 + lam) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hk : 0 ≤ (1 - s) * p := mul_nonneg (sub_nonneg.2 hs1) hp.le
  set N := chain P p lam with hNdef
  set g : V → (V → Bool) → List (V × ℕ) → ℝ := fun x => gAt N (fun _ => 1) P x with hg
  set a₀ : Conf V → V → Bool := fun ζ => Function.update (bitsHeld ∅ ζ) j false with ha₀
  set I : V → Conf V → ℝ := fun x ζ => if actives (ζ j) = 1 then
    (1 - s) * p * val P s p D wAll (g x) (2 ^ D - 1) (a₀ ζ) [(j, 1)] else 0 with hI
  have hZ : ∀ x, zHeld P p lam D j ∅ x η = stabAt N (two {j}) Finset.univ (I x) η := fun x =>
    zHeld_empty P p lam D j x η
  set C := 1 + 1 / ((1 - s) * p) with hC
  have hpt : ∀ ζ, ∑ x ∈ Finset.univ.erase j, P j x * I x ζ ≤ C * I j ζ := fun ζ => by
    simp only [hI]
    split
    swap
    · simp
    have hg0 : ∀ x a q, 0 ≤ g x a q := fun x a q => gAt_nonneg hmono huniq hspec h0 hN x a q
    have hsum : ∀ a q, ∑ x ∈ Finset.univ.erase j, P j x * g x a q ≤ C * g j a q := fun a q => by
      simp only [hg, gAt]
      rw [← landing_sum]
      have := landing_mono (P := P) h0
        (H := fun ζ => ∑ x ∈ Finset.univ.erase j, P j x * visAt N (fun _ => 1) x ζ)
        (H' := fun ζ => C * visAt N (fun _ => 1) j ζ + 0 * 0)
        (fun ζ => by
          rw [zero_mul, add_zero]
          exact hnear V P p lam j h0 h1 hsym hp hp1 hlam hN ζ) q (ofPattern a)
      rw [landing_lin C 0 _ (fun _ => 0), zero_mul, add_zero] at this
      exact this
    have hmon := (hvm V P s p D h0 hs0 hs1 hp.le hp1.le wAll wAll
      (fun a q => ∑ x ∈ Finset.univ.erase j, P j x * g x a q)
      (fun a q => C * g j a q + 0 * 0) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
      (fun a q => ⟨Finset.sum_nonneg fun x _ => mul_nonneg (h0 _ _) (hg0 x a q),
        by rw [zero_mul, add_zero]; exact hsum a q⟩) (2 ^ D - 1) (a₀ ζ) [(j, 1)]).2
    rw [val_sum, val_lin (P := P) s p D wAll C 0 (g j) (fun _ _ => 0), zero_mul,
      add_zero] at hmon
    have := mul_le_mul_of_nonneg_left hmon hk
    rw [Finset.mul_sum] at this
    calc _ = ∑ x ∈ Finset.univ.erase j, (1 - s) * p *
          (P j x * val P s p D wAll (g x) (2 ^ D - 1) (a₀ ζ) [(j, 1)]) :=
          Finset.sum_congr rfl fun x _ => by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h := hmono V N hN _ h2 Finset.univ _ _ hpt η
  rw [stabAt_sum hspec huniq hN h2, stabAt_smul hspec huniq hN h2] at h
  simp only [stabAt_smul hspec huniq hN h2] at h
  simp only [hZ]
  exact h

lemma pow_rows (M : Matrix V V ℝ) (c : ℝ) (h0 : ∀ x y, 0 ≤ M x y) (h1 : ∀ x, ∑ y, M x y = c)
    (n : ℕ) : (∀ x y, 0 ≤ (M ^ n) x y) ∧ ∀ x, ∑ y, (M ^ n) x y = c ^ n := by
  induction n with
  | zero =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pow_zero, Matrix.one_apply]; split <;> norm_num
    · simp [Matrix.one_apply]
  | succ n ih =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih.1 _ _) (h0 _ _)
    · simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, h1, ← Finset.sum_mul, ih.2]

theorem LateSmall_of (hspec : StabSpecAt.{u}) (huniq : StabUniqueAt.{u}) (hmass : StabMassAt.{u})
    (hmono : StabMonoAt.{u}) (hlate : LateLe.{u}) : LateSmall.{u} := by
  intro V _ _ P p lam β D m j h0 h1 hp hp8 hlam hN hmD hβ η
  have h2 := two_pos ({j} : Finset V)
  have hp1 : p < 1 := lt_of_le_of_lt hp8 (by norm_num)
  set s := lam / (1 + lam) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  set M := Matrix.of P with hM
  have hrow := pow_rows M 1 h0 h1
  have hβ0 : 0 ≤ β := le_trans ((hrow m).1 j j) (hβ j)
  have hpow : ∀ k, m ≤ k → (M ^ k) j j ≤ β := fun k hk => by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_add, Matrix.mul_apply]
    calc ∑ y, (M ^ l) j y * (M ^ m) y j ≤ ∑ y, (M ^ l) j y * β :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hβ y) ((hrow l).1 _ _)
      _ = β := by rw [← Finset.sum_mul, (hrow l).2, one_pow, one_mul]
  have h2p : 0 ≤ 2 * p := by linarith
  have h2p1 : 2 * p < 1 := by linarith
  set G : ℕ → ℝ := fun k => if D + 1 ≤ k then (2 * p) ^ (k - 1) * β else 0 with hG
  have hgeo : Summable fun k : ℕ => (2 * p) ^ (k - 1) :=
    (summable_nat_add_iff 1).1 (by simpa using summable_geometric_of_lt_one h2p h2p1)
  have hG0 : ∀ k, 0 ≤ G k := fun k => by
    simp only [hG]; split
    · exact mul_nonneg (pow_nonneg h2p _) hβ0
    · exact le_rfl
  have hGs : Summable G := by
    refine Summable.of_nonneg_of_le hG0 (fun k => ?_) (hgeo.mul_right β)
    simp only [hG]; split
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg h2p _) hβ0
  have hGsum : ∑' k, G k = (2 * p) ^ D * (1 - 2 * p)⁻¹ * β := by
    have hz : ∑ k ∈ Finset.range (D + 1), G k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_range] at hk
        simp only [hG, show ¬ D + 1 ≤ k by omega, ite_false]
    have ht : (fun i => G (i + (D + 1))) = fun i => (2 * p) ^ i * ((2 * p) ^ D * β) := by
      funext i
      simp only [hG, show D + 1 ≤ i + (D + 1) by omega, ite_true,
        show i + (D + 1) - 1 = i + D by omega, pow_add, mul_assoc]
    rw [← hGs.sum_add_tsum_nat_add (D + 1), hz, zero_add, ht, tsum_mul_right,
      tsum_geometric_of_lt_one h2p h2p1]
    ring
  have htail : ∀ a : V → Bool, val P s p D wAll (gAt (chain P p lam) (fun _ => 1) P j)
      (2 ^ D - 1) a [(j, 1)] ≤ (2 * p) ^ D * (1 - 2 * p)⁻¹ * β := fun a => by
    have hf : fuel D [(j, 1)] ≤ 2 ^ D - 1 := by simp [fuel]
    have h := hlate V P p lam D j h0 h1 hp hp8 hlam hN (2 ^ D - 1) a [(j, 1)] hf (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      show max 1 (D + 2 - 1) = D + 1 by omega] at h
    refine h.trans (hGsum ▸ ?_)
    have hle : ∀ k, (if D + 1 ≤ k then (2 * p) ^ (k - 1) * (M ^ k) j j else 0) ≤ G k := fun k => by
      simp only [hG]; split
      · exact mul_le_mul_of_nonneg_left (hpow k (by omega)) (pow_nonneg h2p _)
      · exact le_rfl
    refine Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun k => ?_) hle hGs) hGs
    split
    · exact mul_nonneg (pow_nonneg h2p _) ((hrow k).1 _ _)
    · exact le_rfl
  rw [zHeld_empty, visAt_eq_held hspec huniq hmass hN, ← stabAt_smul hspec huniq hN h2]
  refine hmono V _ hN _ h2 _ _ _ (fun ζ => ?_) η
  split
  swap
  · rw [mul_zero]
  rw [mul_one]
  have hk : 0 ≤ (1 - s) * p := mul_nonneg (sub_nonneg.2 hs1) hp.le
  refine (mul_le_mul_of_nonneg_left (htail _) hk).trans ?_
  have h3 : (2 * p) ^ D ≤ 1 := pow_le_one₀ h2p h2p1.le
  have h4 : (1 - 2 * p)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h5 : (1 - s) * p ≤ 1 / 8 := le_trans (mul_le_of_le_one_left hp.le (by linarith)) hp8
  have h6 : (2 * p) ^ D * (1 - 2 * p)⁻¹ ≤ 2 := by
    have := mul_le_mul h3 h4 (inv_nonneg.2 (by linarith)) zero_le_one
    linarith
  calc (1 - s) * p * ((2 * p) ^ D * (1 - 2 * p)⁻¹ * β) ≤ 1 / 8 * (2 * β) :=
        mul_le_mul h5 (mul_le_mul_of_nonneg_right h6 hβ0)
          (mul_nonneg (mul_nonneg (pow_nonneg h2p _) (inv_nonneg.2 (by linarith))) hβ0)
          (by norm_num)
    _ ≤ β := by linarith

end ArwLongrange.StepOne
