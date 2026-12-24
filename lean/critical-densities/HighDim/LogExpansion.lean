/-
The logarithm of the probability that there is no small violation: the elementary events are taken
one after the other, each conditional probability is expanded, and the logarithm of each factor is
expanded to a fixed order.
-/
import HighDim.Pieces
import HighDim.Shared

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

section

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

private lemma card_add_one_le (F : Finset (Spec V ℓ)) : F.card + 1 ≤ 2 ^ (slots F).card := by
  have h : F.card ≤ ((slots F).powerset.erase ∅).card := by
    refine Finset.card_le_card_of_injOn (fun S => S.1) (fun S hS => ?_) Subtype.val_injective.injOn
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset]
    exact ⟨S.2.nonempty.ne_empty, Finset.subset_biUnion_of_mem (fun S : Spec V ℓ => S.1) hS⟩
  rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset] at h
  have : 1 ≤ 2 ^ (slots F).card := Nat.one_le_two_pow
  omega

private lemma tevents_lt (τ : List (Finset (Spec V ℓ))) : tevents τ < 2 ^ tslots τ := by
  induction τ with
  | nil => simp [tevents, tslots]
  | cons F τ ih =>
    have h := Nat.mul_le_mul (card_add_one_le F) (Nat.succ_le_of_lt ih)
    simp only [tevents, tslots, List.map_cons, List.sum_cons, pow_add] at h ⊢
    rw [Nat.succ_eq_add_one, add_one_mul, mul_add_one] at h
    omega

private lemma fits_mono {E : Exp V ℓ} {M M' : ℕ} {C C' : ℝ} {m : ℕ} {F : Finset (Spec V ℓ)}
    (h : E.Fits M C m F) (hM : M ≤ M') (hC : C ≤ C') : E.Fits M' C' m F := by
  refine ⟨fun τ hτ => ?_, fun τ => ?_, h.2.2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.1 τ hτ
    exact ⟨h1.trans hM, fun G hG => (h2 G hG).trans hM, h3, h4⟩
  · obtain ⟨h1, h2, h3⟩ := h.2.1 τ
    exact ⟨h1.trans hC, h2, h3.trans hC⟩

private lemma small_mono {β : ℝ → Measure (ℤ → Bool)} {x : Matrix V V ℝ} {t : ℝ} {M M' : ℕ}
    (h : Small β ℓ M' x t) (hM : M ≤ M') : Small β ℓ M x t := by
  refine ⟨fun G F hF => h.1 G F (hF.trans hM), fun v => (h.2 v).trans ?_⟩
  apply one_div_le_one_div_of_le
  · positivity
  · gcongr

private lemma fverts_singleton (A : Spec V ℓ) : fverts {A} = sverts A.1 := by
  simp [fverts, slots]

private lemma tunion_replicate (F : Finset (Spec V ℓ)) (n : ℕ) :
    tunion (List.replicate (n + 1) F) = F := by
  induction n with
  | zero => simp [tunion]
  | succ n ih =>
    change F ∪ tunion (List.replicate (n + 1) F) = F
    rw [ih, Finset.union_self]

private lemma card_tunion_le (M : ℕ) (τ : List (Finset (Spec V ℓ))) (h : ∀ F ∈ τ, F.card ≤ M) :
    (tunion τ).card ≤ τ.length * M := by
  induction τ with
  | nil => simp [tunion]
  | cons F τ ih =>
    have h1 := h F List.mem_cons_self
    have h2 := ih fun G hG => h G (List.mem_cons_of_mem _ hG)
    change (F ∪ tunion τ).card ≤ (τ.length + 1) * M
    refine (Finset.card_union_le _ _).trans ?_
    rw [add_one_mul]
    omega

/-- The chain rule along an enumeration of the elementary events. -/
private lemma log_chain (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (x : Matrix V V ℝ) (t : ℝ) {N : ℕ} (e : Spec V ℓ ≃ Fin N)
    (hpos : ∀ G : Finset (Spec V ℓ), 0 < (mu β x t (avoid G)).toReal)
    (hq : ∀ A : Spec V ℓ,
      condP β x t (Finset.univ.filter fun B => e B < e A) {A} ≤ 1 / 2) :
    Real.log (mu β x t (avoid (Finset.univ : Finset (Spec V ℓ)))).toReal
      = ∑ A : Spec V ℓ, Real.log (1 - condP β x t (Finset.univ.filter fun B => e B < e A) {A}) := by
  have := isProbability_mu β x t
  have key : ∀ n ≤ N,
      Real.log (mu β x t (avoid (Finset.univ.filter fun B : Spec V ℓ => (e B).val < n))).toReal
        = ∑ A ∈ Finset.univ.filter (fun B : Spec V ℓ => (e B).val < n),
          Real.log (1 - condP β x t (Finset.univ.filter fun B => e B < e A) {A}) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [avoid]
    | succ n ih =>
      intro hn
      set A : Spec V ℓ := e.symm ⟨n, hn⟩ with hA
      set s := Finset.univ.filter (fun B : Spec V ℓ => (e B).val < n) with hs
      have heA : e A = ⟨n, hn⟩ := e.apply_symm_apply _
      have hins : Finset.univ.filter (fun B : Spec V ℓ => (e B).val < n + 1) = insert A s := by
        ext B
        simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Nat.lt_succ_iff_lt_or_eq]
        rw [or_comm, hA, e.eq_symm_apply, Fin.ext_iff]
      have hAs : A ∉ s := by simp [hs, heA]
      have hbef : (Finset.univ.filter fun B => e B < e A) = s := by
        ext B
        simp [hs, heA, Fin.lt_def]
      have hav : avoid (insert A s) = avoid s \ Elem A := by
        unfold avoid
        rw [Finset.set_biInter_insert, Set.inter_comm, Set.sdiff_eq]
      have hin : inter ({A} : Finset (Spec V ℓ)) = Elem A := by simp [inter]
      have hstep : (mu β x t (avoid (insert A s))).toReal
          = (mu β x t (avoid s)).toReal * (1 - condP β x t s {A}) := by
        have h := measureReal_inter_add_sdiff (μ := mu β x t) (s := avoid s) (measurableSet_Elem A)
        rw [← hav, Set.inter_comm] at h
        simp only [measureReal_def] at h
        have hne := (hpos s).ne'
        unfold condP
        rw [hin, mul_sub, mul_one, mul_div_cancel₀ _ hne]
        linarith
      have h1 : (0 : ℝ) < 1 - condP β x t s {A} := by
        have := hq A
        rw [hbef] at this
        linarith
      rw [hins, hstep, Real.log_mul (hpos s).ne' h1.ne', Finset.sum_insert hAs, hbef,
        ih (Nat.le_of_succ_le hn), add_comm]
  have huniv : Finset.univ.filter (fun B : Spec V ℓ => (e B).val < N) = Finset.univ :=
    Finset.filter_true_of_mem fun B _ => (e B).isLt
  have h := key N le_rfl
  rwa [huniv] at h

end

/-- Expansions of the powers of a conditional probability of one elementary event. -/
private lemma powers (hA : ExpAlgebra) (ℓ M0 : ℕ) (C0 : ℝ) (hℓ : 1 ≤ ℓ)
    (h0 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G F : Finset (Spec V ℓ)),
      F.Nonempty → F.card ≤ ℓ → ∃ E : Exp V ℓ, E.Fits M0 C0 (2 ^ ℓ) F ∧
        ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)] (x : Matrix V V ℝ)
          (t : ℝ), Sub x → Small β ℓ M0 x t → E.Approx β x t (condP β x t G F)) (n : ℕ) :
    ∃ M : ℕ, ∃ C : ℝ, M0 ≤ M ∧ C0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Finset (Spec V ℓ)) (A : Spec V ℓ), ∀ k < n,
        ∃ E : Exp V ℓ, E.Fits M C (2 ^ ℓ) {A} ∧
          ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)] (x : Matrix V V ℝ)
            (t : ℝ), Sub x → Small β ℓ M x t → E.Approx β x t (condP β x t G {A} ^ (k + 1)) := by
  induction n with
  | zero =>
    exact ⟨M0, C0, le_rfl, le_rfl, fun V _ _ G A k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨M, C, hM, hC, h⟩ := ih
    obtain ⟨M', C', hp⟩ := hA.1 M C
    refine ⟨max M M', max C C', hM.trans (le_max_left _ _), hC.trans (le_max_left _ _), ?_⟩
    intro V _ _ G A k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · obtain ⟨E, hf, ha⟩ := h V G A k hk
      exact ⟨E, fits_mono hf (le_max_left _ _) (le_max_left _ _),
        fun β _ x t hx hs => ha β x t hx (small_mono hs (le_max_left _ _))⟩
    · obtain ⟨E1, hf1, ha1⟩ := h0 V G {A} (Finset.singleton_nonempty _) (by simpa using hℓ)
      cases k with
      | zero =>
        refine ⟨E1, fits_mono hf1 (hM.trans (le_max_left _ _)) (hC.trans (le_max_left _ _)),
          fun β _ x t hx hs => ?_⟩
        rw [zero_add, pow_one]
        exact ha1 β x t hx (small_mono hs (hM.trans (le_max_left _ _)))
      | succ j =>
        obtain ⟨Ej, hfj, haj⟩ := h V G A j (Nat.lt_succ_self j)
        have h1 := fits_mono hf1 hM hC
        have hang : E1.Hangs M C (2 ^ ℓ) (fverts {A}) := by
          refine ⟨fun τ hτ => ?_, h1.2⟩
          obtain ⟨a, b, c, d⟩ := h1.1 τ hτ
          refine ⟨a, b, {A}, c, fun S hS => ?_, d⟩
          rw [Finset.mem_singleton] at hS
          rw [hS, fverts_singleton, disjoint_self]
          exact (sverts_nonempty A).ne_empty
        obtain ⟨E, hE, -, hap⟩ := hp V ℓ Ej E1 {A} (2 ^ ℓ) (2 ^ ℓ) hfj hang
        rw [Finset.card_singleton, min_eq_left (Nat.le_add_left _ _)] at hE
        refine ⟨E, fits_mono hE (le_max_right _ _) (le_max_right _ _), fun β _ x t hx hs => ?_⟩
        rw [pow_succ]
        exact hap β x t _ _ (haj β x t hx (small_mono hs (le_max_left _ _)))
          (ha1 β x t hx (small_mono hs (hM.trans (le_max_left _ _))))

theorem LogExpansion_holds : LogExpansion := by
  intro hVi hFa hOne hBon hAlg hStep hCond ℓ hℓ
  obtain ⟨M0, C0, h0⟩ := hCond hFa hOne hBon hAlg hStep ℓ hℓ
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ ℓ := ⟨_, rfl⟩
  obtain ⟨M1, C1, -, -, hpow⟩ := powers hAlg ℓ M0 C0 hℓ h0 K
  obtain ⟨M, hM⟩ : ∃ M, M = max M1 (K + 1) := ⟨_, rfl⟩
  have hM1 : M1 ≤ M := hM ▸ le_max_left _ _
  have hMK : K + 1 ≤ M := hM ▸ le_max_right _ _
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = max C1 (2 ^ (K + 2)) := ⟨_, rfl⟩
  have hC21 : C1 ≤ C2 := hC2 ▸ le_max_left _ _
  have hC2K : (2 : ℝ) ^ (K + 2) ≤ C2 := hC2 ▸ le_max_right _ _
  have hC20 : 0 ≤ C2 := le_trans (by positivity) hC2K
  refine ⟨M, ((M * M * (K + 1) : ℕ) : ℝ) * C2, fun V _ _ => ?_⟩
  obtain ⟨e⟩ : Nonempty (Spec V ℓ ≃ Fin (Fintype.card (Spec V ℓ))) := ⟨Fintype.equivFin _⟩
  obtain ⟨G, hG⟩ : ∃ G : Spec V ℓ → Finset (Spec V ℓ),
      ∀ A, G A = Finset.univ.filter fun B => e B < e A := ⟨_, fun _ => rfl⟩
  choose E hEf hEa using fun (A : Spec V ℓ) (k : Fin K) => hpow V (G A) A k.val k.isLt
  -- one summand for each event and each order, and one for the remainder of the logarithm
  obtain ⟨S, hSn, hSs⟩ : ∃ S : Spec V ℓ × Option (Fin K) → Exp V ℓ,
      (∀ A, S (A, none) = ⟨∅, {List.replicate (K + 1) {A}}, fun _ => 0, fun _ => 2 ^ (K + 2)⟩) ∧
      ∀ A k, S (A, some k) = ⟨(E A k).T, (E A k).R,
        fun τ => -((E A k).c τ / ((k.val : ℝ) + 1)), fun τ => (E A k).r τ / ((k.val : ℝ) + 1)⟩ :=
    ⟨fun i => i.2.elim
      ⟨∅, {List.replicate (K + 1) {i.1}}, fun _ => 0, fun _ => 2 ^ (K + 2)⟩
      (fun k => ⟨(E i.1 k).T, (E i.1 k).R,
        fun τ => -((E i.1 k).c τ / ((k.val : ℝ) + 1)), fun τ => (E i.1 k).r τ / ((k.val : ℝ) + 1)⟩),
      fun _ => rfl, fun _ _ => rfl⟩
  have hmem : ∀ i τ, τ ∈ (S i).T ∪ (S i).R →
      τ.length ≤ M ∧ (∀ F ∈ τ, F.card ≤ M) ∧ i.1 ∈ tunion τ ∧ TConn τ := by
    rintro ⟨A, _ | k⟩ τ hτ
    · rw [hSn] at hτ
      simp only [Finset.empty_union, Finset.mem_singleton] at hτ
      subst hτ
      refine ⟨by simpa using hMK, fun F hF => ?_, ?_, ?_⟩
      · rw [List.eq_of_mem_replicate hF, Finset.card_singleton]
        omega
      · rw [tunion_replicate]
        exact Finset.mem_singleton_self _
      · unfold TConn
        rw [tunion_replicate, Finset.image_singleton]
        intro T hT hne
        exact absurd (Finset.ssubset_singleton_iff.1 hT) hne.ne_empty
    · rw [hSs] at hτ
      obtain ⟨h1, h2, h3, h4⟩ := (hEf A k).1 τ hτ
      have hA : A ∈ tunion τ := h3 (Finset.mem_singleton_self _)
      refine ⟨h1.trans hM1, fun F hF => (h2 F hF).trans hM1, hA, ?_⟩
      unfold ConnTo at h4
      rw [fverts_singleton,
        Finset.insert_eq_of_mem (Finset.mem_image_of_mem (fun S : Spec V ℓ => sverts S.1) hA)] at h4
      exact h4
  have hcoeffs : ∀ i, (S i).Coeffs C2 K := by
    rintro ⟨A, _ | k⟩
    · rw [hSn]
      refine ⟨fun τ => ⟨?_, ?_, hC2K⟩, fun τ hτ => ?_⟩
      · simpa using hC20
      · positivity
      · rw [Finset.mem_singleton] at hτ
        subst hτ
        simp [tevents, List.map_replicate, List.sum_replicate]
    · rw [hSs]
      have hk : (1 : ℝ) ≤ (k.val : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      refine ⟨fun τ => ?_, fun τ hτ => hK ▸ (hEf A k).2.2 τ hτ⟩
      obtain ⟨h1, h2, h3⟩ := (hEf A k).2.1 τ
      refine ⟨?_, div_nonneg h2 (by positivity), (div_le_self h2 hk).trans (h3.trans hC21)⟩
      rw [abs_neg, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.val : ℝ) + 1)]
      exact (div_le_self (abs_nonneg _) hk).trans (h1.trans hC21)
  have hcount : ∀ τ,
      (Finset.univ.filter fun i => τ ∈ (S i).T ∪ (S i).R).card ≤ M * M * (K + 1) := by
    intro τ
    rcases (Finset.univ.filter fun i => τ ∈ (S i).T ∪ (S i).R).eq_empty_or_nonempty with h | h
    · rw [h]
      exact Nat.zero_le _
    · obtain ⟨i0, hi0⟩ := h
      obtain ⟨h1, h2, -, -⟩ := hmem i0 τ (Finset.mem_filter.1 hi0).2
      have hsub : (Finset.univ.filter fun i => τ ∈ (S i).T ∪ (S i).R)
          ⊆ tunion τ ×ˢ (Finset.univ : Finset (Option (Fin K))) := fun i hi =>
        Finset.mem_product.2 ⟨(hmem i τ (Finset.mem_filter.1 hi).2).2.2.1, Finset.mem_univ _⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ ((card_tunion_le M τ h2).trans (Nat.mul_le_mul_right _ h1))
  obtain ⟨E', hT, hR, hco, hap⟩ := hAlg.2.2 V ℓ (Spec V ℓ × Option (Fin K)) Finset.univ S C2 K
    (M * M * (K + 1)) hC20 (fun i _ => hcoeffs i) hcount
  refine ⟨E'.T, E'.R, E'.c, E'.r, fun τ hτ => ?_, hco.1, fun τ hτ => ?_, ?_⟩
  · have : ∃ i, τ ∈ (S i).T ∪ (S i).R := by
      rcases Finset.mem_union.1 hτ with h | h
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hT h)
        exact ⟨i, Finset.mem_union_left _ hi⟩
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (hR h)
        exact ⟨i, Finset.mem_union_right _ hi⟩
    obtain ⟨i, hi⟩ := this
    obtain ⟨h1, h2, h3, h4⟩ := hmem i τ hi
    exact ⟨⟨h1, h2, h4⟩, ⟨_, h3⟩⟩
  · have h1 : 2 ^ ℓ < 2 ^ tslots τ := hK ▸ lt_of_le_of_lt (hco.2 τ hτ) (tevents_lt τ)
    exact (Nat.pow_lt_pow_iff_right one_lt_two).1 h1
  · intro β _ x t hx hs
    have hpos : ∀ H : Finset (Spec V ℓ), 0 < (mu β x t (avoid H)).toReal := fun H =>
      (hs.1 H ∅ (by simp)).1
    have hq : ∀ A : Spec V ℓ, 0 ≤ condP β x t (G A) {A} ∧
        condP β x t (G A) {A} ≤ 2 * probI β x t {A} ∧ probI β x t {A} ≤ 1 / 4 := by
      intro A
      refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        (hs.1 (G A) {A} (by rw [Finset.card_singleton]; omega)).2, ?_⟩
      obtain ⟨v, hv⟩ := sverts_nonempty A
      have h1 := Finset.single_le_sum (f := fun B : Spec V ℓ => probI β x t {B})
        (s := Finset.univ.filter fun B : Spec V ℓ => v ∈ sverts B.1)
        (fun B _ => ENNReal.toReal_nonneg) (Finset.mem_filter.2 ⟨Finset.mem_univ A, hv⟩)
      refine h1.trans ((hs.2 v).trans ?_)
      apply one_div_le_one_div_of_le (by norm_num)
      have h2 : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have h3 : (1 : ℝ) ≤ (M : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      nlinarith [one_le_mul_of_one_le_of_one_le h2 h3]
    have hhalf : ∀ A : Spec V ℓ, condP β x t (G A) {A} ≤ 1 / 2 := fun A => by
      linarith [(hq A).2.1, (hq A).2.2]
    have hPhi : Phic β ℓ x t = (mu β x t (avoid (Finset.univ : Finset (Spec V ℓ)))).toReal := by
      unfold Phic
      rw [hVi V x ℓ]
    refine ⟨hPhi ▸ hpos _, ?_⟩
    have hlog : Real.log (Phic β ℓ x t)
        = ∑ A : Spec V ℓ, Real.log (1 - condP β x t (G A) {A}) := by
      rw [hPhi, log_chain β x t e hpos (fun A => hG A ▸ hhalf A)]
      exact Finset.sum_congr rfl fun A _ => by rw [hG A]
    obtain ⟨a, han, has⟩ : ∃ a : Spec V ℓ × Option (Fin K) → ℝ,
        (∀ A, a (A, none) = Real.log (1 - condP β x t (G A) {A})
          + ∑ k : Fin K, condP β x t (G A) {A} ^ (k.val + 1) / ((k.val : ℝ) + 1)) ∧
        ∀ A k, a (A, some k) = -(condP β x t (G A) {A} ^ (k.val + 1) / ((k.val : ℝ) + 1)) :=
      ⟨fun i => i.2.elim
        (Real.log (1 - condP β x t (G i.1) {i.1})
          + ∑ k : Fin K, condP β x t (G i.1) {i.1} ^ (k.val + 1) / ((k.val : ℝ) + 1))
        (fun k => -(condP β x t (G i.1) {i.1} ^ (k.val + 1) / ((k.val : ℝ) + 1))),
        fun _ => rfl, fun _ _ => rfl⟩
    have hsum : ∑ i, a i = Real.log (Phic β ℓ x t) := by
      rw [hlog, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Fintype.sum_option, han]
      simp only [has, Finset.sum_neg_distrib, add_neg_cancel_right]
    have happ : ∀ i ∈ Finset.univ, (S i).Approx β x t (a i) := by
      rintro ⟨A, _ | k⟩ -
      · rw [hSn, han]
        unfold Exp.Approx
        simp only [Finset.sum_empty, sub_zero, Finset.sum_singleton]
        obtain ⟨h0q, h2q, -⟩ := hq A
        have h1q := hhalf A
        generalize hqA : condP β x t (G A) {A} = q at h0q h2q h1q ⊢
        have htv : tval β x t (List.replicate (K + 1) ({A} : Finset (Spec V ℓ)))
            = probI β x t {A} ^ (K + 1) := by
          simp only [tval, List.map_replicate, List.prod_replicate]
        have habs : |q| < 1 := by
          rw [abs_of_nonneg h0q]
          linarith
        have h := Real.abs_log_sub_add_sum_range_le habs K
        rw [abs_of_nonneg h0q] at h
        rw [add_comm, Fin.sum_univ_eq_sum_range (fun k => q ^ (k + 1) / ((k : ℝ) + 1)), htv]
        refine h.trans ?_
        have h3 : q ^ (K + 1) / (1 - q) ≤ 2 * q ^ (K + 1) := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [pow_nonneg h0q (K + 1)]
        refine h3.trans ?_
        have h4 := pow_le_pow_left₀ h0q h2q (K + 1)
        rw [mul_pow] at h4
        have h5 : (2 : ℝ) ^ (K + 2) = 2 * 2 ^ (K + 1) := pow_succ' 2 (K + 1)
        rw [h5, mul_assoc]
        exact mul_le_mul_of_nonneg_left h4 zero_le_two
      · rw [hSs, has]
        unfold Exp.Approx
        have h := hEa A k β x t hx (small_mono hs hM1)
        unfold Exp.Approx at h
        have hk : (0 : ℝ) < (k.val : ℝ) + 1 := by positivity
        have h1 : ∑ τ ∈ (E A k).T, -((E A k).c τ / ((k.val : ℝ) + 1)) * tval β x t τ
            = -((∑ τ ∈ (E A k).T, (E A k).c τ * tval β x t τ) / ((k.val : ℝ) + 1)) := by
          rw [Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun τ _ => by ring
        have h2 : ∑ τ ∈ (E A k).R, (E A k).r τ / ((k.val : ℝ) + 1) * tval β x t τ
            = (∑ τ ∈ (E A k).R, (E A k).r τ * tval β x t τ) / ((k.val : ℝ) + 1) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun τ _ => by ring
        simp only [h1, h2]
        rw [neg_sub_neg, abs_sub_comm, ← sub_div, abs_div, abs_of_pos hk]
        exact div_le_div_of_nonneg_right h hk.le
    have h := hap β x t a happ
    rw [hsum] at h
    exact h

end ArwHighDim
