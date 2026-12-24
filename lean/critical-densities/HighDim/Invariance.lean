/-
The coefficient `kappa` of a set of edges does not change when the sites are embedded into a
larger set. The sites outside the image start with one particle each, receive no particle and
send none to the image, so the mean count of the larger system is the mean count of the smaller
one plus a constant that does not depend on the weight of the edges. Near zero every network
involved is admissible, so the constant is removed by the derivatives of positive order, and for
the order zero it is removed by the alternating sum over the subsets of a nonempty set.
-/
import HighDim.Pieces
import HighDim.Shared
import ArwMonotonicity.Sampling

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The sites of `W` outside the image of the embedding. -/
private abbrev OutSet (f : V ↪ W) : Type := {w : W // w ∈ (Finset.univ.map f)ᶜ}

/-- The inclusion of the sites outside the image. -/
private def outEmb (f : V ↪ W) : OutSet f ↪ W := Function.Embedding.subtype _

/-- The mean count of the sites outside the image, which never meet a particle from elsewhere. -/
private noncomputable def outMean (lam : ℝ) (f : V ↪ W) : ℝ :=
  meanCount (ArwMonotonicity.law (⟨ind (∅ : Finset (OutSet f × OutSet f)) 0, fun _ => lam⟩ :
    Data (OutSet f)) fun _ => 1)

/-- A weight `y` on the edges of a set without loops gives an admissible network as soon as
`y` times the number of edges is below one: every row sum is then below that number. -/
private lemma adm_ind {T : Type} [Fintype T] [DecidableEq T] (lam : ℝ) (hlam : 0 < lam)
    (E : Finset (T × T)) (hE : OffDiag E) (y : ℝ) (hy : 0 ≤ y) (hy1 : y * E.card < 1) :
    Admissible (⟨ind E y, fun _ => lam⟩ : Data T) := by
  have hnn : ∀ i j, 0 ≤ ind E y i j := fun _ _ => by
    simp only [ind, Matrix.of_apply]
    split_ifs <;> linarith
  have hrow : ∀ i, ∑ j, ind E y i j ≤ y * E.card := fun i => by
    simp only [ind, Matrix.of_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hc : (Finset.univ.filter fun j => (i, j) ∈ E).card ≤ E.card :=
      Finset.card_le_card_of_injOn (fun j => (i, j))
        (fun _ hj => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2)
        (fun _ _ _ _ h => congrArg Prod.snd h)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hy
  have hq0 : 0 ≤ y * E.card := mul_nonneg hy (Nat.cast_nonneg _)
  have hpow : ∀ n : ℕ, ∀ i, (∀ j, 0 ≤ (ind E y ^ n) i j) ∧
      ∑ j, (ind E y ^ n) i j ≤ (y * E.card) ^ n := by
    intro n
    induction n with
    | zero =>
      intro i
      refine ⟨fun _ => ?_, ?_⟩
      · rw [pow_zero, Matrix.one_apply]
        split_ifs <;> norm_num
      · rw [pow_zero, pow_zero]
        simp only [Matrix.one_apply]
        rw [Finset.sum_ite_eq]
        simp
    | succ n ih =>
      intro i
      simp only [pow_succ, Matrix.mul_apply]
      refine ⟨fun j => Finset.sum_nonneg fun k _ => mul_nonneg ((ih i).1 k) (hnn k j), ?_⟩
      rw [Finset.sum_comm]
      calc ∑ k, ∑ j, (ind E y ^ n) i k * ind E y k j
          = ∑ k, (ind E y ^ n) i k * ∑ j, ind E y k j := by simp only [Finset.mul_sum]
        _ ≤ ∑ k, (ind E y ^ n) i k * (y * E.card) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow k) ((ih i).1 k)
        _ = (∑ k, (ind E y ^ n) i k) * (y * E.card) := by rw [Finset.sum_mul]
        _ ≤ (y * E.card) ^ n * (y * E.card) := mul_le_mul_of_nonneg_right (ih i).2 hq0
  refine ⟨hnn, fun i => (hrow i).trans hy1.le, fun i => ?_, ?_, fun _ => hlam⟩
  · show ind E y i i = 0
    simp only [ind, Matrix.of_apply]
    exact ite_eq_right fun h => hE _ h rfl
  · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    exact squeeze_zero (fun n => (hpow n i).1 j)
      (fun n => (Finset.single_le_sum (fun k _ => (hpow n i).1 k) (Finset.mem_univ j)).trans
        (hpow n i).2) (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hy1)

omit [DecidableEq V] [DecidableEq W] in
private lemma sum_emb (f : V ↪ W) (φ : W → ℝ) (h : ∀ j, j ∉ Set.range f → φ j = 0) :
    ∑ j, φ j = ∑ b, φ (f b) := by
  rw [← Finset.sum_map Finset.univ f φ]
  exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
    h j fun ⟨b, hb⟩ => hj (Finset.mem_map.2 ⟨b, Finset.mem_univ b, hb⟩)).symm

/-- If the network on `W` has no edge between the image of `f` and its complement, in either
direction, then stabilising a function of the image only is the same as stabilising it on the
network restricted to the image. Both sides are harmonic and agree on stable states. -/
private lemma stab_comp_emb (f : V ↪ W) (N : Data W) (M : Data V) (hN : Admissible N)
    (hM : Admissible M) (hP : ∀ a b, M.P a b = N.P (f a) (f b))
    (hl : ∀ a, M.lam a = N.lam (f a)) (hin : ∀ i b, i ∉ Set.range f → N.P i (f b) = 0)
    (hout : ∀ a j, j ∉ Set.range f → N.P (f a) j = 0) (g : Conf V → ℝ) (η : Conf W) :
    stab N Finset.univ (fun ζ => g (ζ ∘ f)) η = stab M Finset.univ g (η ∘ f) := by
  have harm := harmonic_stab (W := Finset.univ) hM g
  have key : (fun ζ : Conf W => stab M Finset.univ g (ζ ∘ f)) =
      stab N Finset.univ (fun ζ => g (ζ ∘ f)) := by
    refine eq_stab_of_harmonic hN (fun ζ i _ ha => ?_) (fun ζ hs => ?_)
    · rcases em (i ∈ Set.range f) with ⟨a, rfl⟩ | hi
      · have e1 : attempt ζ (f a) ∘ f = attempt (ζ ∘ f) a := by
          funext c
          simp only [attempt, Function.comp_apply, Function.update_apply, f.injective.eq_iff]
        have e2 : leave ζ (f a) ∘ f = leave (ζ ∘ f) a := by
          funext c
          simp only [leave, Function.comp_apply, Function.update_apply, f.injective.eq_iff]
        have e3 : ∀ b, jump ζ (f a) (f b) ∘ f = jump (ζ ∘ f) a b := by
          intro b
          funext c
          simp only [jump, leave, Function.comp_apply, Function.update_apply,
            f.injective.eq_iff]
        have s1 : ∑ j, N.P (f a) j * stab M Finset.univ g (jump ζ (f a) j ∘ f) =
            ∑ b, N.P (f a) (f b) * stab M Finset.univ g (jump ζ (f a) (f b) ∘ f) :=
          sum_emb f _ fun j hj => by simp only [hout a j hj, zero_mul]
        have s2 : ∑ j, N.P (f a) j = ∑ b, N.P (f a) (f b) :=
          sum_emb f _ fun j hj => hout a j hj
        refine Eq.trans ?_ (harm (ζ ∘ f) a (Finset.mem_univ _) ha)
        simp only [topple, sleepProb, hl, hP, s1, s2, e1, e2, e3]
      · have e1 : attempt ζ i ∘ f = ζ ∘ f := by
          unfold attempt
          exact Function.update_comp_eq_of_notMem_range _ _ hi
        have e2 : leave ζ i ∘ f = ζ ∘ f := by
          unfold leave
          exact Function.update_comp_eq_of_notMem_range _ _ hi
        have e3 : ∀ j, N.P i j * stab M Finset.univ g (jump ζ i j ∘ f) =
            N.P i j * stab M Finset.univ g (ζ ∘ f) := by
          intro j
          rcases em (j ∈ Set.range f) with ⟨b, rfl⟩ | hj
          · rw [hin i b hi, zero_mul, zero_mul]
          · unfold jump
            rw [Function.update_comp_eq_of_notMem_range _ _ hj, e2]
        simp only [topple, e1, e2, e3]
        rw [← Finset.sum_mul]
        ring
    · show stab M Finset.univ g (ζ ∘ f) = g (ζ ∘ f)
      exact stab_of_stable (fun a _ => hs (f a) (Finset.mem_univ _)) g
  exact (congrFun key η).symm

private lemma mean_eq_stab {T : Type} [Fintype T] [DecidableEq T] (Q : Data T)
    (hQ : Admissible Q) :
    meanCount (ArwMonotonicity.law Q fun _ => 1) =
      stab Q Finset.univ (fun ζ => (occ (pattern ζ) : ℝ)) (fun _ => some 1) := by
  unfold meanCount
  refine Eq.trans ?_ (stab_pattern hQ (fun x => (occ x : ℝ)) _).symm
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq V] in
/-- The number of sleeping sites splits into the sites outside the image and those inside. -/
private lemma occ_split (f : V ↪ W) (b : W → Bool) :
    occ b = occ (fun x : OutSet f => b x) + occ (fun v => b (f v)) := by
  simp only [occ, Finset.card_filter]
  rw [← Finset.sum_add_sum_compl (Finset.univ.map f), Finset.sum_map, add_comm]
  congr 1
  exact Finset.sum_subtype _ (fun _ => Iff.rfl) _

omit [DecidableEq V] in
private lemma out_not_mem (f : V ↪ W) (x : OutSet f) : (x : W) ∉ Set.range f :=
  fun ⟨a, ha⟩ => Finset.mem_compl.1 x.2 (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)

/-- A network with no edge between the image of `f` and its complement has, as mean count, the
sum of the mean counts of its two parts. -/
private lemma split_core (f : V ↪ W) (N : Data W) (M : Data V) (Mc : Data (OutSet f))
    (hN : Admissible N) (hM : Admissible M) (hMc : Admissible Mc)
    (hP : ∀ a b, M.P a b = N.P (f a) (f b)) (hl : ∀ a, M.lam a = N.lam (f a))
    (hPc : ∀ a b : OutSet f, Mc.P a b = N.P a b) (hlc : ∀ a : OutSet f, Mc.lam a = N.lam a)
    (hz : ∀ i j, (i ∉ Set.range f ∨ j ∉ Set.range f) → N.P i j = 0) :
    meanCount (ArwMonotonicity.law N fun _ => 1) =
      meanCount (ArwMonotonicity.law Mc fun _ => 1) +
        meanCount (ArwMonotonicity.law M fun _ => 1) := by
  have h1 := stab_comp_emb f N M hN hM hP hl (fun _ _ hi => hz _ _ (Or.inl hi))
    (fun _ _ hj => hz _ _ (Or.inr hj)) (fun ξ => (occ (pattern ξ) : ℝ)) (fun _ => some 1)
  have h2 := stab_comp_emb (outEmb f) N Mc hN hMc hPc hlc
    (fun _ b _ => hz _ _ (Or.inr (out_not_mem f b)))
    (fun a _ _ => hz _ _ (Or.inl (out_not_mem f a))) (fun ξ => (occ (pattern ξ) : ℝ))
    (fun _ => some 1)
  have hsplit : (fun ζ : Conf W => (occ (pattern ζ) : ℝ)) =
      fun ζ => (occ (pattern (ζ ∘ outEmb f)) : ℝ) + (occ (pattern (ζ ∘ f)) : ℝ) := by
    funext ζ
    show (occ (pattern ζ) : ℝ) = _
    rw [occ_split f (pattern ζ)]
    exact Nat.cast_add _ _
  rw [mean_eq_stab N hN, mean_eq_stab M hM, mean_eq_stab Mc hMc]
  calc stab N Finset.univ (fun ζ => (occ (pattern ζ) : ℝ)) (fun _ => some 1)
      = stab N Finset.univ (fun ζ => (occ (pattern (ζ ∘ outEmb f)) : ℝ) +
          (occ (pattern (ζ ∘ f)) : ℝ)) (fun _ => some 1) :=
        congrArg (fun F => stab N Finset.univ F fun _ => some 1) hsplit
    _ = _ := (stab_add hN (fun ζ => (occ (pattern (ζ ∘ outEmb f)) : ℝ))
          (fun ζ => (occ (pattern (ζ ∘ f)) : ℝ)) (fun _ => some 1)).trans
        (congrArg₂ (· + ·) h2 h1)

/-- For small weights, the mean count with the edges carried by `f` is the mean count of the
original edges plus the constant contribution of the sites outside the image. -/
private lemma meanW_map (lam : ℝ) (hlam : 0 < lam) (f : V ↪ W) (E : Finset (V × V))
    (hE : OffDiag E) (y : ℝ) (hy : 0 ≤ y) (hy1 : y * E.card < 1) :
    meanW lam (ind (E.map (f.prodMap f)) y) = outMean lam f + meanW lam (ind E y) := by
  have hz : ∀ i j, (i ∉ Set.range f ∨ j ∉ Set.range f) →
      ind (E.map (f.prodMap f)) y i j = 0 := by
    intro i j hij
    simp only [ind, Matrix.of_apply]
    refine ite_eq_right fun hm => ?_
    obtain ⟨⟨a, b⟩, _, he⟩ := Finset.mem_map.1 hm
    rcases hij with hi | hj
    · exact hi ⟨a, congrArg Prod.fst he⟩
    · exact hj ⟨b, congrArg Prod.snd he⟩
  have hoff : OffDiag (E.map (f.prodMap f)) := by
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_map.1 he
    intro h
    exact hE (a, b) hab (f.injective (show f a = f b from h))
  have hmem : ∀ a b, (f a, f b) ∈ E.map (f.prodMap f) ↔ (a, b) ∈ E :=
    fun a b => Finset.mem_map' (f.prodMap f) (a := (a, b)) (s := E)
  exact split_core f _ _ _
    (adm_ind lam hlam _ hoff y hy (by rwa [Finset.card_map]))
    (adm_ind lam hlam E hE y hy hy1)
    (adm_ind lam hlam ∅ (fun e he => absurd he (Finset.notMem_empty e)) 0 le_rfl (by simp))
    (fun _ _ => by simp only [ind, Matrix.of_apply, hmem]) (fun _ => rfl)
    (fun a b => by
      show ind (∅ : Finset (OutSet f × OutSet f)) 0 a b = ind (E.map (f.prodMap f)) y a b
      rw [hz _ _ (Or.inl (out_not_mem f a))]
      simp [ind])
    (fun _ => rfl) hz

/-- The alternating sum over the subsets of a nonempty set vanishes. -/
private lemma alt_sum {α : Type} (E : Finset α) (hne : E.Nonempty) :
    ∑ s ∈ E.powerset, (-1 : ℝ) ^ (E.card - s.card) = 0 := by
  have h0 : ∑ s ∈ E.powerset, (-1 : ℝ) ^ s.card = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ)
      (Finset.sum_powerset_neg_one_pow_card_of_nonempty hne)
    push_cast at h
    exact h
  have h1 : ∀ s ∈ E.powerset, (-1 : ℝ) ^ (E.card - s.card) = (-1) ^ E.card * (-1) ^ s.card := by
    intro s hs
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.card_le_card (Finset.mem_powerset.1 hs))
    rw [hk, Nat.add_sub_cancel_left, pow_add]
    rcases neg_one_pow_eq_or ℝ s.card with h | h <;> rw [h] <;> ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, h0, mul_zero]

/-- The coefficient `kappa` of a set of edges is unchanged when the sites are embedded into a
larger finite set. -/
theorem Invariance_holds : Invariance := by
  intro lam hlam V W _ _ _ _ f n E hE hne
  have hc : ∀ E' ⊆ E, coef (fun y => meanW lam (ind (E'.map (f.prodMap f)) y)) n =
      (if n = 0 then outMean lam f else 0) + coef (fun y => meanW lam (ind E' y)) n := by
    intro E' hE'
    have hoff : OffDiag E' := fun e he => hE e (hE' he)
    have hδ : (0 : ℝ) < 1 / ((E.card : ℝ) + 1) := by positivity
    rw [← coef_const_add]
    unfold coef
    congr 1
    refine Filter.EventuallyEq.iteratedDerivWithin_eq ?_
      (meanW_map lam hlam f E' hoff 0 le_rfl (by simp))
    filter_upwards [Ico_mem_nhdsGE hδ] with y hy
    refine meanW_map lam hlam f E' hoff y hy.1 ?_
    have h1 := hy.2
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : (E'.card : ℝ) ≤ E.card := by exact_mod_cast Finset.card_le_card hE'
    linarith [mul_le_mul_of_nonneg_left h2 hy.1, hy.1]
  have hpow : (E.map (f.prodMap f)).powerset =
      E.powerset.map ⟨fun s => s.map (f.prodMap f), Finset.map_injective _⟩ := by
    ext t
    rw [Finset.mem_powerset, Finset.subset_map_iff, Finset.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, Finset.mem_powerset.2 hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, Finset.mem_powerset.1 hu, rfl⟩
  have hk : kappa lam n (E.map (f.prodMap f)) =
      ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) *
        coef (fun y => meanW lam (ind (E'.map (f.prodMap f)) y)) n := by
    unfold kappa
    rw [hpow, Finset.sum_map]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [Function.Embedding.coeFn_mk, Finset.card_map]
  rw [hk]
  calc ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) *
        coef (fun y => meanW lam (ind (E'.map (f.prodMap f)) y)) n
      = ∑ E' ∈ E.powerset, ((if n = 0 then outMean lam f else 0) *
          (-1 : ℝ) ^ (E.card - E'.card) +
          (-1 : ℝ) ^ (E.card - E'.card) * coef (fun y => meanW lam (ind E' y)) n) :=
        Finset.sum_congr rfl fun E' hE' => by
          rw [hc E' (Finset.mem_powerset.1 hE')]
          ring
    _ = kappa lam n E := by
        unfold kappa
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, alt_sum E hne, mul_zero, zero_add]

end ArwHighDim
