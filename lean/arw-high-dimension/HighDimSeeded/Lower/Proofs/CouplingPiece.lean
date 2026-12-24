/-
o.323-331: the truncated release at `j` with `S` held, read on a tree of directions, the bits and
retentions at the proposed sites integrated out.
-/
import HighDimSeeded.Lower.Cuts.TreeStep
import HighDimSeeded.Lower.Proofs.Shared.HeldSigned
import HighDimSeeded.Lower.Proofs.Shared.RunTree

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-! ## The factors -/

/-- `G1` when `j` is hit, times the factors of `C'`. -/
private noncomputable def psi {d n b₀ : ℕ} (r : ℝ) (F C E C' : Finset (Torus d n))
    (a : Torus d n → Bool) (w : LevelSeen d n b₀) : ℝ :=
  G1Read r F C E w * ∏ x ∈ C', ((if a x then 1 else 0) - r)

/-! ## Bounded factors and averages -/

private lemma abs_bit {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    |(if b then (1 : ℝ) else 0) - r| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hr
  rw [abs_le]
  split <;> constructor <;> linarith

private lemma abs_prod_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, |f i| ≤ 1) :
    |∏ i ∈ s, f i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) h

private lemma abs_mul_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma abs_ind (P : Prop) [Decidable P] : |if P then (1 : ℝ) else 0| ≤ 1 := by
  split <;> simp

/-- An average over the directions up to depth `b₀ + 1` of what reads them up to depth `b₀`. -/
private lemma avg_res (d b₀ : ℕ) (hd : 0 < d) (g : Steps d b₀ → ℝ) :
    (∑ σ : Steps d (b₀ + 1), g fun v => σ ⟨v.1, v.2.trans b₀.le_succ⟩) /
      (Fintype.card (Steps d (b₀ + 1)) : ℝ) = stepAvg g := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  let p : Node (b₀ + 1) → Prop := fun v => v.1.length ≤ b₀
  let i : {v // p v} ≃ Node b₀ :=
    { toFun := fun v => ⟨v.1.1, v.2⟩
      invFun := fun v => ⟨⟨v.1, v.2.trans b₀.le_succ⟩, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : Steps d (b₀ + 1) ≃ Steps d b₀ × ({v // ¬p v} → Fin d × Bool) :=
    (Equiv.piEquivPiSubtypeProd p fun _ => Fin d × Bool).trans
      ((i.arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
  have h1 : ∑ σ : Steps d (b₀ + 1), g (fun v => σ ⟨v.1, v.2.trans b₀.le_succ⟩)
      = ∑ q : Steps d b₀ × ({v // ¬p v} → Fin d × Bool), g q.1 :=
    Fintype.sum_equiv e _ _ fun σ => rfl
  rw [h1, Fintype.card_congr e, Fintype.card_prod, Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
  unfold stepAvg
  have h2 : (Fintype.card ({v // ¬p v} → Fin d × Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mul_comm (Fintype.card (Steps d b₀) : ℝ), mul_div_mul_left _ _ h2]

private lemma integral_coin (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    ∫ b, f b ∂coin s = s * f true + (1 - s) * f false := by
  have h1 : Integrable f (ENNReal.ofReal s • Measure.dirac true) :=
    Integrable.smul_measure .of_finite ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 - s) • Measure.dirac false) :=
    Integrable.smul_measure .of_finite ENNReal.ofReal_ne_top
  unfold coin
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal hs.1, ENNReal.toReal_ofReal (sub_nonneg.2 hs.2)]
  rfl

/-! ## The piece -/

theorem CouplingPiece_holds : CouplingPiece := by
  intro held b₀ d n lam r p hd hlam hr hp S F C j hFS hCS hjS
  classical
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := TreeLaw.sOf_mem_Icc hlam
  have := TreeLaw.isProbabilityMeasure_coin hs
  have := TreeLaw.isProbabilityMeasure_coin hr
  have : IsProbabilityMeasure (bitLaw d n r) := by
    unfold bitLaw
    infer_instance
  set μ : Measure (Node (b₀ + 1) → NodeDatum) := Measure.pi fun _ : Node (b₀ + 1) =>
    (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => coin01 p) with hμ
  refine ⟨fun E => measurable_G1 r b₀ S F C j E, ?_⟩
  -- the run on the directions `σ` with `E` and `j` hit
  let run := fun (σ : Steps d b₀) (E : Finset (Torus d n)) (a : Torus d n → Bool)
    (D : Node (b₀ + 1) → NodeDatum) =>
    runSeen (addrSite tstep σ j) S (extD D) (hitV (insert j E) a) b₀
  let core := fun (σ : Steps d b₀) (E : Finset (Torus d n)) (a : Torus d n → Bool)
    (D : Node (b₀ + 1) → NodeDatum) =>
    (∏ i ∈ F ∩ nodeSites j σ,
        if i ∈ E ∨ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧ i ∈ (run σ E a D k).2 then (1 : ℝ) else 0) *
      ∏ x ∈ C ∩ nodeSites j σ, ((if occW (run σ E a D (Fin.last b₀)).1 x then 1 else 0) - r)
  have hcore : ∀ σ E a D, |core σ E a D| ≤ 1 := fun σ E a D => by
    dsimp only [core]
    exact abs_mul_one (abs_prod_one _ _ fun _ _ => abs_ind _)
      (abs_prod_one _ _ fun _ _ => abs_bit hr _)
  have hnode : ∀ (σ : Steps d b₀) (w : List (Fin 2)), w.length ≤ b₀ →
      addrSite tstep σ j w ∈ nodeSites j σ := fun σ w hw =>
    Finset.mem_image.2 ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩
  have hroot : ∀ σ : Steps d b₀, j ∈ nodeSites j σ := fun σ => hnode σ [] (Nat.zero_le _)
  refine ⟨fun σ E a => ∫ D, core σ E a D ∂μ, fun σ E a => ?_, fun σ E E' a a' h => ?_,
    fun σ E a hhit => ?_, fun E hE C' => ?_⟩
  · have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (f := core σ E a)
      (ae_of_all _ fun D => by rw [Real.norm_eq_abs]; exact hcore _ _ _ _)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  · refine integral_congr_ae (ae_of_all _ fun D => ?_)
    have hc := runLevels_congr (addrSite tstep σ j) (addrSite tstep σ j) S (extD D)
      (hitV (insert j E) a) (hitV (insert j E') a') ↑(nodeSites j σ) b₀
      (fun w hw => ⟨rfl, hnode σ w hw⟩) (fun x hx => by
        have hx' := h x hx
        simp only [hitV, Finset.mem_insert, hx'.1, hx'.2])
    have h2 : ∀ k : Fin (b₀ + 1), (run σ E' a' D k).2 = (run σ E a D k).2 := fun k =>
      congrArg (List.map _) (hc k (Nat.lt_succ_iff.1 k.isLt)).1
    have h1 : ∀ x ∈ nodeSites j σ,
        (run σ E' a' D (Fin.last b₀)).1 x = (run σ E a D (Fin.last b₀)).1 x :=
      fun x hx => (hc b₀ le_rfl).2 x hx
    show core σ E a D = core σ E' a' D
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_)
      (Finset.prod_congr rfl fun x hx => ?_)
    · simp only [h2, (h i (Finset.mem_inter.1 hi).2).1]
    · have hx' := (Finset.mem_inter.1 hx).2
      unfold occW
      rw [h1 x hx']
  · -- no proposal of positive depth lands on an old site
    have hpos : ∀ w : List (Fin 2), w ≠ [] → w.length ≤ b₀ → addrSite tstep σ j w ∉ F ∪ C :=
      fun w h0 hw h => hhit ⟨⟨w, hw⟩, h0, h⟩
    have hF : F ∩ nodeSites j σ = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      obtain ⟨hi, hn⟩ := Finset.mem_inter.1 hi
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hn
      by_cases h0 : v.1 = []
      · have : nodeSite j σ v = j := by
          unfold nodeSite
          rw [h0]
          rfl
        exact hjS (this ▸ hFS hi)
      · exact hhit ⟨v, h0, Finset.mem_union_left _ hi⟩
    have hC : C ∩ nodeSites j σ = if j ∈ C then {j} else ∅ := by
      split
      · rename_i hjC
        ext x
        rw [Finset.mem_inter, Finset.mem_singleton]
        refine ⟨fun ⟨hx, hn⟩ => ?_, fun h => by rw [h]; exact ⟨hjC, hroot σ⟩⟩
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hn
        by_cases h0 : v.1 = []
        · unfold nodeSite
          rw [h0]
          rfl
        · exact absurd ⟨v, h0, Finset.mem_union_right _ hx⟩ hhit
      · rename_i hjC
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨hx, hn⟩ := Finset.mem_inter.1 hx
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hn
        by_cases h0 : v.1 = []
        · have : nodeSite j σ v = j := by
            unfold nodeSite
            rw [h0]
            rfl
          exact hjC (this ▸ hx)
        · exact hhit ⟨v, h0, Finset.mem_union_right _ hx⟩
    split
    · rename_i hjC
      -- the root is not visited again, so its bit is the new bit of the release
      have hocc : ∀ D, core σ E a D = (if (extD D []).1 then 1 else 0) - r := by
        intro D
        have h1 : (run σ E a D (Fin.last b₀)).1 j = if (extD D []).1 then none else some 0 := by
          refine (runLevels_apply (addrSite tstep σ j) S (extD D) (hitV (insert j E) a) j b₀
            fun w h0 hw h => hpos w h0 hw (by rw [h]; exact Finset.mem_union_right _ hjC)).trans ?_
          exact Function.update_self (β := fun _ => Option ℕ) j _ _
        show (∏ i ∈ F ∩ nodeSites j σ, _) * (∏ x ∈ C ∩ nodeSites j σ, _) = _
        rw [hF, hC, ite_eq_left hjC, Finset.prod_empty, one_mul, Finset.prod_singleton]
        unfold occW
        rw [h1]
        cases (extD D []).1 <;> simp
      simp only [hocc]
      have h0 : ([] : List (Fin 2)).length ≤ b₀ + 1 := Nat.zero_le _
      have e : ∀ D : Node (b₀ + 1) → NodeDatum, extD D [] = D ⟨[], h0⟩ := fun D => by
        unfold extD
        rw [dite_eq_left h0]
      simp only [e]
      have hev := measurePreserving_eval (fun _ : Node (b₀ + 1) =>
        (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => coin01 p)) ⟨[], h0⟩
      have hfst := (measurePreserving_fst (μ := coin (sOf lam))
        (ν := Measure.pi fun _ : Fin 2 => coin01 p)).comp hev
      have h := integral_map (μ := μ) hfst.measurable.aemeasurable
        (f := fun b : Bool => (if b then (1 : ℝ) else 0) - r)
        (measurable_of_finite _).aestronglyMeasurable
      rw [hfst.map_eq, integral_coin _ hs] at h
      refine h.symm.trans ?_
      rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
      ring
    · rename_i hjC
      have hone : ∀ D, core σ E a D = 1 := fun D => by
        show (∏ i ∈ F ∩ nodeSites j σ, _) * (∏ x ∈ C ∩ nodeSites j σ, _) = (1 : ℝ)
        rw [hF, hC, ite_eq_right hjC, Finset.prod_empty, Finset.prod_empty, one_mul]
      simp only [hone, integral_const, probReal_univ, one_smul]
  · -- the identity
    by_cases hjE : j ∈ E
    swap
    · have h0 : ∀ κ : KEnvV (Torus d n) d, G1 r b₀ S F C j E κ = 0 := fun κ => ite_eq_right hjE
      simp [h0, hjE, stepAvg]
    have hins : insert j E = E := Finset.insert_eq_of_mem hjE
    have hb : ∀ a w, |psi (b₀ := b₀) r F C E C' a w| ≤ 1 := fun a w =>
      abs_mul_one (abs_G1Read_le hr F C E w) (abs_prod_one _ _ fun _ _ => abs_bit hr _)
    have hL : ∀ κ : KEnvV (Torus d n) d,
        G1 r b₀ S F C j E κ * ∏ x ∈ C', ((if κ.1.1 x then 1 else 0) - r)
          = psi r F C E C' κ.1.1 (relSeen b₀ κ S E j) := fun κ => by
      rw [G1_eq_read, ite_eq_left hjE]
      rfl
    simp only [hL]
    rw [integral_relSeen held b₀ hd hlam hr hp hjS hjE hE _ hb, ← avg_res d b₀ hd]
    congr 1
    refine Finset.sum_congr rfl fun σ' _ => ?_
    set σ : Steps d b₀ := fun v => σ' ⟨v.1, v.2.trans b₀.le_succ⟩ with hσ
    have := isProbabilityMeasure_treeBits d n (b₀ + 1) r p hlam
    unfold treeBits
    rw [integral_prod _ .of_finite]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    have hsite : ∀ w : List (Fin 2), w.length ≤ b₀ →
        addrSite tstep σ' j w = addrSite tstep σ j w := by
      intro w hw
      unfold addrSite
      refine List.foldl_ext _ _ _ fun x u hu => ?_
      have hu' : u.length ≤ b₀ :=
        ((List.mem_inits _ _).1 (List.mem_of_mem_tail hu)).length_le.trans hw
      rw [dite_eq_left hu', dite_eq_left (hu'.trans b₀.le_succ)]
    have hfac : ∀ D, psi (b₀ := b₀) r F C E C' a
          (runSeen (addrSite tstep σ' j) S (extD D) (hitV E a) b₀)
        = (∏ i ∈ F \ nodeSites j σ, if i ∈ E then (1 : ℝ) else 0) *
            (∏ x ∈ C \ nodeSites j σ, ((if a x then 1 else 0) - r)) * core σ E a D *
            ∏ x ∈ C', ((if a x then 1 else 0) - r) := by
      intro D
      have hc := runLevels_congr (addrSite tstep σ j) (addrSite tstep σ' j) S (extD D)
        (hitV E a) (hitV E a) Set.univ b₀ (fun w hw => ⟨hsite w hw, trivial⟩) (fun _ _ => rfl)
      have h2 : ∀ k : Fin (b₀ + 1), k.val < b₀ →
          (runSeen (addrSite tstep σ' j) S (extD D) (hitV E a) b₀ k).2 = (run σ E a D k).2 := by
        intro k hk
        show List.map _ _ = List.map _ _
        rw [(hc k hk.le).1, hins]
        refine List.map_congr_left fun w hw => hsite w ?_
        rw [runLevels_length _ _ _ _ _ w hw]
        exact hk
      have h1 : (runSeen (addrSite tstep σ' j) S (extD D) (hitV E a) b₀ (Fin.last b₀)).1
          = (run σ E a D (Fin.last b₀)).1 := by
        refine funext fun x => ?_
        show _ = (runLevels _ _ _ (hitV (insert j E) a) _).1 x
        rw [hins]
        exact (hc b₀ le_rfl).2 x trivial
      have hFout : ∀ i ∈ F \ nodeSites j σ,
          (if i ∈ E ∨ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧
              i ∈ (runSeen (addrSite tstep σ' j) S (extD D) (hitV E a) b₀ k).2
            then (1 : ℝ) else 0) = if i ∈ E then 1 else 0 := by
        intro i hi
        refine ite_congr (propext (or_iff_left ?_)) (fun _ => rfl) (fun _ => rfl)
        rintro ⟨k, hk, h⟩
        rw [h2 k hk] at h
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
        refine (Finset.mem_sdiff.1 hi).2 (hnode σ w ?_)
        rw [runLevels_length _ _ _ _ _ w hw]
        exact hk
      have hCout : ∀ x ∈ C \ nodeSites j σ,
          (if occW (run σ E a D (Fin.last b₀)).1 x then (1 : ℝ) else 0) - r
            = (if a x then 1 else 0) - r := by
        intro x hx
        obtain ⟨hxC, hxn⟩ := Finset.mem_sdiff.1 hx
        have hxE : x ∉ E := fun h => by
          rcases Finset.mem_insert.1 (hE h) with rfl | h'
          · exact hxn (hroot σ)
          · exact Finset.disjoint_left.1 hCS hxC h'
        have e : (run σ E a D (Fin.last b₀)).1 x = if a x then none else some 0 := by
          refine (runLevels_apply (addrSite tstep σ j) S (extD D) (hitV (insert j E) a) x b₀
            fun w _ hw h => hxn (h ▸ hnode σ w hw)).trans ?_
          have hxj : x ≠ addrSite tstep σ j [] := fun h => hxn (by rw [h]; exact hroot σ)
          refine (Function.update_of_ne (β := fun _ => Option ℕ) hxj _ _).trans ?_
          rw [hins]
          exact ite_eq_right hxE
        unfold occW
        rw [e]
        cases a x <;> simp
      have h3 : (∏ i ∈ F ∩ nodeSites j σ,
            if i ∈ E ∨ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧
                i ∈ (runSeen (addrSite tstep σ' j) S (extD D) (hitV E a) b₀ k).2
              then (1 : ℝ) else 0)
          = ∏ i ∈ F ∩ nodeSites j σ,
              if i ∈ E ∨ ∃ k : Fin (b₀ + 1), k.val < b₀ ∧ i ∈ (run σ E a D k).2
                then (1 : ℝ) else 0 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        refine ite_congr (propext (or_congr_right (exists_congr fun k => ?_)))
          (fun _ => rfl) (fun _ => rfl)
        exact and_congr_right fun hk => by rw [h2 k hk]
      dsimp only [psi, G1Read, core]
      rw [h1, ← Finset.prod_inter_mul_prod_sdiff F (nodeSites j σ),
        ← Finset.prod_inter_mul_prod_sdiff C (nodeSites j σ), h3, Finset.prod_congr rfl hFout,
        Finset.prod_congr rfl hCout]
      ring
    simp only [hfac, ite_eq_left hjE, one_mul]
    rw [integral_mul_const, integral_const_mul]

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.CouplingPiece_holds
