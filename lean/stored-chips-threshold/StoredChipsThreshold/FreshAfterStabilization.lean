import StoredChipsThreshold.FreshUnread
import StoredChipsThreshold.JumpCountEquation

/-!
`FreshAfterStabilization`: after a stabilization the unused directions are fresh and independent of
what was read, and the later heights are independent chains of the rule from the terminal heights.

Almost surely the jump counts are finite and the heights start at `x0`. There `readPart` takes
countably many values, and the event that it takes a given value is a product of an event on the
directions below the jump counts and an event on the heights up to the numbers of arrivals. The cuts
`directionsCut_holds` for the directions and `productCut_holds` for the heights then give the
identity value by value.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

/-- **`FreshAfterStabilization`.** -/
theorem freshAfterStabilization_holds (characterEquation : JumpCountEquation) :
    FreshAfterStabilization := by
  intro R d _ V t x0 S D H _ hD hH
  have hprob : ∀ g, IsProbabilityMeasure (chainLaw R g) := fun g => by
    unfold chainLaw; infer_instance
  have hDprob : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hHprob : ∀ y, IsProbabilityMeasure (heightLaw R d y) := fun y => by
    unfold heightLaw; infer_instance
  set μ := stackLaw R d x0 with hμ
  set G : Set (DirSt d × HtSt R d) :=
    {ω | (∀ x, jumps V t ω.1 ω.2 x ≠ ⊤) ∧ ∀ x, ω.2 x 0 = x0 x} with hG
  have hGae : ∀ᵐ ω ∂μ, ω ∈ G := by
    have h1 := (((characterEquation R d).2.2.2.1 V t x0)).2.1
    have h2 : ∀ᵐ ω ∂μ, ∀ x, ω.2 x 0 = x0 x ∧ ∀ n, (ω.2 x (n + 1) : ℕ) ≤ (ω.2 x n : ℕ) + 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_heights R x0)
    filter_upwards [h1, h2] with ω hω hω' using ⟨hω, fun x => (hω' x).1⟩
  have hGeq : ∀ s : Set (DirSt d × HtSt R d), s =ᵐ[μ] (s ∩ G : Set (DirSt d × HtSt R d)) := by
    intro s
    filter_upwards [hGae] with ω hω
    exact propext ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
  have hu0 : ∀ (ω : DirSt d × HtSt R d), ∀ x ∉ V, madeJumps V t ω x = 0 := fun ω x hx => by
    unfold madeJumps
    rw [jumps_of_notMem V t _ _ hx]
    rfl
  have hA0 : ∀ (ω : DirSt d × HtSt R d), ∀ x ∉ V, arrived V t ω x = 0 := fun ω x hx =>
    ite_eq_right hx
  -- Two points of `G` with the same value of `readPart` agree on what was read, and conversely.
  have hsame : ∀ ω0 ∈ G, ∀ ω ∈ G, (readPart V t ω = readPart V t ω0 ↔
      (∀ x k, k < madeJumps V t ω0 x → ω.1 x k = ω0.1 x k) ∧
        ∀ x ∈ V, ∀ n ≤ arrived V t ω0 x, ω.2 x n = ω0.2 x n) := by
    intro ω0 h0 ω h
    constructor
    · intro e
      have hu : madeJumps V t ω = madeJumps V t ω0 := congrArg Prod.fst e
      have hA : arrived V t ω = arrived V t ω0 := congrArg (fun r => r.2.1) e
      have hd : usedDirs ω.1 (madeJumps V t ω) = usedDirs ω0.1 (madeJumps V t ω0) :=
        congrArg (fun r => r.2.2.1) e
      have hh : (fun x n => ω.2 x (min n (arrived V t ω x)))
          = fun x n => ω0.2 x (min n (arrived V t ω0 x)) := congrArg (fun r => r.2.2.2) e
      refine ⟨fun x k hk => ?_, fun x _ n hn => ?_⟩
      · have h1 := congrFun (congrFun hd x) k
        rw [hu] at h1
        unfold usedDirs at h1
        rwa [ite_eq_left hk, ite_eq_left hk] at h1
      · have h1 := congrFun (congrFun hh x) n
        rwa [hA, min_eq_left hn] at h1
    · rintro ⟨hd, hh⟩
      refine (readsOnlyUsed_holds d R.B V t ω0.1 ω.1 ω0.2 ω.2 h0.1 hd fun x n hn => ?_).2
      by_cases hx : x ∈ V
      · exact hh x hx n hn
      · rw [hA0 ω0 x hx, Nat.le_zero] at hn
        rw [hn, h.2, h0.2]
  set T : Set ((Site d → ℕ) × (Site d → ℕ) × DirSt d × HtSt R d) :=
    readPart V t '' G ∩ S with hT
  have hTc : T.Countable := by
    let code : DirSt d × HtSt R d → V → List (Fin d × Bool) × List (Fin (R.B + 1)) :=
      fun ω x => (List.ofFn fun k : Fin (madeJumps V t ω x) => ω.1 x k,
        List.ofFn fun n : Fin (arrived V t ω x + 1) => ω.2 x n)
    have hsub : T ⊆ ⋃ c, {r | ∃ ω ∈ G, code ω = c ∧ readPart V t ω = r} := by
      rintro r ⟨⟨ω, hω, rfl⟩, -⟩
      exact Set.mem_iUnion.2 ⟨code ω, ω, hω, rfl, rfl⟩
    refine (Set.countable_iUnion fun c => Set.Subsingleton.countable ?_).mono hsub
    rintro r ⟨ω0, h0, c0, rfl⟩ r' ⟨ω, h, c1, rfl⟩
    have hc : ∀ x : V, code ω x = code ω0 x := fun x => by rw [c0, c1]
    refine ((hsame ω0 h0 ω h).2 ⟨fun x k hk => ?_, fun x hx n hn => ?_⟩).symm
    · have hx : x ∈ V := by
        by_contra hx
        rw [hu0 ω0 x hx] at hk
        exact Nat.not_lt_zero _ hk
      have h1 := congrArg (fun p => p.1[k]?) (hc ⟨x, hx⟩)
      have hlen := congrArg (fun p => p.1.length) (hc ⟨x, hx⟩)
      simp only [code, List.length_ofFn] at h1 hlen
      rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left (hlen.symm ▸ hk),
        dite_eq_left hk] at h1
      exact Option.some.inj h1
    · have h1 := congrArg (fun p => p.2[n]?) (hc ⟨x, hx⟩)
      have hlen := congrArg (fun p => p.2.length) (hc ⟨x, hx⟩)
      simp only [code, List.length_ofFn] at h1 hlen
      have hn0 : n < arrived V t ω0 x + 1 := Nat.lt_succ_of_le hn
      rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left (hlen.symm ▸ hn0),
        dite_eq_left hn0] at h1
      exact Option.some.inj h1
  have : Countable T := hTc.to_subtype
  set Bv : T → Set (DirSt d × HtSt R d) := fun r => G ∩ readPart V t ⁻¹' {r.1} with hBv
  set Q : Set (DirSt d × HtSt R d) :=
    {ω | after ω.1 (madeJumps V t ω) ∈ D ∧ after ω.2 (arrived V t ω) ∈ H} with hQ
  have hdisj : Pairwise (Function.onFun Disjoint Bv) := fun r s hrs =>
    Set.disjoint_left.2 fun ω h1 h2 => hrs (Subtype.ext (h1.2.symm.trans h2.2))
  -- One value of `readPart`.
  have hone : ∀ r : T, NullMeasurableSet (Bv r) μ ∧ NullMeasurableSet (Bv r ∩ Q : Set _) μ ∧
      ∃ c : ℝ≥0∞, (∫⁻ ω in Bv r, dirLaw d D * heightLaw R d (terminal V t ω) H ∂μ) = c ∧
        μ (Bv r ∩ Q) = c := by
    intro r
    obtain ⟨ω0, h0, hr⟩ := r.2.1
    set u := madeJumps V t ω0 with hu
    set A := arrived V t ω0 with hA
    set C1 : Set (DirSt d) := (fun e => usedDirs e u) ⁻¹' {usedDirs ω0.1 u} with hC1
    set Sx : Site d → Set (ℕ → Fin (R.B + 1)) := fun x =>
      if x ∈ V then {b | ∀ j ≤ A x, b j = ω0.2 x j} else Set.univ with hSx
    set C2 : Set (HtSt R d) := Set.pi (V : Set (Site d)) Sx with hC2
    set τ : Site d → Fin (R.B + 1) := fun x => if x ∈ V then ω0.2 x (A x) else x0 x with hτ
    have hum : Measurable fun e : DirSt d => usedDirs e u := by
      refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
      unfold usedDirs
      split_ifs
      exacts [(measurable_pi_apply k).comp (measurable_pi_apply x), measurable_const]
    have ham : Measurable fun e : DirSt d => after e u := Measurable.of_eval fun x =>
      Measurable.of_eval fun k => (measurable_pi_apply (u x + k)).comp (measurable_pi_apply x)
    have hbm : Measurable fun b : HtSt R d => after b A := Measurable.of_eval fun x =>
      Measurable.of_eval fun k => (measurable_pi_apply (A x + k)).comp (measurable_pi_apply x)
    have hSm : ∀ x, MeasurableSet (Sx x) := fun x => by
      dsimp only [Sx]
      split_ifs
      swap
      · exact .univ
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_singleton (ω0.2 x j)).preimage (measurable_pi_apply j)
    have hC1m : MeasurableSet C1 := hum (measurableSet_singleton _)
    have hC2m : MeasurableSet C2 := MeasurableSet.pi V.countable_toSet fun x _ => hSm x
    have hC1mem : ∀ e : DirSt d, e ∈ C1 ↔ ∀ x k, k < u x → e x k = ω0.1 x k := by
      intro e
      change usedDirs e u = usedDirs ω0.1 u ↔ _
      constructor
      · intro h x k hk
        have h1 := congrFun (congrFun h x) k
        unfold usedDirs at h1
        rwa [ite_eq_left hk, ite_eq_left hk] at h1
      · intro h
        funext x k
        exact ite_congr rfl (fun hk => h x k hk) fun _ => rfl
    have hC2mem : ∀ b : HtSt R d, b ∈ C2 ↔ ∀ x ∈ V, ∀ n ≤ A x, b x n = ω0.2 x n := by
      intro b
      refine forall₂_congr fun x (hx : x ∈ V) => ?_
      dsimp only [Sx]
      rw [ite_eq_left hx]
      rfl
    have hmem : ∀ ω ∈ G, (readPart V t ω = r.1 ↔ ω ∈ C1 ×ˢ C2) := fun ω hω => by
      rw [← hr, hsame ω0 h0 ω hω, Set.mem_prod, hC1mem, hC2mem]
    have hBC : Bv r =ᵐ[μ] (C1 ×ˢ C2 : Set _) := by
      filter_upwards [hGae] with ω hω
      exact propext ⟨fun h => (hmem ω hω).1 h.2, fun h => ⟨hω, (hmem ω hω).2 h⟩⟩
    have hterm : ∀ ω ∈ G, readPart V t ω = r.1 →
        madeJumps V t ω = u ∧ arrived V t ω = A ∧ terminal V t ω = τ := by
      intro ω hω h
      have e := h.trans hr.symm
      have hA' : arrived V t ω = A := congrArg (fun r => r.2.1) e
      refine ⟨congrArg Prod.fst e, hA', funext fun x => ?_⟩
      change ω.2 x (arrived V t ω x) = τ x
      rw [hA']
      dsimp only [τ]
      split_ifs with hx
      · exact ((hsame ω0 h0 ω hω).1 e).2 x hx _ le_rfl
      · rw [hA, hA0 ω0 x hx]
        exact hω.2 x
    have hBQ : (Bv r ∩ Q : Set _)
        =ᵐ[μ] ((C1 ∩ (fun e => after e u) ⁻¹' D) ×ˢ (C2 ∩ (fun b => after b A) ⁻¹' H)
          : Set _) := by
      filter_upwards [hGae] with ω hω
      refine propext ⟨fun ⟨⟨_, h⟩, hq⟩ => ?_, fun ⟨⟨h1, hq1⟩, ⟨h2, hq2⟩⟩ => ?_⟩
      · obtain ⟨e1, e2, -⟩ := hterm ω hω h
        have hq' : after ω.1 (madeJumps V t ω) ∈ D ∧ after ω.2 (arrived V t ω) ∈ H := hq
        rw [e1, e2] at hq'
        have hc := (hmem ω hω).1 h
        exact ⟨⟨hc.1, hq'.1⟩, ⟨hc.2, hq'.2⟩⟩
      · have h := (hmem ω hω).2 ⟨h1, h2⟩
        obtain ⟨e1, e2, -⟩ := hterm ω hω h
        refine ⟨⟨hω, h⟩, ?_⟩
        change after ω.1 (madeJumps V t ω) ∈ D ∧ after ω.2 (arrived V t ω) ∈ H
        rw [e1, e2]
        exact ⟨hq1, hq2⟩
    have hdir : dirLaw d (C1 ∩ (fun e => after e u) ⁻¹' D) = dirLaw d C1 * dirLaw d D := by
      have h := congrArg (fun m => m ({usedDirs ω0.1 u} ×ˢ D)) (directionsCut_holds d u)
      simp only [Measure.prod_prod] at h
      rw [Measure.map_apply (hum.prodMk ham) ((measurableSet_singleton _).prod hD),
        Measure.map_apply hum (measurableSet_singleton _)] at h
      exact h
    have hht : heightLaw R d x0 (C2 ∩ (fun b => after b A) ⁻¹' H)
        = heightLaw R d x0 C2 * heightLaw R d τ H := by
      have hcut : ∀ x, ((chainLaw R (x0 x)).restrict (Sx x)).map (fun b k => b (A x + k))
          = chainLaw R (x0 x) (Sx x) • chainLaw R (τ x) := by
        intro x
        dsimp only [Sx, τ]
        split_ifs with hx
        · exact chainMarkovProperty_holds R (x0 x) (A x) (ω0.2 x)
        · have hid : (fun (b : ℕ → Fin (R.B + 1)) k => b (A x + k)) = id := by
            funext b k
            rw [hA, hA0 ω0 x hx, Nat.zero_add]
            rfl
          rw [hid, Measure.restrict_univ, Measure.map_id, measure_univ, one_smul]
      have h := productCut_holds (Site d) (fun _ => ℕ → Fin (R.B + 1)) (fun _ => ℕ → Fin (R.B + 1))
        (fun x => chainLaw R (x0 x)) (fun x => chainLaw R (τ x)) Sx (fun x b k => b (A x + k)) hSm
        (fun x => Measurable.of_eval fun k => measurable_pi_apply (A x + k)) hcut V
        (fun x hx => ite_eq_right hx)
      have h' := congrArg (fun m : Measure (HtSt R d) => m H) h
      change ((heightLaw R d x0).restrict C2).map (fun b => after b A) H
        = heightLaw R d x0 C2 * heightLaw R d τ H at h'
      rw [Measure.map_apply hbm hH, Measure.restrict_apply (hbm hH), Set.inter_comm] at h'
      exact h'
    refine ⟨(hC1m.prod hC2m).nullMeasurableSet.congr hBC.symm,
      ((hC1m.inter (ham hD)).prod (hC2m.inter (hbm hH))).nullMeasurableSet.congr hBQ.symm,
      dirLaw d D * heightLaw R d τ H * μ (C1 ×ˢ C2), ?_, ?_⟩
    · have h1 : ∀ᵐ ω ∂μ.restrict (Bv r),
          dirLaw d D * heightLaw R d (terminal V t ω) H = dirLaw d D * heightLaw R d τ H := by
        rw [Measure.restrict_congr_set hBC]
        filter_upwards [ae_restrict_mem (hC1m.prod hC2m), ae_restrict_of_ae hGae] with ω hc hω
        rw [(hterm ω hω ((hmem ω hω).2 hc)).2.2]
      rw [lintegral_congr_ae h1, setLIntegral_const, measure_congr hBC]
    · rw [measure_congr hBQ, hμ]
      unfold stackLaw
      rw [Measure.prod_prod, Measure.prod_prod, hdir, hht]
      ring
  choose hm1 hm2 c hc1 hc2 using hone
  have hUG : ({ω | readPart V t ω ∈ S} ∩ G : Set _) = ⋃ r, Bv r := by
    ext ω
    refine ⟨fun ⟨h1, h2⟩ => Set.mem_iUnion.2 ⟨⟨_, ⟨ω, h2, rfl⟩, h1⟩, h2, rfl⟩, fun h => ?_⟩
    obtain ⟨r, h2, h3⟩ := Set.mem_iUnion.1 h
    refine ⟨?_, h2⟩
    change readPart V t ω ∈ S
    rw [show readPart V t ω = r.1 from h3]
    exact r.2.2
  have hU : ({ω | readPart V t ω ∈ S} : Set _) =ᵐ[μ] (⋃ r, Bv r : Set _) :=
    hUG ▸ hGeq _
  have hL : ({ω | readPart V t ω ∈ S ∧ after ω.1 (madeJumps V t ω) ∈ D ∧
      after ω.2 (arrived V t ω) ∈ H} : Set _) =ᵐ[μ] (⋃ r, (Bv r ∩ Q) : Set _) := by
    have e : ({ω | readPart V t ω ∈ S ∧ after ω.1 (madeJumps V t ω) ∈ D ∧
        after ω.2 (arrived V t ω) ∈ H} : Set _) = ({ω | readPart V t ω ∈ S} ∩ Q : Set _) := rfl
    rw [e, ← Set.iUnion_inter]
    exact hU.inter (ae_eq_refl Q)
  rw [measure_congr hL, setLIntegral_congr hU,
    measure_iUnion₀ (fun r s hrs => ((hdisj hrs).mono Set.inter_subset_left
      Set.inter_subset_left).aedisjoint) hm2,
    lintegral_iUnion₀ hm1 fun r s hrs => (hdisj hrs).aedisjoint]
  exact tsum_congr fun r => (hc2 r).trans (hc1 r).symm

end HeightStacks.Threshold
