/-
The local rewards have mean `a_f` times the mean number of reached sites, up to the far third
moment: the estimate for one tree, summed over the trees of the forest.
-/
import LongRange.StageBFar
import LongRange.StageBFarCut
import LongRange.Forest.ResidualPiece

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace Forest

open StageB

/-! ## The finished trees of the final state -/

/-- No finished tree has its own root among the sites used before it, and there is at most one tree
for each site. -/
lemma local_trees (good : LinkGoodPiece) (vert : NewVertexPiece) (d N : ℕ) [NeZero N] (H : ℕ)
    (β : Torus d N → ℕ) (ω : TorusEnv d N) :
    (∀ e ∈ (proc H β ω).done, (0 : Torus d N) ∉ e.seen) ∧
      (proc H β ω).done.length ≤ Fintype.card (Torus d N) := by
  have hG : GoodState H (proc H β ω) := by
    unfold proc final
    split
    · exact good (Torus d N) H (torusMoves ω) ω.1 β _
    · exact good (Torus d N) H (torusMoves ω) ω.1 β 0
  set σ := proc H β ω
  have hsub : ∀ e ∈ σ.done, e ∈ allTrees σ := fun e he => List.mem_append_left _ he
  refine ⟨fun e he => (vert (Torus d N) H σ hG).1 e (hsub e he), ?_⟩
  have hroot : ∀ e ∈ allTrees σ, e.root ∈ treeSites e := by
    intro e he
    refine Finset.mem_image.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩, ?_⟩
    · exact (hG.2.2.1 e he).1
    · refine ⟨le_rfl, fun k hk => ?_⟩
      simp [Nat.log2_def] at hk
    · simp [posOf, Nat.log2_def]
  have hmem : ∀ (l : List (Epoch (Torus d N))), ∀ e ∈ l, ∀ x ∈ treeSites e, x ∈ sitesOf l := by
    intro l
    induction l with
    | nil => simp
    | cons f l ih =>
      intro e he x hx
      change x ∈ treeSites f ∪ sitesOf l
      rcases List.mem_cons.1 he with rfl | he
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (ih e he x hx)
  have hnodup : ((allTrees σ).map Epoch.root).Nodup := by
    rw [List.Nodup, List.pairwise_map, List.pairwise_iff_forall_sublist]
    intro e f hef
    obtain ⟨l₁, l₂, hl, he, hf⟩ : ∃ l₁ l₂, allTrees σ = l₁ ++ f :: l₂ ∧ e ∈ l₁ ∧ True := by
      obtain ⟨r₁, r₂, hr, h1, h2⟩ := List.cons_sublist_iff.1 hef
      obtain ⟨s, t, hst⟩ := List.append_of_mem (List.singleton_sublist.1 h2)
      exact ⟨r₁ ++ s, t, by rw [hr, hst, List.append_assoc], List.mem_append_left _ h1,
        trivial⟩
    intro h
    refine (hG.2.1 l₁ l₂ f hl).1 ?_
    rw [← h]
    refine hmem l₁ e he _ (hroot e ?_)
    rw [hl]
    exact List.mem_append_left _ he
  have h1 := hnodup.length_le_card
  rw [List.length_map] at h1
  exact le_trans (by simp [allTrees]) h1

/-! ## Sums over the trees -/

/-- A sum over the finished trees of a function of the sites used before the tree is integrable. -/
lemma local_int (good : LinkGoodPiece) (vert : NewVertexPiece) (meas : MeasurablePiece)
    (d N : ℕ) [NeZero N] (lam α r p : ℝ) (hmod : ModelOK d N lam α r p)
    [IsProbabilityMeasure (torusLaw d N lam α r p)] (H : ℕ) (hH : 1 ≤ H) (β : Torus d N → ℕ)
    (F : Finset (Torus d N) → ℝ) :
    Integrable (fun ω => ((proc H β ω).done.map fun e => F e.seen).sum)
      (torusLaw d N lam α r p) := by
  refine Integrable.of_bound
    (meas d N lam α r p hmod H hH β fun σ => (σ.done.map fun e => F e.seen).sum)
    (Fintype.card (Torus d N) * ∑ E, |F E|) (Filter.Eventually.of_forall fun ω => ?_)
  have key : ∀ l : List (Epoch (Torus d N)),
      |(l.map fun e => F e.seen).sum| ≤ l.length * ∑ E, |F E| := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      have h1 : |F e.seen| ≤ ∑ E, |F E| :=
        Finset.single_le_sum (f := fun E => |F E|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith [abs_add_le (F e.seen) (l.map fun e => F e.seen).sum]
  rw [Real.norm_eq_abs]
  refine (key _).trans ?_
  have h2 : (0 : ℝ) ≤ ∑ E, |F E| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (local_trees good vert d N H β ω).2) h2

/-- A termwise bound of two sums over the same list. -/
lemma local_abs_sum {α : Type*} (f g h k : α → ℝ) (a c₁ c₂ : ℝ) (l : List α)
    (hl : ∀ e ∈ l, |f e - a * g e| ≤ c₁ * h e + c₂ * k e) :
    |(l.map f).sum - a * (l.map g).sum| ≤ c₁ * (l.map h).sum + c₂ * (l.map k).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have h1 := abs_le.1 (hl e List.mem_cons_self)
    have h2 := abs_le.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, mul_add]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The piece -/

/-- `l:local`, from the shared facts of the process (`good`, `vert`), of the torus step (`step`)
and of the sums over the trees (`sums`). -/
theorem local_of_facts (good : LinkGoodPiece) (vert : NewVertexPiece) (step : TorusStepFacts)
    (sums : LinkBound → MarkovPiece → MeasurablePiece → TreeSumBound) :
    LocalPiece := by
  intro link markov meas mass torus oneTree last lin vpot child state first middle third d hd
    lam hlam q L H hq hL hH cs Kb
  have h1H : 1 ≤ H := by omega
  have hLH : L < H := by omega
  obtain ⟨Cw, αs, -, hαs, -, hstep⟩ := step mass torus d hd 2
  obtain ⟨C₁, hC₁, hstate⟩ := state lin child last vpot H L Kb cs Cw h1H hLH
  obtain ⟨C₂, hC₂, htree⟩ := oneTree H L Kb cs Cw h1H (by omega)
  obtain ⟨A, C₃, α₃, -, hC₃, hα₃, hfirst⟩ := first d hd lam hlam q L H hq hL hH
  obtain ⟨C₄, α₄, hC₄, hα₄, hmid⟩ := middle d hd lam hlam A H L h1H
  obtain ⟨C₅, α₅, hC₅, hα₅, hthird⟩ := third d hd lam hlam q L H hq hL hH
  set K₀ : ℝ := C₅ * C₃ * C₄ with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set C : ℝ := C₁ + 12 * 2 ^ L + C₂ * K₀ + C₂ * C₅ + 1 with hC
  have h12 : (0 : ℝ) ≤ 12 * 2 ^ L := by positivity
  have hC0 : 0 < C := by
    have := mul_nonneg hC₂ hK₀0
    have := mul_nonneg hC₂ hC₅.le
    linarith
  refine ⟨C, min αs (min α₃ (min α₄ α₅)), hC0,
    lt_min hαs (lt_min hα₃ (lt_min hα₄ hα₅)), ?_⟩
  intro α hα
  have hαle := hα.2
  rw [le_min_iff, le_min_iff, le_min_iff] at hαle
  obtain ⟨hle0, hle3, hle4, hle5⟩ := hαle
  obtain ⟨Ns, hNs⟩ := hstep α ⟨hα.1, hle0⟩
  obtain ⟨N₃, hN₃⟩ := hfirst α ⟨hα.1, hle3⟩
  obtain ⟨N₄, hN₄⟩ := hmid α ⟨hα.1, hle4⟩
  obtain ⟨N₅, hN₅⟩ := hthird α ⟨hα.1, hle5⟩
  refine ⟨max (max Ns N₃) (max N₄ N₅), ?_⟩
  intro N _ hN hodd p hp r hr c V a hc hK hV
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1, hN3⟩, hN4, hN5⟩ := hN
  obtain ⟨hNN, hε0, -, -, hP, -⟩ := hNs N hN1 hodd
  have hmod : ModelOK d N lam α r p :=
    ⟨hd, hNN, hlam, hα.1, hr, ⟨by linarith [hp.1], hp.2⟩⟩
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold sOf
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  have hpr : Probs (sOf lam) r p := ⟨hs, hr, by linarith [hp.1], hp.2.le⟩
  have hb : bStar lam p r ∈ Set.Icc (0 : ℝ) 1 := by
    have hu : uOf lam ∈ Set.Icc (0 : ℝ) 1 := by
      unfold uOf
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hp0 : (0 : ℝ) ≤ p := by linarith [hp.1]
    unfold bStar
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg hs.1 hr.1) (pow_nonneg hu.1 2))
      (pow_nonneg hp0 3), ?_⟩
    have m : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 :=
      fun x y h1 h2 h3 => (mul_le_of_le_one_left h2 h1).trans h3
    exact m _ _ (m _ _ (m _ _ hs.2 hr.1 hr.2) (pow_nonneg hu.1 2) (pow_le_one₀ hu.1 hu.2))
      (pow_nonneg hp0 3) (pow_le_one₀ hp0 hp.2.le)
  set ε : ℝ := torusEps d N α with hε
  have hPnn : ∀ x : Torus d N, 0 ≤ torusStep α x := hP.1
  have hPsym : ∀ x : Torus d N, torusStep α (-x) = torusStep α x := hP.2.2.1
  have hε1 : ε ≤ 1 := hP.2.2.2.2.2.1
  have hbound := hstate (Torus d N) (torusStep α) ε (sOf lam) r p (bStar lam p r) c V a hP hpr
    hb hc hK hV
  have ha : |a| ≤ C * ε ^ 4 := by
    refine hbound.2.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε0.le 4))
    have := mul_nonneg hC₂ hK₀0
    have := mul_nonneg hC₂ hC₅.le
    linarith
  refine ⟨ha, fun β => ?_⟩
  have : IsProbabilityMeasure (torusLaw d N lam α r p) := by
    exact (TorusLawPiece_holds d N lam α r p hmod.1 hmod.2.1 hlam hα.1 hr
      ⟨by linarith [hp.1], hp.2.le⟩).2
  have hcube : ∀ x : Torus d N, (fun y => torusStep α y ^ 3) (-x)
      = (fun y => torusStep α y ^ 3) x := fun x => by simp only [hPsym]
  obtain ⟨hsize, hdef, hfar⟩ := sums link markov meas d N lam α r p hmod H h1H β
  have hfar3 := hfar (fun x => torusStep α x ^ 3) hcube L
  -- the sum of the local rewards as a sum over the trees
  have hloc : ∫ ω, localSum H L c (proc H β ω) ∂(torusLaw d N lam α r p)
      = ∫ ω, ((proc H β ω).done.map fun e =>
          pairSum (torusStep α) (sOf lam) r p H e.seen c L).sum ∂(torusLaw d N lam α r p) := by
    classical
    have h := markov d N lam α r p hmod H h1H β
      (fun _ T => ∑ B ∈ (newV (numBound H (Fintype.card (Torus d N))) T).powerset,
        if 2 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L then c (B.image (posOf T)) else 0)
      (fun _ _ _ _ => 0)
    have h0 : ∀ l : List (ℕ × (ℕ → TCell (Torus d N)) × Torus d N),
        (l.map fun _ => (0 : ℝ)).sum = 0 := fun l => by simp
    simp only [h0, add_zero] at h
    exact h
  set F : TorusEnv d N → ℝ := fun ω => ((proc H β ω).done.map fun e =>
    pairSum (torusStep α) (sOf lam) r p H e.seen c L).sum with hF
  set S : TorusEnv d N → ℝ := fun ω => ((proc H β ω).done.map fun e =>
    sizeT (torusStep α) (sOf lam) r p H e.seen).sum with hS
  set W : TorusEnv d N → ℝ := fun ω => ((proc H β ω).done.map fun e =>
    farSum (torusStep α) (sOf lam) r p H e.seen (fun y => torusStep α y ^ 3) L).sum with hW
  set D : TorusEnv d N → ℝ := fun ω => ((proc H β ω).done.map fun e =>
    deferK (torusStep α) (sOf lam) r p H e.seen).sum with hD
  have iF : Integrable F (torusLaw d N lam α r p) :=
    local_int good vert meas d N lam α r p hmod H h1H β (fun E => pairSum (torusStep α) (sOf lam) r p H E c L)
  have iS : Integrable S (torusLaw d N lam α r p) :=
    local_int good vert meas d N lam α r p hmod H h1H β (sizeT (torusStep α) (sOf lam) r p H)
  have iW : Integrable W (torusLaw d N lam α r p) :=
    local_int good vert meas d N lam α r p hmod H h1H β (fun E => farSum (torusStep α) (sOf lam) r p H E (fun y => torusStep α y ^ 3) L)
  have iD : Integrable D (torusLaw d N lam α r p) :=
    local_int good vert meas d N lam α r p hmod H h1H β (deferK (torusStep α) (sOf lam) r p H)
  set B3 : ℝ := bSum d N lam α r p H L β (fun x => torusStep α x ^ 3) with hB3
  set T : ℝ := reachMean d N lam α r p β with hT
  set k0 : ℝ := kZero d N lam α r p H β with hk0
  have hsize' : ∫ ω, S ω ∂(torusLaw d N lam α r p) = T := hsize
  have hfar' : ∫ ω, W ω ∂(torusLaw d N lam α r p) = B3 := hfar3
  have hdef' : ∫ ω, D ω ∂(torusLaw d N lam α r p) = k0 := hdef
  have hpt : ∀ ω, |F ω - a * S ω| ≤ 12 * 2 ^ L * ε * W ω + C₂ * ε ^ 4 * D ω := by
    intro ω
    refine local_abs_sum _ _ _ _ a _ _ _ fun e he => ?_
    exact htree (Torus d N) (torusStep α) ε (sOf lam) r p (bStar lam p r) e.seen c V a hP hpr hb
      ((local_trees good vert d N H β ω).1 e he) hc hK hV
  have hmain : |(∫ ω, F ω ∂(torusLaw d N lam α r p)) - a * T|
      ≤ 12 * 2 ^ L * ε * B3 + C₂ * ε ^ 4 * k0 := by
    have e1 : (∫ ω, F ω ∂(torusLaw d N lam α r p)) - a * T
        = ∫ ω, (F ω - a * S ω) ∂(torusLaw d N lam α r p) := by
      rw [integral_sub iF (iS.const_mul a), integral_const_mul, hsize']
    have e2 : ∫ ω, (12 * 2 ^ L * ε * W ω + C₂ * ε ^ 4 * D ω) ∂(torusLaw d N lam α r p)
        = 12 * 2 ^ L * ε * B3 + C₂ * ε ^ 4 * k0 := by
      rw [integral_add (iW.const_mul _) (iD.const_mul _), integral_const_mul,
        integral_const_mul, hfar', hdef']
    rw [e1, ← e2]
    exact abs_integral_le_integral_abs.trans (integral_mono (iF.sub (iS.const_mul a)).abs
      ((iW.const_mul _).add (iD.const_mul _)) hpt)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hB0 : 0 ≤ B3 :=
    integral_nonneg fun ω => Residual.farPairs_nonneg H L (fun z => pow_nonneg (hPnn z) 3) _
  -- the deferred jumps, by the three bounds of the far pairs
  have hk : k0 ≤ K₀ * ε⁻¹ ^ 3 * B3 + C₅ * ε ^ q * T := by
    have h3 := hN₅ N hN5 hodd p hp r hr β
    have h1 := hN₃ N hN3 hodd p hp r hr β
    have h2 := hN₄ N hN4 hodd p hp r hr β
    refine h3.trans (add_le_add ?_ le_rfl)
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC₃.le)) hC₅.le
    refine h4.trans (le_of_eq ?_)
    rw [hK₀]
    ring
  have hk4 : C₂ * ε ^ 4 * k0 ≤ C₂ * K₀ * ε * B3 + C₂ * C₅ * ε ^ q * T := by
    have h1 := mul_le_mul_of_nonneg_left hk (mul_nonneg hC₂ (pow_nonneg hε0.le 4))
    have h2 : ε ^ 4 * ε⁻¹ ^ 3 = ε := by
      field_simp
    have h3 : C₂ * ε ^ 4 * (K₀ * ε⁻¹ ^ 3 * B3 + C₅ * ε ^ q * T)
        = C₂ * K₀ * (ε ^ 4 * ε⁻¹ ^ 3) * B3 + C₂ * C₅ * (ε ^ 4 * ε ^ q) * T := by ring
    rw [h3, h2] at h1
    have h4 : ε ^ 4 * ε ^ q ≤ ε ^ q :=
      mul_le_of_le_one_left (pow_nonneg hε0.le q) (pow_le_one₀ hε0.le hε1)
    have h5 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4 (mul_nonneg hC₂ hC₅.le)) hT0
    linarith
  rw [hloc]
  refine hmain.trans ?_
  have m1 : (12 * 2 ^ L + C₂ * K₀) * (ε * B3) ≤ C * (ε * B3) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε0.le hB0)
    have := mul_nonneg hC₂ hC₅.le
    linarith
  have m2 : C₂ * C₅ * (ε ^ q * T) ≤ C * (ε ^ q * T) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hε0.le q) hT0)
    have := mul_nonneg hC₂ hK₀0
    linarith
  linear_combination hk4 + m1 + m2

end Forest
end ArwLongrange
