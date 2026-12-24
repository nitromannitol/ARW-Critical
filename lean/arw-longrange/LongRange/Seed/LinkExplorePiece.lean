/-
`LinkExplorePiece`: the numbers of processed words of the exploration with omitted steps have the
law of the numbers of vertices of the tree with lookback.
-/
import LongRange.Seed.LinkExploreWalk

open MeasureTheory Filter ArwMonotonicity ArwLongrange.TreeMark ArwLongrange.TreeVisits
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB
namespace Link

variable {d h : ℕ} {K : Set (Site d)}

/-- A step is retained with the probability of `K`, and then it has the law conditioned on `K`. -/
lemma thins_condStep {α δ : ℝ} (hP : IsStepLaw (fun x : Site d => stepP α x) δ)
    (hK : 0 < (stepLaw d α).real K) (hc : Weights (condStep α K)) :
    Thins d α K ((stepLaw d α).real K) (condStep α K) := by
  classical
  intro A b B hA
  set p := (stepLaw d α).real K with hp
  have hmul : ∀ y, p * condStep α K y = if y ∈ K then stepP α y else 0 := by
    intro y
    unfold condStep
    split_ifs
    · rw [← hp, mul_div_cancel₀ _ hK.ne']
    · exact mul_zero p
  have hbound : ∀ y : Site d, ‖if y ∈ K then A y else b‖ ≤ B + |b| := by
    intro y
    have hB : 0 ≤ B := (abs_nonneg _).trans (hA y)
    split_ifs
    · exact (hA y).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact le_add_of_nonneg_left hB
  rw [integral_stepLaw hP.1 hP.2.1 hbound]
  have e : ∀ y : Site d, stepP α y * (if y ∈ K then A y else b)
      = p * (condStep α K y * A y) + b * (stepP α y - p * condStep α K y) := by
    intro y
    rw [← mul_assoc, hmul]
    split_ifs <;> ring
  have s1 := (summable_weighted hc hA).hasSum.mul_left p
  have s2 := (hP.2.1.sub (hc.sum.mul_left p)).mul_left b
  simp only [e]
  rw [(s1.add s2).tsum_eq]
  ring

lemma cnt_le (done : List (Visit d)) (n : ℕ) : cnt done n ≤ 2 ^ n := by
  unfold cnt
  have : (done.map Visit.addr).toFinset.filter (fun w => w.length = n)
      ⊆ (Finset.univ : Finset (Fin n → Fin 2)).image List.ofFn := by
    intro w hw
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_image.2 ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩
  exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))

/-- A function of the numbers at the depths below `N` is bounded on the numbers of words. -/
lemma bounded_cnt (N : ℕ) (F : (ℕ → ℕ) → ℝ)
    (hF : ∀ a a' : ℕ → ℕ, (∀ n < N, a n = a' n) → F a = F a') :
    ∃ B, ∀ done : List (Visit d), |F (cnt done)| ≤ B := by
  set ext : ((i : Fin N) → Fin (2 ^ (i : ℕ) + 1)) → ℕ → ℕ :=
    fun a n => if hn : n < N then (a ⟨n, hn⟩ : ℕ) else 0 with hext
  refine ⟨∑ a, |F (ext a)|, fun done => ?_⟩
  set a : (i : Fin N) → Fin (2 ^ (i : ℕ) + 1) :=
    fun i => ⟨cnt done i, Nat.lt_succ_of_le (cnt_le done i)⟩ with ha
  have e : F (cnt done) = F (ext a) := hF _ _ fun n hn => by simp [hext, ha, hn]
  rw [e]
  exact Finset.single_le_sum (f := fun a => |F (ext a)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ a)

/-- The numbers of processed words reach the level counts. -/
lemma eventually_cnt (ω : List (Fin 2) → Mark d) (n : ℕ) :
    ∀ᶠ S in atTop, cnt (after K h S ω).1 n = levelCount K h ω n := by
  set A : ℕ → Set (Fin n → Fin 2) :=
    fun S => {w | ∃ v ∈ (after K h S ω).1, v.addr = List.ofFn w} with hA
  have mono : Monotone fun S => {v | v ∈ (after K h S ω).1} := by
    refine monotone_nat_of_le_succ fun S v hv => ?_
    change v ∈ (after K h (S + 1) ω).1
    change v ∈ (after K h S ω).1 at hv
    rw [after_succ]
    generalize after K h S ω = σ at hv ⊢
    obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := σ
    · rwa [exploreKeep_nil]
    · rw [exploreKeep_cons]
      exact List.mem_cons_of_mem _ hv
  have hcnt : ∀ S, cnt (after K h S ω).1 n = (A S).ncard := by
    intro S
    have e : ((after K h S ω).1.map Visit.addr).toFinset.filter (fun w => w.length = n)
        = ((A S).toFinite.toFinset).image List.ofFn := by
      ext w
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Finset.mem_image,
        Set.Finite.mem_toFinset, hA, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v.addr.get, ⟨v, hv, (List.ofFn_get _).symm⟩, List.ofFn_get _⟩
      · rintro ⟨u, ⟨v, hv, e⟩, rfl⟩
        exact ⟨⟨v, hv, e⟩, List.length_ofFn⟩
    unfold cnt
    rw [e, Finset.card_image_of_injective _ List.ofFn_injective,
      Set.ncard_eq_toFinset_card _ (A S).toFinite]
  set L : Set (Fin n → Fin 2) :=
    {w | ∃ S : ℕ, ∃ v ∈ (after K h S ω).1, v.addr = List.ofFn w} with hL
  have all : ∀ᶠ S in atTop, ∀ w ∈ L, w ∈ A S := by
    refine (eventually_all_finite L.toFinite).2 fun w hw => ?_
    obtain ⟨S0, v, hv, e⟩ := hw
    filter_upwards [eventually_ge_atTop S0] with S hS
    exact ⟨v, mono hS hv, e⟩
  filter_upwards [all] with S hS
  have e : A S = L := Set.Subset.antisymm (fun w hw => ⟨S, hw⟩) hS
  rw [hcnt, e]
  rfl

lemma tracks_blank : Tracks (fun _ => blank : ℕ → TCell (Site d)) (fun _ => []) 1 := by
  have one : ∀ j, Present (fun _ => blank : ℕ → TCell (Site d)) j → j < 2 * 1 → j = 1 :=
    fun j hj h2 => by
      have := hj.1
      omega
  refine ⟨fun j hj h2 => ?_, fun i j hi hj h2 h3 => ?_⟩
  · rw [one j hj h2, addr_one]
  · rw [one i hi h2, one j hj h3]
    exact iff_of_true (List.prefix_refl _) (List.prefix_refl _)

end Link

open Link in
theorem LinkExplorePiece_holds : LinkExplorePiece := by
  intro d _ h _ lam α r δ hlam hr hP K hK N hN F hF
  have g : Good d lam α r := ⟨hlam, hr.1, hr.2, hP.1, hP.2.1⟩
  have hc : Weights (condStep α K) :=
    ⟨(condStep_isStepLaw hP hK).1.1, (condStep_isStepLaw hP hK).1.2.1⟩
  have ht := thins_condStep hP hK hc
  have hprob := Short.StepLawFacts.prob (d := d) α hP.1 hP.2.1
  have := prob_markLaw g
  obtain ⟨B, hB⟩ := bounded_cnt (d := d) N F hF
  set p := (stepLaw d α).real K with hp
  set c := condStep α K with hcdef
  set G : ℕ → (List (Fin 2) → Mark d) → ℝ :=
    fun S ω => F (cnt (after K h S (rootZero ω)).1) with hG
  have lim : Tendsto (fun S => ∫ ω, G S ω ∂markLaw d lam α r) atTop
      (𝓝 (∫ ω, F (levelCount K h (rootZero ω)) ∂markLaw d lam α r)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun S => ?_)
      (integrable_const B) (fun S => ae_of_all _ fun ω => hB _) (ae_of_all _ fun ω => ?_)
    · exact ((measurable_after S fun τ => F (cnt τ.1)).comp
        measurable_rootZero).aestronglyMeasurable
    · refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ S in atTop, ∀ n ∈ Finset.range N,
          cnt (after K h S (rootZero ω)).1 n = levelCount K h (rootZero ω) n :=
        (eventually_all_finset _).2 fun n _ => eventually_cnt (rootZero ω) n
      filter_upwards [this] with S hS
      exact hF _ _ fun n hn => (hS n (Finset.mem_range.2 hn)).symm
  have value : ∀ T, 2 ^ N ≤ T → ∫ ω, G (T + 1) ω ∂markLaw d lam α r
      = treeMean c (sOf lam) r p h (some false) N (fun t => F (lvl t)) := by
    intro T hT
    set W : Bool → Fin 3 → ℝ := fun b j =>
      visitsBack c (sOf lam) r p h (List.range' 2 (2 ^ N - 2)) (fun t => F (lvl t))
        (Function.update (fun _ => blank) 1 ⟨0, b, true, j⟩) with hW
    set Φ : Bool → ℝ := fun b => keptSum p (1 - b.toNat) fun k =>
      V K h lam α r c (fun done => F (cnt done)) T [⟨[], 0, b⟩] (born [] 0 k) with hΦ
    have first : ∫ ω, G (T + 1) ω ∂markLaw d lam α r = ∑ b, bern (sOf lam) b * Φ b := by
      have hs := V_succ (K := K) (h := h) g ht hc hprob (G := fun done => F (cnt done)) hB T
        [] [] 0 [] (by simp) (fun u => (false, u.2)) (measurable_const.prodMk measurable_snd)
        [] rfl
      have e : ∀ u : Mark d, 1 + (memBit h [] [] (0 : Site d) false).toNat - u.2.1.toNat
          = 1 - u.2.1.toNat := fun u => by simp [memBit]
      simp only [e, List.nil_append] at hs
      refine hs.trans ((integral_mark_bits g fun _ b => Φ b).trans ?_)
      have : ∑ a, bern r a = 1 := by simp [bern]
      rw [← Finset.sum_mul, this, one_mul]
    have val : ∀ b : Bool, Φ b = ∑ j : Fin 3, binw p (1 - b.toNat) j * W b j := by
      intro b
      have hn : 1 - b.toNat ≤ 2 := by omega
      refine keptSum_length hn (W b) _ fun k hk j hkj => ?_
      have hks : k.Sublist (List.range 2) := hk.trans (List.range_sublist.2 hn)
      have h2 : 2 ≤ 2 ^ N := Nat.le_self_pow (by omega) 2
      set t0 : ℕ → TCell (Site d) := fun _ => blank with ht0
      have hm : Present t0 1 := TreeVisits.present_one t0
      have pos : posOf t0 (1 / 2) + 0 = 0 := by
        rw [add_zero]
        exact Finset.sum_eq_zero fun _ _ => rfl
      have hz : (1 : ℕ) = 1 → (0 : Site d) = 0 := fun _ => rfl
      have done1 := done_step (e := fun _ => []) (k := k) (b := b) (nf := true) (kk := j) hm hz
      have pend1 := pend_step (e := fun _ => []) (b := b) (nf := true) hm hz hkj.symm hks
      rw [pos] at done1 pend1
      have w := walk (K := K) (h := h) g ht hc hprob N F hF hB (2 ^ N - 2) 2
        (Function.update t0 1 ⟨0, b, true, j⟩) (newE (fun _ => []) 1 k) (by omega) le_rfl
        (tracks_step tracks_blank hm hkj.symm hks) T (by omega)
      have d0 : doneT t0 (fun _ => []) 1 = [] := rfl
      have p0 : pendT t0 (fun _ => []) (1 + 1) (1 - 1) = [] := rfl
      rw [d0] at done1
      rw [p0, List.nil_append] at pend1
      rw [show doneT (Function.update t0 1 ⟨0, b, true, j⟩) (newE (fun _ => []) 1 k) 2
          = [⟨[], 0, b⟩] from done1,
        show pendT (Function.update t0 1 ⟨0, b, true, j⟩) (newE (fun _ => []) 1 k) 2 2
          = born [] 0 k from pend1] at w
      exact w
    rw [first]
    change _ = emitSum (sOf lam) p false W
    simp only [val, emitSum, Finset.mul_sum, mul_assoc, Bool.toNat_false, add_zero,
      RCLike.ofReal_real_eq_id, id_eq]
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (2 ^ N + 1)] with S hS
  have h1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  obtain ⟨T, rfl⟩ : ∃ T, S = T + 1 := ⟨S - 1, by omega⟩
  exact (value T (by omega)).symm

end StageB
end ArwLongrange
