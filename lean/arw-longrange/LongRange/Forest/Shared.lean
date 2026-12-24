/-
The facts shared by the rows on the forest: the step law of a large odd torus satisfies the
hypotheses of the trees, and the shares of the trees add up to the mean number of reached sites, to
the mean number of deferred jumps and to `B(K)`.
-/
import LongRange.StageBFarCut
import LongRange.WalkShells
import LongRange.Forest.State
import LongRange.Forest.VDist
import LongRange.Model.TorusLawPiece

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB WalkShells

/-! ## The torus step -/

lemma weight_torus_zero {d N : ℕ} (α : ℝ) : torusWeight α (0 : Torus d N) = 0 := by
  have h : torusLift (0 : Torus d N) = 0 := funext fun i => by simp [torusLift]
  rw [torusWeight, h]
  simp [weight]

lemma weight_torus_neg {d N : ℕ} (α : ℝ) (x : Torus d N) :
    torusWeight α (-x) = torusWeight α x := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  have hne : ∀ y : Torus d N, y ≠ 0 → torusLift y ≠ 0 := by
    intro y hy h
    exact hy (funext fun i => (ZMod.valMinAbs_eq_zero _).1 (congrFun h i))
  have hn : euclNorm (torusLift (-x)) = euclNorm (torusLift x) := by
    unfold euclNorm torusLift
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (fun n : ℕ => (n : ℤ) ^ 2) (ZMod.natAbs_valMinAbs_neg (x i))
    simp only [Int.natAbs_sq] at h
    rw [Pi.neg_apply]
    exact_mod_cast h
  unfold torusWeight
  rw [weight_of_ne (hne _ (neg_ne_zero.2 hx)), weight_of_ne (hne _ hx), hn]

/-- The step law of a large odd torus satisfies the hypotheses of the trees. -/
theorem TorusStepFacts_holds : TorusStepFacts := by
  intro mass torus d hd D
  obtain ⟨-, c, C, hc, hcC, hm⟩ := mass d hd
  obtain ⟨hsize, hconv⟩ := torus mass d hd
  have hC : 0 < C := hc.trans_le hcC
  have hchoose : ∀ l : ℕ, ∃ B : ℝ, 0 < B ∧ (1 ≤ l → ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
      ∀ (N : ℕ) [NeZero N], Odd N → torusEps d N α ≤ 2 * eps d α →
        ∀ x : Torus d N,
          convPow (fun z : Torus d N => torusStep α z) l x ≤ B * eps d α ^ l) := by
    intro l
    by_cases hl : 1 ≤ l
    · obtain ⟨B, hB, h⟩ := hconv l hl
      exact ⟨B, hB, fun _ α hα N _ hodd hle x => ((h α hα N hodd hle).1 x).2⟩
    · exact ⟨1, one_pos, fun h => absurd h hl⟩
  choose B hB hBound using hchoose
  set Cw : ℝ := 1 + ∑ l ∈ Finset.range (D + 1), B l with hCw
  have hsum0 : 0 ≤ ∑ l ∈ Finset.range (D + 1), B l := Finset.sum_nonneg fun l _ => (hB l).le
  refine ⟨Cw, min (1 / 4) (1 / (2 * C)), by linarith, lt_min (by norm_num) (by positivity),
    min_le_left _ _, fun α hα => ?_⟩
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  obtain ⟨hlow, hup, -, -⟩ := hm α hα4
  have heps : 0 < eps d α := (mul_pos hc hα.1).trans_le hlow
  have hsmall : 2 * eps d α ≤ 1 := by
    have h1 : α * (2 * C) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (hα.2.trans (min_le_right _ _))
    nlinarith
  obtain ⟨N₀, hN₀⟩ := hsize α hα4
  refine ⟨max N₀ 2, fun N _ hN hodd => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN₀ N ((le_max_left _ _).trans hN) hodd
  have hε : 0 < torusEps d N α := heps.trans_le h1
  have hnn : ∀ x : Torus d N, 0 ≤ torusStep α x := fun x =>
    mul_nonneg hε.le (weight_nonneg _ _)
  have hle : ∀ x : Torus d N, torusStep α x ≤ torusEps d N α := fun x =>
    mul_le_of_le_one_right hε.le (weight_le_one hα.1 _)
  refine ⟨(le_max_right _ _).trans hN, hε, h1, h2,
    ⟨hnn, ?_, ?_, h3, fun x => by linarith [hle x], h2.trans hsmall, fun l hl hlD x => ?_⟩,
    hnn, ?_, hle⟩
  · show torusEps d N α * torusWeight α (0 : Torus d N) = 0
    rw [weight_torus_zero, mul_zero]
  · intro x
    show torusEps d N α * torusWeight α (-x) = torusEps d N α * torusWeight α x
    rw [weight_torus_neg]
  · have hBl : B l ≤ Cw := by
      have := Finset.single_le_sum (f := B) (fun i _ => (hB i).le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hlD))
      linarith
    refine (hBound l hl α hα4 N hodd h2 x).trans ?_
    exact mul_le_mul hBl (pow_le_pow_left₀ heps.le h1 l) (pow_nonneg heps.le l) (by linarith)
  · rw [← h3]
    exact hasSum_fintype _

/-! ## The sites of the finished trees -/

section Trees

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {H : ℕ}

omit [DecidableEq G] [Fintype G] in
private lemma newV_injOn {e : Epoch G} (h : Good H e.seen e.next e.tree) :
    Set.InjOn (fun i => e.root + posOf e.tree i) (newV e.next e.tree) := by
  intro i hi j hj hij
  have hpos : posOf e.tree i = posOf e.tree j := add_left_cancel hij
  rw [newV, Finset.coe_filter] at hi hj
  have hin := Finset.mem_range.1 hi.1
  have hjn := Finset.mem_range.1 hj.1
  rcases lt_trichotomy i j with hlt | heq | hlt
  · exact absurd hpos ((h.2.2.1 j hjn hj.2.1).1 hj.2.2 i hlt hi.2.1)
  · exact heq
  · exact absurd hpos.symm ((h.2.2.1 i hin hi.2.1).1 hi.2.2 j hlt hj.2.1)

/-- A tree has no site of the trees before it. -/
private lemma disjoint_before {σ : PState G} (hσ : GoodState H σ)
    {l₁ l₂ : List (Epoch G)} {e : Epoch G} (hl : allTrees σ = l₁ ++ e :: l₂) :
    Disjoint (sitesOf l₁) (treeSites e) := by
  have he : e ∈ allTrees σ := by rw [hl]; exact List.mem_append_right _ List.mem_cons_self
  exact Finset.disjoint_right.2 fun _ hy =>
    notMem_earlier (hσ.2.1 l₁ l₂ e hl).2 (hσ.2.2.1 e he).2.2 hy

omit [Fintype G] in
private lemma mem_treeSites_of_newV {e : Epoch G} {n i : ℕ} (hn : e.next = n)
    (hi : i ∈ newV n e.tree) : e.root + posOf e.tree i ∈ treeSites e := by
  rw [newV, Finset.mem_filter, Finset.mem_range, ← hn] at hi
  exact mem_treeSites.2 ⟨i, hi.1, hi.2.1, rfl⟩

omit [Fintype G] in
private lemma mem_of_mem_sitesOf {l : List (Epoch G)} {e : Epoch G} (he : e ∈ l) {x : G}
    (hx : x ∈ treeSites e) : x ∈ sitesOf l :=
  mem_sitesOf.2 ⟨e, he, hx⟩

/-- A site is in at most one finished tree. -/
private lemma tree_unique {σ : PState G} (hσ : GoodState H σ) {e f : Epoch G} (he : e ∈ σ.done)
    (hf : f ∈ σ.done) {x : G} (hxe : x ∈ treeSites e) (hxf : x ∈ treeSites f) : e = f := by
  by_contra hne
  have hpw : σ.done.Pairwise fun a b => Disjoint (treeSites a) (treeSites b) := by
    rw [List.pairwise_iff_forall_sublist]
    intro a b hab
    obtain ⟨r₁, r₂, hr, ha, hb⟩ := List.cons_sublist_iff.1 hab
    obtain ⟨s, t, hst⟩ := List.append_of_mem (List.singleton_sublist.1 hb)
    have hl : allTrees σ = (r₁ ++ s) ++ b :: (t ++ σ.cur.toList) := by
      rw [allTrees, hr, hst]; simp
    exact Finset.disjoint_of_subset_left
      (fun x hx => mem_of_mem_sitesOf (List.mem_append_left _ ha) hx) (disjoint_before hσ hl)
  have : Std.Symm fun a b : Epoch G => Disjoint (treeSites a) (treeSites b) :=
    ⟨fun _ _ h => h.symm⟩
  exact Finset.disjoint_left.1 (hpw.forall he hf hne) hxe hxf

private lemma near_sites {L : ℕ} {σ : PState G} (hσ : GoodState H σ) {x y : G}
    (h : Near H L σ x y) : ∃ f ∈ σ.done, x ∈ treeSites f ∧ y ∈ treeSites f := by
  obtain ⟨f, hf, i, hi, j, hj, hx, hy, -⟩ := h
  have hn := hσ.2.2.2.1 f hf
  exact ⟨f, hf, hx ▸ mem_treeSites_of_newV hn hi, hy ▸ mem_treeSites_of_newV hn hj⟩

/-- **The far pairs, tree by tree**: a pair in two trees is counted twice from the later one. -/
lemma farPairs_eq_sum {σ : PState G} (hσ : GoodState H σ) (hcur : σ.cur = none)
    (K : G → ℝ) (hK : ∀ x, K (-x) = K x) (L : ℕ) :
    farPairs H L K σ = (σ.done.map fun e =>
      ∑ z ∈ newV (numBound H (Fintype.card G)) e.tree,
        (2 * ∑ x ∈ e.seen, K (x - posOf e.tree z)
          + ∑ x ∈ (newV (numBound H (Fintype.card G)) e.tree).filter (fun x => L < vdist x z),
              K (posOf e.tree x - posOf e.tree z))).sum := by
  classical
  have hall : allTrees σ = σ.done := by simp [allTrees, hcur]
  set w : G → G → ℝ := fun x y => if x ≠ y ∧ ¬ Near H L σ x y then K (x - y) else 0 with hw
  have hsym : ∀ x y : G, Near H L σ x y → Near H L σ y x := by
    rintro x y ⟨f, hf, i, hi, j, hj, hx, hy, hd⟩
    refine ⟨f, hf, j, hj, i, hi, hy, hx, ?_⟩
    rwa [vdist_comm]
  have hwsym : ∀ x y : G, w x y = w y x := by
    intro x y
    have h1 : K (x - y) = K (y - x) := by rw [← hK, neg_sub]
    have h2 : Near H L σ x y ↔ Near H L σ y x := ⟨hsym x y, hsym y x⟩
    simp only [hw, ne_comm (a := x), h2, h1]
  have key : ∀ l₁ l₂ : List (Epoch G), σ.done = l₁ ++ l₂ →
      ∑ x ∈ sitesOf l₁, ∑ y ∈ sitesOf l₁, w x y = (l₁.map fun e =>
        ∑ z ∈ newV (numBound H (Fintype.card G)) e.tree,
          (2 * ∑ x ∈ e.seen, K (x - posOf e.tree z)
            + ∑ x ∈ (newV (numBound H (Fintype.card G)) e.tree).filter (fun x => L < vdist x z),
                K (posOf e.tree x - posOf e.tree z))).sum := by
    intro l₁
    induction l₁ using List.reverseRecOn with
    | nil => intro l₂ _; simp [sitesOf]
    | append_singleton l e ih =>
      intro l₂ hl
      have hl' : σ.done = l ++ e :: l₂ := by rw [hl]; simp
      have he : e ∈ σ.done := by rw [hl']; exact List.mem_append_right _ List.mem_cons_self
      have hsplit : allTrees σ = l ++ e :: l₂ := hall.trans hl'
      have hdis := disjoint_before hσ hsplit
      have hgood : Good H e.seen e.next e.tree := (hσ.2.2.1 e (hall ▸ he)).2.2
      have hnext := hσ.2.2.2.1 e he
      have hS : sitesOf (l ++ [e]) = sitesOf l ∪ treeSites e := by
        rw [sitesOf_concat]
      have hcross : ∀ x ∈ sitesOf l, ∀ y ∈ treeSites e, w x y = K (x - y) := by
        intro x hx y hy
        refine ite_eq_left ⟨fun h => Finset.disjoint_left.1 hdis hx (h ▸ hy), fun h => ?_⟩
        obtain ⟨f, hf, hxf, hyf⟩ := near_sites hσ h
        rw [tree_unique hσ hf he hyf hy] at hxf
        exact Finset.disjoint_left.1 hdis hx hxf
      have htree : ∀ i ∈ newV e.next e.tree, ∀ z ∈ newV e.next e.tree,
          w (e.root + posOf e.tree i) (e.root + posOf e.tree z)
            = if L < vdist i z then K (posOf e.tree i - posOf e.tree z) else 0 := by
        intro i hi z hz
        have hinj := newV_injOn hgood
        have hmem : ∀ k ∈ newV e.next e.tree, e.root + posOf e.tree k ∈ treeSites e :=
          fun k hk => mem_treeSites_of_newV rfl hk
        have hnear : Near H L σ (e.root + posOf e.tree i) (e.root + posOf e.tree z)
            ↔ vdist i z ≤ L := by
          constructor
          · intro h
            obtain ⟨f, hf, hxf, -⟩ := near_sites hσ h
            obtain ⟨g, hg, i', hi', z', hz', hx, hy, hd⟩ := h
            have hgf : g = e := by
              refine tree_unique hσ hg he ?_ (hmem i hi)
              rw [← hx]
              exact mem_treeSites_of_newV (hσ.2.2.2.1 g hg) hi'
            subst hgf
            rw [← hnext] at hi' hz'
            rwa [hinj hi' hi hx, hinj hz' hz hy] at hd
          · intro h
            exact ⟨e, he, i, hnext ▸ hi, z, hnext ▸ hz, rfl, rfl, h⟩
        by_cases hd : L < vdist i z
        · rw [ite_eq_left hd]
          have hne : e.root + posOf e.tree i ≠ e.root + posOf e.tree z := by
            intro h
            have hiz : i = z := hinj hi hz h
            rw [hiz, vdist_self] at hd
            exact Nat.not_lt_zero _ hd
          show (if _ then _ else _) = _
          rw [ite_eq_left ⟨hne, fun h => not_lt.2 (hnear.1 h) hd⟩, add_sub_add_left_eq_sub]
        · rw [ite_eq_right hd]
          exact ite_eq_right fun h => h.2 (hnear.2 (not_lt.1 hd))
      rw [List.map_append, List.sum_append, ← ih (e :: l₂) hl', hS]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [Finset.sum_union hdis]
      simp only [Finset.sum_union hdis, Finset.sum_add_distrib]
      have hc : ∑ x ∈ treeSites e, ∑ y ∈ sitesOf l, w x y
          = ∑ x ∈ sitesOf l, ∑ y ∈ treeSites e, w x y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hwsym _ _
      have hA : ∑ x ∈ sitesOf l, ∑ y ∈ treeSites e, w x y
          = ∑ z ∈ newV e.next e.tree, ∑ x ∈ e.seen, K (x - posOf e.tree z) := by
        rw [Finset.sum_comm, sum_treeSites hgood]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [(hσ.2.1 l l₂ e hsplit).2,
          Finset.sum_image fun a _ b _ h => sub_left_injective h]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hcross x hx _ (mem_treeSites_of_newV rfl hz), sub_sub]
      have hB : ∑ x ∈ treeSites e, ∑ y ∈ treeSites e, w x y
          = ∑ z ∈ newV e.next e.tree, ∑ x ∈ (newV e.next e.tree).filter (fun x => L < vdist x z),
              K (posOf e.tree x - posOf e.tree z) := by
        rw [Finset.sum_comm, sum_treeSites hgood]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [sum_treeSites hgood, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i hi => htree i hi z hz
      rw [hc, hA, hB, ← hnext, ← Finset.mul_sum]
      ring
  have h := key σ.done [] (by simp)
  have hused : σ.used = sitesOf σ.done := hall ▸ hσ.1
  rw [← hused] at h
  exact h

end Trees

/-! ## The sums over the trees -/

/-- The mean number of reached sites, of deferred jumps, and `B(K)`, as sums over the trees. -/
theorem TreeSumFacts_holds : TreeSumFacts := by
  intro good new link markov meas d N _ lam α r p hmod H hH β total
  classical
  have hmod' := hmod
  obtain ⟨hd, hN, hlam, hα, hr, hp⟩ := hmod'
  have : IsProbabilityMeasure (torusLaw d N lam α r p) :=
    (TorusLawPiece_holds d N lam α r p hd hN hlam hα hr ⟨hp.1, hp.2.le⟩).2
  have hG : ∀ ω, GoodState H (proc H β ω) := by
    intro ω
    unfold proc final
    split
    · exact good (Torus d N) H (torusMoves ω) ω.1 β _
    · exact good (Torus d N) H (torusMoves ω) ω.1 β 0
  have hlink := link d N lam α r p hmod H hH β
  refine ⟨?_, ?_, fun K hK L => ?_⟩
  · have hm := markov d N lam α r p hmod H hH β
      (fun _ T => ((newV (numBound H (Fintype.card (Torus d N))) T).card : ℝ)) (fun _ _ _ _ => 0)
    refine hm.symm.trans ?_
    have h1 : (fun ω => ((proc H β ω).done.map fun e =>
          ((newV (numBound H (Fintype.card (Torus d N))) e.tree).card : ℝ)
            + (e.blocked.map fun _ => (0 : ℝ)).sum).sum)
        =ᵐ[torusLaw d N lam α r p] fun ω => ∑ v : Torus d N,
          Set.indicator {ω | v ∈ (proc H β ω).used} (fun _ => (1 : ℝ)) ω := by
      filter_upwards [hlink] with ω hω
      have hcur : (proc H β ω).cur = none := by
        have := hω.1.1
        rwa [Option.isNone_iff_eq_none] at this
      have h2 := (new (Torus d N) H _ (hG ω)).2.1 fun _ => 1
      rw [show allTrees (proc H β ω) = (proc H β ω).done by simp [allTrees, hcur]] at h2
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_ite_mem, Finset.univ_inter, h2]
      refine congrArg List.sum (List.map_congr_left fun e he => ?_)
      rw [(hG ω).2.2.2.1 e he]
      simp
    have hnull : ∀ v : Torus d N,
        NullMeasurableSet {ω | v ∈ (proc H β ω).used} (torusLaw d N lam α r p) := by
      intro v
      have hF := (meas d N lam α r p hmod H hH β
        fun σ => if v ∈ σ.used then 1 else 0).aemeasurable
      have h3 := hF.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ))
      have h4 : {ω | v ∈ (proc H β ω).used}
          = (fun ω => if v ∈ (proc H β ω).used then (1 : ℝ) else 0) ⁻¹' {1} := by
        ext ω
        simp
      rw [h4]
      exact h3
    rw [integral_congr_ae h1, integral_finsetSum _ fun v _ =>
      (integrable_const (1 : ℝ)).indicator₀ (hnull v)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_indicator₀ (hnull v), setIntegral_const, smul_eq_mul, mul_one, StageB.reachProb]
    refine measureReal_congr ?_
    filter_upwards [hlink] with ω hω
    refine propext ?_
    show v ∈ (proc H β ω).used ↔ ∀ u ∈ ({v} : Finset (Torus d N)), u ∈ visitedSites _ _ _
    simp only [Finset.mem_singleton, forall_eq]
    rw [hω.2.2]
    exact Finset.mem_coe.symm
  · have hm := markov d N lam α r p hmod H hH β (fun _ _ => 0) (fun _ _ _ _ => 1)
    refine hm.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
    simp [deferredCount]
  · have hm := markov d N lam α r p hmod H hH β
      (fun E T => ∑ z ∈ newV (numBound H (Fintype.card (Torus d N))) T,
        (2 * ∑ x ∈ E, K (x - posOf T z)
          + ∑ x ∈ (newV (numBound H (Fintype.card (Torus d N))) T).filter (fun x => L < vdist x z),
              K (posOf T x - posOf T z))) (fun _ _ _ _ => 0)
    refine hm.symm.trans (integral_congr_ae ?_)
    filter_upwards [hlink] with ω hω
    have hcur : (proc H β ω).cur = none := by
      have := hω.1.1
      rwa [Option.isNone_iff_eq_none] at this
    rw [farPairs_eq_sum (hG ω) hcur K hK L]
    simp

end Forest
end ArwLongrange
