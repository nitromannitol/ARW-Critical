/-
A18: each coefficient per site of the large cubes tends to a polynomial in `d` (driven.tex,
l.327-331), from the support of `kappa` (A14), its invariance (A15), the decomposition over edge
sets (A16) and the count of copies of a digraph (A17).

The edge sets are not sorted by isomorphism type: every strongly connected `E` on `k` vertices is
the image of exactly `k!` pairs made of a digraph on `Fin k` and an injective map.
-/
import HighDim.Pieces
import HighDim.Shared

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped Topology Classical

namespace ArwHighDim

namespace PolyAux

/-! ### Degree zero -/

lemma mcoef_zero (hT : TiltIdentity) {lam : ℝ} (hlam : 0 < lam) (d : ℕ) (A : Finset (Site d)) :
    mcoef d lam A 0 = lam / (1 + lam) * A.card := by
  unfold mcoef
  simp only [coef_zero, zero_smul]
  rw [meanW_zero hT hlam, Fintype.card_coe]

/-! ### Degree at least one -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The digraphs on `Fin k` which are summed. -/
noncomputable def tpl (n k : ℕ) : Finset (Finset (Fin k × Fin k)) :=
  Finset.univ.filter fun F => F.Nonempty ∧ OffDiag F ∧ StrongE F ∧ verts F = Finset.univ ∧
    F.card ≤ n

/-- The edge sets inside `A` which are summed, with `k` vertices. -/
noncomputable def good (A : Finset (V × V)) (n k : ℕ) : Finset (Finset (V × V)) :=
  ((A.powerset).filter fun E => E.Nonempty ∧ StrongE E ∧ E.card ≤ n).filter
    fun E => (verts E).card = k

/-- The injective maps which keep `F` inside `A`. -/
noncomputable def maps {k : ℕ} (A : Finset (V × V)) (F : Finset (Fin k × Fin k)) :
    Finset (Fin k → V) :=
  Finset.univ.filter fun f => Function.Injective f ∧ ∀ e ∈ F, (f e.1, f e.2) ∈ A

omit [Fintype V] in
lemma card_verts_le {E : Finset (V × V)} (hod : OffDiag E) (hs : StrongE E) :
    (verts E).card ≤ E.card := by
  have : verts E ⊆ E.image Prod.fst := by
    intro a ha
    have key : ∀ c ∈ verts E, c ≠ a → a ∈ E.image Prod.fst := by
      intro c hc hca
      rcases Relation.ReflTransGen.cases_head (hs a ha c hc) with h | ⟨x, hx, _⟩
      · exact absurd h.symm hca
      · exact Finset.mem_image.2 ⟨(a, x), hx, rfl⟩
    rcases Finset.mem_union.1 ha with h | h
    · exact h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
      exact key e.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)) (hod e he)
  exact (Finset.card_le_card this).trans Finset.card_image_le

omit [Fintype V] in
lemma mem_verts_fst {E : Finset (V × V)} {e : V × V} (h : e ∈ E) : e.1 ∈ verts E :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

omit [Fintype V] in
lemma mem_verts_snd {E : Finset (V × V)} {e : V × V} (h : e ∈ E) : e.2 ∈ verts E :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

omit [Fintype V] in
lemma verts_image {W : Type} [DecidableEq W] (f : V → W) (E : Finset (V × V)) :
    verts (E.image (Prod.map f f)) = (verts E).image f := by
  unfold verts
  rw [Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image,
    Finset.image_image]
  rfl

/-- Each edge set with `k` vertices is hit `k!` times: the sum of a function on edge sets which is
invariant under embeddings, over the digraphs on `Fin k` and their embeddings. -/
lemma sum_good (A : Finset (V × V)) (hA : ∀ e ∈ A, e.1 ≠ e.2) (n k : ℕ)
    (φ : Finset (V × V) → ℝ) (ψ : Finset (Fin k × Fin k) → ℝ)
    (hφ : ∀ f : Fin k → V, Function.Injective f → ∀ F ∈ tpl n k,
      φ (F.image (Prod.map f f)) = ψ F) :
    (k.factorial : ℝ) * ∑ E ∈ good A n k, φ E
      = ∑ F ∈ tpl n k, ((maps A F).card : ℝ) * ψ F := by
  set S := (tpl n k).sigma fun F => maps A F with hS
  set Φ : (Σ _ : Finset (Fin k × Fin k), (Fin k → V)) → Finset (V × V) :=
    fun p => p.1.image (Prod.map p.2 p.2) with hΦ
  -- the sum over the pairs, by the digraph
  have h1 : ∑ p ∈ S, φ (Φ p) = ∑ F ∈ tpl n k, ((maps A F).card : ℝ) * ψ F := by
    rw [hS, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun f hf => hφ f (Finset.mem_filter.1 hf).2.1 F hF
  -- a pair lands in `good`
  have hmaps : ∀ p ∈ S, Φ p ∈ good A n k := by
    rintro ⟨F, f⟩ hp
    obtain ⟨hF, hf⟩ := Finset.mem_sigma.1 hp
    obtain ⟨_, hne, hod, hst, hv, hc⟩ := Finset.mem_filter.1 hF
    obtain ⟨_, hinj, hAd⟩ := Finset.mem_filter.1 hf
    have hverts : verts (Φ ⟨F, f⟩) = Finset.univ.image f := by
      rw [hΦ, verts_image, hv]
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
      exact hAd e' he'
    · exact hne.image _
    · intro a ha b hb
      rw [hverts] at ha hb
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.1 hb
      have ha' : a' ∈ verts F := by rw [hv]; exact Finset.mem_univ _
      have hb' : b' ∈ verts F := by rw [hv]; exact Finset.mem_univ _
      refine Relation.ReflTransGen.lift f (fun u v huv => ?_) _ _ (hst a' ha' b' hb')
      exact Finset.mem_image.2 ⟨(u, v), huv, rfl⟩
    · exact Finset.card_image_le.trans hc
    · rw [hverts, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  -- the fibres
  have hfib : ∀ E ∈ good A n k, (S.filter fun p => Φ p = E).card = k.factorial := by
    intro E hE
    obtain ⟨hE1, hk⟩ := Finset.mem_filter.1 hE
    obtain ⟨hEA, hne, hst, hc⟩ := Finset.mem_filter.1 hE1
    rw [Finset.mem_powerset] at hEA
    have hod : OffDiag E := fun e he => hA e (hEA he)
    set pull : (Fin k → V) → Finset (Fin k × Fin k) :=
      fun f => Finset.univ.filter fun e => (f e.1, f e.2) ∈ E with hpull
    have hcard : Fintype.card (Fin k ≃ verts E) = k.factorial := by
      have e0 : Fin k ≃ verts E := Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_coe, hk])
      rw [Fintype.card_equiv e0, Fintype.card_fin]
    rw [← hcard, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun g _ => ⟨pull fun a => (g a : V), fun a => (g a : V)⟩) ?_ ?_ ?_
    · intro g _
      set f : Fin k → V := fun a => (g a : V) with hf
      have hinj : Function.Injective f := fun a b h => g.injective (Subtype.ext h)
      have hsurj : ∀ v ∈ verts E, ∃ a, f a = v := fun v hv =>
        ⟨g.symm ⟨v, hv⟩, by simp [hf]⟩
      have himg : (pull f).image (Prod.map f f) = E := by
        ext e
        simp only [Finset.mem_image, hpull, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨e', he', rfl⟩
          exact he'
        · intro he
          obtain ⟨a, ha⟩ := hsurj e.1 (mem_verts_fst he)
          obtain ⟨b, hb⟩ := hsurj e.2 (mem_verts_snd he)
          refine ⟨(a, b), ?_, ?_⟩
          · show (f a, f b) ∈ E
            rwa [ha, hb]
          · exact Prod.ext ha hb
      have hmem : ∀ e, e ∈ pull f ↔ (f e.1, f e.2) ∈ E := fun e => by
        simp [hpull]
      have hv : verts (pull f) = Finset.univ := by
        refine Finset.eq_univ_of_forall fun a => ?_
        have ha : f a ∈ verts E := (g a).2
        rw [← himg, verts_image] at ha
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 ha
        rwa [hinj hba] at hb
      refine Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_univ _, ?_, ?_, ?_, hv, ?_⟩, Finset.mem_filter.2
        ⟨Finset.mem_univ _, hinj, fun e he => hEA ((hmem e).1 he)⟩⟩, himg⟩
      · obtain ⟨e, he⟩ := hne
        rw [← himg] at he
        obtain ⟨e', he', _⟩ := Finset.mem_image.1 he
        exact ⟨e', he'⟩
      · intro e he h
        exact hod _ ((hmem e).1 he) (congrArg f h)
      · intro a _ b _
        have : Nonempty (Fin k) := ⟨a⟩
        have hinv : ∀ v ∈ verts E, f (Function.invFun f v) = v := fun v hv =>
          Function.invFun_eq (hsurj v hv)
        have h := Relation.ReflTransGen.lift (p := fun u v => (u, v) ∈ pull f)
          (Function.invFun f) (fun u v huv => by
            show (Function.invFun f u, Function.invFun f v) ∈ pull f
            rw [hmem, hinv u (mem_verts_fst huv), hinv v (mem_verts_snd huv)]
            exact huv) _ _ (hst (f a) (g a).2 (f b) (g b).2)
        simpa only [Function.onFun, Function.leftInverse_invFun hinj a,
          Function.leftInverse_invFun hinj b] using h
      · have : ((pull f).image (Prod.map f f)).card = (pull f).card :=
          Finset.card_image_of_injective _ (hinj.prodMap hinj)
        rw [← this, himg]
        exact hc
    · intro g _ g' _ h
      have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      exact Equiv.ext fun a => Subtype.ext (congrFun h2 a)
    · rintro ⟨F, f⟩ hp
      obtain ⟨hp, hΦE⟩ := Finset.mem_filter.1 hp
      obtain ⟨hF, hf⟩ := Finset.mem_sigma.1 hp
      obtain ⟨_, _, _, _, hv, _⟩ := Finset.mem_filter.1 hF
      obtain ⟨_, hinj, _⟩ := Finset.mem_filter.1 hf
      have hverts : verts E = Finset.univ.image f := by
        rw [← hΦE, hΦ, verts_image, hv]
      have hmem : ∀ a, f a ∈ verts E := fun a => by
        rw [hverts]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      set g0 : Fin k → verts E := fun a => ⟨f a, hmem a⟩ with hg0
      have hbij : Function.Bijective g0 := by
        refine (Fintype.bijective_iff_injective_and_card g0).2 ⟨fun a b h => ?_, ?_⟩
        · exact hinj (congrArg Subtype.val h)
        · rw [Fintype.card_fin, Fintype.card_coe, hk]
      refine ⟨Equiv.ofBijective g0 hbij, Finset.mem_univ _, ?_⟩
      have hF' : pull f = F := by
        ext e
        simp only [hpull, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hΦE]
        exact (hinj.prodMap hinj).mem_finset_image (a := e)
      show (⟨pull f, f⟩ : Σ _ : Finset (Fin k × Fin k), (Fin k → V)) = ⟨F, f⟩
      rw [hF']
  rw [← h1, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E hE => ?_
  rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2], Finset.sum_const,
    hfib E hE, nsmul_eq_mul]

end PolyAux

open PolyAux in
theorem PolyFrom_holds : PolyFrom := by
  intro hSup hInv hDec hEmb hT hViol hFac hBon hOne hExp hDep hCond hLog hTiny lam hlam n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Polynomial.C (lam / (1 + lam)), by simp, fun d _ => ?_⟩
    rw [Polynomial.eval_C, pow_zero, div_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hc : (cube d w).card = w ^ d := by
      simp [cube]
    have : (w : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
    rw [mcoef_zero hT hlam, hc, Nat.cast_pow]
    field_simp
  have hP : ∀ k, ∀ F ∈ tpl n k, ∃ P : Polynomial ℝ, 2 * P.natDegree ≤ n ∧ ∀ d : ℕ, 1 ≤ d →
      Tendsto (fun w => ((Finset.univ.filter fun f : Fin k → cube d w =>
          Function.Injective f ∧ ∀ e ∈ F, Adj (f e.1 : Site d) (f e.2)).card : ℝ) / (w : ℝ) ^ d)
        atTop (𝓝 (P.eval (d : ℝ))) := by
    intro k F hF
    obtain ⟨_, hne, hod, hst, hv, hc⟩ := Finset.mem_filter.1 hF
    obtain ⟨P, hdeg, hlim⟩ := hEmb k F hne hod hst hv
    exact ⟨P, hdeg.trans hc, hlim⟩
  choose! P hdeg hlim using hP
  refine ⟨∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
    Polynomial.C (kappa lam n F / k.factorial) * P k F, ?_, fun d hd => ?_⟩
  · have : (∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
        Polynomial.C (kappa lam n F / k.factorial) * P k F).natDegree ≤ n / 2 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun F hF => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have := hdeg k F hF
      omega
    omega
  have key : ∀ w, mcoef d lam (cube d w) n
      = (∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k, kappa lam n F / k.factorial *
          ((Finset.univ.filter fun f : Fin k → cube d w =>
            Function.Injective f ∧ ∀ e ∈ F, Adj (f e.1 : Site d) (f e.2)).card : ℝ))
        / (2 * (d : ℝ)) ^ n := by
    intro w
    set A := Finset.univ.filter fun e : cube d w × cube d w => Adj (e.1 : Site d) e.2 with hA
    have hAne : ∀ e ∈ A, e.1 ≠ e.2 := by
      intro e he h
      have := (Finset.mem_filter.1 he).2
      rw [h] at this
      simp [Adj] at this
    rw [hDec lam hlam d hd (cube d w) n hn, ← hA]
    congr 1
    set G := (A.powerset).filter fun E => E.Nonempty ∧ StrongE E ∧ E.card ≤ n with hG
    have h1 : ∑ E ∈ A.powerset, kappa lam n E = ∑ E ∈ G, kappa lam n E := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun E hE hnG => ?_).symm
      rcases Finset.eq_empty_or_nonempty E with rfl | hne
      · exact kappa_empty lam hn
      have hod : OffDiag E := fun e he => hAne e (Finset.mem_powerset.1 hE he)
      refine hSup hT hViol hFac hBon hOne hExp hDep hCond hLog hTiny lam hlam _ n E hod hne ?_
      by_contra h
      rw [not_or, not_not, not_lt] at h
      exact hnG (Finset.mem_filter.2 ⟨hE, hne, h.1, h.2⟩)
    have h2 : ∀ E ∈ G, (verts E).card ∈ Finset.range (n + 1) := by
      intro E hE
      obtain ⟨hE1, _, hst, hc⟩ := Finset.mem_filter.1 hE
      have hod : OffDiag E := fun e he => hAne e (Finset.mem_powerset.1 hE1 he)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le ((card_verts_le hod hst).trans hc))
    rw [h1, ← Finset.sum_fiberwise_of_maps_to h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 := sum_good A hAne n k (kappa lam n) (kappa lam n) (fun f hf F hF => by
      obtain ⟨_, hne, hod, _⟩ := Finset.mem_filter.1 hF
      have h := hInv lam hlam (Fin k) _ ⟨f, hf⟩ n F hod hne
      rwa [Finset.map_eq_image] at h)
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h4 : ∀ F : Finset (Fin k × Fin k), maps A F
        = Finset.univ.filter fun f : Fin k → cube d w =>
            Function.Injective f ∧ ∀ e ∈ F, Adj (f e.1 : Site d) (f e.2) := by
      intro F
      ext f
      simp [maps, hA]
    have h5 : ∑ E ∈ good A n k, kappa lam n E
        = (∑ F ∈ tpl n k, ((maps A F).card : ℝ) * kappa lam n F) / k.factorial := by
      rw [eq_div_iff hk, mul_comm]
      exact h3
    change ∑ E ∈ good A n k, kappa lam n E = _
    rw [h5, Finset.sum_div]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [h4]
    ring
  have hlimit : Tendsto (fun w => (∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
      kappa lam n F / k.factorial * (((Finset.univ.filter fun f : Fin k → cube d w =>
        Function.Injective f ∧ ∀ e ∈ F, Adj (f e.1 : Site d) (f e.2)).card : ℝ) / (w : ℝ) ^ d))
        / (2 * (d : ℝ)) ^ n) atTop
      (𝓝 ((∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
        kappa lam n F / k.factorial * (P k F).eval (d : ℝ)) / (2 * (d : ℝ)) ^ n)) := by
    refine Tendsto.div_const (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun F hF => ?_) _
    exact (hlim k F hF d hd).const_mul _
  have e : (∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
      Polynomial.C (kappa lam n F / k.factorial) * P k F).eval (d : ℝ)
      = ∑ k ∈ Finset.range (n + 1), ∑ F ∈ tpl n k,
        kappa lam n F / k.factorial * (P k F).eval (d : ℝ) := by
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [e]
  refine hlimit.congr fun w => ?_
  rw [key w, div_right_comm]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun F _ => by ring

end ArwHighDim
