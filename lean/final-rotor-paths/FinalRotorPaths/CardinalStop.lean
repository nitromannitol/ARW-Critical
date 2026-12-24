/-
The one possible failure of the interval rule does not occur (`rowF2`). The other steps are hypotheses.

The arrivals are counted after the added particle: the site one step east of `x` has no departure, `x` has one, so
the only arrival there is from `x`, and the site beside it has sent nothing towards it. The rows of the fired set
(`RowsGood`) are not used.
-/
import FinalRotorPaths.RowsCardinal
import AlignedRotor.Deviation

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor

private lemma cardinalStop_memOfPos {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) (x : Z2) (hx : 0 < u x) : x ∈ A := by
  obtain ⟨l, hl, hc, hA, hv⟩ := h
  rw [hv] at hx
  have h1 := Deviation.one_le_moveList alignedStack l _ (init_single_nonneg n) hl x
    (Or.inl (List.count_pos_iff.1 hx))
  rw [hA]
  exact le_antisymm (hc x) h1

private lemma cardinalStop_finite {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) : A.Finite := by
  obtain ⟨l, -, -, hA, -⟩ := h
  refine (support_moveList_finite alignedStack (support_init_single_finite n) l).subset fun x hx => ?_
  rw [hA] at hx
  rw [Function.mem_support, show (moveList alignedStack (StackState.init (Pi.single 0 (n : ℤ))) l).σ x = 1 from hx]
  exact one_ne_zero

/-- A nonempty aggregate contains the source. -/
private lemma cardinalStop_source {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) {z : Z2} (hz : z ∈ A) : (0 : Z2) ∈ A := by
  have h' := h
  obtain ⟨l, hl, hc, hA, hv⟩ := h'
  cases l with
  | nil =>
    by_cases h0 : z = 0
    · exact h0 ▸ hz
    · rw [hA] at hz
      change (Pi.single 0 (n : ℤ) : Z2 → ℤ) z = 1 at hz
      rw [Pi.single_eq_of_ne h0] at hz
      exact absurd hz (by norm_num)
  | cons y l =>
    have h2 : 2 ≤ (Pi.single 0 (n : ℤ) : Z2 → ℤ) y := hl.1
    have hy : y = 0 := by
      by_contra h0
      rw [Pi.single_eq_of_ne h0] at h2
      omega
    refine cardinalStop_memOfPos h 0 ?_
    rw [hv]
    exact List.count_pos_iff.2 (by rw [hy]; exact List.mem_cons_self)

private lemma cardinalStop_stepOfAdj {x y : Z2} (h : (zd 2).Adj x y) : ∃ d : Fin 4, y = x + step d := by
  rw [zd_adj_iff, Fin.sum_univ_two] at h
  have h4 : (y 0 - x 0 = 1 ∧ y 1 - x 1 = 0) ∨ (y 0 - x 0 = 0 ∧ y 1 - x 1 = 1) ∨
      (y 0 - x 0 = -1 ∧ y 1 - x 1 = 0) ∨ (y 0 - x 0 = 0 ∧ y 1 - x 1 = -1) := by
    rcases abs_cases (x 0 - y 0) with a | a <;> rcases abs_cases (x 1 - y 1) with b | b <;> omega
  have key : ∀ d : Fin 4, y 0 - x 0 = step d 0 → y 1 - x 1 = step d 1 → y = x + step d := fun d a b => by
    funext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply] <;> omega
  rcases h4 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨0, key 0 (by simpa [step] using a) (by simpa [step] using b)⟩
  · exact ⟨1, key 1 (by simpa [step] using a) (by simpa [step] using b)⟩
  · exact ⟨2, key 2 (by simpa [step] using a) (by simpa [step] using b)⟩
  · exact ⟨3, key 3 (by simpa [step] using a) (by simpa [step] using b)⟩

private lemma cardinalStop_shift {S : Set Z2} (hS : NNConnected S) (w : Z2) : NNConnected {z | z + w ∈ S} := by
  intro a ha b hb
  have h := Relation.ReflTransGen.lift (p := fun c d : Z2 => d ∈ {z | z + w ∈ S} ∧ (zd 2).Adj c d)
    (fun z : Z2 => z - w) (fun c d hcd => by
      refine ⟨by simpa using hcd.1, ?_⟩
      have h2 := hcd.2
      rw [zd_adj_iff] at h2 ⊢
      simpa using h2) _ _ (hS (a + w) ha (b + w) hb)
  simpa [Function.onFun] using h

private lemma cardinalStop_depNonneg (d : Fin 4) (m : ℕ) : 0 ≤ dep d m := by
  unfold dep
  refine Int.ediv_nonneg ?_ (by norm_num)
  fin_cases d <;> simp <;> omega

/-- **F2.** The one possible failure does not occur. -/
theorem rowF2_of (hS0 : rowS0) (hG2 : rowG2) (hC1 : rowC1) (hT2 : rowT2) : rowF2 := by
  intro n A u A' u' hA hA' _ x hx hx0 hxA heq
  obtain ⟨k, p, hp0, hpA, hpk, hins, hmove, hodo⟩ := hS0 n A u A' u' hA hA'
  obtain ⟨hrows, hcols⟩ := hC1 n A u hA
  -- the new site
  obtain ⟨d, hd⟩ : ∃ d : Z2, d = x + step 0 + step 0 := ⟨_, rfl⟩
  have hpkd : p k = d := by
    have h1 : p k ∈ insert (x + step 0 + step 0) A := by
      rw [← heq, hins]
      exact Set.mem_insert _ _
    rcases Set.mem_insert_iff.1 h1 with h | h
    · rw [hd, h]
    · exact absurd h hpk
  have hdA : d ∉ A := hpkd ▸ hpk
  have hsub : A ⊆ A' := hins ▸ Set.subset_insert _ _
  have hdA' : d ∈ A' := by
    rw [hins, hpkd]
    exact Set.mem_insert _ _
  have hout : ∀ z, z ≠ d → z ∉ A → z ∉ A' := by
    intro z h1 h2 h3
    rw [hins, hpkd] at h3
    rcases Set.mem_insert_iff.1 h3 with h | h
    exacts [h1 h, h2 h]
  have hnv : ∀ j < k, p j ≠ x + step 0 := by
    intro j hj h
    have h1 := hodo (x + step 0)
    have h2 : 0 < ((Finset.range k).filter (fun i => p i = x + step 0)).card :=
      Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h⟩⟩
    omega
  have hk : k ≠ 0 := by
    intro h
    rw [h, hp0] at hpk
    exact hpk (cardinalStop_source hA hxA)
  obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
  -- the last step of the walk
  obtain ⟨r, hr⟩ : ∃ r : Z2, r = p k0 := ⟨_, rfl⟩
  have hrA : r ∈ A := hr ▸ hpA k0 (by omega)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = u r + ((Finset.range k0).filter (fun j => p j = r)).card := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin 4, e = departureDir m := ⟨_, rfl⟩
  have hlast : d = r + step e := by
    rw [← hpkd, he, hm, hr]
    exact hmove k0 (by omega)
  have hur : u' r = m + 1 := by
    rw [hodo r, hm, Finset.range_add_one, Finset.filter_insert, if_pos hr.symm,
      Finset.card_insert_of_notMem (by simp)]
    omega
  have he0 : e ≠ 0 := by
    intro h
    rw [h, hd] at hlast
    have h1 : r = x + step 0 := (add_right_cancel hlast).symm
    exact hnv k0 (by omega) (hr ▸ h1)
  have he2 : e ≠ 2 := by
    intro h
    rw [h] at hlast
    have h1 : r = x + step 0 + (2 : ℕ) • step 0 := by
      have h3 : r = d - step 2 := eq_sub_of_add_eq hlast.symm
      rw [h3, hd]
      funext i
      fin_cases i <;> simp [step] <;> ring
    have h2 := hrows (x + step 0) hxA 2 (h1 ▸ hrA) 1 (by norm_num)
    rw [one_smul, ← hd] at h2
    exact hdA h2
  obtain ⟨s, hs, hse, hcase⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ step e = -![0, s] ∧
      ((s = 1 ∧ e = 3) ∨ (s = -1 ∧ e = 1)) := by
    have h : e = 1 ∨ e = 3 := by omega
    rcases h with h | h
    · refine ⟨-1, Or.inr rfl, ?_, Or.inr ⟨rfl, h⟩⟩
      rw [h]
      funext i
      fin_cases i <;> simp [step]
    · refine ⟨1, Or.inl rfl, ?_, Or.inl ⟨rfl, h⟩⟩
      rw [h]
      funext i
      fin_cases i <;> simp [step]
  have hrd : r = d + ![0, s] := by
    rw [hlast, hse, neg_add_cancel_right]
  -- the only arrival east of `x` is from `x`
  obtain ⟨q, hq⟩ : ∃ q : Z2, q = d + ![-1, s] := ⟨_, rfl⟩
  have hqe : x + step 0 - step e = q := by
    rw [hq, hd, hse]
    funext i
    fin_cases i <;> simp [step]
  have harr : dep e (u' q) ≤ 0 := by
    have hin := AggregateInflow_holds (n + 1) A' u' hA' (x + step 0)
    unfold inflow at hin
    beta_reduce at hin
    rw [hx0, Nat.cast_zero, sub_zero, Fin.sum_univ_four, add_sub_cancel_right x (step 0)] at hin
    have h1 : A'.indicator (fun _ => (1 : ℤ)) (x + step 0)
        - (if x + step 0 = 0 then ((n + 1 : ℕ) : ℤ) else 0) ≤ 1 := by
      classical
      rw [Set.indicator_apply]
      split_ifs <;> omega
    have h0 : 1 ≤ dep 0 (u' x) := by
      have h3 : dep 0 (u' x) = ((u' x : ℤ) + 3) / 4 := rfl
      omega
    have n1 := cardinalStop_depNonneg 1 (u' (x + step 0 - step 1))
    have n2 := cardinalStop_depNonneg 2 (u' (x + step 0 - step 2))
    have n3 := cardinalStop_depNonneg 3 (u' (x + step 0 - step 3))
    rw [← hqe]
    rcases hcase with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> omega
  have hlt : u' q < u' r := by
    have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hcase with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h] at harr
      have h3 : dep 3 (u' q) = ((u' q : ℤ) + 2) / 4 := rfl
      have h5 : m % 4 = 1 := by
        rw [h] at he
        rcases h4 with h4 | h4 | h4 | h4 <;> simp [departureDir, h4] at he ⊢
      omega
    · rw [h] at harr
      have h3 : dep 1 (u' q) = ((u' q : ℤ) + 0) / 4 := rfl
      have h5 : m % 4 = 3 := by
        rw [h] at he
        rcases h4 with h4 | h4 | h4 | h4 <;> simp [departureDir, h4] at he ⊢
      omega
  -- the two comparison sets
  obtain ⟨f, hf⟩ : ∃ f : Z2 → ℕ, f = visits A' u' := ⟨_, rfl⟩
  have hfin : ∀ z ∈ A', f z = u' z + 1 := by
    intro z hz
    rw [hf, visits, Set.indicator_of_mem hz, Pi.one_apply]
  have hfout : ∀ z, z ∉ A' → f z = 0 := by
    intro z hz
    have h1 : u' z = 0 := Nat.eq_zero_of_not_pos fun h => hz (cardinalStop_memOfPos hA' z h)
    simp [hf, visits, hz, h1]
  have hfpos : ∀ z, 0 < f z → z ∈ A' := by
    intro z hz
    by_contra h
    rw [hfout z h] at hz
    omega
  obtain ⟨P, hP⟩ : ∃ P : Set Z2, P = {z | f (z + step 0) < f z} := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Set Z2, N = {z | f z < f (z + step 0)} := ⟨_, rfl⟩
  have hG := (hG2 (n + 1) A' u' hA').2
  rw [← hf] at hG
  have hPc : NNConnected P := hP ▸ hG (step 0)
  have hNc : NNConnected N := by
    have h1 : N = {z | z + step 0 ∈ {y | f (y + -step 0) < f y}} := by
      rw [hN]
      ext z
      simp only [Set.mem_setOf_eq, add_neg_cancel_right]
    rw [h1]
    exact cardinalStop_shift (hG (-step 0)) (step 0)
  have hdisj : Disjoint P N := by
    rw [hP, hN, Set.disjoint_left]
    intro z h1 h2
    exact lt_asymm (show f (z + step 0) < f z from h1) h2
  -- values near the new site
  have hud : u' d = 0 := by
    have h1 : u d = 0 := Nat.eq_zero_of_not_pos fun h => hdA (cardinalStop_memOfPos hA d h)
    have h2 : (Finset.range (k0 + 1)).filter (fun j => p j = d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj h
      exact hdA (h ▸ hpA j (Finset.mem_range.1 hj))
    rw [hodo d, h1, h2, Finset.card_empty]
  have hfd : f d = 1 := by rw [hfin d hdA', hud]
  have hfy : f (x + step 0) = 1 := by rw [hfin _ (hsub hxA), hx0]
  have hxA' : x ∈ A' := cardinalStop_memOfPos hA' x hx
  have hbP : x ∈ P := by
    rw [hP]
    show f (x + step 0) < f x
    rw [hfy, hfin x hxA']
    omega
  have heast : d + step 0 ∉ A' := by
    refine hout _ (fun h => ?_) (fun h => ?_)
    · have h1 := congrFun h 0
      simp [step] at h1
    · have h1 : d + step 0 = x + step 0 + (2 : ℕ) • step 0 := by
        rw [hd, two_nsmul, add_assoc (x + step 0)]
      have h2 := hrows (x + step 0) hxA 2 (h1 ▸ h) 1 (by norm_num)
      rw [one_smul, ← hd] at h2
      exact hdA h2
  have hdP : d ∈ P := by
    rw [hP]
    show f (d + step 0) < f d
    rw [hfd, hfout _ heast]
    omega
  -- the column of the new site has nothing on the other side
  have hcol : ∀ h : ℕ, 0 < h → d - h • ![0, s] ∉ P := by
    intro h hh hzP
    have hzA' : d - h • ![0, s] ∉ A' := by
      refine hout _ (fun hz => ?_) (fun hz => ?_)
      · have h1 := congrFun hz 1
        rcases hs with rfl | rfl <;> simp at h1 <;> omega
      · rcases hs with hs | hs
        · have h1 : d - h • ![0, s] + (h + 1) • step 1 = r := by
            rw [hrd, hs]
            funext i
            fin_cases i <;> simp [step, Matrix.vecHead, Matrix.vecTail] <;> ring
          have h2 := hcols _ hz (h + 1) (h1.symm ▸ hrA) h (by omega)
          have h3 : d - h • ![0, s] + h • step 1 = d := by
            rw [hs]
            funext i
            fin_cases i <;> simp [step, Matrix.vecHead, Matrix.vecTail]
          exact hdA (h3 ▸ h2)
        · have h1 : r + (h + 1) • step 1 = d - h • ![0, s] := by
            rw [hrd, hs]
            funext i
            fin_cases i <;> simp [step, Matrix.vecHead, Matrix.vecTail] <;> ring
          have h2 := hcols r hrA (h + 1) (h1.symm ▸ hz) 1 (by omega)
          have h3 : r + (1 : ℕ) • step 1 = d := by
            rw [hrd, hs]
            funext i
            fin_cases i <;> simp [step, Matrix.vecHead, Matrix.vecTail]
          exact hdA (h3 ▸ h2)
    rw [hP] at hzP
    have h1 : f (d - h • ![0, s] + step 0) < f (d - h • ![0, s]) := hzP
    rw [hfout _ hzA'] at h1
    omega
  have hnb : ∀ z ∈ P, (zd 2).Adj d z → z = d + ![0, s] := by
    intro z hz hadj
    obtain ⟨j, rfl⟩ := cardinalStop_stepOfAdj hadj
    have hz' : f (d + step j + step 0) < f (d + step j) := by
      rw [hP] at hz
      exact hz
    have hvert : j = 1 ∨ j = 3 → d + step j = d + ![0, s] := by
      intro hj
      have h1 : step j = ![0, s] ∨ step j = -![0, s] := by
        rcases hj with rfl | rfl <;> rcases hs with rfl | rfl <;>
          first
            | (left; funext i; fin_cases i <;> simp [step, Matrix.vecHead, Matrix.vecTail]; done)
            | (right; funext i; fin_cases i <;> simp [step, Matrix.vecHead, Matrix.vecTail]; done)
      rcases h1 with h1 | h1
      · rw [h1]
      · refine absurd hz ?_
        rw [h1, ← sub_eq_add_neg]
        have h2 := hcol 1 one_pos
        rwa [one_smul] at h2
    have h4 : j = 0 ∨ j = 2 ∨ (j = 1 ∨ j = 3) := by omega
    rcases h4 with rfl | rfl | h4
    · rw [hfout _ heast] at hz'
      omega
    · have h1 : d + step 2 = x + step 0 := by
        rw [hd]
        funext i
        fin_cases i <;> simp [step, Matrix.vecHead, Matrix.vecTail]
      have h2 : d + step 2 + step 0 = d := by rw [h1, hd]
      rw [h2, h1, hfd, hfy] at hz'
      omega
    · exact hvert h4
  have hrow : ∀ z ∈ P ∪ N, z 1 = d 1 → ¬ (x 0 < z 0 ∧ z 0 < d 0) := by
    rintro z hz h1 ⟨h2, h3⟩
    have h4 : z = x + step 0 := by
      rw [hd] at h1 h3
      funext i
      fin_cases i
      · simp [step, Matrix.vecHead, Matrix.vecTail] at h3 ⊢
        omega
      · simpa [step, Matrix.vecHead, Matrix.vecTail] using h1
    have h5 : f (z + step 0) = f z := by rw [h4, ← hd, hfd, hfy]
    rcases hz with hz | hz
    · rw [hP] at hz
      exact (ne_of_lt (show f (z + step 0) < f z from hz)) h5
    · rw [hN] at hz
      exact (ne_of_lt (show f z < f (z + step 0) from hz)) h5.symm
  have hqN : q ∈ N := by
    have h1 : q + step 0 = r := by
      rw [hq, hrd]
      funext i
      fin_cases i <;> simp [step, Matrix.vecHead, Matrix.vecTail]
    rw [hN]
    show f q < f (q + step 0)
    rw [h1, hfin r (hsub hrA)]
    by_cases h : q ∈ A'
    · rw [hfin q h]
      omega
    · rw [hfout q h]
      omega
  -- a point of `N` to the west of everything
  have hA'fin : A'.Finite := cardinalStop_finite hA'
  obtain ⟨z0, hz0, hmin⟩ := hA'fin.toFinset.exists_min_image (fun z => z 0) ⟨x, hA'fin.mem_toFinset.2 hxA'⟩
  rw [hA'fin.mem_toFinset] at hz0
  obtain ⟨c, hc⟩ : ∃ c : Z2, c = z0 - step 0 := ⟨_, rfl⟩
  have hc0 : c 0 = z0 0 - 1 := by simp [hc, step, Matrix.vecHead, Matrix.vecTail]
  have hcA' : c ∉ A' := by
    intro h
    have h1 := hmin c (hA'fin.mem_toFinset.2 h)
    omega
  have hcN : c ∈ N := by
    have h1 : c + step 0 = z0 := by rw [hc, sub_add_cancel]
    rw [hN]
    show f c < f (c + step 0)
    rw [h1, hfout c hcA', hfin z0 hz0]
    omega
  have hleft : ∀ z ∈ P, c 0 < z 0 := by
    intro z hz
    rw [hP] at hz
    have h1 : f (z + step 0) < f z := hz
    have h2 := hmin z (hA'fin.mem_toFinset.2 (hfpos z (by omega)))
    omega
  have hb1 : x 1 = d 1 := by simp [hd, step, Matrix.vecHead, Matrix.vecTail]
  have hb0 : x 0 + 2 ≤ d 0 := by
    simp [hd, step, Matrix.vecHead, Matrix.vecTail]
    omega
  exact hT2 P N hPc hNc hdisj x d q c s hs hbP hdP hb1 hb0 hrow hnb hcol hq hqN hcN hleft

end FinalRotors

#print axioms FinalRotors.rowF2_of
