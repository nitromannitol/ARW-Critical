/-
The segments give self-avoiding paths which go far.

A segment is a good walk in the first `b` coordinates followed by one positive step in one of the
last `k`. The sum of the last `k` coordinates counts the segments already run through, so two
sites of the path in different segments differ, and two in the same segment differ since the walk
is good.
-/
import Threshold.Heat

open ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace Build

open Heat

variable {b k ℓ : ℕ}

/-! ### The probabilities of the segments -/

lemma segWeight_nonneg (s : Seg b k ℓ) (hg : 0 < goodMass b ℓ) :
    0 ≤ segWeight b k ℓ s := by
  unfold segWeight
  refine div_nonneg (div_nonneg (div_nonneg ?_ (by positivity))
    (mul_nonneg (Nat.cast_nonneg _) hg.le)) (Nat.cast_nonneg _)
  split_ifs <;> norm_num

lemma sum_segWeight (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hg : 0 < goodMass b ℓ) :
    ∑ s : Seg b k ℓ, segWeight b k ℓ s = 1 := by
  classical
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := hk
    positivity
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by
    have : 0 < ℓ := hℓ
    positivity
  set f : (n : ℕ) → (Fin n → Fin b × Bool) → ℝ := fun _ w => if GoodSeg w then 1 else 0 with hf
  have hmass : ∑ n ∈ Finset.Ico ℓ (2 * ℓ), (∑ w : Fin n → Fin b × Bool, f n w) / (2 * b) ^ n
      = ℓ * goodMass b ℓ := by
    have e : goodMass b ℓ = meanSeg b ℓ f := by
      unfold goodMass
      congr
    rw [e, meanSeg, mul_div_cancel₀ _ hℓ0]
  have hdir : ∑ s : Seg b k ℓ, segWeight b k ℓ s
      = ∑ p : (Σ n : (Finset.Ico ℓ (2 * ℓ) : Finset ℕ), (Fin n.1 → Fin b × Bool)),
          f p.1.1 p.2 / (2 * b) ^ p.1.1 / (ℓ * goodMass b ℓ) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : ∀ t : Fin k, segWeight b k ℓ (p, t)
        = f p.1.1 p.2 / (2 * b) ^ p.1.1 / (ℓ * goodMass b ℓ) / k := fun t => by
      unfold segWeight
      simp only [hf]
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hk0
  rw [hdir, Fintype.sum_sigma]
  simp only [← Finset.sum_div]
  rw [Finset.sum_coe_sort (Finset.Ico ℓ (2 * ℓ))
    (fun n => (∑ w : Fin n → Fin b × Bool, f n w) / (2 * b) ^ n), hmass]
  exact div_self (mul_ne_zero hℓ0 hg.ne')

lemma good_of_segWeight (s : Seg b k ℓ) (h : segWeight b k ℓ s ≠ 0) :
    GoodSeg s.1.2 := by
  classical
  by_contra hc
  apply h
  unfold segWeight
  rw [ite_eq_right hc]
  simp

/-! ### The coordinates -/

/-- A site of the first `b` coordinates, seen in all of them. -/
private def extend : Site b →+ Site (b + k) where
  toFun y := Fin.append y 0
  map_zero' := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

private lemma extend_injective : Function.Injective (extend : Site b →+ Site (b + k)) :=
  fun x y h => funext fun i => by simpa [extend] using congrFun h (Fin.castAdd k i)

/-- The sum of the last `k` coordinates. -/
private def height : Site (b + k) →+ ℤ :=
  ∑ j : Fin k, Pi.evalAddMonoidHom (fun _ => ℤ) (Fin.natAdd b j)

private lemma height_apply (y : Site (b + k)) : height y = ∑ j : Fin k, y (Fin.natAdd b j) := by
  simp [height, AddMonoidHom.finsetSum_apply]

private lemma step_castAdd (p : Fin b × Bool) :
    Heat.step (Fin.castAdd k p.1, p.2) = extend (Heat.step p) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Heat.step, nbr, extend, Function.update_apply]
  · have h : Fin.natAdd b j ≠ Fin.castAdd k p.1 := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    simp [Heat.step, nbr, extend, h]

private lemma height_extend (y : Site b) : height (extend y : Site (b + k)) = 0 := by
  simp [height_apply, extend]

private lemma height_step (t : Fin k) : height (Heat.step (Fin.natAdd b t, true)) = 1 := by
  simp [height_apply, Heat.step, nbr, Function.update_apply]

private lemma endOf_eq {d : ℕ} (l : List (Fin d × Bool)) : endOf l = (l.map Heat.step).sum := by
  rw [endOf, foldl_nbr, zero_add]

/-! ### One segment -/

/-- The letters of the walk of a segment. -/
private def walk (s : Seg b k ℓ) : List (Fin (b + k) × Bool) :=
  (List.ofFn s.1.2).map fun p => (Fin.castAdd k p.1, p.2)

private lemma segLetters_eq (s : Seg b k ℓ) :
    segLetters s = walk s ++ [(Fin.natAdd b s.2, true)] := rfl

private lemma length_walk (s : Seg b k ℓ) : (walk s).length = s.1.1.1 := by
  simp [walk]

private lemma endOf_walk (s : Seg b k ℓ) (i : ℕ) :
    endOf ((walk s).take i) = extend (pos s.1.2 i) := by
  have e : (walk s).map Heat.step = ((List.ofFn s.1.2).map Heat.step).map (extend (k := k)) := by
    rw [walk, List.map_map, List.map_map]
    exact List.map_congr_left fun p _ => step_castAdd p
  rw [endOf_eq, pos, foldl_nbr, zero_add, map_list_sum, List.map_take, e, List.map_take,
    List.map_take]

private lemma height_segment (s : Seg b k ℓ) : height (endOf (segLetters s)) = 1 := by
  have h := endOf_walk s (walk s).length
  rw [List.take_length] at h
  rw [segLetters_eq, endOf_eq, List.map_append, List.sum_append, ← endOf_eq, h, map_add,
    height_extend]
  simp [height_step]

private lemma height_letter (l : List (Seg b k ℓ)) :
    ∀ p ∈ l.flatMap segLetters, 0 ≤ height (Heat.step p) := by
  intro p hp
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 hp
  rw [segLetters_eq, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hs
    rw [step_castAdd, height_extend]
  · rw [height_step]
    exact zero_le_one

/-! ### The path -/

private lemma height_path (l : List (Seg b k ℓ)) :
    height (endOf (l.flatMap segLetters)) = l.length := by
  induction l with
  | nil => simp [endOf]
  | cons s l ih =>
    rw [List.flatMap_cons, endOf_eq, List.map_append, List.sum_append, ← endOf_eq, ← endOf_eq,
      map_add, height_segment, ih, List.length_cons]
    push_cast
    ring

lemma length_path (l : List (Seg b k ℓ)) : l.length ≤ (l.flatMap segLetters).length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, segLetters_eq,
      List.length_append, List.length_singleton]
    omega

/-- Two times at which the path is at the same site are equal. -/
private lemma path_injective (l : List (Seg b k ℓ)) (hl : ∀ s ∈ l, GoodSeg s.1.2) :
    ∀ i j, i ≤ (l.flatMap segLetters).length → j ≤ (l.flatMap segLetters).length →
      endOf ((l.flatMap segLetters).take i) = endOf ((l.flatMap segLetters).take j) → i = j := by
  induction l with
  | nil =>
    intro i j hi hj _
    simp only [List.flatMap_nil, List.length_nil, Nat.le_zero] at hi hj
    rw [hi, hj]
  | cons s l ih =>
    set R := l.flatMap segLetters with hR
    set n := s.1.1.1 with hn
    set e := (Fin.natAdd b s.2, true) with he
    have hlet : (s :: l).flatMap segLetters = walk s ++ e :: R := by
      rw [List.flatMap_cons, segLetters_eq, List.append_assoc]
      rfl
    have hfirst : ∀ i ≤ n, endOf ((walk s ++ e :: R).take i) = extend (pos s.1.2 i) := by
      intro i hi
      rw [List.take_append_of_le_length (by rw [length_walk]; exact hi), endOf_walk]
    have hlater : ∀ m, endOf ((walk s ++ e :: R).take (n + 1 + m))
        = extend (pos s.1.2 n) + Heat.step e + endOf (R.take m) := by
      intro m
      have h1 : (walk s ++ e :: R).take (n + 1 + m) = walk s ++ e :: R.take m := by
        rw [add_assoc, hn, ← length_walk, List.take_length_add_append, add_comm 1,
          List.take_succ_cons]
      have h2 := endOf_walk s n
      rw [List.take_of_length_le (by rw [length_walk])] at h2
      rw [h1, endOf_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        ← endOf_eq, ← endOf_eq, h2, add_assoc]
    have hcross : ∀ i ≤ n, ∀ m,
        (extend (pos s.1.2 i) : Site (b + k))
          ≠ extend (pos s.1.2 n) + Heat.step e + endOf (R.take m) := by
      intro i _ m h
      have h0 : 0 ≤ height (endOf (R.take m)) := by
        rw [endOf_eq, map_list_sum]
        refine List.sum_nonneg fun x hx => ?_
        rw [List.map_map] at hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact height_letter l p (List.mem_of_mem_take hp)
      have h1 := congrArg height h
      rw [map_add, map_add, height_extend, height_extend, he, height_step] at h1
      omega
    have hwalk : ∀ i ≤ n, ∀ j ≤ n, pos s.1.2 i = pos s.1.2 j → i = j := by
      intro i hi j hj h
      have hg := (hl s List.mem_cons_self).1
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd h (hg i j h' hj)
      · exact h'
      · exact absurd h.symm (hg j i h' hi)
    have hlen : (walk s ++ e :: R).length = n + 1 + R.length := by
      rw [List.length_append, List.length_cons, length_walk]
      omega
    intro i j hi hj h
    rw [hlet] at hi hj h
    rw [hlen] at hi hj
    rcases le_or_gt i n with h1 | h1 <;> rcases le_or_gt j n with h2 | h2
    · rw [hfirst i h1, hfirst j h2] at h
      exact hwalk i h1 j h2 (extend_injective h)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h2)
      rw [hfirst i h1, Nat.succ_eq_add_one, hlater] at h
      exact absurd h (hcross i h1 m)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h1)
      rw [hfirst j h2, Nat.succ_eq_add_one, hlater] at h
      exact absurd h.symm (hcross j h2 m)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h1)
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h2)
      rw [Nat.succ_eq_add_one, hlater, hlater] at h
      have := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) m m' (by omega) (by omega)
        (add_left_cancel h)
      rw [this]

lemma selfAvoiding (l : List (Seg b k ℓ)) (hl : ∀ s ∈ l, GoodSeg s.1.2) :
    SelfAvoiding (l.flatMap segLetters) := by
  unfold SelfAvoiding
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj h
  rw [List.mem_range, Nat.lt_succ_iff] at hi hj
  exact path_injective l hl i j hi hj h

lemma far (l : List (Seg b k ℓ)) :
    l.length ≤ ∑ j, (endOf (l.flatMap segLetters) j).natAbs := by
  have h := height_path l
  rw [height_apply] at h
  have h1 : (l.length : ℤ)
      ≤ ∑ j : Fin k, ((endOf (l.flatMap segLetters) (Fin.natAdd b j)).natAbs : ℤ) := by
    rw [← h]
    exact Finset.sum_le_sum fun j _ => Int.le_natAbs
  have h2 : l.length
      ≤ ∑ j : Fin k, (endOf (l.flatMap segLetters) (Fin.natAdd b j)).natAbs := by
    exact_mod_cast h1
  rw [Fin.sum_univ_add]
  exact h2.trans (Nat.le_add_left _ _)

end Build

theorem PathBuildPiece_holds : PathBuildPiece := by
  intro b k ℓ M _ hk hℓ hg
  refine ⟨fun s => Build.segWeight_nonneg s hg, Build.sum_segWeight hk hℓ hg,
    Build.good_of_segWeight, fun x hx => ?_⟩
  have h : ∀ s ∈ List.ofFn x, GoodSeg s.1.2 := by
    intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hs
    exact hx i
  refine ⟨Build.selfAvoiding _ h, ?_, ?_⟩
  · simpa [pathLetters] using Build.length_path (List.ofFn x)
  · simpa [pathLetters] using Build.far (List.ofFn x)

end ArwThreshold
