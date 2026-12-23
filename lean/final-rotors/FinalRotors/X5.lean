/-
Symmetry in final rotors: the lifts of two essential cycles with independent windings are
connected, and what is reached off them is finite.

Each lift is a periodic simple path. Two lifts from the two families share a vertex, hence the grid is
connected. A vertex off the grid lies between two far translates of each family, and a path that avoids the
grid stays on the same side of each of them.
-/
import FinalRotors.C
import FinalRotors.X24a
import FinalRotors.X24c

namespace FinalRotors

namespace X5

open AlignedRotor AlignedRotor.Circuit Complex

variable {q : Z2} {h : Fin 2 → Z2} (cyc : ∀ j, TorusCycle q (h j)) (hq : q ≠ 0) (hh : ∀ j, h j ≠ 0)

/-- The lift of the cycle `j` through the translate `z`. -/
private def line (j : Fin 2) (z : Z2) : LatticeLine := X24a.lift (cyc j) z hq (hh j)

private lemma mem_grid (j : Fin 2) (z : Z2) (m : ℤ) : (line cyc hq hh j z).X m ∈ onGrid q cyc := by
  obtain ⟨k, n, -, rfl⟩ := X24a.decomp (cyc j) m
  show X24a.liftX (cyc j) z (k * (cyc j).len + n) ∈ onGrid q cyc
  rw [(X24a.lift_at (cyc j) z k n).1]
  exact ⟨j, n, k • h j + z, by rw [X24a.mulG_add, X24a.mulG_zsmul, add_assoc]⟩

private lemma of_grid {v : Z2} (hv : v ∈ onGrid q cyc) : ∃ j z m, (line cyc hq hh j z).X m = v := by
  obtain ⟨j, n, z, rfl⟩ := hv
  refine ⟨j, z, (0 : ℤ) * (cyc j).len + n, ?_⟩
  show X24a.liftX (cyc j) z _ = _
  rw [(X24a.lift_at (cyc j) z 0 n).1, zero_smul, add_zero]

private lemma grid_step (j : Fin 2) (z : Z2) (m : ℤ) :
    GridStep q cyc ((line cyc hq hh j z).X m) ((line cyc hq hh j z).X (m + 1)) := by
  obtain ⟨k, n, -, rfl⟩ := X24a.decomp (cyc j) m
  refine ⟨j, n, k • h j + z, Or.inl ⟨?_, ?_⟩⟩
  · show X24a.liftX (cyc j) z (k * (cyc j).len + n) = _
    rw [(X24a.lift_at (cyc j) z k n).1, X24a.mulG_add, X24a.mulG_zsmul, add_assoc]
  · have e : (k * (cyc j).len + n + 1 : ℤ) = k * (cyc j).len + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    show X24a.liftX (cyc j) z (k * (cyc j).len + n + 1) = _
    rw [e, (X24a.lift_at (cyc j) z k (n + 1)).1, X24a.mulG_add, X24a.mulG_zsmul, add_assoc]

private lemma step_symm : Symmetric (GridStep q cyc) := by
  rintro a b ⟨j, n, z, h | h⟩
  · exact ⟨j, n, z, Or.inr h⟩
  · exact ⟨j, n, z, Or.inl h⟩

private lemma along (j : Fin 2) (z : Z2) (m : ℤ) :
    Relation.ReflTransGen (GridStep q cyc) ((line cyc hq hh j z).X 0) ((line cyc hq hh j z).X m) := by
  induction m using Int.induction_on with
  | zero => exact .refl
  | succ i ih => exact ih.tail (grid_step cyc hq hh j z i)
  | pred i ih =>
    refine ih.tail (step_symm cyc ?_)
    have := grid_step cyc hq hh j z (-(i : ℤ) - 1)
    rwa [sub_add_cancel] at this

private lemma meet (hq : q ≠ 0) (hh : ∀ j, h j ≠ 0) (hdet : det2 (h 0) (h 1) ≠ 0) (z z' : Z2) :
    ∃ m m', (line cyc hq hh 0 z).X m = (line cyc hq hh 1 z').X m' := by
  have e : det2 (mulG q (h 0)) (mulG q (h 1)) = (q 0 ^ 2 + q 1 ^ 2) * det2 (h 0) (h 1) := by
    simp [det2, mulG]; ring
  have hN : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by
    intro h0
    have a : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have b : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    refine hq (funext fun i => ?_)
    fin_cases i
    · exact a
    · exact b
  have hd : det2 (line cyc hq hh 0 z).p (line cyc hq hh 1 z').p ≠ 0 := by
    show det2 (mulG q (h 0)) (mulG q (h 1)) ≠ 0
    rw [e]; exact mul_ne_zero hN hdet
  obtain ⟨n, m, hm⟩ := linesMeet_holds _ _ hd
  rcases hm with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  exacts [⟨n, m, h1⟩, ⟨n, m + 1, h1⟩, ⟨n + 1, m + 1, h1⟩]

/-- The lifts are connected. -/
private theorem connected (hq : q ≠ 0) (hh : ∀ j, h j ≠ 0) (hdet : det2 (h 0) (h 1) ≠ 0) :
    ∀ v ∈ onGrid q cyc, ∀ w ∈ onGrid q cyc, Relation.ReflTransGen (GridStep q cyc) v w := by
  have back : ∀ {a b}, Relation.ReflTransGen (GridStep q cyc) a b →
      Relation.ReflTransGen (GridStep q cyc) b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.head (step_symm cyc hbc)
  set r := (line cyc hq hh 0 0).X 0 with hr
  have one : ∀ z, Relation.ReflTransGen (GridStep q cyc) r ((line cyc hq hh 1 z).X 0) := by
    intro z
    obtain ⟨m, m', e⟩ := meet cyc hq hh hdet 0 z
    have a := along cyc hq hh 0 0 m
    rw [← hr, e] at a
    exact a.trans (back (along cyc hq hh 1 z m'))
  have all : ∀ j z, Relation.ReflTransGen (GridStep q cyc) r ((line cyc hq hh j z).X 0) := by
    intro j z
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · obtain ⟨m, m', e⟩ := meet cyc hq hh hdet z 0
      have a := along cyc hq hh 1 0 m'
      rw [← e] at a
      exact (one 0).trans (a.trans (back (along cyc hq hh 0 z m)))
    · exact one z
  have reach : ∀ v ∈ onGrid q cyc, Relation.ReflTransGen (GridStep q cyc) r v := by
    intro v hv
    obtain ⟨j, z, m, rfl⟩ := of_grid cyc hq hh hv
    exact (all j z).trans (along cyc hq hh j z m)
  exact fun v hv w hw => (back (reach v hv)).trans (reach w hw)

private lemma toC_sub' (a b : Z2) : toC (a - b) = toC a - toC b := by
  apply Complex.ext <;> simp [toC]

private lemma start (j : Fin 2) (z : Z2) : (line cyc hq hh j z).X 0 = (cyc j).x 0 + mulG q z := by
  have := (X24a.lift_at (cyc j) z 0 0).1
  simpa [line, X24a.lift] using this

/-- The translate by `k` periods turned a quarter. -/
private lemma off_shift (j : Fin 2) (k : ℤ) (g : Z2) :
    (line cyc hq hh j (k • X24b.rot (h j))).off g
      = (line cyc hq hh j 0).off g - k * ‖toC (mulG q (h j))‖ := by
  set P := toC (mulG q (h j)) with hP
  have hP0 : ‖P‖ ≠ 0 := by
    rw [Ne, norm_eq_zero, hP, X24a.toC_eq_zero]
    exact X24a.mulG_ne_zero hq (hh j)
  have hz : toC (mulG q (k • X24b.rot (h j))) = (k : ℂ) * (I * P) := by
    have : toC (k • X24b.rot (h j)) = (k : ℂ) * (I * toC (h j)) := by
      rw [← X24b.toC_rot]; apply Complex.ext <;> simp [toC]
    rw [hP, X24a.toC_mulG, X24a.toC_mulG, this]; ring
  have h1 : toC (g - (line cyc hq hh j (k • X24b.rot (h j))).X 0)
      = toC (g - (line cyc hq hh j 0).X 0) - (k : ℂ) * (I * P) := by
    rw [start, start, X24a.mulG_zero, add_zero, ← hz, ← toC_sub', sub_sub]
  have h2 : ((k : ℂ) * (I * P) * (starRingEnd ℂ) P).im = k * ‖P‖ ^ 2 := by
    rw [show (k : ℂ) * (I * P) * (starRingEnd ℂ) P = ((k : ℝ) : ℂ) * I * (P * (starRingEnd ℂ) P) by
      push_cast; ring, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [Complex.mul_im, ← Complex.ofReal_pow]
  show (toC (g - (line cyc hq hh j (k • X24b.rot (h j))).X 0) * (starRingEnd ℂ) P).im / ‖P‖
    = (toC (g - (line cyc hq hh j 0).X 0) * (starRingEnd ℂ) P).im / ‖P‖ - k * ‖P‖
  rw [h1, sub_mul, Complex.sub_im, h2]
  field_simp

private lemma near_shift (j : Fin 2) (z : Z2) {M : ℝ} (hM : (line cyc hq hh j 0).Near M) :
    (line cyc hq hh j z).Near M := by
  intro n
  have e : (line cyc hq hh j z).X n - (line cyc hq hh j z).X 0
      = (line cyc hq hh j 0).X n - (line cyc hq hh j 0).X 0 := by
    show X24a.liftX (cyc j) z n - X24a.liftX (cyc j) z 0 = X24a.liftX (cyc j) 0 n - X24a.liftX (cyc j) 0 0
    unfold X24a.liftX
    abel
  rw [e]
  exact hM n

private lemma face_zero (v : Z2) : Loop.face v 0 = v := by
  have : (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) 0 = 0 := by decide
  unfold Loop.face
  rw [this, sub_zero]

/-- A path that avoids the grid does not change sides. -/
private lemma same_side (j : Fin 2) (z : Z2) {s : Z2 → ZMod 2}
    (hs : ∀ x d, s (Loop.face x d) = s (Loop.face x (d - 1)) ↔ ¬ (line cyc hq hh j z).OnEdge x d)
    {f g : Z2} (hf : f ∉ onGrid q cyc)
    (hg : Relation.ReflTransGen (fun a b => (∃ d, b = a + step d) ∧ b ∉ onGrid q cyc) f g) :
    g ∉ onGrid q cyc ∧ s g = s f := by
  have around : ∀ v, v ∉ onGrid q cyc → ∀ d, s (Loop.face v d) = s v := by
    intro v hv d
    have e : ∀ d, s (Loop.face v d) = s (Loop.face v (d - 1)) := by
      intro d
      refine (hs v d).2 ?_
      rintro ⟨n, ⟨h1, -⟩ | ⟨h1, -⟩⟩
      · exact hv (h1 ▸ mem_grid cyc hq hh j z n)
      · exact hv (h1 ▸ mem_grid cyc hq hh j z (n + 1))
    have a : (1 : Fin 4) - 1 = 0 ∧ (2 : Fin 4) - 1 = 1 ∧ (3 : Fin 4) - 1 = 2 := by decide
    have h1 := e 1
    have h2 := e 2
    have h3 := e 3
    rw [a.1, face_zero] at h1
    rw [a.2.1] at h2
    rw [a.2.2] at h3
    have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl | rfl
    · rw [face_zero]
    · exact h1
    · exact h2.trans h1
    · exact h3.trans (h2.trans h1)
  induction hg with
  | refl => exact ⟨hf, rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨⟨d, rfl⟩, hb⟩ := hab
    refine ⟨hb, ?_⟩
    rw [← around _ hb (d + 1), Loop.face_step, around a ih.1 d, ih.2]

private lemma strip (j : Fin 2) {f : Z2} (hf : f ∉ onGrid q cyc) : ∃ R : ℝ, ∀ g,
    Relation.ReflTransGen (fun a b => (∃ d, b = a + step d) ∧ b ∉ onGrid q cyc) f g →
    |(line cyc hq hh j 0).off g| ≤ R := by
  obtain ⟨M, hM⟩ := X24c.near_exists (line cyc hq hh j 0)
  set P := ‖toC (mulG q (h j))‖ with hP
  have hP0 : 0 < P := by
    rw [hP, norm_pos_iff, Ne, X24a.toC_eq_zero]
    exact X24a.mulG_ne_zero hq (hh j)
  obtain ⟨t, ht⟩ := exists_nat_gt ((|(line cyc hq hh j 0).off f| + |M| + 3) / P)
  rw [div_lt_iff₀ hP0] at ht
  refine ⟨M + 2 + t * P, fun g hg => abs_le.2 ?_⟩
  have hf1 := le_abs_self ((line cyc hq hh j 0).off f)
  have hf2 := neg_abs_le ((line cyc hq hh j 0).off f)
  have hM1 := le_abs_self M
  constructor
  · obtain ⟨s, hs, hfar⟩ := lineSides_holds (line cyc hq hh j ((-(t : ℤ)) • X24b.rot (h j)))
    by_contra hcon
    refine hfar M (near_shift cyc hq hh j _ hM) f g ?_ ?_ (same_side cyc hq hh j _ hs hf hg).2.symm
    · rw [off_shift, ← hP]; push_cast; linarith
    · rw [off_shift, ← hP]; push_cast; linarith [not_le.1 hcon]
  · obtain ⟨s, hs, hfar⟩ := lineSides_holds (line cyc hq hh j ((t : ℤ) • X24b.rot (h j)))
    by_contra hcon
    refine hfar M (near_shift cyc hq hh j _ hM) g f ?_ ?_ (same_side cyc hq hh j _ hs hf hg).2
    · rw [off_shift, ← hP]; push_cast; linarith [not_le.1 hcon]
    · rw [off_shift, ← hP]; push_cast; linarith

/-- What is reached off the lifts is finite. -/
private theorem finite_off (hq : q ≠ 0) (hh : ∀ j, h j ≠ 0) (hdet : det2 (h 0) (h 1) ≠ 0) {f : Z2}
    (hf : f ∉ onGrid q cyc) :
    {g | Relation.ReflTransGen (fun a b => (∃ d, b = a + step d) ∧ b ∉ onGrid q cyc) f g}.Finite := by
  -- the two periods and the bounds of the two cross products
  set P : Fin 2 → Z2 := fun j => mulG q (h j) with hPdef
  have bound : ∀ j, ∃ S : ℝ, ∀ g,
      Relation.ReflTransGen (fun a b => (∃ d, b = a + step d) ∧ b ∉ onGrid q cyc) f g →
      |(g 1 : ℝ) * P j 0 - (g 0 : ℝ) * P j 1| ≤ S := by
    intro j
    obtain ⟨R, hR⟩ := strip cyc hq hh j hf
    set x := (line cyc hq hh j 0).X 0 with hx
    refine ⟨R * ‖toC (P j)‖ + |(x 1 : ℝ) * P j 0 - (x 0 : ℝ) * P j 1|, fun g hg => ?_⟩
    have hn : 0 < ‖toC (P j)‖ := X24b.norm_p_pos (line cyc hq hh j 0)
    have h1 := hR g hg
    rw [X24b.off_eq, abs_div, abs_of_pos (X24b.norm_p_pos (line cyc hq hh j 0))] at h1
    change |((g 1 - x 1 : ℝ) * P j 0 - (g 0 - x 0 : ℝ) * P j 1)| / ‖toC (P j)‖ ≤ R at h1
    rw [div_le_iff₀ hn] at h1
    have e : (g 1 : ℝ) * P j 0 - (g 0 : ℝ) * P j 1
        = ((g 1 - x 1 : ℝ) * P j 0 - (g 0 - x 0 : ℝ) * P j 1) + ((x 1 : ℝ) * P j 0 - (x 0 : ℝ) * P j 1) := by
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add h1 le_rfl)
  obtain ⟨S0, h0⟩ := bound 0
  obtain ⟨S1, h1⟩ := bound 1
  have hD : det2 (P 0) (P 1) ≠ 0 := by
    have e : det2 (P 0) (P 1) = (q 0 ^ 2 + q 1 ^ 2) * det2 (h 0) (h 1) := by
      simp [hPdef, det2, mulG]; ring
    rw [e]
    refine mul_ne_zero (fun h0 => ?_) hdet
    have a : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have b : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    refine hq (funext fun i => ?_)
    fin_cases i
    · exact a
    · exact b
  have hD1 : (1 : ℝ) ≤ |(det2 (P 0) (P 1) : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have coord : ∀ (x a b : ℝ) (g : Z2),
      Relation.ReflTransGen (fun a b => (∃ d, b = a + step d) ∧ b ∉ onGrid q cyc) f g →
      x * (det2 (P 0) (P 1) : ℝ) = ((g 1 : ℝ) * P 0 0 - (g 0 : ℝ) * P 0 1) * a
        - ((g 1 : ℝ) * P 1 0 - (g 0 : ℝ) * P 1 1) * b → |x| ≤ S0 * |a| + S1 * |b| := by
    intro x a b g hg e
    have s0 : 0 ≤ S0 := (abs_nonneg _).trans (h0 g hg)
    have s1 : 0 ≤ S1 := (abs_nonneg _).trans (h1 g hg)
    calc |x| ≤ |x| * |(det2 (P 0) (P 1) : ℝ)| := le_mul_of_one_le_right (abs_nonneg _) hD1
      _ = |x * (det2 (P 0) (P 1) : ℝ)| := (abs_mul _ _).symm
      _ ≤ _ := by
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (h0 g hg) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (h1 g hg) (abs_nonneg _))
  set K : ℝ := (S0 * |(P 1 0 : ℝ)| + S1 * |(P 0 0 : ℝ)|) + (S0 * |(P 1 1 : ℝ)| + S1 * |(P 0 1 : ℝ)|) with hK
  obtain ⟨N, hN⟩ := exists_nat_gt K
  refine (Set.Finite.pi (t := fun _ : Fin 2 => Set.Icc (-(N : ℤ)) N)
    fun _ => Set.finite_Icc _ _).subset fun g hg i _ => ?_
  have c0 : |(g 0 : ℝ)| ≤ S0 * |(P 1 0 : ℝ)| + S1 * |(P 0 0 : ℝ)| := by
    refine coord _ _ _ g hg ?_
    simp only [det2]; push_cast; ring
  have c1 : |(g 1 : ℝ)| ≤ S0 * |(P 1 1 : ℝ)| + S1 * |(P 0 1 : ℝ)| := by
    refine coord _ _ _ g hg ?_
    simp only [det2]; push_cast; ring
  have hi : |(g i : ℝ)| ≤ (N : ℝ) := by
    refine le_trans ?_ hN.le
    have a0 := abs_nonneg (g 0 : ℝ)
    have a1 := abs_nonneg (g 1 : ℝ)
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> rw [hK] <;> linarith
  have hz : |g i| ≤ (N : ℤ) := by exact_mod_cast hi
  exact Set.mem_Icc.2 (abs_le.1 hz)

end X5

/-- **The grid of two families of lifted cycles** (`cycleGrid`). -/
theorem cycleGrid_holds : cycleGrid := by
  intro q hq h cyc hdet
  have hh : ∀ j, h j ≠ 0 := by
    intro j h0
    apply hdet
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> simp [det2, h0]
  exact ⟨X5.connected cyc hq hh hdet, fun f hf => X5.finite_off cyc hq hh hdet hf⟩

end FinalRotors

#print axioms FinalRotors.cycleGrid_holds
