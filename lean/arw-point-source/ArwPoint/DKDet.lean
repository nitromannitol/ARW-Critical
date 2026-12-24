/-
If a site of an empty box makes a jump while no site of the box, or next to it, makes `K` jumps,
then the box alone, fed with `2 d K` particles on its inner boundary and stabilized with at most
`K` jumps per site, still makes a jump there.
-/
import ArwPoint.PiecesB
import ArwPoint.SubStab

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwPoint

variable {d : ℕ}

/-- The states on `B` after a list depend only on the initial particles on `B`. -/
theorem runList_congr_on (B : Finset (Site d)) (h h₂ : Site d → ℕ) (ins : Site d → ℕ → Instr d)
    (hh : ∀ z ∈ B, h z = h₂ z) (m : List (Site d)) :
    ∀ z ∈ B, (runList d (h, ins) m).1 z = (runList d (h₂, ins) m).1 z := by
  induction m using List.reverseRecOn with
  | nil =>
    intro z hz
    change some (h z) = some (h₂ z)
    rw [hh z hz]
  | append_singleton m a ih =>
    intro z hz
    rw [runList_snoc, runList_snoc]
    dsimp only [toppleAt]
    rw [runList_snd, runList_snd]
    cases ins a (m.count a) with
    | none =>
      simp only [useInstr]
      by_cases hza : z = a
      · subst hza
        rw [Function.update_self, Function.update_self, ih z hz]
      · rw [Function.update_of_ne hza, Function.update_of_ne hza]
        exact ih z hz
    | some p =>
      simp only [useInstr]
      by_cases hzw : z = nbr a p
      · subst hzw
        rw [Function.update_self, Function.update_self, Function.update_of_ne (nbr_ne a p),
          Function.update_of_ne (nbr_ne a p), ih _ hz]
      by_cases hza : z = a
      · subst hza
        rw [Function.update_of_ne hzw, Function.update_self, Function.update_of_ne hzw,
          Function.update_self, ih _ hz]
      rw [Function.update_of_ne hzw, Function.update_of_ne hza, Function.update_of_ne hzw,
        Function.update_of_ne hza]
      exact ih z hz

/-- A list legal for `B` stays legal if the particles are changed outside `B`. -/
theorem legal_congr_on (B : Finset (Site d)) (h h₂ : Site d → ℕ) (ins : Site d → ℕ → Instr d)
    (hh : ∀ z ∈ B, h z = h₂ z) (l : List (Site d)) (hl : Legal d B (h, ins) l) :
    Legal d B (h₂, ins) l := by
  intro k hk
  obtain ⟨hmem, hact⟩ := hl k hk
  refine ⟨hmem, ?_⟩
  rwa [runList_congr_on B h h₂ ins hh (l.take k) _ hmem] at hact

/-- A coordinate changes by at most one in a step to a neighbour. -/
theorem abs_nbr_sub_le (z : Site d) (e : Fin d × Bool) (k : Fin d) : |nbr z e k - z k| ≤ 1 := by
  obtain ⟨i, b⟩ := e
  simp only [nbr]
  by_cases h : k = i
  · subst h
    rw [Function.update_self]
    cases b <;> simp
  · rw [Function.update_of_ne h]
    simp

theorem DKDet_holds : DKDet := by
  intro _ hcap d _ _ lam _ K hK ins hinf V h x hBV hzero hodo hx
  set B := nbox x (K ^ 2) with hB
  -- a finite set inside `V` with a jump at `x`
  obtain ⟨Q, hQ⟩ := lt_iSup_iff.1 (lt_of_lt_of_le (zero_lt_one (α := ℕ∞)) hx)
  obtain ⟨hQV, hQx⟩ := lt_iSup_iff.1 hQ
  have hjumps : ∀ y ∈ nbox x (K ^ 2 + 1), (arwModel d lam).jumps Q h ins y < K := fun y hy =>
    lt_of_le_of_lt (le_iSup₂_of_le Q hQV le_rfl) (hodo y hy)
  have hfin : ∀ y ∈ nbox x (K ^ 2 + 1), odoV d Q (h, ins) y ≠ ⊤ := by
    intro y hy htop
    have h1 := hjumps y hy
    change (if odoV d Q (h, ins) y = ⊤ then ⊤
      else (jumpsOut d (h, ins) y (odoV d Q (h, ins) y).toNat : ℕ∞)) < K at h1
    rw [ite_eq_left htop] at h1
    exact not_top_lt h1
  have hbig : ∀ z, z ∈ B → z ∈ nbox x (K ^ 2 + 1) := by
    intro z hz
    simp only [hB, nbox, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
    intro i
    have := hz i
    push_cast at this ⊢
    omega
  have hxB : x ∈ B := by
    simp only [hB, nbox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    constructor <;> linarith [Int.natCast_nonneg (K ^ 2)]
  set n := (odoV d Q (h, ins) x).toNat with hn
  have hnx : 1 ≤ jumpsOut d (h, ins) x n := by
    change 0 < (if odoV d Q (h, ins) x = ⊤ then ⊤
      else (jumpsOut d (h, ins) x (odoV d Q (h, ins) x).toNat : ℕ∞)) at hQx
    rw [ite_eq_right (hfin x (hbig x hxB))] at hQx
    exact_mod_cast hQx
  have hn0 : 0 < n := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0] at hnx
    simp [jumpsOut] at hnx
  obtain ⟨l, hl, hln⟩ : ∃ l, Legal d Q (h, ins) l ∧ n ≤ l.count x := by
    have h1 : ((n - 1 : ℕ) : ℕ∞) < odoV d Q (h, ins) x := by
      rw [← ENat.natCast_toNat (hfin x (hbig x hxB)), ← hn]
      exact_mod_cast Nat.sub_lt hn0 one_pos
    obtain ⟨l, hl⟩ := lt_iSup_iff.1 h1
    obtain ⟨hleg, hlt⟩ := lt_iSup_iff.1 hl
    have : n - 1 < l.count x := by exact_mod_cast hlt
    exact ⟨l, hleg, by omega⟩
  have hfew : ∀ y ∈ nbox x (K ^ 2 + 1), jumpsOut d (h, ins) y (l.count y) < K := by
    intro y hy
    have hcount : l.count y ≤ (odoV d Q (h, ins) y).toNat := by
      have hle : (l.count y : ℕ∞) ≤ odoV d Q (h, ins) y := le_iSup₂_of_le l hl le_rfl
      rw [← ENat.natCast_toNat (hfin y hy)] at hle
      exact_mod_cast hle
    have h1 := hjumps y hy
    change (if odoV d Q (h, ins) y = ⊤ then ⊤
      else (jumpsOut d (h, ins) y (odoV d Q (h, ins) y).toNat : ℕ∞)) < K at h1
    rw [ite_eq_right (hfin y hy)] at h1
    have h2 : jumpsOut d (h, ins) y (odoV d Q (h, ins) y).toNat < K := by exact_mod_cast h1
    refine lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ ?_)) h2
    exact Finset.range_mono hcount
  -- restrict to the box
  obtain ⟨hres, -⟩ := restrict_run Q B h ins l hl
  set h' := fun z => h z + ∑ y ∈ (Finset.univ.image (nbr z)).filter (fun y => y ∉ B),
    jumpsTo d (h, ins) y z (l.count y) with hh'
  set h₂ := fun z => if z ∈ B then h' z else 0 with hh₂
  set lB := l.filter (· ∈ B) with hlB
  have hres₂ : Legal d B (h₂, ins) lB :=
    legal_congr_on B h' h₂ ins (fun z hz => (ite_eq_left hz).symm) lB hres
  have hcountB : ∀ y ∈ B, lB.count y = l.count y := fun y hy =>
    List.count_filter (by simpa using hy)
  have hcapl : CapLegal d B K (h₂, ins) lB := by
    refine ⟨hres₂, fun k hk => ?_⟩
    have hmem : lB[k] ∈ B := (hres₂ k hk).1
    refine lt_of_le_of_lt ?_ (hfew _ (hbig _ hmem))
    refine Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ?_))
    exact le_trans ((List.take_sublist k lB).count_le _) (hcountB _ hmem).le
  have hle : ∀ z, h₂ z ≤ dkInput d K x z := by
    intro z
    by_cases hz : z ∈ B
    swap
    · simp [hh₂, hz]
    have e1 : h₂ z = ∑ y ∈ (Finset.univ.image (nbr z)).filter (fun y => y ∉ B),
        jumpsTo d (h, ins) y z (l.count y) := by
      simp only [hh₂, hh', ite_eq_left hz, hzero z hz, zero_add]
    by_cases hbd : supNorm (z - x) = K ^ 2
    · have e2 : dkInput d K x z = 2 * d * K := by
        unfold dkInput
        exact ite_eq_left ⟨hz, hbd⟩
      rw [e1, e2]
      have hterm : ∀ y ∈ (Finset.univ.image (nbr z)).filter (fun y => y ∉ B),
          jumpsTo d (h, ins) y z (l.count y) ≤ K := by
        intro y hy
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hy).1
        have hy' : nbr z e ∈ nbox x (K ^ 2 + 1) := by
          simp only [hB, nbox, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
          intro i
          have h1 := hz i
          have h2 := abs_le.1 (abs_nbr_sub_le z e i)
          push_cast at h1 ⊢
          omega
        refine le_trans (Finset.card_le_card fun j hj => ?_) (hfew _ hy').le
        rw [Finset.mem_filter] at hj ⊢
        obtain ⟨p, hp, -⟩ := hj.2
        exact ⟨hj.1, by rw [hp]; exact Option.some_ne_none p⟩
      refine le_trans (Finset.sum_le_card_nsmul _ _ K hterm) ?_
      rw [smul_eq_mul]
      refine Nat.mul_le_mul_right K (le_trans (Finset.card_filter_le _ _)
        (le_trans Finset.card_image_le ?_))
      simp [mul_comm]
    · have hsup : supNorm (z - x) ≤ K ^ 2 := by
        refine Finset.sup_le fun i _ => ?_
        have h1 := hz
        simp only [hB, nbox, Fintype.mem_piFinset, Finset.mem_Icc] at h1
        have h2 := h1 i
        rw [Pi.sub_apply]
        omega
      have hlt : ∀ i, (z i - x i).natAbs < K ^ 2 := fun i =>
        lt_of_le_of_lt (Finset.le_sup (f := fun k => ((z - x) k).natAbs) (Finset.mem_univ i))
          (lt_of_le_of_ne hsup hbd)
      have hempty : (Finset.univ.image (nbr z)).filter (fun y => y ∉ B) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun y hy => ?_
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hy
        rw [not_not]
        simp only [hB, nbox, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have h1 := hlt i
        have h2 := abs_le.1 (abs_nbr_sub_le z e i)
        omega
      rw [e1, hempty]
      simp
  obtain ⟨hC, -, hmono, -⟩ := hcap d B K (dkInput d K x) ins hinf
  have h1 := (hcap d B K h₂ ins hinf).2.2.1 B (dkInput d K x) subset_rfl hle x
  have h2 : (lB.count x : ℕ∞) ≤ capCount d B K (h₂, ins) x := le_iSup₂_of_le lB hcapl le_rfl
  have h3 : (n : ℕ∞) ≤ capCount d B K (dkInput d K x, ins) x := by
    refine le_trans ?_ (le_trans h2 h1)
    rw [hcountB x hxB]
    exact_mod_cast hln
  have h4 : n ≤ (capCount d B K (dkInput d K x, ins) x).toNat := by
    have := ENat.toNat_le_toNat h3 (hC x).1
    simpa using this
  change 1 ≤ capJumps d B K (dkInput d K x, ins) x
  refine le_trans hnx ?_
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h4))

end ArwPoint
