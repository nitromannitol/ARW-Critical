/-
The first round at which the odometer differs from the one-dimensional one: the odometer is
bounded below by the line of side twice the second smallest distance and above by the square and
by the line.
-/
module

public import DimRed.Later.Pieces
public import DimRed.Support.Symmetry

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

/-- Deleting all central coordinates. -/
theorem dyn_central (hC : CentralAll) (N t : ℕ) (hN : 1 ≤ N) (d : ℕ) (hd : 1 ≤ d) :
    ∀ (x : Site d) (a : Fin d), Folded N x → (∀ k, k ≠ a → x k = 1) →
      odoUnif d N t x = odoUnif 1 N t (fun _ => x a) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro x a _ _
    refine congrArg (odoUnif 1 N t) (funext fun i => ?_)
    rw [Subsingleton.elim i a]
  | succ d hd ih =>
    intro x a hx h
    have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne a
    obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
    rw [hC d N t hd hN x j hx (h j hj)]
    rw [ih (fun i => x (j.succAbove i)) a' (fun i => hx _) (fun k hk => h _ fun e =>
      hk (Fin.succAbove_right_injective (e.trans ha'.symm)))]
    rw [ha']

/-- Deleting all coordinates but two. -/
theorem dyn_two (hD : DeleteUpper) (N t : ℕ) (d : ℕ) (hd : 2 ≤ d) :
    ∀ (x : Site d), Folded N x → ∀ a b : Fin d, a ≠ b →
      odoUnif d N t x ≤ odoUnif 2 N t ![x a, x b] := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro x _ a b hab
    have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
    rcases two a with ha | ha <;> rcases two b with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha, hb]
      refine le_of_eq (congrArg (odoUnif 2 N t) (funext fun i => ?_))
      fin_cases i <;> rfl
    · rw [ha, hb]
      have h := odo_cubeSym 2 N (fun _ => 2 * ((2 : ℕ) : ℤ)) (fun _ _ _ => rfl) t
        (Equiv.swap 0 1) (fun _ => true) x
      have e : cubeSym 2 N (Equiv.swap 0 1) (fun _ => true) x = ![x 1, x 0] := by
        funext i
        fin_cases i <;> simp [cubeSym]
      rw [e] at h
      exact h.symm.le
    · exact absurd (ha.trans hb.symm) hab
  | succ d hd ih =>
    intro x hx a b hab
    have hex : ∃ j : Fin (d + 1), j ∉ ({a, b} : Finset (Fin (d + 1))) := by
      by_contra h
      have h' : ({a, b} : Finset (Fin (d + 1))) = Finset.univ :=
        Finset.eq_univ_iff_forall.2 fun j => by
          by_contra hj
          exact h ⟨j, hj⟩
      have h1 := congrArg Finset.card h'
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 : ({a, b} : Finset (Fin (d + 1))).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨j, hj⟩ := hex
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq (Ne.symm hj.1)
    obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (Ne.symm hj.2)
    have hne : a' ≠ b' := fun e => hab (by rw [← ha', ← hb', e])
    refine (hD d N t x j hx).trans ?_
    have h := ih (fun i => x (j.succAbove i)) (fun i => hx _) a' b' hne
    rwa [ha', hb'] at h

/-- Counts do not increase outwards, several steps at once. -/
theorem dyn_antitone (hA : AxisAntitone) (d N : ℕ) (c : ℤ) (t : ℕ) (x y : Site d)
    (h1 : ∀ i, 1 ≤ x i) (h : ∀ i, x i ≤ y i) :
    odo d N (fun _ => c) t y ≤ odo d N (fun _ => c) t x := by
  induction hn : ∑ i, (y i - x i).toNat using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : ∀ i, y i ≤ x i
    · have e : y = x := funext fun i => le_antisymm (hxy i) (h i)
      rw [e]
    · obtain ⟨i, hi⟩ := not_forall.1 hxy
      have hi : x i < y i := not_le.1 hi
      set y' : Site d := y - unit i with hy'
      have hyi : y' i = y i - 1 := by simp [hy', unit]
      have hyk : ∀ k, k ≠ i → y' k = y k := fun k hk => by simp [hy', unit, hk]
      have hle : ∀ k, x k ≤ y' k := by
        intro k
        by_cases hk : k = i
        · subst hk
          omega
        · rw [hyk k hk]
          exact h k
      have hlt : ∑ k, (y' k - x k).toNat < n := by
        rw [← hn]
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ _, by omega⟩
        by_cases hk : k = i
        · subst hk
          omega
        · rw [hyk k hk]
      have h2 := ih _ hlt y' hle rfl
      have h3 := hA d N c t y' i (le_trans (h1 i) (hle i))
      have e : y' + unit i = y := by rw [hy', sub_add_cancel]
      rw [e] at h3
      exact h3.trans h2

theorem firstDeviation_holds : LowerComparison → CentralAll → DeleteUpper → LineCompare →
    SquareTerm → AxisAntitone → LineDynamic → FirstDeviation := by
  intro hL hC hD hLC hQ hA _ d N x hx a b hab hsr hmin
  have hxa := hx a
  have hxb := hx b
  have hN : 1 ≤ N := by
    have : sideHalf N = (N + 1) / 2 := rfl
    omega
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 := Fin.val_ne_of_ne hab
    omega
  have hline : ∀ (t : ℕ) (i : Fin d),
      odoUnif 1 N t (fun _ => x i) = lineOdo N t (extDist N x i) := by
    intro t i
    refine congrArg (odoUnif 1 N t) (funext fun _ => ?_)
    unfold extDist
    ring
  constructor
  · intro hrM t
    rw [dyn_central hC N t hN d (by omega) x a hx (fun k hk => ?_), hline]
    have h1 := hmin k hk
    have h2 := hx k
    unfold extDist at h1 hrM
    omega
  · intro hrM tstar
    set s := extDist N x a with hs
    set r := extDist N x b with hr
    have hsx : s = (sideHalf N : ℤ) + 1 - x a := rfl
    have hrx : r = (sideHalf N : ℤ) + 1 - x b := rfl
    set rn : ℕ := r.toNat with hrn
    have hrnr : (rn : ℤ) = r := by omega
    have hs1 : 1 ≤ s := by omega
    have hrn1 : 1 ≤ rn := by omega
    have hrnM : rn < sideHalf N := by omega
    have hhalf : sideHalf (2 * rn) = rn := by
      unfold sideHalf
      omega
    have hlower : ∀ t : ℕ, lineOdo (2 * rn) t s ≤ odoUnif d N t x := by
      intro t
      set y : Site d := fun k => if k = a then x a else x b with hy
      have h1 : odoUnif d N t y ≤ odoUnif d N t x := by
        refine dyn_antitone hA d N _ t x y (fun i => (hx i).1) fun k => ?_
        by_cases hk : k = a
        · simp [hy, hk]
        · have h := hmin k hk
          unfold extDist at h
          simp only [hy, ite_eq_right hk]
          omega
      have hyF : Folded N y := by
        intro k
        by_cases hk : k = a
        · simp only [hy, ite_eq_left hk]
          exact hxa
        · simp only [hy, ite_eq_right hk]
          exact hxb
      have h2 := hL d 0 N rn hrn1 hrnM t y hyF (fun k => by
        by_cases hk : k = a
        · simp only [hy, ite_eq_left hk]
          omega
        · simp only [hy, ite_eq_right hk]
          omega)
      have hch : chips d 0 = fun _ => 2 * (d : ℤ) := by
        funext _
        simp [chips]
      rw [hch] at h2
      set z : Site d := fun i => y i - ((sideHalf N : ℤ) - (rn : ℤ)) with hz
      have hza : z a = (sideHalf (2 * rn) : ℤ) + 1 - s := by
        simp only [hz, hy, ite_eq_left, hhalf]
        omega
      have hzk : ∀ k, k ≠ a → z k = 1 := by
        intro k hk
        simp only [hz, hy, ite_eq_right hk]
        omega
      have hzF : Folded (2 * rn) z := by
        intro k
        rw [hhalf]
        by_cases hk : k = a
        · rw [hk, hza, hhalf]
          omega
        · rw [hzk k hk]
          omega
      have h3 := dyn_central hC (2 * rn) t (by omega) d (by omega) z a hzF hzk
      have h4 : odoUnif 1 (2 * rn) t (fun _ => z a) = lineOdo (2 * rn) t s := by
        rw [hza]
        rfl
      rw [← h4, ← h3]
      exact h2.trans h1
    have hsquare : ∀ t : ℕ, odoUnif d N t x ≤ odoUnif 2 N t ![x a, x b] :=
      fun t => dyn_two hD N t d hd x hx a b hab
    have hupper : ∀ t : ℕ, odoUnif d N t x ≤ lineOdo N t s := by
      intro t
      refine (hsquare t).trans ?_
      have hF : Folded N (![x a, x b] : Site 2) := by
        intro i
        fin_cases i
        · exact hxa
        · exact hxb
      have h := hD 1 N t ![x a, x b] 1 hF
      have e : (fun i : Fin 1 => (![x a, x b] : Site 2) ((1 : Fin 2).succAbove i))
          = fun _ => x a := by
        funext i
        fin_cases i
        rfl
      rw [e, hline] at h
      exact h
    have hcmp := hLC N rn hrnM s hs1 (by omega)
    have ht : ((rn : ℤ) ^ 2 + rn - s + 2).toNat = tstar := by
      rw [hrnr]
    simp only [ht] at hcmp
    obtain ⟨heq, _, hjump⟩ := hcmp
    constructor
    · intro t htt
      refine le_antisymm (hupper t) ?_
      rw [← heq t htt]
      exact hlower t
    · intro h
      have hsq := hQ N rn hrnM s hs1 (by omega)
      rw [ht, hrnr] at hsq
      have e : (![(sideHalf N : ℤ) + 1 - s, (sideHalf N : ℤ) + 1 - r] : Site 2)
          = ![x a, x b] := by
        rw [show (sideHalf N : ℤ) + 1 - s = x a by omega,
          show (sideHalf N : ℤ) + 1 - r = x b by omega]
      rw [e] at hsq
      have h1 := (hsquare tstar).trans hsq
      rw [h, hjump, hrnr] at h1
      omega

end DimRed.Later
