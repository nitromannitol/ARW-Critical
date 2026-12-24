/-
One particle per site and independent fair phases sample the stationary law of the driven chain.

The single departures are run as a chain which chooses an unstable site and sends one particle.
The probability of ending with a given pattern does not depend on the choice of the site. An extra
particle which is walked out of the set first changes only the phases, by a map which keeps their
law; added after stabilization it is one step of the driven chain. The driven chain has one
stationary law.
-/
import PairedD1.Density.Statements
import Thermodynamic.Sandpile.StatInvariant
import Thermodynamic.Sandpile.Unique

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open ArwThermodynamic.Sandpile (conf ends run step topple send stackLaw arrN arrN_mono
  IsStationary statVec statInvariant_holds stationaryUnique_holds)
open scoped ENNReal Classical

namespace ArwPaired
namespace PhaseSamplingAux

variable {V : Finset (Site 1)}

/-- Particles and phases on `V`. -/
abbrev St (V : Finset (Site 1)) : Type := (V → ℕ) × (V → Bool)

/-- Directions on `V`. -/
abbrev Stacks (V : Finset (Site 1)) : Type := V → ℕ → Fin 1 × Bool

/-- One particle leaves `z` in the direction `a`; the phase of `z` flips. -/
def dp (z : V) (a : Fin 1 × Bool) (s : St V) : St V :=
  (fun j => Function.update s.1 z (s.1 z - 1) j
      + if (j : Site 1) = nbr (z : Site 1) a then 1 else 0,
    Function.update s.2 z (!s.2 z))

def Leg (z : V) (s : St V) : Prop := 2 ≤ s.1 z ∨ 1 ≤ s.1 z ∧ s.2 z = true

def Stab (s : St V) : Prop := ∀ z : V, ¬ Leg z s

def pat (s : St V) : V → Bool := fun z => decide (s.1 z = 1)

lemma nbr_ne (x : Site 1) (a : Fin 1 × Bool) : nbr x a ≠ x := by
  intro h
  have h1 := congrFun h a.1
  simp only [nbr, Function.update_self] at h1
  split_ifs at h1 <;> omega

lemma one_le_of_Leg {z : V} {s : St V} (h : Leg z s) : 1 ≤ s.1 z := by
  rcases h with h | h
  · omega
  · exact h.1

lemma Leg_dp {z w : V} (a : Fin 1 × Bool) {s : St V} (hwz : w ≠ z) (h : Leg w s) :
    Leg w (dp z a s) := by
  have h1 : s.1 w ≤ (dp z a s).1 w := by
    simp only [dp, Function.update_of_ne hwz]
    omega
  have h2 : (dp z a s).2 w = s.2 w := by simp [dp, Function.update_of_ne hwz]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (h.trans h1)
  · exact Or.inr ⟨h.trans h1, h2.trans h'⟩

lemma dp_comm {z w : V} (a b : Fin 1 × Bool) {s : St V} (hwz : w ≠ z) (hz : 1 ≤ s.1 z)
    (hw : 1 ≤ s.1 w) : dp w b (dp z a s) = dp z a (dp w b s) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · rcases eq_or_ne j z with h1 | h1
    · subst h1
      simp only [dp, Function.update_self, Function.update_of_ne hwz.symm]
      split_ifs <;> omega
    · rcases eq_or_ne j w with h2 | h2
      · subst h2
        simp only [dp, Function.update_self, Function.update_of_ne hwz]
        split_ifs <;> omega
      · simp only [dp, Function.update_of_ne h1, Function.update_of_ne h2]
        omega
  · simp only [dp, Function.update_of_ne hwz, Function.update_of_ne hwz.symm]
    exact Function.update_comm hwz.symm _ _ _

/-! ### The chain -/

/-- The mean over the two directions. -/
noncomputable def av (f : Fin 1 × Bool → ℝ≥0∞) : ℝ≥0∞ := ∑ a, 2⁻¹ * f a

lemma av_eq (f : Fin 1 × Bool → ℝ≥0∞) : av f = 2⁻¹ * f (0, false) + 2⁻¹ * f (0, true) := by
  simp [av, Fintype.sum_prod_type, add_comm]

lemma av_const (c : ℝ≥0∞) : av (fun _ => c) = c := by
  rw [av_eq, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

lemma av_comm (g : Fin 1 × Bool → Fin 1 × Bool → ℝ≥0∞) :
    (av fun a => av fun b => g a b) = av fun b => av fun a => g a b := by
  simp only [av, Finset.mul_sum]
  exact Finset.sum_comm

lemma av_mono {f g : Fin 1 × Bool → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : av f ≤ av g := by
  unfold av
  exact Finset.sum_le_sum fun a _ => by gcongr; exact h a

lemma av_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 1 × Bool → ℝ≥0∞) :
    ∑ i ∈ s, av (f i) = av fun a => ∑ i ∈ s, f i a := by
  simp only [av, Finset.mul_sum]
  exact Finset.sum_comm

lemma av_mul (f : Fin 1 × Bool → ℝ≥0∞) (c : ℝ≥0∞) : av f * c = av fun a => f a * c := by
  simp only [av, Finset.sum_mul, mul_assoc]

lemma toReal_av (f : Fin 1 × Bool → ℝ≥0∞) (hf : ∀ a, f a ≠ ⊤) :
    (av f).toReal = ∑ a, (1 / 2 : ℝ) * (f a).toReal := by
  unfold av
  rw [ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) (hf a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul]
  norm_num

/-- The probability of being stable with the pattern `y` within `k` departures. -/
noncomputable def F (y : V → Bool) : ℕ → St V → ℝ≥0∞
  | 0, s => if Stab s ∧ pat s = y then 1 else 0
  | k + 1, s =>
    if h : ∃ z, Leg z s then av fun a => F y k (dp h.choose a s)
    else if Stab s ∧ pat s = y then 1 else 0

lemma F_stab (y : V → Bool) (k : ℕ) {s : St V} (hs : Stab s) :
    F y k s = if pat s = y then 1 else 0 := by
  cases k with
  | zero => simp [F, hs]
  | succ k =>
    have h : ¬ ∃ z, Leg z s := not_exists.2 hs
    rw [F, dite_eq_right h]
    simp [hs]

/-- The choice of the site does not matter. -/
lemma F_succ (y : V → Bool) (k : ℕ) (s : St V) (z : V) (h : Leg z s) :
    F y (k + 1) s = av fun a => F y k (dp z a s) := by
  induction k generalizing s z with
  | zero =>
    have hex : ∃ w, Leg w s := ⟨z, h⟩
    rw [F, dite_eq_left hex]
    rcases eq_or_ne hex.choose z with hc | hc
    · rw [hc]
    · have h0 : ∀ (w w' : V) a, w' ≠ w → Leg w' s → F y 0 (dp w a s) = 0 := by
        intro w w' a hw hw'
        rw [F, ite_eq_right]
        exact fun hh => hh.1 w' (Leg_dp a hw hw')
      have h1 : ∀ a, F y 0 (dp hex.choose a s) = 0 := fun a => h0 _ z a hc.symm h
      have h2 : ∀ a, F y 0 (dp z a s) = 0 := fun a => h0 z _ a hc hex.choose_spec
      simp only [h1, h2]
  | succ k ih =>
    have hex : ∃ w, Leg w s := ⟨z, h⟩
    rw [F, dite_eq_left hex]
    rcases eq_or_ne hex.choose z with hc | hc
    · rw [hc]
    · have hcl := hex.choose_spec
      generalize hex.choose = c at hc hcl ⊢
      have h1 : ∀ a, F y (k + 1) (dp c a s) = av fun b => F y k (dp c a (dp z b s)) := by
        intro a
        rw [ih _ z (Leg_dp a hc.symm h)]
        refine congrArg av (funext fun b => ?_)
        rw [dp_comm a b hc.symm (one_le_of_Leg hcl) (one_le_of_Leg h)]
      have h2 : ∀ b, F y (k + 1) (dp z b s) = av fun a => F y k (dp c a (dp z b s)) :=
        fun b => ih _ c (Leg_dp b hc hcl)
      simp only [h1, h2]
      exact av_comm _

lemma F_mono (y : V → Bool) (s : St V) : Monotone fun k => F y k s := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k generalizing s with
  | zero =>
    by_cases h : ∃ z, Leg z s
    · have h' : ¬ (Stab s ∧ pat s = y) := fun hh => h.elim fun z hz => hh.1 z hz
      simp [F, h']
    · rw [F_stab y _ (not_exists.1 h), F_stab y _ (not_exists.1 h)]
  | succ k ih =>
    by_cases h : ∃ z, Leg z s
    · obtain ⟨z, hz⟩ := h
      rw [F_succ y _ s z hz, F_succ y _ s z hz]
      exact av_mono fun a => ih _
    · rw [F_stab y _ (not_exists.1 h), F_stab y _ (not_exists.1 h)]

/-- The probability of ending with the pattern `y`. -/
noncomputable def G (y : V → Bool) (s : St V) : ℝ≥0∞ := ⨆ k, F y k s

lemma G_stab (y : V → Bool) {s : St V} (hs : Stab s) : G y s = if pat s = y then 1 else 0 := by
  unfold G
  simp only [F_stab y _ hs, iSup_const]

lemma G_dp (y : V → Bool) {s : St V} {z : V} (h : Leg z s) :
    G y s = av fun a => G y (dp z a s) := by
  unfold G av
  rw [← (F_mono y s).iSup_nat_add 1]
  simp only [F_succ y _ s z h, av, ENNReal.mul_iSup]
  refine (ENNReal.finsetSum_iSup_of_monotone fun a => ?_).symm
  intro i j hij
  show 2⁻¹ * F y i (dp z a s) ≤ 2⁻¹ * F y j (dp z a s)
  gcongr
  exact F_mono y _ hij

lemma sum_F_le (k : ℕ) (s : St V) : ∑ y, F y k s ≤ 1 := by
  have h0 : ∀ s : St V, (∑ y : V → Bool, if Stab s ∧ pat s = y then (1 : ℝ≥0∞) else 0) ≤ 1 := by
    intro s
    by_cases hs : Stab s <;> simp [hs]
  induction k generalizing s with
  | zero => simpa only [F] using h0 s
  | succ k ih =>
    by_cases h : ∃ z, Leg z s
    · obtain ⟨z, hz⟩ := h
      simp only [F_succ _ k s z hz]
      rw [av_sum]
      exact (av_mono fun a => ih _).trans (av_const 1).le
    · have h' : ∀ y, F y (k + 1) s = if Stab s ∧ pat s = y then 1 else 0 := by
        intro y
        rw [F, dite_eq_right h]
      simp only [h']
      exact h0 s

lemma sum_G_le (s : St V) : ∑ y, G y s ≤ 1 := by
  unfold G
  rw [ENNReal.finsetSum_iSup_of_monotone fun y => F_mono y s]
  exact iSup_le fun k => sum_F_le k s

lemma G_le_one (y : V → Bool) (s : St V) : G y s ≤ 1 :=
  (Finset.single_le_sum (f := fun y => G y s) (fun _ _ => zero_le) (Finset.mem_univ y)).trans
    (sum_G_le s)

lemma G_ne_top (y : V → Bool) (s : St V) : G y s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (G_le_one y s)

/-! ### Maximum principles -/

/-- The number of sites of `V` which are not to the right of `j`. -/
def ht (j : V) : ℕ := (V.filter fun x => x 0 ≤ (j : Site 1) 0).card

lemma ht_pos (j : V) : 1 ≤ ht j :=
  Finset.card_pos.2 ⟨j.1, Finset.mem_filter.2 ⟨j.2, le_rfl⟩⟩

lemma ht_left (z w : V) (h : (w : Site 1) = nbr (z : Site 1) (0, false)) : ht w < ht z := by
  have h0 : (w : Site 1) 0 = (z : Site 1) 0 - 1 := by
    rw [h]
    simp [nbr, sub_eq_add_neg]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨z.1, ?_, ?_⟩)
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩
  · exact Finset.mem_filter.2 ⟨z.2, le_rfl⟩
  · rw [Finset.mem_filter]
    intro hh
    omega

lemma sum_nbr {M : Type*} [AddCommMonoid M] (g : V → M) (z : V) (a : Fin 1 × Bool) :
    (∑ j : V, if (j : Site 1) = nbr (z : Site 1) a then g j else 0)
      = if h : nbr (z : Site 1) a ∈ V then g ⟨_, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨_, h⟩ : V)]
    · rw [ite_eq_left rfl]
    · intro j _ hj
      exact ite_eq_right fun hh => hj (Subtype.ext hh)
    · simp
  · exact Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun hh : (j : Site 1) = nbr (z : Site 1) a => h (hh ▸ j.2)

lemma dp_bal (z : V) (a : Fin 1 × Bool) {s : St V} (hz : 1 ≤ s.1 z) (j : V) :
    (dp z a s).1 j + (if j = z then 1 else 0)
      = s.1 j + if (j : Site 1) = nbr (z : Site 1) a then 1 else 0 := by
  rcases eq_or_ne j z with h | h
  · subst h
    simp only [dp, Function.update_self, ite_true]
    omega
  · simp only [dp, Function.update_of_ne h, ite_eq_right h, add_zero]

lemma sum_dp (g : V → ℕ) (z : V) (a : Fin 1 × Bool) {s : St V} (hz : 1 ≤ s.1 z) :
    (∑ j, (dp z a s).1 j * g j) + g z
      = (∑ j, s.1 j * g j) + if h : nbr (z : Site 1) a ∈ V then g ⟨_, h⟩ else 0 := by
  have h1 : ∀ j : V, (dp z a s).1 j * g j + (if j = z then g j else 0)
      = s.1 j * g j + if (j : Site 1) = nbr (z : Site 1) a then g j else 0 := by
    intro j
    have h2 := congrArg (· * g j) (dp_bal z a hz j)
    simpa only [add_mul, ite_mul, one_mul, zero_mul] using h2
  have h3 := Finset.sum_congr (rfl : (Finset.univ : Finset V) = _) fun j _ => h1 j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ z g,
    ite_eq_left (Finset.mem_univ z), sum_nbr g z a] at h3
  exact h3

/-- A function which is harmonic for the departures and vanishes on the stable states is not
positive. -/
lemma chain_le (P : St V → Prop) (hP : ∀ t z a, P t → Leg z t → P (dp z a t)) (d : St V → ℝ)
    (h0 : ∀ t, P t → Stab t → d t = 0)
    (hh : ∀ t z, P t → Leg z t → d t = ∑ a, (1 / 2 : ℝ) * d (dp z a t)) (s : St V)
    (hs : P s) : d s ≤ 0 := by
  set N := ∑ j, s.1 j with hN
  set S : Finset (St V) := ((Fintype.piFinset fun _ : V => Finset.range (N + 1)) ×ˢ
    (Finset.univ : Finset (V → Bool))).filter fun t => P t ∧ ∑ j, t.1 j ≤ N with hS
  have hmem : ∀ t : St V, P t → ∑ j, t.1 j ≤ N → t ∈ S := by
    intro t h1 h2
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => ?_,
      Finset.mem_univ _⟩, h1, h2⟩
    exact Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := t.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h2))
  have hsS : s ∈ S := hmem s hs le_rfl
  obtain ⟨t, htS, htmax⟩ := S.exists_max_image d ⟨s, hsS⟩
  obtain ⟨u, hu, humin⟩ := (S.filter fun x => d x = d t).exists_min_image
    (fun x => ∑ j, x.1 j * ht j) ⟨t, Finset.mem_filter.2 ⟨htS, rfl⟩⟩
  rw [Finset.mem_filter] at hu
  obtain ⟨huS, hud⟩ := hu
  obtain ⟨-, huP, huN⟩ := Finset.mem_filter.1 huS
  refine (htmax s hsS).trans (hud ▸ ?_)
  by_contra hpos
  have hun : ¬ Stab u := fun h => hpos (h0 u huP h).le
  obtain ⟨z, hz⟩ : ∃ z, Leg z u := by
    by_contra h
    exact hun (not_exists.1 h)
  have hz1 := one_le_of_Leg hz
  have hin : ∀ a, dp z a u ∈ S := by
    intro a
    refine hmem _ (hP u z a huP hz) (le_trans ?_ huN)
    have h1 := sum_dp (fun _ => 1) z a hz1
    simp only [mul_one] at h1
    split_ifs at h1 <;> omega
  have hle : ∀ a, d (dp z a u) ≤ d u := fun a => hud ▸ htmax _ (hin a)
  have hsum := hh u z huP hz
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool] at hsum
  have hleft : d (dp z (0, false) u) = d u := by
    have h1 := hle (0, false)
    have h2 := hle (0, true)
    linarith
  have hmin := humin (dp z (0, false) u) (Finset.mem_filter.2 ⟨hin _, hleft.trans hud⟩)
  have h1 := sum_dp ht z (0, false) hz1
  have h2 : (if h : nbr (z : Site 1) (0, false) ∈ V then ht (⟨_, h⟩ : V) else 0) < ht z := by
    split_ifs with h
    · exact ht_left z _ rfl
    · exact ht_pos z
  omega

lemma chain_eq (P : St V → Prop) (hP : ∀ t z a, P t → Leg z t → P (dp z a t)) (f g : St V → ℝ)
    (h0 : ∀ t, P t → Stab t → f t = g t)
    (hf : ∀ t z, P t → Leg z t → f t = ∑ a, (1 / 2 : ℝ) * f (dp z a t))
    (hg : ∀ t z, P t → Leg z t → g t = ∑ a, (1 / 2 : ℝ) * g (dp z a t)) (s : St V)
    (hs : P s) : f s = g s := by
  have h1 := chain_le P hP (fun t => f t - g t) (fun t ht hst => sub_eq_zero.2 (h0 t ht hst))
    (fun t z ht hz => by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← hf t z ht hz, ← hg t z ht hz]) s hs
  have h2 := chain_le P hP (fun t => g t - f t) (fun t ht hst => sub_eq_zero.2 (h0 t ht hst).symm)
    (fun t z ht hz => by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← hf t z ht hz, ← hg t z ht hz]) s hs
  linarith

/-- The stabilization ends. -/
lemma sum_G (s : St V) : ∑ y, G y s = 1 := by
  have hfin : ∀ t : St V, ∑ y, G y t ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (sum_G_le t)
  have h := chain_eq (V := V) (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun t => (∑ y, G y t).toReal) (fun _ => 1) ?_ ?_ ?_ s trivial
  · rw [← ENNReal.ofReal_toReal (hfin s), h, ENNReal.ofReal_one]
  · intro t _ hst
    simp [G_stab _ hst]
  · intro t z _ hz
    have h1 : ∑ y, G y t = av fun a => ∑ y, G y (dp z a t) := by
      rw [← av_sum]
      exact Finset.sum_congr rfl fun y _ => G_dp y hz
    show (∑ y, G y t).toReal = _
    rw [h1, toReal_av _ fun a => hfin _]
  · intro t z _ _
    simp

/-! ### One more particle, after the stabilization -/

/-- One more particle at `x`. -/
def add (x : V) (s : St V) : St V := (fun j => s.1 j + if j = x then 1 else 0, s.2)

/-- A site of phase one is not empty. -/
def Inv (s : St V) : Prop := ∀ j, s.2 j = true → 1 ≤ s.1 j

lemma Leg_add {z : V} (x : V) {s : St V} (h : Leg z s) : Leg z (add x s) := by
  have h1 : s.1 z ≤ (add x s).1 z := Nat.le_add_right _ _
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (h.trans h1)
  · exact Or.inr ⟨h.trans h1, h'⟩

lemma dp_add (z x : V) (a : Fin 1 × Bool) {s : St V} (hz : 1 ≤ s.1 z) :
    dp z a (add x s) = add x (dp z a s) := by
  refine Prod.ext (funext fun j => ?_) rfl
  have h1 := dp_bal z a hz j
  have h2 := dp_bal (s := add x s) z a (hz.trans (Nat.le_add_right _ _)) j
  have h3 : (add x s).1 j = s.1 j + if j = x then 1 else 0 := rfl
  have h4 : (add x (dp z a s)).1 j = (dp z a s).1 j + if j = x then 1 else 0 := rfl
  omega

lemma Inv_dp (t : St V) (z : V) (a : Fin 1 × Bool) (ht : Inv t) (hz : Leg z t) :
    Inv (dp z a t) := by
  intro j hj
  rcases eq_or_ne j z with h | h
  · subst h
    have h1 : t.2 j = false := by simpa [dp] using hj
    have h2 : 2 ≤ t.1 j := by
      rcases hz with hz | hz
      · exact hz
      · rw [h1] at hz
        exact absurd hz.2 Bool.false_ne_true
    simp only [dp, Function.update_self]
    omega
  · have h1 : t.2 j = true := by simpa [dp, Function.update_of_ne h] using hj
    have h2 := ht j h1
    simp only [dp, Function.update_of_ne h]
    omega

lemma eq_conf_of_Stab {t : St V} (hi : Inv t) (hs : Stab t) :
    t = (conf (pat t), fun _ => false) := by
  have h1 : ∀ j, t.2 j = false := by
    intro j
    rw [← Bool.not_eq_true]
    intro h
    exact hs j (Or.inr ⟨hi j h, h⟩)
  refine Prod.ext (funext fun j => ?_) (funext h1)
  have h2 : t.1 j < 2 := Nat.lt_of_not_le fun h => hs j (Or.inl h)
  show t.1 j = if pat t j then 1 else 0
  unfold pat
  by_cases h : t.1 j = 1
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    omega

lemma G_add (x : V) (y : V → Bool) (s : St V) (hs : Inv s) :
    G y (add x s) = ∑ y', G y' s * G y (add x (conf y', fun _ => false)) := by
  set H : (V → Bool) → ℝ≥0∞ := fun y' => G y (add x (conf y', fun _ => false)) with hH
  have hfin : ∀ t : St V, ∑ y', G y' t * H y' ≠ ⊤ := by
    intro t
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans ?_ (sum_G_le t))
    exact Finset.sum_le_sum fun y' _ => mul_le_of_le_one_right zero_le (G_le_one _ _)
  have h := chain_eq (V := V) Inv Inv_dp (fun t => (G y (add x t)).toReal)
    (fun t => (∑ y', G y' t * H y').toReal) ?_ ?_ ?_ s hs
  · exact (ENNReal.toReal_eq_toReal_iff' (G_ne_top _ _) (hfin s)).1 h
  · intro t ht hst
    have h1 : ∑ y', G y' t * H y' = H (pat t) := by
      simp [G_stab _ hst]
    show (G y (add x t)).toReal = (∑ y', G y' t * H y').toReal
    rw [h1, hH]
    conv_lhs => rw [eq_conf_of_Stab ht hst]
  · intro t z _ hz
    have h1 : G y (add x t) = av fun a => G y (add x (dp z a t)) := by
      rw [G_dp y (Leg_add x hz)]
      exact congrArg av (funext fun a => by rw [dp_add z x a (one_le_of_Leg hz)])
    show (G y (add x t)).toReal = _
    rw [h1, toReal_av _ fun a => G_ne_top _ _]
  · intro t z _ hz
    have h1 : ∑ y', G y' t * H y' = av fun a => ∑ y', G y' (dp z a t) * H y' := by
      rw [← av_sum]
      exact Finset.sum_congr rfl fun y' _ => by rw [G_dp y' hz, av_mul]
    show (∑ y', G y' t * H y').toReal = _
    rw [h1, toReal_av _ fun a => hfin _]

/-! ### One more particle, walked out first -/

/-- One particle everywhere. -/
def one (h : V → Bool) : St V := (fun _ => 1, h)

def flp (z : V) (h : V → Bool) : V → Bool := Function.update h z (!h z)

lemma flp_flp (z : V) : Function.Involutive (flp z) := by
  intro h
  simp [flp]

lemma sum_flp (z : V) (f : (V → Bool) → ℝ≥0∞) : ∑ h, f (flp z h) = ∑ h, f h :=
  Equiv.sum_comp (flp_flp z).toPerm f

lemma dp_add_one (z : V) (a : Fin 1 × Bool) (h : V → Bool) :
    dp z a (add z (one h))
      = if hw : nbr (z : Site 1) a ∈ V then add ⟨_, hw⟩ (one (flp z h)) else one (flp z h) := by
  have h1 : ∀ j : V, (dp z a (add z (one h))).1 j
      = 1 + if (j : Site 1) = nbr (z : Site 1) a then 1 else 0 := by
    intro j
    have h2 := dp_bal (s := add z (one h)) z a (by simp [add, one]) j
    have h3 : (add z (one h)).1 j = 1 + if j = z then 1 else 0 := rfl
    omega
  split_ifs with hw
  · refine Prod.ext (funext fun j => ?_) rfl
    rw [h1]
    show _ = 1 + if j = (⟨_, hw⟩ : V) then 1 else 0
    simp only [Subtype.ext_iff]
  · refine Prod.ext (funext fun j => ?_) rfl
    rw [h1, ite_eq_right fun hh : (j : Site 1) = nbr (z : Site 1) a => hw (hh ▸ j.2)]
    rfl

lemma site_le (d : V → ℝ)
    (hd : ∀ z : V, d z = ∑ a : Fin 1 × Bool, (1 / 2 : ℝ) *
      (if hw : nbr (z : Site 1) a ∈ V then d ⟨_, hw⟩ else 0)) (x : V) : d x ≤ 0 := by
  obtain ⟨t, -, htmax⟩ := Finset.univ.exists_max_image d ⟨x, Finset.mem_univ x⟩
  obtain ⟨u, hu, humin⟩ := (Finset.univ.filter fun z => d z = d t).exists_min_image ht
    ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨-, hud⟩ := Finset.mem_filter.1 hu
  refine (htmax x (Finset.mem_univ x)).trans (hud ▸ ?_)
  by_contra hpos
  have hpos' : 0 < d u := lt_of_not_ge hpos
  have hle : ∀ w : V, d w ≤ d u := fun w => hud ▸ htmax w (Finset.mem_univ w)
  have hsum := hd u
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool] at hsum
  have hright : (if hw : nbr (u : Site 1) (0, true) ∈ V then d ⟨_, hw⟩ else 0) ≤ d u := by
    split_ifs
    exacts [hle _, hpos'.le]
  have hleft : (if hw : nbr (u : Site 1) (0, false) ∈ V then d ⟨_, hw⟩ else 0) < d u := by
    split_ifs with hw
    · refine lt_of_le_of_ne (hle _) fun heq => ?_
      have h1 := humin ⟨_, hw⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq.trans hud⟩)
      exact absurd h1 (not_le.2 (ht_left u _ rfl))
    · exact hpos'
  linarith

/-- An extra particle at `x`, added to one particle per site, does not change the law of the
pattern. -/
lemma walk (y : V → Bool) (x : V) : ∑ h, G y (add x (one h)) = ∑ h, G y (one h) := by
  set A : V → ℝ≥0∞ := fun z => ∑ h, G y (add z (one h)) with hA
  set B : ℝ≥0∞ := ∑ h : V → Bool, G y (one h) with hB
  have hAf : ∀ z, A z ≠ ⊤ := fun z => ENNReal.sum_ne_top.2 fun _ _ => G_ne_top _ _
  have hBf : B ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => G_ne_top _ _
  have hrec : ∀ z : V, A z = av fun a => if hw : nbr (z : Site 1) a ∈ V then A ⟨_, hw⟩ else B := by
    intro z
    have h1 : ∀ h, G y (add z (one h)) = av fun a => G y (dp z a (add z (one h))) := by
      intro h
      refine G_dp y (Or.inl ?_)
      simp [add, one]
    simp only [hA, h1]
    rw [av_sum]
    refine congrArg av (funext fun a => ?_)
    simp only [dp_add_one]
    split_ifs with hw
    · exact sum_flp z fun h => G y (add ⟨_, hw⟩ (one h))
    · exact sum_flp z fun h => G y (one h)
  have hd : ∀ z : V, (A z).toReal - B.toReal = ∑ a : Fin 1 × Bool, (1 / 2 : ℝ) *
      (if hw : nbr (z : Site 1) a ∈ V then (A ⟨_, hw⟩).toReal - B.toReal else 0) := by
    intro z
    have h1 : (A z).toReal = ∑ a : Fin 1 × Bool, (1 / 2 : ℝ) *
        (if hw : nbr (z : Site 1) a ∈ V then (A ⟨_, hw⟩).toReal else B.toReal) := by
      conv_lhs => rw [hrec z]
      rw [toReal_av]
      · simp only [apply_dite ENNReal.toReal]
      · intro a
        split_ifs
        exacts [hAf _, hBf]
    have h2 : B.toReal = ∑ _a : Fin 1 × Bool, (1 / 2 : ℝ) * B.toReal := by
      simp
    conv_lhs => rw [h2, h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  have h1 := site_le (fun z => (A z).toReal - B.toReal) hd x
  have h2 := site_le (fun z => B.toReal - (A z).toReal) (fun z => by
    rw [← neg_sub, hd z, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring) x
  exact (ENNReal.toReal_eq_toReal_iff' (hAf x) hBf).1 (by linarith)

/-! ### The driven chain -/

lemma dp_dp_topple (i : V) (a b : Fin 1 × Bool) (m : V → ℕ) (h : 2 ≤ m i) :
    dp i b (dp i a (m, fun _ => false)) = (topple i a b m, fun _ => false) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · have h1 := dp_bal (s := (m, fun _ => false)) i a (le_trans one_le_two h) j
    have h2 : 1 ≤ (dp i a (m, fun _ => false)).1 i := by
      have h3 := dp_bal (s := (m, fun _ => false)) i a (le_trans one_le_two h) i
      rw [ite_eq_left rfl, ite_eq_right (nbr_ne _ _).symm] at h3
      dsimp only at h3
      omega
    have h3 := dp_bal i b h2 j
    have h4 : topple i a b m j = Function.update m i (m i - 2) j
        + (if (j : Site 1) = nbr (i : Site 1) a then 1 else 0)
        + (if (j : Site 1) = nbr (i : Site 1) b then 1 else 0) := rfl
    have h5 : Function.update m i (m i - 2) j + (if j = i then 2 else 0) = m j := by
      rcases eq_or_ne j i with h6 | h6
      · subst h6
        rw [Function.update_self, ite_eq_left rfl]
        omega
      · rw [Function.update_of_ne h6, ite_eq_right h6, add_zero]
    show (dp i b (dp i a (m, fun _ => false))).1 j = topple i a b m j
    dsimp only at h1
    split_ifs at h1 h3 h4 h5 <;> omega
  · funext j
    rcases eq_or_ne j i with h1 | h1
    · subst h1
      simp [dp]
    · simp [dp]

lemma F_run (y : V → Bool) (k : ℕ) (m : V → ℕ) :
    F y (2 * k) (m, fun _ => false) = run k m (conf y) := by
  have hstab : ∀ m : V → ℕ, (∀ i, ¬ 2 ≤ m i) → Stab (V := V) (m, fun _ => false) := by
    intro m h i hi
    rcases hi with hi | hi
    · exact h i hi
    · exact Bool.false_ne_true hi.2
  induction k generalizing m with
  | zero =>
    have h : (Stab (V := V) (m, fun _ => false) ∧ pat (V := V) (m, fun _ => false) = y)
        ↔ conf y = m := by
      constructor
      · rintro ⟨h1, h2⟩
        funext i
        have h3 : m i < 2 := Nat.lt_of_not_le fun h => h1 i (Or.inl h)
        have h4 : decide (m i = 1) = y i := congrFun h2 i
        show (if y i then 1 else 0) = m i
        rw [← h4]
        by_cases h5 : m i = 1
        · simp [h5]
        · simp only [h5, decide_false, Bool.false_eq_true, ite_false]
          omega
      · intro h
        subst h
        refine ⟨hstab _ fun i => ?_, funext fun i => ?_⟩
        · unfold conf
          split_ifs <;> omega
        · show decide (conf y i = 1) = y i
          unfold conf
          cases y i <;> simp
    simp only [F, run, PMF.pure_apply, h]
    split_ifs <;> rfl
  | succ k ih =>
    by_cases h : ∃ i, 2 ≤ m i
    · set i := h.choose with hi
      have h2 : 2 ≤ m i := h.choose_spec
      have hl1 : Leg i ((m, fun _ => false) : St V) := Or.inl h2
      have hl2 : ∀ a, Leg i (dp i a ((m, fun _ => false) : St V)) := by
        intro a
        refine Or.inr ⟨?_, by simp [dp]⟩
        have h3 := dp_bal (s := (m, fun _ => false)) i a (le_trans one_le_two h2) i
        rw [ite_eq_left rfl, ite_eq_right (nbr_ne _ _).symm] at h3
        dsimp only at h3
        omega
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, F_succ y _ _ i hl1]
      have h3 : ∀ a, F y (2 * k + 1) (dp i a (m, fun _ => false))
          = av fun b => run k (topple i a b m) (conf y) := by
        intro a
        rw [F_succ y _ _ i (hl2 a)]
        exact congrArg av (funext fun b => by rw [dp_dp_topple i a b m h2, ih])
      have hstep : ArwThermodynamic.Sandpile.step m = (PMF.uniformOfFintype ((Fin 1 × Bool) × (Fin 1 × Bool))).map
          fun ab => topple i ab.1 ab.2 m := by
        simp only [ArwThermodynamic.Sandpile.step, dite_eq_left h, ← hi]
      simp only [h3]
      rw [run, hstep, PMF.bind_map, PMF.bind_apply, tsum_fintype]
      conv_rhs => rw [Fintype.sum_prod_type]
      unfold av
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h4 : (Fintype.card ((Fin 1 × Bool) × (Fin 1 × Bool)) : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
        norm_num [Fintype.card_prod]
      rw [PMF.uniformOfFintype_apply, h4, mul_assoc]
      rfl
    · have h1 : ∀ i, ¬ 2 ≤ m i := not_exists.1 h
      have h2 : run (k + 1) m = run k m := by
        simp only [run, ArwThermodynamic.Sandpile.step, dite_eq_right h, PMF.pure_bind]
      rw [h2, ← ih, F_stab y _ (hstab m h1), F_stab y _ (hstab m h1)]

lemma ends_eq_G (m : V → ℕ) (y : V → Bool) : ends m y = (G y (m, fun _ => false)).toReal := by
  have h : G y ((m, fun _ => false) : St V) = ⨆ k, run k m (conf y) := by
    unfold G
    simp only [← F_run]
    exact le_antisymm
      (iSup_le fun k => le_iSup_of_le k (F_mono y _ (by omega : k ≤ 2 * k)))
      (iSup_le fun k => le_iSup (fun n => F y n ((m, fun _ => false) : St V)) (2 * k))
  rw [h, ENNReal.toReal_iSup fun k => PMF.apply_ne_top _ _]
  rfl

/-- The law of the pattern from one particle per site and fair phases. -/
noncomputable def pr (y : V → Bool) : ℝ :=
  (∑ h : V → Bool, G y (one h)).toReal / 2 ^ Fintype.card V

lemma pr_stationary (hne : V.Nonempty) : IsStationary (pr (V := V)) := by
  have hB : ∀ y : V → Bool, ∑ h : V → Bool, G y (one h) ≠ ⊤ := fun y =>
    ENNReal.sum_ne_top.2 fun _ _ => G_ne_top _ _
  refine ⟨fun y => div_nonneg ENNReal.toReal_nonneg (by positivity), ?_, ?_⟩
  · unfold pr
    rw [← Finset.sum_div, ← ENNReal.toReal_sum fun y _ => hB y, Finset.sum_comm]
    simp only [sum_G, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one]
    rw [ENNReal.toReal_natCast]
    push_cast
    exact div_self (by positivity)
  · funext y
    have h1 : ∀ i : V, ∑ x, pr x * ends (conf x + Pi.single i 1) y = pr y := by
      intro i
      have h2 : ∀ x : V → Bool, add i (conf x, fun _ => false)
          = ((conf x + Pi.single i 1, fun _ => false) : St V) := by
        intro x
        refine Prod.ext (funext fun j => ?_) rfl
        show conf x j + (if j = i then 1 else 0) = conf x j + (Pi.single i 1 : V → ℕ) j
        rw [Pi.single_apply]
      have h3 : ∑ h : V → Bool, G y (one h)
          = ∑ x, (∑ h : V → Bool, G x (one h)) * G y (add i (conf x, fun _ => false)) := by
        rw [← walk y i]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => G_add i y (one h) fun _ _ => le_rfl
      unfold pr
      rw [h3, ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (hB x) (G_ne_top _ _),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ends_eq_G, ← h2, ENNReal.toReal_mul]
      ring
    unfold ArwThermodynamic.Sandpile.driven
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have h0 : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hne).ne'
    field_simp

/-! ### The chain read on the stacks -/

/-- The directions after the first one at `z` has been used. -/
def drop1 (z : V) (e : Stacks V) : Stacks V := Function.update e z fun n => e z (n + 1)

noncomputable def st : ℕ → St V → Stacks V → St V
  | 0, s, _ => s
  | k + 1, s, e =>
    if h : ∃ z, Leg z s then st k (dp h.choose (e h.choose 0) s) (drop1 h.choose e) else s

noncomputable def lst : ℕ → St V → Stacks V → List V
  | 0, _, _ => []
  | k + 1, s, e =>
    if h : ∃ z, Leg z s then
      h.choose :: lst k (dp h.choose (e h.choose 0) s) (drop1 h.choose e)
    else []

lemma measurable_drop1 (z : V) : Measurable (drop1 (V := V) z) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun n => ?_
  rcases eq_or_ne j z with h | h
  · subst h
    simp only [drop1, Function.update_self]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · simp only [drop1, Function.update_of_ne h]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)

lemma measurable_st (k : ℕ) (s : St V) : Measurable fun e => st k s e := by
  induction k generalizing s with
  | zero => exact measurable_const
  | succ k ih =>
    by_cases h : ∃ z, Leg z s
    · simp only [st, dite_eq_left h]
      have hF : Measurable fun p : (Fin 1 × Bool) × Stacks V => st k (dp h.choose p.1 s) p.2 :=
        measurable_from_prod_countable_right fun a => ih (dp h.choose a s)
      exact hF.comp (((measurable_pi_apply 0).comp (measurable_pi_apply _)).prodMk
        (measurable_drop1 _))
    · simp only [st, dite_eq_right h]
      exact measurable_const

lemma measurableSet_st (y : V → Bool) (k : ℕ) (s : St V) :
    MeasurableSet {e : Stacks V | Stab (st k s e) ∧ pat (st k s e) = y} :=
  measurable_st k s (Set.to_countable {t : St V | Stab t ∧ pat t = y}).measurableSet

lemma law_st (y : V → Bool) (k : ℕ) (s : St V) :
    stackLaw 1 V {e | Stab (st k s e) ∧ pat (st k s e) = y} = F y k s := by
  have hstay : ∀ s : St V, stackLaw 1 V {_e | Stab s ∧ pat s = y}
      = if Stab s ∧ pat s = y then 1 else 0 := by
    intro s
    by_cases h : Stab s ∧ pat s = y
    · simp [h]
    · simp [h]
  induction k generalizing s with
  | zero => simpa only [st, F] using hstay s
  | succ k ih =>
    by_cases h : ∃ z, Leg z s
    swap
    · simp only [st, F, dite_eq_right h]
      exact hstay s
    set z := h.choose with hz
    set p := (PMF.uniformOfFintype (Fin 1 × Bool)).toMeasure with hp
    have hpres : MeasurePreserving
        (fun q : (Fin 1 × Bool) × Stacks V => Function.update q.2 z (Chain.cons q.1 (q.2 z)))
        (p.prod (stackLaw 1 V)) (stackLaw 1 V) :=
      Chain.site_preserving (fun _ : V => Measure.infinitePi fun _ : ℕ => p) p z _
        (Chain.cons_preserving p)
    have hS := measurableSet_st y (k + 1) s
    have hpre : (fun q : (Fin 1 × Bool) × Stacks V =>
          Function.update q.2 z (Chain.cons q.1 (q.2 z)))
          ⁻¹' {e | Stab (st (k + 1) s e) ∧ pat (st (k + 1) s e) = y}
        = {q | Stab (st k (dp z q.1 s) q.2) ∧ pat (st k (dp z q.1 s) q.2) = y} := by
      ext q
      have h0 : Function.update q.2 z (Chain.cons q.1 (q.2 z)) z 0 = q.1 := by simp [Chain.cons]
      have h1 : drop1 z (Function.update q.2 z (Chain.cons q.1 (q.2 z))) = q.2 := by
        funext j n
        rcases eq_or_ne j z with hj | hj
        · subst hj
          simp [drop1, Chain.cons]
        · simp [drop1, Function.update_of_ne hj]
      have h2 : st (k + 1) s (Function.update q.2 z (Chain.cons q.1 (q.2 z)))
          = st k (dp z q.1 s) q.2 := by
        rw [st, dite_eq_left h, ← hz, h0, h1]
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h2]
    have hT : MeasurableSet {q : (Fin 1 × Bool) × Stacks V |
        Stab (st k (dp z q.1 s) q.2) ∧ pat (st k (dp z q.1 s) q.2) = y} :=
      hpre ▸ hpres.measurable hS
    rw [← hpres.measure_preimage hS.nullMeasurableSet, hpre, Measure.prod_apply hT,
      lintegral_fintype, F_succ y k s z h.choose_spec]
    unfold av
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : p {a} = 2⁻¹ := by
      rw [hp, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformOfFintype_apply]
      norm_num [Fintype.card_prod]
    rw [h1, mul_comm]
    exact congrArg (fun t => 2⁻¹ * t) (ih (dp z a s))

lemma st_succ_of_stab (k : ℕ) (s : St V) (e : Stacks V) (h : Stab (st k s e)) :
    st (k + 1) s e = st k s e := by
  induction k generalizing s e with
  | zero => exact dite_eq_right (not_exists.2 h)
  | succ k ih =>
    by_cases hc : ∃ z, Leg z s
    · have h1 : ∀ n, st (n + 1) s e
          = st n (dp hc.choose (e hc.choose 0) s) (drop1 hc.choose e) := fun n => by
        rw [st, dite_eq_left hc]
      rw [h1] at h
      rw [h1, h1]
      exact ih _ _ h
    · have h1 : ∀ n, st (n + 1) s e = s := fun n => by rw [st, dite_eq_right hc]
      rw [h1, h1]

/-- The stacks on which the chain ends with the pattern `y`. -/
def Bset (y : V → Bool) (s : St V) : Set (Stacks V) :=
  ⋃ k, {e | Stab (st k s e) ∧ pat (st k s e) = y}

lemma monotone_Bset (y : V → Bool) (s : St V) :
    Monotone fun k => {e : Stacks V | Stab (st k s e) ∧ pat (st k s e) = y} := by
  refine monotone_nat_of_le_succ fun k e he => ?_
  have h1 := st_succ_of_stab k s e he.1
  show Stab (st (k + 1) s e) ∧ pat (st (k + 1) s e) = y
  rw [h1]
  exact he

lemma measurableSet_Bset (y : V → Bool) (s : St V) : MeasurableSet (Bset y s) :=
  MeasurableSet.iUnion fun k => measurableSet_st y k s

lemma law_Bset (y : V → Bool) (s : St V) : stackLaw 1 V (Bset y s) = G y s := by
  unfold Bset G
  rw [(monotone_Bset y s).measure_iUnion]
  simp only [law_st]

lemma Bset_disjoint (s : St V) : Pairwise (Function.onFun Disjoint fun y => Bset y s) := by
  intro y y' hyy
  refine Set.disjoint_left.2 fun e he he' => hyy ?_
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 he
  obtain ⟨k', hk'⟩ := Set.mem_iUnion.1 he'
  have h1 := monotone_Bset y s (le_max_left k k') hk
  have h2 := monotone_Bset y' s (le_max_right k k') hk'
  exact h1.2.symm.trans h2.2

/-! ### Legal sequences and the least action principle -/

def app : St V → Stacks V → List V → St V × Stacks V
  | s, e, [] => (s, e)
  | s, e, z :: l => app (dp z (e z 0) s) (drop1 z e) l

def LL : St V → Stacks V → List V → Prop
  | _, _, [] => True
  | s, e, z :: l => Leg z s ∧ LL (dp z (e z 0) s) (drop1 z e) l

lemma LL_snoc (s : St V) (e : Stacks V) (l : List V) (z : V) :
    LL s e (l ++ [z]) ↔ LL s e l ∧ Leg z (app s e l).1 := by
  induction l generalizing s e with
  | nil => simp [LL, app]
  | cons w l ih => simp only [List.cons_append, LL, app, ih, and_assoc]

lemma arrN_peel1 (z : V) (e : Stacks V) (c : V → ℕ) (j : V) :
    arrN e (c + Pi.single z 1) j
      = (if (j : Site 1) = nbr (z : Site 1) (e z 0) then 1 else 0) + arrN (drop1 z e) c j := by
  unfold arrN
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ z), ← add_assoc]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, Finset.sum_range_succ']
    simp only [drop1, Function.update_self]
    omega
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.ne_of_mem_erase hl
    simp [drop1, Function.update_of_ne hl', Pi.single_eq_of_ne hl']

lemma app_formula (l : List V) (s : St V) (e : Stacks V) (h : LL s e l) :
    (∀ j, (app s e l).1.1 j + l.count j = s.1 j + arrN e (fun z => l.count z) j) ∧
      ∀ j, (app s e l).1.2 j = xor (s.2 j) (decide (Odd (l.count j))) := by
  induction l generalizing s e with
  | nil => simp [app, arrN]
  | cons z l ih =>
    obtain ⟨h1, h2⟩ := ih (dp z (e z 0) s) (drop1 z e) h.2
    have hc : ∀ j, (z :: l).count j = l.count j + if j = z then 1 else 0 := by
      intro j
      rcases eq_or_ne j z with h3 | h3
      · subst h3
        rw [ite_eq_left rfl, List.count_cons_self]
      · rw [ite_eq_right h3, add_zero, List.count_cons_of_ne h3.symm]
    have hc' : (fun j => (z :: l).count j) = (fun j => l.count j) + Pi.single z 1 := by
      funext j
      rw [hc, Pi.add_apply, Pi.single_apply]
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [hc', arrN_peel1, hc]
      have h3 := h1 j
      have h4 := dp_bal z (e z 0) (one_le_of_Leg h.1) j
      simp only [app]
      omega
    · rw [app, h2 j, hc]
      rcases eq_or_ne j z with h3 | h3
      · subst h3
        simp only [dp, Function.update_self, ite_true, Nat.odd_add_one]
        by_cases h4 : Odd (l.count j) <;> cases s.2 j <;> simp [h4]
      · simp only [dp, Function.update_of_ne h3, ite_eq_right h3, add_zero]

lemma least_action (s : St V) (e : Stacks V) (l l' : List V) (h : LL s e l) (h' : LL s e l')
    (hs : Stab (app s e l').1) : ∀ z, l.count z ≤ l'.count z := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l z ih =>
    rw [LL_snoc] at h
    have hle := ih h.1
    intro w
    rw [List.count_append]
    rcases eq_or_ne w z with hw | hw
    swap
    · rw [List.count_eq_zero_of_not_mem (by simpa using hw : w ∉ [z]), add_zero]
      exact hle w
    subst hw
    rw [List.count_singleton_self]
    refine Nat.succ_le_of_lt (lt_of_le_of_ne (hle w) fun heq => ?_)
    obtain ⟨f1, f2⟩ := app_formula l s e h.1
    obtain ⟨g1, g2⟩ := app_formula l' s e h'
    have hm : arrN e (fun z => l.count z) w ≤ arrN e (fun z => l'.count z) w :=
      arrN_mono e (c := fun z => l.count z) (c' := fun z => l'.count z) hle w
    have h1 : (app s e l).1.1 w ≤ (app s e l').1.1 w := by
      have a1 := f1 w
      have a2 := g1 w
      omega
    have h2 : (app s e l').1.2 w = (app s e l).1.2 w := by rw [f2, g2, heq]
    refine hs w ?_
    rcases h.2 with h3 | ⟨h3, h4⟩
    · exact Or.inl (h3.trans h1)
    · exact Or.inr ⟨h3.trans h1, h2.trans h4⟩

lemma lst_spec (k : ℕ) (s : St V) (e : Stacks V) :
    LL s e (lst k s e) ∧ (app s e (lst k s e)).1 = st k s e := by
  induction k generalizing s e with
  | zero => exact ⟨trivial, rfl⟩
  | succ k ih =>
    by_cases h : ∃ z, Leg z s
    · simp only [lst, st, dite_eq_left h, LL, app]
      exact ⟨⟨h.choose_spec, (ih _ _).1⟩, (ih _ _).2⟩
    · simp only [lst, st, dite_eq_right h, LL, app, and_self]

/-! ### The sequences of the statement -/

lemma PLegal_snoc (h : Site 1 → Bool) (ω : SStacks 1) (L : List (Site 1)) (x : Site 1) :
    PLegal V h ω (L ++ [x]) ↔ PLegal V h ω L ∧ x ∈ V ∧
      (2 ≤ (mRun ω L).1 x ∨ 1 ≤ (mRun ω L).1 x ∧
        ((h x).toNat + (mRun ω L).2 x) % 2 = 1) := by
  have hlast : ∀ hk : L.length < (L ++ [x]).length, (L ++ [x])[L.length]'hk = x := fun hk => by
    simp
  constructor
  · intro H
    refine ⟨fun k hk => ?_, ?_⟩
    · have h1 := H k (by simp; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at h1
    · have h1 := H L.length (by simp)
      rwa [hlast, List.take_left] at h1
  · rintro ⟨H, hx⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | h1
    · rw [List.getElem_append_left h1, List.take_append_of_le_length h1.le]
      exact H k h1
    · subst h1
      rw [hlast, List.take_left]
      exact hx

lemma mRun_app (a : Site 1 → ℕ → Fin 1 × Bool) (l : List V)
    (M : (Site 1 → ℕ) × (Site 1 → ℕ)) (s : St V) (hM : ∀ j : V, s.1 j = M.1 j) :
    (∀ j : V, (app s (fun v n => a v.1 (M.2 v.1 + n)) l).1.1 j
        = ((l.map Subtype.val).foldl (mStep a) M).1 j) ∧
      ∀ x, ((l.map Subtype.val).foldl (mStep a) M).2 x = M.2 x + (l.map Subtype.val).count x := by
  induction l generalizing M s with
  | nil => exact ⟨hM, fun _ => by simp⟩
  | cons z l ih =>
    have h2 : (mStep a M z.1).2 = Function.update M.2 z.1 (M.2 z.1 + 1) := rfl
    have hstep : ∀ j : V, (dp z (a z.1 (M.2 z.1 + 0)) s).1 j = (mStep a M z.1).1 j := by
      intro j
      set y := nbr z.1 (a z.1 (M.2 z.1)) with hy
      have h3 : (mStep a M z.1).1 j.1 = Function.update M.1 z.1 (M.1 z.1 - 1) j.1
          + if j.1 = y then 1 else 0 := by
        show Function.update (Function.update M.1 z.1 (M.1 z.1 - 1)) y
          (Function.update M.1 z.1 (M.1 z.1 - 1) y + 1) j.1 = _
        rcases eq_or_ne j.1 y with h4 | h4
        · rw [h4, Function.update_self, ite_eq_left rfl]
        · rw [Function.update_of_ne h4, ite_eq_right h4, add_zero]
      have h4 : Function.update s.1 z (s.1 z - 1) j = Function.update M.1 z.1 (M.1 z.1 - 1) j.1 := by
        rcases eq_or_ne j z with h5 | h5
        · subst h5
          rw [Function.update_self, Function.update_self, hM]
        · rw [Function.update_of_ne h5,
            Function.update_of_ne (fun h6 => h5 (Subtype.ext h6)), hM]
      rw [h3, add_zero, ← h4]
      rfl
    have hsh : drop1 z (fun v n => a v.1 (M.2 v.1 + n))
        = fun v n => a v.1 ((mStep a M z.1).2 v.1 + n) := by
      funext v n
      rcases eq_or_ne v z with h3 | h3
      · subst h3
        simp only [drop1, Function.update_self, h2]
        congr 1
        omega
      · simp only [drop1, Function.update_of_ne h3, h2,
          Function.update_of_ne (fun h4 => h3 (Subtype.ext h4))]
    obtain ⟨i1, i2⟩ := ih (mStep a M z.1) _ hstep
    refine ⟨fun j => ?_, fun x => ?_⟩
    · rw [List.map_cons, List.foldl_cons, app, hsh]
      exact i1 j
    · rw [List.map_cons, List.foldl_cons, i2, h2, List.count_cons]
      rcases eq_or_ne x z.1 with h3 | h3
      · subst h3
        simp only [Function.update_self, beq_self_eq_true, ite_true]
        omega
      · rw [Function.update_of_ne h3, ite_eq_right (by simpa using h3.symm), add_zero]

/-- The directions on `V`. -/
def res (a : Site 1 → ℕ → Fin 1 × Bool) : Stacks V := fun v => a v.1

lemma mRun_one (a : Site 1 → ℕ → Fin 1 × Bool) (β : V → Bool) (l : List V) :
    (∀ j : V, (app (one β) (res a) l).1.1 j
        = (mRun (fun _ => 1, a) (l.map Subtype.val)).1 j) ∧
      ∀ j : V, (mRun (fun _ => 1, a) (l.map Subtype.val)).2 j = l.count j := by
  obtain ⟨h1, h2⟩ := mRun_app a l (fun _ => 1, fun _ => 0) (one β) fun _ => rfl
  have h3 : (fun (v : V) n => a v.1 (0 + n)) = res a := by
    funext v n
    rw [Nat.zero_add]
    rfl
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [← h3]
    exact h1 j
  · unfold mRun
    rw [h2, Nat.zero_add, List.count_map_of_injective _ _ Subtype.val_injective]

lemma PLegal_iff (a : Site 1 → ℕ → Fin 1 × Bool) (β : V → Bool) (l : List V) :
    PLegal V (extBits V β) (fun _ => 1, a) (l.map Subtype.val) ↔ LL (one β) (res a) l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ => trivial, fun _ k hk => absurd hk (by simp)⟩
  | append_singleton l z ih =>
    rw [List.map_append, List.map_singleton, PLegal_snoc, LL_snoc, ih]
    refine and_congr_right fun hl => ?_
    obtain ⟨h1, h2⟩ := mRun_one a β l
    have h3 : extBits V β z.1 = β z := by simp [extBits, z.2]
    have h4 := (app_formula l (one β) (res a) hl).2 z
    have h5 : (app (one β) (res a) l).1.2 z = true
        ↔ ((β z).toNat + l.count z) % 2 = 1 := by
      rw [h4]
      show xor (β z) (decide (Odd (l.count z))) = true ↔ _
      cases β z
      · simp [Nat.odd_iff]
      · simp [Nat.odd_iff]
        omega
    rw [and_iff_right z.2, ← h1, h2, h3, ← h5]
    rfl

lemma nbr_back (x y : Site 1) (a : Fin 1 × Bool) (h : nbr y a = x) : y ∈ nbrs x := by
  refine Finset.mem_image.2 ⟨(a.1, !a.2), Finset.mem_univ _, ?_⟩
  subst h
  funext i
  rcases eq_or_ne i a.1 with h | h
  · subst h
    simp only [nbr, Function.update_self]
    cases a.2 <;> simp
  · simp only [nbr, Function.update_of_ne h]

/-- Where the chain is stable it gives the configuration of the statement. -/
lemma pEta_eq (a : Site 1 → ℕ → Fin 1 × Bool) (β : V → Bool) (k : ℕ)
    (hst : Stab (st k (one β) (res a))) :
    (fun x : V => decide (pEta V (extBits V β) (fun _ => 1, a) x = 1))
      = pat (st k (one β) (res a)) := by
  set l := lst k (one β) (res (V := V) a) with hl
  obtain ⟨hL, hE⟩ := lst_spec k (one β) (res (V := V) a)
  rw [← hl] at hL hE
  have hodo : ∀ x : V, pOdo V (extBits V β) (fun _ => 1, a) x = (l.count x : ℕ∞) := by
    intro x
    refine le_antisymm (iSup₂_le fun L hLp => ?_) ?_
    · obtain ⟨l', rfl⟩ : ∃ l' : List V, l'.map Subtype.val = L := by
        refine ⟨L.attachWith (· ∈ V) fun y hy => ?_, List.attachWith_map_subtype_val _⟩
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hy
        exact (hLp n hn).1
      rw [List.count_map_of_injective _ _ Subtype.val_injective]
      exact_mod_cast least_action _ _ l' l ((PLegal_iff a β l').1 hLp) hL (hE ▸ hst) x
    · refine le_iSup₂_of_le (l.map Subtype.val) ((PLegal_iff a β l).2 hL) ?_
      rw [List.count_map_of_injective _ _ Subtype.val_injective]
  have hout : ∀ x ∉ V, pOdo V (extBits V β) (fun _ => 1, a) x = 0 := by
    intro x hx
    refine le_antisymm (iSup₂_le fun L hLp => ?_) zero_le
    rw [List.count_eq_zero_of_not_mem, Nat.cast_zero]
    intro hy
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hy
    exact hx (hLp n hn).1
  funext x
  set u : Site 1 → ℕ := fun y => (pOdo V (extBits V β) (fun _ => 1, a) y).toNat with hu
  have hu1 : ∀ z : V, u z.1 = l.count z := fun z => by simp only [hu, hodo, ENat.toNat_natCast]
  have hu0 : ∀ y ∉ V, u y = 0 := fun y hy => by simp only [hu, hout y hy, ENat.toNat_zero]
  have harr : arrivals a u (nbrs x.1) x.1 = arrN (res a) (fun z => l.count z) x := by
    unfold arrivals
    set f : Site 1 → ℕ := fun y => ((Finset.range (u y)).filter fun n => nbr y (a y n) = x.1).card
      with hf
    have h1 : ∑ y ∈ nbrs x.1, f y = ∑ y ∈ V, f y := by
      rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := nbrs x.1) (s₂ := V)),
        Finset.sum_subset (Finset.inter_subset_right (s₁ := nbrs x.1) (s₂ := V))]
      · intro y hyV hy
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun n _ hn => hy ?_)
        exact Finset.mem_inter.2 ⟨nbr_back _ _ _ hn, hyV⟩
      · intro y hy1 hy
        have hyV : y ∉ V := fun h => hy (Finset.mem_inter.2 ⟨hy1, h⟩)
        simp only [hf, hu0 y hyV, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    rw [h1, ← Finset.sum_coe_sort V f]
    unfold arrN
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hf, hu1, Finset.card_filter, eq_comm]
    rfl
  have h1 := (app_formula l (one β) (res a) hL).1 x
  rw [hE] at h1
  have h2 : pEta V (extBits V β) (fun _ => 1, a) x.1 = (st k (one β) (res a)).1 x := by
    show 1 + arrivals a u (nbrs x.1) x.1 - u x.1 = _
    have h3 : (one β : St V).1 x = 1 := rfl
    rw [harr, hu1]
    omega
  show decide (pEta V (extBits V β) (fun _ => 1, a) x.1 = 1) = _
  rw [h2]
  rfl

/-! ### The measures of the statement -/

lemma arrowLaw_eq : arrowLaw 1 = (PMF.uniformOfFintype (Fin 1 × Bool)).toMeasure := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
  unfold arrowLaw
  rw [Measure.finsetSum_apply, Finset.sum_eq_single b]
  · norm_num [Fintype.card_prod, ENNReal.ofReal_inv_of_pos]
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · intro c _ hc
    simp [hc]
  · simp

lemma arrowMeasure_res :
    MeasurePreserving (res (V := V)) (arrowMeasure 1) (stackLaw 1 V) := by
  have hm : Measurable (res (V := V)) :=
    Measurable.of_eval fun v => measurable_pi_apply (v : Site 1)
  refine ⟨hm, ?_⟩
  unfold arrowMeasure stackLaw
  rw [arrowLaw_eq]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Site 1 => Measure.infinitePi fun _ : ℕ =>
      (PMF.uniformOfFintype (Fin 1 × Bool)).toMeasure) Subtype.val_injective

lemma isProb_arrow : IsProbabilityMeasure (arrowMeasure 1) := by
  unfold arrowMeasure
  rw [arrowLaw_eq]
  infer_instance

lemma fairBits_singleton (h : V → Bool) : fairBits V {h} = 2⁻¹ ^ Fintype.card V := by
  have h1 : ∀ b : Bool, (coin (1 / 2)).toMeasure {b} = 2⁻¹ := by
    intro b
    have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have h3 : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
      rw [h2]
      exact min_eq_left (ENNReal.inv_le_one.2 one_le_two)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    unfold coin
    rw [PMF.ofFintype_apply]
    cases b
    · show 1 - min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹
      rw [h3, ENNReal.one_sub_inv_two]
    · exact h3
  unfold fairBits
  rw [Measure.pi_singleton]
  simp only [h1, Finset.prod_const, Finset.card_univ]

end PhaseSamplingAux

open PhaseSamplingAux

theorem PhaseSampling_holds : PhaseSampling := by
  intro m hm E
  have hne : (cube 1 m).Nonempty :=
    ⟨0, Fintype.mem_piFinset.2 fun _ => Finset.mem_Ico.2 ⟨le_rfl, by
      simpa using (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)⟩⟩
  revert E
  generalize cube 1 m = V at hne ⊢
  intro E
  have := isProb_arrow
  have : IsProbabilityMeasure (fairBits V) := by
    unfold fairBits
    infer_instance
  have hstat := statInvariant_holds 1 V hne
  have hpr : pr (V := V) = statVec 1 V :=
    stationaryUnique_holds 1 V _ _ (pr_stationary hne) hstat.2
  set B : (V → Bool) → (V → Bool) → Set (Site 1 → ℕ → Fin 1 × Bool) :=
    fun y h => res (V := V) ⁻¹' Bset y (one h) with hB
  have hBm : ∀ y h, MeasurableSet (B y h) := fun y h =>
    arrowMeasure_res.measurable (measurableSet_Bset y (one h))
  have hBv : ∀ y h, arrowMeasure 1 (B y h) = G y (one h) := by
    intro y h
    rw [hB, ← law_Bset]
    exact arrowMeasure_res.measure_preimage (measurableSet_Bset _ _).nullMeasurableSet
  have hBd : ∀ h, Pairwise (Function.onFun Disjoint fun y => B y h) := fun h y y' hyy =>
    (Bset_disjoint (one h) hyy).preimage _
  have hfull : ∀ h, arrowMeasure 1 (⋃ y, B y h)ᶜ = 0 := by
    intro h
    refine (prob_compl_eq_zero_iff (MeasurableSet.iUnion fun y => hBm y h)).2 ?_
    rw [measure_iUnion (hBd h) fun y => hBm y h, tsum_fintype]
    simp only [hBv]
    exact sum_G _
  have hpat : ∀ y h a, a ∈ B y h →
      (fun x : V => decide (pEta V (extBits V h) (fun _ => 1, a) x = 1)) = y := by
    intro y h a ha
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ha
    rw [pEta_eq a h k hk.1]
    exact hk.2
  set W : (V → Bool) → Set (Site 1 → ℕ → Fin 1 × Bool) :=
    fun h => ⋃ y ∈ E.toFinset, B y h with hW
  have hWm : ∀ h, MeasurableSet (W h) := fun h =>
    Finset.measurableSet_biUnion _ fun y _ => hBm y h
  set T : Set ((V → Bool) × (Site 1 → ℕ → Fin 1 × Bool)) := ⋃ h, {h} ×ˢ W h with hT
  have hae : {q : (V → Bool) × (Site 1 → ℕ → Fin 1 × Bool) |
        (fun x : V => decide (pEta V (extBits V q.1) (fun _ => 1, q.2) x = 1)) ∈ E}
      =ᵐ[(fairBits V).prod (arrowMeasure 1)] T := by
    have hnull : (fairBits V).prod (arrowMeasure 1) (⋃ h, {h} ×ˢ (⋃ y, B y h)ᶜ) = 0 :=
      measure_iUnion_null fun h => by rw [Measure.prod_prod, hfull, mul_zero]
    refine Filter.eventuallyEqSet_iff.2 ?_
    refine (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun q hq => ?_
    obtain ⟨y, hy⟩ : ∃ y, q.2 ∈ B y q.1 := by
      by_contra h
      refine hq (Set.mem_iUnion.2 ⟨q.1, rfl, ?_⟩)
      simpa only [Set.mem_compl_iff, Set.mem_iUnion] using h
    have h1 := hpat y q.1 q.2 hy
    show (fun x : V => decide (pEta V (extBits V q.1) (fun _ => 1, q.2) x = 1)) ∈ E ↔ q ∈ T
    rw [h1]
    constructor
    · intro hyE
      refine Set.mem_iUnion.2 ⟨q.1, rfl, ?_⟩
      exact Set.mem_biUnion (Set.mem_toFinset.2 hyE) hy
    · intro hq'
      obtain ⟨h, h2, h3⟩ := Set.mem_iUnion.1 hq'
      rw [Set.mem_singleton_iff] at h2
      subst h2
      obtain ⟨y', hy'E, hy'⟩ := Set.mem_iUnion₂.1 h3
      have h4 := hpat y' _ _ hy'
      rw [h1] at h4
      exact h4 ▸ Set.mem_toFinset.1 hy'E
  have hTv : (fairBits V).prod (arrowMeasure 1) T
      = ∑ h : V → Bool, 2⁻¹ ^ Fintype.card V * ∑ y ∈ E.toFinset, G y (one h) := by
    rw [hT, measure_iUnion ?_ fun h => (measurableSet_singleton h).prod (hWm h), tsum_fintype]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [Measure.prod_prod, fairBits_singleton, hW,
        measure_biUnion_finset (fun y _ y' _ hyy => hBd h hyy) fun y _ => hBm y h]
      simp only [hBv]
    · intro h h' hh
      refine Set.disjoint_left.2 fun q hq hq' => hh ?_
      exact (Set.mem_singleton_iff.1 hq.1).symm.trans (Set.mem_singleton_iff.1 hq'.1)
  have hrhs : (gridNet 1 V).stat parityBits E
      = ∑ y ∈ E.toFinset, 2⁻¹ ^ Fintype.card V * ∑ h : V → Bool, G y (one h) := by
    have := hstat.1
    conv_lhs => rw [← Set.coe_toFinset E]
    rw [← sum_measure_singleton]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : ∑ h : V → Bool, G y (one h) ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => G_ne_top _ _
    have h2 := congrFun hpr y
    unfold pr statVec at h2
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← h2,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal h1,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul,
      ENNReal.inv_pow]
  rw [measure_congr hae, hTv, hrhs]
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end ArwPaired
