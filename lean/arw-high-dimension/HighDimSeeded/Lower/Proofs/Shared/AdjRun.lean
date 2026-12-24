/-
The release read as a tree (`runSeen`): the states of the sites,
the bound for the site of an address, and the release event as an average over the directions.
-/
import HighDimSeeded.Lower.Cuts.AdjPath
import HighDimSeeded.Lower.Proofs.Shared.TStep
import HighDimSeeded.Lower.Proofs.Shared.HeldSigned
import HighDimSeeded.Lower.Proofs.Shared.RunTree
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

open TreeLaw

/-! ## The run -/

section Run
variable {V : Type} [DecidableEq V] (π : List (Fin 2) → V) (H : Finset V)
  (D : List (Fin 2) → NodeDatum)

lemma foldl_runDeliver_state {x : V} (l : List (List (Fin 2)))
    (q : Conf V × List (List (Fin 2))) (h : ∀ w ∈ l, π w ≠ x) :
    (l.foldl (runDeliver π H D) q).1 x = q.1 x := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih _ fun w hw => h w (List.mem_cons_of_mem _ hw)]
    have ha : x ≠ π a := (h a List.mem_cons_self).symm
    unfold runDeliver
    split_ifs <;> simp [ha]

/-- A site which gets no delivery keeps its state. -/
lemma runLevels_state_succ {x : V} (st : Conf V) (k : ℕ)
    (h : ∀ w ∈ (runLevels π H D st k).2, π w ≠ x) :
    (runLevels π H D st (k + 1)).1 x = (runLevels π H D st k).1 x :=
  foldl_runDeliver_state π H D _ _ h

/-- If `a` is the only address delivered to a site which is not held, the site ends with the bit
of `a`. -/
lemma foldl_runDeliver_bit {x : V} (hx : x ∉ H) {a : List (Fin 2)} (ha : π a = x)
    (l : List (List (Fin 2))) (q : Conf V × List (List (Fin 2)))
    (h : ∀ w ∈ l, π w = x → w = a)
    (hq : a ∈ l ∨ q.1 x = if (D a).1 then none else some 0) :
    (l.foldl (runDeliver π H D) q).1 x = if (D a).1 then none else some 0 := by
  induction l generalizing q with
  | nil => simpa using hq
  | cons b l ih =>
    rw [List.foldl_cons]
    refine ih _ (fun w hw => h w (List.mem_cons_of_mem _ hw)) ?_
    by_cases hb : π b = x
    · obtain rfl := h b List.mem_cons_self hb
      right
      simp [runDeliver, ha, hx]
    · rcases hq with hq | hq
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd ha hb
        · exact Or.inl hq
      · right
        rw [← hq]
        have hb' : x ≠ π b := Ne.symm hb
        unfold runDeliver
        split_ifs <;> simp [hb']

end Run

/-! ## The torus -/

section Torus
variable {d n : ℕ}

/-- The parity of the sum of the coordinates, which every step changes. -/
def tparity (x : Torus d n) : ZMod 2 :=
  ∑ i, ZMod.castHom (show 2 ∣ 2 * n + 2 by omega) (ZMod 2) (x i)

lemma tparity_tstep (x : Torus d n) (e : Fin d × Bool) :
    tparity (tstep x e) = tparity x + 1 := by
  have h : tparity (tvec e : Torus d n) = 1 := by
    unfold tparity
    rw [Finset.sum_eq_single e.1 (fun i _ hi => by rw [tvec_apply_ne e hi, map_zero])
      (by simp), tvec_apply_self]
    split_ifs
    · rw [map_one]
    · rw [map_neg, map_one]
      decide
  rw [tstep_eq_add, ← h]
  simp [tparity, Finset.sum_add_distrib]

/-- At most four directions can be the first of two steps with a given nonzero sum. -/
private lemma two_card (hn : 1 ≤ n) (z : Torus d n) (hz : z ≠ 0) :
    (Finset.univ.filter fun q : (Fin d × Bool) × (Fin d × Bool) =>
      tvec q.1 + tvec q.2 = z).card ≤ 4 := by
  set S := Finset.univ.filter fun q : (Fin d × Bool) × (Fin d × Bool) => tvec q.1 + tvec q.2 = z
    with hS
  rcases S.eq_empty_or_nonempty with h | ⟨f, hf⟩
  · simp [h]
  rw [hS, Finset.mem_filter] at hf
  have hinj : Set.InjOn Prod.fst (S : Set ((Fin d × Bool) × (Fin d × Bool))) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, hS, Finset.mem_filter] at ha hb
    have h2 : tvec a.2 = (tvec b.2 : Torus d n) := by
      have := ha.2.trans hb.2.symm
      rw [hab] at this
      exact add_left_cancel this
    exact Prod.ext hab (tvec_injective hn h2)
  have hsub : S.image Prod.fst ⊆ ({f.1.1, f.2.1} : Finset (Fin d)) ×ˢ Finset.univ := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
    rw [hS, Finset.mem_filter] at hq
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    by_contra hne
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    have h0 : z q.1.1 = 0 := by
      rw [← hf.2, Pi.add_apply, tvec_apply_ne _ hne.1, tvec_apply_ne _ hne.2, add_zero]
    have h1 := congrFun hq.2 q.1.1
    rw [h0, Pi.add_apply] at h1
    have : Fact (1 < 2 * n + 2) := ⟨by omega⟩
    have h2 : q.2.1 = q.1.1 := by
      by_contra hc
      rw [tvec_apply_ne q.2 (Ne.symm hc), add_zero, tvec_apply_self] at h1
      cases hb : q.1.2 <;> simp [hb] at h1
    apply hz
    rw [← hq.2]
    funext i
    rw [Pi.add_apply, Pi.zero_apply]
    by_cases hi : i = q.1.1
    · rw [hi]
      exact h1
    · rw [tvec_apply_ne _ hi, tvec_apply_ne _ (h2 ▸ hi), add_zero]
  calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ 4 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
      have := Finset.card_le_two (a := f.1.1) (b := f.2.1)
      omega

private lemma three_sum (hd : 0 < d) (hn : 1 ≤ n) (j x : Torus d n) :
    ∑ a : Fin d × Bool, ∑ b : Fin d × Bool, ∑ c : Fin d × Bool,
      (if tstep (tstep (tstep j a) b) c = x then (1 : ℝ) else 0) ≤ 5 * (2 * d) := by
  have hcard : Fintype.card (Fin d × Bool) = 2 * d := by simp [mul_comm]
  have h1 (a : Fin d × Bool) : (∑ b : Fin d × Bool, ∑ c : Fin d × Bool,
      if tstep (tstep (tstep j a) b) c = x then (1 : ℝ) else 0)
        ≤ 4 + if tvec a = x - j then (2 : ℝ) * d else 0 := by
    have e (b c : Fin d × Bool) : tstep (tstep (tstep j a) b) c = x
        ↔ tvec b + tvec c = x - j - tvec a := by
      simp only [tstep_eq_add]
      constructor
      · intro h
        rw [← h]
        abel
      · intro h
        rw [add_assoc, h]
        abel
    simp only [e]
    by_cases ha : tvec a = x - j
    · rw [ite_eq_left ha]
      have h2 (b : Fin d × Bool) : (∑ c : Fin d × Bool,
          if tvec b + tvec c = x - j - tvec a then (1 : ℝ) else 0) ≤ 1 := by
        rw [Finset.sum_boole]
        refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun c hc c' hc' => ?_)
        rw [Finset.mem_filter] at hc hc'
        exact tvec_injective hn (add_left_cancel (hc.2.trans hc'.2.symm))
      refine (Finset.sum_le_sum fun b _ => h2 b).trans ?_
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
      push_cast
      linarith
    · rw [ite_eq_right ha, add_zero, ← Fintype.sum_prod_type', Finset.sum_boole]
      exact_mod_cast two_card hn _ (sub_ne_zero.2 (Ne.symm ha))
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have h3 : (∑ a : Fin d × Bool, if tvec a = x - j then (2 : ℝ) * d else 0) ≤ 2 * d := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (by positivity) (Nat.cast_le_one.2
      (Finset.card_le_one.2 fun a ha a' ha' => ?_))
    rw [Finset.mem_filter] at ha ha'
    exact tvec_injective hn (ha.2.trans ha'.2.symm)
  push_cast
  linarith

end Torus

/-! ## Averages over the directions -/

/-- The average over all directions. -/
noncomputable def avg {Ω : Type*} [Fintype Ω] (F : Ω → ℝ) : ℝ := (∑ σ, F σ) / Fintype.card Ω

section Avg
variable {Ω : Type*} [Fintype Ω]

lemma avg_mono {F G : Ω → ℝ} (h : ∀ σ, F σ ≤ G σ) : avg F ≤ avg G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => h σ) (Nat.cast_nonneg _)

lemma avg_add (F G : Ω → ℝ) : avg (fun σ => F σ + G σ) = avg F + avg G := by
  simp [avg, Finset.sum_add_distrib, add_div]

lemma avg_sub (F G : Ω → ℝ) : avg (fun σ => F σ - G σ) = avg F - avg G := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_const_mul (c : ℝ) (F : Ω → ℝ) : avg (fun σ => c * F σ) = c * avg F := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma avg_sum {ι : Type*} (s : Finset ι) (F : ι → Ω → ℝ) :
    avg (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, avg (F i) := by
  simp only [avg]
  rw [Finset.sum_comm, Finset.sum_div]

lemma abs_avg_le (F : Ω → ℝ) : |avg F| ≤ avg fun σ => |F σ| := by
  rw [avg, avg, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

end Avg

/-- One coordinate may be drawn again before averaging. -/
lemma avg_resample {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β] (a : α)
    (F : (α → β) → ℝ) :
    avg F = avg fun σ => (∑ b, F (Function.update σ a b)) / Fintype.card β := by
  have h : Function.Involutive fun q : (α → β) × β => (Function.update q.1 a q.2, q.1 a) := by
    intro q
    simp
  have h1 : (∑ σ : α → β, ∑ b, F (Function.update σ a b)) = Fintype.card β * ∑ σ, F σ := by
    rw [← Fintype.sum_prod_type']
    refine (Equiv.sum_comp (h.toPerm _) fun q : (α → β) × β => F q.1).trans ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp
  have hb : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold avg
  rw [← Finset.sum_div, h1, mul_div_cancel_left₀ _ hb]

/-! ## The site of an address -/

section Addr
variable {V : Type} {m b : ℕ} (nxt : V → Fin m × Bool → V) (j : V)

@[simp] lemma addrSite_nil (σ : Steps m b) : addrSite nxt σ j [] = j := by
  simp [addrSite]

lemma addrSite_snoc (σ : Steps m b) (u : List (Fin 2)) (i : Fin 2)
    (h : (u ++ [i]).length ≤ b) :
    addrSite nxt σ j (u ++ [i]) = nxt (addrSite nxt σ j u) (σ ⟨u ++ [i], h⟩) := by
  have h1 : (u ++ [i]).inits.tail = u.inits.tail ++ [u ++ [i]] := by
    rw [List.inits_append]
    cases u <;> simp [List.inits]
  unfold addrSite
  rw [h1, List.foldl_append, List.foldl_cons, List.foldl_nil, dite_eq_left h]

lemma addrSite_update (σ : Steps m b) (v : Node b) (e : Fin m × Bool) (u : List (Fin 2))
    (h : u.length < v.1.length) :
    addrSite nxt (Function.update σ v e) j u = addrSite nxt σ j u := by
  unfold addrSite
  refine List.foldl_ext _ _ _ fun x w hw => ?_
  have hw' : w.length ≤ u.length :=
    ((List.mem_inits _ _).1 (List.mem_of_mem_tail hw)).length_le
  split_ifs with hb
  · rw [Function.update_of_ne]
    intro he
    have := congrArg (fun t : Node b => t.1.length) he
    simp only at this
    omega
  · rfl

end Addr

section Point
variable {d n b : ℕ}

/-- The direction into an address may be drawn again. -/
lemma avg_last (hd : 0 < d) (u : List (Fin 2)) (i : Fin 2) (h : (u ++ [i]).length ≤ b)
    (j : Torus d n) (F : Torus d n → Steps d b → ℝ)
    (hF : ∀ y σ e, F y (Function.update σ ⟨u ++ [i], h⟩ e) = F y σ) :
    avg (fun σ : Steps d b => F (addrSite tstep σ j (u ++ [i])) σ)
      = avg fun σ : Steps d b =>
          (∑ e : Fin d × Bool, F (tstep (addrSite tstep σ j u) e) σ) / (2 * d) := by
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, hd⟩, true)⟩
  have hcard : (Fintype.card (Fin d × Bool) : ℝ) = 2 * d := by simp [mul_comm]
  rw [avg_resample (⟨u ++ [i], h⟩ : Node b)]
  refine congrArg avg (funext fun σ => ?_)
  rw [hcard]
  refine congrArg (· / (2 * (d : ℝ))) (Finset.sum_congr rfl fun e _ => ?_)
  rw [hF, addrSite_snoc _ _ _ _ _ h,
    addrSite_update _ _ _ _ _ _ (by simp), Function.update_self]

/-- An address of length at least three sits at a given site with probability `O(tau^2)`. -/
theorem avg_addrSite_le (hd : 0 < d) (hn : 1 ≤ n) (j : Torus d n) (u : List (Fin 2))
    (h3 : 3 ≤ u.length) (hb : u.length ≤ b) (x : Torus d n) :
    avg (fun σ : Steps d b => if addrSite tstep σ j u = x then (1 : ℝ) else 0)
      ≤ 5 / (2 * d) ^ 2 := by
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, hd⟩, true)⟩
  have hd' : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  induction u using List.reverseRecOn generalizing x with
  | nil => simp at h3
  | append_singleton u i ih =>
    have hlen : (u ++ [i]).length = u.length + 1 := by simp
    rcases lt_or_ge u.length 3 with hu | hu
    · obtain ⟨a₁, a₂, rfl⟩ : ∃ a₁ a₂ : Fin 2, u = [a₁, a₂] :=
        List.length_eq_two.1 (by omega)
      have hb1 : ([] ++ [a₁] : List (Fin 2)).length ≤ b := by simp at hb ⊢; omega
      have hb2 : ([a₁] ++ [a₂] : List (Fin 2)).length ≤ b := by simp at hb ⊢; omega
      rw [avg_last hd [a₁, a₂] i hb j (fun y _ => if y = x then 1 else 0) (fun _ _ _ => rfl),
        show ([a₁, a₂] : List (Fin 2)) = [a₁] ++ [a₂] from rfl,
        avg_last hd [a₁] a₂ hb2 j (fun y _ =>
          (∑ e : Fin d × Bool, if tstep y e = x then (1 : ℝ) else 0) / (2 * d)) (fun _ _ _ => rfl),
        show ([a₁] : List (Fin 2)) = [] ++ [a₁] from rfl,
        avg_last hd [] a₁ hb1 j (fun y _ => (∑ e : Fin d × Bool,
          (∑ e' : Fin d × Bool, if tstep (tstep y e) e' = x then (1 : ℝ) else 0) / (2 * d))
            / (2 * d)) (fun _ _ _ => rfl)]
      simp only [addrSite_nil, ← Finset.sum_div]
      rw [avg_const, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_right (three_sum hd hn j x) (by positivity)).trans
        (le_of_eq ?_)
      ring
    · rw [avg_last hd u i hb j (fun y _ => if y = x then 1 else 0) (fun _ _ _ => rfl)]
      have e1 (y : Torus d n) (e : Fin d × Bool) : tstep y e = x ↔ y = x - tvec e := by
        rw [tstep_eq_add, eq_sub_iff_add_eq]
      simp only [e1]
      have e2 : (fun σ : Steps d b => (∑ e : Fin d × Bool,
          if addrSite tstep σ j u = x - tvec e then (1 : ℝ) else 0) / (2 * d))
            = fun σ => (2 * (d : ℝ))⁻¹ * ∑ e : Fin d × Bool,
              if addrSite tstep σ j u = x - tvec e then (1 : ℝ) else 0 := by
        funext σ
        rw [div_eq_inv_mul]
      rw [e2, avg_const_mul, avg_sum, inv_mul_le_iff₀ hd']
      refine (Finset.sum_le_sum fun e _ => ih hu (by omega) (x - tvec e)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [mul_comm]

/-- A nonempty address sits at a given site with probability at most `1 / d`. -/
lemma avg_addrSite_ne_nil (hd : 0 < d) (j : Torus d n) (u : List (Fin 2)) (h0 : u ≠ [])
    (hb : u.length ≤ b) (x : Torus d n) :
    avg (fun σ : Steps d b => if addrSite tstep σ j u = x then (1 : ℝ) else 0) ≤ 2 / (2 * d) := by
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, hd⟩, true)⟩
  have hd' : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  obtain ⟨v, i, rfl⟩ : ∃ v i, u = v ++ [i] :=
    ⟨_, _, (List.dropLast_append_getLast h0).symm⟩
  rw [avg_last hd v i hb j (fun y _ => if y = x then 1 else 0) (fun _ _ _ => rfl)]
  refine (avg_mono (G := fun _ => 2 / (2 * (d : ℝ))) fun σ => ?_).trans_eq (avg_const _)
  refine div_le_div_of_nonneg_right ?_ hd'.le
  rw [Finset.sum_boole]
  exact_mod_cast bad_card (addrSite tstep σ j v) x

end Point

/-! ## The release event as an average over the directions -/

section Law
variable {d n : ℕ}

/-- `HeldReadStmt` for events. -/
theorem measureReal_relSeen (held : HeldReadStmt) (b₀ : ℕ) {lam r p : ℝ} (hd : 0 < d)
    (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (H E : Finset (Torus d n)) (j : Torus d n) (h1 : j ∉ H) (h2 : j ∈ E) (h3 : E ⊆ insert j H)
    (Q : (Torus d n → Bool) → (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → Prop) :
    (lawT d n lam r p).real {κ | Q κ.1.1 (relSeen b₀ κ H E j)}
      = avg fun σ : Steps d (b₀ + 1) => (treeBits d n (b₀ + 1) lam r p).real
          {z | Q z.1 (runSeen (addrSite tstep σ j) H (extD z.2) (hitV E z.1) b₀)} := by
  classical
  unfold avg
  have key := integral_relSeen held b₀ hd hlam hr hp h1 h2 h3
    (fun a s => if Q a s then 1 else 0) (fun a s => by split <;> simp)
  have eL : (fun κ : KEnvV (Torus d n) d => if Q κ.1.1 (relSeen b₀ κ H E j) then (1 : ℝ) else 0)
      = {κ : KEnvV (Torus d n) d | Q κ.1.1 (relSeen b₀ κ H E j)}.indicator 1 := by
    funext κ
    simp [Set.indicator_apply]
  rw [eL, integral_indicator_one (measurableSet_relSeen b₀ H E j Q)] at key
  rw [key]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  exact integral_congr_ae (ae_of_all _ fun z => by simp [Set.indicator_apply])

/-- `integral_relSeen` with the average over the directions written `avg`. -/
theorem integral_relSeen_avg (held : HeldReadStmt) (b₀ : ℕ) {lam r p : ℝ} (hd : 0 < d)
    (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Ico (0 : ℝ) 1)
    {H E : Finset (Torus d n)} {j : Torus d n} (h1 : j ∉ H) (h2 : j ∈ E) (h3 : E ⊆ insert j H)
    (Φ : (Torus d n → Bool) → LevelSeen d n b₀ → ℝ) (hΦ : ∀ a w, |Φ a w| ≤ 1) :
    ∫ κ, Φ κ.1.1 (relSeen b₀ κ H E j) ∂lawT d n lam r p
      = avg fun σ : Steps d (b₀ + 1) => ∫ z,
          Φ z.1 (runSeen (addrSite tstep σ j) H (extD z.2) (hitV E z.1) b₀)
            ∂treeBits d n (b₀ + 1) lam r p :=
  integral_relSeen held b₀ hd hlam hr hp h1 h2 h3 Φ hΦ

/-- The initial bits and finitely many addresses of the run tree are independent. -/
lemma addr_nodes_real {b : ℕ} {lam r p : ℝ} (hlam : 0 < lam) (S : Set (Torus d n → Bool))
    (s : Finset (Node b)) (A : Node b → Set NodeDatum) :
    (treeBits d n b lam r p).real {z | z.1 ∈ S ∧ ∀ k ∈ s, z.2 k ∈ A k}
      = (bitLaw d n r).real S * ∏ k ∈ s, (nodeLaw lam p).real (A k) := by
  have := isProbabilityMeasure_nodeLaw (p := p) hlam
  have e : {z : (Torus d n → Bool) × (Node b → NodeDatum) | z.1 ∈ S ∧ ∀ k ∈ s, z.2 k ∈ A k}
      = S ×ˢ {z | ∀ k ∈ s, z k ∈ A k} := rfl
  have h : treeBits d n b lam r p
      = (bitLaw d n r).prod (Measure.pi fun _ : Node b => nodeLaw lam p) := rfl
  rw [h, e, measureReal_prod_prod, pi_real_forall]

end Law

/-! ## The second release as two integrals -/

/-- The coefficient of `I_v I_w` is a difference: the hit sets `{v, w}` and `{w}`. -/
lemma adj2_eq {d n : ℕ} (lam r p : ℝ) (b₀ : ℕ) (v w : Torus d n) (hwv : w ≠ v)
    (Cs : Finset (Torus d n)) :
    adj2 lam r p b₀ v w Cs
      = (∫ κ, G1 r b₀ {v} {v} Cs w {v, w} κ ∂lawT d n lam r p)
        - ∫ κ, G1 r b₀ {v} {v} Cs w {w} κ ∂lawT d n lam r p := by
  have hvw : v ∉ ({w} : Finset (Torus d n)) := by simpa using hwv.symm
  have h0 (E : Finset (Torus d n)) (hE : w ∉ E) (κ : KEnvV (Torus d n) d) :
      G1 r b₀ {v} {v} Cs w E κ = 0 := by
    unfold G1
    rw [ite_eq_right hE]
  unfold adj2 coefM
  simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero, div_one]
  have ps : ({w} : Finset (Torus d n)).powerset = {∅, {w}} := by
    ext t
    simp [Finset.subset_singleton_iff]
  rw [Finset.sum_powerset_insert hvw, ps,
    Finset.sum_pair (Finset.singleton_ne_empty w).symm,
    Finset.sum_pair (Finset.singleton_ne_empty w).symm]
  have e1 : insert v (∅ : Finset (Torus d n)) = {v} := rfl
  rw [e1, Finset.card_insert_of_notMem hvw]
  simp only [h0 ∅ (by simp), h0 {v} (by simpa using hwv), integral_zero, mul_zero, zero_add,
    Finset.card_singleton, show 1 + 1 - 1 = 1 from rfl, show 1 + 1 - (1 + 1) = 0 from rfl,
    pow_one, pow_zero, one_mul, neg_one_mul]
  ring

end ArwHighDim.Seeded.Lower.LowerCut
