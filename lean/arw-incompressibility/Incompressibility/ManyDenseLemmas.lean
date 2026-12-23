/-
Lemmas for the bound on specified copies: the event on the copies, ratios of determinants for the
deletion of the shells, and one copy under its own wired law.
-/
import Incompressibility.Pieces
import ArwDensity.FamilyWired
import ArwStacks.Restriction

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility.ManyDenseAux

variable {d : ℕ}

/-- The event that all copies numbered by `I` show `E`. -/
def allEv (L M : ℕ) (E : Set (Site d → Bool)) (I : Finset (Site d)) :
    Set (Site d → Bool) :=
  {ω | ∀ j ∈ I, (fun i => ω (i + place L M j)) ∈ E}

lemma add_place_mem {L M : ℕ} {j i : Site d} (hi : i ∈ cube d L) :
    i + place L M j ∈ tcube L M j :=
  Finset.mem_map.2 ⟨i, hi, rfl⟩

/-- Two configurations on finite sets which agree on a copy give the same answer there. -/
lemma copy_congr {L M : ℕ} {E : Set (Site d → Bool)} (hE : LocalTo (cube d L) E)
    {j : Site d} {V W : Finset (Site d)} (hV : tcube L M j ⊆ V) (hW : tcube L M j ⊆ W)
    (x : V → Bool) (y : W → Bool)
    (h : ∀ z (hz : z ∈ tcube L M j), x ⟨z, hV hz⟩ = y ⟨z, hW hz⟩) :
    ((fun i => zeroExt V x (i + place L M j)) ∈ E ↔
      (fun i => zeroExt W y (i + place L M j)) ∈ E) := by
  refine hE _ _ fun i hi => ?_
  have hz := add_place_mem (M := M) (j := j) hi
  simp only [zeroExt, dite_eq_left (hV hz), dite_eq_left (hW hz)]
  exact h _ hz

lemma tcube_disj {L M : ℕ} {j k x : Site d} (hj : x ∈ tcube L M j)
    (hk : x ∈ tcube L M k) : j = k := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hj
  obtain ⟨b, hb, he⟩ := Finset.mem_map.1 hk
  funext i
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico] at ha hb
  have h1 := congrFun he i
  change b i + place L M k i = a i + place L M j i at h1
  simp only [place] at h1
  have h2 := ha i
  have h3 := hb i
  have h4 : ((L : ℤ) + 3) * (j i - k i) = b i - a i := by linear_combination -h1
  have h5 : b i - a i = 0 :=
    Int.eq_zero_of_abs_lt_dvd ⟨_, h4.symm⟩ (abs_lt.2 (by omega))
  have h6 := (mul_eq_zero.1 (h4.trans h5)).resolve_left (by omega)
  omega

lemma ratio_ge_one [NeZero d] {lam : ℝ} (hlam : 0 < lam) (hW : WiredStack)
    (hF : Family d (wired d lam)) {A U : Finset (Site d)} (h : A ⊆ U) :
    1 ≤ (1 - walk d A).det / (1 - walk d U).det := by
  have := hW.2 d lam hlam U A h Set.univ
  simpa only [Set.mem_univ, Finset.filter_true, hF.sum_one, mul_one] using this

/-- The corners of the shells cost at most `(2 d C M / n^(1/d))^n`. -/
lemma ratio_corner [NeZero d] (hcorner : CornerCost) {Cp : ℝ} {M : ℕ}
    (hpack : ∀ (M n : ℕ) (c : Fin n → Site d), 1 ≤ n → (∀ i, c i ∈ cube d M) →
      ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i ∧ ∃ y : Site d, (y ∉ cube d M ∨ ∃ j < i, c j = y) ∧
          ∑ k, |((c i) k : ℝ) - (y k : ℝ)| ≤ a i) ∧
        ∏ i, a i ≤ (Cp * (M : ℝ) / (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ n)
    (I : Finset (Site d)) (hI : I.Nonempty) (f : Site d → Site d) (hinj : Set.InjOn f I)
    (hmem : ∀ j ∈ I, f j ∈ cube d M) :
    (1 - walk d (cube d M \ I.image f)).det / (1 - walk d (cube d M)).det ≤
      (2 * (d : ℝ) * (Cp * (M : ℝ) / (I.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) ^ I.card := by
  set c : Fin I.card → Site d := fun i => f (I.equivFin.symm i).1 with hc
  have hcmem : ∀ i, c i ∈ cube d M := fun i => hmem _ (I.equivFin.symm i).2
  have hcinj : Function.Injective c := fun a b hab =>
    I.equivFin.symm.injective (Subtype.ext
      (hinj (I.equivFin.symm a).2 (I.equivFin.symm b).2 hab))
  have himg : Finset.univ.image c = I.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (I.equivFin.symm i).2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨I.equivFin ⟨j, hj⟩, by simp [hc]⟩
  obtain ⟨a, ha, hprod⟩ := hpack M I.card c (Finset.card_pos.2 hI) hcmem
  have h := hcorner d (cube d M) I.card c a hcinj hcmem fun i => (ha i).2
  rw [himg] at h
  refine h.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_pow (2 * (d : ℝ))]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- The rest of the shells costs at most `(2d)` for each site. -/
lemma ratio_rest [NeZero d] (hdet : Th.DetRatio) (I : Finset (Site d))
    (V : Finset (Site d)) (s : Site d → Finset (Site d)) (f : Site d → Site d) (m : ℕ)
    (hf : ∀ j ∈ I, f j ∈ s j) (hs : ∀ j ∈ I, (s j).card ≤ m)
    (hpeel : Th.Peel d (V \ I.image f) (V \ I.biUnion s)) :
    (1 - walk d (V \ I.biUnion s)).det / (1 - walk d (V \ I.image f)).det ≤
      (2 * (d : ℝ)) ^ (I.card * m) := by
  have hsub : V \ I.biUnion s ⊆ V \ I.image f := by
    refine Finset.sdiff_subset_sdiff subset_rfl fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_biUnion.2 ⟨j, hj, hf j hj⟩
  refine (hdet d _ _ hsub hpeel).trans (pow_le_pow_right₀ ?_ ?_)
  · have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
    linarith
  · have h1 : (V \ I.image f) \ (V \ I.biUnion s) ⊆ I.biUnion s := fun x hx => by
      simp only [Finset.mem_sdiff, not_and, not_not] at hx
      exact hx.2 hx.1.1
    exact (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ _ hs)

/-- The event on the copies under the wired law of a larger set. -/
lemma del_event [NeZero d] {lam : ℝ} (hlam : 0 < lam) (hW : WiredStack) {L M : ℕ}
    {E : Set (Site d → Bool)} (hE : LocalTo (cube d L) E) {I : Finset (Site d)}
    {T U : Finset (Site d)} (h : T ⊆ U) (hT : ∀ j ∈ I, tcube L M j ⊆ T) :
    wiredPr lam U (allEv L M E I) ≤
      (1 - walk d T).det / (1 - walk d U).det * wiredPr lam T (allEv L M E I) := by
  refine le_trans (le_of_eq ?_)
    (hW.2 d lam hlam U T h {y | zeroExt T y ∈ allEv L M E I})
  refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
  refine forall₂_congr fun j hj => ?_
  exact copy_congr hE ((hT j hj).trans h) (hT j hj) _ _ fun z hz => rfl

/-- One copy under its own wired law. -/
lemma one_copy (hlim : LimitFacts) {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (L M : ℕ)
    (E : Set (Site d → Bool)) (j : Site d) :
    wiredPr lam (tcube L M j) {ω | (fun i => ω (i + place L M j)) ∈ E} =
      wiredPr lam (cube d L) E := by
  rw [tcube, (hlim d lam hd hlam).1]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, add_sub_cancel_right]

end ArwIncompressibility.ManyDenseAux
