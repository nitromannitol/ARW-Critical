import Square.Family

/-! On the unit square lattice all constant integer caps are equivalent. -/

noncomputable section
namespace Square.Cap

local instance unitWeights : Weights := Weights.ones

def atCap (c : ℤ) (u : Height) : Prop := ∀ z, lap u z ≤ c
def growthSet (c : ℤ) : Set Sym := {B | ∃ u, atCap c u ∧ Growth u B}

def shiftHeight (c : ℤ) : Height := fun z => c * (z.1 * (z.1 - 1) / 2)
def shiftMatrix (c : ℤ) : Sym := (c,0,0)

lemma twice (c : ℤ) (z : Site) :
    2 * shiftHeight c z = c * (z.1 * (z.1-1)) := by
  unfold shiftHeight
  rw [mul_comm,mul_assoc,Int.ediv_mul_cancel (Int.even_mul_pred_self _).two_dvd]

lemma lap_add (c : ℤ) (u : Height) (z : Site) :
    lap (u + shiftHeight c) z = lap u z + c := by
  have h₁ := twice c (z+e₁)
  have h₂ := twice c (z-e₁)
  have h₃ := twice c (z+e₂)
  have h₄ := twice c (z-e₂)
  simp only [Prod.fst_add,Prod.fst_sub,show e₁.1 = 1 from rfl,show e₂.1 = 0 from rfl]
    at h₁ h₂ h₃ h₄
  unfold lap
  rw [show unitWeights.a z = 1 from rfl,show unitWeights.b z = 1 from rfl]
  simp only [Pi.add_apply]
  linarith only [twice c z,h₁,h₂,h₃,h₄]

lemma cap_iff (c : ℤ) (u : Height) : atCap c (u + shiftHeight c) ↔ Capped u := by
  simp [atCap,Capped,lap_add]

lemma difference (c : ℤ) (u : Height) (B : Sym) (z : Site) :
    ((u + shiftHeight c) z:ℝ) - Q (B + shiftMatrix c) z =
    ((u z:ℝ) - Q B z) - c*(z.1:ℝ)/2 := by
  have ht : (2:ℝ) * shiftHeight c z = c * ((z.1:ℝ) * (z.1 - 1 : ℝ)) := by
    exact_mod_cast twice c z
  simp [Q,shiftMatrix]
  linarith only [ht]

lemma shift_error (c : ℤ) (ε : ℝ) (hε : 0 < ε) (z : Site) :
    |c*(z.1:ℝ)/2| ≤ ε/2 * r2 (pt z) + (c:ℝ)^2/(8*ε) := by
  have he : 0 < 8*ε := by positivity
  apply (mul_le_mul_iff_left₀ he).mp
  rw [add_mul,div_mul_cancel₀ _ he.ne',← abs_of_pos he,← abs_mul,abs_of_pos he,abs_le]
  simp only [r2,pt_fst,pt_snd]
  constructor <;> linarith only [sq_nonneg (2*ε*(z.1:ℝ)-(c:ℝ)),
    sq_nonneg (2*ε*(z.1:ℝ)+(c:ℝ)),sq_nonneg (ε*(z.2:ℝ))]

lemma growth_equiv (c : ℤ) (u : Height) (B : Sym) :
    Growth (u + shiftHeight c) (B + shiftMatrix c) ↔ Growth u B := by
  rw [growth_iff,growth_iff]
  simp only [difference]
  constructor <;> intro h ε hε <;>
    obtain ⟨C,hC⟩ := h (ε/2) (by positivity) <;>
    refine ⟨C+(c:ℝ)^2/(8*ε),fun z => ?_⟩ <;>
    obtain ⟨hl,hu⟩ := abs_le.mp (hC z) <;>
    obtain ⟨hl',hu'⟩ := abs_le.mp (shift_error c ε hε z) <;>
    apply abs_le.mpr <;> constructor <;> linarith

lemma membership (c : ℤ) (B : Sym) : B + shiftMatrix c ∈ growthSet c ↔ B ∈ Γ := by
  constructor
  · rintro ⟨u,hc,hg⟩
    refine ⟨u - shiftHeight c,(cap_iff c _).mp ?_,(growth_equiv c _ B).mp ?_⟩
    · simpa using hc
    · simpa using hg
  · rintro ⟨u,hc,hg⟩
    exact ⟨u + shiftHeight c,(cap_iff c _).mpr hc,(growth_equiv c _ B).mpr hg⟩

lemma frontier_iff (c : ℤ) (B : Sym) :
    B + shiftMatrix c ∈ frontier (growthSet c) ↔ B ∈ frontier Γ := by
  let f := Homeomorph.addRight (shiftMatrix c)
  have he : f ⁻¹' growthSet c = Γ := Set.ext (membership c)
  change B ∈ f ⁻¹' frontier (growthSet c) ↔ _
  rw [Homeomorph.preimage_frontier,he]

/-- Translation by the integer quadratic preserves the obstruction and
the ability to prescribe the exact amount of the drop. -/
theorem transfer (c : ℤ) {B : Sym} (h : Conclusion B) :
    let A := B + shiftMatrix c
    A ∈ growthSet c ∧ A ∈ frontier (growthSet c) ∧
    (∀ z : Site, z ≠ 0 →
      Irrational (A.1*z.1 + A.2.1*z.2) ∨ Irrational (A.2.1*z.1 + A.2.2*z.2)) ∧
    ∀ u, atCap c u → Growth u A → ∀ o : Site, ∀ N : ℤ, 1 ≤ N →
      ∃ v, atCap c v ∧ (∀ z, v z ≤ u z) ∧ {z | v z ≠ u z}.Finite ∧ v o = u o - N := by
  obtain ⟨ha,hb,hi,hl,_⟩ := h
  refine ⟨(membership c _).mpr ha,(frontier_iff c _).mpr hb,?_,?_⟩
  · intro z hz
    simp only [shiftMatrix,Prod.fst_add,Prod.snd_add,add_zero]
    rcases hi z hz with hx | hy
    · left
      have he : (B.1 + c) * z.1 + B.2.1 * z.2 =
          ↑(c * z.1) + (B.1 * z.1 + B.2.1 * z.2) := by push_cast; ring
      rw [he]
      exact hx.intCast_add _
    · exact Or.inr hy
  intro u hc hg o N hN
  let u₀ := u - shiftHeight c
  have hu : u₀ + shiftHeight c = u := sub_add_cancel ..
  have hc₀ : Capped u₀ := (cap_iff c _).mp (hu.symm ▸ hc)
  have hg₀ : Growth u₀ B := (growth_equiv c _ B).mp (by rw [hu]; exact hg)
  obtain ⟨v,hv,ho⟩ := hl u₀ hc₀ hg₀ o N hN
  refine ⟨v+shiftHeight c,(cap_iff c _).mpr hv.1,?_,?_,?_⟩
  · intro z
    rw [← hu]
    exact add_le_add_left (hv.2.1 z) _
  · apply hv.2.2.2.subset
    intro z hz
    change (v + shiftHeight c) z ≠ u z at hz
    rw [← hu] at hz
    exact fun he => hz (by simp only [Pi.add_apply,he])
  · rw [← hu]
    simp only [Pi.add_apply,ho]
    omega

/-- Every integer cap on the square lattice has the same family of examples,
translated by c in the upper left entry. -/
theorem any_cap (c : ℤ) (n : Point) (hn : FreeLine n) (hu : n.1^2 + n.2^2 = 1)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    let A := rankOne n (-r) + shiftMatrix c
    A ∈ growthSet c ∧ A ∈ frontier (growthSet c) ∧
    (∀ z : Site, z ≠ 0 →
      Irrational (A.1*z.1 + A.2.1*z.2) ∨ Irrational (A.2.1*z.1 + A.2.2*z.2)) ∧
    ∀ u, atCap c u → Growth u A → ∀ o : Site, ∀ N : ℤ, 1 ≤ N →
      ∃ v, atCap c v ∧ (∀ z, v z ≤ u z) ∧ {z | v z ≠ u z}.Finite ∧ v o = u o - N :=
  transfer c (unit_family n hn hu r hr hr')

end Square.Cap
