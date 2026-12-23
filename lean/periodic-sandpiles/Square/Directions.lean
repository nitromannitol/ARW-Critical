import Square.Boundary

/-!
Admission and boundary membership require no arithmetic hypothesis on n.
Exchanging axes includes the vertical normal.
-/

noncomputable section
namespace Square

def rankOne (n : Point) (t : ℝ) : Sym := (t*n.1^2,t*n.1*n.2,t*n.2^2)

lemma normalization (n : Point) (hx : n.1 ≠ 0) (hu : n.1^2 + n.2^2 = 1)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    1 + (n.2/n.1)^2 < 1/(r*n.1^2) ∧
    rankOne n (-r) = (-1 / (1/(r*n.1^2)), -(n.2/n.1) / (1/(r*n.1^2)),
      -((n.2/n.1)^2) / (1/(r*n.1^2))) := by
  have hp := sq_pos_of_ne_zero hx
  constructor
  · rw [lt_div_iff₀ (mul_pos hr hp),div_pow,add_mul]
    have he : n.2^2 / n.1^2 * (r*n.1^2) = r*n.2^2 := by field_simp
    rw [he]
    linarith only [congrArg (r * ·) hu,hr']
  · unfold rankOne
    ext <;> simp <;> field_simp

abbrev Weights.swap (wt : Weights) : Weights :=
  ⟨fun x => wt.b x.swap,fun x => wt.a x.swap,fun x => wt.hb x.swap,fun x => wt.ha x.swap⟩

def exchange : Sym ≃ₜ Sym where
  toFun B := (B.2.2,B.2.1,B.1)
  invFun B := (B.2.2,B.2.1,B.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma exchange_admission [wt : Weights] {B : Sym} (h : B ∈ Γ) :
    exchange B ∈ @Γ wt.swap := by
  obtain ⟨u,hc,hg⟩ := h
  refine ⟨fun z => u z.swap,fun z => ?_,fun ε hε => ?_⟩
  · have he : @lap wt.swap (fun z => u z.swap) z = lap u z.swap := by
      unfold lap
      rw [show wt.swap.a z = wt.b z.swap from rfl,
        show wt.swap.b z = wt.a z.swap from rfl]
      rcases z with ⟨x,y⟩
      simp [e₁,e₂,Prod.mk_add_mk,Prod.mk_sub_mk,add_comm]
    rw [he]
    exact hc _
  · obtain ⟨R,hR⟩ := hg ε hε
    refine ⟨R,fun z hz => ?_⟩
    have he : r2 (pt z) = r2 (pt z.swap) := by simp [r2,add_comm]
    have hq : Q (exchange B) z = Q B z.swap := by simp [Q,exchange]; ring
    rw [hq,he]
    exact hR _ (he ▸ hz)

lemma exchange_frontier [wt : Weights] {B : Sym} (h : B ∈ frontier Γ) :
    exchange B ∈ frontier (@Γ wt.swap) := by
  have he : exchange ⁻¹' (@Γ wt.swap) = Γ := by
    ext C
    constructor
    · intro h
      exact exchange_admission (wt := wt.swap) (B := exchange C) h
    · exact exchange_admission
  change B ∈ exchange ⁻¹' frontier (@Γ wt.swap)
  rwa [Homeomorph.preimage_frontier,he]

lemma boundary_nonvertical [wt : Weights] (n : Point) (hx : n.1 ≠ 0) (hu : n.1^2+n.2^2=1)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    rankOne n (-r) ∈ Γ ∧ rankOne n (-r) ∈ frontier Γ := by
  obtain ⟨hc,he⟩ := normalization n hx hu r hr hr'
  letI : Parameters := ⟨n.2/n.1,1/(r*n.1^2),hc⟩
  rw [he]
  exact ⟨admitted,boundary⟩

/-- Admission and boundary membership, for all unit vectors. -/
theorem all_unit_boundary [wt : Weights] (n : Point) (hu : n.1^2+n.2^2=1)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    rankOne n (-r) ∈ Γ ∧ rankOne n (-r) ∈ frontier Γ := by
  by_cases hx : n.1 = 0
  · have hy : n.swap.1 ≠ 0 := by
      intro h
      change n.2 = 0 at h
      simp [hx,h] at hu
    obtain ⟨ha,hb⟩ := boundary_nonvertical (wt := wt.swap) n.swap hy
      (by simpa [add_comm] using hu) r hr hr'
    have he : rankOne n (-r) = exchange (rankOne n.swap (-r)) := by
      ext <;> simp [rankOne,exchange]
      ring
    rw [he]
    exact ⟨exchange_admission (wt := wt.swap) ha,exchange_frontier (wt := wt.swap) hb⟩
  · exact boundary_nonvertical n hx hu r hr hr'

end Square
